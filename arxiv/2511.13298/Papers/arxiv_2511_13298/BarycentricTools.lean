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
public import Mathlib.Topology.Compactification.OnePoint.Basic

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Barycentric Coordinates, Shinagawa Coefficients, Circumconics, and Isogonal Conjugates

Half-Conway triangle symbols, double-area square identities, Shinagawa coefficients and centers on
the Euler line, the Euler-line scalar conversion formula, the five-point circumconic equation with
its planar Cartesian congruence bridge, and the reciprocal-form isogonal conjugate coordinate
formula for `arXiv:2511.13298v1`.

## Main declarations
* Half-Conway symbols and double-area square: `EuclideanGeometry.halfConwaySA`,
  `EuclideanGeometry.halfConwaySB`, `EuclideanGeometry.halfConwaySC`,
  `EuclideanGeometry.doubleAreaSq`, `EuclideanGeometry.doubleAreaSq_eq_sum_mul_halfConway`,
  `EuclideanGeometry.halfConwaySA_dist`, `EuclideanGeometry.halfConwaySB_dist`,
  `EuclideanGeometry.halfConwaySC_dist`, `EuclideanGeometry.doubleAreaSq_dist_pos`.
* Shinagawa coefficients, centers, and Euler-line conversion:
  `EuclideanGeometry.HasShinagawaCoeffs`, `EuclideanGeometry.shinagawaWeight`,
  `EuclideanGeometry.shinagawaCenter`, `EuclideanGeometry.shinagawaParam`,
  `EuclideanGeometry.shinagawaWeight_sum`, `EuclideanGeometry.shinagawaCenter_vsub_circumcenter`,
  `EuclideanGeometry.shinagawaCenter_unit_circle`, `EuclideanGeometry.shinagawa_mul_eq_iff_lambda`,
  `EuclideanGeometry.shinagawa_ratio_iff_lambda`, `EuclideanGeometry.shinagawaCenter_centroid`,
  `EuclideanGeometry.shinagawaCenter_circumcenter`,
  `EuclideanGeometry.shinagawaCenter_orthocenter`,
  `EuclideanGeometry.shinagawaCenter_ninePointCenter`,
  `EuclideanGeometry.shinagawaCenter_deLongchamps`,
  `EuclideanGeometry.shinagawaWeight_sum_eulerInfinity`.
* Five-point circumconic equation and planar Cartesian bridge:
  `EuclideanGeometry.fivePointCircumconicForm`, `EuclideanGeometry.fivePointCircumconicMatrix`,
  `EuclideanGeometry.isOnConic_fivePointCircumconicMatrix_iff`,
  `EuclideanGeometry.fivePointCircumconicMatrix_ne_zero`,
  `EuclideanGeometry.fivePointCircumconic_unique`,
  `EuclideanGeometry.fivePointCircumconicMatrix_unique`,
  `EuclideanGeometry.baryToProjMatrix`, `EuclideanGeometry.projToBaryMatrix`,
  `EuclideanGeometry.baryConicToCartesianMatrix`,
  `EuclideanGeometry.baryConicToCartesianMatrix_isSymm`,
  `EuclideanGeometry.baryConicToCartesianMatrix_ne_zero_iff`,
  `EuclideanGeometry.isOnConic_baryConicToCartesianMatrix_iff`,
  `EuclideanGeometry.isOnConic_baryConicToCartesianMatrix_baryPoint_iff`.
* Reciprocal isogonal conjugate coordinates: `EuclideanGeometry.isogonalConjugate_baryPoint_div`,
  `EuclideanGeometry.isogonalConjugate_shinagawaCenter`.

## Source correspondence
* `A_Family_of_Eight-Point_Conics_arXiv.tex` (`arXiv:2511.13298v1`):
  - Definition 3.1, Eq. (3.1) (Shinagawa coefficients): `halfConwaySA`, `halfConwaySB`,
    `halfConwaySC`, `doubleAreaSq`, `HasShinagawaCoeffs`, `shinagawaWeight`, `shinagawaCenter`,
    `shinagawaCenter_centroid`, `shinagawaCenter_circumcenter`, `shinagawaCenter_orthocenter`,
    `shinagawaCenter_ninePointCenter`, `shinagawaCenter_deLongchamps`,
    `shinagawaWeight_sum_eulerInfinity`.
  - Lemma 3.3, Eq. (3.4): `shinagawaWeight_sum`,
    `shinagawaCenter_vsub_circumcenter`, `shinagawaCenter_unit_circle`, `shinagawaParam`,
    `shinagawaParam_eq_iff`, `shinagawaParam_surjective`, `shinagawa_mul_eq_iff_lambda`,
    `shinagawa_ratio_iff_lambda`.
  - Lemma 3.7: `fivePointCircumconicForm`, `fivePointCircumconicMatrix`,
    `fivePointCircumconicMatrix_isSymm`, `isOnConic_fivePointCircumconicMatrix_iff`,
    `isOnConic_fivePointCircumconicMatrix_fivePoints`, `fivePointCircumconicMatrix_ne_zero`,
    `fivePointCircumconic_unique`, `fivePointCircumconicMatrix_unique`,
    `baryConicToCartesianMatrix`, `baryConicToCartesianMatrix_isSymm`,
    `baryConicToCartesianMatrix_ne_zero_iff`, `isOnConic_baryConicToCartesianMatrix_iff`.
  - Lemma 3.8: `isogonalConjugate_baryPoint_div`,
    `isogonalConjugate_shinagawaCenter`.

## Formalization Notes
None.
-/

public section

open scoped Matrix OnePoint

namespace Papers.arxiv_2511_13298

open EuclideanGeometry Matrix

section HalfConway

/-- Half-Conway triangle symbol $S_A(a, b, c) = \frac{1}{2}(b^2 + c^2 - a^2)$. -/
noncomputable def halfConwaySA (a b c : ℝ) : ℝ := (b ^ 2 + c ^ 2 - a ^ 2) / 2

/-- Definitional function-level unfolding of `EuclideanGeometry.halfConwaySA`. -/
theorem halfConwaySA_def :
    halfConwaySA = fun a b c : ℝ ↦ (b ^ 2 + c ^ 2 - a ^ 2) / 2 := by rfl

/-- Pointwise evaluation of `EuclideanGeometry.halfConwaySA`. -/
@[simp, grind =] theorem halfConwaySA_apply (a b c : ℝ) :
    halfConwaySA a b c = (b ^ 2 + c ^ 2 - a ^ 2) / 2 := by rfl

/-- Half-Conway triangle symbol $S_B(a, b, c) = \frac{1}{2}(c^2 + a^2 - b^2)$. -/
noncomputable def halfConwaySB (a b c : ℝ) : ℝ := (c ^ 2 + a ^ 2 - b ^ 2) / 2

/-- Definitional function-level unfolding of `EuclideanGeometry.halfConwaySB`. -/
theorem halfConwaySB_def :
    halfConwaySB = fun a b c : ℝ ↦ (c ^ 2 + a ^ 2 - b ^ 2) / 2 := by rfl

/-- Pointwise evaluation of `EuclideanGeometry.halfConwaySB`. -/
@[simp, grind =] theorem halfConwaySB_apply (a b c : ℝ) :
    halfConwaySB a b c = (c ^ 2 + a ^ 2 - b ^ 2) / 2 := by rfl

/-- Half-Conway triangle symbol $S_C(a, b, c) = \frac{1}{2}(a^2 + b^2 - c^2)$. -/
noncomputable def halfConwaySC (a b c : ℝ) : ℝ := (a ^ 2 + b ^ 2 - c ^ 2) / 2

/-- Definitional function-level unfolding of `EuclideanGeometry.halfConwaySC`. -/
theorem halfConwaySC_def :
    halfConwaySC = fun a b c : ℝ ↦ (a ^ 2 + b ^ 2 - c ^ 2) / 2 := by rfl

/-- Pointwise evaluation of `EuclideanGeometry.halfConwaySC`. -/
@[simp, grind =] theorem halfConwaySC_apply (a b c : ℝ) :
    halfConwaySC a b c = (a ^ 2 + b ^ 2 - c ^ 2) / 2 := by rfl

/-- Squared double-area polynomial $S^2(a, b, c) = \frac{1}{4} H_{16}(a, b, c)$, equal to
$(2 \cdot \mathrm{Area}(\triangle ABC))^2$ for a triangle with side lengths $(a, b, c)$. -/
noncomputable def doubleAreaSq (a b c : ℝ) : ℝ := heronPoly16 a b c / 4

/-- Definitional function-level unfolding of `EuclideanGeometry.doubleAreaSq`. -/
theorem doubleAreaSq_def :
    doubleAreaSq = fun a b c : ℝ ↦ heronPoly16 a b c / 4 := by rfl

/-- Pointwise evaluation of `EuclideanGeometry.doubleAreaSq`. -/
@[simp, grind =] theorem doubleAreaSq_apply (a b c : ℝ) :
    doubleAreaSq a b c = heronPoly16 a b c / 4 := by rfl

/-- `halfConwaySA` is half of the unnormalized Conway symbol `conwaySA`. -/
theorem halfConwaySA_eq_div_two (a b c : ℝ) : halfConwaySA a b c = conwaySA a b c / 2 := by
  simp only [halfConwaySA_apply, conwaySA_apply]

/-- `halfConwaySB` is half of the unnormalized Conway symbol `conwaySB`. -/
theorem halfConwaySB_eq_div_two (a b c : ℝ) : halfConwaySB a b c = conwaySB a b c / 2 := by
  simp only [halfConwaySB_apply, conwaySB_apply]

/-- `halfConwaySC` is half of the unnormalized Conway symbol `conwaySC`. -/
theorem halfConwaySC_eq_div_two (a b c : ℝ) : halfConwaySC a b c = conwaySC a b c / 2 := by
  simp only [halfConwaySC_apply, conwaySC_apply]

/-- Cyclic shift of `halfConwaySA` yields `halfConwaySB`. -/
theorem halfConwaySA_cycle (a b c : ℝ) : halfConwaySA b c a = halfConwaySB a b c := by
  simp only [halfConwaySA_apply, halfConwaySB_apply]

/-- Cyclic shift of `halfConwaySB` yields `halfConwaySC`. -/
theorem halfConwaySB_cycle (a b c : ℝ) : halfConwaySB b c a = halfConwaySC a b c := by
  simp only [halfConwaySB_apply, halfConwaySC_apply]

/-- Cyclic shift of `halfConwaySC` yields `halfConwaySA`. -/
theorem halfConwaySC_cycle (a b c : ℝ) : halfConwaySC b c a = halfConwaySA a b c := by
  simp only [halfConwaySC_apply, halfConwaySA_apply]

/-- `doubleAreaSq` is invariant under cyclic permutation of side lengths. -/
theorem doubleAreaSq_cycle (a b c : ℝ) : doubleAreaSq b c a = doubleAreaSq a b c := by
  simp only [doubleAreaSq_apply, heronPoly16_apply]; ring

/-- Half-Conway quadratic identity $S^2 = S_B S_C + S_C S_A + S_A S_B$. -/
theorem doubleAreaSq_eq_sum_mul_halfConway (a b c : ℝ) :
    doubleAreaSq a b c =
      halfConwaySB a b c * halfConwaySC a b c +
        halfConwaySC a b c * halfConwaySA a b c +
        halfConwaySA a b c * halfConwaySB a b c := by
  simp only [doubleAreaSq_apply, heronPoly16_apply, halfConwaySA_apply, halfConwaySB_apply,
    halfConwaySC_apply]
  ring

/-- Identity $a^2 S_A = S^2 - S_B S_C$ relating circumcenter weights to Shinagawa coordinates. -/
theorem sq_mul_halfConwaySA_eq (a b c : ℝ) :
    a ^ 2 * halfConwaySA a b c =
      doubleAreaSq a b c - halfConwaySB a b c * halfConwaySC a b c := by
  simp only [doubleAreaSq_apply, heronPoly16_apply, halfConwaySA_apply, halfConwaySB_apply,
    halfConwaySC_apply]
  ring

/-- `doubleAreaSq a b c` is strictly positive whenever $(a, b, c)$ satisfy the strict triangle
inequalities. -/
theorem doubleAreaSq_pos_of_triangle_ineq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a < b + c) (hbc : b < c + a) (hca : c < a + b) : 0 < doubleAreaSq a b c := by
  rw [doubleAreaSq_apply, heronPoly16_eq_factored]
  have h1 : 0 < a + b + c := by linarith
  have h2 : 0 < -a + b + c := by linarith
  have h3 : 0 < a - b + c := by linarith
  have h4 : 0 < a + b - c := by linarith
  positivity

section EuclideanHalfConway
variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- Evaluating `halfConwaySA` on the side lengths of $(A, B, C)$ recovers `innerFactorA A B C`. -/
theorem halfConwaySA_dist (A B C : P) :
    halfConwaySA (dist B C) (dist C A) (dist A B) = innerFactorA A B C := by
  rw [halfConwaySA_apply]
  linarith [two_mul_innerFactorA A B C]

/-- Evaluating `halfConwaySB` on the side lengths of $(A, B, C)$ recovers `innerFactorB A B C`. -/
theorem halfConwaySB_dist (A B C : P) :
    halfConwaySB (dist B C) (dist C A) (dist A B) = innerFactorB A B C := by
  rw [halfConwaySB_apply]
  linarith [two_mul_innerFactorB A B C]

/-- Evaluating `halfConwaySC` on the side lengths of $(A, B, C)$ recovers `innerFactorC A B C`. -/
theorem halfConwaySC_dist (A B C : P) :
    halfConwaySC (dist B C) (dist C A) (dist A B) = innerFactorC A B C := by
  rw [halfConwaySC_apply]
  linarith [two_mul_innerFactorC A B C]

/-- For every affinely independent triple $(A, B, C)$, the squared double-area polynomial
`doubleAreaSq (dist B C) (dist C A) (dist A B)` is strictly positive. -/
theorem doubleAreaSq_dist_pos {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) :
    0 < doubleAreaSq (dist B C) (dist C A) (dist A B) := by
  rw [doubleAreaSq_eq_sum_mul_halfConway, halfConwaySA_dist, halfConwaySB_dist, halfConwaySC_dist]
  exact orthocenter_weight_sum_pos h

end EuclideanHalfConway
end HalfConway

section Shinagawa

/-- A triangle center function $f(a, b, c)$ has Shinagawa coefficients $(G, H)$ if
$f(a, b, c) = G(a, b, c) S^2 + H(a, b, c) S_B S_C$ for every triple of positive real side lengths
satisfying the strict triangle inequalities. -/
def HasShinagawaCoeffs (f G H : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a < b + c → b < c + a → c < a + b →
    f a b c = G a b c * doubleAreaSq a b c +
      H a b c * (halfConwaySB a b c * halfConwaySC a b c)

/-- Definitional unfolding of `EuclideanGeometry.HasShinagawaCoeffs`. -/
theorem hasShinagawaCoeffs_def (f G H : ℝ → ℝ → ℝ → ℝ) :
    HasShinagawaCoeffs f G H =
      (∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a < b + c → b < c + a → c < a + b →
        f a b c = G a b c * doubleAreaSq a b c +
          H a b c * (halfConwaySB a b c * halfConwaySC a b c)) := by rfl

/-- Equivalence unfolding of `EuclideanGeometry.HasShinagawaCoeffs`. -/
@[simp, grind =] theorem hasShinagawaCoeffs_iff {f G H : ℝ → ℝ → ℝ → ℝ} :
    HasShinagawaCoeffs f G H ↔
      ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a < b + c → b < c + a → c < a + b →
        f a b c = G a b c * doubleAreaSq a b c +
          H a b c * (halfConwaySB a b c * halfConwaySC a b c) := by rfl

/-- Homogeneity of Shinagawa coefficients under scalar multiplication. -/
theorem HasShinagawaCoeffs.smul {f G H : ℝ → ℝ → ℝ → ℝ} (h : HasShinagawaCoeffs f G H)
    (k : ℝ) :
    HasShinagawaCoeffs (fun a b c ↦ k * f a b c) (fun a b c ↦ k * G a b c)
      (fun a b c ↦ k * H a b c) := by
  intro a b c ha hb hc hab hbc hca
  dsimp only
  rw [h a b c ha hb hc hab hbc hca]
  ring

/-- Constant-Shinagawa homogeneous barycentric weight
$w_{u, v}(a, b, c) = u S^2(a, b, c) + v S_B(a, b, c) S_C(a, b, c)$. -/
noncomputable def shinagawaWeight (u v a b c : ℝ) : ℝ :=
  u * doubleAreaSq a b c + v * (halfConwaySB a b c * halfConwaySC a b c)

/-- Definitional function-level unfolding of `EuclideanGeometry.shinagawaWeight`. -/
theorem shinagawaWeight_def :
    shinagawaWeight = fun u v a b c : ℝ ↦
      u * doubleAreaSq a b c + v * (halfConwaySB a b c * halfConwaySC a b c) := by rfl

/-- Pointwise evaluation of `EuclideanGeometry.shinagawaWeight`. -/
@[simp, grind =] theorem shinagawaWeight_apply (u v a b c : ℝ) :
    shinagawaWeight u v a b c =
      u * doubleAreaSq a b c + v * (halfConwaySB a b c * halfConwaySC a b c) := by rfl

/-- `shinagawaWeight u v` satisfies `HasShinagawaCoeffs` with constant functions $(u, v)$. -/
theorem hasShinagawaCoeffs_shinagawaWeight (u v : ℝ) :
    HasShinagawaCoeffs (shinagawaWeight u v) (fun _ _ _ ↦ u) (fun _ _ _ ↦ v) := by
  intro a b c _ _ _ _ _ _
  rfl

/-- Homogeneity of `shinagawaWeight` in the Shinagawa coefficient pair $(u, v)$. -/
theorem shinagawaWeight_smul (k u v a b c : ℝ) :
    shinagawaWeight (k * u) (k * v) a b c = k * shinagawaWeight u v a b c := by
  simp only [shinagawaWeight_apply]; ring

/-- Cyclic sum identity for constant Shinagawa weights:
$w_{u, v}(a, b, c) + w_{u, v}(b, c, a) + w_{u, v}(c, a, b) = (3u + v) S^2(a, b, c)$. -/
theorem shinagawaWeight_sum (u v a b c : ℝ) :
    shinagawaWeight u v a b c + shinagawaWeight u v b c a + shinagawaWeight u v c a b =
      (3 * u + v) * doubleAreaSq a b c := by
  simp only [shinagawaWeight_apply, doubleAreaSq_apply, heronPoly16_apply, halfConwaySB_apply,
    halfConwaySC_apply]
  ring

/-- The Euler infinity point $X_{30}$ with constant Shinagawa coefficients $(1, -3)$ has
vanishing barycentric weight sum. -/
theorem shinagawaWeight_sum_eulerInfinity (a b c : ℝ) :
    shinagawaWeight 1 (-3) a b c + shinagawaWeight 1 (-3) b c a +
      shinagawaWeight 1 (-3) c a b = 0 := by
  rw [shinagawaWeight_sum]; ring

/-- Extended Euler-line parameter
$\lambda(u, v) = \frac{u + v}{3u + v} \in \mathbb{R} \cup \{\infty\}$ associated to constant
Shinagawa coefficients $(u, v)$, taking the value `∞` when $3u + v = 0$. -/
noncomputable def shinagawaParam (u v : ℝ) : OnePoint ℝ := by
  classical
  exact if 3 * u + v = 0 then ∞ else (((u + v) / (3 * u + v) : ℝ) : OnePoint ℝ)

/-- Definitional unfolding of `EuclideanGeometry.shinagawaParam`. -/
theorem shinagawaParam_def (u v : ℝ) :
    shinagawaParam u v =
      @ite (OnePoint ℝ) (3 * u + v = 0) (Classical.propDecidable _) ∞
        (((u + v) / (3 * u + v) : ℝ) : OnePoint ℝ) := by rfl

/-- `shinagawaParam u v` evaluates to `∞` whenever $3u + v = 0$. -/
@[simp, grind =] theorem shinagawaParam_of_eq_zero {u v : ℝ} (h : 3 * u + v = 0) :
    shinagawaParam u v = ∞ := by
  classical
  simp [shinagawaParam, h]

/-- `shinagawaParam u v` evaluates to $\frac{u + v}{3u + v}$ whenever $3u + v \ne 0$. -/
@[simp, grind =] theorem shinagawaParam_of_ne_zero {u v : ℝ} (h : 3 * u + v ≠ 0) :
    shinagawaParam u v = (((u + v) / (3 * u + v) : ℝ) : OnePoint ℝ) := by
  classical
  simp [shinagawaParam, h]

/-- `shinagawaParam u v = ∞` if and only if $3u + v = 0$. -/
theorem shinagawaParam_eq_infty_iff {u v : ℝ} : shinagawaParam u v = ∞ ↔ 3 * u + v = 0 := by
  by_cases h : 3 * u + v = 0
  · simp [h]
  · simp [h]

/-- `shinagawaParam u v = ↑r` if and only if $3u + v \ne 0$ and $(u + v) / (3u + v) = r$. -/
theorem shinagawaParam_eq_coe_iff {u v r : ℝ} :
    shinagawaParam u v = (r : OnePoint ℝ) ↔ 3 * u + v ≠ 0 ∧ (u + v) / (3 * u + v) = r := by
  by_cases h : 3 * u + v = 0
  · simp [h]
  · simp [h]

/-- Projective scaling invariance of `shinagawaParam` for every nonzero scalar $k$. -/
theorem shinagawaParam_smul {k : ℝ} (hk : k ≠ 0) (u v : ℝ) :
    shinagawaParam (k * u) (k * v) = shinagawaParam u v := by
  have hfactor : 3 * (k * u) + k * v = k * (3 * u + v) := by ring
  by_cases h : 3 * u + v = 0
  · rw [shinagawaParam_of_eq_zero (by rw [hfactor, h, mul_zero]), shinagawaParam_of_eq_zero h]
  · have hk' : 3 * (k * u) + k * v ≠ 0 := by rw [hfactor]; exact mul_ne_zero hk h
    rw [shinagawaParam_of_ne_zero hk', shinagawaParam_of_ne_zero h, OnePoint.coe_eq_coe]
    field_simp [hk, h]

/-- The Shinagawa coefficient pair $(1 - r, 3r - 1)$ realizes every finite parameter
$r \in \mathbb{R}$. -/
theorem shinagawaParam_one_sub_three_mul_sub_one (r : ℝ) :
    shinagawaParam (1 - r) (3 * r - 1) = (r : OnePoint ℝ) := by
  rw [shinagawaParam_of_ne_zero (by ring_nf; norm_num), OnePoint.coe_eq_coe]
  ring

/-- The Euler infinity coefficients $(1, -3)$ map to `∞` under `shinagawaParam`. -/
theorem shinagawaParam_eulerInfinity : shinagawaParam 1 (-3) = ∞ :=
  shinagawaParam_of_eq_zero (by norm_num)

/-- Two nonzero Shinagawa coefficient pairs determine the same extended Euler-line parameter if and
only if they are nonzero scalar multiples of each other. -/
theorem shinagawaParam_eq_iff {u₁ v₁ u₂ v₂ : ℝ} (h₁ : u₁ ≠ 0 ∨ v₁ ≠ 0) (h₂ : u₂ ≠ 0 ∨ v₂ ≠ 0) :
    shinagawaParam u₁ v₁ = shinagawaParam u₂ v₂ ↔
      ∃ k : ℝ, k ≠ 0 ∧ u₁ = k * u₂ ∧ v₁ = k * v₂ := by
  refine ⟨fun heq ↦ ?_, fun ⟨k, hk, hu, hv⟩ ↦ hu ▸ hv ▸ shinagawaParam_smul hk u₂ v₂⟩
  by_cases hs₁ : 3 * u₁ + v₁ = 0
  · have hs₂ : 3 * u₂ + v₂ = 0 := by
      rw [shinagawaParam_of_eq_zero hs₁] at heq
      exact shinagawaParam_eq_infty_iff.mp heq.symm
    have hu₁ : u₁ ≠ 0 := fun h0 ↦ h₁.elim (· h0) (fun hv ↦ hv (by linarith))
    have hu₂ : u₂ ≠ 0 := fun h0 ↦ h₂.elim (· h0) (fun hv ↦ hv (by linarith))
    refine ⟨u₁ / u₂, div_ne_zero hu₁ hu₂, by field_simp [hu₂], ?_⟩
    rw [div_mul_eq_mul_div, eq_div_iff hu₂]
    linear_combination u₂ * hs₁ - u₁ * hs₂
  · have hs₂ : 3 * u₂ + v₂ ≠ 0 := fun h0 ↦ by
      rw [shinagawaParam_of_ne_zero hs₁, shinagawaParam_of_eq_zero h0] at heq
      exact OnePoint.coe_ne_infty _ heq
    rw [shinagawaParam_of_ne_zero hs₁, shinagawaParam_of_ne_zero hs₂, OnePoint.coe_eq_coe,
      div_eq_div_iff hs₁ hs₂] at heq
    refine ⟨(3 * u₁ + v₁) / (3 * u₂ + v₂), div_ne_zero hs₁ hs₂, ?_, ?_⟩
    · rw [div_mul_eq_mul_div, eq_div_iff hs₂]; linear_combination -heq / 2
    · rw [div_mul_eq_mul_div, eq_div_iff hs₂]; linear_combination 3 * heq / 2

/-- Every extended Euler-line parameter $\lambda \in \mathbb{R} \cup \{\infty\}$ is realized by a
nonzero pair of constant Shinagawa coefficients. -/
theorem shinagawaParam_surjective (lam : OnePoint ℝ) :
    ∃ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧ shinagawaParam u v = lam := by
  induction lam with
  | infty => exact ⟨1, -3, Or.inl one_ne_zero, shinagawaParam_eulerInfinity⟩
  | coe r =>
    refine ⟨1 - r, 3 * r - 1, ?_, shinagawaParam_one_sub_three_mul_sub_one r⟩
    by_contra h
    push Not at h
    linarith [h.1, h.2]

/-- Denominator-free equivalence between $\lambda = \frac{u + v}{3u + v}$ and
$\frac{u}{v} = \frac{1 - \lambda}{3\lambda - 1}$. -/
theorem shinagawa_mul_eq_iff_lambda (u v lam : ℝ) :
    u + v = lam * (3 * u + v) ↔ u * (3 * lam - 1) = v * (1 - lam) := by
  constructor <;> intro h <;> linarith

/-- Equivalence between $\frac{u + v}{3u + v} = \lambda$ and
$\frac{u}{v} = \frac{1 - \lambda}{3\lambda - 1}$ away from vanishing denominators. -/
theorem shinagawa_ratio_iff_lambda {u v lam : ℝ} (huv : 3 * u + v ≠ 0) (hv : v ≠ 0)
    (hlam : 3 * lam - 1 ≠ 0) :
    (u + v) / (3 * u + v) = lam ↔ u / v = (1 - lam) / (3 * lam - 1) := by
  rw [div_eq_iff huv, div_eq_div_iff hv hlam, mul_comm (1 - lam) v]
  exact shinagawa_mul_eq_iff_lambda u v lam

section EuclideanShinagawa
variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- Triangle center with constant Shinagawa coefficients $(u, v)$ attached to $(A, B, C)$ in $P$,
defined as `baryPoint A B C` with cyclic `shinagawaWeight u v` weights. -/
noncomputable def shinagawaCenter (A B C : P) (u v : ℝ) : P :=
  baryPoint A B C
    (shinagawaWeight u v (dist B C) (dist C A) (dist A B))
    (shinagawaWeight u v (dist C A) (dist A B) (dist B C))
    (shinagawaWeight u v (dist A B) (dist B C) (dist C A))

/-- Definitional unfolding of `EuclideanGeometry.shinagawaCenter`. -/
theorem shinagawaCenter_def (A B C : P) (u v : ℝ) :
    shinagawaCenter A B C u v =
      baryPoint A B C
        (shinagawaWeight u v (dist B C) (dist C A) (dist A B))
        (shinagawaWeight u v (dist C A) (dist A B) (dist B C))
        (shinagawaWeight u v (dist A B) (dist B C) (dist C A)) := by rfl

/-- Projective scaling invariance of `shinagawaCenter` in the constant Shinagawa pair $(u, v)$. -/
theorem shinagawaCenter_smul (A B C : P) {k : ℝ} (hk : k ≠ 0) (u v : ℝ) :
    shinagawaCenter A B C (k * u) (k * v) = shinagawaCenter A B C u v := by
  rw [shinagawaCenter_def, shinagawaCenter_def, shinagawaWeight_smul, shinagawaWeight_smul,
    shinagawaWeight_smul, baryPoint_smul A B C hk]

/-- Exact Euler-line displacement formula for any constant-Shinagawa center on an arbitrary
Euclidean triangle $T$: whenever $3u + v \ne 0$,
$X(u, v) -_{\mathrm{v}} O = \frac{u + v}{3u + v}(H -_{\mathrm{v}} O)$. -/
theorem shinagawaCenter_vsub_circumcenter (T : Affine.Triangle ℝ P) {u v : ℝ}
    (huv : 3 * u + v ≠ 0) :
    shinagawaCenter (T.points 0) (T.points 1) (T.points 2) u v -ᵥ T.circumcenter =
      ((u + v) / (3 * u + v)) • (T.orthocenter -ᵥ T.circumcenter) := by
  set A := T.points 0; set B := T.points 1; set C := T.points 2
  set O := T.circumcenter; set H := T.orthocenter
  set a := dist B C; set b := dist C A; set c := dist A B
  set S2 := doubleAreaSq a b c
  have hABC : AffineIndependent ℝ ![A, B, C] := triangle_affineIndependent T
  have hS2 : S2 ≠ 0 := (doubleAreaSq_dist_pos hABC).ne'
  have hwsum_eq : shinagawaWeight u v a b c + shinagawaWeight u v b c a +
      shinagawaWeight u v c a b = (3 * u + v) * S2 := shinagawaWeight_sum u v a b c
  have hwsum : shinagawaWeight u v a b c + shinagawaWeight u v b c a +
      shinagawaWeight u v c a b ≠ 0 := hwsum_eq ▸ mul_ne_zero huv hS2
  have hSyl : (A -ᵥ O) + (B -ᵥ O) + (C -ᵥ O) = H -ᵥ O := by
    have hG := baryPoint_vsub_right A B C O (by norm_num : (1 : ℝ) + 1 + 1 ≠ 0)
    rw [baryPoint_triangle_one_one_one T] at hG
    have hHO : H -ᵥ O = (3 : ℝ) • (T.centroid -ᵥ O) := orthocenter_vsub_circumcenter T
    rw [hHO, hG]
    norm_num
    module
  have hHsum_eq : innerFactorB A B C * innerFactorC A B C +
      innerFactorC A B C * innerFactorA A B C +
      innerFactorA A B C * innerFactorB A B C = S2 := by
    rw [← halfConwaySA_dist A B C, ← halfConwaySB_dist A B C, ← halfConwaySC_dist A B C,
      ← doubleAreaSq_eq_sum_mul_halfConway]
  have hHvec : (innerFactorB A B C * innerFactorC A B C) • (A -ᵥ O) +
      (innerFactorC A B C * innerFactorA A B C) • (B -ᵥ O) +
      (innerFactorA A B C * innerFactorB A B C) • (C -ᵥ O) = S2 • (H -ᵥ O) := by
    have hHb := baryPoint_vsub_right A B C O (hHsum_eq ▸ hS2)
    rw [← baryOrthocenter_def, baryOrthocenter_eq_orthocenter T, hHsum_eq] at hHb
    have hsc := congrArg (S2 • ·) hHb
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul] at hsc
    have hc (x : ℝ) : S2 * (S2⁻¹ * x) = x := by rw [← mul_assoc, mul_inv_cancel₀ hS2, one_mul]
    rw [hc, hc, hc] at hsc
    exact hsc.symm
  have hwa : shinagawaWeight u v a b c =
      u * S2 + v * (innerFactorB A B C * innerFactorC A B C) := by
    rw [shinagawaWeight_apply, halfConwaySB_dist, halfConwaySC_dist]
  have hwb : shinagawaWeight u v b c a =
      u * S2 + v * (innerFactorC A B C * innerFactorA A B C) := by
    rw [shinagawaWeight_apply, doubleAreaSq_cycle, halfConwaySB_cycle a b c,
      halfConwaySC_cycle a b c, halfConwaySC_dist A B C, halfConwaySA_dist A B C]
  have hwc : shinagawaWeight u v c a b =
      u * S2 + v * (innerFactorA A B C * innerFactorB A B C) := by
    rw [shinagawaWeight_apply, doubleAreaSq_cycle, doubleAreaSq_cycle,
      halfConwaySB_cycle b c a, halfConwaySC_cycle a b c,
      halfConwaySC_cycle b c a, halfConwaySA_cycle a b c,
      halfConwaySA_dist A B C, halfConwaySB_dist A B C]
  have hXvec : ((3 * u + v) * S2) • (shinagawaCenter A B C u v -ᵥ O) =
      ((u + v) * S2) • (H -ᵥ O) := by
    have hXb := baryPoint_vsub_right A B C O hwsum
    rw [← shinagawaCenter_def, hwsum_eq] at hXb
    have hsc := congrArg (((3 * u + v) * S2) • ·) hXb
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul] at hsc
    have hc (x : ℝ) : (3 * u + v) * S2 * (((3 * u + v) * S2)⁻¹ * x) = x := by
      rw [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero huv hS2), one_mul]
    rw [hc, hc, hc, hwa, hwb, hwc] at hsc
    calc ((3 * u + v) * S2) • (shinagawaCenter A B C u v -ᵥ O)
        = (u * S2) • ((A -ᵥ O) + (B -ᵥ O) + (C -ᵥ O)) +
            v • ((innerFactorB A B C * innerFactorC A B C) • (A -ᵥ O) +
              (innerFactorC A B C * innerFactorA A B C) • (B -ᵥ O) +
              (innerFactorA A B C * innerFactorB A B C) • (C -ᵥ O)) := by
            rw [hsc]; module
      _ = (u * S2) • (H -ᵥ O) + v • (S2 • (H -ᵥ O)) := by rw [hSyl, hHvec]
      _ = ((u + v) * S2) • (H -ᵥ O) := by module
  have hinv := congrArg ((((3 * u + v) * S2)⁻¹) • ·) hXvec
  rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero huv hS2), one_smul, smul_smul] at hinv
  rw [hinv]
  congr 1
  field_simp [huv, hS2]

/-- Constant Shinagawa coefficients $(1, 0)$ yield the centroid $X_2$ (`T.centroid`). -/
theorem shinagawaCenter_centroid (T : Affine.Triangle ℝ P) :
    shinagawaCenter (T.points 0) (T.points 1) (T.points 2) 1 0 = T.centroid := by
  apply eq_of_vsub_eq_zero
  rw [← vsub_sub_vsub_cancel_right _ _ T.circumcenter,
    shinagawaCenter_vsub_circumcenter T (by norm_num), orthocenter_vsub_circumcenter T,
    smul_smul]
  norm_num

/-- Constant Shinagawa coefficients $(1, -1)$ yield the circumcenter $X_3$ (`T.circumcenter`). -/
theorem shinagawaCenter_circumcenter (T : Affine.Triangle ℝ P) :
    shinagawaCenter (T.points 0) (T.points 1) (T.points 2) 1 (-1) = T.circumcenter := by
  apply eq_of_vsub_eq_zero
  rw [shinagawaCenter_vsub_circumcenter T (by norm_num)]
  norm_num

/-- Constant Shinagawa coefficients $(0, 1)$ yield the orthocenter $X_4$ (`T.orthocenter`). -/
theorem shinagawaCenter_orthocenter (T : Affine.Triangle ℝ P) :
    shinagawaCenter (T.points 0) (T.points 1) (T.points 2) 0 1 = T.orthocenter := by
  apply eq_of_vsub_eq_zero
  rw [← vsub_sub_vsub_cancel_right _ _ T.circumcenter,
    shinagawaCenter_vsub_circumcenter T (by norm_num)]
  norm_num

/-- Constant Shinagawa coefficients $(1, 1)$ yield the nine-point center $X_5$, the midpoint of
`T.circumcenter` and `T.orthocenter`. -/
theorem shinagawaCenter_ninePointCenter (T : Affine.Triangle ℝ P) :
    shinagawaCenter (T.points 0) (T.points 1) (T.points 2) 1 1 =
      midpoint ℝ T.circumcenter T.orthocenter := by
  apply eq_of_vsub_eq_zero
  rw [← vsub_sub_vsub_cancel_right _ _ T.circumcenter,
    shinagawaCenter_vsub_circumcenter T (by norm_num),
    midpoint_vsub_left, invOf_eq_inv]
  norm_num

/-- Constant Shinagawa coefficients $(1, -2)$ yield the de Longchamps point $X_{20}$, the
reflection of `T.orthocenter` across `T.circumcenter`. -/
theorem shinagawaCenter_deLongchamps (T : Affine.Triangle ℝ P) :
    shinagawaCenter (T.points 0) (T.points 1) (T.points 2) 1 (-2) =
      (2 : ℝ) • (T.circumcenter -ᵥ T.orthocenter) +ᵥ T.orthocenter := by
  apply eq_of_vsub_eq_zero
  rw [← vsub_sub_vsub_cancel_right _ _ T.circumcenter,
    shinagawaCenter_vsub_circumcenter T (by norm_num), vadd_vsub_assoc,
    ← neg_vsub_eq_vsub_rev T.orthocenter T.circumcenter, smul_neg]
  have hscalar : ((1 : ℝ) + -2) / (3 * 1 + -2) = -1 := by norm_num
  rw [hscalar]
  module

end EuclideanShinagawa

section VectorSpaceShinagawa
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- When a Euclidean triangle has circumcenter at the origin (`T.circumcenter = 0`) and
$3u + v \ne 0$, its constant-Shinagawa center equals $\frac{u + v}{3u + v} \cdot H$. -/
theorem shinagawaCenter_eq_smul_orthocenter {T : Affine.Triangle ℝ V}
    (hO : T.circumcenter = 0) {u v : ℝ} (huv : 3 * u + v ≠ 0) :
    shinagawaCenter (T.points 0) (T.points 1) (T.points 2) u v =
      ((u + v) / (3 * u + v)) • T.orthocenter := by
  simpa only [hO, vsub_eq_sub, sub_zero] using shinagawaCenter_vsub_circumcenter T huv

/-- For a non-equilateral triangle with circumcenter at the origin and $3u + v \ne 0$, a real
scalar $\lambda$ satisfies $X(u, v) = \lambda H$ if and only if $\lambda = \frac{u + v}{3u + v}$. -/
theorem shinagawaCenter_eq_smul_orthocenter_iff {T : Affine.Triangle ℝ V}
    (hO : T.circumcenter = 0) (hT : ¬ T.Equilateral) {u v : ℝ} (huv : 3 * u + v ≠ 0)
    (lam : ℝ) :
    shinagawaCenter (T.points 0) (T.points 1) (T.points 2) u v = lam • T.orthocenter ↔
      lam = (u + v) / (3 * u + v) := by
  have hHne : T.orthocenter ≠ 0 := by
    intro hH0
    have hGO : T.centroid ≠ T.circumcenter :=
      mt T.centroid_eq_circumcenter_iff_equilateral.mp hT
    have h3 : (3 : ℝ) • (T.centroid -ᵥ T.circumcenter) = 0 := by
      rw [← orthocenter_vsub_circumcenter T, hH0, hO, vsub_self]
    exact hGO (vsub_eq_zero_iff_eq.mp ((smul_eq_zero.mp h3).resolve_left (by norm_num)))
  rw [shinagawaCenter_eq_smul_orthocenter hO huv]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hsub : (lam - (u + v) / (3 * u + v)) • T.orthocenter = 0 := by
    rw [sub_smul, sub_eq_zero]; exact h.symm
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hHne)

/-- Euler-line conversion formula on a centered non-equilateral triangle: when `T.circumcenter = 0`,
`¬ T.Equilateral`, and $3u + v \ne 0$, there exists a unique scalar $\lambda \in \mathbb{R}$ such
that $X(u, v) = \lambda H$, and this scalar equals $\frac{u + v}{3u + v}$. -/
theorem shinagawaCenter_unit_circle {T : Affine.Triangle ℝ V}
    (hO : T.circumcenter = 0) (hT : ¬ T.Equilateral) {u v : ℝ} (huv : 3 * u + v ≠ 0) :
    (∃! lam : ℝ,
      shinagawaCenter (T.points 0) (T.points 1) (T.points 2) u v = lam • T.orthocenter) ∧
      shinagawaCenter (T.points 0) (T.points 1) (T.points 2) u v =
        ((u + v) / (3 * u + v)) • T.orthocenter := by
  refine ⟨⟨(u + v) / (3 * u + v), shinagawaCenter_eq_smul_orthocenter hO huv,
      fun lam hlam ↦ (shinagawaCenter_eq_smul_orthocenter_iff hO hT huv lam).mp hlam⟩,
    shinagawaCenter_eq_smul_orthocenter hO huv⟩

end VectorSpaceShinagawa
end Shinagawa

section FivePointCircumconic

/-- Homogeneous barycentric quadratic form
$\sum_{\mathrm{cyc}} f r x y (e p - d q)$ of the circumconic through the triangle vertices and
two points $(d : e : f)$ and $(p : q : r)$. -/
def fivePointCircumconicForm (d e f p q r x y z : ℝ) : ℝ :=
  f * r * x * y * (e * p - d * q) +
    d * p * y * z * (f * q - e * r) +
    e * q * z * x * (d * r - f * p)

/-- Definitional function-level unfolding of `EuclideanGeometry.fivePointCircumconicForm`. -/
theorem fivePointCircumconicForm_def :
    fivePointCircumconicForm = fun d e f p q r x y z : ℝ ↦
      f * r * x * y * (e * p - d * q) +
        d * p * y * z * (f * q - e * r) +
        e * q * z * x * (d * r - f * p) := by rfl

/-- Pointwise evaluation of `EuclideanGeometry.fivePointCircumconicForm`. -/
@[simp, grind =] theorem fivePointCircumconicForm_apply (d e f p q r x y z : ℝ) :
    fivePointCircumconicForm d e f p q r x y z =
      f * r * x * y * (e * p - d * q) +
        d * p * y * z * (f * q - e * r) +
        e * q * z * x * (d * r - f * p) := by rfl

/-- Symmetric $3 \times 3$ barycentric conic matrix whose quadratic form is
$2 \cdot \mathrm{fivePointCircumconicForm}(d, e, f, p, q, r; x, y, z)$. -/
def fivePointCircumconicMatrix (d e f p q r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let c₀₁ := f * r * (e * p - d * q)
  let c₁₂ := d * p * (f * q - e * r)
  let c₀₂ := e * q * (d * r - f * p)
  Matrix.of ![![0, c₀₁, c₀₂], ![c₀₁, 0, c₁₂], ![c₀₂, c₁₂, 0]]

/-- Definitional unfolding of `EuclideanGeometry.fivePointCircumconicMatrix`. -/
theorem fivePointCircumconicMatrix_def (d e f p q r : ℝ) :
    fivePointCircumconicMatrix d e f p q r =
      Matrix.of
        ![![0, f * r * (e * p - d * q), e * q * (d * r - f * p)],
          ![f * r * (e * p - d * q), 0, d * p * (f * q - e * r)],
          ![e * q * (d * r - f * p), d * p * (f * q - e * r), 0]] := by rfl

/-- Diagonal `(0, 0)` entry of `fivePointCircumconicMatrix` vanishes. -/
@[simp, grind =] theorem fivePointCircumconicMatrix_zero_zero (d e f p q r : ℝ) :
    fivePointCircumconicMatrix d e f p q r 0 0 = 0 := by rfl

/-- Diagonal `(1, 1)` entry of `fivePointCircumconicMatrix` vanishes. -/
@[simp, grind =] theorem fivePointCircumconicMatrix_one_one (d e f p q r : ℝ) :
    fivePointCircumconicMatrix d e f p q r 1 1 = 0 := by rfl

/-- Diagonal `(2, 2)` entry of `fivePointCircumconicMatrix` vanishes. -/
@[simp, grind =] theorem fivePointCircumconicMatrix_two_two (d e f p q r : ℝ) :
    fivePointCircumconicMatrix d e f p q r 2 2 = 0 := by rfl

/-- Off-diagonal `(0, 1)` entry of `fivePointCircumconicMatrix`. -/
@[simp, grind =] theorem fivePointCircumconicMatrix_zero_one (d e f p q r : ℝ) :
    fivePointCircumconicMatrix d e f p q r 0 1 = f * r * (e * p - d * q) := by rfl

/-- Off-diagonal `(1, 0)` entry of `fivePointCircumconicMatrix`. -/
@[simp, grind =] theorem fivePointCircumconicMatrix_one_zero (d e f p q r : ℝ) :
    fivePointCircumconicMatrix d e f p q r 1 0 = f * r * (e * p - d * q) := by rfl

/-- Off-diagonal `(1, 2)` entry of `fivePointCircumconicMatrix`. -/
@[simp, grind =] theorem fivePointCircumconicMatrix_one_two (d e f p q r : ℝ) :
    fivePointCircumconicMatrix d e f p q r 1 2 = d * p * (f * q - e * r) := by rfl

/-- Off-diagonal `(2, 1)` entry of `fivePointCircumconicMatrix`. -/
@[simp, grind =] theorem fivePointCircumconicMatrix_two_one (d e f p q r : ℝ) :
    fivePointCircumconicMatrix d e f p q r 2 1 = d * p * (f * q - e * r) := by rfl

/-- Off-diagonal `(0, 2)` entry of `fivePointCircumconicMatrix`. -/
@[simp, grind =] theorem fivePointCircumconicMatrix_zero_two (d e f p q r : ℝ) :
    fivePointCircumconicMatrix d e f p q r 0 2 = e * q * (d * r - f * p) := by rfl

/-- Off-diagonal `(2, 0)` entry of `fivePointCircumconicMatrix`. -/
@[simp, grind =] theorem fivePointCircumconicMatrix_two_zero (d e f p q r : ℝ) :
    fivePointCircumconicMatrix d e f p q r 2 0 = e * q * (d * r - f * p) := by rfl

/-- `fivePointCircumconicMatrix` is symmetric. -/
theorem fivePointCircumconicMatrix_isSymm (d e f p q r : ℝ) :
    (fivePointCircumconicMatrix d e f p q r).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Quadratic form evaluation of `fivePointCircumconicMatrix`. -/
theorem dotProduct_fivePointCircumconicMatrix_mulVec (d e f p q r x y z : ℝ) :
    dotProduct ![x, y, z] ((fivePointCircumconicMatrix d e f p q r).mulVec ![x, y, z]) =
      2 * fivePointCircumconicForm d e f p q r x y z := by
  simp only [fivePointCircumconicMatrix_def, fivePointCircumconicForm_apply, mulVec, dotProduct,
    Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val]
  ring

/-- A homogeneous barycentric triple $(x, y, z)$ lies on `fivePointCircumconicMatrix d e f p q r`
if and only if `fivePointCircumconicForm d e f p q r x y z = 0`. -/
theorem isOnConic_fivePointCircumconicMatrix_iff (d e f p q r x y z : ℝ) :
    IsOnConic (fivePointCircumconicMatrix d e f p q r) ![x, y, z] ↔
      fivePointCircumconicForm d e f p q r x y z = 0 := by
  rw [isOnConic_iff, dotProduct_fivePointCircumconicMatrix_mulVec, mul_eq_zero]
  simp

/-- The first reference vertex `![1, 0, 0]` lies on `fivePointCircumconicMatrix`. -/
theorem isOnConic_fivePointCircumconicMatrix_zero (d e f p q r : ℝ) :
    IsOnConic (fivePointCircumconicMatrix d e f p q r) ![1, 0, 0] := by
  rw [isOnConic_fivePointCircumconicMatrix_iff, fivePointCircumconicForm_apply]; ring

/-- The second reference vertex `![0, 1, 0]` lies on `fivePointCircumconicMatrix`. -/
theorem isOnConic_fivePointCircumconicMatrix_one (d e f p q r : ℝ) :
    IsOnConic (fivePointCircumconicMatrix d e f p q r) ![0, 1, 0] := by
  rw [isOnConic_fivePointCircumconicMatrix_iff, fivePointCircumconicForm_apply]; ring

/-- The third reference vertex `![0, 0, 1]` lies on `fivePointCircumconicMatrix`. -/
theorem isOnConic_fivePointCircumconicMatrix_two (d e f p q r : ℝ) :
    IsOnConic (fivePointCircumconicMatrix d e f p q r) ![0, 0, 1] := by
  rw [isOnConic_fivePointCircumconicMatrix_iff, fivePointCircumconicForm_apply]; ring

/-- The point `![d, e, f]` lies on `fivePointCircumconicMatrix d e f p q r`. -/
theorem isOnConic_fivePointCircumconicMatrix_first (d e f p q r : ℝ) :
    IsOnConic (fivePointCircumconicMatrix d e f p q r) ![d, e, f] := by
  rw [isOnConic_fivePointCircumconicMatrix_iff, fivePointCircumconicForm_apply]; ring

/-- The point `![p, q, r]` lies on `fivePointCircumconicMatrix d e f p q r`. -/
theorem isOnConic_fivePointCircumconicMatrix_second (d e f p q r : ℝ) :
    IsOnConic (fivePointCircumconicMatrix d e f p q r) ![p, q, r] := by
  rw [isOnConic_fivePointCircumconicMatrix_iff, fivePointCircumconicForm_apply]; ring

/-- All five homogeneous points $(1, 0, 0)$, $(0, 1, 0)$, $(0, 0, 1)$, $(d, e, f)$, and
$(p, q, r)$ lie on `fivePointCircumconicMatrix d e f p q r`. -/
theorem isOnConic_fivePointCircumconicMatrix_fivePoints (d e f p q r : ℝ) :
    IsOnConic (fivePointCircumconicMatrix d e f p q r) ![1, 0, 0] ∧
      IsOnConic (fivePointCircumconicMatrix d e f p q r) ![0, 1, 0] ∧
      IsOnConic (fivePointCircumconicMatrix d e f p q r) ![0, 0, 1] ∧
      IsOnConic (fivePointCircumconicMatrix d e f p q r) ![d, e, f] ∧
      IsOnConic (fivePointCircumconicMatrix d e f p q r) ![p, q, r] :=
  ⟨isOnConic_fivePointCircumconicMatrix_zero d e f p q r,
    isOnConic_fivePointCircumconicMatrix_one d e f p q r,
    isOnConic_fivePointCircumconicMatrix_two d e f p q r,
    isOnConic_fivePointCircumconicMatrix_first d e f p q r,
    isOnConic_fivePointCircumconicMatrix_second d e f p q r⟩

/-- Whenever $(d, e, f)$ and $(p, q, r)$ have nonzero coordinates and are not proportional,
`fivePointCircumconicMatrix d e f p q r` is nonzero. -/
theorem fivePointCircumconicMatrix_ne_zero {d e f p q r : ℝ}
    (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hnp : ¬(e * p = d * q ∧ f * q = e * r ∧ d * r = f * p)) :
    fivePointCircumconicMatrix d e f p q r ≠ 0 := by
  intro hzero
  have h01 : f * r * (e * p - d * q) = 0 := by
    have := congrFun (congrFun hzero 0) 1
    simpa [fivePointCircumconicMatrix_def] using this
  have h12 : d * p * (f * q - e * r) = 0 := by
    have := congrFun (congrFun hzero 1) 2
    simpa [fivePointCircumconicMatrix_def] using this
  have h02 : e * q * (d * r - f * p) = 0 := by
    have := congrFun (congrFun hzero 0) 2
    simpa [fivePointCircumconicMatrix_def] using this
  exact hnp
    ⟨sub_eq_zero.mp ((mul_eq_zero.mp h01).resolve_left (mul_ne_zero hf hr)),
      sub_eq_zero.mp ((mul_eq_zero.mp h12).resolve_left (mul_ne_zero hd hp)),
      sub_eq_zero.mp ((mul_eq_zero.mp h02).resolve_left (mul_ne_zero he hq))⟩

/-- Uniqueness of the five-point circumconic up to scalar multiplication: for nonzero,
non-proportional triples $(d, e, f)$ and $(p, q, r)$, every circumconic
$\alpha y z + \beta z x + \gamma x y = 0$ passing through $(d, e, f)$ and $(p, q, r)$ is a unique
scalar multiple of `fivePointCircumconicForm d e f p q r`. -/
theorem fivePointCircumconic_unique {d e f p q r α β γ : ℝ}
    (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hnp : ¬(e * p = d * q ∧ f * q = e * r ∧ d * r = f * p))
    (hD : α * e * f + β * f * d + γ * d * e = 0)
    (hX : α * q * r + β * r * p + γ * p * q = 0) :
    ∃! c : ℝ,
      α = c * (d * p * (f * q - e * r)) ∧
      β = c * (e * q * (d * r - f * p)) ∧
      γ = c * (f * r * (e * p - d * q)) := by
  set A₀ := d * p * (f * q - e * r)
  set B₀ := e * q * (d * r - f * p)
  set C₀ := f * r * (e * p - d * q)
  have hAB : A₀ * β = B₀ * α := by
    linear_combination p * q * hD - d * e * hX
  have hBC : B₀ * γ = C₀ * β := by
    linear_combination q * r * hD - e * f * hX
  have hCA : C₀ * α = A₀ * γ := by
    linear_combination r * p * hD - f * d * hX
  have hnotall : A₀ ≠ 0 ∨ B₀ ≠ 0 ∨ C₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    rcases hall with ⟨hA, hB, hC⟩
    exact hnp
      ⟨sub_eq_zero.mp ((mul_eq_zero.mp hC).resolve_left (mul_ne_zero hf hr)),
        sub_eq_zero.mp ((mul_eq_zero.mp hA).resolve_left (mul_ne_zero hd hp)),
        sub_eq_zero.mp ((mul_eq_zero.mp hB).resolve_left (mul_ne_zero he hq))⟩
  have huniq (c₁ c₂ : ℝ) (h1 : α = c₁ * A₀ ∧ β = c₁ * B₀ ∧ γ = c₁ * C₀)
      (h2 : α = c₂ * A₀ ∧ β = c₂ * B₀ ∧ γ = c₂ * C₀) : c₁ = c₂ := by
    rcases hnotall with hA | hB | hC
    · exact mul_right_cancel₀ hA (h1.1.symm.trans h2.1)
    · exact mul_right_cancel₀ hB (h1.2.1.symm.trans h2.2.1)
    · exact mul_right_cancel₀ hC (h1.2.2.symm.trans h2.2.2)
  rcases hnotall with hA | hB | hC
  · refine ⟨α / A₀, ⟨by field_simp [hA], ?_, ?_⟩, fun c hc ↦ huniq c (α / A₀) hc
      ⟨by field_simp [hA], by rw [div_mul_eq_mul_div, eq_div_iff hA]; linear_combination hAB,
        by rw [div_mul_eq_mul_div, eq_div_iff hA]; linear_combination -hCA⟩⟩
    · rw [div_mul_eq_mul_div, eq_div_iff hA]; linear_combination hAB
    · rw [div_mul_eq_mul_div, eq_div_iff hA]; linear_combination -hCA
  · refine ⟨β / B₀, ⟨?_, by field_simp [hB], ?_⟩, fun c hc ↦ huniq c (β / B₀) hc
      ⟨by rw [div_mul_eq_mul_div, eq_div_iff hB]; linear_combination -hAB, by field_simp [hB],
        by rw [div_mul_eq_mul_div, eq_div_iff hB]; linear_combination hBC⟩⟩
    · rw [div_mul_eq_mul_div, eq_div_iff hB]; linear_combination -hAB
    · rw [div_mul_eq_mul_div, eq_div_iff hB]; linear_combination hBC
  · refine ⟨γ / C₀, ⟨?_, ?_, by field_simp [hC]⟩, fun c hc ↦ huniq c (γ / C₀) hc
      ⟨by rw [div_mul_eq_mul_div, eq_div_iff hC]; linear_combination hCA,
        by rw [div_mul_eq_mul_div, eq_div_iff hC]; linear_combination -hBC, by field_simp [hC]⟩⟩
    · rw [div_mul_eq_mul_div, eq_div_iff hC]; linear_combination hCA
    · rw [div_mul_eq_mul_div, eq_div_iff hC]; linear_combination -hBC

/-- Pointwise quadratic-form uniqueness of the five-point circumconic. -/
theorem fivePointCircumconic_form_unique {d e f p q r α β γ : ℝ}
    (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hnp : ¬(e * p = d * q ∧ f * q = e * r ∧ d * r = f * p))
    (hD : α * e * f + β * f * d + γ * d * e = 0)
    (hX : α * q * r + β * r * p + γ * p * q = 0) :
    ∃! c : ℝ, ∀ x y z : ℝ,
      α * y * z + β * z * x + γ * x * y = c * fivePointCircumconicForm d e f p q r x y z := by
  obtain ⟨c, ⟨hα, hβ, hγ⟩, huniq⟩ :=
    fivePointCircumconic_unique hd he hf hp hq hr hnp hD hX
  refine ⟨c, fun x y z ↦ ?_, fun c' hc' ↦ huniq c' ⟨?_, ?_, ?_⟩⟩
  · rw [fivePointCircumconicForm_apply, hα, hβ, hγ]; ring
  · have h := hc' 0 1 1; rw [fivePointCircumconicForm_apply] at h; linarith
  · have h := hc' 1 0 1; rw [fivePointCircumconicForm_apply] at h; linarith
  · have h := hc' 1 1 0; rw [fivePointCircumconicForm_apply] at h; linarith

/-- Matrix-level uniqueness of the five-point circumconic: every symmetric $3 \times 3$ matrix
passing through the three coordinate vertices, $(d, e, f)$, and $(p, q, r)$ is a unique scalar
multiple of `fivePointCircumconicMatrix d e f p q r`. -/
theorem fivePointCircumconicMatrix_unique {d e f p q r : ℝ}
    (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hnp : ¬(e * p = d * q ∧ f * q = e * r ∧ d * r = f * p))
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hMsym : M.IsSymm)
    (h0 : IsOnConic M ![1, 0, 0]) (h1 : IsOnConic M ![0, 1, 0]) (h2 : IsOnConic M ![0, 0, 1])
    (hD : IsOnConic M ![d, e, f]) (hX : IsOnConic M ![p, q, r]) :
    ∃! c : ℝ, M = c • fivePointCircumconicMatrix d e f p q r := by
  have hs : ∀ i j, M j i = M i j := fun i j ↦ congrFun (congrFun hMsym i) j
  have hM00 : M 0 0 = 0 := by
    simpa [isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three] using h0
  have hM11 : M 1 1 = 0 := by
    simpa [isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three] using h1
  have hM22 : M 2 2 = 0 := by
    simpa [isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three] using h2
  have hquad : ∀ x y z : ℝ, IsOnConic M ![x, y, z] →
      M 1 2 * y * z + M 0 2 * z * x + M 0 1 * x * y = 0 := fun x y z h ↦ by
    rw [isOnConic_iff] at h
    simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val] at h
    rw [hM00, hM11, hM22, hs 0 1, hs 0 2, hs 1 2] at h
    linarith
  obtain ⟨c, ⟨hα, hβ, hγ⟩, huniq⟩ := fivePointCircumconic_unique hd he hf hp hq hr hnp
    (hquad d e f hD) (hquad p q r hX)
  refine ⟨c, ?_, fun c' hc' ↦ huniq c' ⟨?_, ?_, ?_⟩⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [fivePointCircumconicMatrix_def, hM00, hM11, hM22, hs 0 1, hs 0 2, hs 1 2, hα, hβ, hγ]
  · have := congrFun (congrFun hc' 1) 2
    simpa [fivePointCircumconicMatrix_def] using this
  · have := congrFun (congrFun hc' 0) 2
    simpa [fivePointCircumconicMatrix_def] using this
  · have := congrFun (congrFun hc' 0) 1
    simpa [fivePointCircumconicMatrix_def] using this

section PlanarCartesianBridge

/-- $3 \times 3$ change-of-coordinates matrix whose columns are `affineToProj A`, `affineToProj B`,
`affineToProj C`, mapping barycentric weights $(w_0, w_1, w_2)$ to homogeneous Cartesian
coordinates. -/
def baryToProjMatrix (A B C : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 3) (Fin 3) ℝ :=
  (Matrix.of ![affineToProj A, affineToProj B, affineToProj C])ᵀ

/-- Definitional unfolding of `EuclideanGeometry.baryToProjMatrix`. -/
theorem baryToProjMatrix_def (A B C : EuclideanSpace ℝ (Fin 2)) :
    baryToProjMatrix A B C =
      (Matrix.of ![affineToProj A, affineToProj B, affineToProj C])ᵀ := by rfl

/-- For an affinely independent planar triangle $(A, B, C)$, `baryToProjMatrix A B C` has nonzero
determinant. -/
theorem baryToProjMatrix_det_ne_zero {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) : (baryToProjMatrix A B C).det ≠ 0 := by
  rw [baryToProjMatrix_def, Matrix.det_transpose]
  intro hdet
  have hcol : Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) :=
    (affineToProj_det_eq_zero_iff_collinear A B C).mp hdet
  rcases (collinear_iff_of_mem (Set.mem_insert A _)).mp hcol with ⟨v, hv⟩
  obtain ⟨tb, htb⟩ := hv B (Set.mem_insert_of_mem A (Set.mem_insert B _))
  obtain ⟨tc, htc⟩ := hv C (Set.mem_insert_of_mem A (Set.mem_insert_of_mem B (Set.mem_singleton C)))
  have hB : B -ᵥ A = tb • v := by rw [htb, vadd_vsub]
  have hC : C -ᵥ A = tc • v := by rw [htc, vadd_vsub]
  have htb0 : tb ≠ 0 := fun h0 ↦ by
    have hBA : B = A := vsub_eq_zero_iff_eq.mp (by rw [hB, h0, zero_smul])
    exact h.injective.ne (by decide : (1 : Fin 3) ≠ 0) hBA
  have hdep := Fintype.linearIndependent_iff.mp
    (affineIndependent_fin_three_iff_linearIndependent_vsub.mp h) ![tc, -tb]
  have hsum : (∑ i : Fin 2, ![tc, -tb] i • ![B -ᵥ A, C -ᵥ A] i) = 0 := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hB, hC, smul_smul]
    rw [show tc * tb = tb * tc from mul_comm tc tb, neg_mul, neg_smul, add_neg_cancel]
  have h1 := hdep hsum 1
  simp [htb0] at h1

/-- `baryToProjMatrix A B C` sends the orthogonal-projection barycentric coordinates of any
$X \in \mathbb{R}^2$ to `affineToProj X`. -/
theorem baryToProjMatrix_mulVec_orthBaryCoord {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) (X : EuclideanSpace ℝ (Fin 2)) :
    (baryToProjMatrix A B C).mulVec
      ![orthBaryCoord h 0 X, orthBaryCoord h 1 X, orthBaryCoord h 2 X] = affineToProj X := by
  have hsum : orthBaryCoord h 0 X + orthBaryCoord h 1 X + orthBaryCoord h 2 X = 1 := by
    simpa only [Fin.sum_univ_three, add_assoc] using sum_orthBaryCoord h X
  have htot : affineSpan ℝ (Set.range ![A, B, C]) = ⊤ :=
    (h.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr (by simp)
  have hXmem : X ∈ affineSpan ℝ (Set.range ![A, B, C]) :=
    htot ▸ AffineSubspace.mem_top ℝ _ X
  have hrec : baryPoint A B C (orthBaryCoord h 0 X) (orthBaryCoord h 1 X)
      (orthBaryCoord h 2 X) = X := by
    rw [baryPoint_orthBaryCoord h X, triangleOrthProj_of_mem_affineSpan A B C hXmem]
  have hlin : (orthBaryCoord h 0 X) • A + (orthBaryCoord h 1 X) • B +
      (orthBaryCoord h 2 X) • C = X := by
    have h1 := smul_baryPoint A B C (hsum ▸ one_ne_zero)
    rw [hsum, one_smul, hrec] at h1
    exact h1.symm
  ext i
  fin_cases i
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hlin
    simp only [Fin.zero_eta, Fin.isValue, baryToProjMatrix_def, mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val,
      affineToProj_zero]
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_comm] using h0
  · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hlin
    simp only [Fin.mk_one, Fin.isValue, baryToProjMatrix_def, mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val,
      affineToProj_one]
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_comm] using h1
  · simp only [Fin.reduceFinMk, Fin.isValue, baryToProjMatrix_def, mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val,
      affineToProj_two, one_mul]
    linarith

/-- Inverse change-of-coordinates matrix mapping homogeneous Cartesian coordinates `affineToProj X`
to barycentric coordinates relative to $(A, B, C)$ in $\mathbb{R}^2$. -/
noncomputable def projToBaryMatrix (A B C : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (baryToProjMatrix A B C)⁻¹

/-- Definitional unfolding of `EuclideanGeometry.projToBaryMatrix`. -/
theorem projToBaryMatrix_def (A B C : EuclideanSpace ℝ (Fin 2)) :
    projToBaryMatrix A B C = (baryToProjMatrix A B C)⁻¹ := by rfl

/-- For an affinely independent planar triangle $(A, B, C)$, `projToBaryMatrix A B C` has nonzero
determinant. -/
theorem projToBaryMatrix_det_ne_zero {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) : (projToBaryMatrix A B C).det ≠ 0 := by
  rw [projToBaryMatrix_def, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  exact inv_ne_zero (baryToProjMatrix_det_ne_zero h)

/-- `projToBaryMatrix A B C` maps `affineToProj X` to the barycentric coordinate vector
`![orthBaryCoord h 0 X, orthBaryCoord h 1 X, orthBaryCoord h 2 X]` for every
$X \in \mathbb{R}^2$. -/
theorem projToBaryMatrix_mulVec_affineToProj {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) (X : EuclideanSpace ℝ (Fin 2)) :
    (projToBaryMatrix A B C).mulVec (affineToProj X) =
      ![orthBaryCoord h 0 X, orthBaryCoord h 1 X, orthBaryCoord h 2 X] := by
  rw [← baryToProjMatrix_mulVec_orthBaryCoord h X, projToBaryMatrix_def, mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (baryToProjMatrix_det_ne_zero h)), one_mulVec]

/-- Congruence bridge converting a $3 \times 3$ barycentric conic matrix `M` relative to a planar
triangle $(A, B, C)$ into its homogeneous Cartesian conic matrix
$T^\top M T$ where $T = \mathrm{projToBaryMatrix}(A, B, C)$. -/
noncomputable def baryConicToCartesianMatrix (A B C : EuclideanSpace ℝ (Fin 2))
    (M : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (projToBaryMatrix A B C)ᵀ * M * projToBaryMatrix A B C

/-- Definitional unfolding of `EuclideanGeometry.baryConicToCartesianMatrix`. -/
theorem baryConicToCartesianMatrix_def (A B C : EuclideanSpace ℝ (Fin 2))
    (M : Matrix (Fin 3) (Fin 3) ℝ) :
    baryConicToCartesianMatrix A B C M =
      (projToBaryMatrix A B C)ᵀ * M * projToBaryMatrix A B C := by rfl

/-- `baryConicToCartesianMatrix` preserves matrix symmetry. -/
theorem baryConicToCartesianMatrix_isSymm (A B C : EuclideanSpace ℝ (Fin 2))
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm) :
    (baryConicToCartesianMatrix A B C M).IsSymm := by
  rw [baryConicToCartesianMatrix_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hM.eq, Matrix.mul_assoc]

/-- On an affinely independent planar triangle $(A, B, C)$, the Cartesian conic matrix is nonzero
if and only if the barycentric conic matrix is nonzero. -/
theorem baryConicToCartesianMatrix_ne_zero_iff {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    baryConicToCartesianMatrix A B C M ≠ 0 ↔ M ≠ 0 := by
  have hinv : projToBaryMatrix A B C * baryToProjMatrix A B C = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (baryToProjMatrix_det_ne_zero h))
  refine not_congr ⟨fun hzero ↦ ?_, fun hzero ↦ by
    rw [baryConicToCartesianMatrix_def, hzero, Matrix.mul_zero, Matrix.zero_mul]⟩
  have hrec : (baryToProjMatrix A B C)ᵀ * baryConicToCartesianMatrix A B C M *
      baryToProjMatrix A B C = M := by
    rw [baryConicToCartesianMatrix_def]
    calc (baryToProjMatrix A B C)ᵀ * ((projToBaryMatrix A B C)ᵀ * M * projToBaryMatrix A B C) *
          baryToProjMatrix A B C
        = (projToBaryMatrix A B C * baryToProjMatrix A B C)ᵀ * M *
            (projToBaryMatrix A B C * baryToProjMatrix A B C) := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = M := by rw [hinv, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  rw [hzero, Matrix.mul_zero, Matrix.zero_mul] at hrec
  exact hrec.symm

/-- On an affinely independent planar triangle $(A, B, C)$, the Cartesian conic matrix is
nonsingular if and only if the barycentric conic matrix is nonsingular. -/
theorem baryConicToCartesianMatrix_det_ne_zero_iff {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (baryConicToCartesianMatrix A B C M).det ≠ 0 ↔ M.det ≠ 0 := by
  rw [baryConicToCartesianMatrix_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have hT := projToBaryMatrix_det_ne_zero h
  simp [hT]

/-- Point incidence equivalence between a barycentric conic matrix `M` and its Cartesian image
`baryConicToCartesianMatrix A B C M` for every point $X \in \mathbb{R}^2$. -/
theorem isOnConic_baryConicToCartesianMatrix_iff {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) (M : Matrix (Fin 3) (Fin 3) ℝ)
    (X : EuclideanSpace ℝ (Fin 2)) :
    IsOnConic (baryConicToCartesianMatrix A B C M) (affineToProj X) ↔
      IsOnConic M ![orthBaryCoord h 0 X, orthBaryCoord h 1 X, orthBaryCoord h 2 X] := by
  rw [baryConicToCartesianMatrix_def, ← isOnConic_mulVec, projToBaryMatrix_mulVec_affineToProj h X]

/-- Point incidence equivalence on homogeneous barycentric points: whenever $x + y + z \ne 0$,
`baryPoint A B C x y z` lies on the Cartesian conic `baryConicToCartesianMatrix A B C M` if and
only if `![x, y, z]` lies on `M`. -/
theorem isOnConic_baryConicToCartesianMatrix_baryPoint_iff {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) (M : Matrix (Fin 3) (Fin 3) ℝ)
    {x y z : ℝ} (hxyz : x + y + z ≠ 0) :
    IsOnConic (baryConicToCartesianMatrix A B C M) (affineToProj (baryPoint A B C x y z)) ↔
      IsOnConic M ![x, y, z] := by
  rw [isOnConic_baryConicToCartesianMatrix_iff h M (baryPoint A B C x y z),
    orthBaryCoord_baryPoint h hxyz 0, orthBaryCoord_baryPoint h hxyz 1,
    orthBaryCoord_baryPoint h hxyz 2, baryWeights_zero, baryWeights_one, baryWeights_two]
  have hvec : ![(x + y + z)⁻¹ * x, (x + y + z)⁻¹ * y, (x + y + z)⁻¹ * z] =
      (x + y + z)⁻¹ • ![x, y, z] := by
    ext i; fin_cases i <;> rfl
  rw [hvec, isOnConic_smul_iff (inv_ne_zero hxyz)]

end PlanarCartesianBridge
end FivePointCircumconic

section IsogonalReciprocal
variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- Reciprocal homogeneous barycentric coordinates of the isogonal conjugate: for any affinely
independent $(A, B, C)$ and nonzero $x, y, z$ with $x + y + z \ne 0$,
$I_{A, B, C}(x : y : z) = (a^2 / x : b^2 / y : c^2 / z)$. -/
theorem isogonalConjugate_baryPoint_div {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    {x y z : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hxyz : x + y + z ≠ 0) :
    isogonalConjugate h (baryPoint A B C x y z) =
      baryPoint A B C (dist B C ^ 2 / x) (dist C A ^ 2 / y) (dist A B ^ 2 / z) := by
  rw [isogonalConjugate_baryPoint h hxyz, ← dist_eq_norm_vsub V B C, ← dist_eq_norm_vsub V C A,
    ← dist_eq_norm_vsub V A B,
    ← baryPoint_smul A B C (mul_ne_zero (mul_ne_zero hx hy) hz)
      (dist B C ^ 2 / x) (dist C A ^ 2 / y) (dist A B ^ 2 / z)]
  congr 1
  · field_simp [hx]
  · field_simp [hy]
  · field_simp [hz]

/-- Reciprocal homogeneous barycentric coordinates of the isogonal conjugate of a
constant-Shinagawa center $X(u, v)$ when $3u + v \ne 0$ and all three Shinagawa weights are
nonzero. -/
theorem isogonalConjugate_shinagawaCenter {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    {u v : ℝ} (huv : 3 * u + v ≠ 0)
    (hwA : shinagawaWeight u v (dist B C) (dist C A) (dist A B) ≠ 0)
    (hwB : shinagawaWeight u v (dist C A) (dist A B) (dist B C) ≠ 0)
    (hwC : shinagawaWeight u v (dist A B) (dist B C) (dist C A) ≠ 0) :
    isogonalConjugate h (shinagawaCenter A B C u v) =
      baryPoint A B C
        (dist B C ^ 2 / shinagawaWeight u v (dist B C) (dist C A) (dist A B))
        (dist C A ^ 2 / shinagawaWeight u v (dist C A) (dist A B) (dist B C))
        (dist A B ^ 2 / shinagawaWeight u v (dist A B) (dist B C) (dist C A)) := by
  have hwsum : shinagawaWeight u v (dist B C) (dist C A) (dist A B) +
      shinagawaWeight u v (dist C A) (dist A B) (dist B C) +
      shinagawaWeight u v (dist A B) (dist B C) (dist C A) ≠ 0 := by
    rw [shinagawaWeight_sum]
    exact mul_ne_zero huv (doubleAreaSq_dist_pos h).ne'
  rw [shinagawaCenter_def]
  exact isogonalConjugate_baryPoint_div h hwA hwB hwC hwsum

end IsogonalReciprocal

end Papers.arxiv_2511_13298
