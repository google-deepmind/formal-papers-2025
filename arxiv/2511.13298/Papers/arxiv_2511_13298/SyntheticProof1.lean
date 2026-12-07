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
# Synthetic Proof 1 of the Eight-Point Conic Theorem

Formalization of the first synthetic geometric proof of Theorem 2.5 from
Section 2.2 of `arXiv:2511.13298v1`:

1. **Reflection across the perpendicular bisector of $BC$** (`reflectPerpBisector`): involution,
   isometry, perpendicular-bisector characterization, circumcircle invariance, and
   $z \mapsto b c \overline{z}$.
2. **Asymptotic isogonal directions** (`isogonalAsymptoteDir`): $\infty_D$ in $\triangle ABC$ is
   parallel to $A - D'$, and symmetrically $\infty_A$ in $\triangle BCD$ is parallel to $D - A'$.
3. **Synthetic Proof 1**: `parallelogram_refl_orthocenters`,
   `reflectPerpBisector_mem_line_k_iff`, `existsUnique_inter_line_k_l_on_perpBisector`,
   `synthetic1_collinear_T_T3_inftyD`, and `synthetic1_conic_through_six_points`.

## Source correspondence
* `A_Family_of_Eight-Point_Conics_arXiv.tex` (`arXiv:2511.13298v1`),
  Section 2.2.

## Formalization Notes
None.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2511_13298

open EuclideanGeometry Matrix

local notation "P2" => EuclideanSpace ℝ (Fin 2)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ

/-! ### Section 1: Reflection Across the Perpendicular Bisector of $BC$ -/

section PerpBisectorReflection

private noncomputable def reflOrthoVec (v w : P2) : P2 :=
  w - ((2 * ⟪w, v⟫_ℝ) / ‖v‖ ^ 2) • v

private lemma reflOrthoVec_inner_self (v w : P2) :
    ⟪reflOrthoVec v w, v⟫_ℝ = -⟪w, v⟫_ℝ := by
  by_cases hv : v = 0
  · simp [reflOrthoVec, hv]
  · have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    simp only [reflOrthoVec, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq]
    field_simp [hv2]; ring

private lemma reflOrthoVec_involutive (v w : P2) : reflOrthoVec v (reflOrthoVec v w) = w := by
  rw [reflOrthoVec, reflOrthoVec_inner_self, reflOrthoVec]; module

private lemma reflOrthoVec_add (v w₁ w₂ : P2) :
    reflOrthoVec v (w₁ + w₂) = reflOrthoVec v w₁ + reflOrthoVec v w₂ := by
  simp only [reflOrthoVec, inner_add_left]; module

private lemma reflOrthoVec_sub (v w₁ w₂ : P2) :
    reflOrthoVec v (w₁ - w₂) = reflOrthoVec v w₁ - reflOrthoVec v w₂ := by
  simp only [reflOrthoVec, inner_sub_left]; module

private lemma reflOrthoVec_smul (v : P2) (r : ℝ) (w : P2) :
    reflOrthoVec v (r • w) = r • reflOrthoVec v w := by
  simp only [reflOrthoVec, inner_smul_left, RCLike.conj_to_real]; module

private lemma norm_reflOrthoVec (v w : P2) : ‖reflOrthoVec v w‖ = ‖w‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  by_cases hv : v = 0
  · simp [reflOrthoVec, hv]
  · have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    simp only [reflOrthoVec, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [real_inner_comm v w]; field_simp [hv2]; ring

private lemma reflOrthoVec_self (v : P2) : reflOrthoVec v v = -v := by
  by_cases hv : v = 0
  · simp [reflOrthoVec, hv]
  · have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    simp only [reflOrthoVec, real_inner_self_eq_norm_sq]
    rw [show 2 * ‖v‖ ^ 2 / ‖v‖ ^ 2 = 2 by field_simp [hv2]]; module

/-- Reflection of `X` across the perpendicular bisector of segment `BC` in $\mathbb{R}^2$. -/
noncomputable def reflectPerpBisector (B C X : P2) : P2 :=
  X - ((2 * ⟪X - midpoint ℝ B C, B - C⟫_ℝ) / ‖B - C‖ ^ 2) • (B - C)

/-- Definitional unfolding of `reflectPerpBisector`. -/
theorem reflectPerpBisector_def (B C X : P2) :
    reflectPerpBisector B C X =
      X - ((2 * ⟪X - midpoint ℝ B C, B - C⟫_ℝ) / ‖B - C‖ ^ 2) • (B - C) := by rfl

private lemma reflectPerpBisector_sub_midpoint (B C X : P2) :
    reflectPerpBisector B C X - midpoint ℝ B C = reflOrthoVec (B - C) (X - midpoint ℝ B C) := by
  rw [reflectPerpBisector_def, reflOrthoVec]; module

/-- `reflectPerpBisector B C` is an involution. -/
@[simp] theorem reflectPerpBisector_involutive (B C X : P2) :
    reflectPerpBisector B C (reflectPerpBisector B C X) = X := by
  have h := reflOrthoVec_involutive (B - C) (X - midpoint ℝ B C)
  rw [← reflectPerpBisector_sub_midpoint, ← reflectPerpBisector_sub_midpoint] at h
  exact sub_left_inj.mp h

/-- `reflectPerpBisector B C` fixes the midpoint of `BC`. -/
@[simp] theorem reflectPerpBisector_midpoint (B C : P2) :
    reflectPerpBisector B C (midpoint ℝ B C) = midpoint ℝ B C := by
  simp [reflectPerpBisector_def]

/-- `reflectPerpBisector B C` sends `B` to `C`. -/
@[simp] theorem reflectPerpBisector_left (B C : P2) : reflectPerpBisector B C B = C := by
  have hmid : B - midpoint ℝ B C = (1 / 2 : ℝ) • (B - C) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]; module
  have h1 := reflectPerpBisector_sub_midpoint B C B
  rw [hmid, reflOrthoVec_smul, reflOrthoVec_self] at h1
  rw [eq_add_of_sub_eq h1, midpoint_eq_smul_add, invOf_eq_inv]; module

/-- `reflectPerpBisector B C` sends `C` to `B`. -/
@[simp] theorem reflectPerpBisector_right (B C : P2) : reflectPerpBisector B C C = B := by
  have h1 := congrArg (reflectPerpBisector B C) (reflectPerpBisector_left B C)
  rw [reflectPerpBisector_involutive] at h1; exact h1.symm

private lemma inner_sub_midpoint_eq_zero_of_dist_eq {B C X : P2} (hX : dist X B = dist X C) :
    ⟪X - midpoint ℝ B C, B - C⟫_ℝ = 0 := by
  have hsq : ‖X - B‖ ^ 2 = ‖X - C‖ ^ 2 := by
    simpa only [dist_eq_norm] using congrArg (· ^ 2) hX
  have hmid : X - midpoint ℝ B C = (1 / 2 : ℝ) • ((X - B) + (X - C)) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]; module
  have h1 : ⟪(X - B) + (X - C), (X - C) - (X - B)⟫_ℝ = ⟪X - C, X - C⟫_ℝ - ⟪X - B, X - B⟫_ℝ := by
    rw [inner_add_left, inner_sub_right (X - B), inner_sub_right (X - C),
      real_inner_comm (X - B) (X - C)]; ring
  rw [hmid, show B - C = (X - C) - (X - B) by abel, inner_smul_left, RCLike.conj_to_real,
    h1, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  linarith [hsq]

/-- `reflectPerpBisector B C` fixes any point `O` equidistant from `B` and `C`. -/
theorem reflectPerpBisector_of_dist_eq {B C O : P2} (hO : dist B O = dist C O) :
    reflectPerpBisector B C O = O := by
  have hO' : dist O B = dist O C := by simpa only [dist_comm] using hO
  simp [reflectPerpBisector_def, inner_sub_midpoint_eq_zero_of_dist_eq hO']

/-- Displacement under `reflectPerpBisector B C` acts via reflection across `(B - C)ᗮ`. -/
theorem reflectPerpBisector_sub_eq (B C X Y : P2) :
    reflectPerpBisector B C X - reflectPerpBisector B C Y =
      (X - Y) - ((2 * ⟪X - Y, B - C⟫_ℝ) / ‖B - C‖ ^ 2) • (B - C) := by
  change reflectPerpBisector B C X - reflectPerpBisector B C Y = reflOrthoVec (B - C) (X - Y)
  calc reflectPerpBisector B C X - reflectPerpBisector B C Y
      = (reflectPerpBisector B C X - midpoint ℝ B C) -
          (reflectPerpBisector B C Y - midpoint ℝ B C) := by abel
    _ = reflOrthoVec (B - C) (X - midpoint ℝ B C) -
          reflOrthoVec (B - C) (Y - midpoint ℝ B C) := by
        rw [reflectPerpBisector_sub_midpoint, reflectPerpBisector_sub_midpoint]
    _ = reflOrthoVec (B - C) (X - Y) := by rw [← reflOrthoVec_sub]; congr 1; abel

/-- `reflectPerpBisector B C` preserves Euclidean distance. -/
@[simp] theorem dist_reflectPerpBisector (B C X Y : P2) :
    dist (reflectPerpBisector B C X) (reflectPerpBisector B C Y) = dist X Y := by
  rw [dist_eq_norm, dist_eq_norm, reflectPerpBisector_sub_eq]
  exact norm_reflOrthoVec (B - C) (X - Y)

/-- When `dist B O = dist C O`, `reflectPerpBisector B C` preserves distance to `O`. -/
theorem dist_reflectPerpBisector_center {B C O : P2} (hO : dist B O = dist C O) (X : P2) :
    dist (reflectPerpBisector B C X) O = dist X O := by
  nth_rw 1 [← reflectPerpBisector_of_dist_eq hO]; exact dist_reflectPerpBisector B C X O

/-- The midpoint of `X` and `reflectPerpBisector B C X` is always equidistant from `B` and `C`. -/
theorem dist_midpoint_reflectPerpBisector (B C X : P2) :
    dist (midpoint ℝ X (reflectPerpBisector B C X)) B =
      dist (midpoint ℝ X (reflectPerpBisector B C X)) C := by
  have h := dist_reflectPerpBisector B C (midpoint ℝ X (reflectPerpBisector B C X)) B
  have hmid : reflectPerpBisector B C (midpoint ℝ X (reflectPerpBisector B C X)) =
      midpoint ℝ X (reflectPerpBisector B C X) := by
    have h1 := reflectPerpBisector_sub_midpoint B C (midpoint ℝ X (reflectPerpBisector B C X))
    have h2 : midpoint ℝ X (reflectPerpBisector B C X) - midpoint ℝ B C =
        (1 / 2 : ℝ) • ((X - midpoint ℝ B C) + (reflectPerpBisector B C X - midpoint ℝ B C)) := by
      rw [midpoint_eq_smul_add, invOf_eq_inv]; module
    have h3 := reflectPerpBisector_sub_midpoint B C X
    rw [h2, reflOrthoVec_smul, reflOrthoVec_add, h3, reflOrthoVec_involutive, add_comm, ← h3] at h1
    exact sub_left_inj.mp (h1.trans h2.symm)
  rw [hmid, reflectPerpBisector_left] at h; exact h.symm

/-- When `B ≠ C`, `reflectPerpBisector B C` fixes `X` iff `dist X B = dist X C`. -/
theorem reflectPerpBisector_eq_self_iff_dist_eq {B C : P2} (_hBC : B ≠ C) (X : P2) :
    reflectPerpBisector B C X = X ↔ dist X B = dist X C :=
  ⟨fun hX ↦ by
    have hmid : midpoint ℝ X (reflectPerpBisector B C X) = X := by rw [hX, midpoint_self]
    simpa only [hmid] using dist_midpoint_reflectPerpBisector B C X,
   fun hdist ↦ by simp [reflectPerpBisector_def, inner_sub_midpoint_eq_zero_of_dist_eq hdist]⟩

/-- Similarity normalization commutes with `reflectPerpBisector` for $R \ne 0$. -/
theorem simNormalize_reflectPerpBisector (O : P2) {R : ℝ} (hR : R ≠ 0) (B C X : P2) :
    simNormalize O R (reflectPerpBisector B C X) =
      reflectPerpBisector (simNormalize O R B) (simNormalize O R C) (simNormalize O R X) := by
  have hmid : simNormalize O R X - midpoint ℝ (simNormalize O R B) (simNormalize O R C) =
      R⁻¹ • (X - midpoint ℝ B C) := by rw [← simNormalize_midpoint, simNormalize_sub]
  have hnorm : ‖R⁻¹ • (B - C)‖ ^ 2 = R⁻¹ ^ 2 * ‖B - C‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hR2 : R⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hR)
  rw [reflectPerpBisector_def, reflectPerpBisector_def, hmid, simNormalize_sub O R B C, hnorm,
    simNormalize_def, simNormalize_def, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  rw [show 2 * (R⁻¹ * (R⁻¹ * ⟪X - midpoint ℝ B C, B - C⟫_ℝ)) / (R⁻¹ ^ 2 * ‖B - C‖ ^ 2) =
      (2 * ⟪X - midpoint ℝ B C, B - C⟫_ℝ) / ‖B - C‖ ^ 2 by field_simp [hR2]]
  module

private lemma unit_ne_zero {z : ℂ} (hz : ‖z‖ = 1) : z ≠ 0 := norm_ne_zero_iff.mp (hz ▸ one_ne_zero)

private lemma unit_star_inv {z : ℂ} (hz : ‖z‖ = 1) : star z = z⁻¹ :=
  mul_left_cancel₀ (unit_ne_zero hz) <|
    (by simpa [Complex.normSq_eq_norm_sq, hz] using Complex.mul_conj z : z * star z = 1).trans
      (mul_inv_cancel₀ (unit_ne_zero hz)).symm

private lemma norm_eucToComplex_simNormalize_ne_one {O X : P2} {R : ℝ} (hR : 0 < R)
    (hX : dist X O ≠ R) : ‖eucToComplex (simNormalize O R X)‖ ≠ 1 := by
  rw [norm_eucToComplex, norm_simNormalize O hR]; intro h1; apply hX
  have hmul := congrArg (R * ·) h1
  rwa [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul, mul_one] at hmul

private lemma simNormalize_eucToComplex_ne {O P Q : P2} {R : ℝ} (hR : 0 < R) (hPQ : P ≠ Q) :
    eucToComplex (simNormalize O R P) ≠ eucToComplex (simNormalize O R Q) :=
  fun h0 ↦ hPQ (simNormalize_injective O hR.ne' (eucToComplex_injective h0))

/-- On the unit circle ($\|b\| = \|c\| = 1$, $b \ne c$), reflection across the perpendicular
bisector of $bc$ acts in complex coordinates as $z \mapsto b c \overline{z}$. -/
theorem reflectPerpBisector_unitCircle {b c : ℂ} (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hbc : b ≠ c)
    (z : ℂ) :
    eucToComplex (reflectPerpBisector (complexToEuc b) (complexToEuc c) (complexToEuc z)) =
      b * c * star z := by
  have hb0 := unit_ne_zero hb; have hc0 := unit_ne_zero hc; have hbc0 := sub_ne_zero.mpr hbc
  have hsb := unit_star_inv hb; have hsc := unit_star_inv hc
  have hnorm2 : ((‖complexToEuc (b - c)‖ ^ 2 : ℝ) : ℂ) = -(b - c) ^ 2 / (b * c) := by
    rw [norm_complexToEuc, ← Complex.normSq_eq_norm_sq]
    have hmul : (b - c) * star (b - c) = ((Complex.normSq (b - c) : ℝ) : ℂ) := Complex.mul_conj _
    rw [← hmul, star_sub, hsb, hsc]; field_simp [hb0, hc0]; ring
  have hinner :
      ((⟪complexToEuc z - midpoint ℝ (complexToEuc b) (complexToEuc c),
        complexToEuc (b - c)⟫_ℝ : ℝ) : ℂ) =
      ((z - (b + c) / 2) * (star b - star c) +
        (star z - (star b + star c) / 2) * (b - c)) / 2 := by
    have hdiff : complexToEuc z - midpoint ℝ (complexToEuc b) (complexToEuc c) =
        complexToEuc (z - (b + c) / 2) := by rw [complexToEuc_midpoint, ← complexToEuc_sub]
    rw [hdiff, inner_eq_re_eucToComplex_mul_star, eucToComplex_complexToEuc,
      eucToComplex_complexToEuc]
    have hre := Complex.add_conj ((z - (b + c) / 2) * star (b - c)); push_cast at hre
    change (z - (b + c) / 2) * star (b - c) + star ((z - (b + c) / 2) * star (b - c)) =
      2 * (((z - (b + c) / 2) * star (b - c)).re : ℂ) at hre
    simp only [star_mul, star_star, star_sub, star_div₀, star_add, star_ofNat] at hre ⊢
    linear_combination -hre / 2
  rw [reflectPerpBisector_def, eucToComplex_sub, eucToComplex_smul, eucToComplex_complexToEuc,
    ← complexToEuc_sub, eucToComplex_complexToEuc]
  push_cast at hnorm2 ⊢
  rw [hinner, hnorm2, hsb, hsc]; field_simp [hb0, hc0, hbc0]; ring

end PerpBisectorReflection

/-! ### Section 2: Asymptotic Isogonal Directions of Circumcircle Points -/

section CircumcircleAsymptotes

private lemma exists_real_smul_of_mul_star_eq {u w : P2} (hu : u ≠ 0)
    (hrel : eucToComplex w * star (eucToComplex u) = star (eucToComplex w) * eucToComplex u) :
    ∃ r : ℝ, w = r • u := by
  let z := eucToComplex w * star (eucToComplex u)
  have hz_self : star z = z := by simp only [z, star_mul, star_star]; linear_combination -hrel
  have hz_re : ((z.re : ℝ) : ℂ) = z := by
    have hadd := Complex.add_conj z; push_cast at hadd
    change z + star z = 2 * ((z.re : ℝ) : ℂ) at hadd
    rw [hz_self] at hadd; linear_combination -hadd / 2
  have hu2 : ((‖u‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  refine ⟨z.re / ‖u‖ ^ 2, eucToComplex_injective ?_⟩
  rw [eucToComplex_smul, Complex.ofReal_div, hz_re]
  have hu_mul : star (eucToComplex u) * eucToComplex u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm]; change eucToComplex u * starRingEnd ℂ (eucToComplex u) = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_eucToComplex]
  apply mul_right_cancel₀ hu2
  calc eucToComplex w * ((‖u‖ ^ 2 : ℝ) : ℂ)
      = eucToComplex w * (star (eucToComplex u) * eucToComplex u) := by rw [hu_mul]
    _ = z * eucToComplex u := by dsimp [z]; ring
    _ = z / ((‖u‖ ^ 2 : ℝ) : ℂ) * eucToComplex u * ((‖u‖ ^ 2 : ℝ) : ℂ) := by field_simp [hu2]

private lemma baryPoint_baryToProj_eq_self {X Y Z : P2}
    (h : AffineIndependent ℝ ![X, Y, Z]) (P : P2) :
    baryPoint X Y Z (baryToProj h P 0) (baryToProj h P 1) (baryToProj h P 2) = P := by
  simpa only [baryToProj_apply] using baryPoint_orthBaryCoord_eq_self h P

private lemma sum_baryToProj_three {X Y Z : P2}
    (h : AffineIndependent ℝ ![X, Y, Z]) (P : P2) :
    baryToProj h P 0 + baryToProj h P 1 + baryToProj h P 2 = 1 := by
  simpa only [Fin.sum_univ_three] using sum_baryToProj h P

private lemma baryToProj_proof_irrel {X Y Z : P2}
    (h₁ h₂ : AffineIndependent ℝ ![X, Y, Z]) (P : P2) :
    baryToProj h₁ P = baryToProj h₂ P := by
  have hP := (baryPoint_baryToProj_eq_self h₁ P).symm
  have hsum := sum_baryToProj_three h₁ P
  have hb := baryToProj_baryPoint h₂ (hsum ▸ one_ne_zero)
  rw [← hP] at hb

private lemma exists_unitCircle_coords_of_isCyclicQuad {A B C D O : P2} {R : ℝ}
    (h : IsCyclicQuad A B C D O R) :
    ∃ a b c d : ℂ,
      simNormalize O R A = complexToEuc a ∧ simNormalize O R B = complexToEuc b ∧
      simNormalize O R C = complexToEuc c ∧ simNormalize O R D = complexToEuc d ∧
      ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ‖c‖ = 1 ∧ ‖d‖ = 1 ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  rcases isCyclicQuad_iff.mp h with ⟨hR, hA, hB, hC, hD, hAB, hAC, hAD, hBC, hBD, hCD⟩
  refine ⟨eucToComplex (simNormalize O R A), eucToComplex (simNormalize O R B),
    eucToComplex (simNormalize O R C), eucToComplex (simNormalize O R D),
    (complexToEuc_eucToComplex _).symm, (complexToEuc_eucToComplex _).symm,
    (complexToEuc_eucToComplex _).symm, (complexToEuc_eucToComplex _).symm,
    by rw [norm_eucToComplex, norm_simNormalize_eq_one O hR hA],
    by rw [norm_eucToComplex, norm_simNormalize_eq_one O hR hB],
    by rw [norm_eucToComplex, norm_simNormalize_eq_one O hR hC],
    by rw [norm_eucToComplex, norm_simNormalize_eq_one O hR hD],
    simNormalize_eucToComplex_ne hR hAB, simNormalize_eucToComplex_ne hR hAC,
    simNormalize_eucToComplex_ne hR hAD, simNormalize_eucToComplex_ne hR hBC,
    simNormalize_eucToComplex_ne hR hBD, simNormalize_eucToComplex_ne hR hCD⟩

private lemma simNormalize_isogonalConjugate_unitCircle {A B C O X : P2} {R : ℝ} {a b c p : ℂ}
    (hR : 0 < R) (hA : dist A O = R) (hB : dist B O = R) (hC : dist C O = R)
    (hABC : AffineIndependent ℝ ![A, B, C]) (hX : dist X O ≠ R)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hp : ‖p‖ ≠ 1) (hAn : simNormalize O R A = complexToEuc a)
    (hBn : simNormalize O R B = complexToEuc b) (hCn : simNormalize O R C = complexToEuc c)
    (hXn : simNormalize O R X = complexToEuc p) :
    simNormalize O R (isogonalConjugate hABC X) = complexToEuc (complexIsogonalConj a b c p) := by
  rw [simNormalize_isogonalConjugate O hR hABC
      (by rw [circumcenter_of_dist_eq hA hB hC hABC,
        circumradius_of_dist_eq hA hB hC hABC]; exact hX)]
  have h1 : isogonalConjugate ((affineIndependent_simNormalize_fin_three O hR.ne').mpr hABC)
      (simNormalize O R X) =
      isogonalConjugate (affineIndependent_complexToEuc_of_unit_circle ha hb hc hab hac hbc)
        (complexToEuc p) := by simp only [hAn, hBn, hCn, hXn]
  rw [h1, isogonalConjugate_complexToEuc_eq ha hb hc hab hac hbc hp]

/-- Euclidean asymptotic direction vector of the projective isogonal conjugate of `D` with respect
to an affinely independent planar triangle `(A, B, C)`. -/
noncomputable def isogonalAsymptoteDir {A B C : P2}
    (h : AffineIndependent ℝ ![A, B, C]) (D : P2) : P2 :=
  let p' := projIsogonal (‖B -ᵥ C‖ ^ 2) (‖C -ᵥ A‖ ^ 2) (‖A -ᵥ B‖ ^ 2) (baryToProj h D)
  p' 0 • A + p' 1 • B + p' 2 • C

/-- Definitional unfolding of `isogonalAsymptoteDir`. -/
theorem isogonalAsymptoteDir_def {A B C : P2}
    (h : AffineIndependent ℝ ![A, B, C]) (D : P2) :
    isogonalAsymptoteDir h D =
      let p' := projIsogonal (‖B -ᵥ C‖ ^ 2) (‖C -ᵥ A‖ ^ 2) (‖A -ᵥ B‖ ^ 2) (baryToProj h D)
      p' 0 • A + p' 1 • B + p' 2 • C := by rfl

private lemma isogonalAsymptoteDir_proof_irrel {X Y Z : P2}
    (h₁ h₂ : AffineIndependent ℝ ![X, Y, Z]) (P : P2) :
    isogonalAsymptoteDir h₁ P = isogonalAsymptoteDir h₂ P := by
  simp only [isogonalAsymptoteDir_def, baryToProj_proof_irrel h₁ h₂ P]

private lemma baryToProj_dbc_eq_bcd {A B C D : P2}
    (h1 : AffineIndependent ℝ ![D, B, C]) (h2 : AffineIndependent ℝ ![B, C, D]) :
    baryToProj h1 A = ![baryToProj h2 A 2, baryToProj h2 A 0, baryToProj h2 A 1] := by
  have hsum2 := sum_baryToProj_three h2 A
  have hsum1 : baryToProj h2 A 2 + baryToProj h2 A 0 + baryToProj h2 A 1 = 1 := by
    linear_combination hsum2
  have hpt : baryPoint D B C (baryToProj h2 A 2) (baryToProj h2 A 0) (baryToProj h2 A 1) = A := by
    rw [baryPoint_eq_linear_combination _ _ _ (hsum1 ▸ one_ne_zero), hsum1, inv_one,
      one_mul, one_mul, one_mul]
    nth_rw 4 [← baryPoint_baryToProj_eq_self h2 A]
    rw [baryPoint_eq_linear_combination _ _ _ (hsum2 ▸ one_ne_zero), hsum2, inv_one,
      one_mul, one_mul, one_mul]; module
  nth_rw 1 [← hpt]
  rw [baryToProj_baryPoint h1 (hsum1 ▸ one_ne_zero), baryWeights_def, hsum1, inv_one]
  ext i; fin_cases i <;> simp

private lemma isogonalAsymptoteDir_dbc_eq_bcd {A B C D : P2}
    (h1 : AffineIndependent ℝ ![D, B, C]) (h2 : AffineIndependent ℝ ![B, C, D]) :
    isogonalAsymptoteDir h1 A = isogonalAsymptoteDir h2 A := by
  rw [isogonalAsymptoteDir_def, isogonalAsymptoteDir_def, baryToProj_dbc_eq_bcd h1 h2]
  simp only [projIsogonal_zero, projIsogonal_one, projIsogonal_two, Matrix.cons_val,
    vsub_eq_sub, norm_sub_rev D B, norm_sub_rev C D]; module

/-- On the unit circle, the projective isogonal conjugate of `d` in `(a, b, c)` lies on the line at
infinity and its Euclidean asymptotic direction is $-(d - a)(d - b)(d - c) / d^2$, which is parallel
to $a - b c \overline{d}$. -/
theorem isogonalAsymptoteDir_unitCircle {a b c d : ℂ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c) :
    let h := affineIndependent_complexToEuc_of_unit_circle ha hb hc hab hac hbc
    let p' := projIsogonal
      (‖complexToEuc b -ᵥ complexToEuc c‖ ^ 2)
      (‖complexToEuc c -ᵥ complexToEuc a‖ ^ 2)
      (‖complexToEuc a -ᵥ complexToEuc b‖ ^ 2)
      (baryToProj h (complexToEuc d))
    p' 0 + p' 1 + p' 2 = 0 ∧
    eucToComplex (isogonalAsymptoteDir h (complexToEuc d)) =
      -(d - a) * (d - b) * (d - c) / d ^ 2 ∧
    ∃ r : ℝ,
      complexToEuc a -
        reflectPerpBisector (complexToEuc b) (complexToEuc c) (complexToEuc d) =
          r • isogonalAsymptoteDir h (complexToEuc d) := by
  intro h p'
  have ha0 := unit_ne_zero ha; have hb0 := unit_ne_zero hb
  have hc0 := unit_ne_zero hc; have hd0 := unit_ne_zero hd
  have hab0 := sub_ne_zero.mpr hab; have hac0 := sub_ne_zero.mpr hac
  have hbc0 := sub_ne_zero.mpr hbc; have hda0 := sub_ne_zero.mpr hda
  have hdb0 := sub_ne_zero.mpr hdb; have hdc0 := sub_ne_zero.mpr hdc
  have hsa := unit_star_inv ha; have hsb := unit_star_inv hb
  have hsc := unit_star_inv hc; have hsd := unit_star_inv hd
  let w0 : ℂ := (d - b) * (d - c) * a / (d * (a - b) * (a - c))
  let w1 : ℂ := (d - c) * (d - a) * b / (d * (b - c) * (b - a))
  let w2 : ℂ := (d - a) * (d - b) * c / (d * (c - a) * (c - b))
  have hreal (x y z : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
      (hxy : x ≠ y) (hxz : x ≠ z) :
      (((((d - y) * (d - z) * x / (d * (x - y) * (x - z))).re : ℝ)) : ℂ) =
        (d - y) * (d - z) * x / (d * (x - y) * (x - z)) := by
    set q := (d - y) * (d - z) * x / (d * (x - y) * (x - z))
    have hstar_q : star q = q := by
      simp only [q, star_div₀, star_mul, star_sub, hsd, unit_star_inv hx, unit_star_inv hy,
        unit_star_inv hz]
      field_simp [hd0, unit_ne_zero hx, unit_ne_zero hy, unit_ne_zero hz,
        sub_ne_zero.mpr hxy, sub_ne_zero.mpr hxz]; ring
    have hadd := Complex.add_conj q; push_cast at hadd
    change q + star q = 2 * ((q.re : ℝ) : ℂ) at hadd
    rw [hstar_q] at hadd; linear_combination -hadd / 2
  have hw0_re : ((w0.re : ℝ) : ℂ) = w0 := hreal a b c ha hb hc hab hac
  have hw1_re : ((w1.re : ℝ) : ℂ) = w1 := hreal b c a hb hc ha hbc hab.symm
  have hw2_re : ((w2.re : ℝ) : ℂ) = w2 := hreal c a b hc ha hb hac.symm hbc.symm
  have hw_sumC : w0 + w1 + w2 = 1 := by dsimp [w0, w1, w2]; field_simp [hd0, hab0, hac0, hbc0]; ring
  have hw_sum : w0.re + w1.re + w2.re = 1 := by
    simpa only [Complex.add_re, Complex.one_re] using congrArg Complex.re hw_sumC
  have hw_ptC : w0 * a + w1 * b + w2 * c = d := by
    dsimp [w0, w1, w2]; field_simp [hd0, hab0, hac0, hbc0]; ring
  have hbary : baryToProj h (complexToEuc d) = ![w0.re, w1.re, w2.re] := by
    have hpt : baryPoint (complexToEuc a) (complexToEuc b) (complexToEuc c) w0.re w1.re w2.re =
        complexToEuc d := by
      rw [baryPoint_eq_linear_combination _ _ _ (hw_sum ▸ one_ne_zero), hw_sum, inv_one,
        one_mul, one_mul, one_mul]
      apply eucToComplex_injective
      simpa only [eucToComplex_add, eucToComplex_smul, eucToComplex_complexToEuc, hw0_re, hw1_re,
        hw2_re] using hw_ptC
    rw [← hpt, baryToProj_baryPoint h (hw_sum ▸ one_ne_zero), baryWeights_def, hw_sum, inv_one]
    ext i; fin_cases i <;> simp
  have hside (x y : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
      ((‖complexToEuc x -ᵥ complexToEuc y‖ ^ 2 : ℝ) : ℂ) = -(x - y) ^ 2 / (x * y) := by
    rw [vsub_eq_sub, ← complexToEuc_sub, norm_complexToEuc, ← Complex.normSq_eq_norm_sq]
    have hmul : (x - y) * star (x - y) = ((Complex.normSq (x - y) : ℝ) : ℂ) := Complex.mul_conj _
    rw [← hmul, star_sub, unit_star_inv hx, unit_star_inv hy]
    field_simp [unit_ne_zero hx, unit_ne_zero hy]; ring
  have hp0 : (p' 0 : ℂ) = -(b - c) ^ 2 / (b * c) * w1 * w2 := by
    simp only [p', projIsogonal_zero, hbary, Matrix.cons_val, Complex.ofReal_mul, hside b c hb hc,
      hw1_re, hw2_re]
  have hp1 : (p' 1 : ℂ) = -(c - a) ^ 2 / (c * a) * w2 * w0 := by
    simp only [p', projIsogonal_one, hbary, Matrix.cons_val, Complex.ofReal_mul, hside c a hc ha,
      hw2_re, hw0_re]
  have hp2 : (p' 2 : ℂ) = -(a - b) ^ 2 / (a * b) * w0 * w1 := by
    simp only [p', projIsogonal_two, hbary, Matrix.cons_val, Complex.ofReal_mul, hside a b ha hb,
      hw0_re, hw1_re]
  have hp_sumC : (p' 0 : ℂ) + (p' 1 : ℂ) + (p' 2 : ℂ) = 0 := by
    rw [hp0, hp1, hp2]; dsimp [w0, w1, w2]; field_simp [ha0, hb0, hc0, hd0, hab0, hac0, hbc0]; ring
  have hp_dirC : eucToComplex (isogonalAsymptoteDir h (complexToEuc d)) =
      -(d - a) * (d - b) * (d - c) / d ^ 2 := by
    rw [isogonalAsymptoteDir_def]
    change eucToComplex (p' 0 • complexToEuc a + p' 1 • complexToEuc b + p' 2 • complexToEuc c) = _
    simp only [eucToComplex_add, eucToComplex_smul, eucToComplex_complexToEuc]
    rw [hp0, hp1, hp2]; dsimp [w0, w1, w2]; field_simp [ha0, hb0, hc0, hd0, hab0, hac0, hbc0]; ring
  refine ⟨by exact_mod_cast hp_sumC, hp_dirC, ?_⟩
  have hdir_ne : isogonalAsymptoteDir h (complexToEuc d) ≠ 0 := by
    intro h0; have h1 := congrArg eucToComplex h0; rw [hp_dirC, eucToComplex_zero] at h1
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hda0) hdb0) hdc0)
      (pow_ne_zero 2 hd0) h1
  refine exists_real_smul_of_mul_star_eq hdir_ne ?_
  have hdiff : eucToComplex (complexToEuc a -
      reflectPerpBisector (complexToEuc b) (complexToEuc c) (complexToEuc d)) =
      a - b * c * star d := by
    rw [eucToComplex_sub, eucToComplex_complexToEuc, reflectPerpBisector_unitCircle hb hc hbc]
  rw [hdiff, hp_dirC, star_div₀, star_mul, star_mul, star_neg, star_sub, star_sub, star_sub,
    star_sub, star_mul, star_mul, star_star, star_pow, hsa, hsb, hsc, hsd]
  field_simp [ha0, hb0, hc0, hd0]; ring

/-- Similarity normalization scales `isogonalAsymptoteDir` by $R^{-3}$ for a circumcircle point. -/
theorem smul_isogonalAsymptoteDir_eq_simNormalize {A B C D O : P2} {R : ℝ}
    (h : IsCyclicQuad A B C D O R) :
    R⁻¹ ^ 3 • isogonalAsymptoteDir h.affineIndependent_ABC D =
      isogonalAsymptoteDir
        ((affineIndependent_simNormalize_fin_three O (isCyclicQuad_iff.mp h).1.ne').mpr
          h.affineIndependent_ABC)
        (simNormalize O R D) := by
  have hABC := h.affineIndependent_ABC
  rcases isCyclicQuad_iff.mp h with ⟨hR, hA, hB, hC, hD, _, _, _, _, _, _⟩
  set hABC' := (affineIndependent_simNormalize_fin_three O hR.ne').mpr hABC
  have hdist (P Q : P2) :
      ‖simNormalize O R P -ᵥ simNormalize O R Q‖ ^ 2 = R⁻¹ ^ 2 * ‖P -ᵥ Q‖ ^ 2 := by
    rw [vsub_eq_sub, vsub_eq_sub, simNormalize_sub, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hR).le, mul_pow]
  have hbary : baryToProj hABC' (simNormalize O R D) = baryToProj hABC D := by
    have hD_rec := (baryPoint_baryToProj_eq_self hABC D).symm
    have hsum := sum_baryToProj_three hABC D
    have hb := baryToProj_baryPoint hABC' (hsum ▸ one_ne_zero)
    rw [← simNormalize_baryPoint O R A B C (hsum ▸ one_ne_zero), ← hD_rec] at hb
    rw [hb, baryWeights_def, hsum, inv_one]; ext i; fin_cases i <;> simp
  have hsum_p : (‖B -ᵥ C‖ ^ 2 * baryToProj hABC D 1 * baryToProj hABC D 2) +
      (‖C -ᵥ A‖ ^ 2 * baryToProj hABC D 2 * baryToProj hABC D 0) +
      (‖A -ᵥ B‖ ^ 2 * baryToProj hABC D 0 * baryToProj hABC D 1) = 0 := by
    have hcircD : dist D (Affine.Simplex.mk ![A, B, C] hABC).circumcenter =
        (Affine.Simplex.mk ![A, B, C] hABC).circumradius := by
      rw [circumcenter_of_dist_eq hA hB hC hABC, circumradius_of_dist_eq hA hB hC hABC]; exact hD
    have hsum := sum_baryToProj_three hABC D
    rw [(baryPoint_baryToProj_eq_self hABC D).symm] at hcircD
    have h0 := (dist_baryPoint_circumcenter_eq_circumradius_iff
      (Affine.Simplex.mk ![A, B, C] hABC) (hsum ▸ one_ne_zero)).mp hcircD
    simp only [Matrix.cons_val, dist_eq_norm_vsub P2] at h0; linear_combination h0
  rw [isogonalAsymptoteDir_def, isogonalAsymptoteDir_def, hbary]
  simp only [projIsogonal_zero, projIsogonal_one, projIsogonal_two,
    hdist B C, hdist C A, hdist A B]
  simp only [simNormalize_def]
  rw [show R⁻¹ ^ 3 • ((‖B -ᵥ C‖ ^ 2 * baryToProj hABC D 1 * baryToProj hABC D 2) • A +
      (‖C -ᵥ A‖ ^ 2 * baryToProj hABC D 2 * baryToProj hABC D 0) • B +
      (‖A -ᵥ B‖ ^ 2 * baryToProj hABC D 0 * baryToProj hABC D 1) • C) =
      (R⁻¹ ^ 2 * ‖B -ᵥ C‖ ^ 2 * baryToProj hABC D 1 * baryToProj hABC D 2) • (R⁻¹ • (A - O)) +
      (R⁻¹ ^ 2 * ‖C -ᵥ A‖ ^ 2 * baryToProj hABC D 2 * baryToProj hABC D 0) • (R⁻¹ • (B - O)) +
      (R⁻¹ ^ 2 * ‖A -ᵥ B‖ ^ 2 * baryToProj hABC D 0 * baryToProj hABC D 1) • (R⁻¹ • (C - O)) +
      (R⁻¹ ^ 3 * ((‖B -ᵥ C‖ ^ 2 * baryToProj hABC D 1 * baryToProj hABC D 2) +
      (‖C -ᵥ A‖ ^ 2 * baryToProj hABC D 2 * baryToProj hABC D 0) +
      (‖A -ᵥ B‖ ^ 2 * baryToProj hABC D 0 * baryToProj hABC D 1))) • O by module, hsum_p]
  module

private lemma isogonalAsymptoteDir_ne_zero_of_isCyclicQuad {A B C D O : P2} {R : ℝ}
    (h : IsCyclicQuad A B C D O R) :
    isogonalAsymptoteDir h.affineIndependent_ABC D ≠ 0 := by
  intro h0
  obtain ⟨a, b, c, d, hAn, hBn, hCn, hDn, ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd⟩ :=
    exists_unitCircle_coords_of_isCyclicQuad h
  obtain ⟨_, hdirC, _⟩ :=
    isogonalAsymptoteDir_unitCircle ha hb hc hd hab hac hbc had.symm hbd.symm hcd.symm
  have h1 := congrArg (fun X ↦ eucToComplex (R⁻¹ ^ 3 • X)) h0
  rw [smul_isogonalAsymptoteDir_eq_simNormalize h, hDn, smul_zero, eucToComplex_zero] at h1
  simp only [hAn, hBn, hCn] at h1
  rw [isogonalAsymptoteDir_proof_irrel _
    (affineIndependent_complexToEuc_of_unit_circle ha hb hc hab hac hbc), hdirC] at h1
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr had.symm))
    (sub_ne_zero.mpr hbd.symm)) (sub_ne_zero.mpr hcd.symm)) (pow_ne_zero 2 (unit_ne_zero hd)) h1

/-- For a cyclic quadrilateral `IsCyclicQuad A B C D O R`, `A - D'` is a scalar multiple of the
asymptotic isogonal direction `∞_D` of `D` with respect to `△ABC`. -/
theorem isogonalAsymptoteDir_D_parallel_sub_refl {A B C D O : P2} {R : ℝ}
    (h : IsCyclicQuad A B C D O R) :
    ∃ r : ℝ,
      A - reflectPerpBisector B C D = r • isogonalAsymptoteDir h.affineIndependent_ABC D := by
  have hR : 0 < R := (isCyclicQuad_iff.mp h).1
  obtain ⟨a, b, c, d, hAn, hBn, hCn, hDn, ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd⟩ :=
    exists_unitCircle_coords_of_isCyclicQuad h
  obtain ⟨_, _, r, hr⟩ :=
    isogonalAsymptoteDir_unitCircle ha hb hc hd hab hac hbc had.symm hbd.symm hcd.symm
  have hdir_eq : isogonalAsymptoteDir
      (affineIndependent_complexToEuc_of_unit_circle ha hb hc hab hac hbc)
      (complexToEuc d) =
      isogonalAsymptoteDir
        ((affineIndependent_simNormalize_fin_three O hR.ne').mpr h.affineIndependent_ABC)
        (simNormalize O R D) := by simp only [hAn, hBn, hCn, hDn]
  rw [hdir_eq, ← hAn, ← hBn, ← hCn, ← hDn, ← simNormalize_reflectPerpBisector O hR.ne',
    simNormalize_sub O R A (reflectPerpBisector B C D),
    ← smul_isogonalAsymptoteDir_eq_simNormalize h] at hr
  refine ⟨r * R⁻¹ ^ 2, ?_⟩
  have h1 := congrArg (R • ·) hr
  rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul, smul_smul, smul_smul,
    show R * r * R⁻¹ ^ 3 = r * R⁻¹ ^ 2 by field_simp [hR.ne']] at h1
  exact h1

/-- Symmetric counterpart of `isogonalAsymptoteDir_D_parallel_sub_refl` for `A` in `△BCD`. -/
theorem isogonalAsymptoteDir_A_parallel_sub_refl {A B C D O : P2} {R : ℝ}
    (h : IsCyclicQuad A B C D O R) :
    ∃ r : ℝ,
      D - reflectPerpBisector B C A = r • isogonalAsymptoteDir h.affineIndependent_BCD A := by
  rcases isCyclicQuad_iff.mp h with ⟨hR, hA, hB, hC, hD, hAB, hAC, hAD, hBC, hBD, hCD⟩
  have hswap : IsCyclicQuad D B C A O R :=
    isCyclicQuad_iff.mpr ⟨hR, hD, hB, hC, hA, hBD.symm, hCD.symm, hAD.symm, hBC, hAB.symm, hAC.symm⟩
  obtain ⟨r, hr⟩ := isogonalAsymptoteDir_D_parallel_sub_refl hswap
  exact ⟨r, by rwa [isogonalAsymptoteDir_dbc_eq_bcd _ h.affineIndependent_BCD] at hr⟩

end CircumcircleAsymptotes

/-! ### Section 3: Synthetic Proof 1 -/

section SyntheticProof1

/-- Straight line in $\mathbb{R}^2$ passing through `P` with direction vector `v`. -/
def lineThroughDir (P v : P2) : Set P2 := {X : P2 | ∃ t : ℝ, X = P + t • v}

/-- Membership characterization for `lineThroughDir`. -/
@[simp, grind =] theorem mem_lineThroughDir_iff {P v X : P2} :
    X ∈ lineThroughDir P v ↔ ∃ t : ℝ, X = P + t • v := by rfl

/-- `P` lies on `lineThroughDir P v`. -/
theorem self_mem_lineThroughDir (P v : P2) : P ∈ lineThroughDir P v := ⟨0, by simp⟩

/-- **Parallelograms of reflected orthocenters**: for a cyclic quadrilateral
$ABCD$, $AD'H_DH_A'$ and $DA'H_AH_D'$ are parallelograms ($A - D' = H_D - H_A'$ and
$D - A' = H_A - H_D'$) and $\|A - H_D\| = 2|OM_{BC}| = \|D - H_A\| = \|D' - H_A'\|$. -/
theorem parallelogram_refl_orthocenters {A B C D O : P2} {R : ℝ}
    (h : IsCyclicQuad A B C D O R) :
    let H_A := h.subTriangleA.orthocenter
    let H_D := h.subTriangleD.orthocenter
    let A' := reflectPerpBisector B C A
    let D' := reflectPerpBisector B C D
    let H_A' := reflectPerpBisector B C H_A
    let H_D' := reflectPerpBisector B C H_D
    A - D' = H_D - H_A' ∧
    D - A' = H_A - H_D' ∧
    ‖A - H_D‖ = 2 * dist O (midpoint ℝ B C) ∧
    ‖D - H_A‖ = 2 * dist O (midpoint ℝ B C) ∧
    ‖D' - H_A'‖ = 2 * dist O (midpoint ℝ B C) := by
  intro H_A H_D A' D' H_A' H_D'
  have hHA_eq : H_A = O + (B - O) + (C - O) + (D - O) := h.subTriangleA_centers.2.2
  have hHD_eq : H_D = O + (A - O) + (B - O) + (C - O) := h.subTriangleD_centers.2.2
  rcases isCyclicQuad_iff.mp h with ⟨_, _, hB_O, hC_O, _, _, _, _, _, _, _⟩
  have hO_fix : reflectPerpBisector B C O = O :=
    reflectPerpBisector_of_dist_eq (hB_O.trans hC_O.symm)
  have hrefl_O (X : P2) : reflOrthoVec (B - C) (X - O) = reflectPerpBisector B C X - O := by
    rw [reflOrthoVec, ← reflectPerpBisector_sub_eq B C X O, hO_fix]
  have hB : reflOrthoVec (B - C) (B - O) = C - O := by rw [hrefl_O, reflectPerpBisector_left]
  have hC : reflOrthoVec (B - C) (C - O) = B - O := by rw [hrefl_O, reflectPerpBisector_right]
  have hHA'_eq : H_A' = O + (B - O) + (C - O) + (D' - O) := by
    have h1 := hrefl_O H_A
    rw [show H_A - O = (B - O) + (C - O) + (D - O) by rw [hHA_eq]; abel,
      reflOrthoVec_add, reflOrthoVec_add, hB, hC, hrefl_O D] at h1
    dsimp only [D', H_A']; calc reflectPerpBisector B C H_A
        = O + (reflectPerpBisector B C H_A - O) := by abel
      _ = O + (B - O) + (C - O) + (reflectPerpBisector B C D - O) := by rw [← h1]; abel
  have hHD'_eq : H_D' = O + (A' - O) + (B - O) + (C - O) := by
    have h1 := hrefl_O H_D
    rw [show H_D - O = (A - O) + (B - O) + (C - O) by rw [hHD_eq]; abel,
      reflOrthoVec_add, reflOrthoVec_add, hrefl_O A, hB, hC] at h1
    dsimp only [A', H_D']; calc reflectPerpBisector B C H_D
        = O + (reflectPerpBisector B C H_D - O) := by abel
      _ = O + (reflectPerpBisector B C A - O) + (B - O) + (C - O) := by rw [← h1]; abel
  have hAHD : A - H_D = (2 : ℝ) • (O - midpoint ℝ B C) := by
    rw [hHD_eq, midpoint_eq_smul_add, invOf_eq_inv]; module
  have hDHA : D - H_A = (2 : ℝ) • (O - midpoint ℝ B C) := by
    rw [hHA_eq, midpoint_eq_smul_add, invOf_eq_inv]; module
  have hnorm_DHA : ‖D - H_A‖ = 2 * dist O (midpoint ℝ B C) := by
    rw [hDHA, norm_smul, Real.norm_of_nonneg (by norm_num), dist_eq_norm]
  exact ⟨by rw [hHD_eq, hHA'_eq]; abel, by rw [hHA_eq, hHD'_eq]; abel,
    by rw [hAHD, norm_smul, Real.norm_of_nonneg (by norm_num), dist_eq_norm],
    hnorm_DHA, by rw [← dist_eq_norm, dist_reflectPerpBisector B C D H_A, dist_eq_norm, hnorm_DHA]⟩

/-- Reflection across the perpendicular bisector of $BC$ maps the line $k$ (through $P_D$ in
direction $A - D'$) onto the line $\ell$ (through $P_A$ in direction $D - A'$). -/
theorem reflectPerpBisector_mem_line_k_iff {A B C D O P_A P_D : P2} {R lam : ℝ}
    (h : IsCyclicQuad A B C D O R)
    (hPD : HasEulerLineParam O h.subTriangleD.orthocenter P_D lam)
    (hPA : HasEulerLineParam O h.subTriangleA.orthocenter P_A lam) (X : P2) :
    let A' := reflectPerpBisector B C A
    let D' := reflectPerpBisector B C D
    reflectPerpBisector B C X ∈ lineThroughDir P_A (D - A') ↔ X ∈ lineThroughDir P_D (A - D') := by
  intro A' D'
  rw [hasEulerLineParam_iff] at hPD hPA
  have hO_fix : reflectPerpBisector B C O = O :=
    reflectPerpBisector_of_dist_eq
      ((isCyclicQuad_iff.mp h).2.2.1.trans (isCyclicQuad_iff.mp h).2.2.2.1.symm)
  obtain ⟨_, hDA'_HA, _, _, _⟩ := parallelogram_refl_orthocenters h
  have hrefl_sub (U V : P2) :
      reflectPerpBisector B C U - reflectPerpBisector B C V = reflOrthoVec (B - C) (U - V) :=
    reflectPerpBisector_sub_eq B C U V
  have hPD_refl : reflectPerpBisector B C P_D = P_A + (-lam) • (D - A') := by
    have h1 := hrefl_sub P_D O; have h2 := hrefl_sub h.subTriangleD.orthocenter O
    rw [hO_fix] at h2; rw [hO_fix, hPD, reflOrthoVec_smul, ← h2] at h1
    calc reflectPerpBisector B C P_D = O + (reflectPerpBisector B C P_D - O) := by abel
      _ = (O + lam • (h.subTriangleA.orthocenter - O)) +
            (-lam) • (h.subTriangleA.orthocenter -
              reflectPerpBisector B C h.subTriangleD.orthocenter) := by rw [h1]; module
      _ = P_A + (-lam) • (D - A') := by rw [← hPA, add_sub_cancel, hDA'_HA]
  have hdir_pair (U V : P2) :
      reflOrthoVec (B - C) (U - reflectPerpBisector B C V) = -(V - reflectPerpBisector B C U) := by
    have h1 := hrefl_sub U (reflectPerpBisector B C V); rw [reflectPerpBisector_involutive] at h1
    change reflectPerpBisector B C U - V = _ at h1; rw [← h1]; abel
  have hdir : reflOrthoVec (B - C) (A - D') = -(D - A') := hdir_pair A D
  have hdir' : reflOrthoVec (B - C) (D - A') = -(A - D') := hdir_pair D A
  have hline_step (P v w : P2) (t : ℝ) (hv : reflOrthoVec (B - C) v = -w) :
      reflectPerpBisector B C (P + t • v) = reflectPerpBisector B C P + (-t) • w := by
    have h1 := hrefl_sub (P + t • v) P; rw [add_sub_cancel_left, reflOrthoVec_smul, hv] at h1
    calc reflectPerpBisector B C (P + t • v)
        = reflectPerpBisector B C P + (reflectPerpBisector B C (P + t • v) -
            reflectPerpBisector B C P) := by abel
      _ = reflectPerpBisector B C P + (-t) • w := by rw [h1]; module
  have hPA_refl : reflectPerpBisector B C P_A = P_D + (-lam) • (A - D') := by
    have h2 := congrArg (reflectPerpBisector B C) hPD_refl
    rw [reflectPerpBisector_involutive, hline_step P_A (D - A') (A - D') (-lam) hdir'] at h2
    calc reflectPerpBisector B C P_A
        = (reflectPerpBisector B C P_A + (- -lam) • (A - D')) + (-lam) • (A - D') := by module
      _ = P_D + (-lam) • (A - D') := by rw [← h2]
  constructor
  · rintro ⟨t, ht⟩; refine ⟨-lam - t, ?_⟩
    have hinv := congrArg (reflectPerpBisector B C) ht
    rw [reflectPerpBisector_involutive, hline_step P_A (D - A') (A - D') t hdir', hPA_refl] at hinv
    rw [hinv]; module
  · rintro ⟨t, rfl⟩; refine ⟨-lam - t, ?_⟩
    rw [hline_step P_D (A - D') (D - A') t hdir, hPD_refl]; module

/-- When `k` and `ℓ` are not parallel (`⟪A - D', B - C⟫_ℝ ≠ 0`), they have a unique intersection
point `T`, which lies on the perpendicular bisector of `BC` (`dist T B = dist T C`), with `T = O`
when `lam = 0`. -/
theorem existsUnique_inter_line_k_l_on_perpBisector {A B C D O P_A P_D : P2} {R lam : ℝ}
    (h : IsCyclicQuad A B C D O R)
    (hPD : HasEulerLineParam O h.subTriangleD.orthocenter P_D lam)
    (hPA : HasEulerLineParam O h.subTriangleA.orthocenter P_A lam)
    (hnonpar : ⟪A - reflectPerpBisector B C D, B - C⟫_ℝ ≠ 0) :
    let A' := reflectPerpBisector B C A
    let D' := reflectPerpBisector B C D
    ∃! T : P2, T ∈ lineThroughDir P_D (A - D') ∧ T ∈ lineThroughDir P_A (D - A') ∧
      dist T B = dist T C ∧ (lam = 0 → T = O) := by
  intro A' D'
  rw [hasEulerLineParam_iff] at hPD hPA
  rcases isCyclicQuad_iff.mp h with ⟨_, hA, hB, hC, hD, _, _, hAD, hBC, _, _⟩
  have hBC_ne : B - C ≠ 0 := sub_ne_zero.mpr hBC
  have hBC2 : ‖B - C‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hBC_ne)
  have hu : A - D' ≠ 0 := fun h0 ↦ hnonpar (by simp [D', h0])
  have hv : D - A' ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (reflectPerpBisector B C) (sub_eq_zero.mp h0)
    simp only [A', reflectPerpBisector_involutive] at h1
    exact hu (sub_eq_zero.mpr h1.symm)
  have hdir_v : D - A' = -reflOrthoVec (B - C) (A - D') := by
    have h1 := reflectPerpBisector_sub_eq B C A D'; rw [reflectPerpBisector_involutive] at h1
    change A' - D = reflOrthoVec (B - C) (A - D') at h1; rw [← h1]; abel
  have hli : LinearIndependent ℝ ![A - D', D - A'] := by
    rw [linearIndependent_fin2]; refine ⟨hv, fun r hr ↦ ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hr
    have hinner := congrArg (⟪·, B - C⟫_ℝ) hr
    rw [inner_smul_left, RCLike.conj_to_real, hdir_v, inner_neg_left,
      reflOrthoVec_inner_self, neg_neg] at hinner
    have hr_eq : r = 1 := by
      have hmul : (r - 1) * ⟪A - D', B - C⟫_ℝ = 0 := by linear_combination hinner
      linarith [(mul_eq_zero.mp hmul).resolve_right hnonpar]
    rw [hr_eq, one_smul] at hr
    have hneg : reflOrthoVec (B - C) (A - D') = -(A - D') := by
      apply neg_inj.mp; rw [← hdir_v, hr]; abel
    let s : ℝ := ⟪A - D', B - C⟫_ℝ / ‖B - C‖ ^ 2
    have hs_ne : s ≠ 0 := div_ne_zero hnonpar hBC2
    have hAD'_par : A - D' = s • (B - C) := by
      have h1 : (2 : ℝ) • (A - D') = ((2 * ⟪A - D', B - C⟫_ℝ) / ‖B - C‖ ^ 2) • (B - C) := by
        calc (2 : ℝ) • (A - D') = (A - D') - -(A - D') := by module
          _ = (A - D') - reflOrthoVec (B - C) (A - D') := by rw [← hneg]
          _ = ((2 * ⟪A - D', B - C⟫_ℝ) / ‖B - C‖ ^ 2) • (B - C) := by rw [reflOrthoVec]; module
      have h2 := congrArg ((1 / 2 : ℝ) • ·) h1
      rw [smul_smul, smul_smul] at h2
      convert h2 using 1 <;> [norm_num; (dsimp [s]; congr 1; ring)]
    have hD'O_norm : ‖D' - O‖ ^ 2 = ‖A - O‖ ^ 2 := by
      rw [← dist_eq_norm, ← dist_eq_norm,
        dist_reflectPerpBisector_center (hB.trans hC.symm) D, hD, hA]
    have hD'O_eq : D' - O = (A - O) - s • (B - C) := by
      calc D' - O = (A - O) - (A - D') := by abel
        _ = (A - O) - s • (B - C) := by rw [hAD'_par]
    have hD'O_norm' : ⟪D' - O, D' - O⟫_ℝ = ⟪A - O, A - O⟫_ℝ := by
      simpa only [real_inner_self_eq_norm_sq] using hD'O_norm
    rw [hD'O_eq, inner_sub_left (A - O), inner_sub_right (A - O),
      inner_sub_right (s • (B - C)), inner_smul_right, inner_smul_left,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      real_inner_comm (B - C) (A - O), real_inner_self_eq_norm_sq] at hD'O_norm'
    simp only [real_inner_self_eq_norm_sq] at hD'O_norm'
    rw [real_inner_comm (A - O) (B - C)] at hD'O_norm'
    have hs_val : s = (2 * ⟪A - O, B - C⟫_ℝ) / ‖B - C‖ ^ 2 := by
      have hmul : s * (s * ‖B - C‖ ^ 2 - 2 * ⟪A - O, B - C⟫_ℝ) = 0 := by linarith [hD'O_norm']
      have hsub := (mul_eq_zero.mp hmul).resolve_left hs_ne
      field_simp [hBC2]; linarith
    have hO_mid : ⟪O - midpoint ℝ B C, B - C⟫_ℝ = 0 :=
      inner_sub_midpoint_eq_zero_of_dist_eq (by simpa only [dist_comm] using hB.trans hC.symm)
    have hA_mid : ⟪A - midpoint ℝ B C, B - C⟫_ℝ = ⟪A - O, B - C⟫_ℝ := by
      rw [show A - midpoint ℝ B C = (A - O) + (O - midpoint ℝ B C) by abel,
        inner_add_left, hO_mid, add_zero]
    have hA'_eq_D' : A' = D' := by
      dsimp only [A']; rw [reflectPerpBisector_def, hA_mid, ← hs_val, ← hAD'_par]; abel
    have hAD_eq := congrArg (reflectPerpBisector B C) hA'_eq_D'
    simp only [A', D', reflectPerpBisector_involutive] at hAD_eq
    exact hAD hAD_eq
  have hspan : Submodule.span ℝ (Set.range ![A - D', D - A']) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by simp [finrank_span_eq_card hli])
  have hmem : P_A - P_D ∈ Submodule.span ℝ ({A - D', D - A'} : Set P2) := by
    rw [show ({A - D', D - A'} : Set P2) = Set.range ![A - D', D - A'] by ext x; simp [or_comm],
      hspan]; exact Submodule.mem_top
  obtain ⟨c₀, c₁, hc⟩ := Submodule.mem_span_pair.mp hmem
  let T := P_D + c₀ • (A - D')
  have hT_pa : T = P_A + (-c₁) • (D - A') := by
    calc T = P_D + (c₀ • (A - D') + c₁ • (D - A')) + (-c₁) • (D - A') := by module
      _ = P_A + (-c₁) • (D - A') := by rw [hc]; abel
  have hTk : T ∈ lineThroughDir P_D (A - D') := ⟨c₀, rfl⟩
  have hTl : T ∈ lineThroughDir P_A (D - A') := ⟨-c₁, hT_pa⟩
  have huniq : ∀ T' : P2, T' ∈ lineThroughDir P_D (A - D') → T' ∈ lineThroughDir P_A (D - A') →
      T' = T := by
    intro T' ⟨t', ht'⟩ ⟨s', hs'⟩
    have hcomb : (t' - c₀) • (A - D') + (-s' - c₁) • (D - A') = 0 := by
      have h1 : T' - T = (t' - c₀) • (A - D') := by rw [ht']; dsimp [T]; module
      have h2 : T' - T = (s' + c₁) • (D - A') := by rw [hs', hT_pa]; module
      calc (t' - c₀) • (A - D') + (-s' - c₁) • (D - A')
          = (t' - c₀) • (A - D') - (s' + c₁) • (D - A') := by module
        _ = (T' - T) - (T' - T) := by rw [← h1, ← h2]
        _ = 0 := sub_self _
    have hcoeffs := Fintype.linearIndependent_iff.mp hli ![t' - c₀, -s' - c₁]
      (by simpa [Fin.sum_univ_two] using hcomb)
    rw [ht', sub_eq_zero.mp (hcoeffs 0)]
  have hT_refl : reflectPerpBisector B C T = T := huniq _
    ((reflectPerpBisector_mem_line_k_iff h
      (hasEulerLineParam_iff.mpr hPD) (hasEulerLineParam_iff.mpr hPA)
      (reflectPerpBisector B C T)).mp (by rwa [reflectPerpBisector_involutive]))
    ((reflectPerpBisector_mem_line_k_iff h
      (hasEulerLineParam_iff.mpr hPD) (hasEulerLineParam_iff.mpr hPA) T).mpr hTk)
  refine ⟨T, ⟨hTk, hTl, (reflectPerpBisector_eq_self_iff_dist_eq hBC T).mp hT_refl, fun hlam0 ↦ ?_⟩,
    fun T' ⟨hT'k, hT'l, _, _⟩ ↦ huniq T' hT'k hT'l⟩
  have hPD_O : P_D = O := sub_eq_zero.mp (by rw [hPD, hlam0, zero_smul])
  have hPA_O : P_A = O := sub_eq_zero.mp (by rw [hPA, hlam0, zero_smul])
  exact (huniq O ⟨0, by simp [hPD_O]⟩ ⟨0, by simp [hPA_O]⟩).symm

/-- **Collinearity of $T$, $T_3$, and $\infty_D$**: for any point $T$ on the
perpendicular bisector of $BC$ (off $\Omega$, with $A \ne D'$ so $\infty_D$ has direction $A - D'$),
let $T_2$ be its isogonal conjugate in $\triangle BCD$ and $T_3$ be the isogonal conjugate of $T_2$
in $\triangle ABC$; then $T_3 - T$ is a real scalar multiple of $A - D'$. -/
theorem synthetic1_collinear_T_T3_inftyD {A B C D O T : P2} {R : ℝ}
    (h : IsCyclicQuad A B C D O R) (hAD' : A ≠ reflectPerpBisector B C D)
    (hT_bis : dist T B = dist T C) (hT_circ : dist T O ≠ R)
    (hT2_circ : dist (isogonalConjugate h.affineIndependent_BCD T) O ≠ R) :
    let T₂ := isogonalConjugate h.affineIndependent_BCD T
    let T₃ := isogonalConjugate h.affineIndependent_ABC T₂
    let D' := reflectPerpBisector B C D
    ∃ r : ℝ, T₃ - T = r • (A - D') := by
  intro T₂ T₃ D'
  obtain ⟨a, b, c, d, hAn, hBn, hCn, hDn, ha, hb, hc, hd, hab, hac, _, hbc, hbd, hcd⟩ :=
    exists_unitCircle_coords_of_isCyclicQuad h
  rcases isCyclicQuad_iff.mp h with ⟨hR, hA, hB, hC, hD, _, _, _, hBC, _, _⟩
  let t := eucToComplex (simNormalize O R T)
  have hTn : simNormalize O R T = complexToEuc t := (complexToEuc_eucToComplex _).symm
  have ha0 := unit_ne_zero ha; have hb0 := unit_ne_zero hb
  have hc0 := unit_ne_zero hc; have hd0 := unit_ne_zero hd
  have hsa := unit_star_inv ha; have hsb := unit_star_inv hb
  have hsc := unit_star_inv hc; have hsd := unit_star_inv hd
  have hT_refl_n : reflectPerpBisector (simNormalize O R B) (simNormalize O R C)
      (simNormalize O R T) = simNormalize O R T :=
    (reflectPerpBisector_eq_self_iff_dist_eq
      (simNormalize_injective O hR.ne' |>.ne hBC) _).mpr
      (by rw [dist_simNormalize O hR, dist_simNormalize O hR, hT_bis])
  have ht_star : star t = t / (b * c) := by
    have h1 := congrArg eucToComplex hT_refl_n
    rw [hBn, hCn, hTn, reflectPerpBisector_unitCircle hb hc hbc, eucToComplex_complexToEuc] at h1
    field_simp [hb0, hc0]; linear_combination h1
  have ht_norm : ‖t‖ ≠ 1 := norm_eucToComplex_simNormalize_ne_one hR hT_circ
  obtain ⟨t₂, ht₂_def, ht₂_eq⟩ : ∃ t₂ : ℂ, t₂ = complexIsogonalConj b c d t ∧
      simNormalize O R T₂ = complexToEuc t₂ :=
    ⟨_, rfl, simNormalize_isogonalConjugate_unitCircle hR hB hC hD
      h.affineIndependent_BCD hT_circ hb hc hd hbc hbd hcd ht_norm hBn hCn hDn hTn⟩
  have ht2_norm : ‖t₂‖ ≠ 1 := by
    have h1 := norm_eucToComplex_simNormalize_ne_one hR hT2_circ
    rwa [ht₂_eq, eucToComplex_complexToEuc] at h1
  obtain ⟨t₃, ht₃_def, ht₃_eq⟩ : ∃ t₃ : ℂ, t₃ = complexIsogonalConj a b c t₂ ∧
      simNormalize O R T₃ = complexToEuc t₃ :=
    ⟨_, rfl, simNormalize_isogonalConjugate_unitCircle hR hA hB hC
      h.affineIndependent_ABC hT2_circ ha hb hc hab hac hbc ht2_norm hAn hBn hCn ht₂_eq⟩
  have hE1 : t + t₂ + d * t * star t₂ = b + c + d := by
    have hspec := complexIsogonalConj_spec hb hc hd ht_norm
    rw [← ht₂_def, ht_star] at hspec
    have h1 : b * c * d * (t / (b * c)) * star t₂ = d * t * star t₂ := by field_simp [hb0, hc0]
    rwa [h1] at hspec
  have hE1_star : d * t + b * c * d * star t₂ + t * t₂ = c * d + b * d + b * c := by
    have hc1 := congrArg star hE1
    simp only [star_add, star_mul, star_star, ht_star, hsb, hsc, hsd] at hc1
    field_simp [hb0, hc0, hd0] at hc1; linear_combination hc1
  have hE2 : t₂ + t₃ + a * b * c * star t₂ * star t₃ = a + b + c := by
    rw [ht₃_def]; exact complexIsogonalConj_spec ha hb hc ht2_norm
  have hE2_star : a * b * c * star t₂ + a * b * c * star t₃ + t₂ * t₃ = b * c + a * c + a * b := by
    have hc2 := congrArg star hE2
    simp only [star_add, star_mul, star_star, hsa, hsb, hsc] at hc2
    field_simp [ha0, hb0, hc0] at hc2; linear_combination hc2
  have h1_t2 : 1 - t₂ * star t₂ ≠ 0 := by
    have hmul : t₂ * star t₂ = ((‖t₂‖ ^ 2 : ℝ) : ℂ) := by
      change t₂ * starRingEnd ℂ t₂ = _
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hmul]
    exact_mod_cast (fun h0 ↦
      ht2_norm ((sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith : ‖t₂‖ ^ 2 = 1 ^ 2)) :
      (1 : ℝ) - ‖t₂‖ ^ 2 ≠ 0)
  let polyP1 := t + t₂ + d * t * star t₂ - (b + c + d)
  let polyP2 := d * t + b * c * d * star t₂ + t * t₂ - (c * d + b * d + b * c)
  let polyQ1 := t₂ + t₃ + a * b * c * star t₂ * star t₃ - (a + b + c)
  let polyQ2 := a * b * c * star t₂ + a * b * c * star t₃ + t₂ * t₃ - (b * c + a * c + a * b)
  have hP1 : polyP1 = 0 := sub_eq_zero.mpr hE1; have hP2 : polyP2 = 0 := sub_eq_zero.mpr hE1_star
  have hQ1 : polyQ1 = 0 := sub_eq_zero.mpr hE2; have hQ2 : polyQ2 = 0 := sub_eq_zero.mpr hE2_star
  have htarget : d * (t₃ - t) + a * b * c * star (t₃ - t) = 0 := by
    apply (mul_eq_zero.mp _).resolve_left (mul_ne_zero (mul_ne_zero hb0 hc0) hd0)
    apply (mul_eq_zero.mp _).resolve_left h1_t2; rw [star_sub, ht_star]
    let Q_s2 := (d + t₂) * polyP1 - (1 + d * star t₂) * polyP2
    let R_elim := t * polyP2 - b * c * polyP1
    have hid : (1 - t₂ * star t₂) *
        (b * c * d * (d * (t₃ - t) + a * b * c * (star t₃ - t / (b * c)))) =
        b * c * d * ((d - t₂) * polyQ1 + (1 - d * star t₂) * polyQ2) -
        a * b * c * Q_s2 +
        (-b * c * d - a * b * c + a * t * t₂ + d * t * t₂) * polyP2 -
        (a + d) * t₂ * R_elim := by
      dsimp [Q_s2, R_elim, polyP1, polyP2, polyQ1, polyQ2]; field_simp [hb0, hc0]; ring
    rw [hid]; dsimp [Q_s2, R_elim]; rw [hP1, hP2, hQ1, hQ2]; ring
  have hAD'_n : simNormalize O R A - simNormalize O R D' ≠ 0 :=
    fun h0 ↦ hAD' (simNormalize_injective O hR.ne' (sub_eq_zero.mp h0))
  have hrel_n : eucToComplex (simNormalize O R T₃ - simNormalize O R T) *
      star (eucToComplex (simNormalize O R A - simNormalize O R D')) =
      star (eucToComplex (simNormalize O R T₃ - simNormalize O R T)) *
        eucToComplex (simNormalize O R A - simNormalize O R D') := by
    rw [ht₃_eq, hTn, simNormalize_reflectPerpBisector O hR.ne', hAn, hBn, hCn, hDn,
      eucToComplex_sub, eucToComplex_sub, eucToComplex_complexToEuc, eucToComplex_complexToEuc,
      eucToComplex_complexToEuc, reflectPerpBisector_unitCircle hb hc hbc,
      star_sub, star_mul, star_mul, star_star, hsa, hsb, hsc, hsd]
    field_simp [ha0, hb0, hc0, hd0]
    linear_combination (b * c - a * d) * htarget
  obtain ⟨r, hr⟩ := exists_real_smul_of_mul_star_eq hAD'_n hrel_n
  rw [simNormalize_sub, simNormalize_sub] at hr
  have h1 := congrArg (R • ·) hr
  rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul, smul_comm R r, smul_smul, smul_smul,
    mul_assoc r R R⁻¹, mul_inv_cancel₀ hR.ne', mul_one] at h1
  exact ⟨r, h1⟩

private lemma isogonalConjugate_involutive_of_dist_ne {A B C O X : P2} {R : ℝ}
    (hR : 0 < R) (hA : dist A O = R) (hB : dist B O = R) (hC : dist C O = R)
    (hABC : AffineIndependent ℝ ![A, B, C])
    (hX : dist X O ≠ R) (hX' : dist (isogonalConjugate hABC X) O ≠ R) :
    isogonalConjugate hABC (isogonalConjugate hABC X) = X := by
  let a := eucToComplex (simNormalize O R A); let b := eucToComplex (simNormalize O R B)
  let c := eucToComplex (simNormalize O R C); let p := eucToComplex (simNormalize O R X)
  have ha : ‖a‖ = 1 := by rw [norm_eucToComplex, norm_simNormalize_eq_one O hR hA]
  have hb : ‖b‖ = 1 := by rw [norm_eucToComplex, norm_simNormalize_eq_one O hR hB]
  have hc : ‖c‖ = 1 := by rw [norm_eucToComplex, norm_simNormalize_eq_one O hR hC]
  have hne_idx {i j : Fin 3} (hij : i ≠ j) :=
    simNormalize_eucToComplex_ne (O := O) hR (hABC.injective.ne hij)
  have hab : a ≠ b := hne_idx (by decide : (0 : Fin 3) ≠ 1)
  have hac : a ≠ c := hne_idx (by decide : (0 : Fin 3) ≠ 2)
  have hbc : b ≠ c := hne_idx (by decide : (1 : Fin 3) ≠ 2)
  have hp : ‖p‖ ≠ 1 := norm_eucToComplex_simNormalize_ne_one hR hX
  have hnorm1 := simNormalize_isogonalConjugate_unitCircle hR hA hB hC hABC hX
    ha hb hc hab hac hbc hp (complexToEuc_eucToComplex _).symm (complexToEuc_eucToComplex _).symm
    (complexToEuc_eucToComplex _).symm (complexToEuc_eucToComplex _).symm
  let q := complexIsogonalConj a b c p
  have hq : ‖q‖ ≠ 1 := by
    have h1 := norm_eucToComplex_simNormalize_ne_one hR hX'
    rwa [hnorm1, eucToComplex_complexToEuc] at h1
  have hnorm2 := simNormalize_isogonalConjugate_unitCircle hR hA hB hC hABC hX'
    ha hb hc hab hac hbc hq (complexToEuc_eucToComplex _).symm (complexToEuc_eucToComplex _).symm
    (complexToEuc_eucToComplex _).symm hnorm1
  have hqp : complexIsogonalConj a b c q = p :=
    ((complexIsogonalConj_iff ha hb hc hq).mp
      (by linear_combination complexIsogonalConj_spec ha hb hc hp)).symm
  apply simNormalize_injective O hR.ne'; rw [hnorm2, hqp, complexToEuc_eucToComplex]

private lemma prop_triple_of_cross_ne {α₁ β₁ γ₁ α₂ β₂ γ₂ kα kβ kγ : ℝ}
    (hkα : kα ≠ 0) (h1_ne : α₁ ≠ 0 ∨ β₁ ≠ 0 ∨ γ₁ ≠ 0)
    (h1_ab : α₁ * kβ = β₁ * kα) (h1_ac : α₁ * kγ = γ₁ * kα)
    (h2_ab : α₂ * kβ = β₂ * kα) (h2_ac : α₂ * kγ = γ₂ * kα) :
    ∃ c : ℝ, α₂ = c * α₁ ∧ β₂ = c * β₁ ∧ γ₂ = c * γ₁ := by
  have hα₁ : α₁ ≠ 0 := fun h0 ↦ h1_ne.elim (· h0) fun h23 ↦ h23.elim
    (fun hb0 ↦ hkα ((mul_eq_zero.mp
      (by simpa [h0, hb0] using h1_ab.symm : β₁ * kα = 0)).resolve_left hb0))
    (fun hc0 ↦ hkα ((mul_eq_zero.mp
      (by simpa [h0, hc0] using h1_ac.symm : γ₁ * kα = 0)).resolve_left hc0))
  refine ⟨α₂ / α₁, (div_mul_cancel₀ _ hα₁).symm, mul_right_cancel₀ hkα ?_, mul_right_cancel₀ hkα ?_⟩
  · calc β₂ * kα = α₂ * kβ := h2_ab.symm
      _ = (α₂ / α₁) * (α₁ * kβ) := by field_simp [hα₁]
      _ = (α₂ / α₁) * (β₁ * kα) := by rw [h1_ab]
      _ = α₂ / α₁ * β₁ * kα := by ring
  · calc γ₂ * kα = α₂ * kγ := h2_ac.symm
      _ = (α₂ / α₁) * (α₁ * kγ) := by field_simp [hα₁]
      _ = (α₂ / α₁) * (γ₁ * kα) := by rw [h1_ac]
      _ = α₂ / α₁ * γ₁ * kα := by ring

private lemma circumconic_eq_of_five_points {A B C D P : P2}
    (hABC : AffineIndependent ℝ ![A, B, C])
    (hD : ∀ i : Fin 3, baryToProj hABC D i ≠ 0)
    (hP : ∀ i : Fin 3, baryToProj hABC P i ≠ 0)
    (hPD : P ≠ D)
    {α₁ β₁ γ₁ α₂ β₂ γ₂ : ℝ}
    (h1_ne : α₁ ≠ 0 ∨ β₁ ≠ 0 ∨ γ₁ ≠ 0)
    (h1D : IsOnConic (cartesianCircumconicMatrix A B C α₁ β₁ γ₁) (affineToProj D))
    (h1P : IsOnConic (cartesianCircumconicMatrix A B C α₁ β₁ γ₁) (affineToProj P))
    (h2D : IsOnConic (cartesianCircumconicMatrix A B C α₂ β₂ γ₂) (affineToProj D))
    (h2P : IsOnConic (cartesianCircumconicMatrix A B C α₂ β₂ γ₂) (affineToProj P)) :
    ∃ c : ℝ, α₂ = c * α₁ ∧ β₂ = c * β₁ ∧ γ₂ = c * γ₁ := by
  rw [isOnConic_cartesianCircumconicMatrix_iff hABC,
    isOnConic_circumconicMatrix_iff] at h1D h1P h2D h2P
  set d := baryToProj hABC D; set p := baryToProj hABC P
  let u₀ := d 1 * d 2; let v₀ := d 2 * d 0; let w₀ := d 0 * d 1
  let u₁ := p 1 * p 2; let v₁ := p 2 * p 0; let w₁ := p 0 * p 1
  have hnonprop : u₀ * v₁ - v₀ * u₁ ≠ 0 ∨ v₀ * w₁ - w₀ * v₁ ≠ 0 ∨ w₀ * u₁ - u₀ * w₁ ≠ 0 := by
    by_contra hprop; push Not at hprop
    obtain ⟨huv, _, hwu⟩ := hprop
    have hr01 : p 0 * d 1 = d 0 * p 1 := sub_eq_zero.mp ((mul_eq_zero.mp (by
      dsimp [u₀, v₀, u₁, v₁] at huv; linear_combination huv :
        (p 0 * d 1 - d 0 * p 1) * (d 2 * p 2) = 0)).resolve_right (mul_ne_zero (hD 2) (hP 2)))
    have hr02 : p 0 * d 2 = d 0 * p 2 := sub_eq_zero.mp ((mul_eq_zero.mp (by
      dsimp [u₀, w₀, u₁, w₁] at hwu; linear_combination -hwu :
        (p 0 * d 2 - d 0 * p 2) * (d 1 * p 1) = 0)).resolve_right (mul_ne_zero (hD 1) (hP 1)))
    have hsum_d := sum_baryToProj_three hABC D; have hsum_p := sum_baryToProj_three hABC P
    have hp0_eq : p 0 = d 0 := by
      have h1 : p 0 * (d 0 + d 1 + d 2) = d 0 * (p 0 + p 1 + p 2) := by
        linear_combination hr01 + hr02
      rwa [hsum_d, hsum_p, mul_one, mul_one] at h1
    have hp_eq : p = d := by
      ext i; fin_cases i
      · exact hp0_eq
      · change p 1 = d 1; exact mul_left_cancel₀ (hD 0) (by rw [← hr01, hp0_eq])
      · change p 2 = d 2; exact mul_left_cancel₀ (hD 0) (by rw [← hr02, hp0_eq])
    apply hPD
    rw [← baryPoint_baryToProj_eq_self hABC P, ← baryPoint_baryToProj_eq_self hABC D]
    change baryPoint A B C (p 0) (p 1) (p 2) = baryPoint A B C (d 0) (d 1) (d 2); rw [hp_eq]
  let kα := v₀ * w₁ - w₀ * v₁; let kβ := w₀ * u₁ - u₀ * w₁; let kγ := u₀ * v₁ - v₀ * u₁
  have hprop_k (α β γ : ℝ) (eqD : α * (d 1 * d 2) + β * (d 2 * d 0) + γ * (d 0 * d 1) = 0)
      (eqP : α * (p 1 * p 2) + β * (p 2 * p 0) + γ * (p 0 * p 1) = 0) :
      α * kβ = β * kα ∧ α * kγ = γ * kα ∧ β * kγ = γ * kβ :=
    ⟨by dsimp only [kα, kβ, u₀, v₀, w₀, u₁, v₁, w₁]
        linear_combination -p 0 * p 1 * eqD + d 0 * d 1 * eqP,
     by dsimp only [kα, kγ, u₀, v₀, w₀, u₁, v₁, w₁]
        linear_combination p 2 * p 0 * eqD - d 2 * d 0 * eqP,
     by dsimp only [kβ, kγ, u₀, v₀, w₀, u₁, v₁, w₁]
        linear_combination -p 1 * p 2 * eqD + d 1 * d 2 * eqP⟩
  obtain ⟨h1_ab, h1_ac, h1_bc⟩ :=
    hprop_k α₁ β₁ γ₁ (by linear_combination h1D) (by linear_combination h1P)
  obtain ⟨h2_ab, h2_ac, h2_bc⟩ :=
    hprop_k α₂ β₂ γ₂ (by linear_combination h2D) (by linear_combination h2P)
  rcases hnonprop with hkγ | hkα | hkβ
  · obtain ⟨c, hcγ, hcα, hcβ⟩ := prop_triple_of_cross_ne hkγ
      (h1_ne.elim (Or.inr ∘ Or.inl) fun h23 ↦ h23.elim (Or.inr ∘ Or.inr) Or.inl)
      h1_ac.symm h1_bc.symm h2_ac.symm h2_bc.symm
    exact ⟨c, hcα, hcβ, hcγ⟩
  · exact prop_triple_of_cross_ne hkα h1_ne h1_ab h1_ac h2_ab h2_ac
  · obtain ⟨c, hcβ, hcα, hcγ⟩ := prop_triple_of_cross_ne hkβ
      (h1_ne.elim (Or.inr ∘ Or.inl) fun h23 ↦ h23.elim Or.inl (Or.inr ∘ Or.inr))
      h1_ab.symm h1_bc h2_ab.symm h2_bc
    exact ⟨c, hcα, hcβ, hcγ⟩

private lemma circumcircle_point_bary_ne_zero {A B C D O : P2} {R : ℝ}
    (h : IsCyclicQuad A B C D O R) :
    ∀ i : Fin 3, baryToProj h.affineIndependent_ABC D i ≠ 0 := by
  intro i hi
  have hsum := sum_baryToProj_three h.affineIndependent_ABC D
  have hD_lin : D = baryToProj h.affineIndependent_ABC D 0 • A +
      baryToProj h.affineIndependent_ABC D 1 • B +
      baryToProj h.affineIndependent_ABC D 2 • C := by
    nth_rw 1 [(baryPoint_baryToProj_eq_self h.affineIndependent_ABC D).symm]
    rw [baryPoint_eq_linear_combination _ _ _ (hsum ▸ one_ne_zero), hsum, inv_one,
      one_mul, one_mul, one_mul]
  have hnot_col (X Y : P2) (t : ℝ) (hD_eq : D = (1 - t) • X + t • Y)
      (hXYD : AffineIndependent ℝ ![X, Y, D]) : False := by
    have hmem : D ∈ affineSpan ℝ ({X, Y} : Set P2) := by
      rw [hD_eq, ← AffineMap.lineMap_apply_module]
      exact AffineMap.lineMap_mem_affineSpan_pair t X Y
    have hnc := affineIndependent_iff_not_collinear_set.mp hXYD
    rw [show ({X, Y, D} : Set P2) = insert D ({X, Y} : Set P2) by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto] at hnc
    exact hnc ((collinear_insert_iff_of_mem_affineSpan hmem).mpr (collinear_pair ℝ X Y))
  rcases i with ⟨_ | _ | _ | i, hi_lt⟩
  · change baryToProj h.affineIndependent_ABC D 0 = 0 at hi
    refine hnot_col B C (baryToProj h.affineIndependent_ABC D 2) ?_ h.affineIndependent_BCD
    rw [hi, show baryToProj h.affineIndependent_ABC D 1 =
      1 - baryToProj h.affineIndependent_ABC D 2 by linarith] at hD_lin
    nth_rw 1 [hD_lin]; module
  · change baryToProj h.affineIndependent_ABC D 1 = 0 at hi
    refine hnot_col A C (baryToProj h.affineIndependent_ABC D 2) ?_ h.affineIndependent_ACD
    rw [hi, show baryToProj h.affineIndependent_ABC D 0 =
      1 - baryToProj h.affineIndependent_ABC D 2 by linarith] at hD_lin
    nth_rw 1 [hD_lin]; module
  · change baryToProj h.affineIndependent_ABC D 2 = 0 at hi
    refine hnot_col A B (baryToProj h.affineIndependent_ABC D 1) ?_ h.affineIndependent_ABD
    rw [hi, show baryToProj h.affineIndependent_ABC D 0 =
      1 - baryToProj h.affineIndependent_ABC D 1 by linarith] at hD_lin
    nth_rw 1 [hD_lin]; module
  · omega

private lemma baryLine_through_point_dir {A B C X D : P2}
    (hABC : AffineIndependent ℝ ![A, B, C])
    (hD_ne : isogonalAsymptoteDir hABC D ≠ 0)
    (hD_sum : (projIsogonal (‖B -ᵥ C‖ ^ 2) (‖C -ᵥ A‖ ^ 2) (‖A -ᵥ B‖ ^ 2) (baryToProj hABC D)) 0 +
      (projIsogonal (‖B -ᵥ C‖ ^ 2) (‖C -ᵥ A‖ ^ 2) (‖A -ᵥ B‖ ^ 2) (baryToProj hABC D)) 1 +
      (projIsogonal (‖B -ᵥ C‖ ^ 2) (‖C -ᵥ A‖ ^ 2) (‖A -ᵥ B‖ ^ 2) (baryToProj hABC D)) 2 = 0) :
    let d := projIsogonal (‖B -ᵥ C‖ ^ 2) (‖C -ᵥ A‖ ^ 2) (‖A -ᵥ B‖ ^ 2) (baryToProj hABC D)
    let x := baryToProj hABC X
    let u := x 1 * d 2 - x 2 * d 1
    let v := x 2 * d 0 - x 0 * d 2
    let w := x 0 * d 1 - x 1 * d 0
    ![u, v, w] ≠ (0 : Fin 3 → ℝ) ∧
    (∀ Y : P2, Y ∈ lineThroughDir X (isogonalAsymptoteDir hABC D) → Y ∈ baryLine hABC u v w) ∧
    u * d 0 + v * d 1 + w * d 2 = 0 := by
  intro d x u v w
  have hx_sum := sum_baryToProj_three hABC X
  have hne : ![u, v, w] ≠ (0 : Fin 3 → ℝ) := by
    intro h0; apply hD_ne
    have hu0 : x 1 * d 2 - x 2 * d 1 = 0 := congrFun h0 0
    have hv0 : x 2 * d 0 - x 0 * d 2 = 0 := congrFun h0 1
    have hw0 : x 0 * d 1 - x 1 * d 0 = 0 := congrFun h0 2
    have hcomp (i : Fin 3) (hrel : d i * (x 0 + x 1 + x 2) = x i * (d 0 + d 1 + d 2)) :
        d i = 0 := by rwa [hx_sum, hD_sum, mul_one, mul_zero] at hrel
    have hd_zero : d = 0 := by
      ext i; fin_cases i
      · exact hcomp 0 (by linear_combination hv0 - hw0)
      · exact hcomp 1 (by linear_combination hw0 - hu0)
      · exact hcomp 2 (by linear_combination hu0 - hv0)
    rw [isogonalAsymptoteDir_def]; change d 0 • A + d 1 • B + d 2 • C = 0
    rw [congrFun hd_zero 0, congrFun hd_zero 1, congrFun hd_zero 2]; simp
  have htop : affineSpan ℝ (Set.range ![A, B, C]) = ⊤ :=
    (hABC.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr (by simp)
  have hX_rec : X = x 0 • A + x 1 • B + x 2 • C := by
    nth_rw 1 [(baryPoint_baryToProj_eq_self hABC X).symm]
    rw [baryPoint_eq_linear_combination _ _ _ (hx_sum ▸ one_ne_zero), hx_sum, inv_one,
      one_mul, one_mul, one_mul]
  refine ⟨hne, ?_, by dsimp [u, v, w]; ring⟩
  rintro Y ⟨t, rfl⟩
  refine (mem_baryLine_iff hABC u v w _).mpr ⟨htop ▸ AffineSubspace.mem_top ℝ _ _, ?_⟩
  have hY_bary : baryToProj hABC (X + t • isogonalAsymptoteDir hABC D) =
      ![x 0 + t * d 0, x 1 + t * d 1, x 2 + t * d 2] := by
    have hsumY : (x 0 + t * d 0) + (x 1 + t * d 1) + (x 2 + t * d 2) = 1 := by
      linear_combination hx_sum + t * hD_sum
    have hpt : baryPoint A B C (x 0 + t * d 0) (x 1 + t * d 1) (x 2 + t * d 2) =
        X + t • isogonalAsymptoteDir hABC D := by
      rw [baryPoint_eq_linear_combination _ _ _ (hsumY ▸ one_ne_zero), hsumY, inv_one,
        one_mul, one_mul, one_mul, hX_rec, isogonalAsymptoteDir_def]
      change _ = (x 0 • A + x 1 • B + x 2 • C) + t • (d 0 • A + d 1 • B + d 2 • C); module
    rw [← hpt, baryToProj_baryPoint hABC (hsumY ▸ one_ne_zero), baryWeights_def, hsumY, inv_one]
    ext i; fin_cases i <;> simp
  have hproj (i : Fin 3) : spanBaryCoord hABC i
      ⟨X + t • isogonalAsymptoteDir hABC D, htop ▸ AffineSubspace.mem_top ℝ _ _⟩ =
      baryToProj hABC (X + t • isogonalAsymptoteDir hABC D) i := by
    rw [baryToProj_apply,
      orthBaryCoord_of_mem_affineSpan hABC (htop ▸ AffineSubspace.mem_top ℝ _ _) i]
  simp only [hproj, hY_bary, Matrix.cons_val]; dsimp [u, v, w]; ring

private lemma isOnConic_cart_bary_iff {A B C X : P2}
    (hABC : AffineIndependent ℝ ![A, B, C]) (α β γ : ℝ) :
    IsAffineOnConic (cartesianCircumconicMatrix A B C α β γ) X ↔
      α * baryToProj hABC X 1 * baryToProj hABC X 2 +
        β * baryToProj hABC X 2 * baryToProj hABC X 0 +
        γ * baryToProj hABC X 0 * baryToProj hABC X 1 = 0 := by
  rw [isAffineOnConic_iff, isOnConic_cartesianCircumconicMatrix_iff hABC,
    isOnConic_circumconicMatrix_iff]

private lemma projIsogonal_sum_ne_zero_of_dist_ne {X Y Z O W : P2} {R : ℝ}
    (hXYZ : AffineIndependent ℝ ![X, Y, Z])
    (hX : dist X O = R) (hY : dist Y O = R) (hZ : dist Z O = R) (hW : dist W O ≠ R) :
    (projIsogonal (‖Y -ᵥ Z‖ ^ 2) (‖Z -ᵥ X‖ ^ 2) (‖X -ᵥ Y‖ ^ 2) (baryToProj hXYZ W)) 0 +
    (projIsogonal (‖Y -ᵥ Z‖ ^ 2) (‖Z -ᵥ X‖ ^ 2) (‖X -ᵥ Y‖ ^ 2) (baryToProj hXYZ W)) 1 +
    (projIsogonal (‖Y -ᵥ Z‖ ^ 2) (‖Z -ᵥ X‖ ^ 2) (‖X -ᵥ Y‖ ^ 2) (baryToProj hXYZ W)) 2 ≠ 0 := by
  intro h0; apply hW
  have hsum := sum_baryToProj_three hXYZ W
  rw [← baryPoint_baryToProj_eq_self hXYZ W,
    ← circumcenter_of_dist_eq hX hY hZ hXYZ, ← circumradius_of_dist_eq hX hY hZ hXYZ]
  refine (dist_baryPoint_circumcenter_eq_circumradius_iff
    (Affine.Simplex.mk ![X, Y, Z] hXYZ) (hsum ▸ one_ne_zero)).mpr ?_
  simp only [projIsogonal_zero, projIsogonal_one, projIsogonal_two, Matrix.cons_val,
    dist_eq_norm_vsub P2] at h0 ⊢
  linear_combination h0

private lemma projIsogonal_sum_eq_zero_of_dist_eq {X Y Z O W : P2} {R : ℝ}
    (hXYZ : AffineIndependent ℝ ![X, Y, Z])
    (hX : dist X O = R) (hY : dist Y O = R) (hZ : dist Z O = R) (hW : dist W O = R) :
    (projIsogonal (‖Y -ᵥ Z‖ ^ 2) (‖Z -ᵥ X‖ ^ 2) (‖X -ᵥ Y‖ ^ 2) (baryToProj hXYZ W)) 0 +
    (projIsogonal (‖Y -ᵥ Z‖ ^ 2) (‖Z -ᵥ X‖ ^ 2) (‖X -ᵥ Y‖ ^ 2) (baryToProj hXYZ W)) 1 +
    (projIsogonal (‖Y -ᵥ Z‖ ^ 2) (‖Z -ᵥ X‖ ^ 2) (‖X -ᵥ Y‖ ^ 2) (baryToProj hXYZ W)) 2 = 0 := by
  have hsum := sum_baryToProj_three hXYZ W
  have hcircW : dist (baryPoint X Y Z (baryToProj hXYZ W 0) (baryToProj hXYZ W 1)
      (baryToProj hXYZ W 2)) (Affine.Simplex.mk ![X, Y, Z] hXYZ).circumcenter =
      (Affine.Simplex.mk ![X, Y, Z] hXYZ).circumradius := by
    rw [baryPoint_baryToProj_eq_self, circumcenter_of_dist_eq hX hY hZ hXYZ,
      circumradius_of_dist_eq hX hY hZ hXYZ]; exact hW
  have h0 := (dist_baryPoint_circumcenter_eq_circumradius_iff
    (Affine.Simplex.mk ![X, Y, Z] hXYZ) (hsum ▸ one_ne_zero)).mp hcircW
  simp only [projIsogonal_zero, projIsogonal_one, projIsogonal_two, Matrix.cons_val,
    dist_eq_norm_vsub P2] at h0 ⊢
  linear_combination h0

/-- **Synthetic Proof 1 conclusion**: via Lemma 2.2
(`isogonalConjugate_mem_line_or_circumconic`), the collinearity of $T$, $T_3$, and $\infty_D$
implies that $A, B, C, D, T_1, T_2$ lie on a single nonsingular circumconic of $\triangle ABC$,
and hence $A, B, C, D, Q_A, Q_D$ lie on a single conic (under the generic non-degeneracy of
Remark 2.6 that $A \ne D'$, the lines $TT_3\infty_D$, $k$, and $\ell$ avoid the vertices of their
reference triangles, and $T_1, T_2 \notin \{A, B, C, D\}$). -/
theorem synthetic1_conic_through_six_points {A B C D O P_A P_D T : P2} {R : ℝ}
    (h : IsCyclicQuad A B C D O R) (hAD' : A ≠ reflectPerpBisector B C D)
    (hTk : T ∈ lineThroughDir P_D (A - reflectPerpBisector B C D))
    (hTl : T ∈ lineThroughDir P_A (D - reflectPerpBisector B C A))
    (hT_bis : dist T B = dist T C) (hT_circ : dist T O ≠ R)
    (hT2_circ : dist (isogonalConjugate h.affineIndependent_BCD T) O ≠ R)
    (hT3_circ : dist (isogonalConjugate h.affineIndependent_ABC
      (isogonalConjugate h.affineIndependent_BCD T)) O ≠ R)
    (hPD_circ : dist P_D O ≠ R) (hPA_circ : dist P_A O ≠ R)
    (hT1_ne : isogonalConjugate h.affineIndependent_ABC T ∉ ({A, B, C, D} : Set P2))
    (hT2_ne : isogonalConjugate h.affineIndependent_BCD T ∉ ({A, B, C, D} : Set P2))
    (hT1_sides : ∀ i : Fin 3, baryToProj h.affineIndependent_ABC
      (isogonalConjugate h.affineIndependent_ABC T) i ≠ 0)
    (hT2_sides : ∀ i : Fin 3, baryToProj h.affineIndependent_BCD
      (isogonalConjugate h.affineIndependent_BCD T) i ≠ 0)
    (hTT3_novert : ∀ i : Fin 3,
      let d := projIsogonal (‖B -ᵥ C‖ ^ 2) (‖C -ᵥ A‖ ^ 2) (‖A -ᵥ B‖ ^ 2)
        (baryToProj h.affineIndependent_ABC D)
      let x := baryToProj h.affineIndependent_ABC T
      ![x 1 * d 2 - x 2 * d 1, x 2 * d 0 - x 0 * d 2, x 0 * d 1 - x 1 * d 0] i ≠ 0)
    (hk_novert : ∀ i : Fin 3,
      let d := projIsogonal (‖B -ᵥ C‖ ^ 2) (‖C -ᵥ A‖ ^ 2) (‖A -ᵥ B‖ ^ 2)
        (baryToProj h.affineIndependent_ABC D)
      let x := baryToProj h.affineIndependent_ABC P_D
      ![x 1 * d 2 - x 2 * d 1, x 2 * d 0 - x 0 * d 2, x 0 * d 1 - x 1 * d 0] i ≠ 0)
    (hl_novert : ∀ i : Fin 3,
      let d := projIsogonal (‖C -ᵥ D‖ ^ 2) (‖D -ᵥ B‖ ^ 2) (‖B -ᵥ C‖ ^ 2)
        (baryToProj h.affineIndependent_BCD A)
      let x := baryToProj h.affineIndependent_BCD P_A
      ![x 1 * d 2 - x 2 * d 1, x 2 * d 0 - x 0 * d 2, x 0 * d 1 - x 1 * d 0] i ≠ 0) :
    let T₁ := isogonalConjugate h.affineIndependent_ABC T
    let T₂ := isogonalConjugate h.affineIndependent_BCD T
    let Q_D := isogonalConjugate h.affineIndependent_ABC P_D
    let Q_A := isogonalConjugate h.affineIndependent_BCD P_A
    ∃ M : M3, M.IsSymm ∧ M.det ≠ 0 ∧
      IsAffineOnConic M A ∧ IsAffineOnConic M B ∧ IsAffineOnConic M C ∧ IsAffineOnConic M D ∧
      IsAffineOnConic M T₁ ∧ IsAffineOnConic M T₂ ∧
      IsAffineOnConic M Q_A ∧ IsAffineOnConic M Q_D := by
  intro T₁ T₂ Q_D Q_A
  let T₃ := isogonalConjugate h.affineIndependent_ABC T₂
  have hABC := h.affineIndependent_ABC; have hBCD := h.affineIndependent_BCD
  have hD_bary := circumcircle_point_bary_ne_zero h
  rcases isCyclicQuad_iff.mp h with ⟨hR, hA, hB, hC, hD, hAB, hAC, hAD, hBC, hBD, hCD⟩
  have hswap : IsCyclicQuad D B C A O R :=
    isCyclicQuad_iff.mpr ⟨hR, hD, hB, hC, hA, hBD.symm, hCD.symm, hAD.symm, hBC, hAB.symm, hAC.symm⟩
  have hA_bary_BCD : ∀ i : Fin 3, baryToProj hBCD A i ≠ 0 := by
    have hb := baryToProj_dbc_eq_bcd (A := A) hswap.affineIndependent_ABC hBCD
    intro i h0; rcases i with ⟨_ | _ | _ | i, hi_lt⟩
    · change baryToProj hBCD A 0 = 0 at h0
      exact circumcircle_point_bary_ne_zero hswap 1 (by simp only [hb, Matrix.cons_val, h0])
    · change baryToProj hBCD A 1 = 0 at h0
      exact circumcircle_point_bary_ne_zero hswap 2 (by simp only [hb, Matrix.cons_val, h0])
    · change baryToProj hBCD A 2 = 0 at h0
      exact circumcircle_point_bary_ne_zero hswap 0 (by simp only [hb, Matrix.cons_val, h0])
    · omega
  have hD_sum := projIsogonal_sum_eq_zero_of_dist_eq hABC hA hB hC hD
  have hA_sum_BCD := projIsogonal_sum_eq_zero_of_dist_eq hBCD hB hC hD hA
  have hD_dir_ne := isogonalAsymptoteDir_ne_zero_of_isCyclicQuad h
  have hA_dir_ne_BCD : isogonalAsymptoteDir hBCD A ≠ 0 := by
    rw [← isogonalAsymptoteDir_dbc_eq_bcd (A := A) hswap.affineIndependent_ABC hBCD]
    exact isogonalAsymptoteDir_ne_zero_of_isCyclicQuad hswap
  obtain ⟨r_col, hr_col⟩ := synthetic1_collinear_T_T3_inftyD h hAD' hT_bis hT_circ hT2_circ
  obtain ⟨r_dir, hr_dir⟩ := isogonalAsymptoteDir_D_parallel_sub_refl h
  obtain ⟨r_dirA, hr_dirA⟩ := isogonalAsymptoteDir_A_parallel_sub_refl h
  set d_ABC := projIsogonal (‖B -ᵥ C‖ ^ 2) (‖C -ᵥ A‖ ^ 2) (‖A -ᵥ B‖ ^ 2) (baryToProj hABC D)
  set x_T := baryToProj hABC T
  set u₁ := x_T 1 * d_ABC 2 - x_T 2 * d_ABC 1
  set v₁ := x_T 2 * d_ABC 0 - x_T 0 * d_ABC 2
  set w₁ := x_T 0 * d_ABC 1 - x_T 1 * d_ABC 0
  obtain ⟨hne₁, hline₁, hD₁⟩ := baryLine_through_point_dir hABC hD_dir_ne hD_sum (X := T)
  have hlem₁ := (isogonalConjugate_mem_line_or_circumconic hABC hne₁).2
    (hTT3_novert 0) (hTT3_novert 1) (hTT3_novert 2)
  set α₁ := u₁ * ‖B -ᵥ C‖ ^ 2; set β₁ := v₁ * ‖C -ᵥ A‖ ^ 2; set γ₁ := w₁ * ‖A -ᵥ B‖ ^ 2
  set M_T := cartesianCircumconicMatrix A B C α₁ β₁ γ₁
  have hT_on_MT : IsAffineOnConic M_T T₁ := isAffineOnConic_iff.mpr
    (hlem₁.2.2.2.2.2 T (hline₁ T (self_mem_lineThroughDir _ _))
      (projIsogonal_sum_ne_zero_of_dist_ne hABC hA hB hC hT_circ))
  have hT3_mem_line : T₃ ∈ lineThroughDir T (isogonalAsymptoteDir hABC D) := by
    refine ⟨r_col * r_dir, ?_⟩
    calc T₃ = T + (T₃ - T) := by abel
      _ = T + (r_col * r_dir) • isogonalAsymptoteDir hABC D := by rw [hr_col, hr_dir]; module
  have hT2_on_MT : IsAffineOnConic M_T T₂ := by
    have hT3_eq : isogonalConjugate hABC T₃ = T₂ :=
      isogonalConjugate_involutive_of_dist_ne hR hA hB hC hABC hT2_circ hT3_circ
    exact isAffineOnConic_iff.mpr (hT3_eq ▸ hlem₁.2.2.2.2.2 T₃ (hline₁ T₃ hT3_mem_line)
      (projIsogonal_sum_ne_zero_of_dist_ne hABC hA hB hC hT3_circ))
  have hD_on_MT : IsAffineOnConic M_T D :=
    (isOnConic_cart_bary_iff hABC α₁ β₁ γ₁).mpr
      (by simp only [α₁, β₁, γ₁, u₁, v₁, w₁, x_T, d_ABC, projIsogonal_zero, projIsogonal_one,
            projIsogonal_two, vsub_eq_sub] at hD₁ ⊢
          linear_combination hD₁)
  set x_PD := baryToProj hABC P_D
  set u₂ := x_PD 1 * d_ABC 2 - x_PD 2 * d_ABC 1
  set v₂ := x_PD 2 * d_ABC 0 - x_PD 0 * d_ABC 2
  set w₂ := x_PD 0 * d_ABC 1 - x_PD 1 * d_ABC 0
  obtain ⟨hne₂, hline₂, hD₂⟩ := baryLine_through_point_dir hABC hD_dir_ne hD_sum (X := P_D)
  have hlem₂ := (isogonalConjugate_mem_line_or_circumconic hABC hne₂).2
    (hk_novert 0) (hk_novert 1) (hk_novert 2)
  set α₂ := u₂ * ‖B -ᵥ C‖ ^ 2; set β₂ := v₂ * ‖C -ᵥ A‖ ^ 2; set γ₂ := w₂ * ‖A -ᵥ B‖ ^ 2
  set M_k := cartesianCircumconicMatrix A B C α₂ β₂ γ₂
  have hT_mem_k : T ∈ lineThroughDir P_D (isogonalAsymptoteDir hABC D) := by
    obtain ⟨t, ht⟩ := hTk; exact ⟨t * r_dir, by rw [ht, hr_dir]; module⟩
  have hT1_on_Mk : IsAffineOnConic M_k T₁ := isAffineOnConic_iff.mpr
    (hlem₂.2.2.2.2.2 T (hline₂ T hT_mem_k)
      (projIsogonal_sum_ne_zero_of_dist_ne hABC hA hB hC hT_circ))
  have hQD_on_Mk : IsAffineOnConic M_k Q_D := isAffineOnConic_iff.mpr
    (hlem₂.2.2.2.2.2 P_D (hline₂ P_D (self_mem_lineThroughDir _ _))
      (projIsogonal_sum_ne_zero_of_dist_ne hABC hA hB hC hPD_circ))
  have hD_on_Mk : IsAffineOnConic M_k D :=
    (isOnConic_cart_bary_iff hABC α₂ β₂ γ₂).mpr
      (by simp only [α₂, β₂, γ₂, u₂, v₂, w₂, x_PD, d_ABC, projIsogonal_zero, projIsogonal_one,
            projIsogonal_two, vsub_eq_sub] at hD₂ ⊢
          linear_combination hD₂)
  have ha_pos : ‖B -ᵥ C‖ ^ 2 ≠ 0 := by
    rw [← dist_eq_norm_vsub P2]; exact (dist_sq_BC_pos hABC).ne'
  obtain ⟨c₁, hcα₁, hcβ₁, hcγ₁⟩ := circumconic_eq_of_five_points hABC hD_bary hT1_sides
    (fun h0 ↦ hT1_ne (by simp [h0])) (α₁ := α₁) (β₁ := β₁) (γ₁ := γ₁)
    (α₂ := α₂) (β₂ := β₂) (γ₂ := γ₂)
    (Or.inl (mul_ne_zero (hTT3_novert 0) ha_pos))
    (isAffineOnConic_iff.mp hD_on_MT) (isAffineOnConic_iff.mp hT_on_MT)
    (isAffineOnConic_iff.mp hD_on_Mk) (isAffineOnConic_iff.mp hT1_on_Mk)
  have hQD_on_MT : IsAffineOnConic M_T Q_D := by
    have hQD' := (isOnConic_cart_bary_iff hABC α₂ β₂ γ₂).mp hQD_on_Mk
    rw [hcα₁, hcβ₁, hcγ₁] at hQD'
    have hc1_ne : c₁ ≠ 0 := fun hc0 ↦ hk_novert 0 (mul_left_cancel₀ ha_pos (by
      have h0 : α₂ = 0 := by rw [hcα₁, hc0, zero_mul]
      calc ‖B -ᵥ C‖ ^ 2 * (![x_PD 1 * d_ABC 2 - x_PD 2 * d_ABC 1,
            x_PD 2 * d_ABC 0 - x_PD 0 * d_ABC 2,
            x_PD 0 * d_ABC 1 - x_PD 1 * d_ABC 0] 0)
          = α₂ := by dsimp [α₂, u₂]; ring
        _ = ‖B -ᵥ C‖ ^ 2 * 0 := by rw [h0, mul_zero]))
    exact (isOnConic_cart_bary_iff hABC α₁ β₁ γ₁).mpr ((mul_eq_zero.mp (by
      linear_combination hQD' : c₁ * _ = 0)).resolve_left hc1_ne)
  set d_BCD := projIsogonal (‖C -ᵥ D‖ ^ 2) (‖D -ᵥ B‖ ^ 2) (‖B -ᵥ C‖ ^ 2) (baryToProj hBCD A)
  set x_PA := baryToProj hBCD P_A
  set u₃ := x_PA 1 * d_BCD 2 - x_PA 2 * d_BCD 1
  set v₃ := x_PA 2 * d_BCD 0 - x_PA 0 * d_BCD 2
  set w₃ := x_PA 0 * d_BCD 1 - x_PA 1 * d_BCD 0
  obtain ⟨hne₃, hline₃, hA₃⟩ := baryLine_through_point_dir hBCD hA_dir_ne_BCD hA_sum_BCD (X := P_A)
  have hlem₃ := (isogonalConjugate_mem_line_or_circumconic hBCD hne₃).2
    (hl_novert 0) (hl_novert 1) (hl_novert 2)
  set α₃ := u₃ * ‖C -ᵥ D‖ ^ 2; set β₃ := v₃ * ‖D -ᵥ B‖ ^ 2; set γ₃ := w₃ * ‖B -ᵥ C‖ ^ 2
  set M_l := cartesianCircumconicMatrix B C D α₃ β₃ γ₃
  have hT_mem_l : T ∈ lineThroughDir P_A (isogonalAsymptoteDir hBCD A) := by
    obtain ⟨t, ht⟩ := hTl; exact ⟨t * r_dirA, by rw [ht, hr_dirA]; module⟩
  have hT2_on_Ml : IsAffineOnConic M_l T₂ := isAffineOnConic_iff.mpr
    (hlem₃.2.2.2.2.2 T (hline₃ T hT_mem_l)
      (projIsogonal_sum_ne_zero_of_dist_ne hBCD hB hC hD hT_circ))
  have hQA_on_Ml : IsAffineOnConic M_l Q_A := isAffineOnConic_iff.mpr
    (hlem₃.2.2.2.2.2 P_A (hline₃ P_A (self_mem_lineThroughDir _ _))
      (projIsogonal_sum_ne_zero_of_dist_ne hBCD hB hC hD hPA_circ))
  have hA_on_Ml : IsAffineOnConic M_l A :=
    (isOnConic_cart_bary_iff hBCD α₃ β₃ γ₃).mpr
      (by simp only [α₃, β₃, γ₃, u₃, v₃, w₃, x_PA, d_BCD, projIsogonal_zero, projIsogonal_one,
            projIsogonal_two, vsub_eq_sub] at hA₃ ⊢
          linear_combination hA₃)
  let M_T_BCD := (baryToAffineMatrix B C D)ᵀ * M_T * baryToAffineMatrix B C D
  let α₀ := M_T_BCD 1 2; let β₀ := M_T_BCD 0 2; let γ₀ := M_T_BCD 0 1
  have hMT_sym : M_T.IsSymm := cartesianCircumconicMatrix_isSymm A B C α₁ β₁ γ₁
  have hMT_BCD_sym : M_T_BCD.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose,
      hMT_sym.eq, ← Matrix.mul_assoc]
  have hdiag_step (v : Fin 3 → ℝ) (P : P2) (hP : IsOnConic M_T (affineToProj P))
      (hv : baryToAffineMatrix B C D *ᵥ v = affineToProj P) : (M_T_BCD *ᵥ v) ⬝ᵥ v = 0 := by
    have he : IsOnConic M_T_BCD v := by rwa [← isOnConic_mulVec, hv]
    rw [isOnConic_iff, dotProduct_comm] at he
    exact he
  have hdiag_zero (i : Fin 3) : M_T_BCD i i = 0 := by
    have hbasis (v : Fin 3 → ℝ) (P : P2) (hP : IsOnConic M_T (affineToProj P))
        (hv : baryToAffineMatrix B C D *ᵥ v = affineToProj P) :
        (M_T_BCD *ᵥ v) ⬝ᵥ v = 0 := hdiag_step v P hP hv
    fin_cases i
    · simpa [mulVec, dotProduct, Fin.sum_univ_three] using hbasis ![1, 0, 0] B hlem₁.2.2.2.1
        (by ext k; fin_cases k <;>
          simp [baryToAffineMatrix_def, affineToProj_def, mulVec, dotProduct, Fin.sum_univ_three])
    · simpa [mulVec, dotProduct, Fin.sum_univ_three] using hbasis ![0, 1, 0] C hlem₁.2.2.2.2.1
        (by ext k; fin_cases k <;>
          simp [baryToAffineMatrix_def, affineToProj_def, mulVec, dotProduct, Fin.sum_univ_three])
    · simpa [mulVec, dotProduct, Fin.sum_univ_three] using
        hbasis ![0, 0, 1] D (isAffineOnConic_iff.mp hD_on_MT)
        (by ext k; fin_cases k <;>
          simp [baryToAffineMatrix_def, affineToProj_def, mulVec, dotProduct, Fin.sum_univ_three])
  have hs10 : M_T_BCD 1 0 = M_T_BCD 0 1 := congrFun (congrFun hMT_BCD_sym 0) 1
  have hs20 : M_T_BCD 2 0 = M_T_BCD 0 2 := congrFun (congrFun hMT_BCD_sym 0) 2
  have hs21 : M_T_BCD 2 1 = M_T_BCD 1 2 := congrFun (congrFun hMT_BCD_sym 1) 2
  have hMT_BCD_eq : M_T_BCD = circumconicMatrix α₀ β₀ γ₀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [circumconicMatrix_def, α₀, β₀, γ₀, hdiag_zero 0, hdiag_zero 1, hdiag_zero 2,
        hs10, hs20, hs21]
  have hMT_eq_cart : M_T = cartesianCircumconicMatrix B C D α₀ β₀ γ₀ :=
    cartesianCircumconicMatrix_eq_of_bary_conj hBCD hMT_BCD_eq
  have hαβγ₀_ne : α₀ ≠ 0 ∨ β₀ ≠ 0 ∨ γ₀ ≠ 0 := by
    by_contra h0; push Not at h0
    have hzero : M_T = 0 := by
      rw [hMT_eq_cart, h0.1, h0.2.1, h0.2.2, cartesianCircumconicMatrix_zero]
    exact hlem₁.2.1 (by rw [hzero, Matrix.det_zero])
  obtain ⟨c₂, hcα₂, hcβ₂, hcγ₂⟩ := circumconic_eq_of_five_points hBCD hA_bary_BCD hT2_sides
    (fun h0 ↦ hT2_ne (by simp [h0])) (α₁ := α₀) (β₁ := β₀) (γ₁ := γ₀)
    (α₂ := α₃) (β₂ := β₃) (γ₂ := γ₃) hαβγ₀_ne
    (by rw [← hMT_eq_cart]; exact hlem₁.2.2.1)
    (by rw [← hMT_eq_cart]; exact isAffineOnConic_iff.mp hT2_on_MT)
    (isAffineOnConic_iff.mp hA_on_Ml) (isAffineOnConic_iff.mp hT2_on_Ml)
  have hQA_on_MT : IsAffineOnConic M_T Q_A := by
    have hQA' := (isOnConic_cart_bary_iff hBCD α₃ β₃ γ₃).mp hQA_on_Ml
    rw [hcα₂, hcβ₂, hcγ₂] at hQA'
    have ha_pos_BCD : ‖C -ᵥ D‖ ^ 2 ≠ 0 := by
      rw [← dist_eq_norm_vsub P2]; exact (dist_sq_BC_pos hBCD).ne'
    have hc2_ne : c₂ ≠ 0 := fun hc0 ↦ hl_novert 0 (mul_left_cancel₀ ha_pos_BCD (by
      have h0 : α₃ = 0 := by rw [hcα₂, hc0, zero_mul]
      calc ‖C -ᵥ D‖ ^ 2 * (![x_PA 1 * d_BCD 2 - x_PA 2 * d_BCD 1,
            x_PA 2 * d_BCD 0 - x_PA 0 * d_BCD 2,
            x_PA 0 * d_BCD 1 - x_PA 1 * d_BCD 0] 0)
          = α₃ := by dsimp [α₃, u₃]; ring
        _ = ‖C -ᵥ D‖ ^ 2 * 0 := by rw [h0, mul_zero]))
    rw [hMT_eq_cart]; exact (isOnConic_cart_bary_iff hBCD α₀ β₀ γ₀).mpr ((mul_eq_zero.mp (by
      linear_combination hQA' : c₂ * _ = 0)).resolve_left hc2_ne)
  exact ⟨M_T, hlem₁.1, hlem₁.2.1, isAffineOnConic_iff.mpr hlem₁.2.2.1,
    isAffineOnConic_iff.mpr hlem₁.2.2.2.1, isAffineOnConic_iff.mpr hlem₁.2.2.2.2.1, hD_on_MT,
    hT_on_MT, hT2_on_MT, hQA_on_MT, hQD_on_MT⟩

end SyntheticProof1

end Papers.arxiv_2511_13298
