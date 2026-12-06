module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandra Shyntar, Thomas Hillen, "First
   and Second Moments and Fractional Anisotropy of General von Mises-Fisher and Peanut
   Distributions", arXiv:2503.09851 (v1), https://arxiv.org/abs/2503.09851. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import TauCeti.Probability.Moments.Covariance

import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments
import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional

/-!
# Odd-Moment Vanishing and Moments of the $n$-Dimensional Peanut Distribution

This module formalizes the antipodal vanishing of expectation and all odd moments for spherical
distributions of the form $q(\theta) = F(\theta^T A \theta)$ or
$q(\theta) = F(\theta^T A^{-1}\theta)$, together with the $n$-dimensional peanut distribution
on $\mathbb{S}^{n-1}$ and its exact first and second moments.

## Main declarations

* `Papers.arxiv_2503_09851.integral_toSphere_even_smul_odd`,
  `Papers.arxiv_2503_09851.integral_toSphere_quadForm_id_eq_zero`,
  `Papers.arxiv_2503_09851.integral_toSphere_inv_quadForm_id_eq_zero`, and
  `Papers.arxiv_2503_09851.integral_toSphere_quadForm_odd_moment_eq_zero`: antipodal vanishing of
  expectation and all odd moments for quadratic-form densities (including the ODF and Bingham
  functional forms).
* `Papers.arxiv_2503_09851.integral_quad_inner_uniformSphereMeasure`: fourth-moment polarization
  identity on the unit sphere $\mathbb{S}^{n-1}$.
* `Papers.arxiv_2503_09851.peanutMeasure`: the $n$-dimensional peanut probability distribution on
  the unit sphere with anisotropy matrix $A$.
* `Papers.arxiv_2503_09851.integral_coe_peanutMeasure` and
  `Papers.arxiv_2503_09851.covMatrix_peanutMeasure`: vanishing expectation and variance-covariance
  matrix $\frac{1}{n+2}\mathbb{I} + \frac{1}{(n+2)\mathrm{tr}(A)}(A + A^T)$ of the peanut
  distribution.

## Source correspondence

Compiled source `main.tex` (`arXiv:2503.09851v1`), Section 3:
* Peanut density Eq. (3) (`main.tex:192-194`).
* ODF Eq. (25) (`main.tex:371-373`) and Bingham Eq. (26) (`main.tex:375-377`).
* Lemma 3.1 (`main.tex:381-383`).
* Theorem 3.2 (`main.tex:397-403`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Real Set Filter
open scoped ENNReal RealInnerProductSpace Matrix

namespace Papers.arxiv_2503_09851

section OddMoments

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- For any even weight `w (-x) = w x` and any odd observable `Φ (-x) = -Φ x`, the integral of
`w x • Φ x` with respect to `uniformSphereMeasure E` vanishes. -/
theorem integral_uniformSphereMeasure_even_smul_odd
    {w : E → ℝ} (hw : ∀ x, w (-x) = w x) {Φ : E → V} (hΦ : ∀ x, Φ (-x) = -Φ x) :
    ∫ x : sphere (0 : E) 1, w (x : E) • Φ (x : E)
      ∂TauCeti.Probability.uniformSphereMeasure E = 0 := by
  let f : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  set g : sphere (0 : E) 1 → sphere (0 : E) 1 :=
    Subtype.map f fun x hx ↦ by simpa using hx
  have hg : Measurable g := f.continuous.measurable.subtype_map _
  let e : sphere (0 : E) 1 ≃ᵐ sphere (0 : E) 1 :=
    { toFun := g
      invFun := g
      left_inv := fun x ↦ Subtype.ext (neg_neg (x : E))
      right_inv := fun x ↦ Subtype.ext (neg_neg (x : E))
      measurable_toFun := hg
      measurable_invFun := hg }
  have hmeas_eq : (TauCeti.Probability.uniformSphereMeasure E).map e =
      TauCeti.Probability.uniformSphereMeasure E := f.map_uniformSphereMeasure
  have hg_val (x : sphere (0 : E) 1) : (e x : E) = -(x : E) := rfl
  have h1 : ∫ x : sphere (0 : E) 1, w (x : E) • Φ (x : E)
      ∂TauCeti.Probability.uniformSphereMeasure E =
      -(∫ x : sphere (0 : E) 1, w (x : E) • Φ (x : E)
        ∂TauCeti.Probability.uniformSphereMeasure E) := by
    calc ∫ x : sphere (0 : E) 1, w (x : E) • Φ (x : E)
          ∂TauCeti.Probability.uniformSphereMeasure E
      _ = ∫ x : sphere (0 : E) 1, w (x : E) • Φ (x : E)
            ∂(TauCeti.Probability.uniformSphereMeasure E).map e := by rw [hmeas_eq]
      _ = ∫ x : sphere (0 : E) 1, w (e x : E) • Φ (e x : E)
            ∂TauCeti.Probability.uniformSphereMeasure E :=
          integral_map_equiv e _
      _ = -(∫ x : sphere (0 : E) 1, w (x : E) • Φ (x : E)
            ∂TauCeti.Probability.uniformSphereMeasure E) := by
          simp_rw [hg_val, hw, hΦ, smul_neg, integral_neg]
  have h2 : (2 : ℝ) • ∫ x : sphere (0 : E) 1, w (x : E) • Φ (x : E)
      ∂TauCeti.Probability.uniformSphereMeasure E = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h1]
    exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- For any even weight `w (-x) = w x` and any odd observable `Φ (-x) = -Φ x`, the spherical
surface integral `∫ x, w x • Φ x ∂volume.toSphere` vanishes. -/
theorem integral_toSphere_even_smul_odd
    {w : E → ℝ} (hw : ∀ x, w (-x) = w x) {Φ : E → V} (hΦ : ∀ x, Φ (-x) = -Φ x) :
    ∫ x : sphere (0 : E) 1, w (x : E) • Φ (x : E) ∂(volume : Measure E).toSphere = 0 := by
  have hsurf : (volume : Measure E).toSphere =
      (volume : Measure E).toSphere univ • TauCeti.Probability.uniformSphereMeasure E := by
    rcases subsingleton_or_nontrivial E with hE | hE
    · have : IsEmpty (sphere (0 : E) 1) :=
        ⟨fun x ↦ by simpa [Subsingleton.elim (x : E) 0] using x.2⟩
      simp [Measure.eq_zero_of_isEmpty]
    · rw [TauCeti.Probability.uniformSphereMeasure_def, smul_smul,
        ENNReal.mul_inv_cancel (Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _))
          (measure_ne_top _ _), one_smul]
  rw [hsurf, integral_smul_measure, integral_uniformSphereMeasure_even_smul_odd hw hΦ, smul_zero]

/-- Expectation of any spherical density of the form `q(θ) = F(θᵀ A θ)` vanishes. -/
theorem integral_toSphere_quadForm_id_eq_zero {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (F : ℝ → ℝ) :
    ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      F (∑ i, ∑ j, A i j * (x : EuclideanSpace ℝ (Fin n)) i * (x : EuclideanSpace ℝ (Fin n)) j) •
        (x : EuclideanSpace ℝ (Fin n))
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere = 0 := by
  refine integral_toSphere_even_smul_odd (V := EuclideanSpace ℝ (Fin n))
    (w := fun x : EuclideanSpace ℝ (Fin n) ↦ F (∑ i, ∑ j, A i j * x i * x j))
    (Φ := id) (fun x ↦ ?_) (fun _ ↦ rfl)
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [PiLp.neg_apply]
  ring

/-- Expectation of any spherical density of the form `q(θ) = F(θᵀ A⁻¹ θ)` vanishes. -/
theorem integral_toSphere_inv_quadForm_id_eq_zero {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (F : ℝ → ℝ) :
    ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      F (∑ i, ∑ j,
          A⁻¹ i j * (x : EuclideanSpace ℝ (Fin n)) i * (x : EuclideanSpace ℝ (Fin n)) j) •
        (x : EuclideanSpace ℝ (Fin n))
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere = 0 :=
  integral_toSphere_quadForm_id_eq_zero A⁻¹ F

/-- All odd multilinear moments `∏_{r : Fin (2 * m + 1)} ⟪v r, θ⟫` of any spherical density of
the form `q(θ) = F(θᵀ A θ)` vanish. -/
theorem integral_toSphere_quadForm_odd_moment_eq_zero {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (F : ℝ → ℝ) (m : ℕ)
    (v : Fin (2 * m + 1) → EuclideanSpace ℝ (Fin n)) :
    ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      F (∑ i, ∑ j, A i j * (x : EuclideanSpace ℝ (Fin n)) i * (x : EuclideanSpace ℝ (Fin n)) j) *
        (∏ r : Fin (2 * m + 1), ⟪v r, (x : EuclideanSpace ℝ (Fin n))⟫)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere = 0 := by
  simpa only [smul_eq_mul] using
    integral_toSphere_even_smul_odd (V := ℝ)
      (w := fun x : EuclideanSpace ℝ (Fin n) ↦ F (∑ i, ∑ j, A i j * x i * x j))
      (Φ := fun x : EuclideanSpace ℝ (Fin n) ↦ ∏ r : Fin (2 * m + 1), ⟪v r, x⟫)
      (fun x ↦ by
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [PiLp.neg_apply]
        ring)
      (fun x ↦ by
        simp [inner_neg_right, Finset.prod_neg, pow_add, pow_mul])

/-- All odd multilinear moments of any spherical density of the form `q(θ) = F(θᵀ A⁻¹ θ)`
vanish (covering in particular the ODF and Bingham forms). -/
theorem integral_toSphere_inv_quadForm_odd_moment_eq_zero {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (F : ℝ → ℝ) (m : ℕ)
    (v : Fin (2 * m + 1) → EuclideanSpace ℝ (Fin n)) :
    ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      F (∑ i, ∑ j,
          A⁻¹ i j * (x : EuclideanSpace ℝ (Fin n)) i * (x : EuclideanSpace ℝ (Fin n)) j) *
        (∏ r : Fin (2 * m + 1), ⟪v r, (x : EuclideanSpace ℝ (Fin n))⟫)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere = 0 :=
  integral_toSphere_quadForm_odd_moment_eq_zero A⁻¹ F m v

end OddMoments

section PolarizationHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma polarize_four_inner (a b c d x : E) :
    384 * (⟪a, x⟫ * ⟪b, x⟫ * ⟪c, x⟫ * ⟪d, x⟫) =
      ∑ p ∈ ({-1, 1} : Finset ℝ) ×ˢ ({-1, 1} : Finset ℝ) ×ˢ
          ({-1, 1} : Finset ℝ) ×ˢ ({-1, 1} : Finset ℝ),
        p.1 * p.2.1 * p.2.2.1 * p.2.2.2 *
          ⟪p.1 • a + p.2.1 • b + p.2.2.1 • c + p.2.2.2 • d, x⟫ ^ 4 := by
  simp only [Finset.sum_product, Finset.sum_insert (by norm_num : (-1 : ℝ) ∉ ({1} : Finset ℝ)),
    Finset.sum_singleton, inner_add_left, real_inner_smul_left]
  ring

private lemma polarize_four_norm (a b c d : E) :
    3 * (∑ p ∈ ({-1, 1} : Finset ℝ) ×ˢ ({-1, 1} : Finset ℝ) ×ˢ
          ({-1, 1} : Finset ℝ) ×ˢ ({-1, 1} : Finset ℝ),
        p.1 * p.2.1 * p.2.2.1 * p.2.2.2 *
          ‖p.1 • a + p.2.1 • b + p.2.2.1 • c + p.2.2.2 • d‖ ^ 4) =
      384 * (⟪a, b⟫ * ⟪c, d⟫ + ⟪a, c⟫ * ⟪b, d⟫ + ⟪a, d⟫ * ⟪b, c⟫) := by
  have hnorm4 (u : E) : ‖u‖ ^ 4 = ⟪u, u⟫ ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, real_inner_self_eq_norm_sq]
  simp_rw [hnorm4]
  simp only [Finset.sum_product, Finset.sum_insert (by norm_num : (-1 : ℝ) ∉ ({1} : Finset ℝ)),
    Finset.sum_singleton, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm b a, real_inner_comm c a, real_inner_comm d a,
    real_inner_comm c b, real_inner_comm d b, real_inner_comm d c]
  ring

end PolarizationHelpers

section FourthMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Fourth directional moment of a uniform unit vector in dimension `d ≥ 1`:
`∫ ⟪u, x⟫ ^ 4 dσ(x) = 3 ‖u‖ ^ 4 / (d (d + 2))`. -/
theorem integral_pow_four_inner_uniformSphereMeasure (hd : 1 ≤ Module.finrank ℝ E) (u : E) :
    ∫ x : sphere (0 : E) 1, ⟪u, (x : E)⟫ ^ 4 ∂TauCeti.Probability.uniformSphereMeasure E =
      3 * ‖u‖ ^ 4 / ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2)) := by
  by_cases hu : u = 0
  · simp [hu]
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let e : sphere (0 : E) 1 :=
    ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr (by simp [norm_smul, inv_mul_cancel₀ hnu.ne'])⟩
  have he_eq (x : E) : ⟪u, x⟫ ^ 4 = ‖u‖ ^ 4 * ⟪(e : E), x⟫ ^ 4 := by
    have : u = ‖u‖ • (e : E) := by
      simp [e, smul_smul, mul_inv_cancel₀ hnu.ne']
    conv_lhs => rw [this]
    rw [real_inner_smul_left, mul_pow]
  simp_rw [he_eq]
  rw [integral_const_mul]
  by_cases hd1 : Module.finrank ℝ E = 1
  · rw [TauCeti.Probability.uniformSphereMeasure_eq_of_finrank_eq_one hd1 e,
      integral_add_measure
        ((integrable_dirac (by finiteness)).smul_measure (by finiteness))
        ((integrable_dirac (by finiteness)).smul_measure (by finiteness)),
      integral_smul_measure, integral_smul_measure]
    have he1 : ‖(e : E)‖ = 1 := mem_sphere_zero_iff_norm.mp e.property
    simp [he1, hd1]
    ring
  · have hd2 : 2 ≤ Module.finrank ℝ E := by omega
    have ha : (0 : ℝ) < 1 / 2 := by norm_num
    have hb : (0 : ℝ) < ((Module.finrank ℝ E : ℝ) - 1) / 2 := by
      have : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hd2
      linarith
    have hsq : ∫ x : sphere (0 : E) 1, ⟪(e : E), (x : E)⟫ ^ 4
        ∂TauCeti.Probability.uniformSphereMeasure E =
        ∫ y : ℝ, y ^ 2 ∂betaMeasure (1 / 2) (((Module.finrank ℝ E : ℝ) - 1) / 2) := by
      have hpow : (fun x : sphere (0 : E) 1 ↦ ⟪(e : E), (x : E)⟫ ^ 4) =
          fun x : sphere (0 : E) 1 ↦ (⟪(e : E), (x : E)⟫ ^ 2) ^ 2 := by
        funext x
        ring
      rw [hpow,
        ← integral_map (μ := TauCeti.Probability.uniformSphereMeasure E)
          (φ := fun x : sphere (0 : E) 1 ↦ ⟪(e : E), (x : E)⟫ ^ 2)
          (f := fun y : ℝ ↦ y ^ 2) (by fun_prop) (by fun_prop),
        TauCeti.Probability.map_sq_inner_uniformSphereMeasure hd2 (e : E)]
      have he1 : ‖(e : E)‖ = 1 := mem_sphere_zero_iff_norm.mp e.property
      simp [he1]
    rw [hsq, TauCeti.Probability.integral_pow_betaMeasure ha hb 2]
    have hab : (1 / 2 : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) / 2 =
        (Module.finrank ℝ E : ℝ) / 2 := by ring
    have hnum : Gamma (1 / 2 + (2 : ℕ)) = (3 / 4 : ℝ) * Gamma (1 / 2) := by
      have h1 : (1 / 2 : ℝ) + (2 : ℕ) = (3 / 2 : ℝ) + 1 := by norm_num
      have h2 : (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 := by norm_num
      rw [h1, Real.Gamma_add_one (by norm_num), h2, Real.Gamma_add_one (by norm_num)]
      ring
    have hden : Gamma ((Module.finrank ℝ E : ℝ) / 2 + (2 : ℕ)) =
        ((Module.finrank ℝ E : ℝ) / 2 + 1) * ((Module.finrank ℝ E : ℝ) / 2) *
          Gamma ((Module.finrank ℝ E : ℝ) / 2) := by
      have h1 : (Module.finrank ℝ E : ℝ) / 2 + (2 : ℕ) =
          ((Module.finrank ℝ E : ℝ) / 2 + 1) + 1 := by push_cast; ring
      have hd_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) / 2 := by positivity
      rw [h1, Real.Gamma_add_one (by linarith), Real.Gamma_add_one hd_pos.ne']
      ring
    have hG1 : Gamma (1 / 2 : ℝ) ≠ 0 := (Gamma_pos_of_pos ha).ne'
    have hGd : Gamma ((Module.finrank ℝ E : ℝ) / 2) ≠ 0 :=
      (Gamma_pos_of_pos (by positivity)).ne'
    have hd_ne : (Module.finrank ℝ E : ℝ) ≠ 0 := by positivity
    have hd2_ne : (Module.finrank ℝ E : ℝ) + 2 ≠ 0 := by positivity
    rw [hab, hnum, hden]
    field_simp [hG1, hGd, hd_ne, hd2_ne]
    ring

/-- Fourth multilinear moment of a uniform unit vector in dimension `d ≥ 1`:
`∫ ⟪a, x⟫ ⟪b, x⟫ ⟪c, x⟫ ⟪d, x⟫ dσ(x) =
(⟪a, b⟫ ⟪c, d⟫ + ⟪a, c⟫ ⟪b, d⟫ + ⟪a, d⟫ ⟪b, c⟫) / (d (d + 2))`. -/
theorem integral_quad_inner_uniformSphereMeasure (hd : 1 ≤ Module.finrank ℝ E)
    (a b c d : E) :
    ∫ x : sphere (0 : E) 1, ⟪a, (x : E)⟫ * ⟪b, (x : E)⟫ * ⟪c, (x : E)⟫ * ⟪d, (x : E)⟫
        ∂TauCeti.Probability.uniformSphereMeasure E =
      (⟪a, b⟫ * ⟪c, d⟫ + ⟪a, c⟫ * ⟪b, d⟫ + ⟪a, d⟫ * ⟪b, c⟫) /
        ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2)) := by
  let S := ({-1, 1} : Finset ℝ) ×ˢ ({-1, 1} : Finset ℝ) ×ˢ
    ({-1, 1} : Finset ℝ) ×ˢ ({-1, 1} : Finset ℝ)
  have hint (p : ℝ × ℝ × ℝ × ℝ) :
      Integrable (fun x : sphere (0 : E) 1 ↦
        p.1 * p.2.1 * p.2.2.1 * p.2.2.2 *
          ⟪p.1 • a + p.2.1 • b + p.2.2.1 • c + p.2.2.2 • d, (x : E)⟫ ^ 4)
        (TauCeti.Probability.uniformSphereMeasure E) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  have h1 : 384 * ∫ x : sphere (0 : E) 1,
      ⟪a, (x : E)⟫ * ⟪b, (x : E)⟫ * ⟪c, (x : E)⟫ * ⟪d, (x : E)⟫
      ∂TauCeti.Probability.uniformSphereMeasure E =
      ∑ p ∈ S, p.1 * p.2.1 * p.2.2.1 * p.2.2.2 *
        (3 * ‖p.1 • a + p.2.1 • b + p.2.2.1 • c + p.2.2.2 • d‖ ^ 4 /
          ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2))) := by
    rw [← integral_const_mul]
    simp_rw [polarize_four_inner a b c d]
    rw [integral_finsetSum S fun p _ ↦ hint p]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [integral_const_mul, integral_pow_four_inner_uniformSphereMeasure hd]
  have hsum : (∑ p ∈ S, p.1 * p.2.1 * p.2.2.1 * p.2.2.2 *
      (3 * ‖p.1 • a + p.2.1 • b + p.2.2.1 • c + p.2.2.2 • d‖ ^ 4 /
        ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2)))) =
      (3 * ∑ p ∈ S, p.1 * p.2.1 * p.2.2.1 * p.2.2.2 *
        ‖p.1 • a + p.2.1 • b + p.2.2.1 • c + p.2.2.2 • d‖ ^ 4) /
        ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2)) := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  rw [hsum, polarize_four_norm a b c d] at h1
  apply mul_left_cancel₀ (by norm_num : (384 : ℝ) ≠ 0)
  rw [h1, mul_div_assoc]

end FourthMoments

section PeanutDistribution

/-- The $n$-dimensional peanut distribution on the unit sphere $\mathbb{S}^{n-1}$ with
anisotropy matrix $A$, defined via its density `(n / tr(A)) * (θᵀ A θ)` with respect to the
uniform sphere law `TauCeti.Probability.uniformSphereMeasure`. -/
@[nolint defsWithUnderscore]
def peanutMeasure {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).withDensity fun x ↦
    ENNReal.ofReal ((n : ℝ) / A.trace *
      ∑ k, ∑ l, A k l * (x : EuclideanSpace ℝ (Fin n)) k * (x : EuclideanSpace ℝ (Fin n)) l)

/-- Unfolding lemma for `peanutMeasure`. -/
theorem peanutMeasure_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    peanutMeasure A =
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).withDensity fun x ↦
        ENNReal.ofReal ((n : ℝ) / A.trace *
          ∑ k, ∑ l, A k l * (x : EuclideanSpace ℝ (Fin n)) k *
            (x : EuclideanSpace ℝ (Fin n)) l) := by
  rw [peanutMeasure]

private lemma smul_withDensity_eq_peanut {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (c : ℝ≥0∞) {f : α → ℝ≥0∞} (hf : Measurable f) :
    c • μ.withDensity f = μ.withDensity (fun x ↦ c * f x) := by
  ext s hs
  rw [smul_apply, withDensity_apply _ hs, withDensity_apply _ hs, smul_eq_mul,
    lintegral_const_mul _ hf]

/-- With respect to the spherical surface measure `(volume : Measure _).toSphere`, the peanut
distribution has density `(n / (|S^{n-1}| * tr(A))) * (θᵀ A θ)`. -/
theorem peanutMeasure_eq_withDensity_toSphere {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    peanutMeasure A = (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.withDensity fun x ↦
      ENNReal.ofReal ((n : ℝ) /
        (((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ).toReal * A.trace) *
        ∑ k, ∑ l, A k l * (x : EuclideanSpace ℝ (Fin n)) k * (x : EuclideanSpace ℝ (Fin n)) l) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hS_pos : 0 < ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ).toReal :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _))
      (measure_ne_top _ _)
  rw [peanutMeasure_def, TauCeti.Probability.uniformSphereMeasure_def, withDensity_smul_measure,
    smul_withDensity_eq_peanut _ _ (by fun_prop)]
  congr 1 with x
  have hinv : ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ)⁻¹ =
      ENNReal.ofReal (((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ).toReal)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hS_pos, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hinv, ← ENNReal.ofReal_mul (inv_nonneg.mpr hS_pos.le)]
  congr 1
  field_simp

/-- The expectation of the quadratic form `θ ↦ θᵀ A θ` under the uniform sphere law in
dimension `n ≥ 1` is `tr(A) / n`. -/
theorem integral_quadForm_uniformSphereMeasure {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) :
    ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (∑ k, ∑ l, A k l * (x : EuclideanSpace ℝ (Fin n)) k * (x : EuclideanSpace ℝ (Fin n)) l)
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      A.trace / (n : ℝ) := by
  have hint (k l : Fin n) :
      Integrable (fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        A k l * (x : EuclideanSpace ℝ (Fin n)) k * (x : EuclideanSpace ℝ (Fin n)) l)
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum Finset.univ fun k _ ↦ integrable_finsetSum Finset.univ fun l _ ↦ hint k l]
  simp_rw [integral_finsetSum Finset.univ fun l _ ↦ hint _ l]
  have hkl (k l : Fin n) :
      ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        A k l * (x : EuclideanSpace ℝ (Fin n)) k * (x : EuclideanSpace ℝ (Fin n)) l
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
        A k l * ((if k = l then (1 : ℝ) else 0) / (n : ℝ)) := by
    have hmul : (fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        A k l * (x : EuclideanSpace ℝ (Fin n)) k * (x : EuclideanSpace ℝ (Fin n)) l) =
        fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          A k l * (⟪EuclideanSpace.single k (1 : ℝ), (x : EuclideanSpace ℝ (Fin n))⟫ *
            ⟪EuclideanSpace.single l (1 : ℝ), (x : EuclideanSpace ℝ (Fin n))⟫) := by
      funext x
      simp [EuclideanSpace.inner_single_left, mul_assoc]
    rw [hmul, integral_const_mul, TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure]
    simp [EuclideanSpace.inner_single_right, eq_comm]
  simp_rw [hkl]
  rw [Matrix.trace, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [div_eq_mul_inv]

private lemma dotProduct_mulVec_nonneg_of_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < dotProduct x (A *ᵥ x)) (x : Fin n → ℝ) :
    0 ≤ dotProduct x (A *ᵥ x) := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (hA x hx).le

private lemma trace_pos_of_pos {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < dotProduct x (A *ᵥ x)) :
    0 < A.trace := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hdiag (i : Fin n) : 0 < A i i := by
    have hi0 : (Pi.single i (1 : ℝ) : Fin n → ℝ) ≠ 0 := by
      intro h
      have := congrFun h i
      simp at this
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hA (Pi.single i 1) hi0
  rw [Matrix.trace]
  exact Finset.sum_pos (fun i _ ↦ hdiag i) Finset.univ_nonempty

/-- For `1 ≤ n` and a positive definite (not necessarily symmetric) matrix `A`
(`∀ x ≠ 0, 0 < x ⬝ᵥ A *ᵥ x`), `peanutMeasure A` is a probability measure on the unit sphere. -/
theorem isProbabilityMeasure_peanutMeasure {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < dotProduct x (A *ᵥ x)) :
    IsProbabilityMeasure (peanutMeasure A) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have htr : 0 < A.trace := trace_pos_of_pos hn hA
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnonneg (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      0 ≤ (n : ℝ) / A.trace *
        ∑ k, ∑ l, A k l * (x : EuclideanSpace ℝ (Fin n)) k * (x : EuclideanSpace ℝ (Fin n)) l := by
    refine mul_nonneg (by positivity) ?_
    have hqf := dotProduct_mulVec_nonneg_of_pos hA (x : EuclideanSpace ℝ (Fin n)).ofLp
    simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm] using hqf
  refine ⟨?_⟩
  rw [peanutMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hint : Integrable (fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (n : ℝ) / A.trace *
        ∑ k, ∑ l, A k l * (x : EuclideanSpace ℝ (Fin n)) k * (x : EuclideanSpace ℝ (Fin n)) l)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnonneg),
    integral_const_mul, integral_quadForm_uniformSphereMeasure A]
  have : (n : ℝ) / A.trace * (A.trace / (n : ℝ)) = 1 := by
    field_simp [htr.ne', hn_pos.ne']
  rw [this, ENNReal.ofReal_one]

/-- The expectation of the $n$-dimensional peanut distribution vanishes for every matrix `A`. -/
theorem integral_coe_peanutMeasure {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (x : EuclideanSpace ℝ (Fin n))
      ∂peanutMeasure A = 0 := by
  rw [peanutMeasure_def,
    integral_withDensity_eq_integral_toReal_smul
      (f := fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ENNReal.ofReal ((n : ℝ) / A.trace *
          ∑ k, ∑ l, A k l * (x : EuclideanSpace ℝ (Fin n)) k * (x : EuclideanSpace ℝ (Fin n)) l))
      (by fun_prop) (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_uniformSphereMeasure_even_smul_odd
    (w := fun x : EuclideanSpace ℝ (Fin n) ↦
      (ENNReal.ofReal ((n : ℝ) / A.trace * ∑ k, ∑ l, A k l * x k * x l)).toReal)
    (Φ := id)
    (fun x ↦ by
      have hs : ∑ k : Fin n, ∑ l : Fin n, A k l * (-x) k * (-x) l =
          ∑ k : Fin n, ∑ l : Fin n, A k l * x k * x l := by
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [PiLp.neg_apply]
        ring
      rw [hs])
    (fun _ ↦ rfl)

/-- The variance-covariance matrix of the $n$-dimensional peanut distribution
(`1 ≤ n`, positive definite not-necessarily-symmetric `A`) is
`(1 / (n + 2)) • 1 + (1 / ((n + 2) * tr(A))) • (A + Aᵀ)`. -/
theorem covMatrix_peanutMeasure {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < dotProduct x (A *ᵥ x)) :
    TauCeti.covMatrix ((peanutMeasure A).map
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n))) =
      (1 / ((n : ℝ) + 2)) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        (1 / (((n : ℝ) + 2) * A.trace)) • (A + Aᵀ) := by
  classical
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have : IsProbabilityMeasure (peanutMeasure A) := isProbabilityMeasure_peanutMeasure hn hA
  have htr : 0 < A.trace := trace_pos_of_pos hn hA
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]
    exact hn
  have hnonneg (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      0 ≤ (n : ℝ) / A.trace *
        ∑ k, ∑ l, A k l * (x : EuclideanSpace ℝ (Fin n)) k * (x : EuclideanSpace ℝ (Fin n)) l := by
    refine mul_nonneg (by positivity) ?_
    have hqf := dotProduct_mulVec_nonneg_of_pos hA (x : EuclideanSpace ℝ (Fin n)).ofLp
    simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm] using hqf
  have hmean0 : ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (x : EuclideanSpace ℝ (Fin n)) ∂peanutMeasure A = 0 := integral_coe_peanutMeasure A
  have hmean_coord (i : Fin n) :
      ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (x : EuclideanSpace ℝ (Fin n)) i ∂peanutMeasure A = 0 := by
    have hint : Integrable ((↑) : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
        EuclideanSpace ℝ (Fin n)) (peanutMeasure A) :=
      Continuous.integrable_of_hasCompactSupport continuous_subtype_val
        (HasCompactSupport.of_compactSpace _)
    have h := congrArg (EuclideanSpace.proj i) hmean0
    rw [← ContinuousLinearMap.integral_comp_comm _ hint, map_zero] at h
    exact h
  ext i j
  rw [TauCeti.covMatrix_apply, covariance_map (by fun_prop) (by fun_prop) (by fun_prop),
    covariance_eq_sub
      (Continuous.memLp_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _))
      (Continuous.memLp_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _))]
  simp only [Function.comp_def, Pi.mul_apply, hmean_coord, mul_zero, sub_zero]
  rw [peanutMeasure_def,
    integral_withDensity_eq_integral_toReal_smul
      (f := fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ENNReal.ofReal ((n : ℝ) / A.trace *
          ∑ k, ∑ l, A k l * (x : EuclideanSpace ℝ (Fin n)) k * (x : EuclideanSpace ℝ (Fin n)) l))
      (by fun_prop) (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : (fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (ENNReal.ofReal ((n : ℝ) / A.trace *
        ∑ k, ∑ l, A k l * (x : EuclideanSpace ℝ (Fin n)) k *
          (x : EuclideanSpace ℝ (Fin n)) l)).toReal •
        ((x : EuclideanSpace ℝ (Fin n)) i * (x : EuclideanSpace ℝ (Fin n)) j)) =
      fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ((n : ℝ) / A.trace) * ∑ k, ∑ l, A k l *
          ((x : EuclideanSpace ℝ (Fin n)) i * (x : EuclideanSpace ℝ (Fin n)) j *
            (x : EuclideanSpace ℝ (Fin n)) k * (x : EuclideanSpace ℝ (Fin n)) l) := by
    funext x
    rw [ENNReal.toReal_ofReal (hnonneg x), smul_eq_mul, mul_assoc]
    have hs : (∑ k : Fin n, ∑ l : Fin n, A k l * (x : EuclideanSpace ℝ (Fin n)) k *
        (x : EuclideanSpace ℝ (Fin n)) l) *
        ((x : EuclideanSpace ℝ (Fin n)) i * (x : EuclideanSpace ℝ (Fin n)) j) =
        ∑ k : Fin n, ∑ l : Fin n, A k l *
          ((x : EuclideanSpace ℝ (Fin n)) i * (x : EuclideanSpace ℝ (Fin n)) j *
            (x : EuclideanSpace ℝ (Fin n)) k * (x : EuclideanSpace ℝ (Fin n)) l) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [← hs]
  rw [hcongr, integral_const_mul]
  have hint (k l : Fin n) :
      Integrable (fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        A k l * ((x : EuclideanSpace ℝ (Fin n)) i * (x : EuclideanSpace ℝ (Fin n)) j *
          (x : EuclideanSpace ℝ (Fin n)) k * (x : EuclideanSpace ℝ (Fin n)) l))
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum Finset.univ fun k _ ↦ integrable_finsetSum Finset.univ fun l _ ↦ hint k l]
  simp_rw [integral_finsetSum Finset.univ fun l _ ↦ hint _ l]
  have hterm (k l : Fin n) :
      ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        A k l * ((x : EuclideanSpace ℝ (Fin n)) i * (x : EuclideanSpace ℝ (Fin n)) j *
          (x : EuclideanSpace ℝ (Fin n)) k * (x : EuclideanSpace ℝ (Fin n)) l)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
        A k l * (((if i = j then (1 : ℝ) else 0) * (if k = l then (1 : ℝ) else 0) +
          (if i = k then (1 : ℝ) else 0) * (if j = l then (1 : ℝ) else 0) +
          (if i = l then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0)) /
          ((n : ℝ) * ((n : ℝ) + 2))) := by
    have hquad : (fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        A k l * ((x : EuclideanSpace ℝ (Fin n)) i * (x : EuclideanSpace ℝ (Fin n)) j *
          (x : EuclideanSpace ℝ (Fin n)) k * (x : EuclideanSpace ℝ (Fin n)) l)) =
        fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          A k l * (⟪EuclideanSpace.single i (1 : ℝ), (x : EuclideanSpace ℝ (Fin n))⟫ *
            ⟪EuclideanSpace.single j (1 : ℝ), (x : EuclideanSpace ℝ (Fin n))⟫ *
            ⟪EuclideanSpace.single k (1 : ℝ), (x : EuclideanSpace ℝ (Fin n))⟫ *
            ⟪EuclideanSpace.single l (1 : ℝ), (x : EuclideanSpace ℝ (Fin n))⟫) := by
      funext x
      simp [EuclideanSpace.inner_single_left]
    rw [hquad, integral_const_mul, integral_quad_inner_uniformSphereMeasure hd]
    simp [EuclideanSpace.inner_single_right, eq_comm]
  simp_rw [hterm]
  have hsum_eval :
      (∑ k : Fin n, ∑ l : Fin n, A k l *
        (((if i = j then (1 : ℝ) else 0) * (if k = l then (1 : ℝ) else 0) +
          (if i = k then (1 : ℝ) else 0) * (if j = l then (1 : ℝ) else 0) +
          (if i = l then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0)) /
          ((n : ℝ) * ((n : ℝ) + 2)))) =
      ((if i = j then (1 : ℝ) else 0) * A.trace + A i j + A j i) /
        ((n : ℝ) * ((n : ℝ) + 2)) := by
    have h1 : (∑ k : Fin n, ∑ l : Fin n, A k l *
        ((if i = j then (1 : ℝ) else 0) * (if k = l then (1 : ℝ) else 0))) =
        (if i = j then (1 : ℝ) else 0) * A.trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Finset.mul_sum, mul_ite, mul_one, mul_zero,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have h2 : (∑ k : Fin n, ∑ l : Fin n, A k l *
        ((if i = k then (1 : ℝ) else 0) * (if j = l then (1 : ℝ) else 0))) = A i j := by
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have h3 : (∑ k : Fin n, ∑ l : Fin n, A k l *
        ((if i = l then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0))) = A j i := by
      rw [Finset.sum_comm]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    calc (∑ k : Fin n, ∑ l : Fin n, A k l *
          (((if i = j then (1 : ℝ) else 0) * (if k = l then (1 : ℝ) else 0) +
            (if i = k then (1 : ℝ) else 0) * (if j = l then (1 : ℝ) else 0) +
            (if i = l then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0)) /
            ((n : ℝ) * ((n : ℝ) + 2))))
      _ = ((∑ k : Fin n, ∑ l : Fin n, A k l *
            ((if i = j then (1 : ℝ) else 0) * (if k = l then (1 : ℝ) else 0))) +
          (∑ k : Fin n, ∑ l : Fin n, A k l *
            ((if i = k then (1 : ℝ) else 0) * (if j = l then (1 : ℝ) else 0))) +
          (∑ k : Fin n, ∑ l : Fin n, A k l *
            ((if i = l then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0)))) /
          ((n : ℝ) * ((n : ℝ) + 2)) := by
        simp only [← mul_div_assoc, ← Finset.sum_div, mul_add, Finset.sum_add_distrib]
      _ = ((if i = j then (1 : ℝ) else 0) * A.trace + A i j + A j i) /
          ((n : ℝ) * ((n : ℝ) + 2)) := by rw [h1, h2, h3]
  rw [hsum_eval]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.transpose_apply,
    smul_eq_mul]
  field_simp [htr.ne', hn_pos.ne']
  ring

end PeanutDistribution

end Papers.arxiv_2503_09851
