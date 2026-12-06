/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arya Gayathri Memana, "Szegő-Type Limit
   Theorem in the Drury-Arveson space", arXiv:2508.00708 (v1), https://arxiv.org/abs/2508.00708.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2508_00708.Combinatorics
public import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Complex Unit Sphere Surface Measure and Monomial Integrals

This module formalizes the boundary of the complex $d$-dimensional unit ball
$\partial\mathbb{B}_d \subseteq \mathbb{C}^d$, the normalized rotation-invariant surface
probability measure $\sigma$ on $\partial\mathbb{B}_d$, the coordinate monomial functions
$z \mapsto z^\alpha$ in $C(\partial\mathbb{B}_d)$, and Rudin's monomial sphere integral formulas
(Propositions 1.4.8 and 1.4.9 in W. Rudin, *Function Theory in the Unit Ball of $\mathbb{C}^n$*,
`MR601594`) used in Corollary 3.8 of Arya Gayathri Memana, *Szegő-Type Limit Theorem in the
Drury-Arveson space* (`arXiv:2508.00708`).

## Main declarations

* `Papers.arxiv_2508_00708.ComplexBallBoundary`: the unit sphere
  $\partial\mathbb{B}_d = \{z \in \mathbb{C}^d : \|z\| = 1\}$.
* `Papers.arxiv_2508_00708.sphereMeasure`: the normalized rotation-invariant surface
  probability measure $\sigma$ on $\partial\mathbb{B}_d$.
* `Papers.arxiv_2508_00708.sphereCoord`, `sphereMonomial`, `sphereConjMonomial`: coordinate
  functions $z_i$ and monomials $z^\alpha, \overline{z^\alpha}$ in
  $C(\partial\mathbb{B}_d, \mathbb{C})$.
* `Papers.arxiv_2508_00708.integral_sphere_conj_monomial_mul_monomial_eq_zero`: Rudin
  Proposition 1.4.8 ($\int_{\partial\mathbb{B}_d} \overline{z^\alpha} z^\beta\,d\sigma = 0$ for
  $\alpha \neq \beta$).
* `Papers.arxiv_2508_00708.integral_sphere_norm_monomial_sq`: Rudin Proposition 1.4.9
  ($\int_{\partial\mathbb{B}_d} |z^\alpha|^2\,d\sigma = \frac{(d-1)!\alpha!}{(d-1+|\alpha|)!}$).

## Source correspondence

* `main.tex` (`arXiv:2508.00708`):
  * Section 1 & Section 2 (Theorem 2.3, $C(\partial\mathbb{B}_d)$ and $\sigma$):
    `ComplexBallBoundary`, `sphereMeasure`, `sphereCoord`, `sphereMonomial`.
  * Corollary 3.8 (citing Rudin `MR601594`, Props. 1.4.8 and 1.4.9):
    `integral_sphere_conj_monomial_mul_monomial_eq_zero`, `integral_sphere_norm_monomial_sq`.
-/

public section

open Filter Finset MeasureTheory Metric Set
open scoped BigOperators ENNReal NNReal Real Topology

namespace Papers.arxiv_2508_00708

/-! ### 1. Complex Unit Sphere $\partial\mathbb{B}_d$ and Normalized Surface Measure $\sigma$ -/

/-- The unit sphere $\partial\mathbb{B}_d = \{z \in \mathbb{C}^d : \|z\| = 1\}$. -/
@[nolint defsWithUnderscore]
noncomputable abbrev ComplexBallBoundary (d : ℕ) :=
  Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1

/-- The unnormalized surface measure on $\partial\mathbb{B}_d$ induced by Lebesgue measure on
$\mathbb{C}^d$. -/
@[nolint defsWithUnderscore]
noncomputable def rawSphereMeasure (d : ℕ) : Measure (ComplexBallBoundary d) :=
  (volume : Measure (EuclideanSpace ℂ (Fin d))).toSphere

/-- The normalized rotation-invariant surface probability measure $\sigma$ on
$\partial\mathbb{B}_d$. -/
@[nolint defsWithUnderscore]
noncomputable def sphereMeasure (d : ℕ) : Measure (ComplexBallBoundary d) :=
  (rawSphereMeasure d Set.univ)⁻¹ • rawSphereMeasure d

private theorem finrank_real_euclideanComplex (d : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℂ (Fin d)) = 2 * d := by
  have h1 := Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin d))
  rw [Complex.finrank_real_complex, finrank_euclideanSpace, Fintype.card_fin] at h1
  linarith

private instance instNontrivialEuclideanComplex (d : ℕ) [NeZero d] :
    Nontrivial (EuclideanSpace ℂ (Fin d)) := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  refine ⟨⟨(WithLp.equiv 2 (Fin d → ℂ)).symm (fun _ => 1), 0, ?_⟩⟩
  intro h
  have h0 := congr_fun (congr_arg (WithLp.equiv 2 (Fin d → ℂ)) h) ⟨0, hd⟩
  simp at h0

theorem rawSphereMeasure_univ_ne_zero (d : ℕ) [NeZero d] :
    rawSphereMeasure d Set.univ ≠ 0 := by
  intro h
  have hzero : rawSphereMeasure d = 0 := Measure.measure_univ_eq_zero.mp h
  exact (Measure.toSphere_ne_zero (μ := (volume : Measure (EuclideanSpace ℂ (Fin d))))) hzero

theorem rawSphereMeasure_univ_ne_top (d : ℕ) :
    rawSphereMeasure d Set.univ ≠ ⊤ := by
  unfold rawSphereMeasure
  rw [Measure.toSphere_apply_univ]
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ball_lt_top.ne)

instance instIsProbabilityMeasureSphereMeasure (d : ℕ) [NeZero d] :
    IsProbabilityMeasure (sphereMeasure d) where
  measure_univ := by
    unfold sphereMeasure
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (rawSphereMeasure_univ_ne_zero d)
      (rawSphereMeasure_univ_ne_top d)

/-! ### 2. Continuous Coordinate Monomials on $\partial\mathbb{B}_d$ -/

/-- The $i$-th coordinate function $z \mapsto z_i$ in $C(\partial\mathbb{B}_d, \mathbb{C})$. -/
@[nolint defsWithUnderscore]
noncomputable def sphereCoord {d : ℕ} (i : Fin d) : C(ComplexBallBoundary d, ℂ) where
  toFun z := (z : EuclideanSpace ℂ (Fin d)) i
  continuous_toFun :=
    (PiLp.continuous_apply 2 (fun _ : Fin d => ℂ) i).comp continuous_subtype_val

/-- The monomial $z \mapsto z^\alpha = \prod_{i=1}^d z_i^{\alpha_i}$ in
$C(\partial\mathbb{B}_d, \mathbb{C})$. -/
@[nolint defsWithUnderscore]
noncomputable def sphereMonomial {d : ℕ} (α : MultiIndex d) : C(ComplexBallBoundary d, ℂ) :=
  ∏ i : Fin d, sphereCoord i ^ α i

/-- The conjugate monomial $z \mapsto \overline{z^\alpha}$ in
$C(\partial\mathbb{B}_d, \mathbb{C})$. -/
@[nolint defsWithUnderscore]
noncomputable def sphereConjMonomial {d : ℕ} (α : MultiIndex d) : C(ComplexBallBoundary d, ℂ) :=
  star (sphereMonomial α)

@[simp]
theorem sphereCoord_apply {d : ℕ} (i : Fin d) (z : ComplexBallBoundary d) :
    sphereCoord i z = (z : EuclideanSpace ℂ (Fin d)) i := by
  unfold sphereCoord
  rfl

@[simp]
theorem sphereMonomial_apply {d : ℕ} (α : MultiIndex d) (z : ComplexBallBoundary d) :
    sphereMonomial α z = ∏ i : Fin d, ((z : EuclideanSpace ℂ (Fin d)) i) ^ α i := by
  unfold sphereMonomial
  simp

@[simp]
theorem sphereConjMonomial_apply {d : ℕ} (α : MultiIndex d) (z : ComplexBallBoundary d) :
    sphereConjMonomial α z = starRingEnd ℂ (sphereMonomial α z) := by
  unfold sphereConjMonomial
  rfl

@[simp]
theorem sphereMonomial_zero (d : ℕ) :
    sphereMonomial (0 : MultiIndex d) = 1 := by
  ext z
  simp

@[simp]
theorem sphereMonomial_basisIndex {d : ℕ} (i : Fin d) :
    sphereMonomial (basisIndex i) = sphereCoord i := by
  ext z
  simp only [sphereMonomial_apply, sphereCoord_apply]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp only [basisIndex_of_ne hji, pow_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

theorem sphereMonomial_add {d : ℕ} (α β : MultiIndex d) :
    sphereMonomial (α + β) = sphereMonomial α * sphereMonomial β := by
  ext z
  simp [pow_add, Finset.prod_mul_distrib]

/-! ### 3. Unitary Coordinate Phase Rotation and Rudin Proposition 1.4.8 -/

/-- Unitary coordinate phase rotation multiplying the $i_0$-th coordinate by $e^{i\theta}$. -/
private noncomputable def coordPhaseEquiv {d : ℕ} (i₀ : Fin d) (θ : ℝ) :
    EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d) where
  toFun x :=
    (WithLp.equiv 2 (Fin d → ℂ)).symm fun j =>
      if j = i₀ then Complex.exp (Complex.I * (θ : ℂ)) * x j else x j
  invFun x :=
    (WithLp.equiv 2 (Fin d → ℂ)).symm fun j =>
      if j = i₀ then Complex.exp (-Complex.I * (θ : ℂ)) * x j else x j
  map_add' x y := by
    ext j
    simp only [WithLp.equiv_symm_apply, PiLp.add_apply]
    split_ifs <;> ring
  map_smul' c x := by
    ext j
    simp only [RingHom.id_apply, WithLp.equiv_symm_apply, PiLp.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  left_inv x := by
    ext j
    simp only [WithLp.equiv_symm_apply]
    split_ifs with h
    · rw [← mul_assoc, ← Complex.exp_add]
      have h0 : -Complex.I * (θ : ℂ) + Complex.I * (θ : ℂ) = 0 := by ring
      rw [h0, Complex.exp_zero, one_mul]
    · rfl
  right_inv x := by
    ext j
    simp only [WithLp.equiv_symm_apply]
    split_ifs with h
    · rw [← mul_assoc, ← Complex.exp_add]
      have h0 : Complex.I * (θ : ℂ) + -Complex.I * (θ : ℂ) = 0 := by ring
      rw [h0, Complex.exp_zero, one_mul]
    · rfl
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    change ‖if j = i₀ then Complex.exp (Complex.I * (θ : ℂ)) * x j else x j‖ ^ 2 = ‖x j‖ ^ 2
    split_ifs with h
    · rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
    · rfl

private theorem coordPhaseEquiv_apply {d : ℕ} (i₀ : Fin d) (θ : ℝ)
    (x : EuclideanSpace ℂ (Fin d)) (j : Fin d) :
    coordPhaseEquiv i₀ θ x j =
      if j = i₀ then Complex.exp (Complex.I * (θ : ℂ)) * x j else x j :=
  rfl

private theorem measurePreserving_sphereCoordPhase {d : ℕ} (i₀ : Fin d) (θ : ℝ) :
    MeasurePreserving
      (Subtype.map (coordPhaseEquiv i₀ θ)
        (fun x (hx : x ∈ ComplexBallBoundary d) => by simpa using hx) :
        ComplexBallBoundary d → ComplexBallBoundary d)
      (sphereMeasure d) (sphereMeasure d) := by
  let eR : EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin d) :=
    { (coordPhaseEquiv i₀ θ).toLinearEquiv.restrictScalars ℝ with
      norm_map' := (coordPhaseEquiv i₀ θ).norm_map }
  have hvol : MeasurePreserving eR volume volume := eR.measurePreserving
  have hraw :
      (rawSphereMeasure d).map
        (Subtype.map (coordPhaseEquiv i₀ θ)
          (fun x (hx : x ∈ ComplexBallBoundary d) => by simpa using hx) :
          ComplexBallBoundary d → ComplexBallBoundary d) =
      rawSphereMeasure d := by
    unfold rawSphereMeasure
    have hmap := eR.map_toSphere (volume : Measure (EuclideanSpace ℂ (Fin d)))
    rw [hvol.map_eq] at hmap
    exact hmap
  have hmeas :
      Measurable
        (Subtype.map (coordPhaseEquiv i₀ θ)
          (fun x (hx : x ∈ ComplexBallBoundary d) => by simpa using hx) :
          ComplexBallBoundary d → ComplexBallBoundary d) :=
    (coordPhaseEquiv i₀ θ).continuous.measurable.subtype_map _
  refine ⟨hmeas, ?_⟩
  unfold sphereMeasure
  rw [Measure.map_smul, hraw]
  exact hmeas.aemeasurable

/-- **Rudin Proposition 1.4.8 (`MR601594`)**: Distinct monomials are orthogonal in
$L^2(\partial\mathbb{B}_d, \sigma)$:
$$\int_{\partial\mathbb{B}_d} \overline{z^\alpha} z^\beta\, d\sigma(z) = 0 \quad
(\alpha \neq \beta).$$ -/
theorem integral_sphere_conj_monomial_mul_monomial_eq_zero {d : ℕ}
    {α β : MultiIndex d} (hab : α ≠ β) :
    ∫ z : ComplexBallBoundary d,
        sphereConjMonomial α z * sphereMonomial β z ∂(sphereMeasure d) = 0 := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, α i₀ ≠ β i₀ := Function.ne_iff.mp hab
  let k : ℤ := (β i₀ : ℤ) - (α i₀ : ℤ)
  have hk_ne : k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hi₀.symm)
  let θ : ℝ := Real.pi / ((|k| : ℝ) + 1)
  let rot : ComplexBallBoundary d → ComplexBallBoundary d :=
    Subtype.map (coordPhaseEquiv i₀ θ) fun x hx => by simpa using hx
  have hmp := measurePreserving_sphereCoordPhase (d := d) i₀ θ
  have hint_rot :
      ∫ z : ComplexBallBoundary d,
          sphereConjMonomial α (rot z) * sphereMonomial β (rot z) ∂(sphereMeasure d) =
        ∫ z : ComplexBallBoundary d,
          sphereConjMonomial α z * sphereMonomial β z ∂(sphereMeasure d) := by
    have haesm :
        AEStronglyMeasurable
          (fun z : ComplexBallBoundary d => sphereConjMonomial α z * sphereMonomial β z)
          ((sphereMeasure d).map rot) :=
      ((sphereConjMonomial α).continuous.mul (sphereMonomial β).continuous).aestronglyMeasurable
    rw [← integral_map hmp.aemeasurable haesm, hmp.map_eq]
  have hfactor :
      ∀ z : ComplexBallBoundary d,
        sphereConjMonomial α (rot z) * sphereMonomial β (rot z) =
          Complex.exp (Complex.I * ((k : ℝ) * θ : ℝ)) *
            (sphereConjMonomial α z * sphereMonomial β z) := by
    intro z
    simp only [sphereConjMonomial_apply, sphereMonomial_apply, rot, Subtype.map_coe,
      coordPhaseEquiv_apply]
    have hprod :
        ∀ γ : MultiIndex d,
          (∏ j : Fin d,
              (if j = i₀ then Complex.exp (Complex.I * (θ : ℂ)) * (z : EuclideanSpace ℂ (Fin d)) j
               else (z : EuclideanSpace ℂ (Fin d)) j) ^ γ j) =
            Complex.exp (Complex.I * ((γ i₀ : ℝ) * θ : ℝ)) *
              ∏ j : Fin d, ((z : EuclideanSpace ℂ (Fin d)) j) ^ γ j := by
      intro γ
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
      simp only [↓reduceIte, mul_pow, ← Complex.exp_nat_mul]
      have hexp :
          (γ i₀ : ℂ) * (Complex.I * (θ : ℂ)) = Complex.I * ((γ i₀ : ℝ) * θ : ℝ) := by
        push_cast
        ring
      rw [hexp, mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun j hj => ?_
      have hji : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      simp [hji]
    rw [hprod α, hprod β, map_mul, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    have hexp_comb :
        Complex.exp (-Complex.I * ((α i₀ : ℝ) * θ : ℝ)) *
          Complex.exp (Complex.I * ((β i₀ : ℝ) * θ : ℝ)) =
        Complex.exp (Complex.I * ((k : ℝ) * θ : ℝ)) := by
      rw [← Complex.exp_add]
      congr 1
      have hk_cast : (k : ℂ) = (β i₀ : ℂ) - (α i₀ : ℂ) := by
        dsimp [k]
        push_cast
        ring
      push_cast
      rw [hk_cast]
      ring
    calc
      Complex.exp (-Complex.I * ((α i₀ : ℝ) * θ : ℝ)) *
          starRingEnd ℂ (∏ j : Fin d, ((z : EuclideanSpace ℂ (Fin d)) j) ^ α j) *
          (Complex.exp (Complex.I * ((β i₀ : ℝ) * θ : ℝ)) *
            ∏ j : Fin d, ((z : EuclideanSpace ℂ (Fin d)) j) ^ β j)
        = (Complex.exp (-Complex.I * ((α i₀ : ℝ) * θ : ℝ)) *
            Complex.exp (Complex.I * ((β i₀ : ℝ) * θ : ℝ))) *
            (starRingEnd ℂ (∏ j : Fin d, ((z : EuclideanSpace ℂ (Fin d)) j) ^ α j) *
              ∏ j : Fin d, ((z : EuclideanSpace ℂ (Fin d)) j) ^ β j) := by ring
      _ = Complex.exp (Complex.I * ((k : ℝ) * θ : ℝ)) *
            (starRingEnd ℂ (∏ j : Fin d, ((z : EuclideanSpace ℂ (Fin d)) j) ^ α j) *
              ∏ j : Fin d, ((z : EuclideanSpace ℂ (Fin d)) j) ^ β j) := by rw [hexp_comb]
  simp_rw [hfactor, integral_const_mul] at hint_rot
  have hphase_ne_one : Complex.exp (Complex.I * ((k : ℝ) * θ : ℝ)) ≠ 1 := by
    rw [ne_eq, Complex.exp_eq_one_iff]
    rintro ⟨n, hn⟩
    have him : (k : ℝ) * θ = (n : ℝ) * (2 * Real.pi) := by
      have h0 := congr_arg Complex.im hn
      simpa using h0
    have hden_pos : (0 : ℝ) < (|k| : ℝ) + 1 := by positivity
    have hk_real_ne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk_ne
    have hn_ne : n ≠ 0 := by
      rintro rfl
      rw [Int.cast_zero, zero_mul] at him
      have hθ_ne : θ ≠ 0 := div_ne_zero Real.pi_ne_zero hden_pos.ne'
      exact mul_ne_zero hk_real_ne hθ_ne him
    have habs_lt : |(k : ℝ) * θ| < 2 * Real.pi := by
      rw [abs_mul, abs_of_pos (div_pos Real.pi_pos hden_pos)]
      have hlt1 : |(k : ℝ)| / ((|k| : ℝ) + 1) < 1 := by
        rw [div_lt_one hden_pos]
        linarith
      calc
        |(k : ℝ)| * (Real.pi / ((|k| : ℝ) + 1)) = (|(k : ℝ)| / ((|k| : ℝ) + 1)) * Real.pi := by
            ring
        _ < 1 * Real.pi := mul_lt_mul_of_pos_right hlt1 Real.pi_pos
        _ < 2 * Real.pi := by linarith [Real.pi_pos]
    have habs_eq : |(k : ℝ) * θ| = |(n : ℝ)| * (2 * Real.pi) := by
      rw [him, abs_mul, abs_of_pos Real.two_pi_pos]
    have hn_ge_one : (1 : ℝ) ≤ |(n : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |n| := Int.one_le_abs hn_ne
      have h2 : (1 : ℝ) ≤ (|n| : ℝ) := by exact_mod_cast h1
      simpa [Int.cast_abs] using h2
    nlinarith [Real.pi_pos]
  have hsub :
      (Complex.exp (Complex.I * ((k : ℝ) * θ : ℝ)) - 1) *
        ∫ z : ComplexBallBoundary d,
          sphereConjMonomial α z * sphereMonomial β z ∂(sphereMeasure d) = 0 := by
    linear_combination hint_rot
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hphase_ne_one)

/-! ### 4. Gaussian Moments and Rudin Proposition 1.4.9 -/

/-- One-dimensional complex Gaussian moment:
$\int_{\mathbb{C}} \|w\|^{2k} e^{-\|w\|^2}\,dw = \pi \cdot k!$. -/
private theorem integral_complex_norm_pow_mul_exp (k : ℕ) :
    ∫ w : ℂ, ‖w‖ ^ (2 * k) * Real.exp (-‖w‖ ^ 2) = Real.pi * (Nat.factorial k : ℝ) := by
  have hq : (-2 : ℝ) < (2 * k : ℝ) := by
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have h := Complex.integral_rpow_mul_exp_neg_rpow (p := 2) (q := (2 * k : ℝ))
    (by norm_num) hq
  have h1 : ∀ w : ℂ, ‖w‖ ^ (2 * k) * Real.exp (-‖w‖ ^ 2) =
      ‖w‖ ^ ((2 * k : ℝ)) * Real.exp (-‖w‖ ^ (2 : ℝ)) := by
    intro w
    have hpow1 : ‖w‖ ^ (2 * k) = ‖w‖ ^ ((2 * k : ℝ)) := by
      rw [← Real.rpow_natCast]
      push_cast
      rfl
    have hpow2 : ‖w‖ ^ 2 = ‖w‖ ^ (2 : ℝ) := by
      rw [← Real.rpow_natCast]
      norm_num
    rw [hpow1, hpow2]
  simp_rw [h1]
  rw [h]
  have harg : (((2 * k : ℝ) + 2) / 2) = (k : ℝ) + 1 := by ring
  rw [harg, Real.Gamma_nat_eq_factorial]
  ring

private theorem integrable_complex_norm_pow_mul_exp (k : ℕ) :
    Integrable (fun w : ℂ => ‖w‖ ^ (2 * k) * Real.exp (-‖w‖ ^ 2)) := by
  by_contra hnot
  have hzero : ∫ w : ℂ, ‖w‖ ^ (2 * k) * Real.exp (-‖w‖ ^ 2) = 0 :=
    integral_undef hnot
  rw [integral_complex_norm_pow_mul_exp] at hzero
  have hpos : (0 : ℝ) < Real.pi * (Nat.factorial k : ℝ) := by positivity
  linarith

/-- Radial Gamma integral on $(0, \infty)$:
$\int_0^\infty r^{2m + 2d - 1} e^{-r^2}\,dr = \frac{1}{2} (m + d - 1)!$ for $d \ge 1$. -/
private theorem integral_Ioi_radial_gamma {d : ℕ} [NeZero d] (m : ℕ) :
    ∫ r in Ioi (0 : ℝ), r ^ (2 * m + 2 * d - 1) * Real.exp (-r ^ 2) =
      (1 / 2 : ℝ) * (Nat.factorial (m + d - 1) : ℝ) := by
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hq : (-1 : ℝ) < (2 * m + 2 * d - 1 : ℝ) := by
    have h1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have h2 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have h := integral_rpow_mul_exp_neg_rpow (p := 2) (q := (2 * m + 2 * d - 1 : ℝ))
    (by norm_num) hq
  have h1 : ∀ r : ℝ, r ^ (2 * m + 2 * d - 1) * Real.exp (-r ^ 2) =
      r ^ ((2 * m + 2 * d - 1 : ℝ)) * Real.exp (-r ^ (2 : ℝ)) := by
    intro r
    have hexp_cast : ((2 * m + 2 * d - 1 : ℕ) : ℝ) = (2 * m + 2 * d - 1 : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hpow2 : r ^ 2 = r ^ (2 : ℝ) := by
      rw [← Real.rpow_natCast]
      norm_num
    rw [← Real.rpow_natCast, hexp_cast, hpow2]
  simp_rw [h1]
  rw [h]
  have harg : (((2 * m + 2 * d - 1 : ℝ) + 1) / 2) = ((m + d - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [harg, Real.Gamma_nat_eq_factorial]

/-- Gaussian monomial integral over $\mathbb{C}^d$:
$$\int_{\mathbb{C}^d} \left(\prod_{i=1}^d \|x_i\|^{2\alpha_i}\right) e^{-\|x\|^2}\,dx =
\pi^d \alpha!.$$ -/
private theorem integral_gaussian_euclideanComplex (d : ℕ) (α : MultiIndex d) :
    ∫ x : EuclideanSpace ℂ (Fin d),
        (∏ i : Fin d, ‖x i‖ ^ (2 * α i)) * Real.exp (-‖x‖ ^ 2) =
      Real.pi ^ d * (multiFactorial α : ℝ) := by
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℂ)).symm
  have hmp : MeasurePreserving e volume volume :=
    PiLp.volume_preserving_symm_measurableEquiv_toLp (fun _ : Fin d => ℂ)
  have hrewrite :
      (∫ x : EuclideanSpace ℂ (Fin d),
          (∏ i : Fin d, ‖x i‖ ^ (2 * α i)) * Real.exp (-‖x‖ ^ 2)) =
        ∫ z : Fin d → ℂ,
          ∏ i : Fin d, (‖z i‖ ^ (2 * α i) * Real.exp (-‖z i‖ ^ 2)) := by
    rw [← hmp.integral_comp'
      (fun z : Fin d → ℂ => ∏ i : Fin d, (‖z i‖ ^ (2 * α i) * Real.exp (-‖z i‖ ^ 2)))]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    have hnorm : ‖x‖ ^ 2 = ∑ i : Fin d, ‖x i‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
    rw [hnorm, Real.exp_neg, Real.exp_sum, Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
    simp_rw [← Real.exp_neg]
    rfl
  rw [hrewrite, MeasureTheory.integral_fintype_prod_volume_eq_prod
    (fun i => fun w : ℂ => ‖w‖ ^ (2 * α i) * Real.exp (-‖w‖ ^ 2))]
  simp_rw [integral_complex_norm_pow_mul_exp]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_prod]
  rfl

private theorem integrable_gaussian_euclideanComplex (d : ℕ) (α : MultiIndex d) :
    Integrable
      (fun x : EuclideanSpace ℂ (Fin d) =>
        (∏ i : Fin d, ‖x i‖ ^ (2 * α i)) * Real.exp (-‖x‖ ^ 2)) := by
  by_contra hnot
  have hzero := integral_undef hnot
  rw [integral_gaussian_euclideanComplex] at hzero
  have hpos : (0 : ℝ) < Real.pi ^ d * (multiFactorial α : ℝ) := by
    have := multiFactorial_pos α
    positivity
  linarith

/-- Polar-coordinate relation between Gaussian monomial integrals and spherical integrals. -/
private theorem integral_gaussian_eq_radial_mul_rawSphere {d : ℕ} [NeZero d] (α : MultiIndex d) :
    Real.pi ^ d * (multiFactorial α : ℝ) =
      ((1 / 2 : ℝ) * (Nat.factorial (multiWeight α + d - 1) : ℝ)) *
        ∫ z : ComplexBallBoundary d,
          (∏ i : Fin d, ‖(z : EuclideanSpace ℂ (Fin d)) i‖ ^ (2 * α i))
            ∂(rawSphereMeasure d) := by
  rw [← integral_gaussian_euclideanComplex d α,
    TauCeti.integral_eq_integral_Ioi_integral_toSphere _
      (integrable_gaussian_euclideanComplex d α)]
  rw [finrank_real_euclideanComplex d]
  have hinner :
      ∀ r ∈ Ioi (0 : ℝ),
        r ^ (2 * d - 1) •
            ∫ u : ComplexBallBoundary d,
              (∏ i : Fin d, ‖(r • (u : EuclideanSpace ℂ (Fin d))) i‖ ^ (2 * α i)) *
                Real.exp (-‖r • (u : EuclideanSpace ℂ (Fin d))‖ ^ 2) ∂(rawSphereMeasure d) =
          (r ^ (2 * multiWeight α + 2 * d - 1) * Real.exp (-r ^ 2)) *
            ∫ u : ComplexBallBoundary d,
              (∏ i : Fin d, ‖(u : EuclideanSpace ℂ (Fin d)) i‖ ^ (2 * α i))
                ∂(rawSphereMeasure d) := by
    intro r hr
    have hr0 : 0 ≤ r := le_of_lt hr
    have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
    have hpoint :
        ∀ u : ComplexBallBoundary d,
          (∏ i : Fin d, ‖(r • (u : EuclideanSpace ℂ (Fin d))) i‖ ^ (2 * α i)) *
            Real.exp (-‖r • (u : EuclideanSpace ℂ (Fin d))‖ ^ 2) =
          (r ^ (2 * multiWeight α) * Real.exp (-r ^ 2)) *
            ∏ i : Fin d, ‖(u : EuclideanSpace ℂ (Fin d)) i‖ ^ (2 * α i) := by
      intro u
      have hunorm : ‖(u : EuclideanSpace ℂ (Fin d))‖ = 1 := norm_eq_of_mem_sphere u
      rw [norm_smul, hunorm, mul_one, Real.norm_of_nonneg hr0]
      have hprod_r :
          (∏ i : Fin d, ‖(r • (u : EuclideanSpace ℂ (Fin d))) i‖ ^ (2 * α i)) =
            r ^ (2 * multiWeight α) *
              ∏ i : Fin d, ‖(u : EuclideanSpace ℂ (Fin d)) i‖ ^ (2 * α i) := by
        have hterm :
            ∀ i : Fin d,
              ‖(r • (u : EuclideanSpace ℂ (Fin d))) i‖ ^ (2 * α i) =
                r ^ (2 * α i) * ‖(u : EuclideanSpace ℂ (Fin d)) i‖ ^ (2 * α i) := by
          intro i
          simp [Real.norm_of_nonneg hr0, mul_pow]
        have hpow_prod :
            ∀ s : Finset (Fin d), (∏ i ∈ s, r ^ (2 * α i)) = r ^ (∑ i ∈ s, 2 * α i) :=
          fun s => Finset.induction_on s (by simp)
            (fun a s ha ih => by simp [Finset.prod_insert ha, Finset.sum_insert ha, ih, pow_add])
        simp_rw [hterm, Finset.prod_mul_distrib, hpow_prod]
        congr 2
        exact (Finset.mul_sum Finset.univ (fun i => α i) 2).symm
      rw [hprod_r]
      ring
    simp_rw [hpoint, integral_const_mul, smul_eq_mul]
    have hpow :
        r ^ (2 * d - 1) * (r ^ (2 * multiWeight α) * Real.exp (-r ^ 2)) =
          r ^ (2 * multiWeight α + 2 * d - 1) * Real.exp (-r ^ 2) := by
      rw [← mul_assoc, ← pow_add]
      congr 2
      omega
    rw [← mul_assoc, hpow]
  unfold rawSphereMeasure at hinner
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_mul_const,
    integral_Ioi_radial_gamma (multiWeight α)]
  rfl

/-- **Rudin Proposition 1.4.9 (`MR601594`)**: Exact monomial $L^2(\partial\mathbb{B}_d, \sigma)$
norm identity:
$$\int_{\partial\mathbb{B}_d} \overline{z^\alpha} z^\alpha\, d\sigma(z) =
\frac{(d - 1)!\, \alpha!}{(d - 1 + |\alpha|)!}.$$ -/
theorem integral_sphere_norm_monomial_sq {d : ℕ} [NeZero d] (α : MultiIndex d) :
    ∫ z : ComplexBallBoundary d,
        sphereConjMonomial α z * sphereMonomial α z ∂(sphereMeasure d) =
      ((Nat.factorial (d - 1) * multiFactorial α : ℝ) /
        (Nat.factorial (d - 1 + multiWeight α) : ℝ) : ℝ) := by
  have hpoint :
      ∀ z : ComplexBallBoundary d,
        sphereConjMonomial α z * sphereMonomial α z =
          ((∏ i : Fin d, ‖(z : EuclideanSpace ℂ (Fin d)) i‖ ^ (2 * α i) : ℝ) : ℂ) := by
    intro z
    simp only [sphereConjMonomial_apply, sphereMonomial_apply]
    rw [map_prod, ← Finset.prod_mul_distrib, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, ← mul_pow, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, pow_mul]
    push_cast
    rfl
  simp_rw [hpoint, integral_complex_ofReal]
  congr 1
  unfold sphereMeasure
  rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  have h0 := integral_gaussian_eq_radial_mul_rawSphere (d := d) 0
  simp only [multiFactorial_zero, Nat.cast_one, mul_one, multiWeight_zero, zero_add,
    Pi.zero_apply, mul_zero, pow_zero, Finset.prod_const_one, integral_const,
    Measure.real, smul_eq_mul] at h0
  have hα := integral_gaussian_eq_radial_mul_rawSphere (d := d) α
  have hpi_ne : Real.pi ^ d ≠ 0 := pow_ne_zero d Real.pi_ne_zero
  have hfac_ad_ne : (Nat.factorial (multiWeight α + d - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hraw_univ_ne : (rawSphereMeasure d Set.univ).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr
      ⟨rawSphereMeasure_univ_ne_zero d, rawSphereMeasure_univ_ne_top d⟩
  have hidx : d - 1 + multiWeight α = multiWeight α + d - 1 := by
    have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
    omega
  rw [hidx, eq_div_iff hfac_ad_ne]
  have hprod :
      ((rawSphereMeasure d Set.univ).toReal * Real.pi ^ d) *
        ((rawSphereMeasure d Set.univ).toReal⁻¹ *
          (∫ z : ComplexBallBoundary d,
            ∏ i : Fin d, ‖(z : EuclideanSpace ℂ (Fin d)) i‖ ^ (2 * α i)
              ∂(rawSphereMeasure d)) *
          (Nat.factorial (multiWeight α + d - 1) : ℝ)) =
      ((rawSphereMeasure d Set.univ).toReal * Real.pi ^ d) *
        (Nat.factorial (d - 1) * multiFactorial α : ℝ) := by
    calc
      ((rawSphereMeasure d Set.univ).toReal * Real.pi ^ d) *
          ((rawSphereMeasure d Set.univ).toReal⁻¹ *
            (∫ z : ComplexBallBoundary d,
              ∏ i : Fin d, ‖(z : EuclideanSpace ℂ (Fin d)) i‖ ^ (2 * α i)
                ∂(rawSphereMeasure d)) *
            (Nat.factorial (multiWeight α + d - 1) : ℝ))
        = 2 * ((rawSphereMeasure d Set.univ).toReal * (rawSphereMeasure d Set.univ).toReal⁻¹) *
            ((1 / 2 : ℝ) * (Nat.factorial (multiWeight α + d - 1) : ℝ) *
              ∫ z : ComplexBallBoundary d,
                ∏ i : Fin d, ‖(z : EuclideanSpace ℂ (Fin d)) i‖ ^ (2 * α i)
                  ∂(rawSphereMeasure d)) * Real.pi ^ d := by ring
      _ = 2 * 1 * (Real.pi ^ d * (multiFactorial α : ℝ)) * Real.pi ^ d := by
          rw [mul_inv_cancel₀ hraw_univ_ne, ← hα]
      _ = 2 * ((1 / 2 : ℝ) * (Nat.factorial (d - 1) : ℝ) * (rawSphereMeasure d Set.univ).toReal) *
            Real.pi ^ d * (multiFactorial α : ℝ) := by
          rw [← h0]
          ring
      _ = ((rawSphereMeasure d Set.univ).toReal * Real.pi ^ d) *
            (Nat.factorial (d - 1) * multiFactorial α : ℝ) := by ring
  exact mul_left_cancel₀ (mul_ne_zero hraw_univ_ne hpi_ne) hprod

end Papers.arxiv_2508_00708
