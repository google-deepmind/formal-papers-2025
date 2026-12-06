module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Giesselmann, Hendrik Ranocha,
   "Convergence of hyperbolic approximations to higher-order PDEs for smooth solutions",
   arXiv:2508.04112v2, https://arxiv.org/abs/2508.04112, DOI: https://doi.org/10.5802/jcm.144.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Analytic Wiener Mode Space and Unitary Propagator for Hyperbolic Kawahara

This module constructs the five-component Fourier-mode analytic Wiener space, the quadratic
Burgers mode convolution `quadMode`, the skew-Hermitian rescaled hyperbolic Kawahara relaxation
matrix `kawaharaRescaledMat` and operator `linOp`, its unitary propagator `propOp`, and the
associated Duhamel differentiability and conjugate-symmetry identities.

## Main declarations

* `Papers.«arxiv-2508.04112».AnalyticPDE.ModeVec`,
  `Papers.«arxiv-2508.04112».AnalyticPDE.ModeSeq`: five-component complex mode vectors in
  `EuclideanSpace ℂ (Fin 5)` and integer-indexed Fourier mode sequences.
* `Papers.«arxiv-2508.04112».AnalyticPDE.IsConjSymm`,
  `Papers.«arxiv-2508.04112».AnalyticPDE.IsWienerBounded`: conjugate-symmetry predicate for
  real-valued Fourier series and exponential-weight `ℓ¹` Wiener norm bounds.
* `Papers.«arxiv-2508.04112».AnalyticPDE.quadMode`,
  `Papers.«arxiv-2508.04112».AnalyticPDE.kawaharaRescaledMat`,
  `Papers.«arxiv-2508.04112».AnalyticPDE.linOp`,
  `Papers.«arxiv-2508.04112».AnalyticPDE.propOp`: quadratic Burgers mode convolution,
  skew-Hermitian rescaled hyperbolic Kawahara symbol matrix and operator, and unitary propagator.
* `Papers.«arxiv-2508.04112».AnalyticPDE.isWienerBounded_quadMode`,
  `Papers.«arxiv-2508.04112».AnalyticPDE.hasDerivAt_duhamel`: Cauchy–Kovalevskaya/Wiener
  estimate for `quadMode` and Duhamel time-derivative formula for `propOp`.

## Source correspondence

* Section 3.2 (Eq. (3.35)): rescaled Fourier-mode form of
  the five-component energy-conservative hyperbolic Kawahara approximation.
-/

public section
noncomputable section

namespace Papers.arxiv_2508_04112.AnalyticPDE

open scoped Topology

/-! ### Analytic Wiener sequences and quadratic mode convolution -/

/-- Five-component complex Fourier mode vector in `EuclideanSpace ℂ (Fin 5)`. -/
abbrev ModeVec : Type := EuclideanSpace ℂ (Fin 5)

/-- Integer-indexed sequence of five-component complex Fourier mode vectors. -/
abbrev ModeSeq : Type := ℤ → ModeVec

/-- Componentwise complex conjugation on `ModeVec`. -/
@[expose] def vecConj (v : ModeVec) : ModeVec :=
  WithLp.toLp 2 fun j ↦ star (v.ofLp j)

theorem vecConj_def (v : ModeVec) :
    vecConj v = WithLp.toLp 2 fun j ↦ star (v.ofLp j) := rfl

@[simp]
theorem vecConj_ofLp (v : ModeVec) (j : Fin 5) :
    (vecConj v).ofLp j = star (v.ofLp j) := rfl

theorem vecConj_add (u v : ModeVec) : vecConj (u + v) = vecConj u + vecConj v := by
  ext j; simp

theorem vecConj_real_smul (r : ℝ) (v : ModeVec) : vecConj (r • v) = r • vecConj v := by
  ext j; simp [Complex.real_smul]

theorem norm_vecConj (v : ModeVec) : ‖vecConj v‖ = ‖v‖ := by
  have hsq : ‖vecConj v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  nlinarith [norm_nonneg (vecConj v), norm_nonneg v]

/-- Componentwise complex conjugation on `ModeVec` as a real linear isometry equivalence. -/
@[expose] def vecConjLIE : ModeVec ≃ₗᵢ[ℝ] ModeVec where
  toFun := vecConj
  invFun := vecConj
  left_inv v := by ext j; simp
  right_inv v := by ext j; simp
  map_add' := vecConj_add
  map_smul' := vecConj_real_smul
  norm_map' := norm_vecConj

@[simp]
theorem vecConjLIE_apply (v : ModeVec) : vecConjLIE v = vecConj v := rfl

/-- Conjugate-symmetry predicate `vecConj (u (-k)) = u k` characterizing real-valued periodic
Fourier expansions. -/
@[expose] def IsConjSymm (u : ModeSeq) : Prop :=
  ∀ k : ℤ, vecConj (u (-k)) = u k

theorem isConjSymm_def (u : ModeSeq) :
    IsConjSymm u = (∀ k : ℤ, vecConj (u (-k)) = u k) := rfl

@[simp]
theorem isConjSymm_iff (u : ModeSeq) :
    IsConjSymm u ↔ ∀ k : ℤ, vecConj (u (-k)) = u k := Iff.rfl

theorem isConjSymm_zero : IsConjSymm 0 := fun _ ↦ by ext j; simp

theorem isConjSymm_add {u v : ModeSeq} (hu : IsConjSymm u) (hv : IsConjSymm v) :
    IsConjSymm (u + v) := fun k ↦ by simp [Pi.add_apply, vecConj_add, hu k, hv k]

theorem isConjSymm_sub {u v : ModeSeq} (hu : IsConjSymm u) (hv : IsConjSymm v) :
    IsConjSymm (u - v) := fun k ↦ by
  have hneg : vecConj (-v (-k)) = -v k :=
    (map_neg vecConjLIE (v (-k))).trans (congrArg Neg.neg (hv k))
  simpa [sub_eq_add_neg, Pi.add_apply, vecConj_add, hu k] using hneg

theorem norm_ofLp_le (v : ModeVec) (j : Fin 5) : ‖v.ofLp j‖ ≤ ‖v‖ := by
  simpa using PiLp.norm_apply_le v j

/-- Injection of a scalar `z : ℂ` into the `0`-th slot of `ModeVec`. -/
@[expose] def e0Vec (z : ℂ) : ModeVec := z • EuclideanSpace.single (0 : Fin 5) (1 : ℂ)

theorem e0Vec_def (z : ℂ) :
    e0Vec z = z • EuclideanSpace.single (0 : Fin 5) (1 : ℂ) := rfl

@[simp]
theorem e0Vec_ofLp_zero (z : ℂ) : (e0Vec z).ofLp 0 = z := by simp [e0Vec]

@[simp]
theorem e0Vec_ofLp_ne_zero (z : ℂ) {j : Fin 5} (hj : j ≠ 0) : (e0Vec z).ofLp j = 0 := by
  simp [e0Vec, hj]

@[simp]
theorem norm_e0Vec (z : ℂ) : ‖e0Vec z‖ = ‖z‖ := by
  rw [e0Vec, norm_smul, PiLp.norm_single, norm_one, mul_one]

theorem continuous_e0Vec : Continuous e0Vec := continuous_id.smul continuous_const

/-- Summability of `exp (-δ * |k|)` over `ℤ` for `δ > 0`. -/
theorem summable_exp_neg_abs {δ : ℝ} (hδ : 0 < δ) :
    Summable fun k : ℤ ↦ Real.exp (-δ * |(k : ℝ)|) := by
  have hgeom : Summable fun n : ℕ ↦ (Real.exp (-δ)) ^ n :=
    summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (by linarith))
  have hnat : Summable fun n : ℕ ↦ Real.exp (-δ * |(n : ℝ)|) :=
    hgeom.congr fun n ↦ by rw [← Real.exp_nat_mul, abs_of_nonneg (Nat.cast_nonneg n)]; ring_nf
  exact Summable.of_nat_of_neg hnat (by simpa [abs_neg] using hnat)

/-- Uniform bound `|x| ^ m * exp (-δ * |x|) ≤ m! / δ ^ m` for `δ > 0`. -/
theorem abs_pow_mul_exp_neg_le {δ : ℝ} (hδ : 0 < δ) (m : ℕ) (x : ℝ) :
    |x| ^ m * Real.exp (-δ * |x|) ≤ (m.factorial : ℝ) / δ ^ m := by
  have h1 : (δ * |x|) ^ m / (m.factorial : ℝ) ≤ Real.exp (δ * |x|) :=
    Real.pow_div_factorial_le_exp _ (mul_nonneg hδ.le (abs_nonneg x)) m
  have hfac : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have h2 : |x| ^ m ≤ ((m.factorial : ℝ) / δ ^ m) * Real.exp (δ * |x|) := by
    rw [mul_pow, div_le_iff₀ hfac] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hδ m)]; linarith
  calc
    |x| ^ m * Real.exp (-δ * |x|)
      ≤ ((m.factorial : ℝ) / δ ^ m) * Real.exp (δ * |x|) * Real.exp (-δ * |x|) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
    _ = (m.factorial : ℝ) / δ ^ m := by rw [mul_assoc, ← Real.exp_add]; simp

private lemma abs_mul_exp_le {ρ ρ' : ℝ} (hρ : ρ < ρ') (x : ℝ) :
    |x| * Real.exp (ρ * |x|) ≤ Real.exp (ρ' * |x|) / (ρ' - ρ) := by
  rw [le_div_iff₀ (sub_pos.mpr hρ)]
  have h1 : (ρ' - ρ) * |x| ≤ Real.exp ((ρ' - ρ) * |x|) := by
    linarith [Real.add_one_le_exp ((ρ' - ρ) * |x|)]
  calc
    |x| * Real.exp (ρ * |x|) * (ρ' - ρ) = ((ρ' - ρ) * |x|) * Real.exp (ρ * |x|) := by ring
    _ ≤ Real.exp ((ρ' - ρ) * |x|) * Real.exp (ρ * |x|) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
    _ = Real.exp (ρ' * |x|) := by rw [← Real.exp_add]; ring_nf

/-- Exponentially weighted term `exp (ρ * |k|) * ‖u k‖` for analytic Wiener sequences. -/
@[expose] def wienerTerm (ρ : ℝ) (u : ModeSeq) (k : ℤ) : ℝ :=
  Real.exp (ρ * |(k : ℝ)|) * ‖u k‖

@[simp]
theorem wienerTerm_def (ρ : ℝ) (u : ModeSeq) (k : ℤ) :
    wienerTerm ρ u k = Real.exp (ρ * |(k : ℝ)|) * ‖u k‖ := rfl

theorem wienerTerm_nonneg (ρ : ℝ) (u : ModeSeq) (k : ℤ) :
    0 ≤ wienerTerm ρ u k := by unfold wienerTerm; positivity

/-- Analytic Wiener norm `∑' k : ℤ, exp (ρ * |k|) * ‖u k‖`. -/
@[expose] def wienerNorm (ρ : ℝ) (u : ModeSeq) : ℝ := ∑' k : ℤ, wienerTerm ρ u k

theorem wienerNorm_def (ρ : ℝ) (u : ModeSeq) :
    wienerNorm ρ u = ∑' k : ℤ, wienerTerm ρ u k := rfl

/-- Guarded membership in the analytic Wiener ball of radius `R` at analyticity strip `ρ`. -/
@[expose] def IsWienerBounded (ρ R : ℝ) (u : ModeSeq) : Prop :=
  Summable (wienerTerm ρ u) ∧ wienerNorm ρ u ≤ R

theorem isWienerBounded_def (ρ R : ℝ) (u : ModeSeq) :
    IsWienerBounded ρ R u = (Summable (wienerTerm ρ u) ∧ wienerNorm ρ u ≤ R) := rfl

@[simp]
theorem isWienerBounded_iff (ρ R : ℝ) (u : ModeSeq) :
    IsWienerBounded ρ R u ↔ Summable (wienerTerm ρ u) ∧ wienerNorm ρ u ≤ R := Iff.rfl

theorem IsWienerBounded.congr_wienerTerm {ρ R : ℝ} {u v : ModeSeq}
    (hu : IsWienerBounded ρ R u) (heq : wienerTerm ρ v = wienerTerm ρ u) :
    IsWienerBounded ρ R v :=
  ⟨heq ▸ hu.1, by rw [wienerNorm_def, heq]; exact hu.2⟩

theorem isWienerBounded_zero (ρ : ℝ) {R : ℝ} (hR : 0 ≤ R) : IsWienerBounded ρ R 0 := by
  have heq : wienerTerm ρ 0 = 0 := by ext k; simp [wienerTerm]
  exact ⟨heq ▸ summable_zero, by simpa [wienerNorm, heq] using hR⟩

theorem IsWienerBounded.mono_rho {ρ₁ ρ₂ R : ℝ} (hρ : ρ₁ ≤ ρ₂) {u : ModeSeq}
    (hu : IsWienerBounded ρ₂ R u) : IsWienerBounded ρ₁ R u := by
  have hle : ∀ k : ℤ, wienerTerm ρ₁ u k ≤ wienerTerm ρ₂ u k := fun k ↦
    mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hρ (abs_nonneg _))) (norm_nonneg _)
  have hs := Summable.of_nonneg_of_le (fun _ ↦ by unfold wienerTerm; positivity) hle hu.1
  exact ⟨hs, (hs.tsum_le_tsum hle hu.1).trans hu.2⟩

theorem IsWienerBounded.mono_bound {ρ R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) {u : ModeSeq}
    (hu : IsWienerBounded ρ R₁ u) : IsWienerBounded ρ R₂ u := ⟨hu.1, hu.2.trans hR⟩

theorem IsWienerBounded.norm_le {ρ R : ℝ} {u : ModeSeq}
    (hu : IsWienerBounded ρ R u) (k : ℤ) : ‖u k‖ ≤ R * Real.exp (-ρ * |(k : ℝ)|) := by
  have h1 := (hu.1.le_tsum k fun _ _ ↦ by unfold wienerTerm; positivity).trans hu.2
  calc
    ‖u k‖ = (Real.exp (ρ * |(k : ℝ)|) * ‖u k‖) * Real.exp (-ρ * |(k : ℝ)|) := by
      rw [mul_comm _ ‖u k‖, mul_assoc, ← Real.exp_add]; simp
    _ ≤ R * Real.exp (-ρ * |(k : ℝ)|) := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)

theorem IsWienerBounded.add {ρ R₁ R₂ : ℝ} {u v : ModeSeq}
    (hu : IsWienerBounded ρ R₁ u) (hv : IsWienerBounded ρ R₂ v) :
    IsWienerBounded ρ (R₁ + R₂) (u + v) := by
  have hle : ∀ k : ℤ, wienerTerm ρ (u + v) k ≤ wienerTerm ρ u k + wienerTerm ρ v k := fun k ↦ by
    simp only [wienerTerm, Pi.add_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_nonneg _)
  have hs := Summable.of_nonneg_of_le (fun _ ↦ by unfold wienerTerm; positivity)
    hle (hu.1.add hv.1)
  exact ⟨hs, (hs.tsum_le_tsum hle (hu.1.add hv.1)).trans
    ((hu.1.tsum_add hv.1).trans_le (add_le_add hu.2 hv.2))⟩

private lemma isWienerBounded_neg {ρ R : ℝ} {u : ModeSeq}
    (hu : IsWienerBounded ρ R u) : IsWienerBounded ρ R (-u) := by
  have heq : wienerTerm ρ (-u) = wienerTerm ρ u := by ext k; simp [wienerTerm]
  exact ⟨heq ▸ hu.1, by simpa [wienerNorm, heq] using hu.2⟩

/-- Quadratic Burgers mode convolution `-(i k / 2) ∑' m, (u m)_0 (v (k - m))_0` placed in the
`0`-th component. -/
@[expose] def quadMode (u v : ModeSeq) (k : ℤ) : ModeVec :=
  e0Vec (-(Complex.I * (k : ℂ) / 2) * ∑' m : ℤ, (u m).ofLp 0 * (v (k - m)).ofLp 0)

theorem quadMode_def (u v : ModeSeq) (k : ℤ) :
    quadMode u v k =
      e0Vec (-(Complex.I * (k : ℂ) / 2) * ∑' m : ℤ, (u m).ofLp 0 * (v (k - m)).ofLp 0) := rfl

@[simp]
theorem quadMode_ofLp_zero (u v : ModeSeq) (k : ℤ) :
    (quadMode u v k).ofLp 0 =
      -(Complex.I * (k : ℂ) / 2) * ∑' m : ℤ, (u m).ofLp 0 * (v (k - m)).ofLp 0 := by
  simp [quadMode]

@[simp]
theorem quadMode_ofLp_ne_zero (u v : ModeSeq) (k : ℤ) {j : Fin 5} (hj : j ≠ 0) :
    (quadMode u v k).ofLp j = 0 := by
  simp [quadMode, hj]

@[simp]
theorem quadMode_zero_left (v : ModeSeq) (k : ℤ) : quadMode 0 v k = 0 := by
  ext j; by_cases hj : j = 0 <;> simp [hj]

@[simp]
theorem quadMode_zero_right (u : ModeSeq) (k : ℤ) : quadMode u 0 k = 0 := by
  ext j; by_cases hj : j = 0 <;> simp [hj]

theorem quadMode_congr_zero {u₁ u₂ v₁ v₂ : ModeSeq}
    (hu : ∀ k : ℤ, (u₁ k).ofLp 0 = (u₂ k).ofLp 0)
    (hv : ∀ k : ℤ, (v₁ k).ofLp 0 = (v₂ k).ofLp 0) (k : ℤ) :
    quadMode u₁ v₁ k = quadMode u₂ v₂ k := by
  ext j; by_cases hj : j = 0
  · subst hj; simp [quadMode_ofLp_zero, hu, hv]
  · simp [hj]

private lemma summable_conv_of_wiener {ρ : ℝ} (hρ : 0 ≤ ρ) {R₁ R₂ : ℝ} {u v : ModeSeq}
    (hu : IsWienerBounded ρ R₁ u) (hv : IsWienerBounded ρ R₂ v) (k : ℤ) :
    Summable fun m : ℤ ↦ ‖(u m).ofLp 0 * (v (k - m)).ofLp 0‖ := by
  have h0u := hu.mono_rho hρ
  have h0v := hv.mono_rho hρ
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
    (h0u.1.mul_right (max R₂ 0))
  rw [norm_mul]
  have hm1 : ‖(u m).ofLp 0‖ ≤ wienerTerm 0 u m := by simpa [wienerTerm] using norm_ofLp_le (u m) 0
  have hm2 : ‖(v (k - m)).ofLp 0‖ ≤ max R₂ 0 := by
    refine (norm_ofLp_le _ 0).trans ?_
    have hle : ‖v (k - m)‖ ≤ R₂ := by simpa using h0v.norm_le (k - m)
    exact hle.trans (le_max_left _ _)
  exact mul_le_mul hm1 hm2 (norm_nonneg _) (by unfold wienerTerm; positivity)

theorem quadMode_add_left {ρ : ℝ} (hρ : 0 ≤ ρ) {R₁ R₂ R₃ : ℝ} {u₁ u₂ v : ModeSeq}
    (hu₁ : IsWienerBounded ρ R₁ u₁) (hu₂ : IsWienerBounded ρ R₂ u₂)
    (hv : IsWienerBounded ρ R₃ v) (k : ℤ) :
    quadMode (u₁ + u₂) v k = quadMode u₁ v k + quadMode u₂ v k := by
  have hs₁ := (summable_conv_of_wiener hρ hu₁ hv k).of_norm
  have hs₂ := (summable_conv_of_wiener hρ hu₂ hv k).of_norm
  ext j; by_cases hj : j = 0
  · subst hj; simp only [PiLp.add_apply, quadMode_ofLp_zero]
    have hc : (fun m : ℤ ↦ ((u₁ + u₂) m).ofLp 0 * (v (k - m)).ofLp 0) =
        fun m : ℤ ↦ (u₁ m).ofLp 0 * (v (k - m)).ofLp 0 + (u₂ m).ofLp 0 * (v (k - m)).ofLp 0 := by
      ext m; simp [add_mul]
    rw [hc, hs₁.tsum_add hs₂, mul_add]
  · simp [hj]

theorem quadMode_add_right {ρ : ℝ} (hρ : 0 ≤ ρ) {R₁ R₂ R₃ : ℝ} {u v₁ v₂ : ModeSeq}
    (hu : IsWienerBounded ρ R₁ u) (hv₁ : IsWienerBounded ρ R₂ v₁)
    (hv₂ : IsWienerBounded ρ R₃ v₂) (k : ℤ) :
    quadMode u (v₁ + v₂) k = quadMode u v₁ k + quadMode u v₂ k := by
  have hs₁ := (summable_conv_of_wiener hρ hu hv₁ k).of_norm
  have hs₂ := (summable_conv_of_wiener hρ hu hv₂ k).of_norm
  ext j; by_cases hj : j = 0
  · subst hj; simp only [PiLp.add_apply, quadMode_ofLp_zero]
    have hc : (fun m : ℤ ↦ (u m).ofLp 0 * ((v₁ + v₂) (k - m)).ofLp 0) =
        fun m : ℤ ↦ (u m).ofLp 0 * (v₁ (k - m)).ofLp 0 + (u m).ofLp 0 * (v₂ (k - m)).ofLp 0 := by
      ext m; simp [mul_add]
    rw [hc, hs₁.tsum_add hs₂, mul_add]
  · simp [hj]

private lemma quadMode_neg_left (u v : ModeSeq) (k : ℤ) : quadMode (-u) v k = -quadMode u v k := by
  ext j; by_cases hj : j = 0
  · subst hj; simp only [PiLp.neg_apply, quadMode_ofLp_zero]
    have h : (fun m : ℤ ↦ ((-u) m).ofLp 0 * (v (k - m)).ofLp 0) =
        fun m : ℤ ↦ -((u m).ofLp 0 * (v (k - m)).ofLp 0) := by ext m; simp
    rw [h, tsum_neg]; ring
  · simp [hj]

private lemma quadMode_neg_right (u v : ModeSeq) (k : ℤ) : quadMode u (-v) k = -quadMode u v k := by
  ext j; by_cases hj : j = 0
  · subst hj; simp only [PiLp.neg_apply, quadMode_ofLp_zero]
    have h : (fun m : ℤ ↦ (u m).ofLp 0 * ((-v) (k - m)).ofLp 0) =
        fun m : ℤ ↦ -((u m).ofLp 0 * (v (k - m)).ofLp 0) := by ext m; simp
    rw [h, tsum_neg]; ring
  · simp [hj]

theorem quadMode_sub_left {ρ : ℝ} (hρ : 0 ≤ ρ) {R₁ R₂ R₃ : ℝ} {u₁ u₂ v : ModeSeq}
    (hu₁ : IsWienerBounded ρ R₁ u₁) (hu₂ : IsWienerBounded ρ R₂ u₂)
    (hv : IsWienerBounded ρ R₃ v) (k : ℤ) :
    quadMode (u₁ - u₂) v k = quadMode u₁ v k - quadMode u₂ v k := by
  rw [sub_eq_add_neg, quadMode_add_left hρ hu₁ (isWienerBounded_neg hu₂) hv, quadMode_neg_left,
    ← sub_eq_add_neg]

theorem quadMode_sub_right {ρ : ℝ} (hρ : 0 ≤ ρ) {R₁ R₂ R₃ : ℝ} {u v₁ v₂ : ModeSeq}
    (hu : IsWienerBounded ρ R₁ u) (hv₁ : IsWienerBounded ρ R₂ v₁)
    (hv₂ : IsWienerBounded ρ R₃ v₂) (k : ℤ) :
    quadMode u (v₁ - v₂) k = quadMode u v₁ k - quadMode u v₂ k := by
  rw [sub_eq_add_neg, quadMode_add_right hρ hu hv₁ (isWienerBounded_neg hv₂), quadMode_neg_right,
    ← sub_eq_add_neg]

/-- Cauchy–Kovalevskaya Wiener-norm estimate for the quadratic Burgers convolution `quadMode`. -/
theorem isWienerBounded_quadMode {ρ ρ' R₁ R₂ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < ρ')
    (hR₂ : 0 ≤ R₂) {u v : ModeSeq}
    (hu : IsWienerBounded ρ' R₁ u) (hv : IsWienerBounded ρ' R₂ v) :
    IsWienerBounded ρ (R₁ * R₂ / (ρ' - ρ)) (quadMode u v) := by
  have hρ'0 : 0 ≤ ρ' := hρ0.trans hρ.le
  have hδ : 0 < ρ' - ρ := sub_pos.mpr hρ
  let convTerm : ℤ → ℝ := fun k ↦ Real.exp (ρ' * |(k : ℝ)|) * ∑' m : ℤ, ‖u m‖ * ‖v (k - m)‖
  have hconv_sum : ∀ k : ℤ, Summable fun m : ℤ ↦ ‖u m‖ * ‖v (k - m)‖ := fun k ↦ by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      ((hu.mono_rho hρ'0).1.mul_right R₂)
    have hm2 : ‖v (k - m)‖ ≤ R₂ := by simpa using (hv.mono_rho hρ'0).norm_le (k - m)
    simpa [wienerTerm] using mul_le_mul_of_nonneg_left hm2 (norm_nonneg (u m))
  have hs_inner : ∀ k : ℤ,
      Summable fun m : ℤ ↦ wienerTerm ρ' u m * wienerTerm ρ' v (k - m) := fun k ↦ by
    refine Summable.of_nonneg_of_le (fun _ ↦ by unfold wienerTerm; positivity) (fun m ↦ ?_)
      (hu.1.mul_right R₂)
    exact mul_le_mul_of_nonneg_left
      ((hv.1.le_tsum (k - m) fun _ _ ↦ by unfold wienerTerm; positivity).trans hv.2)
      (by unfold wienerTerm; positivity)
  have hterm_le : ∀ k : ℤ, wienerTerm ρ (quadMode u v) k ≤ convTerm k / (ρ' - ρ) := fun k ↦ by
    have hnorm : ‖quadMode u v k‖ ≤ |(k : ℝ)| * ∑' m : ℤ, ‖u m‖ * ‖v (k - m)‖ := by
      rw [quadMode, norm_e0Vec, norm_mul, norm_neg, norm_div, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_intCast, RCLike.norm_ofNat]
      have hs0 := summable_conv_of_wiener hρ'0 hu hv k
      refine mul_le_mul (half_le_self (abs_nonneg _)) ((norm_tsum_le_tsum_norm hs0).trans ?_)
        (norm_nonneg _) (abs_nonneg _)
      exact hs0.tsum_le_tsum (fun m ↦ by
        rw [norm_mul]
        exact mul_le_mul (norm_ofLp_le _ _) (norm_ofLp_le _ _) (norm_nonneg _) (norm_nonneg _))
        (hconv_sum k)
    calc
      wienerTerm ρ (quadMode u v) k
        ≤ (|(k : ℝ)| * Real.exp (ρ * |(k : ℝ)|)) * ∑' m : ℤ, ‖u m‖ * ‖v (k - m)‖ := by
          simpa [wienerTerm, mul_assoc, mul_left_comm, mul_comm] using
            mul_le_mul_of_nonneg_left hnorm (Real.exp_nonneg _)
      _ ≤ (Real.exp (ρ' * |(k : ℝ)|) / (ρ' - ρ)) * ∑' m : ℤ, ‖u m‖ * ‖v (k - m)‖ :=
          mul_le_mul_of_nonneg_right (abs_mul_exp_le hρ _) (tsum_nonneg fun _ ↦ by positivity)
      _ = convTerm k / (ρ' - ρ) := by simp [convTerm, div_mul_eq_mul_div]
  have hfin : ∀ F : Finset ℤ, ∑ k ∈ F, wienerTerm ρ (quadMode u v) k ≤ R₁ * R₂ / (ρ' - ρ) := by
    intro F
    have hF : ∀ k : ℤ, convTerm k ≤
        ∑' m : ℤ, wienerTerm ρ' u m * wienerTerm ρ' v (k - m) := fun k ↦ by
      dsimp only [convTerm]; rw [← tsum_mul_left]
      refine ((hconv_sum k).mul_left _).tsum_le_tsum (fun m ↦ ?_) (hs_inner k)
      have hk_le : Real.exp (ρ' * |(k : ℝ)|) ≤
          Real.exp (ρ' * |(m : ℝ)|) * Real.exp (ρ' * |((k - m : ℤ) : ℝ)|) := by
        rw [← Real.exp_add, ← mul_add]
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hρ'0)
        have hk_eq : (k : ℝ) = (m : ℝ) + ((k - m : ℤ) : ℝ) := by push_cast; ring
        exact hk_eq ▸ abs_add_le _ _
      simpa [wienerTerm, mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_right hk_le (mul_nonneg (norm_nonneg (u m)) (norm_nonneg (v (k - m))))
    have h3 : ∀ m : ℤ, ∑ k ∈ F, wienerTerm ρ' v (k - m) ≤ R₂ := fun m ↦ by
      have hmap : ∑ k ∈ F, wienerTerm ρ' v (k - m) =
          ∑ l ∈ F.map (Equiv.subRight m).toEmbedding, wienerTerm ρ' v l := by
        rw [Finset.sum_map]; rfl
      exact hmap ▸ (hv.1.sum_le_tsum _ fun _ _ ↦ by unfold wienerTerm; positivity).trans hv.2
    have hconv_F : ∑ k ∈ F, convTerm k ≤ R₁ * R₂ := by
      calc
        ∑ k ∈ F, convTerm k
          ≤ ∑ k ∈ F, ∑' m : ℤ, wienerTerm ρ' u m * wienerTerm ρ' v (k - m) :=
            Finset.sum_le_sum fun k _ ↦ hF k
        _ = ∑' m : ℤ, (wienerTerm ρ' u m * ∑ k ∈ F, wienerTerm ρ' v (k - m)) := by
            rw [← Summable.tsum_finsetSum fun k _ ↦ hs_inner k]
            exact tsum_congr fun m ↦ (Finset.mul_sum _ _ _).symm
        _ ≤ ∑' m : ℤ, wienerTerm ρ' u m * R₂ :=
            (Summable.of_nonneg_of_le
              (fun _ ↦ mul_nonneg (by unfold wienerTerm; positivity)
                (Finset.sum_nonneg fun _ _ ↦ by unfold wienerTerm; positivity))
              (fun m ↦ mul_le_mul_of_nonneg_left (h3 m) (by unfold wienerTerm; positivity))
              (hu.1.mul_right R₂)).tsum_le_tsum
              (fun m ↦ mul_le_mul_of_nonneg_left (h3 m) (by unfold wienerTerm; positivity))
              (hu.1.mul_right R₂)
        _ ≤ R₁ * R₂ := tsum_mul_right.trans_le (mul_le_mul_of_nonneg_right hu.2 hR₂)
    exact (Finset.sum_le_sum fun k _ ↦ hterm_le k).trans
      ((Finset.sum_div _ _ _).symm.trans_le (div_le_div_of_nonneg_right hconv_F hδ.le))
  have hs := summable_of_sum_le (fun _ ↦ by unfold wienerTerm; positivity) hfin
  exact ⟨hs, hs.tsum_le_of_sum_le hfin⟩

theorem isConjSymm_quadMode {u v : ModeSeq} (hu : IsConjSymm u) (hv : IsConjSymm v) :
    IsConjSymm (quadMode u v) := by
  intro k; ext j; by_cases hj : j = 0
  · subst hj
    simp only [vecConj_ofLp, quadMode_ofLp_zero, star_mul', star_neg, star_div₀, Complex.star_def,
      Complex.conj_I, map_intCast, map_ofNat, Int.cast_neg]
    rw [show -(-Complex.I * -(k : ℂ) / 2) = -(Complex.I * (k : ℂ) / 2) by ring]
    congr 1
    change Complex.conjCLE (∑' m : ℤ, (u m).ofLp 0 * (v (-k - m)).ofLp 0) = _
    rw [Complex.conjCLE.map_tsum, ← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    simp only [Equiv.neg_apply, Complex.conjCLE_apply, map_mul, ← Complex.star_def]
    have hum : star ((u (-m)).ofLp 0) = (u m).ofLp 0 := by
      simpa using congrArg (fun w ↦ w.ofLp 0) (hu m)
    have hvm : star ((v (-k - (-m))).ofLp 0) = (v (k - m)).ofLp 0 := by
      rw [show -k - (-m) = -(k - m) by ring]
      simpa using congrArg (fun w ↦ w.ofLp 0) (hv (k - m))
    rw [hum, hvm]
  · simp [hj]

/-! ### Skew-Hermitian linear symbol and unitary propagator -/

/-- Rescaled $5 \times 5$ skew-Hermitian linear relaxation symbol matrix $L_\tau(k)$ at mode
frequency `k : ℤ`. -/
@[expose] def kawaharaRescaledMat (τ : ℝ) (k : ℤ) : Matrix (Fin 5) (Fin 5) ℂ :=
  let σ : ℂ := ((Real.sqrt τ)⁻¹ : ℝ)
  let ik : ℂ := Complex.I * (k : ℂ)
  Matrix.of fun i j : Fin 5 ↦
    match i.val, j.val with
    | 0, 4 => ik * σ
    | 1, 1 => ik * σ ^ 2 | 1, 3 => -(ik * σ ^ 2) | 1, 4 => σ ^ 2
    | 2, 2 => ik * σ ^ 2 | 2, 3 => -(σ ^ 2)
    | 3, 1 => -(ik * σ ^ 2) | 3, 2 => σ ^ 2
    | 4, 0 => ik * σ | 4, 1 => -(σ ^ 2)
    | _, _ => 0

theorem kawaharaRescaledMat_def (τ : ℝ) (k : ℤ) :
    kawaharaRescaledMat τ k =
      let σ : ℂ := ((Real.sqrt τ)⁻¹ : ℝ)
      let ik : ℂ := Complex.I * (k : ℂ)
      Matrix.of fun i j : Fin 5 ↦
        match i.val, j.val with
        | 0, 4 => ik * σ
        | 1, 1 => ik * σ ^ 2 | 1, 3 => -(ik * σ ^ 2) | 1, 4 => σ ^ 2
        | 2, 2 => ik * σ ^ 2 | 2, 3 => -(σ ^ 2)
        | 3, 1 => -(ik * σ ^ 2) | 3, 2 => σ ^ 2
        | 4, 0 => ik * σ | 4, 1 => -(σ ^ 2)
        | _, _ => 0 := rfl

private lemma conjTranspose_kawaharaRescaledMat (τ : ℝ) (k : ℤ) :
    (kawaharaRescaledMat τ k).conjTranspose = -kawaharaRescaledMat τ k := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [kawaharaRescaledMat, Matrix.conjTranspose_apply]

private lemma map_star_kawaharaRescaledMat (τ : ℝ) (k : ℤ) :
    (kawaharaRescaledMat τ (-k)).map star = kawaharaRescaledMat τ k := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [kawaharaRescaledMat, Matrix.map_apply]

/-- Bounded linear operator on `ModeVec` induced by `kawaharaRescaledMat τ k`. -/
@[expose] def linOp (τ : ℝ) (k : ℤ) : ModeVec →L[ℂ] ModeVec :=
  (Matrix.toEuclideanLin (kawaharaRescaledMat τ k)).toContinuousLinearMap

theorem linOp_def (τ : ℝ) (k : ℤ) :
    linOp τ k = (Matrix.toEuclideanLin (kawaharaRescaledMat τ k)).toContinuousLinearMap := rfl

theorem linOp_ofLp (τ : ℝ) (k : ℤ) (v : ModeVec) (i : Fin 5) :
    (linOp τ k v).ofLp i = ∑ j : Fin 5, kawaharaRescaledMat τ k i j * v.ofLp j := by
  simp [linOp, Matrix.mulVec, dotProduct]

theorem kawaharaRescaledMat_entry_norm_le {τ : ℝ} (hτ : 0 < τ) (k : ℤ) (i j : Fin 5) :
    ‖kawaharaRescaledMat τ k i j‖ ≤
      max (Real.sqrt τ)⁻¹ ((Real.sqrt τ)⁻¹ ^ 2) * (|(k : ℝ)| + 1) := by
  let σ : ℝ := (Real.sqrt τ)⁻¹
  have hσ : 0 < σ := inv_pos.mpr (Real.sqrt_pos.mpr hτ)
  have hσ_abs : |(Real.sqrt τ)⁻¹| = σ := abs_of_pos hσ
  fin_cases i <;> fin_cases j <;>
    simp only [kawaharaRescaledMat, Matrix.of_apply,
      norm_zero, norm_neg, norm_mul, norm_pow, Complex.norm_I, one_mul,
      Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs, hσ_abs]
  all_goals
    first
    | positivity
    | nlinarith [le_max_left σ (σ ^ 2), le_max_right σ (σ ^ 2), abs_nonneg (k : ℝ)]

@[simp]
theorem linOp_ofLp_zero (τ : ℝ) (k : ℤ) (v : ModeVec) :
    (linOp τ k v).ofLp 0 =
      Complex.I * (k : ℂ) * (((Real.sqrt τ)⁻¹ : ℝ) : ℂ) * v.ofLp 4 := by
  rw [linOp_ofLp, Fin.sum_univ_five]
  simp [kawaharaRescaledMat]

@[simp]
theorem linOp_ofLp_one (τ : ℝ) (k : ℤ) (v : ModeVec) :
    (linOp τ k v).ofLp 1 =
      Complex.I * (k : ℂ) * (((Real.sqrt τ)⁻¹ : ℝ) : ℂ) ^ 2 * v.ofLp 1 -
        Complex.I * (k : ℂ) * (((Real.sqrt τ)⁻¹ : ℝ) : ℂ) ^ 2 * v.ofLp 3 +
        (((Real.sqrt τ)⁻¹ : ℝ) : ℂ) ^ 2 * v.ofLp 4 := by
  rw [linOp_ofLp, Fin.sum_univ_five]
  simp [kawaharaRescaledMat]; ring

@[simp]
theorem linOp_ofLp_two (τ : ℝ) (k : ℤ) (v : ModeVec) :
    (linOp τ k v).ofLp 2 =
      Complex.I * (k : ℂ) * (((Real.sqrt τ)⁻¹ : ℝ) : ℂ) ^ 2 * v.ofLp 2 -
        (((Real.sqrt τ)⁻¹ : ℝ) : ℂ) ^ 2 * v.ofLp 3 := by
  rw [linOp_ofLp, Fin.sum_univ_five]
  simp [kawaharaRescaledMat]; ring

@[simp]
theorem linOp_ofLp_three (τ : ℝ) (k : ℤ) (v : ModeVec) :
    (linOp τ k v).ofLp 3 =
      -(Complex.I * (k : ℂ) * (((Real.sqrt τ)⁻¹ : ℝ) : ℂ) ^ 2) * v.ofLp 1 +
        (((Real.sqrt τ)⁻¹ : ℝ) : ℂ) ^ 2 * v.ofLp 2 := by
  rw [linOp_ofLp, Fin.sum_univ_five]
  simp [kawaharaRescaledMat]

@[simp]
theorem linOp_ofLp_four (τ : ℝ) (k : ℤ) (v : ModeVec) :
    (linOp τ k v).ofLp 4 =
      Complex.I * (k : ℂ) * (((Real.sqrt τ)⁻¹ : ℝ) : ℂ) * v.ofLp 0 -
        (((Real.sqrt τ)⁻¹ : ℝ) : ℂ) ^ 2 * v.ofLp 1 := by
  rw [linOp_ofLp, Fin.sum_univ_five]
  simp [kawaharaRescaledMat]; ring

theorem vecConj_linOp (τ : ℝ) (k : ℤ) (v : ModeVec) :
    vecConj (linOp τ (-k) v) = linOp τ k (vecConj v) := by
  ext i
  have hentry : ∀ j : Fin 5,
      star (kawaharaRescaledMat τ (-k) i j) = kawaharaRescaledMat τ k i j := fun j ↦ by
    simpa [Matrix.map_apply] using
      congrArg (fun M ↦ M i j) (map_star_kawaharaRescaledMat τ k)
  simp only [vecConj_ofLp, linOp_ofLp, star_sum, star_mul', hentry]

private lemma linOp_mem_skewAdjoint (τ : ℝ) (k : ℤ) :
    linOp τ k ∈ skewAdjoint (ModeVec →L[ℂ] ModeVec) := by
  rw [skewAdjoint.mem_iff, ContinuousLinearMap.star_eq_adjoint]
  apply ContinuousLinearMap.coe_inj.mp
  change (Matrix.toEuclideanLin (kawaharaRescaledMat τ k)).adjoint =
    -(Matrix.toEuclideanLin (kawaharaRescaledMat τ k))
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_kawaharaRescaledMat, map_neg]

/-- Unitary exponential propagator `exp (t • linOp τ k)` on `ModeVec`. -/
@[expose] def propOp (τ t : ℝ) (k : ℤ) : ModeVec →L[ℂ] ModeVec :=
  NormedSpace.exp (t • linOp τ k)

theorem propOp_def (τ t : ℝ) (k : ℤ) :
    propOp τ t k = NormedSpace.exp (t • linOp τ k) := rfl

private lemma propOp_mem_unitary (τ t : ℝ) (k : ℤ) :
    propOp τ t k ∈ unitary (ModeVec →L[ℂ] ModeVec) := by
  let +nondep : NormedAlgebra ℚ (ModeVec →L[ℂ] ModeVec) :=
    NormedAlgebra.restrictScalars ℚ ℝ (ModeVec →L[ℂ] ModeVec)
  have hsk : (t • linOp τ k) ∈ skewAdjoint (ModeVec →L[ℂ] ModeVec) := by
    rw [skewAdjoint.mem_iff]
    change star ((t : ℂ) • linOp τ k) = -((t : ℂ) • linOp τ k)
    rw [star_smul, Complex.star_def, Complex.conj_ofReal,
      skewAdjoint.mem_iff.mp (linOp_mem_skewAdjoint τ k), smul_neg]
  exact NormedSpace.exp_mem_unitary_of_mem_skewAdjoint hsk

@[simp]
theorem norm_propOp_apply (τ t : ℝ) (k : ℤ) (v : ModeVec) :
    ‖propOp τ t k v‖ = ‖v‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary (propOp_mem_unitary τ t k) v

@[simp]
theorem propOp_zero (τ : ℝ) (k : ℤ) : propOp τ 0 k = 1 := by
  change NormedSpace.exp ((0 : ℝ) • linOp τ k) = 1
  rw [zero_smul, NormedSpace.exp_zero]

private lemma propOp_add (τ t s : ℝ) (k : ℤ) :
    propOp τ (t + s) k = propOp τ t k * propOp τ s k := by
  let +nondep : NormedAlgebra ℚ (ModeVec →L[ℂ] ModeVec) :=
    NormedAlgebra.restrictScalars ℚ ℝ (ModeVec →L[ℂ] ModeVec)
  change NormedSpace.exp ((t + s : ℝ) • linOp τ k) =
    NormedSpace.exp (t • linOp τ k) * NormedSpace.exp (s • linOp τ k)
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute
    (((Commute.refl (linOp τ k)).smul_left (t : ℂ)).smul_right (s : ℂ))

private lemma propOp_sub_apply (τ t s : ℝ) (k : ℤ) (v : ModeVec) :
    propOp τ (t - s) k v = propOp τ t k (propOp τ (-s) k v) := by
  rw [sub_eq_add_neg, propOp_add]; rfl

private lemma propOp_cancel (τ t : ℝ) (k : ℤ) (v : ModeVec) :
    propOp τ t k (propOp τ (-t) k v) = v := by
  simpa [propOp_zero] using
    (congrArg (fun T : ModeVec →L[ℂ] ModeVec ↦ T v) (propOp_add τ t (-t) k)).symm

private lemma hasDerivAt_propOp_restrictScalars (τ t : ℝ) (k : ℤ) :
    HasDerivAt (fun s : ℝ ↦ (propOp τ s k).restrictScalars ℝ)
      ((linOp τ k * propOp τ t k).restrictScalars ℝ) t := by
  let L : (ModeVec →L[ℂ] ModeVec) →L[ℝ] (ModeVec →L[ℝ] ModeVec) :=
    (ContinuousLinearMap.restrictScalarsIsometry ℂ ModeVec ModeVec ℝ ℝ).toContinuousLinearMap
  have hd := L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' (linOp τ k) t)
  simpa [propOp, L, Function.comp_def] using hd

private lemma linOp_comm_propOp (τ t : ℝ) (k : ℤ) (v : ModeVec) :
    linOp τ k (propOp τ t k v) = propOp τ t k (linOp τ k v) :=
  congrArg (fun T : ModeVec →L[ℂ] ModeVec ↦ T v)
    ((hasDerivAt_exp_smul_const' (linOp τ k) t).unique (hasDerivAt_exp_smul_const (linOp τ k) t))

theorem hasDerivAt_propOp_apply (τ t : ℝ) (k : ℤ) (v : ModeVec) :
    HasDerivAt (fun s : ℝ ↦ propOp τ s k v) (linOp τ k (propOp τ t k v)) t := by
  simpa using (hasDerivAt_propOp_restrictScalars τ t k).clm_apply (hasDerivAt_const t v)

theorem continuous_propOp_pair (τ : ℝ) (k : ℤ) :
    Continuous fun p : ℝ × ModeVec ↦ propOp τ p.1 k p.2 :=
  isBoundedBilinearMap_apply.continuous.comp
    ((Differentiable.continuous fun t ↦
      (hasDerivAt_propOp_restrictScalars τ t k).differentiableAt).prodMap continuous_id)

theorem vecConj_propOp_apply (τ t : ℝ) (k : ℤ) (v : ModeVec) :
    vecConj (propOp τ t (-k) v) = propOp τ t k (vecConj v) := by
  let y : ℝ → ModeVec := fun s ↦ vecConj (propOp τ s (-k) v) - propOp τ s k (vecConj v)
  have hy_deriv : ∀ s : ℝ, HasDerivAt y (linOp τ k (y s)) s := fun s ↦ by
    have h1 := vecConjLIE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_propOp_apply τ s (-k) v)
    change HasDerivAt (fun r ↦ vecConj (propOp τ r (-k) v))
      (vecConj (linOp τ (-k) (propOp τ s (-k) v))) s at h1
    rw [vecConj_linOp] at h1
    have hsub := h1.sub (hasDerivAt_propOp_apply τ s k (vecConj v))
    exact hsub.congr_deriv (map_sub (linOp τ k) _ _).symm
  let z : ℝ → ModeVec := fun s ↦ propOp τ (-s) k (y s)
  have hz_deriv : ∀ s : ℝ, HasDerivAt z 0 s := fun s ↦ by
    have hneg : HasDerivAt (fun r : ℝ ↦ (propOp τ (-r) k).restrictScalars ℝ)
        (-((linOp τ k * propOp τ (-s) k).restrictScalars ℝ)) s := by
      have h1 : HasDerivAt (fun r : ℝ ↦ (propOp τ r k).restrictScalars ℝ)
          ((linOp τ k * propOp τ (-s) k).restrictScalars ℝ) (-s) :=
        hasDerivAt_propOp_restrictScalars τ (-s) k
      have h2 := h1.scomp s (hasDerivAt_neg s)
      simpa [Function.comp_def] using h2
    have hclm := hneg.clm_apply (hy_deriv s)
    change HasDerivAt z
      (-(linOp τ k (propOp τ (-s) k (y s))) + propOp τ (-s) k (linOp τ k (y s))) s at hclm
    rwa [linOp_comm_propOp, neg_add_cancel] at hclm
  have hz_const := is_const_of_deriv_eq_zero (fun s ↦ (hz_deriv s).differentiableAt)
    (fun s ↦ (hz_deriv s).deriv) t 0
  have hz0 : z 0 = 0 := by simp [z, y]
  exact sub_eq_zero.mp <| (propOp_cancel τ t k (y t)).symm.trans <| by
    change propOp τ t k (z t) = 0; rw [hz_const, hz0, map_zero]

private lemma duhamel_eq_propOp_integral (τ t : ℝ) (k : ℤ) {g : ℝ → ModeVec}
    (hg : ContinuousOn g (Set.uIcc 0 t)) :
    (∫ s in (0 : ℝ)..t, propOp τ (t - s) k (g s)) =
      propOp τ t k (∫ s in (0 : ℝ)..t, propOp τ (-s) k (g s)) := by
  have hint : IntervalIntegrable (fun s ↦ propOp τ (-s) k (g s)) MeasureTheory.volume 0 t :=
    ((continuous_propOp_pair τ k).comp_continuousOn
      (continuousOn_id.neg.prodMk hg)).intervalIntegrable
  simpa [propOp_sub_apply] using ((propOp τ t k).restrictScalars ℝ).intervalIntegral_comp_comm hint

/-- Duhamel time-derivative identity for the unitary propagator `propOp`. -/
theorem hasDerivAt_duhamel (τ : ℝ) (k : ℤ) {I : Set ℝ} (hI : IsOpen I)
    {g : ℝ → ModeVec} (hg : ContinuousOn g I)
    (hsub : ∀ t ∈ I, Set.uIcc 0 t ⊆ I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, propOp τ (r - s) k (g s))
      (linOp τ k (∫ s in (0 : ℝ)..t, propOp τ (t - s) k (g s)) + g t) t := by
  let h : ℝ → ModeVec := fun s ↦ propOp τ (-s) k (g s)
  have hh_cont : ContinuousOn h I :=
    (continuous_propOp_pair τ k).comp_continuousOn (continuousOn_id.neg.prodMk hg)
  have hftc : HasDerivAt (fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, h s) (h t) t :=
    intervalIntegral.integral_hasDerivAt_right (hh_cont.mono (hsub t ht)).intervalIntegrable
      (ContinuousOn.stronglyMeasurableAtFilter hI hh_cont t ht)
      (hh_cont.continuousAt (hI.mem_nhds ht))
  have hprod := (hasDerivAt_propOp_restrictScalars τ t k).clm_apply hftc
  have htarget : ((linOp τ k * propOp τ t k).restrictScalars ℝ) (∫ s in (0 : ℝ)..t, h s) +
      ((propOp τ t k).restrictScalars ℝ) (h t) =
      linOp τ k (∫ s in (0 : ℝ)..t, propOp τ (t - s) k (g s)) + g t := by
    change linOp τ k (propOp τ t k (∫ s in (0 : ℝ)..t, h s)) + propOp τ t k (h t) = _
    rw [← duhamel_eq_propOp_integral τ t k (hg.mono (hsub t ht)), propOp_cancel]
  rw [htarget] at hprod
  refine hprod.congr_of_eventuallyEq ?_
  filter_upwards [hI.mem_nhds ht] with r hr
  exact duhamel_eq_propOp_integral τ r k (hg.mono (hsub r hr))

theorem vecConj_duhamel (τ t : ℝ) (k : ℤ) {g : ℝ → ModeSeq}
    (hg_conj : ∀ s : ℝ, IsConjSymm (g s)) :
    vecConj (∫ s in (0 : ℝ)..t, propOp τ (t - s) (-k) (g s (-k))) =
      ∫ s in (0 : ℝ)..t, propOp τ (t - s) k (g s k) := by
  have hcomm :
      vecConjLIE.toLinearIsometry (∫ s in (0 : ℝ)..t, propOp τ (t - s) (-k) (g s (-k))) =
        ∫ s in (0 : ℝ)..t, vecConjLIE.toLinearIsometry (propOp τ (t - s) (-k) (g s (-k))) :=
    (vecConjLIE.toLinearIsometry.intervalIntegral_comp_comm
      (f := fun s ↦ propOp τ (t - s) (-k) (g s (-k)))).symm
  refine hcomm.trans (intervalIntegral.integral_congr fun s _ ↦ ?_)
  change vecConj (propOp τ (t - s) (-k) (g s (-k))) = _
  rw [vecConj_propOp_apply, hg_conj s k]

end Papers.arxiv_2508_04112.AnalyticPDE
