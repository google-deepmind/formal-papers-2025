module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert C. Helling, "Bohmian Mechanics fails
   to compute multi-time correlations", arXiv:2502.14449 (v2), https://arxiv.org/abs/2502.14449v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Particle in a Box System (`arXiv:2502.14449v2`)

Section 3 (`GHZbohm.tex`, L326–336) one-dimensional particle-in-a-box quantum system on
`[-π/2, π/2]` with Dirichlet boundary conditions, eigenfunctions `g(x) = √(2/π) cos(x)` and
`e(x) = √(2/π) sin(2x)`, energies `dirichletEnergy`, and complete
orthonormal Dirichlet Hilbert basis `dirichletBoxBasis : HilbertBasis ℕ+ ℂ BoxHilbert`, proved
under standard Lean axioms.

## Main declarations

* `boxSet`, `boxMeasure`, `BoxHilbert`, `integral_boxMeasure_eq_intervalIntegral`,
  `inner_toLp_boxMeasure`, `inner_toLp_boxMeasure_ofReal`: spatial box domain and $L^2$ Hilbert
  space.
* `groundWavefun`, `excitedWavefun`, `dirichletWavefun`, `dirichletEnergy`,
  `second_deriv_dirichletWavefun`, `dirichletWavefun_pi_div_two`,
  `dirichletWavefun_neg_pi_div_two`: Dirichlet eigenfunctions, boundary conditions, and energy
  spectrum.
* `dirichletMode`, `groundState`, `excitedState`, `orthonormal_dirichletMode`,
  `dirichletBoxBasis`: orthonormal eigenmodes and completeness in `BoxHilbert`.

## Source correspondence

* `GHZbohm.tex` (`arXiv:2502.14449v2`, Section 3, L326–336, Fig. 1): `\label{wavefunctions}` and
  `E_g = 1`, `E_e = 4` (`m = 1/2`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_14449

open MeasureTheory
open scoped InnerProductSpace ENNReal lp

/-! ### Box domain, measure, and Hilbert space -/

/-- The spatial box interval `[-π/2, π/2]`. -/
def boxSet : Set ℝ := Set.Icc (-Real.pi / 2) (Real.pi / 2)

/-- Definitional expansion of `boxSet`. -/
theorem boxSet_def : boxSet = Set.Icc (-Real.pi / 2) (Real.pi / 2) := by rfl

/-- `boxSet` is Lebesgue measurable. -/
lemma measurableSet_boxSet : MeasurableSet boxSet := by
  rw [boxSet_def]; exact measurableSet_Icc

/-- Lebesgue measure restricted to `[-π/2, π/2]`. -/
def boxMeasure : Measure ℝ := volume.restrict boxSet

/-- Definitional expansion of `boxMeasure`. -/
theorem boxMeasure_def : boxMeasure = volume.restrict boxSet := by rfl

private lemma boxSet_volume_ne_top : volume boxSet ≠ ∞ := by
  rw [boxSet_def, Real.volume_Icc]; exact ENNReal.ofReal_ne_top

/-- `boxMeasure` is a finite measure on `ℝ`. -/
instance instIsFiniteMeasureBoxMeasure : IsFiniteMeasure boxMeasure :=
  isFiniteMeasure_restrict.mpr boxSet_volume_ne_top

/-- `boxMeasure` is σ-finite on `ℝ`. -/
instance instSigmaFiniteBoxMeasure : SigmaFinite boxMeasure := inferInstance

/-- The single-particle Hilbert space `L²([-π/2, π/2], ℂ)`. -/
abbrev BoxHilbert : Type := Lp ℂ 2 boxMeasure

/-- Bochner integrals against `boxMeasure` equal interval integrals over `[-π/2, π/2]`. -/
theorem integral_boxMeasure_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ x, f x ∂boxMeasure = ∫ x in (-Real.pi / 2)..(Real.pi / 2), f x := by
  rw [boxMeasure_def, boxSet_def, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]

/-- Inner product of two `MemLp` functions embedded in `BoxHilbert`. -/
theorem inner_toLp_boxMeasure {φ ψ : ℝ → ℂ} (hφ : MemLp φ 2 boxMeasure)
    (hψ : MemLp ψ 2 boxMeasure) :
    ⟪hφ.toLp φ, hψ.toLp ψ⟫_ℂ =
      ∫ x in Set.Icc (-Real.pi / 2) (Real.pi / 2), starRingEnd ℂ (φ x) * ψ x := by
  rw [L2.inner_def, ← boxSet_def, ← boxMeasure_def]
  refine integral_congr_ae ?_
  filter_upwards [hφ.coeFn_toLp, hψ.coeFn_toLp] with x hxφ hxψ
  rw [hxφ, hxψ, RCLike.inner_apply']

/-- Real-valued inner product of two `MemLp` functions embedded in `BoxHilbert`. -/
theorem inner_toLp_boxMeasure_ofReal {φ ψ : ℝ → ℝ}
    (hφ : MemLp (fun x ↦ (φ x : ℂ)) 2 boxMeasure)
    (hψ : MemLp (fun x ↦ (ψ x : ℂ)) 2 boxMeasure) :
    ⟪hφ.toLp (fun x ↦ (φ x : ℂ)), hψ.toLp (fun x ↦ (ψ x : ℂ))⟫_ℂ =
      ((∫ x in (-Real.pi / 2)..(Real.pi / 2), φ x * ψ x : ℝ) : ℂ) := by
  rw [inner_toLp_boxMeasure hφ hψ, ← boxSet_def, ← boxMeasure_def,
    integral_boxMeasure_eq_intervalIntegral]
  have heq : (fun x ↦ starRingEnd ℂ (φ x : ℂ) * (ψ x : ℂ)) =
      fun x ↦ ((φ x * ψ x : ℝ) : ℂ) := by
    ext x; rw [Complex.conj_ofReal, ← Complex.ofReal_mul]
  rw [heq, intervalIntegral.integral_ofReal]

/-! ### Dirichlet eigenfunctions, boundary conditions, and energies -/

private def dirichletWavefunReal (n : ℕ+) (x : ℝ) : ℝ :=
  if Odd (n : ℕ) then
    Real.sqrt (2 / Real.pi) * Real.cos ((n : ℝ) * x)
  else
    Real.sqrt (2 / Real.pi) * Real.sin ((n : ℝ) * x)

/-- The ground state wavefunction `g(x) = √(2/π) cos(x)` on `[-π/2, π/2]`. -/
def groundWavefun (x : ℝ) : ℂ := ((Real.sqrt (2 / Real.pi) * Real.cos x : ℝ) : ℂ)

/-- Definitional expansion of `groundWavefun`. -/
theorem groundWavefun_def :
    groundWavefun = fun x : ℝ ↦ ((Real.sqrt (2 / Real.pi) * Real.cos x : ℝ) : ℂ) := by rfl

/-- Pointwise evaluation of `groundWavefun`. -/
@[simp]
theorem groundWavefun_apply (x : ℝ) :
    groundWavefun x = ((Real.sqrt (2 / Real.pi) * Real.cos x : ℝ) : ℂ) := by rfl

/-- The first excited state wavefunction `e(x) = √(2/π) sin(2x)` on `[-π/2, π/2]`. -/
def excitedWavefun (x : ℝ) : ℂ := ((Real.sqrt (2 / Real.pi) * Real.sin (2 * x) : ℝ) : ℂ)

/-- Definitional expansion of `excitedWavefun`. -/
theorem excitedWavefun_def :
    excitedWavefun = fun x : ℝ ↦ ((Real.sqrt (2 / Real.pi) * Real.sin (2 * x) : ℝ) : ℂ) := by
  rfl

/-- Pointwise evaluation of `excitedWavefun`. -/
@[simp]
theorem excitedWavefun_apply (x : ℝ) :
    excitedWavefun x = ((Real.sqrt (2 / Real.pi) * Real.sin (2 * x) : ℝ) : ℂ) := by rfl

/-- The `n`-th Dirichlet eigenfunction on `[-π/2, π/2]` (`n : ℕ+`). -/
def dirichletWavefun (n : ℕ+) (x : ℝ) : ℂ := (dirichletWavefunReal n x : ℂ)

/-- Definitional expansion of `dirichletWavefun`. -/
theorem dirichletWavefun_def :
    dirichletWavefun = fun (n : ℕ+) (x : ℝ) ↦
      if Odd (n : ℕ) then ((Real.sqrt (2 / Real.pi) * Real.cos ((n : ℝ) * x) : ℝ) : ℂ)
      else ((Real.sqrt (2 / Real.pi) * Real.sin ((n : ℝ) * x) : ℝ) : ℂ) := by
  ext n x; simp only [dirichletWavefun, dirichletWavefunReal]; split_ifs <;> rfl

/-- Pointwise evaluation of `dirichletWavefun`. -/
@[simp]
theorem dirichletWavefun_apply (n : ℕ+) (x : ℝ) :
    dirichletWavefun n x =
      if Odd (n : ℕ) then ((Real.sqrt (2 / Real.pi) * Real.cos ((n : ℝ) * x) : ℝ) : ℂ)
      else ((Real.sqrt (2 / Real.pi) * Real.sin ((n : ℝ) * x) : ℝ) : ℂ) := by
  simp only [dirichletWavefun, dirichletWavefunReal]; split_ifs <;> rfl

/-- Odd-index specialization of `dirichletWavefun`. -/
theorem dirichletWavefun_of_odd {n : ℕ+} (hn : Odd (n : ℕ)) (x : ℝ) :
    dirichletWavefun n x = ((Real.sqrt (2 / Real.pi) * Real.cos ((n : ℝ) * x) : ℝ) : ℂ) := by
  simp [hn]

/-- Even-index specialization of `dirichletWavefun`. -/
theorem dirichletWavefun_of_even {n : ℕ+} (hn : Even (n : ℕ)) (x : ℝ) :
    dirichletWavefun n x = ((Real.sqrt (2 / Real.pi) * Real.sin ((n : ℝ) * x) : ℝ) : ℂ) := by
  simp [Nat.not_odd_iff_even.mpr hn]

/-- The `n = 1` Dirichlet wavefunction equals `groundWavefun`. -/
@[simp]
theorem dirichletWavefun_one : dirichletWavefun 1 = groundWavefun := by ext x; simp

/-- The `n = 2` Dirichlet wavefunction equals `excitedWavefun`. -/
@[simp]
theorem dirichletWavefun_two : dirichletWavefun 2 = excitedWavefun := by ext x; simp

private lemma dirichletWavefunReal_pi_div_two (n : ℕ+) :
    dirichletWavefunReal n (Real.pi / 2) = 0 := by
  unfold dirichletWavefunReal
  split_ifs with h
  · obtain ⟨k, hk⟩ := h
    have hn : ((n : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
    have harg : ((n : ℕ) : ℝ) * (Real.pi / 2) = Real.pi / 2 + (k : ℕ) * Real.pi := by
      rw [hn]; ring
    rw [harg, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero, mul_zero]
  · obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp h
    have hn : ((n : ℕ) : ℝ) = (k : ℝ) + (k : ℝ) := by exact_mod_cast hk
    have harg : ((n : ℕ) : ℝ) * (Real.pi / 2) = 0 + (k : ℕ) * Real.pi := by
      rw [hn]; ring
    rw [harg, Real.sin_add_nat_mul_pi, Real.sin_zero, mul_zero, mul_zero]

private lemma dirichletWavefunReal_neg (n : ℕ+) (x : ℝ) :
    dirichletWavefunReal n (-x) =
      if Odd (n : ℕ) then dirichletWavefunReal n x else -dirichletWavefunReal n x := by
  unfold dirichletWavefunReal
  split_ifs <;> simp [mul_neg, Real.cos_neg, Real.sin_neg]

/-- Dirichlet right-boundary condition: `dirichletWavefun n (π / 2) = 0`. -/
theorem dirichletWavefun_pi_div_two (n : ℕ+) : dirichletWavefun n (Real.pi / 2) = 0 := by
  rw [dirichletWavefun, dirichletWavefunReal_pi_div_two, Complex.ofReal_zero]

/-- Dirichlet left-boundary condition: `dirichletWavefun n (-π / 2) = 0`. -/
theorem dirichletWavefun_neg_pi_div_two (n : ℕ+) :
    dirichletWavefun n (-Real.pi / 2) = 0 := by
  have hneg : (-Real.pi / 2 : ℝ) = -(Real.pi / 2) := by ring
  rw [dirichletWavefun, hneg, dirichletWavefunReal_neg, dirichletWavefunReal_pi_div_two]
  split_ifs <;> simp

/-- `groundWavefun` satisfies Dirichlet boundary conditions at `±π / 2`. -/
theorem groundWavefun_pi_div_two : groundWavefun (Real.pi / 2) = 0 := by
  rw [← dirichletWavefun_one]; exact dirichletWavefun_pi_div_two 1

/-- `groundWavefun` vanishes at `-π / 2`. -/
theorem groundWavefun_neg_pi_div_two : groundWavefun (-Real.pi / 2) = 0 := by
  rw [← dirichletWavefun_one]; exact dirichletWavefun_neg_pi_div_two 1

/-- `excitedWavefun` vanishes at `π / 2`. -/
theorem excitedWavefun_pi_div_two : excitedWavefun (Real.pi / 2) = 0 := by
  rw [← dirichletWavefun_two]; exact dirichletWavefun_pi_div_two 2

/-- `excitedWavefun` vanishes at `-π / 2`. -/
theorem excitedWavefun_neg_pi_div_two : excitedWavefun (-Real.pi / 2) = 0 := by
  rw [← dirichletWavefun_two]; exact dirichletWavefun_neg_pi_div_two 2

private lemma hasDerivAt_const_mul_cos (c a x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ c * Real.cos (a * y)) (-a * c * Real.sin (a * x)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ a * y) a x := by
    simpa using (hasDerivAt_id x).const_mul a
  simpa [Function.comp_def, mul_comm, mul_assoc, mul_left_comm] using
    ((Real.hasDerivAt_cos (a * x)).comp x h1).const_mul c

private lemma hasDerivAt_const_mul_sin (c a x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ c * Real.sin (a * y)) (a * c * Real.cos (a * x)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ a * y) a x := by
    simpa using (hasDerivAt_id x).const_mul a
  simpa [Function.comp_def, mul_comm, mul_assoc, mul_left_comm] using
    ((Real.hasDerivAt_sin (a * x)).comp x h1).const_mul c

private lemma hasDerivAt_dirichletWavefun (n : ℕ+) (x : ℝ) :
    HasDerivAt (dirichletWavefun n)
      (if Odd (n : ℕ) then
        ((-(n : ℝ) * Real.sqrt (2 / Real.pi) * Real.sin ((n : ℝ) * x) : ℝ) : ℂ)
      else
        (((n : ℝ) * Real.sqrt (2 / Real.pi) * Real.cos ((n : ℝ) * x) : ℝ) : ℂ)) x := by
  have hfun : dirichletWavefun n = fun y ↦ (dirichletWavefunReal n y : ℂ) := rfl
  rw [hfun]
  by_cases hn : Odd (n : ℕ)
  · simp only [hn, ↓reduceIte]
    have hr : dirichletWavefunReal n = fun y ↦ Real.sqrt (2 / Real.pi) * Real.cos ((n : ℝ) * y) :=
      funext fun y ↦ by simp [dirichletWavefunReal, hn]
    rw [hr]
    exact (hasDerivAt_const_mul_cos (Real.sqrt (2 / Real.pi)) (n : ℝ) x).ofReal_comp
  · simp only [hn, ↓reduceIte]
    have hr : dirichletWavefunReal n = fun y ↦ Real.sqrt (2 / Real.pi) * Real.sin ((n : ℝ) * y) :=
      funext fun y ↦ by simp [dirichletWavefunReal, hn]
    rw [hr]
    exact (hasDerivAt_const_mul_sin (Real.sqrt (2 / Real.pi)) (n : ℝ) x).ofReal_comp

/-- Smoothness (`ContDiff ℝ 2`) of every Dirichlet eigenfunction `dirichletWavefun n`. -/
theorem contDiff_dirichletWavefun (n : ℕ+) : ContDiff ℝ 2 (dirichletWavefun n) := by
  have hfun : dirichletWavefun n = fun x ↦ (dirichletWavefunReal n x : ℂ) := rfl
  rw [hfun]
  unfold dirichletWavefunReal
  split_ifs
  · exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (Real.contDiff_cos.comp
      (contDiff_const.mul contDiff_id)))
  · exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (Real.contDiff_sin.comp
      (contDiff_const.mul contDiff_id)))

/-- Second-derivative eigenvalue equation `-(d²/dx²) dirichletWavefun n = n² dirichletWavefun n`.
-/
theorem second_deriv_dirichletWavefun (n : ℕ+) (x : ℝ) :
    -(deriv^[2] (dirichletWavefun n) x) = ((n : ℕ) ^ 2 : ℂ) * dirichletWavefun n x := by
  have h1 : deriv (dirichletWavefun n) = fun y : ℝ ↦
      if Odd (n : ℕ) then
        ((-(n : ℝ) * Real.sqrt (2 / Real.pi) * Real.sin ((n : ℝ) * y) : ℝ) : ℂ)
      else
        (((n : ℝ) * Real.sqrt (2 / Real.pi) * Real.cos ((n : ℝ) * y) : ℝ) : ℂ) :=
    funext fun y ↦ (hasDerivAt_dirichletWavefun n y).deriv
  have h2 : HasDerivAt (deriv (dirichletWavefun n))
      (-(((n : ℕ) ^ 2 : ℂ) * dirichletWavefun n x)) x := by
    rw [h1]
    by_cases hn : Odd (n : ℕ)
    · simp only [hn, ↓reduceIte]
      have hre :=
        (hasDerivAt_const_mul_sin (-(n : ℝ) * Real.sqrt (2 / Real.pi)) (n : ℝ) x).congr_deriv
          (show (n : ℝ) * (-(n : ℝ) * Real.sqrt (2 / Real.pi)) * Real.cos ((n : ℝ) * x) =
            -((n : ℝ) ^ 2 * (Real.sqrt (2 / Real.pi) * Real.cos ((n : ℝ) * x))) by ring)
      convert hre.ofReal_comp using 1
      rw [dirichletWavefun_of_odd hn]; push_cast; ring
    · simp only [hn, ↓reduceIte]
      have hre :=
        (hasDerivAt_const_mul_cos ((n : ℝ) * Real.sqrt (2 / Real.pi)) (n : ℝ) x).congr_deriv
          (show -(n : ℝ) * ((n : ℝ) * Real.sqrt (2 / Real.pi)) * Real.sin ((n : ℝ) * x) =
            -((n : ℝ) ^ 2 * (Real.sqrt (2 / Real.pi) * Real.sin ((n : ℝ) * x))) by ring)
      convert hre.ofReal_comp using 1
      rw [dirichletWavefun_of_even (Nat.not_odd_iff_even.mp hn)]; push_cast; ring
  change -(deriv (deriv (dirichletWavefun n)) x) = ((n : ℕ) ^ 2 : ℂ) * dirichletWavefun n x
  rw [h2.deriv, neg_neg]

/-- `groundWavefun` satisfies `-(d²/dx²) g = g` (energy `1` at `m = 1/2`). -/
theorem second_deriv_groundWavefun (x : ℝ) :
    -(deriv^[2] groundWavefun x) = groundWavefun x := by
  rw [← dirichletWavefun_one]
  simpa using second_deriv_dirichletWavefun 1 x

/-- `excitedWavefun` satisfies `-(d²/dx²) e = 4 e` (energy `4` at `m = 1/2`). -/
theorem second_deriv_excitedWavefun (x : ℝ) :
    -(deriv^[2] excitedWavefun x) = (4 : ℂ) * excitedWavefun x := by
  have h := second_deriv_dirichletWavefun 2 x
  rw [dirichletWavefun_two] at h
  rwa [show (((2 : ℕ+) : ℕ) ^ 2 : ℂ) = 4 by norm_num] at h

/-- Energy eigenvalue `E_n = n² / (2m)` of the `n`-th Dirichlet mode for mass `m`. -/
def dirichletEnergy (m : ℝ) (n : ℕ+) : ℝ := ((n : ℝ) ^ 2) / (2 * m)

/-- Definitional expansion of `dirichletEnergy`. -/
theorem dirichletEnergy_def :
    dirichletEnergy = fun (m : ℝ) (n : ℕ+) ↦ ((n : ℝ) ^ 2) / (2 * m) := by rfl

/-- Pointwise evaluation of `dirichletEnergy`. -/
@[simp]
theorem dirichletEnergy_apply (m : ℝ) (n : ℕ+) :
    dirichletEnergy m n = ((n : ℝ) ^ 2) / (2 * m) := by rfl

/-- Ground state energy `E_1 = 1` at `m = 1/2` (`L336`). -/
theorem dirichletEnergy_half_one : dirichletEnergy (1 / 2) 1 = 1 := by norm_num [dirichletEnergy]

/-- First excited energy `E_2 = 4` at `m = 1/2` (`L336`). -/
theorem dirichletEnergy_half_two : dirichletEnergy (1 / 2) 2 = 4 := by norm_num [dirichletEnergy]

/-- Two-level energy gap `ΔE = E_2 - E_1 = 3` at `m = 1/2`. -/
theorem dirichletEnergy_half_gap :
    dirichletEnergy (1 / 2) 2 - dirichletEnergy (1 / 2) 1 = 3 := by norm_num [dirichletEnergy]

/-! ### L² modes, orthonormality, and Hilbert basis via odd extension -/

private lemma continuous_dirichletWavefunReal (n : ℕ+) :
    Continuous (dirichletWavefunReal n) := by
  unfold dirichletWavefunReal; split_ifs <;> fun_prop

/-- Every `dirichletWavefun n` belongs to `L²(boxMeasure)`. -/
theorem memLp_dirichletWavefun (n : ℕ+) : MemLp (dirichletWavefun n) 2 boxMeasure := by
  refine MemLp.of_bound
    (Complex.continuous_ofReal.comp (continuous_dirichletWavefunReal n)).aestronglyMeasurable
    (Real.sqrt (2 / Real.pi)) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [dirichletWavefun, Complex.norm_real]
  unfold dirichletWavefunReal
  split_ifs
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)

/-- `groundWavefun` belongs to `L²(boxMeasure)`. -/
theorem memLp_groundWavefun : MemLp groundWavefun 2 boxMeasure := by
  rw [← dirichletWavefun_one]; exact memLp_dirichletWavefun 1

/-- `excitedWavefun` belongs to `L²(boxMeasure)`. -/
theorem memLp_excitedWavefun : MemLp excitedWavefun 2 boxMeasure := by
  rw [← dirichletWavefun_two]; exact memLp_dirichletWavefun 2

/-- The `n`-th Dirichlet eigenmode in `BoxHilbert = L²([-π/2, π/2], ℂ)`. -/
def dirichletMode (n : ℕ+) : BoxHilbert :=
  (memLp_dirichletWavefun n).toLp (dirichletWavefun n)

/-- Definitional expansion of `dirichletMode`. -/
theorem dirichletMode_def (n : ℕ+) :
    dirichletMode n = (memLp_dirichletWavefun n).toLp (dirichletWavefun n) := by rfl

/-- Almost-everywhere representative of `dirichletMode n`. -/
theorem dirichletMode_ae (n : ℕ+) : ⇑(dirichletMode n) =ᵐ[boxMeasure] dirichletWavefun n :=
  (memLp_dirichletWavefun n).coeFn_toLp

/-- The ground state `|g⟩` in `BoxHilbert`. -/
def groundState : BoxHilbert := dirichletMode 1

/-- Definitional expansion of `groundState`. -/
theorem groundState_def : groundState = dirichletMode 1 := by rfl

/-- `groundState` equals the `toLp` embedding of `groundWavefun`. -/
theorem groundState_eq_toLp : groundState = memLp_groundWavefun.toLp groundWavefun := by
  rw [groundState_def, dirichletMode_def]
  exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x ↦ by simp)

/-- Almost-everywhere representative of `groundState`. -/
theorem groundState_ae : ⇑groundState =ᵐ[boxMeasure] groundWavefun := by
  rw [groundState_def, ← dirichletWavefun_one]; exact dirichletMode_ae 1

/-- The first excited state `|e⟩` in `BoxHilbert`. -/
def excitedState : BoxHilbert := dirichletMode 2

/-- Definitional expansion of `excitedState`. -/
theorem excitedState_def : excitedState = dirichletMode 2 := by rfl

/-- `excitedState` equals the `toLp` embedding of `excitedWavefun`. -/
theorem excitedState_eq_toLp : excitedState = memLp_excitedWavefun.toLp excitedWavefun := by
  rw [excitedState_def, dirichletMode_def]
  exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x ↦ by simp)

/-- Almost-everywhere representative of `excitedState`. -/
theorem excitedState_ae : ⇑excitedState =ᵐ[boxMeasure] excitedWavefun := by
  rw [excitedState_def, ← dirichletWavefun_two]; exact dirichletMode_ae 2

/-- Interval integral of an integrable odd function over `[-a, a]` vanishes. -/
theorem intervalIntegral_odd_eq_zero {a : ℝ} {f : ℝ → ℝ}
    (hf_int : IntervalIntegrable f volume (-a) a)
    (hf : ∀ x, f (-x) = -f x) : ∫ x in (-a)..a, f x = 0 := by
  have hf_neg_int : IntervalIntegrable (fun x ↦ f (-x)) volume (-a) a := by
    have hneg :=
      (IntervalIntegrable.iff_comp_neg (a := -a) (b := a) (f := f) eNorm_ne_top).mp hf_int
    simpa only [neg_neg] using hneg.symm
  have hadd : ∫ x in (-a)..a, (f x + f (-x)) = 0 := by
    simp only [hf, add_neg_cancel, intervalIntegral.integral_zero]
  have hsplit := intervalIntegral.integral_add hf_int hf_neg_int
  have hcomp : ∫ x in (-a)..a, f (-x) = ∫ x in (-a)..a, f x := by
    rw [intervalIntegral.integral_comp_neg f, neg_neg]
  linarith

private lemma intervalIntegral_cos_even_mul (j : ℤ) :
    ∫ x in (-Real.pi / 2)..(Real.pi / 2), Real.cos ((2 * j : ℝ) * x) =
      if j = 0 then Real.pi else 0 := by
  have ha : (-Real.pi / 2 : ℝ) = -(Real.pi / 2) := by ring
  rw [ha]
  by_cases hj : j = 0
  · subst hj
    simp only [Int.cast_zero, mul_zero, zero_mul, Real.cos_zero, intervalIntegral.integral_const,
      smul_eq_mul, mul_one, ↓reduceIte]
    ring
  · simp only [hj, ↓reduceIte]
    have hcoeff : (2 * (j : ℝ)) ≠ 0 := mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hj)
    have hderiv : ∀ x ∈ Set.uIcc (-(Real.pi / 2)) (Real.pi / 2),
        HasDerivAt (fun y : ℝ ↦ Real.sin ((2 * (j : ℝ)) * y) / (2 * (j : ℝ)))
          (Real.cos ((2 * (j : ℝ)) * x)) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ (2 * (j : ℝ)) * y) (2 * (j : ℝ)) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * (j : ℝ))
      simpa [Function.comp_def, hcoeff] using
        (((Real.hasDerivAt_sin ((2 * (j : ℝ)) * x)).comp x h1).div_const (2 * (j : ℝ)))
    have hint : IntervalIntegrable (fun x ↦ Real.cos ((2 * (j : ℝ)) * x)) volume
        (-(Real.pi / 2)) (Real.pi / 2) :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hsin_pos : Real.sin (2 * (j : ℝ) * (Real.pi / 2)) = 0 := by
      rw [show 2 * (j : ℝ) * (Real.pi / 2) = (j : ℤ) * Real.pi by ring, Real.sin_int_mul_pi]
    have hsin_neg : Real.sin (2 * (j : ℝ) * -(Real.pi / 2)) = 0 := by
      rw [show 2 * (j : ℝ) * -(Real.pi / 2) = (-j : ℤ) * Real.pi by push_cast; ring,
        Real.sin_int_mul_pi]
    rw [hsin_pos, hsin_neg, zero_div, sub_self]

private lemma integral_cos_even_diff_add (j₁ j₂ : ℤ) (hj₂ : j₂ ≠ 0) (s : ℝ) :
    (1 / Real.pi) * ∫ x in (-Real.pi / 2)..(Real.pi / 2),
        (Real.cos ((2 * (j₁ : ℝ)) * x) + s * Real.cos ((2 * (j₂ : ℝ)) * x)) =
      if j₁ = 0 then 1 else 0 := by
  have hint1 : IntervalIntegrable (fun x ↦ Real.cos ((2 * (j₁ : ℝ)) * x)) volume
      (-Real.pi / 2) (Real.pi / 2) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun x ↦ s * Real.cos ((2 * (j₂ : ℝ)) * x)) volume
      (-Real.pi / 2) (Real.pi / 2) :=
    ((Real.continuous_cos.comp
      (continuous_const.mul continuous_id)).const_mul s).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    intervalIntegral_cos_even_mul j₁, intervalIntegral_cos_even_mul j₂,
    ite_eq_right_iff.mpr (fun h ↦ (hj₂ h).elim), mul_zero, add_zero]
  split_ifs
  · rw [one_div, inv_mul_cancel₀ Real.pi_ne_zero]
  · rw [mul_zero]

private lemma inner_dirichletMode_eq (m n : ℕ+) :
    ⟪dirichletMode m, dirichletMode n⟫_ℂ = if m = n then 1 else 0 := by
  have hreal : ⟪dirichletMode m, dirichletMode n⟫_ℂ =
      ((∫ x in (-Real.pi / 2)..(Real.pi / 2),
        dirichletWavefunReal m x * dirichletWavefunReal n x : ℝ) : ℂ) := by
    rw [dirichletMode_def, dirichletMode_def]
    exact inner_toLp_boxMeasure_ofReal (memLp_dirichletWavefun m) (memLp_dirichletWavefun n)
  rw [hreal]
  suffices h : ∫ x in (-Real.pi / 2)..(Real.pi / 2),
      dirichletWavefunReal m x * dirichletWavefunReal n x = if m = n then 1 else 0 by
    rw [h]; split_ifs <;> simp
  have hsqrt : Real.sqrt (2 / Real.pi) * Real.sqrt (2 / Real.pi) = 2 / Real.pi :=
    Real.mul_self_sqrt (by positivity)
  by_cases hpar : Odd (m : ℕ) ↔ Odd (n : ℕ)
  · by_cases hm : Odd (m : ℕ)
    · have hn : Odd (n : ℕ) := hpar.mp hm
      have ⟨a, ha⟩ := hm; have ⟨b, hb⟩ := hn
      have hprod : (fun x : ℝ ↦ dirichletWavefunReal m x * dirichletWavefunReal n x) =
          fun x : ℝ ↦ (1 / Real.pi) * (Real.cos ((2 * (((a : ℤ) - b : ℤ) : ℝ)) * x) +
            1 * Real.cos ((2 * (((a : ℤ) + b + 1 : ℤ) : ℝ)) * x)) := by
        ext x
        have hm' : ((m : ℕ) : ℝ) = 2 * (a : ℝ) + 1 := by exact_mod_cast ha
        have hn' : ((n : ℕ) : ℝ) = 2 * (b : ℝ) + 1 := by exact_mod_cast hb
        have h1 := Real.cos_sub ((m : ℝ) * x) ((n : ℝ) * x)
        have h2 := Real.cos_add ((m : ℝ) * x) ((n : ℝ) * x)
        have hc1 : (m : ℝ) * x - (n : ℝ) * x = (2 * (((a : ℤ) - b : ℤ) : ℝ)) * x := by
          push_cast; rw [hm', hn']; ring
        have hc2 : (m : ℝ) * x + (n : ℝ) * x = (2 * (((a : ℤ) + b + 1 : ℤ) : ℝ)) * x := by
          push_cast; rw [hm', hn']; ring
        simp only [dirichletWavefunReal, hm, hn, ↓reduceIte]
        rw [show Real.sqrt (2 / Real.pi) * Real.cos ((m : ℝ) * x) *
            (Real.sqrt (2 / Real.pi) * Real.cos ((n : ℝ) * x)) =
            (Real.sqrt (2 / Real.pi) * Real.sqrt (2 / Real.pi)) *
              (Real.cos ((m : ℝ) * x) * Real.cos ((n : ℝ) * x)) by ring, hsqrt,
          show Real.cos ((m : ℝ) * x) * Real.cos ((n : ℝ) * x) =
            (Real.cos ((m : ℝ) * x - (n : ℝ) * x) + Real.cos ((m : ℝ) * x + (n : ℝ) * x)) / 2
            by linarith, hc1, hc2]
        ring
      rw [hprod, intervalIntegral.integral_const_mul,
        integral_cos_even_diff_add ((a : ℤ) - b) ((a : ℤ) + b + 1) (by omega) 1]
      congr 1; exact propext ⟨fun h ↦ PNat.coe_inj.mp (by omega), fun h ↦ by subst h; omega⟩
    · have hn : ¬ Odd (n : ℕ) := mt hpar.mpr hm
      have ⟨a, ha⟩ := Nat.not_odd_iff_even.mp hm
      have ⟨b, hb⟩ := Nat.not_odd_iff_even.mp hn
      have hprod : (fun x : ℝ ↦ dirichletWavefunReal m x * dirichletWavefunReal n x) =
          fun x : ℝ ↦ (1 / Real.pi) * (Real.cos ((2 * (((a : ℤ) - b : ℤ) : ℝ)) * x) +
            (-1) * Real.cos ((2 * (((a : ℤ) + b : ℤ) : ℝ)) * x)) := by
        ext x
        have hm' : ((m : ℕ) : ℝ) = (a : ℝ) + (a : ℝ) := by exact_mod_cast ha
        have hn' : ((n : ℕ) : ℝ) = (b : ℝ) + (b : ℝ) := by exact_mod_cast hb
        have h1 := Real.cos_sub ((m : ℝ) * x) ((n : ℝ) * x)
        have h2 := Real.cos_add ((m : ℝ) * x) ((n : ℝ) * x)
        have hc1 : (m : ℝ) * x - (n : ℝ) * x = (2 * (((a : ℤ) - b : ℤ) : ℝ)) * x := by
          push_cast; rw [hm', hn']; ring
        have hc2 : (m : ℝ) * x + (n : ℝ) * x = (2 * (((a : ℤ) + b : ℤ) : ℝ)) * x := by
          push_cast; rw [hm', hn']; ring
        simp only [dirichletWavefunReal, hm, hn, ↓reduceIte]
        rw [show Real.sqrt (2 / Real.pi) * Real.sin ((m : ℝ) * x) *
            (Real.sqrt (2 / Real.pi) * Real.sin ((n : ℝ) * x)) =
            (Real.sqrt (2 / Real.pi) * Real.sqrt (2 / Real.pi)) *
              (Real.sin ((m : ℝ) * x) * Real.sin ((n : ℝ) * x)) by ring, hsqrt,
          show Real.sin ((m : ℝ) * x) * Real.sin ((n : ℝ) * x) =
            (Real.cos ((m : ℝ) * x - (n : ℝ) * x) - Real.cos ((m : ℝ) * x + (n : ℝ) * x)) / 2
            by linarith, hc1, hc2]
        ring
      have hmpos : 0 < (m : ℕ) := m.pos
      have hnpos : 0 < (n : ℕ) := n.pos
      rw [hprod, intervalIntegral.integral_const_mul,
        integral_cos_even_diff_add ((a : ℤ) - b) ((a : ℤ) + b) (by omega) (-1)]
      congr 1; exact propext ⟨fun h ↦ PNat.coe_inj.mp (by omega), fun h ↦ by subst h; omega⟩
  · have hmn : m ≠ n := fun heq ↦ hpar (by rw [heq])
    rw [ite_eq_right_iff.mpr (fun h ↦ (hmn h).elim),
      show (-Real.pi / 2 : ℝ) = -(Real.pi / 2) by ring]
    refine intervalIntegral_odd_eq_zero
      (((continuous_dirichletWavefunReal m).fun_mul
        (continuous_dirichletWavefunReal n)).intervalIntegrable _ _)
      fun x ↦ ?_
    rw [dirichletWavefunReal_neg, dirichletWavefunReal_neg]
    by_cases hm : Odd (m : ℕ) <;> by_cases hn : Odd (n : ℕ) <;> simp_all

/-- The Dirichlet eigenmodes `{dirichletMode n}` form an orthonormal family in `BoxHilbert`. -/
theorem orthonormal_dirichletMode : Orthonormal ℂ dirichletMode := by
  rw [orthonormal_iff_ite]; exact inner_dirichletMode_eq

/-- The ground state `|g⟩` is normalized in `BoxHilbert`. -/
theorem norm_groundState : ‖groundState‖ = 1 := orthonormal_dirichletMode.1 1

/-- The first excited state `|e⟩` is normalized in `BoxHilbert`. -/
theorem norm_excitedState : ‖excitedState‖ = 1 := orthonormal_dirichletMode.1 2

/-- The ground state `|g⟩` and excited state `|e⟩` are orthogonal. -/
theorem inner_groundState_excitedState : ⟪groundState, excitedState⟫_ℂ = 0 :=
  orthonormal_dirichletMode.2 (by decide : (1 : ℕ+) ≠ 2)

private lemma real_sin_mul_pi_div_two_add (n : ℕ+) (x : ℝ) :
    Real.sin ((n : ℝ) * (x + Real.pi / 2)) =
      if Odd (n : ℕ) then (-1 : ℝ) ^ (((n : ℕ) - 1) / 2) * Real.cos ((n : ℝ) * x)
      else (-1 : ℝ) ^ ((n : ℕ) / 2) * Real.sin ((n : ℝ) * x) := by
  by_cases hn : Odd (n : ℕ)
  · have ⟨k, hk⟩ := hn
    have hn' : ((n : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
    have hk' : ((n : ℕ) - 1) / 2 = k := by omega
    have harg : (n : ℝ) * (x + Real.pi / 2) =
        ((n : ℝ) * x + Real.pi / 2) + (k : ℕ) * Real.pi := by
      calc (n : ℝ) * (x + Real.pi / 2) = (n : ℝ) * x + ((n : ℕ) : ℝ) * (Real.pi / 2) := by ring
        _ = (n : ℝ) * x + (2 * (k : ℝ) + 1) * (Real.pi / 2) := by rw [hn']
        _ = ((n : ℝ) * x + Real.pi / 2) + (k : ℕ) * Real.pi := by ring
    simp only [hn, ↓reduceIte, hk']
    rw [harg, Real.sin_add_nat_mul_pi, Real.sin_add_pi_div_two]
  · have ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hn
    have hn' : ((n : ℕ) : ℝ) = (k : ℝ) + (k : ℝ) := by exact_mod_cast hk
    have hk' : (n : ℕ) / 2 = k := by omega
    have harg : (n : ℝ) * (x + Real.pi / 2) = (n : ℝ) * x + (k : ℕ) * Real.pi := by
      calc (n : ℝ) * (x + Real.pi / 2) = (n : ℝ) * x + ((n : ℕ) : ℝ) * (Real.pi / 2) := by ring
        _ = (n : ℝ) * x + ((k : ℝ) + (k : ℝ)) * (Real.pi / 2) := by rw [hn']
        _ = (n : ℝ) * x + (k : ℕ) * Real.pi := by ring
    simp only [hn, ↓reduceIte, hk']
    rw [harg, Real.sin_add_nat_mul_pi]

private lemma orthogonal_span_dirichletMode_eq_bot :
    (Submodule.span ℂ (Set.range dirichletMode))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  have hinner : ∀ n : ℕ+, ⟪dirichletMode n, f⟫_ℂ = 0 := fun n ↦
    (Submodule.mem_orthogonal _ f).mp hf (dirichletMode n) (Submodule.subset_span ⟨n, rfl⟩)
  let Fbox : ℝ → ℂ := boxSet.indicator (⇑f)
  have hf_mem : MemLp (⇑f) 2 boxMeasure := Lp.memLp f
  have hFbox_mem : MemLp Fbox 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_boxSet.nullMeasurableSet).mpr hf_mem
  have hFbox_int : Integrable Fbox volume := memLp_one_iff_integrable.mp
    ((memLp_indicator_iff_restrict measurableSet_boxSet.nullMeasurableSet).mpr
      (hf_mem.mono_exponent (by norm_num)))
  have hFbox_sm : StronglyMeasurable Fbox :=
    (Lp.stronglyMeasurable f).indicator measurableSet_boxSet
  let G : ℝ → ℂ := fun y ↦ Fbox (y - Real.pi / 2) - Fbox (-y - Real.pi / 2)
  have hG_sm : StronglyMeasurable G :=
    (hFbox_sm.comp_measurable (measurable_id.sub_const _)).sub
      (hFbox_sm.comp_measurable (measurable_neg.sub_const _))
  have hFbox_sq : Integrable (fun x ↦ ‖Fbox x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hFbox_mem.aestronglyMeasurable).mp hFbox_mem
  have hFbox_neg_sq : Integrable (fun y ↦ ‖Fbox (-y - Real.pi / 2)‖ ^ 2) volume := by
    simpa [neg_one_mul] using
      Integrable.comp_mul_left' (hFbox_sq.comp_sub_right (Real.pi / 2))
        (by norm_num : (-1 : ℝ) ≠ 0)
  have hG_sq : Integrable (fun y ↦ ‖G y‖ ^ 2) volume := by
    refine (((hFbox_sq.comp_sub_right (Real.pi / 2)).add hFbox_neg_sq).const_mul 2).mono'
      (hG_sm.aestronglyMeasurable.norm.pow 2) ?_
    filter_upwards with y
    dsimp
    rw [abs_of_nonneg (sq_nonneg _)]
    have htri := norm_sub_le (Fbox (y - Real.pi / 2)) (Fbox (-y - Real.pi / 2))
    nlinarith [sq_nonneg (‖Fbox (y - Real.pi / 2)‖ - ‖Fbox (-y - Real.pi / 2)‖),
      norm_nonneg (G y)]
  have hG_mem : MemLp G 2 volume :=
    (memLp_two_iff_integrable_sq_norm hG_sm.aestronglyMeasurable).mpr hG_sq
  have hFbox_neg_int : Integrable (fun y ↦ Fbox (-y - Real.pi / 2)) volume := by
    simpa [neg_one_mul] using
      Integrable.comp_mul_left' (hFbox_int.comp_sub_right (Real.pi / 2))
        (by norm_num : (-1 : ℝ) ≠ 0)
  have hG_int : Integrable G volume :=
    (hFbox_int.comp_sub_right (Real.pi / 2)).sub hFbox_neg_int
  have hG_odd : ∀ y : ℝ, G (-y) = -G y := fun y ↦ by simp [G]
  have hab : -Real.pi < Real.pi := by linarith [Real.pi_pos]
  have hT_pos : Fact (0 < Real.pi - (-Real.pi)) := ⟨by linarith [Real.pi_pos]⟩
  have hG_coeff : ∀ k : ℤ, fourierCoeffOn hab G k = 0 := by
    intro k
    rw [fourierCoeffOn_eq_integral]
    have hfun : (fun y : ℝ ↦
        fourier (-k) (y : AddCircle (Real.pi - (-Real.pi))) • G y) =
        fun y : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * (y : ℂ)) * G y := by
      ext y; rw [smul_eq_mul, fourier_coe_apply]
      congr 2; rw [show Real.pi - (-Real.pi) = 2 * Real.pi by ring]
      push_cast; field_simp [Real.pi_ne_zero]
    rw [hfun]
    have hint_exp : ∀ c : ℝ,
        Integrable (fun y : ℝ ↦ Complex.exp (Complex.I * ((c : ℂ) * (y : ℂ))) * G y) volume :=
      fun c ↦ hG_int.bdd_mul ((Complex.continuous_exp.comp
        (continuous_const.mul
          (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y ↦ by
          rw [show Complex.I * ((c : ℂ) * (y : ℂ)) = ((c * y : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I])
    have hint1 : Integrable (fun y : ℝ ↦
        Complex.exp (-Complex.I * (k : ℂ) * (y : ℂ)) * G y) volume := by
      simpa [neg_mul, mul_assoc] using hint_exp (-(k : ℝ))
    have hint2 : Integrable (fun y : ℝ ↦
        Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) * G y) volume := by
      simpa [mul_assoc] using hint_exp (k : ℝ)
    have hsplit : (∫ y in (-Real.pi)..Real.pi,
          Complex.exp (-Complex.I * (k : ℂ) * (y : ℂ)) * G y) =
        (∫ y in (-Real.pi)..0, Complex.exp (-Complex.I * (k : ℂ) * (y : ℂ)) * G y) +
          ∫ y in (0 : ℝ)..Real.pi, Complex.exp (-Complex.I * (k : ℂ) * (y : ℂ)) * G y :=
      (intervalIntegral.integral_add_adjacent_intervals hint1.intervalIntegrable
        hint1.intervalIntegrable).symm
    have hneg_side : (∫ y in (-Real.pi)..0,
          Complex.exp (-Complex.I * (k : ℂ) * (y : ℂ)) * G y) =
        -∫ y in (0 : ℝ)..Real.pi, Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) * G y := by
      have hsub := intervalIntegral.integral_comp_neg
        (fun y ↦ Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) * G y) (a := -Real.pi) (b := 0)
      simp only [neg_zero, neg_neg] at hsub
      calc (∫ y in (-Real.pi)..0, Complex.exp (-Complex.I * (k : ℂ) * (y : ℂ)) * G y)
          = ∫ y in (-Real.pi)..0,
              -(Complex.exp (Complex.I * (k : ℂ) * ((-y : ℝ) : ℂ)) * G (-y)) := by
            refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun y _ ↦ ?_)
            rw [hG_odd]; push_cast; ring_nf
        _ = -∫ y in (-Real.pi)..0,
              Complex.exp (Complex.I * (k : ℂ) * ((-y : ℝ) : ℂ)) * G (-y) :=
            intervalIntegral.integral_neg
        _ = -∫ y in (0 : ℝ)..Real.pi, Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) * G y := by
            rw [hsub]
    rw [hsplit, hneg_side, add_comm, ← sub_eq_add_neg,
      ← intervalIntegral.integral_sub hint1.intervalIntegrable hint2.intervalIntegrable]
    have hsin : (fun y : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * (y : ℂ)) * G y -
          Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) * G y) =
        fun y : ℝ ↦ (-2 * Complex.I) * ((Real.sin ((k : ℝ) * y) : ℂ) * G y) := by
      ext y
      rw [show -Complex.I * (k : ℂ) * (y : ℂ) = ((-((k : ℝ) * y) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
        show Complex.I * (k : ℂ) * (y : ℂ) = (((k : ℝ) * y : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
      push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
    rw [hsin, intervalIntegral.integral_const_mul]
    by_cases hk : k = 0
    · subst hk; simp
    · have hIoc : ∫ y in (0 : ℝ)..Real.pi, (Real.sin ((k : ℝ) * y) : ℂ) * G y =
          ∫ y in (0 : ℝ)..Real.pi, (Real.sin ((k : ℝ) * y) : ℂ) * f (y - Real.pi / 2) := by
        refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun y hy ↦ ?_)
        rw [Set.uIoc_of_le Real.pi_pos.le] at hy
        have hmem : y - Real.pi / 2 ∈ boxSet := by
          rw [boxSet_def, Set.mem_Icc]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have hnot : -y - Real.pi / 2 ∉ boxSet := by
          rw [boxSet_def, Set.mem_Icc, not_and_or]; exact Or.inl (by linarith [hy.1])
        simp [G, Fbox, Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot]
      rw [hIoc]
      have hshift := intervalIntegral.integral_comp_add_right
        (fun x ↦ (Real.sin ((k : ℝ) * x) : ℂ) * f (x - Real.pi / 2)) (Real.pi / 2)
        (a := -Real.pi / 2) (b := Real.pi / 2)
      rw [show -Real.pi / 2 + Real.pi / 2 = 0 by ring,
        show Real.pi / 2 + Real.pi / 2 = Real.pi by ring] at hshift
      rw [← hshift]
      let n : ℕ+ := ⟨k.natAbs, Int.natAbs_pos.mpr hk⟩
      have hkn_int : k = k.sign * ((n : ℕ) : ℤ) := (Int.sign_mul_natAbs k).symm
      have hkn : (k : ℝ) = (k.sign : ℝ) * (n : ℝ) := by exact_mod_cast hkn_int
      have hsign : k.sign = 1 ∨ k.sign = -1 := by
        rcases k with (_ | m) | m
        · exact absurd rfl hk
        · left; rfl
        · right; rfl
      have hk_sign : ∀ y : ℝ, Real.sin ((k : ℝ) * y) = (k.sign : ℝ) * Real.sin ((n : ℝ) * y) := by
        intro y; rw [hkn, mul_assoc]
        rcases hsign with hs | hs <;> simp [hs]
      have hpos_sqrt : (Real.sqrt (2 / Real.pi) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos two_pos Real.pi_pos)).ne'
      have hmode_int : ∃ c : ℂ,
          (fun x : ℝ ↦ (Real.sin ((k : ℝ) * (x + Real.pi / 2)) : ℂ) *
            f ((x + Real.pi / 2) - Real.pi / 2)) =
          fun x : ℝ ↦ c * (starRingEnd ℂ (dirichletWavefun n x) * f x) := by
        by_cases hn : Odd (n : ℕ)
        · refine ⟨((k.sign : ℝ) * (-1 : ℝ) ^ (((n : ℕ) - 1) / 2) /
              Real.sqrt (2 / Real.pi) : ℂ), funext fun x ↦ ?_⟩
          rw [add_sub_cancel_right, hk_sign, real_sin_mul_pi_div_two_add,
            ite_eq_left_iff.mpr (fun h ↦ absurd hn h),
            dirichletWavefun_of_odd hn, Complex.conj_ofReal]
          push_cast; field_simp [hpos_sqrt]
        · refine ⟨((k.sign : ℝ) * (-1 : ℝ) ^ ((n : ℕ) / 2) /
              Real.sqrt (2 / Real.pi) : ℂ), funext fun x ↦ ?_⟩
          rw [add_sub_cancel_right, hk_sign, real_sin_mul_pi_div_two_add,
            ite_eq_right_iff.mpr (fun h ↦ (hn h).elim),
            dirichletWavefun_of_even (Nat.not_odd_iff_even.mp hn), Complex.conj_ofReal]
          push_cast; field_simp [hpos_sqrt]
      obtain ⟨c, hc⟩ := hmode_int
      have hf_eq : (∫ x in (-Real.pi / 2)..(Real.pi / 2),
          starRingEnd ℂ (dirichletWavefun n x) * f x) = ⟪dirichletMode n, f⟫_ℂ := by
        rw [← integral_boxMeasure_eq_intervalIntegral, dirichletMode_def, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(memLp_dirichletWavefun n).coeFn_toLp] with x hx
        rw [hx, RCLike.inner_apply']
      rw [hc, intervalIntegral.integral_const_mul, hf_eq, hinner n, mul_zero, mul_zero,
        smul_zero]
  have hG_Ioc : MemLp G 2
      (volume.restrict (Set.Ioc (-Real.pi) (-Real.pi + (Real.pi - -Real.pi)))) := by
    rw [show -Real.pi + (Real.pi - -Real.pi) = Real.pi by ring]
    exact hG_mem.mono_measure Measure.restrict_le_self
  have hGLift_mem : MemLp (AddCircle.liftIoc (Real.pi - -Real.pi) (-Real.pi) G) 2
      AddCircle.haarAddCircle := hG_Ioc.memLp_liftIoc.haarAddCircle
  let GLp : Lp ℂ 2 (AddCircle.haarAddCircle (T := Real.pi - -Real.pi)) := hGLift_mem.toLp _
  have hseries := hasSum_fourier_series_L2 GLp
  have hcoeff_zero : ∀ i : ℤ, fourierCoeff GLp i = 0 := fun i ↦ by
    rw [fourierCoeff_congr_ae hGLift_mem.coeFn_toLp, fourierCoeff_liftIoc_eq]
    convert hG_coeff i using 2
    ring
  simp_rw [hcoeff_zero, zero_smul] at hseries
  have hGLift_ae_zero :
      AddCircle.liftIoc (Real.pi - -Real.pi) (-Real.pi) G =ᵐ[volume] 0 := by
    have h1 : (GLp : AddCircle (Real.pi - -Real.pi) → ℂ) =ᵐ[AddCircle.haarAddCircle] 0 := by
      rw [(hasSum_zero.unique hseries).symm]; exact Lp.coeFn_zero _ _ _
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    exact Measure.ae_smul_measure (hGLift_mem.coeFn_toLp.symm.trans h1) _
  have hnorm_G_zero : ∫ y in (-Real.pi)..Real.pi, ‖G y‖ = 0 := by
    have h1 : ∫ a : AddCircle (Real.pi - -Real.pi),
        ‖AddCircle.liftIoc (Real.pi - -Real.pi) (-Real.pi) G a‖ = 0 :=
      integral_eq_zero_of_ae (by filter_upwards [hGLift_ae_zero] with a ha; simp [ha])
    have hcomp : (fun a : AddCircle (Real.pi - -Real.pi) ↦
        ‖AddCircle.liftIoc (Real.pi - -Real.pi) (-Real.pi) G a‖) =
        AddCircle.liftIoc (Real.pi - -Real.pi) (-Real.pi) (fun y ↦ ‖G y‖) :=
      funext fun a ↦ (AddCircle.liftIoc_comp_apply).symm
    rw [hcomp, AddCircle.integral_liftIoc_eq_intervalIntegral] at h1
    convert h1 using 1; ring_nf
  have hnorm_G_even : ∫ y in (-Real.pi)..0, ‖G y‖ = ∫ y in (0 : ℝ)..Real.pi, ‖G y‖ := by
    have hsub := intervalIntegral.integral_comp_neg (fun y ↦ ‖G y‖) (a := -Real.pi) (b := 0)
    simp only [neg_zero, neg_neg] at hsub
    rw [← hsub]
    exact intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun y _ ↦ by
      rw [hG_odd, norm_neg])
  have hnorm_pos_zero : ∫ y in (0 : ℝ)..Real.pi, ‖G y‖ = 0 := by
    have hsplit : ∫ y in (-Real.pi)..Real.pi, ‖G y‖ =
        (∫ y in (-Real.pi)..0, ‖G y‖) + ∫ y in (0 : ℝ)..Real.pi, ‖G y‖ :=
      (intervalIntegral.integral_add_adjacent_intervals
        hG_int.norm.intervalIntegrable hG_int.norm.intervalIntegrable).symm
    linarith
  have hf_norm_zero : ∫ x, ‖f x‖ ∂boxMeasure = 0 := by
    rw [integral_boxMeasure_eq_intervalIntegral]
    have hshift := intervalIntegral.integral_comp_add_right
      (fun x ↦ ‖G x‖) (Real.pi / 2) (a := -Real.pi / 2) (b := Real.pi / 2)
    rw [show -Real.pi / 2 + Real.pi / 2 = 0 by ring,
      show Real.pi / 2 + Real.pi / 2 = Real.pi by ring, hnorm_pos_zero] at hshift
    rw [← hshift]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx ↦ ?_)
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hx
    have hx_box : x ∈ boxSet := by rw [boxSet_def, Set.mem_Icc]; exact ⟨hx.1.le, hx.2⟩
    have hx_not : -(x + Real.pi / 2) - Real.pi / 2 ∉ boxSet := by
      rw [boxSet_def, Set.mem_Icc, not_and_or]; exact Or.inl (by linarith [hx.1])
    dsimp [G, Fbox]
    rw [add_sub_cancel_right, Set.indicator_of_mem hx_box, Set.indicator_of_notMem hx_not,
      sub_zero]
  have hf_ae_zero : ⇑f =ᵐ[boxMeasure] 0 := by
    have h1 : (fun x ↦ ‖f x‖) =ᵐ[boxMeasure] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (memLp_one_iff_integrable.mp (hf_mem.mono_exponent (by norm_num))).norm).mp hf_norm_zero
    filter_upwards [h1] with x hx; exact norm_eq_zero.mp hx
  exact Lp.ext (hf_ae_zero.trans (Lp.coeFn_zero ℂ 2 boxMeasure).symm)

/-- The complete orthonormal Dirichlet Hilbert basis `{dirichletMode n}` of `BoxHilbert`. -/
def dirichletBoxBasis : HilbertBasis ℕ+ ℂ BoxHilbert :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_dirichletMode orthogonal_span_dirichletMode_eq_bot

/-- The underlying family of `dirichletBoxBasis` is `dirichletMode`. -/
@[simp]
theorem coe_dirichletBoxBasis : ⇑dirichletBoxBasis = dirichletMode :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

end Papers.arxiv_2502_14449

end

end
