module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaibo Tang, "A Selection of Distributions
   and Their Fourier Transforms with Applications in Magnetic Resonance Imaging",
   arXiv:2506.18638, https://arxiv.org/abs/2506.18638. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.Fourier.PoissonSummation
public import Papers.arxiv_2506_18638.SchwartzCriteria

import Mathlib.Analysis.PSeries

/-!
# The Dirac Comb and the Poisson Summation Formula

This module formalizes Section 3.5 of Kaibo Tang's note on tempered distributions and Fourier
transforms in magnetic resonance imaging:

1. **Dirac Comb as a Tempered Distribution (`main.tex:435-457`)**: summability of
   `∑_{n = -∞}^∞ (1 + |n|)^{-2}` (`summable_one_add_abs_sq_inv`), summability of `φ(n)` for
   `φ ∈ 𝓢(ℝ, ℂ)` (`diracComb_summable`), the explicit seminorm bound
   `‖∑' n : ℤ, φ n‖ ≤ C₂ * q₂(φ)` (`diracComb_bound`), construction of `diracComb : 𝓢'(ℝ, ℂ)`
   via `temperedDistributionOfBound`, and its series representation
   `diracComb φ = ∑' n : ℤ, TemperedDistribution.delta (n : ℝ) φ` (`diracComb_eq_tsum_delta`).
2. **Poisson Summation Formula (`main.tex:461-488`)**: identification of the `m`-th Fourier
   coefficient of the `1`-periodization `x ↦ ∑' n : ℤ, φ (x + n)` with `𝓕 φ m`
   (`periodized_fourier_coeff`), the full Poisson summation identity
   `∑' n : ℤ, φ (x + n) = ∑' n : ℤ, 𝓕 φ n * Complex.exp (2 * Real.pi * Complex.I * n * x)`
   (`poisson_summation`), and its evaluation at `x = 0` (`poisson_summation_zero`).
3. **Fourier Transform of the Dirac Comb (`main.tex:490-499`)**: invariance of the Dirac comb
   under the engineering Fourier transform, `fourierEng_diracComb : 𝓕 diracComb = diracComb`.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

open MeasureTheory Complex
open scoped FourierTransform SchwartzMap

namespace Papers.arxiv_2506_18638

public section

/-! ### Dirac Comb and Tempered Distribution Continuity (`main.tex:435-457`) -/

/-- Convergence of the `p = 2` lattice weight series `∑_{n = -∞}^∞ (1 + |n|)^{-2}`.

Source correspondence: Section 3.5 (`main.tex:454`). -/
theorem summable_one_add_abs_sq_inv :
    Summable (fun n : ℤ ↦ ((1 + |(n : ℝ)|) ^ 2)⁻¹) := by
  have hbase : Summable (fun n : ℤ ↦ if n = 0 then (1 : ℝ) else 1 / |(n : ℝ) + 0| ^ (2 : ℝ)) := by
    have h0 : Summable (fun n : ℤ ↦ 1 / |(n : ℝ) + 0| ^ (2 : ℝ)) :=
      (Real.summable_one_div_int_add_rpow 0 2).mpr one_lt_two
    refine h0.congr_cofinite ?_
    rw [Filter.EventuallyEq, Filter.eventually_cofinite]
    refine (Set.finite_singleton (0 : ℤ)).subset fun n hn ↦ ?_
    by_contra hne
    have hne' : n ≠ 0 := by simpa using hne
    exact hn (by simp [hne'])
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hbase
  by_cases hn : n = 0
  · subst hn
    simp
  · simp only [hn, ↓reduceIte, add_zero]
    have hpos : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
    have hle : |(n : ℝ)| ^ (2 : ℝ) ≤ (1 + |(n : ℝ)|) ^ 2 := by
      rw [Real.rpow_two]
      nlinarith
    rw [one_div]
    exact inv_anti₀ (by positivity) hle

/-- Pointwise weighted bound `(1 + |x|)^2 * ‖φ x‖ ≤ q₂(φ)` for `φ ∈ 𝓢(ℝ, ℂ)`. -/
theorem one_add_abs_sq_mul_norm_le_seminormQ (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    (1 + |x|) ^ 2 * ‖φ x‖ ≤ schwartzSeminormQ 1 2 (schwartzRealEquiv φ) := by
  have h := le_schwartzSeminormQ 1 2 (schwartzRealEquiv φ) (Nat.zero_le 2) (realEquivRn1 x)
  have hnorm : ‖realEquivRn1 x‖ = |x| := by
    rw [realEquivRn1.norm_map, Real.norm_eq_abs]
  have hval : ‖iteratedFDeriv ℝ 0 (schwartzRealEquiv φ) (realEquivRn1 x)‖ = ‖φ x‖ := by
    rw [norm_iteratedFDeriv_zero, schwartzRealEquiv_apply, realEquivRn1_apply]
    simp
  rwa [hnorm, hval] at h

/-- Every `φ ∈ 𝓢(ℝ, ℂ)` is summable over `ℤ`.

Source correspondence: Section 3.5 (`main.tex:448-456`). -/
theorem diracComb_summable (φ : 𝓢(ℝ, ℂ)) : Summable (fun n : ℤ ↦ φ n) := by
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_one_add_abs_sq_inv.mul_right (schwartzSeminormQ 1 2 (schwartzRealEquiv φ)))
  have hpos : (0 : ℝ) < (1 + |(n : ℝ)|) ^ 2 := by positivity
  calc
    ‖φ (n : ℝ)‖ = ((1 + |(n : ℝ)|) ^ 2)⁻¹ * ((1 + |(n : ℝ)|) ^ 2 * ‖φ (n : ℝ)‖) := by
      field_simp [hpos.ne']
    _ ≤ ((1 + |(n : ℝ)|) ^ 2)⁻¹ * schwartzSeminormQ 1 2 (schwartzRealEquiv φ) := by
      gcongr
      exact one_add_abs_sq_mul_norm_le_seminormQ φ (n : ℝ)

/-- Explicit `N = 2` seminorm bound for the Dirac comb pairing `∑' n : ℤ, φ n`:
`‖∑' n : ℤ, φ n‖ ≤ (∑' n : ℤ, (1 + |n|)^{-2}) * q₂(φ)`.

Source correspondence: Proposition in Section 3.5 (`main.tex:448-456`). -/
theorem diracComb_bound (φ : 𝓢(ℝ, ℂ)) :
    ‖∑' n : ℤ, φ n‖ ≤
      (∑' n : ℤ, ((1 + |(n : ℝ)|) ^ 2)⁻¹) * schwartzSeminormQ 1 2 (schwartzRealEquiv φ) := by
  calc
    ‖∑' n : ℤ, φ (n : ℝ)‖ ≤ ∑' n : ℤ, ‖φ (n : ℝ)‖ :=
      norm_tsum_le_tsum_norm (diracComb_summable φ).norm
    _ ≤ ∑' n : ℤ, ((1 + |(n : ℝ)|) ^ 2)⁻¹ * schwartzSeminormQ 1 2 (schwartzRealEquiv φ) := by
      refine Summable.tsum_le_tsum (fun n ↦ ?_) (diracComb_summable φ).norm
        (summable_one_add_abs_sq_inv.mul_right _)
      have hpos : (0 : ℝ) < (1 + |(n : ℝ)|) ^ 2 := by positivity
      calc
        ‖φ (n : ℝ)‖ = ((1 + |(n : ℝ)|) ^ 2)⁻¹ * ((1 + |(n : ℝ)|) ^ 2 * ‖φ (n : ℝ)‖) := by
          field_simp [hpos.ne']
        _ ≤ ((1 + |(n : ℝ)|) ^ 2)⁻¹ * schwartzSeminormQ 1 2 (schwartzRealEquiv φ) := by
          gcongr
          exact one_add_abs_sq_mul_norm_le_seminormQ φ (n : ℝ)
    _ = (∑' n : ℤ, ((1 + |(n : ℝ)|) ^ 2)⁻¹) * schwartzSeminormQ 1 2 (schwartzRealEquiv φ) :=
      tsum_mul_right

private noncomputable def diracCombLinearMap1D :
    𝓢(EuclideanSpace ℝ (Fin 1), ℂ) →ₗ[ℂ] ℂ where
  toFun ψ := ∑' n : ℤ, schwartzRealEquiv.symm ψ n
  map_add' ψ₁ ψ₂ := by
    have h1 := diracComb_summable (schwartzRealEquiv.symm ψ₁)
    have h2 := diracComb_summable (schwartzRealEquiv.symm ψ₂)
    simp only [map_add, add_apply]
    exact h1.tsum_add h2
  map_smul' c ψ := by
    have h1 := diracComb_summable (schwartzRealEquiv.symm ψ)
    simp only [map_smul, smul_apply, smul_eq_mul, RingHom.id_apply]
    exact h1.tsum_const_smul c

private theorem diracCombLinearMap1D_bound (ψ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    ‖diracCombLinearMap1D ψ‖ ≤
      (∑' n : ℤ, ((1 + |(n : ℝ)|) ^ 2)⁻¹) * schwartzSeminormQ 1 2 ψ := by
  have h := diracComb_bound (schwartzRealEquiv.symm ψ)
  rwa [schwartzRealEquiv.apply_symm_apply] at h

/-- The Dirac comb `Ш ∈ 𝓢'(ℝ, ℂ)` defined by `⟨Ш, φ⟩ = ∑' n : ℤ, φ n`, constructed as a
tempered distribution via Proposition `\ref{criterion}` (`temperedDistributionOfBound`).

Source correspondence: Definition & Proposition in Section 3.5 (`main.tex:435-457`). -/
noncomputable def diracComb : 𝓢'(ℝ, ℂ) :=
  temperedRealEquiv.symm
    (temperedDistributionOfBound diracCombLinearMap1D
      (tsum_nonneg fun _ ↦ by positivity) diracCombLinearMap1D_bound)

/-- Pointwise evaluation of `diracComb` on a Schwartz function `φ ∈ 𝓢(ℝ, ℂ)`. -/
@[simp]
theorem diracComb_apply (φ : 𝓢(ℝ, ℂ)) :
    diracComb φ = ∑' n : ℤ, φ n := by
  unfold diracComb
  rw [temperedRealEquiv_symm_apply, temperedDistributionOfBound_apply]
  change ∑' n : ℤ, schwartzRealEquiv.symm (schwartzRealEquiv φ) n = ∑' n : ℤ, φ n
  simp

/-- Expansion of `diracComb` as the lattice sum `∑' n : ℤ, δ_n` of shifted Dirac delta
distributions (`main.tex:438`).

Source correspondence: Definition in Section 3.5 (`main.tex:435-440`). -/
theorem diracComb_eq_tsum_delta (φ : 𝓢(ℝ, ℂ)) :
    diracComb φ = ∑' n : ℤ, TemperedDistribution.delta (n : ℝ) φ := by
  rw [diracComb_apply]
  refine tsum_congr fun n ↦ ?_
  rw [TemperedDistribution.delta_apply]

/-- Unconditional series convergence `HasSum (fun n : ℤ ↦ δ_n) Ш` in the weak-* topology of
`𝓢'(ℝ, ℂ)`.

Source correspondence: Definition in Section 3.5 (`main.tex:435-440`). -/
theorem hasSum_diracComb_delta :
    HasSum (fun n : ℤ ↦ TemperedDistribution.delta (n : ℝ)) diracComb := by
  rw [HasSum, PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
  intro φ
  have hs : HasSum (fun n : ℤ ↦ TemperedDistribution.delta (n : ℝ) φ) (diracComb φ) := by
    rw [diracComb_eq_tsum_delta]
    exact ((diracComb_summable φ).congr fun n ↦
      (TemperedDistribution.delta_apply (n : ℝ) φ).symm).hasSum
  rw [HasSum] at hs
  simpa [Finset.sum_apply] using hs

/-! ### Proposition `\ref{psf}`: Poisson Summation Formula (`main.tex:461-488`) -/

private theorem schwartz_compact_summable_addRight (φ : 𝓢(ℝ, ℂ))
    (K : TopologicalSpace.Compacts ℝ) :
    Summable fun n : ℤ ↦
      ‖((⟨φ, φ.continuous⟩ : C(ℝ, ℂ)).comp (ContinuousMap.addRight (n : ℝ))).restrict K‖ := by
  refine summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two) ?_
  exact (isBigO_norm_restrict_cocompact ⟨φ, φ.continuous⟩ (zero_lt_one.trans one_lt_two)
    (φ.isBigO_cocompact_rpow (-2)) K).comp_tendsto Int.tendsto_coe_cofinite

/-- The `m`-th Fourier coefficient of the `1`-periodization `x ↦ ∑' n : ℤ, φ (x + n)` equals
`𝓕 φ m`.

Source correspondence: Proof of Proposition `\ref{psf}` (`main.tex:479-487`). -/
theorem periodized_fourier_coeff (φ : 𝓢(ℝ, ℂ)) (m : ℤ) :
    ∫ x in (0 : ℝ)..1, (∑' n : ℤ, φ (x + n)) * Complex.exp (-2 * Real.pi * Complex.I * m * x) =
      𝓕 φ m := by
  let f : C(ℝ, ℂ) := ⟨φ, φ.continuous⟩
  have hf := schwartz_compact_summable_addRight φ
  have hcoeff := Real.fourierCoeff_tsum_comp_add hf m
  have hsum_fn :
      (∑' n : ℤ, f.comp (ContinuousMap.addRight (n : ℝ))) =
        fun x : ℝ ↦ ∑' n : ℤ, φ (x + n) := by
    ext x
    exact (ContinuousMap.tsum_apply (ContinuousMap.summable_of_locally_summable_norm hf) x).symm
  have hlhs :
      fourierCoeff (Function.Periodic.lift <| f.periodic_tsum_comp_add_zsmul 1) m =
        ∫ x in (0 : ℝ)..1,
          (∑' n : ℤ, φ (x + n)) * Complex.exp (-2 * Real.pi * Complex.I * m * x) := by
    simp_rw [fourierCoeff_eq_intervalIntegral _ m 0, div_one, one_smul, zero_add,
      Function.Periodic.lift_coe, zsmul_one, hsum_fn, fourier_coe_apply, smul_eq_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [mul_comm]
    congr 2
    push_cast
    ring
  rw [← hlhs, hcoeff, SchwartzMap.fourier_coe]
  rfl

/-- **Poisson summation formula**: for every `φ ∈ 𝓢(ℝ, ℂ)` and `x ∈ ℝ`,
`∑' n : ℤ, φ (x + n) = ∑' n : ℤ, 𝓕 φ n * Complex.exp (2 * Real.pi * Complex.I * n * x)`.

Source correspondence: Proposition `\ref{psf}` (`main.tex:461-465`). -/
theorem poisson_summation (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    ∑' n : ℤ, φ (x + n) =
      ∑' n : ℤ, 𝓕 φ n * Complex.exp (2 * Real.pi * Complex.I * n * x) := by
  rw [SchwartzMap.tsum_eq_tsum_fourier φ x]
  refine tsum_congr fun n ↦ ?_
  rw [fourier_coe_apply]
  congr 2
  push_cast
  ring

/-- Poisson summation formula evaluated at `x = 0`:
`∑' n : ℤ, φ n = ∑' n : ℤ, 𝓕 φ n`.

Source correspondence: Proposition `\ref{psf}`, specialized at `x = 0` (`main.tex:466-469`). -/
theorem poisson_summation_zero (φ : 𝓢(ℝ, ℂ)) :
    ∑' n : ℤ, φ n = ∑' n : ℤ, 𝓕 φ n := by
  simpa using poisson_summation φ 0

/-! ### Corollary: Fourier Transform of the Dirac Comb (`main.tex:490-499`) -/

/-- The Fourier transform of the Dirac comb under the engineering convention is the Dirac comb
itself: `𝓕 Ш = Ш`.

Source correspondence: Corollary in Section 3.5 (`main.tex:490-499`). -/
theorem fourierEng_diracComb : 𝓕 diracComb = diracComb := by
  ext φ
  rw [TemperedDistribution.fourier_apply, diracComb_apply, diracComb_apply]
  exact (poisson_summation_zero φ).symm

end

end Papers.arxiv_2506_18638
