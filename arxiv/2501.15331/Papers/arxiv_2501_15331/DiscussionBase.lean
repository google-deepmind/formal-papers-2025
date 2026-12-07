module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zexin Pan, Peter Kritzer, Takashi Goda,
   "$L_2$-approximation using median lattice algorithms", arXiv:2501.15331,
   https://arxiv.org/abs/2501.15331, DOI: https://doi.org/10.1007/s00365-026-09763-6. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15331.TestFunctions
public import Papers.arxiv_2501_15331.BudgetOptimization

/-!
# Benchmark Error Formulas, Failure Asymptotics, and Worst-Realization Bounds

Analytical `L_2`-error decompositions on periodic benchmark test functions, joint intended-domain
non-vacuity witnesses, strengthened asymptotic failure probability bounds and convergence of the
budget-minimizing parameter `korobovExpProdMinTau`, deterministic worst-realization bounds, and
mean-square error decomposition for the median rank-1 lattice algorithm (`arXiv:2501.15331v3`).

## Main declarations

- `Papers.arxiv_2501_15331.norm_toL2_sub_medianLatticeAlg_periodizedKinkKorobov_sq`,
  `Papers.arxiv_2501_15331.norm_toL2_sub_medianLatticeAlg_periodizedSmoothSinKorobov_sq`:
  closed-form Parseval `L_2` error identities on `periodizedKinkKorobov` and
  `periodizedSmoothSinKorobov`.
- `Papers.arxiv_2501_15331.intendedDomain_nonvacuity_periodizedKink_dim2`,
  `Papers.arxiv_2501_15331.intendedDomain_nonvacuity_periodizedKink_dim2_five_fourths`,
  `Papers.arxiv_2501_15331.intendedDomain_nonvacuity_periodizedSmoothSin_dim2`,
  `Papers.arxiv_2501_15331.intendedDomain_nonvacuity_periodizedSmoothSin_dim2_two`: joint
  non-vacuity.
- `Papers.arxiv_2501_15331.cast_ceil_div_two_of_odd`,
  `Papers.arxiv_2501_15331.failure_factor_le_delta_mul_pow`,
  `Papers.arxiv_2501_15331.medianLatticeAlg_error_sq_gt_prob_le_asym`,
  `Papers.arxiv_2501_15331.failure_base_le_of_nStar_max`,
  `Papers.arxiv_2501_15331.strictAntiOn_korobovExpProdMinTau_nat`,
  `Papers.arxiv_2501_15331.tendsto_korobovExpProdMinTau_atTop`,
  `Papers.arxiv_2501_15331.tendsto_korobovExpProdMinTau_four_exp_atTop`,
  `Papers.arxiv_2501_15331.tendsto_korobovExpProdMinTau_one_atTop`: strengthened super-polynomial
  failure bounds and asymptotic monotonicity and convergence of `korobovExpProdMinTau`.
- `Papers.arxiv_2501_15331.norm_toL2_sq_le_norm_sq`,
  `Papers.arxiv_2501_15331.norm_latticeFourierEstimator_korobov_sq_le`,
  `Papers.arxiv_2501_15331.norm_medianFourierEstimator_korobov_sq_le`,
  `Papers.arxiv_2501_15331.norm_toL2_sub_medianLatticeAlg_le_worstRealization`,
  `Papers.arxiv_2501_15331.norm_toL2_sub_medianLatticeAlg_le_sqrt_natCast`: deterministic error
  bounds.
- `Papers.arxiv_2501_15331.integral_norm_toL2_sub_medianLatticeAlg_sq_le`,
  `Papers.arxiv_2501_15331.randomizedApproxError_medianLatticeAlg_le`,
  `Papers.arxiv_2501_15331.randomizedApproxError_medianLatticeAlg_sq_le`: parametric mean-square
  and root-mean-square error bounds.

## Source correspondence

- `L2_approximation_median_lattice_v2.tex`:
  `\label{sec:numerics}`, `\label{eq:logderiative2}`.
-/

public section

open scoped BigOperators ENNReal Topology Papers.arxiv_2501_15331
open MeasureTheory ProbabilityTheory Set Filter QMC

namespace Papers.arxiv_2501_15331

/-! ### 1. Exact benchmark `L_2` error formulas and intended-domain non-vacuity -/

/-- Exact closed-form squared `L_2`-approximation error of `medianLatticeAlg` on the scaled
periodized kink function `periodizedKinkKorobov`. -/
theorem norm_toL2_sub_medianLatticeAlg_periodizedKinkKorobov_sq {R d : ℕ} (N : ℕ) (τ : ℝ)
    {α : ℝ} (hα₁ : 1 / 2 < α) (hα₂ : α < 3 / 2) {γ : Fin d → ℝ} (hγ : ∀ j, 0 < γ j)
    (ω : Fin R → (Fin d → ℕ) × (Fin d → ℝ)) :
    ‖KorobovSpace.toL2 (periodizedKinkKorobov hα₁ hα₂ hγ) -
        medianLatticeAlg N τ α γ ω (periodizedKinkKorobov hα₁ hα₂ hγ)‖ ^ 2 =
      1 - (∑ h ∈ korobovHyperbolicCross α γ (korobovNStar N τ α γ),
          ‖∏ j : Fin d, kinkCoeff1D (h j)‖ ^ 2) +
        ∑ h ∈ korobovHyperbolicCross α γ (korobovNStar N τ α γ),
          ‖medianFourierEstimator N ω (periodizedKinkFun d) h -
            ∏ j : Fin d, kinkCoeff1D (h j)‖ ^ 2 := by
  have hfn : ((periodizedKinkKorobov hα₁ hα₂ hγ : KorobovSpace d α γ) : (Fin d → ℝ) → ℂ) =
      periodizedKinkFun d := funext (periodizedKinkKorobov_apply hα₁ hα₂ hγ)
  rw [medianLatticeAlg_def, KorobovSpace.norm_toL2_sub_trigPolyLp_sq_eq_norm_sq_sub,
    norm_toL2_periodizedKinkKorobov, one_pow, hfn]; simp_rw [coeff_periodizedKinkKorobov]

/-- Exact closed-form squared `L_2`-approximation error of `medianLatticeAlg` on the periodized
smooth sine function `periodizedSmoothSinKorobov`. -/
theorem norm_toL2_sub_medianLatticeAlg_periodizedSmoothSinKorobov_sq {R d : ℕ} (N : ℕ) (τ : ℝ)
    {α : ℝ} (hα₁ : 1 / 2 < α) (hα₂ : α < 5 / 2) {γ : Fin d → ℝ} (hγ : ∀ j, 0 < γ j)
    (ω : Fin R → (Fin d → ℕ) × (Fin d → ℝ)) :
    ‖KorobovSpace.toL2 (periodizedSmoothSinKorobov hα₁ hα₂ hγ) -
        medianLatticeAlg N τ α γ ω (periodizedSmoothSinKorobov hα₁ hα₂ hγ)‖ ^ 2 =
      (1 / 160 - (2 * Real.pi ^ 2 - 3) / (64 * Real.pi ^ 4)) ^ d -
        (∑ h ∈ korobovHyperbolicCross α γ (korobovNStar N τ α γ),
          ‖∏ j : Fin d, smoothSinCoeff1D (h j)‖ ^ 2) +
        ∑ h ∈ korobovHyperbolicCross α γ (korobovNStar N τ α γ),
          ‖medianFourierEstimator N ω (periodizedSmoothSinFun d) h -
            ∏ j : Fin d, smoothSinCoeff1D (h j)‖ ^ 2 := by
  have hfn : ((periodizedSmoothSinKorobov hα₁ hα₂ hγ : KorobovSpace d α γ) : (Fin d → ℝ) → ℂ) =
      periodizedSmoothSinFun d := funext (periodizedSmoothSinKorobov_apply hα₁ hα₂ hγ)
  rw [medianLatticeAlg_def, KorobovSpace.norm_toL2_sub_trigPolyLp_sq_eq_norm_sq_sub,
    norm_toL2_periodizedSmoothSinKorobov_sq, hfn]; simp_rw [coeff_periodizedSmoothSinKorobov]

/-- Joint intended-domain non-vacuity for `periodizedKinkKorobov` in dimension `d = 2` with unit
weights `γ = 1` and confidence `99 / 100`: for any `α ∈ (1 / 2, 3 / 2)` and `0 < τ`, `f₁` has unit
`L_2` norm and `1 ≤ ‖f₁‖`, and there exist prime `N` and odd `R` simultaneously satisfying the
high-probability `L_2` bound on `f₁` and `IsEpsDeltaApprox` on the unit ball. -/
theorem intendedDomain_nonvacuity_periodizedKink_dim2 {α τ : ℝ}
    (hα : α ∈ Ioo (1 / 2 : ℝ) (3 / 2)) (hτ : 0 < τ) :
    let f₁ := periodizedKinkKorobov (γ := fun _ : Fin 2 ↦ 1) hα.1 hα.2 (fun _ ↦ zero_lt_one)
    ‖KorobovSpace.toL2 f₁‖ = 1 ∧ 1 ≤ ‖f₁‖ ∧ ∃ N R : ℕ, Nat.Prime N ∧ Odd R ∧
      (99 / 100 : ℝ) ≤ (medianLatticeMeasure R N 2).real {ω |
        ‖KorobovSpace.toL2 f₁ - medianLatticeAlg N τ α (fun _ ↦ 1) ω f₁‖ ^ 2 ≤
          korobovRateConst N τ (1 / 100) α * (‖f₁‖ ^ 2 / ((R * N : ℕ) : ℝ) ^ (2 * α)) *
            Real.exp (2 * α * τ⁻¹) *
            (korobovProdFactor τ α (fun _ : Fin 2 ↦ 1) (N : ℝ)) ^ (2 * α)} ∧
      IsEpsDeltaApprox α (fun _ : Fin 2 ↦ 1) (medianLatticeMeasure R N 2)
        (medianLatticeAlg N τ α (fun _ ↦ 1))
        (Real.sqrt (korobovRateConst N τ (1 / 100) α) * Real.exp (α * τ⁻¹) *
          (korobovProdFactor τ α (fun _ : Fin 2 ↦ 1) (N : ℝ)) ^ α / ((R * N : ℕ) : ℝ) ^ α)
        (1 / 100) := by
  have hγ : ∀ j : Fin 2, (fun _ : Fin 2 ↦ (1 : ℝ)) j ∈ Ioc 0 1 := fun _ ↦ ⟨zero_lt_one, le_rfl⟩
  have hδ : (1 / 100 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨N, R, -, hN, hR, -, -, herr⟩ :=
    exists_prime_odd_medianLatticeAlg_error_bound hα.1 hγ hτ hδ 0
  exact ⟨norm_toL2_periodizedKinkKorobov hα.1 hα.2 (fun _ ↦ zero_lt_one),
    one_le_norm_periodizedKinkKorobov hα.1 hα.2 (fun _ ↦ zero_lt_one), N, R, hN, hR,
    (by norm_num : (99 / 100 : ℝ) ≤ 1 - 1 / 100).trans (herr _),
    isEpsDeltaApprox_of_medianLatticeAlg_error_bound hα.1 hγ hN hR hτ hδ herr⟩

/-- Unconditional concrete specialization of `intendedDomain_nonvacuity_periodizedKink_dim2` at
`α = 5 / 4` and `τ = 1`. -/
theorem intendedDomain_nonvacuity_periodizedKink_dim2_five_fourths :
    let f₁ := periodizedKinkKorobov (α := 5 / 4) (γ := fun _ : Fin 2 ↦ 1)
      (by norm_num) (by norm_num) (fun _ ↦ zero_lt_one)
    ‖KorobovSpace.toL2 f₁‖ = 1 ∧ 1 ≤ ‖f₁‖ ∧ ∃ N R : ℕ, Nat.Prime N ∧ Odd R ∧
      (99 / 100 : ℝ) ≤ (medianLatticeMeasure R N 2).real {ω |
        ‖KorobovSpace.toL2 f₁ - medianLatticeAlg N 1 (5 / 4) (fun _ ↦ 1) ω f₁‖ ^ 2 ≤
          korobovRateConst N 1 (1 / 100) (5 / 4) *
            (‖f₁‖ ^ 2 / ((R * N : ℕ) : ℝ) ^ (2 * (5 / 4 : ℝ))) *
            Real.exp (2 * (5 / 4 : ℝ) * (1 : ℝ)⁻¹) *
            (korobovProdFactor 1 (5 / 4) (fun _ : Fin 2 ↦ 1) (N : ℝ)) ^ (2 * (5 / 4 : ℝ))} ∧
      IsEpsDeltaApprox (5 / 4) (fun _ : Fin 2 ↦ 1) (medianLatticeMeasure R N 2)
        (medianLatticeAlg N 1 (5 / 4) (fun _ ↦ 1))
        (Real.sqrt (korobovRateConst N 1 (1 / 100) (5 / 4)) * Real.exp ((5 / 4 : ℝ) * (1 : ℝ)⁻¹) *
          (korobovProdFactor 1 (5 / 4) (fun _ : Fin 2 ↦ 1) (N : ℝ)) ^ (5 / 4 : ℝ) /
          ((R * N : ℕ) : ℝ) ^ (5 / 4 : ℝ)) (1 / 100) :=
  intendedDomain_nonvacuity_periodizedKink_dim2 ⟨by norm_num, by norm_num⟩ zero_lt_one

/-- Joint intended-domain non-vacuity for `periodizedSmoothSinKorobov` in dimension `d = 2` with
unit weights `γ = 1` and confidence `99 / 100`: for any `α ∈ (1 / 2, 5 / 2)` and `0 < τ`, `f₂` has
strictly positive `L_2` and Korobov norms, and there exist prime `N` and odd `R` simultaneously
satisfying the high-probability `L_2` bound on `f₂` and `IsEpsDeltaApprox` on the unit ball. -/
theorem intendedDomain_nonvacuity_periodizedSmoothSin_dim2 {α τ : ℝ}
    (hα : α ∈ Ioo (1 / 2 : ℝ) (5 / 2)) (hτ : 0 < τ) :
    let f₂ := periodizedSmoothSinKorobov (γ := fun _ : Fin 2 ↦ 1) hα.1 hα.2 (fun _ ↦ zero_lt_one)
    0 < ‖KorobovSpace.toL2 f₂‖ ∧ 0 < ‖f₂‖ ∧ ∃ N R : ℕ, Nat.Prime N ∧ Odd R ∧
      (99 / 100 : ℝ) ≤ (medianLatticeMeasure R N 2).real {ω |
        ‖KorobovSpace.toL2 f₂ - medianLatticeAlg N τ α (fun _ ↦ 1) ω f₂‖ ^ 2 ≤
          korobovRateConst N τ (1 / 100) α * (‖f₂‖ ^ 2 / ((R * N : ℕ) : ℝ) ^ (2 * α)) *
            Real.exp (2 * α * τ⁻¹) *
            (korobovProdFactor τ α (fun _ : Fin 2 ↦ 1) (N : ℝ)) ^ (2 * α)} ∧
      IsEpsDeltaApprox α (fun _ : Fin 2 ↦ 1) (medianLatticeMeasure R N 2)
        (medianLatticeAlg N τ α (fun _ ↦ 1))
        (Real.sqrt (korobovRateConst N τ (1 / 100) α) * Real.exp (α * τ⁻¹) *
          (korobovProdFactor τ α (fun _ : Fin 2 ↦ 1) (N : ℝ)) ^ α / ((R * N : ℕ) : ℝ) ^ α)
        (1 / 100) := by
  intro f₂
  have hsq : 0 < ‖KorobovSpace.toL2 f₂‖ ^ 2 := by
    rw [norm_toL2_periodizedSmoothSinKorobov_sq, ← integral_unitCube_norm_periodizedSmoothSinFun_sq]
    exact integral_unitCube_norm_periodizedSmoothSinFun_sq_pos 2
  have hγ : ∀ j : Fin 2, (fun _ : Fin 2 ↦ (1 : ℝ)) j ∈ Ioc 0 1 := fun _ ↦ ⟨zero_lt_one, le_rfl⟩
  have hδ : (1 / 100 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨N, R, -, hN, hR, -, -, herr⟩ :=
    exists_prime_odd_medianLatticeAlg_error_bound hα.1 hγ hτ hδ 0
  exact ⟨by nlinarith [norm_nonneg (KorobovSpace.toL2 f₂)],
    norm_periodizedSmoothSinKorobov_pos hα.1 hα.2 (fun _ ↦ zero_lt_one), N, R, hN, hR,
    (by norm_num : (99 / 100 : ℝ) ≤ 1 - 1 / 100).trans (herr f₂),
    isEpsDeltaApprox_of_medianLatticeAlg_error_bound hα.1 hγ hN hR hτ hδ herr⟩

/-- Unconditional concrete specialization of `intendedDomain_nonvacuity_periodizedSmoothSin_dim2`
at `α = 2` and `τ = 1`. -/
theorem intendedDomain_nonvacuity_periodizedSmoothSin_dim2_two :
    let f₂ := periodizedSmoothSinKorobov (α := 2) (γ := fun _ : Fin 2 ↦ 1)
      (by norm_num) (by norm_num) (fun _ ↦ zero_lt_one)
    0 < ‖KorobovSpace.toL2 f₂‖ ∧ 0 < ‖f₂‖ ∧ ∃ N R : ℕ, Nat.Prime N ∧ Odd R ∧
      (99 / 100 : ℝ) ≤ (medianLatticeMeasure R N 2).real {ω |
        ‖KorobovSpace.toL2 f₂ - medianLatticeAlg N 1 2 (fun _ ↦ 1) ω f₂‖ ^ 2 ≤
          korobovRateConst N 1 (1 / 100) 2 * (‖f₂‖ ^ 2 / ((R * N : ℕ) : ℝ) ^ (2 * (2 : ℝ))) *
            Real.exp (2 * (2 : ℝ) * (1 : ℝ)⁻¹) *
            (korobovProdFactor 1 2 (fun _ : Fin 2 ↦ 1) (N : ℝ)) ^ (2 * (2 : ℝ))} ∧
      IsEpsDeltaApprox 2 (fun _ : Fin 2 ↦ 1) (medianLatticeMeasure R N 2)
        (medianLatticeAlg N 1 2 (fun _ ↦ 1))
        (Real.sqrt (korobovRateConst N 1 (1 / 100) 2) * Real.exp ((2 : ℝ) * (1 : ℝ)⁻¹) *
          (korobovProdFactor 1 2 (fun _ : Fin 2 ↦ 1) (N : ℝ)) ^ (2 : ℝ) /
          ((R * N : ℕ) : ℝ) ^ (2 : ℝ)) (1 / 100) :=
  intendedDomain_nonvacuity_periodizedSmoothSin_dim2 ⟨by norm_num, by norm_num⟩ zero_lt_one

/-! ### 2. Strengthened asymptotic failure probability bounds -/

/-- Real-valued ceiling identity `(⌈(R : ℝ) / 2⌉₊ : ℝ) = ((R : ℝ) + 1) / 2` for odd `R`. -/
lemma cast_ceil_div_two_of_odd {R : ℕ} (hR : Odd R) :
    (⌈(R : ℝ) / 2⌉₊ : ℝ) = ((R : ℝ) + 1) / 2 := by
  rw [nat_ceil_div_two_of_odd hR]
  obtain ⟨m, rfl⟩ := hR; rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega]; push_cast; ring

/-- Strengthened failure-factor bound: when `N` satisfies the threshold condition at `c = exp(-1)`
and odd `R` satisfies the logarithmic repetition lower bound, the union-bound failure factor is at
most `δ * (4 * exp 1 * (1 + τ) / (1 + τ * log N_*))^{⌈R / 2⌉₊}`. -/
theorem failure_factor_le_delta_mul_pow {d N R : ℕ} {τ α δ : ℝ} {γ : Fin d → ℝ}
    (hτ : 0 < τ) (hγ : ∀ j, 0 ≤ γ j) (hδ : 0 < δ) (hR : Odd R)
    (hN_cond : korobovProdFactor τ α γ (N : ℝ) *
      Real.exp ((4 * τ⁻¹ + 4) / Real.exp (-1)) + 1 ≤ (N : ℝ))
    (hR_lo : 2 * Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) + 2 * Real.log (δ⁻¹) - 1 ≤
      (R : ℝ)) :
    (1 + ((N : ℝ) - 1) / (1 + τ * Real.log (korobovNStar N τ α γ))) *
        (4 * (1 + τ) / (1 + τ * Real.log (korobovNStar N τ α γ))) ^ ⌈(R : ℝ) / 2⌉₊ ≤
      δ * (4 * Real.exp 1 * (1 + τ) /
        (1 + τ * Real.log (korobovNStar N τ α γ))) ^ ⌈(R : ℝ) / 2⌉₊ := by
  obtain ⟨hNstar, -, -, hq_le_c, -⟩ := less_than_c_of_exp_bound hτ hγ
    ⟨Real.exp_pos (-1), Real.exp_lt_one_iff.mpr (by norm_num)⟩ hN_cond
  have hN3 : 3 ≤ N := three_le_of_one_le_korobovNStar hτ hγ hNstar
  have hN1_nn : (0 : ℝ) ≤ (N : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ N))
  set D := 1 + τ * Real.log (korobovNStar N τ α γ)
  have hD_pos : 0 < D := by linarith [mul_nonneg hτ.le (Real.log_nonneg hNstar)]
  have h4_le : 4 / D ≤ Real.exp (-1) :=
    (div_le_div_of_nonneg_right (by linarith : (4 : ℝ) ≤ 4 * (1 + τ)) hD_pos.le).trans hq_le_c
  have h4e_le_D : 4 * Real.exp 1 ≤ D := by
    have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ hD_pos).mp h4_le) (Real.exp_pos 1).le
    rwa [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
  have hpref : 1 + ((N : ℝ) - 1) / D ≤ 1 + ((N : ℝ) - 1) / (4 * Real.exp 1) :=
    add_le_add_right (div_le_div_of_nonneg_left hN1_nn (by positivity) h4e_le_D) 1
  set A := 1 + ((N : ℝ) - 1) / (4 * Real.exp 1); set k := ⌈(R : ℝ) / 2⌉₊
  have hexp_le : A * δ⁻¹ ≤ (Real.exp 1) ^ k := by
    have h1 := Real.exp_le_exp.mpr
      (by rw [cast_ceil_div_two_of_odd hR]; linarith : Real.log A + Real.log (δ⁻¹) ≤ k)
    rwa [Real.exp_add, Real.exp_log (by positivity), Real.exp_log (inv_pos.mpr hδ),
      show Real.exp (k : ℝ) = (Real.exp 1) ^ k by rw [← Real.exp_nat_mul, mul_one]] at h1
  have hA_le : A ≤ δ * (Real.exp 1) ^ k := by
    have hmul := mul_le_mul_of_nonneg_left hexp_le hδ.le
    rwa [← mul_assoc, mul_comm δ A, mul_assoc, mul_inv_cancel₀ hδ.ne', mul_one] at hmul
  refine (mul_le_mul_of_nonneg_right (hpref.trans hA_le)
    (pow_nonneg (div_nonneg (by linarith) hD_pos.le) k)).trans_eq ?_
  rw [mul_assoc, ← mul_pow]; congr 2; ring

/-- Strengthened tail probability bound for `medianLatticeAlg` combining
`medianLatticeAlg_error_sq_gt_prob_le` with `failure_factor_le_delta_mul_pow`. -/
theorem medianLatticeAlg_error_sq_gt_prob_le_asym {d : ℕ} {α : ℝ} (hα : 1 / 2 < α)
    {γ : Fin d → ℝ} (hγ : ∀ j, γ j ∈ Ioc 0 1) {N R : ℕ} (hN : Nat.Prime N) (hR : Odd R)
    {τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) (hNstar₂ : korobovNStar N τ α γ < (N : ℝ) / 2)
    (hN_cond : korobovProdFactor τ α γ (N : ℝ) *
      Real.exp ((4 * τ⁻¹ + 4) / Real.exp (-1)) + 1 ≤ (N : ℝ))
    (hR_lo : 2 * Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) + 2 * Real.log (δ⁻¹) - 1 ≤
      (R : ℝ)) (f : KorobovSpace d α γ) :
    (medianLatticeMeasure R N d).real {ω | ‖f‖ ^ 2 / (korobovNStar N τ α γ) ^ (2 * α) *
        (2 * τ⁻¹ + 1 + 2 * (N : ℝ) / ((N : ℝ) - 1) * Real.log ((N : ℝ) - 1)) <
          ‖KorobovSpace.toL2 f - medianLatticeAlg N τ α γ ω f‖ ^ 2} ≤
      δ * (4 * Real.exp 1 * (1 + τ) /
        (1 + τ * Real.log (korobovNStar N τ α γ))) ^ ⌈(R : ℝ) / 2⌉₊ := by
  have hγ_nn : ∀ j, 0 ≤ γ j := fun j ↦ (hγ j).1.le
  have hNstar₁ := (less_than_c_of_exp_bound hτ hγ_nn
    ⟨Real.exp_pos (-1), Real.exp_lt_one_iff.mpr (by norm_num)⟩ hN_cond).1
  exact (medianLatticeAlg_error_sq_gt_prob_le hα hγ hN hR hτ hNstar₁ hNstar₂ f).trans
    (failure_factor_le_delta_mul_pow hτ hγ_nn hδ hR hN_cond hR_lo)

/-- Two-step upper bound on the asymptotic failure base when `τ ∈ [τ₀', τ₀]` maximizes `N_*`
relative to `τ₀`. -/
theorem failure_base_le_of_nStar_max {d N : ℕ} {α τ₀' τ τ₀ : ℝ} {γ : Fin d → ℝ}
    (hN : 2 ≤ N) (hγ : ∀ j, 0 ≤ γ j) (hτ₀' : 0 < τ₀') (hτ_lo : τ₀' ≤ τ) (hτ_hi : τ ≤ τ₀)
    (hmax : korobovNStar N τ₀ α γ ≤ korobovNStar N τ α γ)
    (hlog_pos : 0 < Real.log ((N : ℝ) - 1) - Real.log (korobovProdFactor τ₀ α γ (N : ℝ))) :
    4 * Real.exp 1 * (1 + τ) / (1 + τ * Real.log (korobovNStar N τ α γ)) ≤
        4 * Real.exp 1 * (1 + τ) /
          (1 + τ * Real.log ((N : ℝ) - 1) - τ * Real.log (korobovProdFactor τ₀ α γ (N : ℝ)) -
            τ * τ₀⁻¹) ∧
      4 * Real.exp 1 * (1 + τ) /
          (1 + τ * Real.log ((N : ℝ) - 1) - τ * Real.log (korobovProdFactor τ₀ α γ (N : ℝ)) -
            τ * τ₀⁻¹) ≤
        4 * Real.exp 1 * (τ₀'⁻¹ + 1) /
          (Real.log ((N : ℝ) - 1) - Real.log (korobovProdFactor τ₀ α γ (N : ℝ))) := by
  have hτ : 0 < τ := hτ₀'.trans_le hτ_lo; have hτ₀ : 0 < τ₀ := hτ.trans_le hτ_hi
  set Δ := Real.log ((N : ℝ) - 1) - Real.log (korobovProdFactor τ₀ α γ (N : ℝ))
  set M_den := 1 + τ * Real.log ((N : ℝ) - 1) -
    τ * Real.log (korobovProdFactor τ₀ α γ (N : ℝ)) - τ * τ₀⁻¹
  have hM_eq : M_den = 1 + τ * Real.log (korobovNStar N τ₀ α γ) := by
    have := inv_add_log_korobovNStar (α := α) hN hτ₀ hγ; dsimp only [M_den, Δ]; nlinarith
  have htau_div : τ * τ₀⁻¹ ≤ 1 :=
    (mul_le_mul_of_nonneg_right hτ_hi (inv_nonneg.mpr hτ₀.le)).trans_eq (mul_inv_cancel₀ hτ₀.ne')
  have hM_ge : τ * Δ ≤ M_den := by dsimp only [M_den, Δ]; linarith
  have hden_le : M_den ≤ 1 + τ * Real.log (korobovNStar N τ α γ) := by
    rw [hM_eq]; linarith [mul_le_mul_of_nonneg_left
      (Real.log_le_log (korobovNStar_pos hN hτ₀ hγ) hmax) hτ.le]
  refine ⟨div_le_div_of_nonneg_left (by positivity) ((mul_pos hτ hlog_pos).trans_le hM_ge)
    hden_le, ?_⟩
  have hstep1 : 4 * Real.exp 1 * (1 + τ) / M_den ≤ 4 * Real.exp 1 * (τ⁻¹ + 1) / Δ :=
    (div_le_div_of_nonneg_left (by positivity) (mul_pos hτ hlog_pos) hM_ge).trans_eq
      (by field_simp [hτ.ne', hlog_pos.ne'])
  have hinv_le : τ⁻¹ ≤ τ₀'⁻¹ := inv_anti₀ hτ₀' hτ_lo
  exact hstep1.trans (div_le_div_of_nonneg_right (by nlinarith [Real.exp_pos 1]) hlog_pos.le)

/-- Strict antitonicity of `N ↦ korobovExpProdMinTau K N α γ` over integers `N ≥ 2` when `1 ≤ d`,
`0 < K`, and `γ_j > 0`. -/
theorem strictAntiOn_korobovExpProdMinTau_nat {d : ℕ} (hd : 1 ≤ d) {K α : ℝ} (hK : 0 < K)
    {γ : Fin d → ℝ} (hγ : ∀ j, 0 < γ j) :
    StrictAntiOn (fun N : ℕ ↦ korobovExpProdMinTau K N α γ) (Set.Ici 2) := by
  intro N₁ hN₁ N₂ hN₂ hlt
  have hN₁_ge2 : 2 ≤ N₁ := hN₁
  have hN₂_ge2 : 2 ≤ N₂ := hN₂
  set τ₁ := korobovExpProdMinTau K N₁ α γ
  set τ₂ := korobovExpProdMinTau K N₂ α γ
  obtain ⟨hτ₁_pos, hτ₁_eq, -⟩ := korobovExpProdMinTau_spec (α := α) hd hN₁_ge2 hK hγ
  obtain ⟨hτ₂_pos, hτ₂_eq, -⟩ := korobovExpProdMinTau_spec (α := α) hd hN₂_ge2 hK hγ
  have hlog₁_pos : 0 < Real.log (N₁ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N₁))
  have hlog_lt : Real.log (N₁ : ℝ) < Real.log (N₂ : ℝ) :=
    Real.log_lt_log (by exact_mod_cast (by omega : 0 < N₁)) (by exact_mod_cast hlt)
  have hlog₂_pos : 0 < Real.log (N₂ : ℝ) := hlog₁_pos.trans hlog_lt
  have hterm_lt : ∀ j : Fin d,
      (2 * (γ j) ^ (1 / (2 * α)) * τ₁ * Real.log (N₁ : ℝ)) /
        (1 + 2 * (γ j) ^ (1 / (2 * α)) * (1 + τ₁ * Real.log (N₁ : ℝ))) <
      (2 * (γ j) ^ (1 / (2 * α)) * τ₁ * Real.log (N₂ : ℝ)) /
        (1 + 2 * (γ j) ^ (1 / (2 * α)) * (1 + τ₁ * Real.log (N₂ : ℝ))) := fun j ↦ by
    let b : ℝ := 2 * (γ j) ^ (1 / (2 * α))
    let a : ℝ := 1 + b
    have hb_pos : 0 < b := mul_pos two_pos (Real.rpow_pos_of_pos (hγ j) _)
    have ha_pos : 0 < a := by dsimp only [a]; linarith
    have hx_lt : b * τ₁ * Real.log (N₁ : ℝ) < b * τ₁ * Real.log (N₂ : ℝ) :=
      mul_lt_mul_of_pos_left hlog_lt (mul_pos hb_pos hτ₁_pos)
    have hd₁ : 1 + b * (1 + τ₁ * Real.log (N₁ : ℝ)) = a + b * τ₁ * Real.log (N₁ : ℝ) := by
      dsimp only [a]; ring
    have hd₂ : 1 + b * (1 + τ₁ * Real.log (N₂ : ℝ)) = a + b * τ₁ * Real.log (N₂ : ℝ) := by
      dsimp only [a]; ring
    change (b * τ₁ * Real.log (N₁ : ℝ)) / (1 + b * (1 + τ₁ * Real.log (N₁ : ℝ))) <
      (b * τ₁ * Real.log (N₂ : ℝ)) / (1 + b * (1 + τ₁ * Real.log (N₂ : ℝ)))
    rw [hd₁, hd₂, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hdiff : (b * τ₁ * Real.log (N₂ : ℝ)) * (a + b * τ₁ * Real.log (N₁ : ℝ)) -
        (b * τ₁ * Real.log (N₁ : ℝ)) * (a + b * τ₁ * Real.log (N₂ : ℝ)) =
      a * (b * τ₁ * Real.log (N₂ : ℝ) - b * τ₁ * Real.log (N₁ : ℝ)) := by ring
    linarith [hdiff, mul_pos ha_pos (sub_pos.mpr hx_lt)]
  have hld_lt : korobovExpProdLogDeriv K N₁ α γ τ₁ < korobovExpProdLogDeriv K N₂ α γ τ₁ := by
    rw [korobovExpProdLogDeriv_def, korobovExpProdLogDeriv_def]
    exact add_lt_add_right (Finset.sum_lt_sum (fun j _ ↦ (hterm_lt j).le)
      ⟨⟨0, hd⟩, Finset.mem_univ _, hterm_lt ⟨0, hd⟩⟩) (-K / τ₁)
  rw [hτ₁_eq, ← hτ₂_eq] at hld_lt
  by_contra hle; push Not at hle
  linarith [(strictMonoOn_korobovExpProdLogDeriv hd hN₂_ge2 hK (α := α) hγ).monotoneOn
    hτ₁_pos hτ₂_pos hle]

/-- Asymptotic convergence `korobovExpProdMinTau K N α γ → K / d` as `N → ∞` when `1 ≤ d`,
`0 < K`, and `γ_j > 0`. -/
theorem tendsto_korobovExpProdMinTau_atTop {d : ℕ} (hd : 1 ≤ d) {K α : ℝ} (hK : 0 < K)
    {γ : Fin d → ℝ} (hγ : ∀ j, 0 < γ j) :
    Tendsto (fun N : ℕ ↦ korobovExpProdMinTau K N α γ) atTop (𝓝 (K / (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have huniv : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  let τ_ε : ℝ := K / (d : ℝ) + ε / 2
  have hτ_gt : K / (d : ℝ) < τ_ε := by dsimp only [τ_ε]; linarith
  have hτ_pos : 0 < τ_ε := (div_pos hK hd_pos).trans hτ_gt
  let r : ℝ := K / ((d : ℝ) * τ_ε)
  have hr_lt1 : r < 1 := by
    rw [div_lt_one (mul_pos hd_pos hτ_pos), mul_comm]
    exact (div_lt_iff₀ hd_pos).mp hτ_gt
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt1
  let thresh : Fin d → ℝ := fun j ↦
    (r * (1 + 2 * (γ j) ^ (1 / (2 * α)))) / (2 * (γ j) ^ (1 / (2 * α)) * τ_ε * (1 - r))
  let M : ℝ := Finset.univ.sup' huniv thresh
  refine ⟨max 2 (⌈Real.exp M⌉₊ + 1), fun N hN ↦ ?_⟩
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hexp_lt : Real.exp M < (N : ℝ) := by
    have hcast : ((⌈Real.exp M⌉₊ + 1 : ℕ) : ℝ) ≤ (N : ℝ) :=
      by exact_mod_cast (le_max_right _ _).trans hN
    push_cast at hcast; linarith [Nat.le_ceil (Real.exp M)]
  have hM_lt_log : M < Real.log (N : ℝ) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos M) hexp_lt
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hterm_gt : ∀ j : Fin d,
      r < (2 * (γ j) ^ (1 / (2 * α)) * τ_ε * Real.log (N : ℝ)) /
        (1 + 2 * (γ j) ^ (1 / (2 * α)) * (1 + τ_ε * Real.log (N : ℝ))) := fun j ↦ by
    let c : ℝ := 2 * (γ j) ^ (1 / (2 * α)) * τ_ε
    let a : ℝ := 1 + 2 * (γ j) ^ (1 / (2 * α))
    have hc_pos : 0 < c := mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos (hγ j) _)) hτ_pos
    have ha_pos : 0 < a := by have := Real.rpow_nonneg (hγ j).le (1 / (2 * α)); positivity
    have hth_lt : (r * a) / (c * (1 - r)) < Real.log (N : ℝ) :=
      (Finset.le_sup' thresh (Finset.mem_univ j)).trans_lt hM_lt_log
    have hmul := (div_lt_iff₀ (mul_pos hc_pos h1r_pos)).mp hth_lt
    have hden : 1 + 2 * (γ j) ^ (1 / (2 * α)) * (1 + τ_ε * Real.log (N : ℝ)) =
        a + c * Real.log (N : ℝ) := by dsimp only [a, c]; ring
    change r < (c * Real.log (N : ℝ)) /
      (1 + 2 * (γ j) ^ (1 / (2 * α)) * (1 + τ_ε * Real.log (N : ℝ)))
    rw [hden, lt_div_iff₀ (by positivity)]
    have hid : Real.log (N : ℝ) * (c * (1 - r)) =
        c * Real.log (N : ℝ) - r * c * Real.log (N : ℝ) := by ring
    linarith [hmul, hid]
  have hsum_gt : K / τ_ε < ∑ j : Fin d,
      (2 * (γ j) ^ (1 / (2 * α)) * τ_ε * Real.log (N : ℝ)) /
        (1 + 2 * (γ j) ^ (1 / (2 * α)) * (1 + τ_ε * Real.log (N : ℝ))) := by
    have hconst : (∑ _j : Fin d, r) = K / τ_ε := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      dsimp only [r]; field_simp [hd_pos.ne', hτ_pos.ne']
    exact hconst ▸ Finset.sum_lt_sum (fun j _ ↦ (hterm_gt j).le)
      ⟨⟨0, hd⟩, Finset.mem_univ _, hterm_gt ⟨0, hd⟩⟩
  have hld_pos : 0 < korobovExpProdLogDeriv K N α γ τ_ε := by
    rw [korobovExpProdLogDeriv_def, neg_div]; linarith
  obtain ⟨hτN_pos, hτN_eq, hτN_gt⟩ := korobovExpProdMinTau_spec (α := α) hd hN2 hK hγ
  have hτN_lt : korobovExpProdMinTau K N α γ < τ_ε := by
    by_contra hge; push Not at hge
    linarith [(strictMonoOn_korobovExpProdLogDeriv hd hN2 hK (α := α) hγ).monotoneOn
      hτ_pos hτN_pos hge]
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hτN_gt)]
  dsimp only [τ_ε] at hτN_lt; linarith

/-- Asymptotic convergence `korobovExpProdMinTau (4 * exp 1) N α γ → 4 * exp 1 / d` as `N → ∞`
for `1 ≤ d` and `γ_j > 0`. -/
theorem tendsto_korobovExpProdMinTau_four_exp_atTop {d : ℕ} (hd : 1 ≤ d) {α : ℝ}
    {γ : Fin d → ℝ} (hγ : ∀ j, 0 < γ j) :
    Tendsto (fun N : ℕ ↦ korobovExpProdMinTau (4 * Real.exp 1) N α γ)
      atTop (𝓝 (4 * Real.exp 1 / (d : ℝ))) :=
  tendsto_korobovExpProdMinTau_atTop hd (by positivity) hγ

/-- Asymptotic convergence `korobovExpProdMinTau 1 N α γ → 1 / d` as `N → ∞` for `1 ≤ d` and
`γ_j > 0`. -/
theorem tendsto_korobovExpProdMinTau_one_atTop {d : ℕ} (hd : 1 ≤ d) {α : ℝ}
    {γ : Fin d → ℝ} (hγ : ∀ j, 0 < γ j) :
    Tendsto (fun N : ℕ ↦ korobovExpProdMinTau 1 N α γ) atTop (𝓝 (1 / (d : ℝ))) :=
  tendsto_korobovExpProdMinTau_atTop hd zero_lt_one hγ

/-! ### 3. Deterministic `L_2` norm, estimator, and worst-realization bounds -/

/-- Squared `L_2` norm dominance `‖toL2 f‖^2 ≤ ‖f‖^2` on `KorobovSpace d α γ`. -/
theorem norm_toL2_sq_le_norm_sq {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} (f : KorobovSpace d α γ) :
    ‖KorobovSpace.toL2 f‖ ^ 2 ≤ ‖f‖ ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (KorobovSpace.norm_toL2_le f) 2

/-- Deterministic uniform bound on any single shifted lattice Fourier estimator for
`f : KorobovSpace d α γ`. -/
theorem norm_latticeFourierEstimator_korobov_sq_le {d : ℕ} {α : ℝ} (hα : 1 / 2 < α)
    {γ : Fin d → ℝ} (hγ : ∀ j, 0 < γ j) (f : KorobovSpace d α γ) (N : ℕ)
    (z : Fin d → ℕ) (Δ : Fin d → ℝ) (h : Fin d → ℤ) :
    ‖latticeFourierEstimator N z Δ f h‖ ^ 2 ≤
      ‖f‖ ^ 2 * ∏ j : Fin d, (1 + 2 * γ j * realZeta (2 * α)) := by
  have hf_series : ∀ x : Fin d → ℝ, (f : (Fin d → ℝ) → ℂ) x = ∑' l : Fin d → ℤ,
      f.coeff l * Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (l j : ℂ) * (x j : ℂ)) :=
    fun x ↦ by simp_rw [KorobovSpace.apply_eq_tsum, fourierBasisFun_def]
  have hest := norm_latticeFourierEstimator_sq_le N hf_series (korobovProdWeight_pos α γ)
    (KorobovSpace.summable_norm_coeff_sq_mul_korobovProdWeight f)
    (summable_inv_korobovProdWeight hα hγ) z Δ h
  rw [← KorobovSpace.norm_sq_eq_tsum_coeff f] at hest
  exact hest.trans
    (mul_le_mul_of_nonneg_left (tsum_inv_korobovProdWeight_le_prod_zeta hα hγ) (sq_nonneg ‖f‖))

/-- Deterministic uniform bound on `medianFourierEstimator` for odd `R` and any sample realization
`ω`. -/
theorem norm_medianFourierEstimator_korobov_sq_le {R d : ℕ} (hR : Odd R) {α : ℝ} (hα : 1 / 2 < α)
    {γ : Fin d → ℝ} (hγ : ∀ j, 0 < γ j) (f : KorobovSpace d α γ) (N : ℕ)
    (ω : Fin R → (Fin d → ℕ) × (Fin d → ℝ)) (h : Fin d → ℤ) :
    ‖medianFourierEstimator N ω f h‖ ^ 2 ≤
      ‖f‖ ^ 2 * ∏ j : Fin d, (1 + 2 * γ j * realZeta (2 * α)) := by
  rw [medianFourierEstimator_def]
  exact norm_complexSampleMedian_sq_le hR fun r ↦
    norm_latticeFourierEstimator_korobov_sq_le hα hγ f N (ω r).1 (ω r).2 h
private lemma norm_trigPolyLp_sq {d : ℕ} (A : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    ‖trigPolyLp A c‖ ^ 2 = ∑ h ∈ A, ‖c h‖ ^ 2 := by
  simpa using KorobovSpace.norm_toL2_sub_trigPolyLp_sq (0 : KorobovSpace d 1 (fun _ ↦ 1)) A c

/-- Deterministic worst-realization `L_2`-approximation error bound for `medianLatticeAlg` in terms
of `|𝒜_d(N_*)|`. -/
theorem norm_toL2_sub_medianLatticeAlg_le_worstRealization {R d : ℕ} (hR : Odd R) {α : ℝ}
    (hα : 1 / 2 < α) {γ : Fin d → ℝ} (hγ : ∀ j, 0 < γ j) (N : ℕ) (τ : ℝ)
    (ω : Fin R → (Fin d → ℕ) × (Fin d → ℝ)) (f : KorobovSpace d α γ) :
    ‖KorobovSpace.toL2 f - medianLatticeAlg N τ α γ ω f‖ ≤
      ‖f‖ * (1 + Real.sqrt (((korobovHyperbolicCross α γ (korobovNStar N τ α γ)).card : ℝ) *
        ∏ j : Fin d, (1 + 2 * γ j * realZeta (2 * α)))) := by
  set A := korobovHyperbolicCross α γ (korobovNStar N τ α γ)
  set P := ∏ j : Fin d, (1 + 2 * γ j * realZeta (2 * α))
  have hP_pos : 0 < P := Finset.prod_pos fun j _ ↦ by
    have := hγ j; have := realZeta_pos (by linarith : 1 < 2 * α); positivity
  have halg_sq : ‖medianLatticeAlg N τ α γ ω f‖ ^ 2 ≤ (A.card : ℝ) * (‖f‖ ^ 2 * P) := by
    rw [medianLatticeAlg_def, norm_trigPolyLp_sq]
    exact (Finset.sum_le_sum fun h _ ↦
      norm_medianFourierEstimator_korobov_sq_le hR hα hγ f N ω h).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
  have halg_le : ‖medianLatticeAlg N τ α γ ω f‖ ≤ ‖f‖ * Real.sqrt ((A.card : ℝ) * P) :=
    le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith)
      (mul_nonneg (norm_nonneg f) (Real.sqrt_nonneg _))
  exact (norm_sub_le _ _).trans
    ((add_le_add (KorobovSpace.norm_toL2_le f) halg_le).trans_eq (by ring))

/-- Worst-realization `L_2`-approximation error bound with `|𝒜_d(N_*)|` bounded by `N`. -/
theorem norm_toL2_sub_medianLatticeAlg_le_sqrt_natCast {R d : ℕ} (hR : Odd R) {α : ℝ}
    (hα : 1 / 2 < α) {γ : Fin d → ℝ} (hγ : ∀ j, γ j ∈ Ioc 0 1) {N : ℕ} {τ : ℝ}
    (hτ : 0 < τ) (hNstar : 1 ≤ korobovNStar N τ α γ)
    (ω : Fin R → (Fin d → ℕ) × (Fin d → ℝ)) (f : KorobovSpace d α γ) :
    ‖KorobovSpace.toL2 f - medianLatticeAlg N τ α γ ω f‖ ≤
      ‖f‖ * (1 + Real.sqrt ((N : ℝ) * ∏ j : Fin d, (1 + 2 * γ j * realZeta (2 * α)))) := by
  have hP_nn : 0 ≤ ∏ j : Fin d, (1 + 2 * γ j * realZeta (2 * α)) := Finset.prod_nonneg fun j _ ↦ by
    have := (hγ j).1; have := realZeta_pos (by linarith : 1 < 2 * α); positivity
  have hcard := card_korobovHyperbolicCross_korobovNStar_le_natCast (by linarith) hγ hτ hNstar
  exact (norm_toL2_sub_medianLatticeAlg_le_worstRealization hR hα (fun j ↦ (hγ j).1) N τ ω f).trans
    (mul_le_mul_of_nonneg_left
      (add_le_add_right (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hcard hP_nn)) 1)
      (norm_nonneg f))

/-! ### 4. Randomized `L_2`-approximation mean-square decomposition -/

private lemma integral_le_of_good_event {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ ω, 0 ≤ g ω)
    {B_good B_worst : ℝ} (hB_good : 0 ≤ B_good) (hg_le : ∀ ω, g ω ≤ B_worst) :
    ∫ ω, g ω ∂μ ≤ B_good + μ.real {ω | B_good < g ω} * B_worst := by
  let S : Set Ω := {ω | B_good < g ω}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const hg_meas
  have hg_int : Integrable g μ := Integrable.of_bound hg_meas.aestronglyMeasurable B_worst
    (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hg_nn ω)]; exact hg_le ω)
  have hind_int : Integrable (S.indicator fun _ ↦ B_worst) μ :=
    (integrable_const B_worst).indicator hS_meas
  have hpt : ∀ ω, g ω ≤ B_good + S.indicator (fun _ ↦ B_worst) ω := fun ω ↦ by
    by_cases hω : ω ∈ S
    · rw [indicator_of_mem hω]; linarith [hg_le ω]
    · rw [indicator_of_notMem hω, add_zero]; exact not_lt.mp hω
  refine (integral_mono hg_int (Integrable.add (integrable_const B_good) hind_int) hpt).trans_eq ?_
  change (∫ ω, B_good + S.indicator (fun _ ↦ B_worst) ω ∂μ) = _
  rw [integral_add (integrable_const B_good) hind_int, integral_const, probReal_univ, one_smul,
    integral_indicator_const B_worst hS_meas, smul_eq_mul]
private lemma korobovRateConst_nonneg_of_upper {N R : ℕ} {τ δ α : ℝ} (hN : 2 ≤ N) (hR : 1 ≤ R)
    (hτ : 0 < τ) (hR_hi : (R : ℝ) ≤
      2 * Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) + 2 * Real.log (δ⁻¹) + 1) :
    0 ≤ korobovRateConst N τ δ α := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  rw [korobovRateConst_def]
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _)
    (Real.rpow_nonneg (by linarith) _)) (add_nonneg (add_nonneg (by positivity) zero_le_one)
      (mul_nonneg (div_nonneg (by linarith) (by linarith)) (Real.log_nonneg (by linarith))))

/-- Parametric mean-square `L_2` error bound on the Korobov unit ball, splitting the expectation
into the high-probability good event and the super-polynomially rare worst-realization
complement. -/
theorem integral_norm_toL2_sub_medianLatticeAlg_sq_le {d : ℕ} {α : ℝ} (hα : 1 / 2 < α)
    {γ : Fin d → ℝ} (hγ : ∀ j, γ j ∈ Ioc 0 1) {N R : ℕ} (hN : Nat.Prime N) (hR : Odd R)
    {τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) (hNstar₂ : korobovNStar N τ α γ < (N : ℝ) / 2)
    (hN_cond : korobovProdFactor τ α γ (N : ℝ) *
      Real.exp ((4 * τ⁻¹ + 4) / Real.exp (-1)) + 1 ≤ (N : ℝ))
    (hR_lo : 2 * Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) + 2 * Real.log (δ⁻¹) - 1 ≤
      (R : ℝ))
    (hR_hi : (R : ℝ) ≤
      2 * Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) + 2 * Real.log (δ⁻¹) + 1)
    {f : KorobovSpace d α γ} (hf : ‖f‖ ≤ 1) :
    ∫ ω, ‖KorobovSpace.toL2 f - medianLatticeAlg N τ α γ ω f‖ ^ 2 ∂medianLatticeMeasure R N d ≤
      korobovRateConst N τ δ α / ((R * N : ℕ) : ℝ) ^ (2 * α) *
          Real.exp (2 * α * τ⁻¹) * (korobovProdFactor τ α γ (N : ℝ)) ^ (2 * α) +
        δ * (4 * Real.exp 1 * (1 + τ) /
            (1 + τ * Real.log (korobovNStar N τ α γ))) ^ ⌈(R : ℝ) / 2⌉₊ *
          (1 + Real.sqrt ((N : ℝ) * ∏ j : Fin d, (1 + 2 * γ j * realZeta (2 * α)))) ^ 2 := by
  let _ : Fact (Nat.Prime N) := ⟨hN⟩; have hγ_nn : ∀ j, 0 ≤ γ j := fun j ↦ (hγ j).1.le
  have hNstar₁ := (less_than_c_of_exp_bound hτ hγ_nn
    ⟨Real.exp_pos (-1), Real.exp_lt_one_iff.mpr (by norm_num)⟩ hN_cond).1
  have hC_nn := korobovRateConst_nonneg_of_upper (α := α) hN.two_le
    (Nat.succ_le_of_lt hR.pos) hτ hR_hi
  have hP_pos := korobovProdFactor_pos (α := α) hτ.le hγ_nn (L := (N : ℝ))
    (by exact_mod_cast hN.one_le)
  have hM_pos : (0 : ℝ) < ((R * N : ℕ) : ℝ) ^ (2 * α) :=
    Real.rpow_pos_of_pos (by exact_mod_cast Nat.mul_pos hR.pos hN.pos) _
  set B_good := korobovRateConst N τ δ α / ((R * N : ℕ) : ℝ) ^ (2 * α) *
    Real.exp (2 * α * τ⁻¹) * (korobovProdFactor τ α γ (N : ℝ)) ^ (2 * α)
  have hB_good_nn : 0 ≤ B_good := mul_nonneg (mul_nonneg (div_nonneg hC_nn hM_pos.le)
    (Real.exp_pos _).le) (Real.rpow_nonneg hP_pos.le _)
  set W := 1 + Real.sqrt ((N : ℝ) * ∏ j : Fin d, (1 + 2 * γ j * realZeta (2 * α)))
  have hW_nn : 0 ≤ W := by dsimp only [W]; positivity
  have hpt_worst : ∀ ω : Fin R → (Fin d → ℕ) × (Fin d → ℝ),
      ‖KorobovSpace.toL2 f - medianLatticeAlg N τ α γ ω f‖ ^ 2 ≤ W ^ 2 := fun ω ↦
    pow_le_pow_left₀ (norm_nonneg _)
      ((norm_toL2_sub_medianLatticeAlg_le_sqrt_natCast hR hα hγ hτ hNstar₁ ω f).trans
        ((mul_le_mul_of_nonneg_right hf hW_nn).trans_eq (one_mul W))) 2
  have hBf_le : ‖f‖ ^ 2 / (korobovNStar N τ α γ) ^ (2 * α) *
      (2 * τ⁻¹ + 1 + 2 * (N : ℝ) / ((N : ℝ) - 1) * Real.log ((N : ℝ) - 1)) ≤ B_good := by
    refine (rate_bound_le_korobovRateConst ((by norm_num : (0 : ℝ) < 1 / 2).trans hα) hγ_nn
      hN.two_le (Nat.succ_le_of_lt hR.pos) hτ hR_hi f).trans ?_; dsimp only [B_good]
    have hsq1 : ‖f‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg f]
    have hdiv_le : korobovRateConst N τ δ α * (‖f‖ ^ 2 / ((R * N : ℕ) : ℝ) ^ (2 * α)) ≤
        korobovRateConst N τ δ α / ((R * N : ℕ) : ℝ) ^ (2 * α) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by nlinarith) hM_pos.le
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hdiv_le (Real.exp_pos _).le) (Real.rpow_nonneg hP_pos.le _)
  have hprob_le : (medianLatticeMeasure R N d).real
      {ω | B_good < ‖KorobovSpace.toL2 f - medianLatticeAlg N τ α γ ω f‖ ^ 2} ≤
      δ * (4 * Real.exp 1 * (1 + τ) /
        (1 + τ * Real.log (korobovNStar N τ α γ))) ^ ⌈(R : ℝ) / 2⌉₊ :=
    (measureReal_mono (fun _ hω ↦ hBf_le.trans_lt hω) (measure_ne_top _ _)).trans
      (medianLatticeAlg_error_sq_gt_prob_le_asym hα hγ hN hR hτ hδ hNstar₂ hN_cond hR_lo f)
  exact (integral_le_of_good_event
    (measurable_norm_toL2_sub_medianLatticeAlg_sq N τ hα (fun j ↦ (hγ j).1) f)
    (fun _ ↦ sq_nonneg _) hB_good_nn hpt_worst).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right hprob_le (sq_nonneg W)) B_good)

/-- Parametric root-mean-square `randomizedApproxError` upper bound for `medianLatticeAlg`. -/
theorem randomizedApproxError_medianLatticeAlg_le {d : ℕ} {α : ℝ} (hα : 1 / 2 < α)
    {γ : Fin d → ℝ} (hγ : ∀ j, γ j ∈ Ioc 0 1) {N R : ℕ} (hN : Nat.Prime N) (hR : Odd R)
    {τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) (hNstar₂ : korobovNStar N τ α γ < (N : ℝ) / 2)
    (hN_cond : korobovProdFactor τ α γ (N : ℝ) *
      Real.exp ((4 * τ⁻¹ + 4) / Real.exp (-1)) + 1 ≤ (N : ℝ))
    (hR_lo : 2 * Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) + 2 * Real.log (δ⁻¹) - 1 ≤ (R : ℝ))
    (hR_hi : (R : ℝ) ≤
      2 * Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) + 2 * Real.log (δ⁻¹) + 1) :
    randomizedApproxError α γ (medianLatticeMeasure R N d) (medianLatticeAlg N τ α γ) ≤
      Real.sqrt (korobovRateConst N τ δ α / ((R * N : ℕ) : ℝ) ^ (2 * α) *
          Real.exp (2 * α * τ⁻¹) * (korobovProdFactor τ α γ (N : ℝ)) ^ (2 * α) +
        δ * (4 * Real.exp 1 * (1 + τ) /
            (1 + τ * Real.log (korobovNStar N τ α γ))) ^ ⌈(R : ℝ) / 2⌉₊ *
          (1 + Real.sqrt ((N : ℝ) * ∏ j : Fin d, (1 + 2 * γ j * realZeta (2 * α)))) ^ 2) := by
  have hRHS_nn := (integral_nonneg fun _ ↦ sq_nonneg _).trans
    (integral_norm_toL2_sub_medianLatticeAlg_sq_le hα hγ hN hR hτ hδ hNstar₂
      hN_cond hR_lo hR_hi (f := 0) (by simp))
  refine randomizedApproxError_le_of_forall_sq_le (Real.sqrt_nonneg _) fun f hf ↦ ?_
  rw [Real.sq_sqrt hRHS_nn]
  exact integral_norm_toL2_sub_medianLatticeAlg_sq_le hα hγ hN hR hτ hδ hNstar₂
    hN_cond hR_lo hR_hi hf

/-- Squared parametric `randomizedApproxError` upper bound for `medianLatticeAlg`. -/
theorem randomizedApproxError_medianLatticeAlg_sq_le {d : ℕ} {α : ℝ} (hα : 1 / 2 < α)
    {γ : Fin d → ℝ} (hγ : ∀ j, γ j ∈ Ioc 0 1) {N R : ℕ} (hN : Nat.Prime N) (hR : Odd R)
    {τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) (hNstar₂ : korobovNStar N τ α γ < (N : ℝ) / 2)
    (hN_cond : korobovProdFactor τ α γ (N : ℝ) *
      Real.exp ((4 * τ⁻¹ + 4) / Real.exp (-1)) + 1 ≤ (N : ℝ))
    (hR_lo : 2 * Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) + 2 * Real.log (δ⁻¹) - 1 ≤ (R : ℝ))
    (hR_hi : (R : ℝ) ≤
      2 * Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) + 2 * Real.log (δ⁻¹) + 1) :
    (randomizedApproxError α γ (medianLatticeMeasure R N d) (medianLatticeAlg N τ α γ)) ^ 2 ≤
      korobovRateConst N τ δ α / ((R * N : ℕ) : ℝ) ^ (2 * α) *
          Real.exp (2 * α * τ⁻¹) * (korobovProdFactor τ α γ (N : ℝ)) ^ (2 * α) +
        δ * (4 * Real.exp 1 * (1 + τ) /
            (1 + τ * Real.log (korobovNStar N τ α γ))) ^ ⌈(R : ℝ) / 2⌉₊ *
          (1 + Real.sqrt ((N : ℝ) * ∏ j : Fin d, (1 + 2 * γ j * realZeta (2 * α)))) ^ 2 := by
  have hRHS_nn := (integral_nonneg fun _ ↦ sq_nonneg _).trans
    (integral_norm_toL2_sub_medianLatticeAlg_sq_le hα hγ hN hR hτ hδ hNstar₂
      hN_cond hR_lo hR_hi (f := 0) (by simp))
  exact (pow_le_pow_left₀ (randomizedApproxError_nonneg _ _ _ _)
    (randomizedApproxError_medianLatticeAlg_le hα hγ hN hR hτ hδ hNstar₂ hN_cond hR_lo hR_hi)
    2).trans_eq (Real.sq_sqrt hRHS_nn)

end Papers.arxiv_2501_15331
