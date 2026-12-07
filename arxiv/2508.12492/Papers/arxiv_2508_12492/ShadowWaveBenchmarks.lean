module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Nedeljkov, Sanja Ružičić,
   "Spherically symmetric collapsing solution in the form of shadow wave", arXiv:2508.12492,
   https://arxiv.org/abs/2508.12492. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12492.ShadowWaveTheorems
public import Papers.arxiv_2508_12492.SelfSimilarExistence
public import Papers.arxiv_2508_12492.SelfSimilarBounds
public import Mathlib.Analysis.InnerProductSpace.Calculus

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Shadow Wave Joint Benchmarks and Genuine-Carrier Counterexamples

Provides concrete non-vacuity benchmarks for the repaired shadow wave and self-similar collapse
theorems together with machine-checked genuine-carrier counterexamples for every erratum
in Nedeljkov and Ružičić (`arXiv:2508.12492v1`, `Gravitational_collapse_HE_v2.tex`):

1. **Concrete smooth compactly supported test functions on `ℝ³ × (0, ∞)`**:
   - `testFnMass` (`φ_mass ≥ 0`, `φ_mass(0, t) = 1` on `[5/4, 11/4]`, supported in
     `B̄(0, 2) × [1, 3]`) and `testFnMom` (`φ_mom(x, t) = x₀ φ_mass(x, t)` with
     `∂_{x₀} φ_mom(0, t) = φ_mass(0, t)`).
2. **Joint non-vacuity benchmarks**:
   - `benchmark_thm_sdw_radSys_homologous`: joint instantiation of `thm_sdw_radSys` for `A ∈ {0, 1}`
     on `(homologousRho, homologousU)` with `α(t) = t⁻³`, `(ν = 2, β = -1)` and `(ν = 1, β = 0)`.
   - `benchmark_thm_sdw_distributional_homologous`: joint instantiation of
     `thm_sdw_distributional_of_assum56` in the intermediate viscous regime `ν = 3 / 2`.
   - `benchmark_thm_sdw0_isothermal`: joint instantiation of `thm_sdw0_repaired` and
     `thm_sdw0_distributional` on the singular isothermal sphere `(isothermalSphereRho, 0)` with
     genuine `O(ε⁻²)` outer density blowup.
   - `benchmark_selfSimilar_radSys_collapse`: joint instantiation of
     `exists_selfSimilar_radSys_collapse_sol`, `thm_main_anl_of_small_d1`, and
     `collapseInit_spacetime_values` for both `A = 0` and `A = 1`.
3. **Genuine-carrier counterexamples (`README.md#formalization-notes` witnesses)**:
   - `threeDNSP_half_factor_mismatch`: explicit witness `(ρ = 1, u = r²)` proving that the `1/2`
     stress coefficient in Eq. `\label{3Dmodel}` (`cVisc = 1`) differs from Eq. `\label{rad_sys}`
     (`cVisc = 2`) by `4 ≠ 0`.
   - `disproof_thm_sdw_and_sdw0_mass`: refutes the unedited `ν = 1` mass law
     `(t/3) α'(t) + α(t)(1 - β(t)) = 0` in `\label{thm:sdw}` and `\label{thm:sdw0}` on the exact
     solution `(homologousRho, homologousU)` with `α(t) = t⁻⁶` and `β(t) = -1`.
   - `disproof_thm_sdw_momentum_nu_one`: refutes `O(ε)` momentum convergence (`IsApproxWeakSol`) at
     `ν = 1` for every `cVisc ≠ 0` (including `cVisc = 2` and `cVisc = 1`) when `β = -1` and
     `α(t) = t⁻³` on `(homologousRho, homologousU)`.
   - `disproof_sdw0_half_power_not_bigO_id`: sharpness check proving `ε^(1/2) ≠ O(ε)`.
   - `disproof_ode_at_W_eq_neg_one_missing_A`: explicit witness at `A = 0, b = 1` refuting the
     omitted `A` coefficient in `-H(b) / 2` in the Proposition proof at line 1082.

## Main declarations

- `Papers.arxiv_2508_12492.testFnMass`, `Papers.arxiv_2508_12492.testFnMom`
- `Papers.arxiv_2508_12492.benchmark_thm_sdw_radSys_homologous`
- `Papers.arxiv_2508_12492.benchmark_thm_sdw_distributional_homologous`
- `Papers.arxiv_2508_12492.benchmark_thm_sdw0_isothermal`
- `Papers.arxiv_2508_12492.benchmark_selfSimilar_radSys_collapse`
- `Papers.arxiv_2508_12492.threeDNSP_half_factor_mismatch`
- `Papers.arxiv_2508_12492.disproof_thm_sdw_and_sdw0_mass`
- `Papers.arxiv_2508_12492.disproof_thm_sdw_momentum_nu_one`
- `Papers.arxiv_2508_12492.disproof_sdw0_half_power_not_bigO_id`
- `Papers.arxiv_2508_12492.disproof_ode_at_W_eq_neg_one_missing_A`

## Source correspondence

Corresponds to `Gravitational_collapse_HE_v2.tex` Sections 1–3:
- Benchmarks instantiating `\label{thm:sdw}`, and
  `\label{thm:main_anl}` on exact PDE and self-similar solutions.
- Counterexamples documenting errata in lines 179 vs 196, 330–332, 381, 423–424, 486–500,
  542–550, and 1082.

## Formalization Notes

All five Section 1–3 source discrepancies (alongside
`CollapseCounterexample.disproof_thm_main_anl` for
`\label{thm:main_anl}`) are directly proved and refuted here on genuine PDE/ODE witnesses.
-/

namespace Papers.arxiv_2508_12492

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology Asymptotics
open scoped Real ENNReal Distributions

/-! ### 1. Explicit Smooth Compactly Supported Test Functions -/

section TestFunctions

/-- Nonnegative smooth test function `φ_mass ∈ 𝓓(ℝ³ × (0, ∞), ℝ)` equal to `1` on
`{0} × [5/4, 11/4]` and supported in `closedBall 0 2 × [1, 3] ⊆ closedBall 0 2 × (1/2, 4)`. -/
@[expose] def testFnMass : 𝓓(spacetimeDomain, ℝ) where
  toFun p := Real.smoothTransition (2 - inner ℝ p.1 p.1) *
    (Real.smoothTransition (4 * (p.2 - 1)) * Real.smoothTransition (4 * (3 - p.2)))
  contDiff' :=
    let fstN : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ p.1) := contDiff_fst
    let sndN : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ p.2) := contDiff_snd
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
      (contDiff_const.sub (fstN.inner ℝ fstN))).mul
      (((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
        (contDiff_const.mul (sndN.sub contDiff_const))).mul
       ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
        (contDiff_const.mul (contDiff_const.sub sndN))))
  hasCompactSupport' := by
    have hK : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 ×ˢ Set.Icc (1 : ℝ) 3) :=
      (isCompact_closedBall 0 2).prod isCompact_Icc
    refine HasCompactSupport.of_support_subset_isCompact hK fun p hp ↦ ?_
    by_contra hnot
    rw [Set.mem_prod, mem_closedBall_zero_iff, Set.mem_Icc] at hnot
    apply hp
    by_cases hx : ‖p.1‖ ≤ 2
    · have ht : ¬ (1 ≤ p.2 ∧ p.2 ≤ 3) := fun h ↦ hnot ⟨hx, h⟩
      rcases lt_or_ge p.2 1 with h1 | h1
      · have hz : Real.smoothTransition (4 * (p.2 - 1)) = 0 :=
          Real.smoothTransition.zero_of_nonpos (by linarith)
        simp [hz]
      · have h3 : 3 < p.2 := lt_of_not_ge fun hle ↦ ht ⟨h1, hle⟩
        have hz : Real.smoothTransition (4 * (3 - p.2)) = 0 :=
          Real.smoothTransition.zero_of_nonpos (by linarith)
        simp [hz]
    · have hgt : 2 < ‖p.1‖ := lt_of_not_ge hx
      have hsq : 4 < ‖p.1‖ ^ 2 := by nlinarith
      have hz : Real.smoothTransition (2 - inner ℝ p.1 p.1) = 0 := by
        rw [real_inner_self_eq_norm_sq]
        exact Real.smoothTransition.zero_of_nonpos (by linarith)
      dsimp only
      rw [hz, zero_mul]
  tsupport_subset' := by
    have hK : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 ×ˢ Set.Icc (1 : ℝ) 3) :=
      (isCompact_closedBall 0 2).prod isCompact_Icc
    have hts : tsupport (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
        Real.smoothTransition (2 - inner ℝ p.1 p.1) *
          (Real.smoothTransition (4 * (p.2 - 1)) * Real.smoothTransition (4 * (3 - p.2)))) ⊆
        closedBall 0 2 ×ˢ Set.Icc 1 3 := by
      refine closure_minimal (fun p hp ↦ ?_) hK.isClosed
      by_contra hnot
      rw [Set.mem_prod, mem_closedBall_zero_iff, Set.mem_Icc] at hnot
      apply hp
      by_cases hx : ‖p.1‖ ≤ 2
      · have ht : ¬ (1 ≤ p.2 ∧ p.2 ≤ 3) := fun h ↦ hnot ⟨hx, h⟩
        rcases lt_or_ge p.2 1 with h1 | h1
        · have hz : Real.smoothTransition (4 * (p.2 - 1)) = 0 :=
            Real.smoothTransition.zero_of_nonpos (by linarith)
          simp [hz]
        · have h3 : 3 < p.2 := lt_of_not_ge fun hle ↦ ht ⟨h1, hle⟩
          have hz : Real.smoothTransition (4 * (3 - p.2)) = 0 :=
            Real.smoothTransition.zero_of_nonpos (by linarith)
          simp [hz]
      · have hgt : 2 < ‖p.1‖ := lt_of_not_ge hx
        have hsq : 4 < ‖p.1‖ ^ 2 := by nlinarith
        have hz : Real.smoothTransition (2 - inner ℝ p.1 p.1) = 0 := by
          rw [real_inner_self_eq_norm_sq]
          exact Real.smoothTransition.zero_of_nonpos (by linarith)
        dsimp only
        rw [hz, zero_mul]
    intro p hp
    exact lt_of_lt_of_le zero_lt_one (hts hp).2.1

/-- Smooth odd-in-`x₀` test function `φ_mom(x, t) = x₀ φ_mass(x, t)` in `𝓓(ℝ³ × (0, ∞), ℝ)`. -/
@[expose] def testFnMom : 𝓓(spacetimeDomain, ℝ) where
  toFun p := inner ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) p.1 * testFnMass p
  contDiff' :=
    (contDiff_const.inner ℝ
      (contDiff_fst (E := EuclideanSpace ℝ (Fin 3)) (F := ℝ)
        (n := ((⊤ : ℕ∞) : WithTop ℕ∞)))).mul testFnMass.contDiff
  hasCompactSupport' := testFnMass.hasCompactSupport.mul_left
  tsupport_subset' := Set.Subset.trans
    (tsupport_mul_subset_right
      (f := fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
        inner ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) p.1)
      (g := testFnMass))
    testFnMass.tsupport_subset

theorem testFnMass_apply (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    testFnMass p = Real.smoothTransition (2 - inner ℝ p.1 p.1) *
      (Real.smoothTransition (4 * (p.2 - 1)) * Real.smoothTransition (4 * (3 - p.2))) := rfl

theorem testFnMom_apply (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    testFnMom p = p.1.ofLp 0 * testFnMass p := by
  change inner ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) p.1 * testFnMass p = _
  simp [EuclideanSpace.inner_single_left]

theorem tsupport_testFnMass_subset :
    (tsupport testFnMass : Set (EuclideanSpace ℝ (Fin 3) × ℝ)) ⊆
      closedBall 0 2 ×ˢ Set.Ioo (1 / 2 : ℝ) 4 := by
  have hK : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 ×ˢ Set.Icc (1 : ℝ) 3) :=
    (isCompact_closedBall 0 2).prod isCompact_Icc
  have hts : (tsupport testFnMass : Set (EuclideanSpace ℝ (Fin 3) × ℝ)) ⊆
      closedBall 0 2 ×ˢ Set.Icc 1 3 := by
    refine closure_minimal (fun p hp ↦ ?_) hK.isClosed
    by_contra hnot
    rw [Set.mem_prod, mem_closedBall_zero_iff, Set.mem_Icc] at hnot
    apply hp
    rw [testFnMass_apply]
    by_cases hx : ‖p.1‖ ≤ 2
    · have ht : ¬ (1 ≤ p.2 ∧ p.2 ≤ 3) := fun h ↦ hnot ⟨hx, h⟩
      rcases lt_or_ge p.2 1 with h1 | h1
      · have hz : Real.smoothTransition (4 * (p.2 - 1)) = 0 :=
          Real.smoothTransition.zero_of_nonpos (by linarith)
        simp [hz]
      · have h3 : 3 < p.2 := lt_of_not_ge fun hle ↦ ht ⟨h1, hle⟩
        have hz : Real.smoothTransition (4 * (3 - p.2)) = 0 :=
          Real.smoothTransition.zero_of_nonpos (by linarith)
        simp [hz]
    · have hgt : 2 < ‖p.1‖ := lt_of_not_ge hx
      have hsq : 4 < ‖p.1‖ ^ 2 := by nlinarith
      have hz : Real.smoothTransition (2 - inner ℝ p.1 p.1) = 0 := by
        rw [real_inner_self_eq_norm_sq]
        exact Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [hz, zero_mul]
  intro p hp
  have hp' := hts hp
  exact ⟨hp'.1, lt_of_lt_of_le (by norm_num) hp'.2.1, lt_of_le_of_lt hp'.2.2 (by norm_num)⟩

theorem tsupport_testFnMom_subset :
    (tsupport testFnMom : Set (EuclideanSpace ℝ (Fin 3) × ℝ)) ⊆
      closedBall 0 2 ×ˢ Set.Ioo (1 / 2 : ℝ) 4 := by
  have hsub : (tsupport testFnMom : Set (EuclideanSpace ℝ (Fin 3) × ℝ)) ⊆ tsupport testFnMass := by
    have heq : (testFnMom : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) =
        fun p ↦ p.1.ofLp 0 * testFnMass p := funext testFnMom_apply
    rw [heq]
    exact tsupport_mul_subset_right
      (f := fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ p.1.ofLp 0) (g := testFnMass)
  exact hsub.trans tsupport_testFnMass_subset

theorem testFnMass_nonneg (p : EuclideanSpace ℝ (Fin 3) × ℝ) : 0 ≤ testFnMass p := by
  rw [testFnMass_apply]
  exact mul_nonneg (Real.smoothTransition.nonneg _)
    (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))

theorem testFnMass_zero_eq_one {t : ℝ} (ht : t ∈ Set.Icc (5 / 4 : ℝ) (11 / 4)) :
    testFnMass (0, t) = 1 := by
  rw [testFnMass_apply, inner_zero_left, sub_zero,
    Real.smoothTransition.one_of_one_le (by norm_num),
    Real.smoothTransition.one_of_one_le (by linarith [ht.1]),
    Real.smoothTransition.one_of_one_le (by linarith [ht.2])]
  ring

theorem fderiv_testFnMom_zero (t : ℝ) :
    fderiv ℝ testFnMom (0, t) (EuclideanSpace.single 0 1, 0) = testFnMass (0, t) := by
  let L₀ : (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0).comp (ContinuousLinearMap.fst ℝ _ _)
  have hM : DifferentiableAt ℝ testFnMass (0, t) :=
    (testFnMass.contDiff.differentiable (by simp)) (0, t)
  have hderiv : HasFDerivAt testFnMom
      (L₀ (0, t) • fderiv ℝ testFnMass (0, t) + testFnMass (0, t) • L₀) (0, t) :=
    (L₀.hasFDerivAt.mul hM.hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun p ↦ by simp [L₀, testFnMom_apply])
  rw [hderiv.fderiv]
  have hL0 : L₀ (0, t) = 0 := by simp [L₀]
  have hL1 : L₀ (EuclideanSpace.single 0 (1 : ℝ), (0 : ℝ)) = 1 := by simp [L₀]
  simp [hL0, hL1]

private lemma intervalIntegral_pos_of_Icc_lower {f : ℝ → ℝ} {c : ℝ}
    (hf_cont : ContinuousOn f (Set.Icc (1 / 2 : ℝ) 4))
    (hf_nn : ∀ t ∈ Set.Icc (1 / 2 : ℝ) 4, 0 ≤ f t)
    (hc_pos : 0 < c) (hf_lb : ∀ t ∈ Set.Icc (5 / 4 : ℝ) (11 / 4), c ≤ f t) :
    0 < ∫ t in (1 / 2 : ℝ)..4, f t := by
  have hint1 : IntervalIntegrable f volume (1 / 2 : ℝ) (5 / 4) :=
    (hf_cont.mono (Set.Icc_subset_Icc_right (by norm_num))).intervalIntegrable_of_Icc
      (by norm_num)
  have hint2 : IntervalIntegrable f volume (5 / 4 : ℝ) (11 / 4) :=
    (hf_cont.mono (Set.Icc_subset_Icc (by norm_num) (by norm_num))).intervalIntegrable_of_Icc
      (by norm_num)
  have hint3 : IntervalIntegrable f volume (11 / 4 : ℝ) 4 :=
    (hf_cont.mono (Set.Icc_subset_Icc_left (by norm_num))).intervalIntegrable_of_Icc
      (by norm_num)
  have hint12 : IntervalIntegrable f volume (1 / 2 : ℝ) (11 / 4) := hint1.trans hint2
  have hsplit : ∫ t in (1 / 2 : ℝ)..4, f t =
      ((∫ t in (1 / 2 : ℝ)..(5 / 4), f t) + ∫ t in (5 / 4 : ℝ)..(11 / 4), f t) +
        ∫ t in (11 / 4 : ℝ)..4, f t := by
    rw [intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
      intervalIntegral.integral_add_adjacent_intervals hint12 hint3]
  have h1 : 0 ≤ ∫ t in (1 / 2 : ℝ)..(5 / 4), f t := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦
      hf_nn t ⟨ht.1, ht.2.trans (by norm_num)⟩
  have h3 : 0 ≤ ∫ t in (11 / 4 : ℝ)..4, f t := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦
      hf_nn t ⟨(by norm_num : (1 / 2 : ℝ) ≤ 11 / 4).trans ht.1, ht.2⟩
  have h2 : c * (3 / 2 : ℝ) ≤ ∫ t in (5 / 4 : ℝ)..(11 / 4), f t := by
    have hconst : ∫ _t in (5 / 4 : ℝ)..(11 / 4), c = c * (3 / 2 : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst]
    exact intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const hint2 hf_lb
  have hc32 : 0 < c * (3 / 2 : ℝ) := mul_pos hc_pos (by norm_num)
  linarith

theorem integral_testFnMass_pos :
    0 < ∫ t in (1 / 2 : ℝ)..4, testFnMass (0, t) := by
  refine intervalIntegral_pos_of_Icc_lower
    (testFnMass.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    (fun t _ ↦ testFnMass_nonneg (0, t)) zero_lt_one
    fun t ht ↦ (testFnMass_zero_eq_one ht).ge

theorem integral_inv_pow_four_testFnMass_pos :
    0 < ∫ t in (1 / 2 : ℝ)..4, (t ^ 4)⁻¹ * testFnMass (0, t) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ (t ^ 4)⁻¹ * testFnMass (0, t)) (Set.Icc (1 / 2 : ℝ) 4) :=
    ((continuousOn_pow 4).inv₀ fun t ht ↦ pow_ne_zero 4 (by linarith [ht.1])).mul
      (testFnMass.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  refine intervalIntegral_pos_of_Icc_lower (c := (4 ^ 4 : ℝ)⁻¹) hcont (fun t ht ↦ by
      have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
      exact mul_nonneg (inv_nonneg.mpr (pow_nonneg ht_pos.le 4)) (testFnMass_nonneg (0, t)))
    (by norm_num) (fun t ht ↦ ?_)
  rw [testFnMass_zero_eq_one ht, mul_one]
  exact (inv_le_inv₀ (by norm_num) (pow_pos (by linarith [ht.1]) 4)).mpr
    (pow_le_pow_left₀ (by linarith [ht.1]) (ht.2.trans (by norm_num)) 4)

end TestFunctions

/-! ### 2. Joint Non-Vacuity Benchmarks -/

section JointBenchmarks

private lemma contDiffOn_inv_cube :
    ContDiffOn ℝ 1 (fun t : ℝ ↦ (t ^ 3)⁻¹) (Set.Ioi 0) :=
  (contDiffOn_id.pow 3).inv fun t (ht : 0 < t) ↦ pow_ne_zero 3 ht.ne'

private lemma deriv_inv_cube_ode (t : ℝ) (ht : 0 < t) :
    (t / 3) * deriv (fun s : ℝ ↦ (s ^ 3)⁻¹) t + (t ^ 3)⁻¹ = 0 := by
  obtain ⟨hd, hode, _⟩ := coreMass_inv_cube_eq zero_lt_one ht
  rw [hd.deriv]
  exact hode

private lemma contDiffOn_homologousRho :
    ContDiffOn ℝ 1 (Function.uncurry homologousRho) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  have heq : Function.uncurry homologousRho = fun q : ℝ × ℝ ↦ 2 / (3 * q.2 ^ 2) := by
    ext ⟨r, t⟩; rfl
  rw [heq]
  exact contDiffOn_const.div (contDiffOn_const.mul (contDiffOn_snd.pow 2))
    fun q hq ↦ mul_ne_zero (by norm_num) (pow_ne_zero 2 hq.2.ne')

private lemma contDiffOn_homologousU :
    ContDiffOn ℝ 2 (Function.uncurry homologousU) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  have heq : Function.uncurry homologousU = fun q : ℝ × ℝ ↦ (2 * q.1) / (3 * q.2) := by
    ext ⟨r, t⟩; rfl
  rw [heq]
  exact (contDiffOn_const.mul contDiffOn_fst).div (contDiffOn_const.mul contDiffOn_snd)
    fun q hq ↦ mul_ne_zero (by norm_num) hq.2.ne'

private lemma continuousOn_gravityForce_homologous :
    ContinuousOn (Function.uncurry (radialGravityForce homologousRho))
      (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  have heq : Set.EqOn (Function.uncurry (radialGravityForce homologousRho))
      (fun q : ℝ × ℝ ↦ -(2 * q.1) / (9 * q.2 ^ 2)) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
    rintro ⟨r, t⟩ ⟨hr, _⟩
    change radialGravityForce homologousRho r t = _
    rw [radialGravityForce_def, gravityMass_homologous]
    field_simp [hr.ne']
  have hcont : ContinuousOn (fun q : ℝ × ℝ ↦ -(2 * q.1) / (9 * q.2 ^ 2))
      (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
    (continuousOn_const.mul continuousOn_fst).neg.div
      (continuousOn_const.mul (continuousOn_snd.pow 2))
      fun q hq ↦ mul_ne_zero (by norm_num) (pow_ne_zero 2 hq.2.ne')
  exact ContinuousOn.congr hcont heq

private lemma deriv_homologousU (r : ℝ) {t : ℝ} (_ht : 0 < t) :
    2 / (3 * t) = deriv (fun s ↦ homologousU s t) r := by
  have hd : HasDerivAt (fun s ↦ homologousU s t) (2 / (3 * t)) r := by
    refine (((hasDerivAt_id r).const_mul (2 / (3 * t))).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp [homologousU_def]; ring)
    ring
  exact hd.deriv.symm

private lemma homologousU_bigO_id :
    IsLocallyUniformlyBigO (fun eps t ↦ homologousU (eps * t) t) id := by
  intro a b ha _
  refine ⟨1, zero_lt_one, 1, zero_lt_one, fun eps heps t ht ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
  have heps_pos : 0 < eps := heps.1
  dsimp only
  rw [homologousU_def, id_eq, abs_of_pos heps_pos]
  have heq : 2 * (eps * t) / (3 * t) = (2 / 3) * eps := by field_simp [ht_pos.ne']
  rw [heq, abs_of_pos (by positivity)]
  linarith

private lemma homologousUr_bigO_one :
    IsLocallyUniformlyBigO (fun _eps t ↦ 2 / (3 * t)) (fun _ ↦ (1 : ℝ)) := by
  intro a _ ha _
  refine ⟨2 / (3 * a), by positivity, 1, zero_lt_one, fun _ _ t ht ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
  rw [abs_one, mul_one, abs_of_pos (by positivity)]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith [ht.1])

private lemma homologousRho_bigO_inv_eps :
    IsLocallyUniformlyBigO (fun eps t ↦ homologousRho (eps * t) t)
      (fun eps ↦ eps ^ (-1 : ℝ)) := by
  intro a _ ha _
  refine ⟨2 / (3 * a ^ 2), by positivity, 1, zero_lt_one, fun eps heps t ht ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
  have heps_pos : 0 < eps := heps.1
  have heps_le1 : eps ≤ 1 := heps.2.le
  dsimp only
  rw [homologousRho_def, abs_of_pos (by positivity),
    abs_of_pos (Real.rpow_pos_of_pos heps_pos (-1))]
  have h1 : 2 / (3 * t ^ 2) ≤ 2 / (3 * a ^ 2) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ha.le ht.1 2) (by norm_num))
  have hinv : 1 ≤ eps ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one]
    exact (one_le_inv₀ heps_pos).mpr heps_le1
  calc 2 / (3 * t ^ 2) ≤ 2 / (3 * a ^ 2) * 1 := by linarith
    _ ≤ 2 / (3 * a ^ 2) * eps ^ (-1 : ℝ) := mul_le_mul_of_nonneg_left hinv (by positivity)

/-- Joint non-vacuity benchmark for `\label{thm:sdw}` (`thm_sdw_radSys`) on the exact radial
Navier–Stokes–Poisson homologous solution `(homologousRho, homologousU)` with `α(t) = t⁻³` and
either `(ν = 2, β(t) = -1)` or `(ν = 1, β(t) = 0)`, for both `A = 0` and `A = 1`. -/
theorem benchmark_thm_sdw_radSys_homologous (A : ℝ) (hA : A = 0 ∨ A = 1) :
    ((∀ t > 0, Tendsto (fun eps : ℝ ↦ (t ^ 3)⁻¹ * eps ^ (-3 : ℝ)) (𝓝[>] 0) atTop ∧
        Tendsto (fun eps : ℝ ↦ homologousRho (eps * t) t / ((t ^ 3)⁻¹ * eps ^ (-3 : ℝ)))
          (𝓝[>] 0) (𝓝 0)) ∧
      IsApproxWeakSol (fun eps φ ↦ weakMassResidual (fun t ↦ (t ^ 3)⁻¹ * eps ^ (-3 : ℝ))
        (fun _ ↦ (-1) * eps ^ (2 : ℝ)) homologousRho homologousU eps φ) ∧
      (∀ i : Fin 3, IsApproxWeakSol (fun eps φ ↦ sdwCanonicalMomResidual 2 A
        (fun t ↦ (t ^ 3)⁻¹ * eps ^ (-3 : ℝ)) (fun _ ↦ (-1) * eps ^ (2 : ℝ))
        homologousRho homologousU (fun _ t ↦ 2 / (3 * t)) eps i φ))) ∧
    (IsApproxWeakSol (fun eps φ ↦ weakMassResidual (fun t ↦ (t ^ 3)⁻¹ * eps ^ (-3 : ℝ))
        (fun _ ↦ (0 : ℝ) * eps ^ (1 : ℝ)) homologousRho homologousU eps φ) ∧
      (∀ i : Fin 3, IsApproxWeakSol (fun eps φ ↦ sdwCanonicalMomResidual 2 A
        (fun t ↦ (t ^ 3)⁻¹ * eps ^ (-3 : ℝ)) (fun _ ↦ (0 : ℝ) * eps ^ (1 : ℝ))
        homologousRho homologousU (fun _ t ↦ 2 / (3 * t)) eps i φ))) := by
  have hsol : radSys_A A homologousRho homologousU {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
    radSys_A_iff.mpr ⟨hA, isRadialNSPSolOn_homologous A 2⟩
  have h1 := thm_sdw_radSys (A := A) (α := fun t ↦ (t ^ 3)⁻¹) (β := fun _ ↦ -1) (ν := 2)
    (u1r := fun _ t ↦ 2 / (3 * t)) (fun t ht ↦ inv_pos.mpr (pow_pos ht 3))
    contDiffOn_inv_cube continuousOn_const (by norm_num) (Or.inl le_rfl) deriv_inv_cube_ode
    hsol contDiffOn_homologousRho (contDiffOn_homologousU.of_le le_rfl)
    (fun r _ t ht ↦ deriv_homologousU r ht) continuousOn_gravityForce_homologous
    homologousU_bigO_id homologousUr_bigO_one homologousRho_bigO_inv_eps
  have h2 := thm_sdw_radSys (A := A) (α := fun t ↦ (t ^ 3)⁻¹) (β := fun _ ↦ 0) (ν := 1)
    (u1r := fun _ t ↦ 2 / (3 * t)) (fun t ht ↦ inv_pos.mpr (pow_pos ht 3))
    contDiffOn_inv_cube continuousOn_const le_rfl (Or.inr fun _ _ ↦ rfl) deriv_inv_cube_ode
    hsol contDiffOn_homologousRho (contDiffOn_homologousU.of_le le_rfl)
    (fun r _ t ht ↦ deriv_homologousU r ht) continuousOn_gravityForce_homologous
    homologousU_bigO_id homologousUr_bigO_one homologousRho_bigO_inv_eps
  exact ⟨h1, h2.2⟩

/-- Joint non-vacuity benchmark for `thm_sdw_distributional_of_assum56` in the intermediate viscous
exponent regime `1 < ν = 3 / 2 < 2` with `cVisc = 2` and `β = -1`. -/
theorem benchmark_thm_sdw_distributional_homologous (A : ℝ) :
    (∀ t > 0, Tendsto (fun eps : ℝ ↦ (t ^ 3)⁻¹ * eps ^ (-3 : ℝ)) (𝓝[>] 0) atTop ∧
      Tendsto (fun eps : ℝ ↦ homologousRho (eps * t) t / ((t ^ 3)⁻¹ * eps ^ (-3 : ℝ)))
        (𝓝[>] 0) (𝓝 0)) ∧
    IsApproxWeakSol (fun eps φ ↦ weakMassResidual (fun t ↦ (t ^ 3)⁻¹ * eps ^ (-3 : ℝ))
      (fun _ ↦ (-1) * eps ^ (3 / 2 : ℝ)) homologousRho homologousU eps φ) ∧
    (∀ (i : Fin 3) (φ : 𝓓(spacetimeDomain, ℝ)),
      Tendsto (fun eps ↦ sdwCanonicalMomResidual 2 A (fun t ↦ (t ^ 3)⁻¹ * eps ^ (-3 : ℝ))
        (fun _ ↦ (-1) * eps ^ (3 / 2 : ℝ)) homologousRho homologousU
        (fun _ t ↦ 2 / (3 * t)) eps i φ) (𝓝[>] (0 : ℝ)) (𝓝 0)) :=
  thm_sdw_distributional_of_assum56 (cVisc := 2) (A := A) (α := fun t ↦ (t ^ 3)⁻¹)
    (β := fun _ ↦ -1) (ν := 3 / 2) (u1r := fun _ t ↦ 2 / (3 * t))
    (fun t ht ↦ inv_pos.mpr (pow_pos ht 3)) contDiffOn_inv_cube continuousOn_const (by norm_num)
    deriv_inv_cube_ode (isRadialNSPSolOn_homologous A 2) contDiffOn_homologousRho
    (contDiffOn_homologousU.of_le (by norm_num)) (fun _ ↦ contDiffOn_homologousU)
    (fun _ r _ t ht ↦ deriv_homologousU r ht) continuousOn_gravityForce_homologous
    homologousU_bigO_id (fun _ ↦ homologousUr_bigO_one) homologousRho_bigO_inv_eps

/-- Joint non-vacuity benchmark for both `thm_sdw0_repaired` and `thm_sdw0_distributional` on the
inviscid singular isothermal sphere `(isothermalSphereRho, 0)` solving `eulerPoisson_A 1` with
genuine `O(ε⁻²)` outer density blowup `ρ₁(ε t, t) = 2 / (ε t)²`, `α(t) = t⁻³`, `β(t) = -1`,
and `ν = 1`. -/
theorem benchmark_thm_sdw0_isothermal :
    ((∀ t > 0, Tendsto (fun eps : ℝ ↦ (t ^ 3)⁻¹ * eps ^ (-3 : ℝ)) (𝓝[>] 0) atTop ∧
        Tendsto (fun eps : ℝ ↦ isothermalSphereRho (eps * t) t / ((t ^ 3)⁻¹ * eps ^ (-3 : ℝ)))
          (𝓝[>] 0) (𝓝 0)) ∧
      IsApproxWeakSol (fun eps φ ↦ weakMassResidual (fun t ↦ (t ^ 3)⁻¹ * eps ^ (-3 : ℝ))
        (fun _ ↦ (-1) * eps ^ (1 : ℝ)) isothermalSphereRho (fun _ _ ↦ 0) eps φ) ∧
      (∀ i : Fin 3, IsApproxWeakSol (fun eps φ ↦ sdwCanonicalMomResidual 0 1
        (fun t ↦ (t ^ 3)⁻¹ * eps ^ (-3 : ℝ)) (fun _ ↦ (-1) * eps ^ (1 : ℝ))
        isothermalSphereRho (fun _ _ ↦ 0) (fun _ _ ↦ 0) eps i φ))) ∧
    (∀ φ : 𝓓(spacetimeDomain, ℝ),
      Tendsto (fun eps ↦ weakMassResidual (fun t ↦ (t ^ 3)⁻¹ * eps ^ (-3 : ℝ))
        (fun _ ↦ (-1) * eps ^ (1 : ℝ)) isothermalSphereRho (fun _ _ ↦ 0) eps φ)
        (𝓝[>] (0 : ℝ)) (𝓝 0)) := by
  have hρ1 : ContDiffOn ℝ 1 (Function.uncurry isothermalSphereRho) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
    have heq : Function.uncurry isothermalSphereRho = fun q : ℝ × ℝ ↦ 2 / q.1 ^ 2 := by
      ext ⟨r, t⟩; rfl
    rw [heq]
    exact contDiffOn_const.div (contDiffOn_fst.pow 2) fun q hq ↦ pow_ne_zero 2 hq.1.ne'
  have hf1 : ContinuousOn (Function.uncurry (radialGravityForce isothermalSphereRho))
      (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
    have heq : Set.EqOn (Function.uncurry (radialGravityForce isothermalSphereRho))
        (fun q : ℝ × ℝ ↦ -(2 : ℝ) / q.1) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
      rintro ⟨r, t⟩ ⟨hr, _⟩
      change radialGravityForce isothermalSphereRho r t = _
      rw [radialGravityForce_def, gravityMass_isothermalSphere]
      field_simp [hr.ne']
    have hcont : ContinuousOn (fun q : ℝ × ℝ ↦ -(2 : ℝ) / q.1) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
      continuousOn_const.div continuousOn_fst fun q hq ↦ hq.1.ne'
    exact ContinuousOn.congr hcont heq
  have hρ1_O : IsLocallyUniformlyBigO (fun eps t ↦ isothermalSphereRho (eps * t) t)
      (fun eps ↦ eps ^ (-2 : ℝ)) := by
    intro a _ ha _
    refine ⟨2 / a ^ 2, by positivity, 1, zero_lt_one, fun eps heps t ht ↦ ?_⟩
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    have heps_pos : 0 < eps := heps.1
    dsimp only
    rw [isothermalSphereRho_def, abs_of_pos (Real.rpow_pos_of_pos heps_pos (-2))]
    have heq : 2 / (eps * t) ^ 2 = (2 / t ^ 2) * eps ^ (-2 : ℝ) := by
      rw [Real.rpow_neg heps_pos.le, Real.rpow_two]
      field_simp [heps_pos.ne', ht_pos.ne']
    rw [heq, abs_of_pos (by positivity)]
    have hta : 2 / t ^ 2 ≤ 2 / a ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos ha) (pow_le_pow_left₀ ha.le ht.1 2)
    exact mul_le_mul_of_nonneg_right hta (Real.rpow_pos_of_pos heps_pos (-2)).le
  have hm1_O : IsLocallyUniformlyBigO (fun eps t ↦ isothermalSphereRho (eps * t) t * (0 : ℝ))
      (fun eps ↦ eps ^ (-1 : ℝ)) := by
    intro a b _ _
    refine ⟨1, zero_lt_one, 1, zero_lt_one, fun eps _ _ _ ↦ ?_⟩
    simp only [mul_zero, abs_zero]
    exact mul_nonneg zero_le_one (abs_nonneg _)
  have hnovisc_O : IsLocallyUniformlyBigO
      (fun eps t ↦ isothermalSphereRho (eps * t) t * (0 : ℝ) ^ 2)
      (fun eps ↦ eps ^ (-1 : ℝ)) := by
    simpa [zero_pow two_ne_zero] using hm1_O
  have hrep := thm_sdw0_repaired (A := 1) (α := fun t ↦ (t ^ 3)⁻¹) (β := fun _ ↦ -1) (ν := 1)
    (u1 := fun _ _ ↦ 0) (u1r := fun _ _ ↦ 0) (fun t ht ↦ inv_pos.mpr (pow_pos ht 3))
    contDiffOn_inv_cube continuousOn_const le_rfl deriv_inv_cube_ode eulerPoisson_isothermalSphere
    hρ1 contDiffOn_const hf1 hρ1_O hm1_O hnovisc_O
  have hdist := thm_sdw0_distributional (A := 1) (α := fun t ↦ (t ^ 3)⁻¹) (β := fun _ ↦ -1)
    (ν := 1) (u1 := fun _ _ ↦ 0) (u1r := fun _ _ ↦ 0) (fun t ht ↦ inv_pos.mpr (pow_pos ht 3))
    contDiffOn_inv_cube continuousOn_const le_rfl deriv_inv_cube_ode eulerPoisson_isothermalSphere
    hρ1 contDiffOn_const hf1 hρ1_O hnovisc_O
  exact ⟨hrep, hdist.2.1⟩

/-- Joint non-vacuity benchmark for `\label{thm:ss}` and `\label{thm:main_anl}`
(`exists_selfSimilar_radSys_collapse_sol`, `thm_main_anl_of_small_d1`, and
`collapseInit_spacetime_values`) at `ε = 1/10`, `vTilde = -1`, `vTilde1 = -2`, `d1 = 1/20` for both
`A = 0` and `A = 1`. -/
theorem benchmark_selfSimilar_radSys_collapse (A : ℝ) (hA : A = 0 ∨ A = 1) :
    ∃ R R' W W' W'' : ℝ → ℝ,
      IsSelfSimilarODEOn A R R' W W' W'' (Set.Ici (1 / 10 : ℝ)) ∧
        HasCollapseInitCond R W W' (1 / 10 : ℝ) (-1) (-2) (1 / 20) ∧
        (∀ y ≥ (1 / 10 : ℝ), W y < -1 / 3 ∧ R' y < 0 ∧ 0 < R y ∧ R y ≤ 1 / 2) ∧
        radSys_A A (ssRho R) (fun r t ↦ ssVelOfW W (r / t))
          {p : ℝ × ℝ | 0 < p.2 ∧ (1 / 10 : ℝ) * p.2 ≤ p.1} ∧
        ∀ t > (0 : ℝ),
          ssVelOfW W (((1 / 10 : ℝ) * t) / t) = -1 * (1 / 10 : ℝ) ∧
          HasDerivAt (fun s ↦ ssVelOfW W (s / t)) (-2 / t) ((1 / 10 : ℝ) * t) ∧
          ssRho R ((1 / 10 : ℝ) * t) t = (1 / 20 : ℝ) / (t ^ 2 * (1 / 10 : ℝ)) := by
  obtain ⟨R, R', W, W', W'', hODE, hInit, hRpos, _, _, _, hSol⟩ :=
    exists_selfSimilar_radSys_collapse_sol (A := A) (eps := 1 / 10) (vTilde := -1)
      (vTilde1 := -2) (d1 := 1 / 20) hA (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hMain := thm_main_anl_of_small_d1 (A := A) (eps := 1 / 10) (vTilde := -1)
    (vTilde1 := -2) (d1 := 1 / 20) (by norm_num) hODE hInit (by norm_num) (by norm_num)
  refine ⟨R, R', W, W', W'', hODE, hInit, fun y hy ↦ ?_, hSol, fun t ht ↦ ?_⟩
  · obtain ⟨hW, hR', _, hRle⟩ := hMain y hy
    rcases hInit with ⟨_, _, hReps, _, _, _⟩
    rw [hReps] at hRle
    exact ⟨hW, hR', hRpos y, by linarith⟩
  · exact collapseInit_spacetime_values hInit (by norm_num) ht (hODE (1 / 10) le_rfl).2.1

end JointBenchmarks

/-! ### 3. Machine-Checked Genuine-Carrier Counterexamples (`README.md#formalization-notes`
Witnesses) -/

section Counterexamples

private lemma not_isApproxWeakSol_of_tendsto_ne_zero {res : ℝ → 𝓓(spacetimeDomain, ℝ) → ℝ}
    {φ : 𝓓(spacetimeDomain, ℝ)} {L : ℝ} (hL : L ≠ 0)
    (htend : Tendsto (fun eps ↦ res eps φ) (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    ¬ IsApproxWeakSol res := by
  intro happrox
  have hid : Tendsto (id : ℝ → ℝ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hzero : Tendsto (fun eps ↦ res eps φ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (happrox φ).trans_tendsto hid
  exact hL (tendsto_nhds_unique htend hzero)

private lemma tendsto_of_sub_isBigO_id_limit {f g : ℝ → ℝ} {L : ℝ}
    (hsub : (fun eps ↦ f eps - g eps) =O[𝓝[>] (0 : ℝ)] id)
    (hg : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  have hid : Tendsto (id : ℝ → ℝ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hsub_t : Tendsto (fun eps ↦ f eps - g eps) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    hsub.trans_tendsto hid
  have heq : f = fun eps ↦ (f eps - g eps) + g eps :=
    funext fun eps ↦ (sub_add_cancel (f eps) (g eps)).symm
  rw [heq]
  simpa using hsub_t.add hg

/-- Section 1 erratum witness: on smooth radial fields `ρ(r, t) = 1`, `u(r, t) = r²` at
`x = (1, 0, 0)` and `t = 1`, the `1/2` stress factor in Eq. `\label{3Dmodel}` (`cVisc = 1`)
yields residual `7 / 3` whereas Eq. `\label{rad_sys}` (`cVisc = 2`) yields `-(5 / 3)`, differing
by `4 ≠ 0`. -/
theorem threeDNSP_half_factor_mismatch :
    let x : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    threeDNSPMomRes 0 1 (fun _ _ ↦ 1) (fun r _ ↦ r ^ 2) x 1 0 = 7 / 3 ∧
    threeDNSPMomRes 0 2 (fun _ _ ↦ 1) (fun r _ ↦ r ^ 2) x 1 0 = -(5 / 3) ∧
    threeDNSPMomRes 0 1 (fun _ _ ↦ 1) (fun r _ ↦ r ^ 2) x 1 0 ≠
      threeDNSPMomRes 0 2 (fun _ _ ↦ 1) (fun r _ ↦ r ^ 2) x 1 0 := by
  intro x
  have hnx : ‖x‖ = 1 := by simp [x, PiLp.norm_single]
  have hx : x ≠ 0 := by rw [← norm_ne_zero_iff, hnx]; norm_num
  have hρt : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 1 := hasDerivAt_const 1 1
  have hρr : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 ‖x‖ := hasDerivAt_const ‖x‖ 1
  have hut : HasDerivAt (fun _ : ℝ ↦ ‖x‖ ^ 2) 0 1 := hasDerivAt_const 1 (‖x‖ ^ 2)
  have hur : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * ‖x‖) ‖x‖ := by
    simpa using hasDerivAt_pow 2 ‖x‖
  have hurr : HasDerivAt (fun s : ℝ ↦ deriv (fun ξ : ℝ ↦ ξ ^ 2) s) 2 ‖x‖ := by
    have hdc : (fun s : ℝ ↦ deriv (fun ξ : ℝ ↦ ξ ^ 2) s) = fun s ↦ 2 * s := by
      ext s; exact (by simpa using hasDerivAt_pow 2 s : HasDerivAt (· ^ 2) (2 * s) s).deriv
    rw [hdc]
    simpa using (hasDerivAt_id ‖x‖).const_mul 2
  have hg : gravityMass (fun _ _ ↦ (1 : ℝ)) 1 1 = 1 / 3 := by
    rw [gravityMass_def]; simp [integral_pow]; norm_num
  have hω0 : (CompressibleEuler.radialUnitDir x).ofLp 0 = 1 := by
    rw [CompressibleEuler.radialUnitDir_def, hnx, inv_one, one_smul]; simp [x]
  have he1 := threeDNSPMomRes_radial_eq (A := 0) (cVisc := 1)
    (ρ := fun _ _ ↦ 1) (u := fun r _ ↦ r ^ 2) hx hρt hρr hut hur hurr 0
  have he2 := threeDNSPMomRes_radial_eq (A := 0) (cVisc := 2)
    (ρ := fun _ _ ↦ 1) (u := fun r _ ↦ r ^ 2) hx hρt hρr hut hur hurr 0
  rw [hnx, hω0, hg, one_mul, radialNSPMomRes_def] at he1 he2
  norm_num at he1 he2
  exact ⟨he1, he2, by linarith⟩

/-- Section 2 erratum counterexample (`\label{thm:sdw}` lines 489–492 and `\label{thm:sdw0}`
lines 542–545): on the exact solution `(homologousRho, homologousU)` (solving BOTH `radSys_A A`
and `eulerPoisson_A A` for `A ∈ {0, 1}` and satisfying `\label{assum5}`, and
`\label{novisc_cd}`), taking `ν = 1`, `α(t) = t⁻⁶ > 0`, and `β(t) = -1` solves the paper's stated
`ν = 1` core mass ODE `(t / 3) α'(t) + α(t)(1 - β(t)) = 0` identically, YET `weakMassResidual`
tends to `-4 π ∫ t⁻⁴ testFnMass(0, t) dt < 0`, violating `IsApproxWeakSol`. -/
theorem disproof_thm_sdw_and_sdw0_mass (A : ℝ) (hA : A = 0 ∨ A = 1) :
    radSys_A A homologousRho homologousU {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} ∧
    eulerPoisson_A A homologousRho homologousU {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} ∧
    (∀ t > 0, 0 < (t ^ 6)⁻¹ ∧
      (t / 3) * deriv (fun s : ℝ ↦ (s ^ 6)⁻¹) t + (t ^ 6)⁻¹ * (1 - (-1 : ℝ)) = 0) ∧
    IsLocallyUniformlyBigO (fun eps t ↦ homologousU (eps * t) t) id ∧
    IsLocallyUniformlyBigO (fun _eps t ↦ 2 / (3 * t)) (fun _ ↦ (1 : ℝ)) ∧
    IsLocallyUniformlyBigO (fun eps t ↦ homologousRho (eps * t) t)
      (fun eps ↦ eps ^ (-1 : ℝ)) ∧
    ¬ IsApproxWeakSol (fun eps φ ↦ weakMassResidual (fun t ↦ (t ^ 6)⁻¹ * eps ^ (-3 : ℝ))
      (fun _ ↦ (-1 : ℝ) * eps ^ (1 : ℝ)) homologousRho homologousU eps φ) := by
  refine ⟨radSys_A_iff.mpr ⟨hA, isRadialNSPSolOn_homologous A 2⟩,
    eulerPoisson_A_iff.mpr ⟨hA, isRadialNSPSolOn_homologous A 0⟩, fun t ht ↦ ?_,
    homologousU_bigO_id, homologousUr_bigO_one, homologousRho_bigO_inv_eps, ?_⟩
  · have hd : HasDerivAt (fun s : ℝ ↦ (s ^ 6)⁻¹) (-6 / t ^ 7) t := by
      refine (HasDerivAt.inv (by simpa using hasDerivAt_pow 6 t :
        HasDerivAt (fun s : ℝ ↦ s ^ 6) (6 * t ^ 5) t) (pow_ne_zero 6 ht.ne')).congr_deriv ?_
      rw [div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 6 ht.ne')) (pow_ne_zero 7 ht.ne')]
      ring
    rw [hd.deriv]
    refine ⟨inv_pos.mpr (pow_pos ht 6), ?_⟩
    field_simp [ht.ne']
    ring
  · have hα_cd : ContDiffOn ℝ 1 (fun t : ℝ ↦ (t ^ 6)⁻¹) (Set.Ioi 0) :=
      (contDiffOn_id.pow 6).inv fun t (ht : 0 < t) ↦ pow_ne_zero 6 ht.ne'
    have hρ1_2 := homologousRho_bigO_inv_eps.mono_rpow (q := (-2 : ℝ)) (by norm_num)
    have hu1_1 : IsLocallyUniformlyBigO (fun eps t ↦ homologousU (eps * t) t)
        (fun eps ↦ eps ^ (1 : ℝ)) := by
      intro a b ha hab
      obtain ⟨C, hC, ε₀, hε₀, hbd⟩ := homologousU_bigO_id a b ha hab
      refine ⟨C, hC, ε₀, hε₀, fun eps heps t ht ↦ ?_⟩
      simpa [Real.rpow_one] using hbd eps heps t ht
    have hm1_2 : IsLocallyUniformlyBigO
        (fun eps t ↦ homologousRho (eps * t) t * homologousU (eps * t) t)
        (fun eps ↦ eps ^ (-2 : ℝ)) := by
      have hm0 : IsLocallyUniformlyBigO
          (fun eps t ↦ homologousRho (eps * t) t * homologousU (eps * t) t)
          (fun eps ↦ eps ^ (0 : ℝ)) := by
        simpa using homologousRho_bigO_inv_eps.mul_rpow hu1_1
      exact hm0.mono_rpow (q := (-2 : ℝ)) (by norm_num)
    have hmass := (isRadialMassSol_and_momentumSol_of_isRadialNSPSolOn
      (isRadialNSPSolOn_homologous A 0)).1
    have hasymp := weakMassResidual_asymptotic (β := fun _ : ℝ ↦ (-1 : ℝ))
      hα_cd continuousOn_const le_rfl
      contDiffOn_homologousRho (contDiffOn_homologousU.of_le (by norm_num)) hmass hρ1_2 hm1_2
      testFnMass (by norm_num) (by norm_num) tsupport_testFnMass_subset
    let L : ℝ := -4 * Real.pi * ∫ t in (1 / 2 : ℝ)..4, (t ^ 4)⁻¹ * testFnMass (0, t)
    have hL_neg : L < 0 := by
      dsimp [L]
      have hpos := integral_inv_pow_four_testFnMass_pos
      nlinarith [Real.pi_pos]
    have hlead_t : Tendsto (fun eps : ℝ ↦ 4 * Real.pi * ∫ t in (1 / 2 : ℝ)..4,
        t ^ 2 * ((t / 3) * deriv (fun s : ℝ ↦ (s ^ 6)⁻¹) t + (t ^ 6)⁻¹ +
          eps ^ 2 * homologousRho (eps * t) t * homologousU (eps * t) t) *
          testFnMass (0, t)) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
      have hid_eq : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
          4 * Real.pi * ∫ t in (1 / 2 : ℝ)..4,
            t ^ 2 * ((t / 3) * deriv (fun s : ℝ ↦ (s ^ 6)⁻¹) t + (t ^ 6)⁻¹ +
              eps ^ 2 * homologousRho (eps * t) t * homologousU (eps * t) t) *
              testFnMass (0, t) =
          L + (4 * Real.pi * (4 / 9 : ℝ) *
            (∫ t in (1 / 2 : ℝ)..4, testFnMass (0, t))) * eps ^ 3 := by
        filter_upwards [self_mem_nhdsWithin] with eps (_heps : 0 < eps)
        have hint_split : (∫ t in (1 / 2 : ℝ)..4,
            t ^ 2 * ((t / 3) * deriv (fun s : ℝ ↦ (s ^ 6)⁻¹) t + (t ^ 6)⁻¹ +
              eps ^ 2 * homologousRho (eps * t) t * homologousU (eps * t) t) *
              testFnMass (0, t)) =
            ∫ t in (1 / 2 : ℝ)..4,
              (-(t ^ 4)⁻¹ * testFnMass (0, t) +
                (4 / 9 : ℝ) * eps ^ 3 * testFnMass (0, t)) := by
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [Set.uIcc_of_le (by norm_num)] at ht
          have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
          have hd : HasDerivAt (fun s : ℝ ↦ (s ^ 6)⁻¹) (-6 / t ^ 7) t := by
            refine (HasDerivAt.inv (by simpa using hasDerivAt_pow 6 t :
              HasDerivAt (fun s : ℝ ↦ s ^ 6) (6 * t ^ 5) t)
              (pow_ne_zero 6 ht_pos.ne')).congr_deriv ?_
            rw [div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 6 ht_pos.ne'))
              (pow_ne_zero 7 ht_pos.ne')]
            ring
          rw [hd.deriv, homologousRho_def, homologousU_def]
          field_simp [ht_pos.ne']
          ring
        have hI1 : IntervalIntegrable (fun t : ℝ ↦ -(t ^ 4)⁻¹ * testFnMass (0, t))
            volume (1 / 2 : ℝ) 4 := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le (by norm_num)]
          exact (((continuousOn_pow 4).inv₀ fun t ht ↦
              pow_ne_zero 4 (by linarith [ht.1])).neg.mul
            (testFnMass.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn)
        have hI2 : IntervalIntegrable
            (fun t : ℝ ↦ (4 / 9 : ℝ) * eps ^ 3 * testFnMass (0, t))
            volume (1 / 2 : ℝ) 4 := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le (by norm_num)]
          exact continuousOn_const.mul
            (testFnMass.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
        rw [hint_split, intervalIntegral.integral_add hI1 hI2, intervalIntegral.integral_const_mul]
        have hneg : (∫ t in (1 / 2 : ℝ)..4, -(t ^ 4)⁻¹ * testFnMass (0, t)) =
            -(∫ t in (1 / 2 : ℝ)..4, (t ^ 4)⁻¹ * testFnMass (0, t)) := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun t _ ↦ by ring
        rw [hneg]
        dsimp [L]
        ring
      have hpoly : Tendsto (fun eps : ℝ ↦ L + (4 * Real.pi * (4 / 9 : ℝ) *
          (∫ t in (1 / 2 : ℝ)..4, testFnMass (0, t))) * eps ^ 3) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
        have h0 : Tendsto (fun eps : ℝ ↦ L + (4 * Real.pi * (4 / 9 : ℝ) *
            (∫ t in (1 / 2 : ℝ)..4, testFnMass (0, t))) * eps ^ 3)
            (𝓝 (0 : ℝ)) (𝓝 (L + (4 * Real.pi * (4 / 9 : ℝ) *
              (∫ t in (1 / 2 : ℝ)..4, testFnMass (0, t))) * (0 : ℝ) ^ 3)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_id.pow 3))
        simp only [zero_pow three_ne_zero, mul_zero, add_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      exact hpoly.congr' (hid_eq.mono fun _ h ↦ h.symm)
    exact not_isApproxWeakSol_of_tendsto_ne_zero hL_neg.ne
      (tendsto_of_sub_isBigO_id_limit hasymp hlead_t)

/-- Section 2 erratum counterexample (`\label{thm:sdw}` lines 381, 423–424, 486–500): for every
viscosity factor `cVisc ≠ 0` (including both `cVisc = 2` of `\label{rad_sys}` and `cVisc = 1` of
`\label{3Dmodel}`) and every `A : ℝ`, taking `(homologousRho, homologousU)`, `α(t) = t⁻³`,
`β(t) = -1`, and `ν = 1` satisfies `(t/3) α'(t) + α(t) = 0`,
and `IsApproxWeakSol` for `weakMassResidual`, YET `sdwCanonicalMomResidual` tends to
`-(4 π / 3) cVisc ∫ φ_mass(0, t) dt ≠ 0`, failing `IsApproxWeakSol` at index `0`. -/
theorem disproof_thm_sdw_momentum_nu_one {cVisc A : ℝ} (hcVisc : cVisc ≠ 0) :
    IsRadialNSPSolOn A cVisc homologousRho homologousU {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} ∧
    (∀ t > 0, (t / 3) * deriv (fun s : ℝ ↦ (s ^ 3)⁻¹) t + (t ^ 3)⁻¹ = 0) ∧
    IsApproxWeakSol (fun eps φ ↦ weakMassResidual (fun t ↦ (t ^ 3)⁻¹ * eps ^ (-3 : ℝ))
      (fun _ ↦ (-1 : ℝ) * eps ^ (1 : ℝ)) homologousRho homologousU eps φ) ∧
    ¬ IsApproxWeakSol (fun eps φ ↦ sdwCanonicalMomResidual cVisc A
      (fun t ↦ (t ^ 3)⁻¹ * eps ^ (-3 : ℝ)) (fun _ ↦ (-1 : ℝ) * eps ^ (1 : ℝ))
      homologousRho homologousU (fun _ t ↦ 2 / (3 * t)) eps 0 φ) := by
  have hsol := isRadialNSPSolOn_homologous A cVisc
  have hmass_thm := thm_sdw_repaired (cVisc := 0) (A := 0)
    (α := fun t ↦ (t ^ 3)⁻¹) (β := fun _ ↦ -1) (ν := 1)
    (ρ1 := homologousRho) (u1 := homologousU) (u1r := fun _ t ↦ 2 / (3 * t))
    (Or.inl rfl) (fun t ht ↦ inv_pos.mpr (pow_pos ht 3)) contDiffOn_inv_cube
    continuousOn_const le_rfl (Or.inr (Or.inr rfl)) deriv_inv_cube_ode
    (isRadialNSPSolOn_homologous 0 0) contDiffOn_homologousRho
    (contDiffOn_homologousU.of_le (by norm_num)) (fun hc ↦ absurd rfl hc)
    (fun hc ↦ absurd rfl hc) continuousOn_gravityForce_homologous homologousU_bigO_id
    (fun hc ↦ absurd rfl hc) homologousRho_bigO_inv_eps
  refine ⟨hsol, deriv_inv_cube_ode, hmass_thm.2.2.1, ?_⟩
  let u1r : ℝ → ℝ → ℝ := fun _ t ↦ 2 / (3 * t)
  let G : ℝ → ℝ → ℝ := fun eps t ↦
    -eps * (homologousRho (eps * t) t * homologousU (eps * t) t) +
      homologousRho (eps * t) t * homologousU (eps * t) t ^ 2 -
      cVisc * t * homologousRho (eps * t) t * u1r (eps * t) t + A * homologousRho (eps * t) t
  have hG_bd_unif : ∀ a b : ℝ, 0 < a → a ≤ b →
      ∃ CG > 0, ∀ eps ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Icc a b, |G eps t| ≤ CG := by
    intro a _ ha _
    let CG : ℝ := (4 / 27 + (4 / 9) * |cVisc| + (2 / 3) * |A|) * (1 / a ^ 2) + 1
    refine ⟨CG, by positivity, fun eps heps t ht ↦ ?_⟩
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    have heps_pos : 0 < eps := heps.1
    have hta : 1 / t ^ 2 ≤ 1 / a ^ 2 :=
      div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos ha) (pow_le_pow_left₀ ha.le ht.1 2)
    have hGeq : G eps t = (-(4 / 27 : ℝ) * eps ^ 2 - (4 / 9) * cVisc + (2 / 3) * A) /
        t ^ 2 := by
      dsimp [G, u1r]; rw [homologousRho_def, homologousU_def]; field_simp [ht_pos.ne']; ring
    have hnum : |-(4 / 27 : ℝ) * eps ^ 2 - (4 / 9) * cVisc + (2 / 3) * A| ≤
        4 / 27 + (4 / 9) * |cVisc| + (2 / 3) * |A| := by
      have hsq : |eps ^ 2| ≤ 1 := by
        rw [abs_of_pos (sq_pos_of_pos heps_pos)]
        nlinarith [heps.2]
      have htri1 : |-(4 / 27 : ℝ) * eps ^ 2 - (4 / 9) * cVisc + (2 / 3) * A| ≤
          |-(4 / 27 : ℝ) * eps ^ 2 - (4 / 9) * cVisc| + |(2 / 3 : ℝ) * A| :=
        abs_add_le _ _
      have htri2 : |-(4 / 27 : ℝ) * eps ^ 2 - (4 / 9) * cVisc| ≤
          |-(4 / 27 : ℝ) * eps ^ 2| + |(4 / 9 : ℝ) * cVisc| :=
        abs_sub _ _
      have h1 : |-(4 / 27 : ℝ) * eps ^ 2| ≤ 4 / 27 := by
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 27)]
        linarith
      have h2 : |(4 / 9 : ℝ) * cVisc| = (4 / 9 : ℝ) * |cVisc| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 9)]
      have h3 : |(2 / 3 : ℝ) * A| = (2 / 3 : ℝ) * |A| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
      linarith
    rw [hGeq, abs_div, abs_of_pos (sq_pos_of_pos ht_pos), div_eq_mul_one_div]
    calc |-(4 / 27 : ℝ) * eps ^ 2 - (4 / 9) * cVisc + (2 / 3) * A| * (1 / t ^ 2)
        ≤ (4 / 27 + (4 / 9) * |cVisc| + (2 / 3) * |A|) * (1 / a ^ 2) :=
          mul_le_mul hnum hta (by positivity) (by positivity)
      _ ≤ CG := by dsimp [CG]; linarith
  have hG_O : IsLocallyUniformlyBigO G (fun eps ↦ eps ^ (-3 : ℝ)) := by
    intro a b ha hab
    obtain ⟨CG, hCG, hbd⟩ := hG_bd_unif a b ha hab
    refine ⟨CG, hCG, 1, zero_lt_one, fun eps heps t ht ↦ ?_⟩
    have heps_pos : 0 < eps := heps.1
    have h1_le : 1 ≤ eps ^ (-3 : ℝ) := by
      have hpow : eps ^ (3 : ℝ) = eps ^ (3 : ℕ) := by simp
      rw [Real.rpow_neg heps_pos.le, hpow]
      exact (one_le_inv₀ (pow_pos heps_pos 3)).mpr (pow_le_one₀ heps_pos.le heps.2.le)
    rw [abs_of_pos (Real.rpow_pos_of_pos heps_pos (-3))]
    exact (hbd eps heps t ht).trans (by nlinarith)
  have hasymp := sdwCanonicalMomResidual_asymptotic_of_radNSP (cVisc := cVisc) (A := A)
    (β := fun _ : ℝ ↦ (-1 : ℝ)) contDiffOn_inv_cube continuousOn_const le_rfl hsol
    contDiffOn_homologousRho (contDiffOn_homologousU.of_le (by norm_num))
    (fun _ ↦ contDiffOn_homologousU) (fun _ r _ t ht ↦ deriv_homologousU r ht)
    continuousOn_gravityForce_homologous hG_O 0 testFnMom (by norm_num) (by norm_num)
    tsupport_testFnMom_subset
  let L : ℝ := -(4 * Real.pi / 3) * cVisc * ∫ t in (1 / 2 : ℝ)..4, testFnMass (0, t)
  have hL_ne : L ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by positivity)) hcVisc) integral_testFnMass_pos.ne'
  have hcore_eq : ∀ eps > (0 : ℝ),
      (4 * Real.pi / 3) * cVisc * eps ^ ((1 : ℝ) - 1) *
        ∫ t in (1 / 2 : ℝ)..4, t ^ 3 * (t ^ 3)⁻¹ * (-1 : ℝ) *
          fderiv ℝ testFnMom (0, t) (EuclideanSpace.single 0 1, 0) = L := fun _ _ ↦ by
    have hint : (∫ t in (1 / 2 : ℝ)..4, t ^ 3 * (t ^ 3)⁻¹ * (-1 : ℝ) *
        fderiv ℝ testFnMom (0, t) (EuclideanSpace.single 0 1, 0)) =
        -(∫ t in (1 / 2 : ℝ)..4, testFnMass (0, t)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at ht
      have ht_ne : t ≠ 0 := by linarith [ht.1]
      rw [fderiv_testFnMom_zero, mul_inv_cancel₀ (pow_ne_zero 3 ht_ne)]
      ring
    rw [sub_self, Real.rpow_zero, mul_one, hint]
    dsimp [L]
    ring
  obtain ⟨CG, hCG, hbdG⟩ := hG_bd_unif (1 / 2) 4 (by norm_num) (by norm_num)
  obtain ⟨M₀, hM₀, _, _, _, _, hφ_bd, _, _, _, _⟩ :=
    exists_testFunction_taylor_bounds testFnMass
  let Cext : ℝ := (4 * Real.pi / 3) * (4 ^ 3 * CG * M₀ * (4 - 1 / 2))
  have hext_t : Tendsto (fun eps : ℝ ↦ (4 * Real.pi / 3) * eps ^ 3 *
      ∫ t in (1 / 2 : ℝ)..4, t ^ 3 * G eps t *
        fderiv ℝ testFnMom (0, t) (EuclideanSpace.single 0 1, 0)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine Metric.tendsto_nhdsWithin_nhds.mpr fun δ hδ ↦ ?_
    have hCp : 0 < Cext + 1 := by dsimp [Cext]; positivity
    refine ⟨min 1 ((δ / (Cext + 1)) ^ (1 / 3 : ℝ)), lt_min zero_lt_one (by positivity),
      fun eps (heps_pos : 0 < eps) heps_lt ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos heps_pos] at heps_lt
    have heps_1 : eps ∈ Set.Ioo 0 1 := ⟨heps_pos, lt_of_lt_of_le heps_lt (min_le_left _ _)⟩
    have heps_δ : eps < (δ / (Cext + 1)) ^ (1 / 3 : ℝ) :=
      lt_of_lt_of_le heps_lt (min_le_right _ _)
    have heps3_lt : eps ^ 3 < δ / (Cext + 1) := by
      have h1 : eps ^ (3 : ℕ) < ((δ / (Cext + 1)) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) :=
        pow_lt_pow_left₀ heps_δ heps_pos.le three_ne_zero
      rw [← Real.rpow_natCast ((δ / (Cext + 1)) ^ (1 / 3 : ℝ)) 3,
        ← Real.rpow_mul (div_pos hδ hCp).le,
        (by norm_num : (1 / 3 : ℝ) * (3 : ℕ) = 1), Real.rpow_one] at h1
      exact h1
    have hint_bd : |∫ t in (1 / 2 : ℝ)..4, t ^ 3 * G eps t *
        fderiv ℝ testFnMom (0, t) (EuclideanSpace.single 0 1, 0)| ≤
        4 ^ 3 * CG * M₀ * (4 - 1 / 2) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (1 / 2 : ℝ)) (b := 4)
        (f := fun t ↦ t ^ 3 * G eps t *
          fderiv ℝ testFnMom (0, t) (EuclideanSpace.single 0 1, 0))
        (C := 4 ^ 3 * CG * M₀) fun t ht ↦ by
        rw [Set.uIoc_of_le (by norm_num)] at ht
        have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) ht.1.le
        rw [fderiv_testFnMom_zero, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (pow_nonneg ht_pos.le 3)]
        have ht3 : t ^ 3 ≤ 4 ^ 3 := pow_le_pow_left₀ ht_pos.le ht.2 3
        have hGt := hbdG eps heps_1 t (Ioc_subset_Icc_self ht)
        have hφt := hφ_bd (0, t)
        gcongr
      rwa [Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 - 1 / 2)] at h
    rw [Real.dist_eq, sub_zero, abs_mul, abs_mul,
      abs_of_pos (by positivity : 0 < 4 * Real.pi / 3), abs_of_pos (pow_pos heps_pos 3)]
    calc (4 * Real.pi / 3) * eps ^ 3 * _
        ≤ (4 * Real.pi / 3) * eps ^ 3 * (4 ^ 3 * CG * M₀ * (4 - 1 / 2)) :=
          mul_le_mul_of_nonneg_left hint_bd (by positivity)
      _ = Cext * eps ^ 3 := by dsimp [Cext]; ring
      _ < (Cext + 1) * (δ / (Cext + 1)) := by
          have hC0 : 0 ≤ Cext := by dsimp [Cext]; positivity
          calc Cext * eps ^ 3 ≤ (Cext + 1) * eps ^ 3 :=
                mul_le_mul_of_nonneg_right (by linarith) (pow_pos heps_pos 3).le
            _ < (Cext + 1) * (δ / (Cext + 1)) := mul_lt_mul_of_pos_left heps3_lt hCp
      _ = δ := mul_div_cancel₀ δ hCp.ne'
  have hmain_t : Tendsto (fun eps : ℝ ↦
      (4 * Real.pi / 3) * cVisc * eps ^ ((1 : ℝ) - 1) *
        (∫ t in (1 / 2 : ℝ)..4, t ^ 3 * (t ^ 3)⁻¹ * (-1 : ℝ) *
          fderiv ℝ testFnMom (0, t) (EuclideanSpace.single 0 1, 0)) +
      (4 * Real.pi / 3) * eps ^ 3 *
        (∫ t in (1 / 2 : ℝ)..4, t ^ 3 * G eps t *
          fderiv ℝ testFnMom (0, t) (EuclideanSpace.single 0 1, 0))) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    have hL_add := (tendsto_const_nhds (x := L)).add hext_t
    rw [add_zero] at hL_add
    refine hL_add.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
    rw [hcore_eq eps heps]
  exact not_isApproxWeakSol_of_tendsto_ne_zero hL_ne
    (tendsto_of_sub_isBigO_id_limit hasymp hmain_t)

/-- Sharpness witness for `\label{novisc_cd}` in `\label{thm:sdw0}`: the interpolated fractional
rate `ε^(1 / 2)` from `ρ₁ = O(ε⁻²)` and `ρ₁ u₁² = O(ε⁻¹)` tends to `0` (`thm_sdw0_distributional`)
but is strictly coarser than `O(ε)` (`¬ ((fun eps ↦ eps ^ (1 / 2 : ℝ)) =O[𝓝[>] 0] id)`). -/
theorem disproof_sdw0_half_power_not_bigO_id :
    ¬ ((fun eps : ℝ ↦ eps ^ (1 / 2 : ℝ)) =O[𝓝[>] (0 : ℝ)] id) := by
  intro hO
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp hO
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hc
  let M : ℝ := max 1 |c| + 1
  have hM1 : 1 ≤ M := by dsimp [M]; linarith [le_max_left (1 : ℝ) |c|]
  have hcM : |c| ≤ M := by dsimp [M]; linarith [le_max_right (1 : ℝ) |c|]
  have hM0 : 0 < M := by positivity
  let eps : ℝ := min (δ / 2) (1 / (4 * M ^ 2))
  have heps_pos : 0 < eps := lt_min (half_pos hδ) (by positivity)
  have heps_mem : eps ∈ Set.Ioo (0 : ℝ) δ :=
    ⟨heps_pos, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)⟩
  have heps_le : eps ≤ 1 / (4 * M ^ 2) := min_le_right _ _
  have hhalf_sq : eps ^ (1 / 2 : ℝ) * eps ^ (1 / 2 : ℝ) = eps := by
    rw [← Real.rpow_add heps_pos, (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1), Real.rpow_one]
  have hhalf_pos : 0 < eps ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos heps_pos (1 / 2)
  have hhalf_le : eps ^ (1 / 2 : ℝ) ≤ 1 / (2 * M) := by
    have hsq_le : (eps ^ (1 / 2 : ℝ)) ^ 2 ≤ (1 / (2 * M)) ^ 2 := by
      rw [sq, hhalf_sq]; convert heps_le using 1; ring
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq_le
  have hbd : ‖eps ^ (1 / 2 : ℝ)‖ ≤ c * ‖id eps‖ := hsub heps_mem
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_pos hhalf_pos, abs_of_pos heps_pos] at hbd
  have hstrict : eps ^ (1 / 2 : ℝ) ≤ |c| * eps := hbd.trans
    (mul_le_mul_of_nonneg_right (le_abs_self c) heps_pos.le)
  have hup : |c| * eps ≤ (1 / 2 : ℝ) * eps ^ (1 / 2 : ℝ) := by
    calc |c| * eps = |c| * (eps ^ (1 / 2 : ℝ) * eps ^ (1 / 2 : ℝ)) := by rw [hhalf_sq]
      _ ≤ M * ((1 / (2 * M)) * eps ^ (1 / 2 : ℝ)) :=
          mul_le_mul hcM (mul_le_mul_of_nonneg_right hhalf_le hhalf_pos.le)
            (by positivity) hM0.le
      _ = (1 / 2 : ℝ) * eps ^ (1 / 2 : ℝ) := by field_simp [hM0.ne']
  linarith

/-- Section 3.2 erratum witness (`Gravitational_collapse_HE_v2.tex` line 1082): at `A = 0, b = 1`,
`(R, W, W', W'') = (0, -1, 0, 0)` solves `ssODEMomRes 0 1` with `H(1) = -2` and satisfies
`ode_at_W_eq_neg_one` (`-b² W'' = ... - (A/2) H(b)` holds as `0 = 0`), whereas the paper's
unmodified formula omitting `A` (`-H(b) / 2`) evaluates to `0 ≠ 1`. -/
theorem disproof_ode_at_W_eq_neg_one_missing_A :
    let R : ℝ → ℝ := fun _ ↦ 0
    let W : ℝ → ℝ := fun _ ↦ -1
    let W' : ℝ → ℝ := fun _ ↦ 0
    let W'' : ℝ → ℝ := fun _ ↦ 0
    ssODEMomRes 0 1 (R 1) (W 1) (W' 1) (W'' 1) = 0 ∧
    (-(1 : ℝ) ^ 2 * W'' 1 = (1 / 2) * 1 ^ 2 * (W' 1 * 1 - R 1) +
        ((W' 1 * 1 + 1) ^ 2 - 1) - (0 / 2) * ssH W W' 1) ∧
    (-(1 : ℝ) ^ 2 * W'' 1 ≠ (1 / 2) * 1 ^ 2 * (W' 1 * 1 - R 1) +
        ((W' 1 * 1 + 1) ^ 2 - 1) - ssH W W' 1 / 2) := by
  intro R W W' W''
  have hmom : ssODEMomRes 0 1 (R 1) (W 1) (W' 1) (W'' 1) = 0 := by
    norm_num [R, W, W', W'', ssODEMomRes_def]
  have hid := ode_at_W_eq_neg_one (A := 0) (b := 1) (R := R) (W := W) (W' := W') (W'' := W'')
    rfl hmom
  refine ⟨hmom, hid, ?_⟩
  norm_num [R, W, W', W'', ssH_def]

end Counterexamples

end

end

end Papers.arxiv_2508_12492
