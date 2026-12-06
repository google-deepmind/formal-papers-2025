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

public import Papers.arxiv_2508_04112.SpatialOdd

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical

/-!
# Odd-Order Spatial Hyperbolizations: Convergence Theorems, Counterexamples, and Witness

Completes Section 3.1 of Giesselmann and Ranocha (`arXiv:2508.04112v2`) by proving the sharp
repaired Dafermos relative-energy convergence theorems (`O(τ)` with well-prepared initial data for
`m ≥ 3`, `O(τ)` with unmodified initial data when `μ = 0` covering KdV and Gardner, `O(√τ)` with
unmodified initial data when `μ ≥ 0` and `m ≥ 3`, and compact-range `C^2` flux `O(τ)` convergence),
constructing two compiling periodic counterexamples to unmodified-initial-data `O(τ)` convergence
when `μ > 0`, and exhibiting a non-constant smooth `2π`-periodic witness for `m = 3` and `μ > 0`.

## Main declarations
* `spatialOdd_wellPrepared_isBigO_of_taylor`, `convergence_spatial_odd_wellPrepared`,
  `convergence_spatial_odd_mu_zero`, `convergence_spatial_odd_unmodified_sqrt`,
  `convergence_spatial_odd_of_compact_range`.
* `not_convergence_spatial_odd_unmodified_init_of_mu_pos`,
  `not_convergence_spatial_odd_m_eq_one`.
* `exists_nonconst_spatial_odd_convergence_witness`.

## Source correspondence
* Theorem 3.2 (lines 855–871 of `arXiv:2508.04112v2`).

## Formalization notes
In Theorem 3.2 (lines 855–871 of `arXiv:2508.04112v2`), the printed
initial condition `q|_{t=0} = (u_0, \partial_x u_0, \dots, \partial_x^{m-1} u_0)` omits the
`-(\sigma_0 \mu) \partial_x u_0` correction in the `(m-1)`-st component matching
Eq. (3.12) (line 787) and does not exclude `m = 1` when `\mu > 0`:
1. `not_convergence_spatial_odd_unmodified_init_of_mu_pos` exhibits a smooth `2π`-periodic limit
   solution (`m = 3`, `f = 0`, `\mu = 1`, `\sigma_0 = 1`) and exact smooth `2π`-periodic entropy
   solutions initialized at `(u_0, \partial_x u_0, \partial_{xx} u_0)` whose third error term is at
   least `\sqrt{\pi \tau}` as `\tau \to 0^+`, refuting `\mathcal{O}(\tau)`.
2. `not_convergence_spatial_odd_m_eq_one` exhibits a smooth `2π`-periodic limit solution (`m = 1`,
   `f = 0`, `\mu = 1`, `\sigma_0 = 1`) and exact smooth `2π`-periodic entropy solutions whose
   primary error `\|u - q_0\|_{L^\infty L^2}` stays bounded below by a positive constant
   independent of `\tau`.
3. Sharp repaired convergence statements hold as `\mathcal{O}(\tau)` under well-prepared initial
   data (`convergence_spatial_odd_wellPrepared`), `\mathcal{O}(\tau)` under unmodified initial data
   when `\mu = 0` (`convergence_spatial_odd_mu_zero`), and `\mathcal{O}(\sqrt{\tau})` under
   unmodified initial data when `\mu \ge 0`, `m \ge 3` (`convergence_spatial_odd_unmodified_sqrt`).
-/

public section
noncomputable section
namespace Papers.arxiv_2508_04112

open Filter MeasureTheory Set TopologicalSpace Asymptotics
open scoped ContDiff ENNReal NNReal Topology

/-! ### Section 1: Sharp repaired asymptotic convergence theorems -/

/-- Master asymptotic `O(τ)` convergence theorem for odd-order spatial hyperbolizations under local
`C^1` flux Lipschitz/Taylor hypotheses and `spatialOddWellPreparedInit`. -/
theorem spatialOdd_wellPrepared_isBigO_of_taylor {L T : ℝ} [Fact (0 < L)] {m : ℕ}
    (hodd : Odd m) {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f) {μ σ₀ : ℝ} (hμ : 0 ≤ μ)
    (hσ : σ₀ = 1 ∨ σ₀ = -1) (hcase : (m = 1 ∧ μ = 0) ∨ 3 ≤ m) (hT : 0 < T)
    {u : ℝ → AddCircle L → ℝ} {u₀ : AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T ⊤ m u) (hu₀ : MemPeriodicSpaceWkp L ⊤ m u₀)
    (hlim : IsSpatialOddLimitSolution L T m f μ σ₀ u₀ u)
    {q : ℝ → Fin m → ℝ → AddCircle L → ℝ}
    (hq : ∀ τ > 0,
      IsSpatialOddEntropySolution L T m f μ σ₀ τ (spatialOddWellPreparedInit m μ σ₀ u₀) (q τ))
    {M_tay L_lip : ℝ} (hM_tay : 0 ≤ M_tay) (hL_lip : 0 ≤ L_lip)
    (htaylor : ∀ τ ∈ Ioc (0 : ℝ) 1,
      ∀ᵐ z : ℝ × AddCircle L ∂((volume.restrict (Ioo 0 T)).prod volume),
        |f (q τ ⟨0, hodd.pos⟩ z.1 z.2) -
          f (evalJetPoly L T m u τ (oddFullJet m μ σ₀ ⟨0, hodd.pos⟩) z.1 z.2) -
          deriv f (evalJetPoly L T m u τ (oddFullJet m μ σ₀ ⟨0, hodd.pos⟩) z.1 z.2) *
            (q τ ⟨0, hodd.pos⟩ z.1 z.2 -
              evalJetPoly L T m u τ (oddFullJet m μ σ₀ ⟨0, hodd.pos⟩) z.1 z.2)| ≤
        M_tay * (q τ ⟨0, hodd.pos⟩ z.1 z.2 -
          evalJetPoly L T m u τ (oddFullJet m μ σ₀ ⟨0, hodd.pos⟩) z.1 z.2) ^ 2)
    (hlip : ∀ τ ∈ Ioc (0 : ℝ) 1,
      ∀ᵐ z : ℝ × AddCircle L ∂((volume.restrict (Ioo 0 T)).prod volume),
        |deriv f (evalJetPoly L T m u τ (oddFullJet m μ σ₀ ⟨0, hodd.pos⟩) z.1 z.2) -
          deriv f (u z.1 z.2)| ≤
        L_lip * |evalJetPoly L T m u τ (oddFullJet m μ σ₀ ⟨0, hodd.pos⟩) z.1 z.2 - u z.1 z.2|) :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Ioi 0))
      (fun τ ↦ linfL2Norm T (fun t x ↦ u t x - q τ ⟨0, hodd.pos⟩ t x) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ 1 ≤ j.val ∧ j.val < m - 1),
          Real.sqrt τ * linfL2Norm T (fun t x ↦ weakPartial L T ⊤ m 0 j.val u t x - q τ j t x) +
        Real.sqrt τ * linfL2Norm T (fun t x ↦
          σ₀ * weakPartial L T ⊤ m 0 (m - 1) u t x - μ * weakPartial L T ⊤ m 0 1 u t x -
            σ₀ * q τ ⟨m - 1, Nat.sub_lt hodd.pos zero_lt_one⟩ t x)) id := by
  have hm_pos : 0 < m := hodd.pos
  have hσ2 : σ₀ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have htr : HasInitialL2Trace L u u₀ :=
    ((isSpatialOddLimitSolution_iff L T m f μ σ₀ u₀ u).1 hlim).1
  let P : Fin m → JetPoly := oddFullJet m μ σ₀
  obtain ⟨hP_max, hP_pure, -, hPj_z, hPm_z, -⟩ := oddFullJet_props hodd hσ2 hcase
  obtain ⟨C_res, hC_res_nn, K, hK_nn, hrel⟩ := spatialOdd_relEntropy_bound hodd hf1 hμ hσ hcase hT
    hu hu₀ hlim (fun τ hτ ↦ hq τ hτ.1) hM_tay hL_lip htaylor hlip
  choose C0 hC0_nn hC0_bd using fun j : Fin m ↦
    let ⟨Cj, hCj0, hCj⟩ := exists_tau_error_bound_evalJetPoly hT hm_pos hu hu₀ (hP_max j)
    (⟨Cj, hCj0, fun τ hτ ↦ (hCj τ hτ).2⟩ : ∃ Cj ≥ 0, ∀ τ ∈ Ioc (0 : ℝ) 1,
      ∫ x : AddCircle L,
        (evalJetInit L T m u u₀ τ (P j) x - evalJetInit L T m u u₀ τ (P j).tauZeroPart x) ^ 2 ≤
          (Cj * τ) ^ 2)
  have hinit_z (j : Fin m) (τ : ℝ) :
      evalJetInit L T m u u₀ τ (P j).tauZeroPart = spatialOddWellPreparedInit m μ σ₀ u₀ j := by
    rw [evalJetInit_tauZeroPart_of_tauZeroPureSpace L T m u u₀ τ (hP_pure j),
      spatialOddWellPreparedInit_apply]
    by_cases hj : j.val < m - 1
    · simp only [hj, ↓reduceIte]; rw [hPj_z j hj]; simp [JetPoly.single_def]
    · have hjm : j = ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩ :=
        Fin.ext (by have := j.isLt; dsimp only; omega)
      simp only [hj, ↓reduceIte]; rw [hjm, hPm_z]
      rcases hcase with ⟨rfl, rfl⟩ | hm3
      · simp [show ¬ (3 ≤ 1) by decide, JetPoly.single_def]
      · simp [hm3, JetPoly.single_def, JetPoly.add_def, sub_eq_add_neg]
  have hqInit_l2 (j : Fin m) : MemLp (spatialOddWellPreparedInit m μ σ₀ u₀ j) 2 volume :=
    ((isSpatialOddEntropySolution_iff L T m f μ σ₀ 1
      (spatialOddWellPreparedInit m μ σ₀ u₀) (q 1)).1 (hq 1 zero_lt_one)).memLp_init j
  set C_init : ℝ := ∑ j : Fin m, (1 / 2 : ℝ) * (C0 j) ^ 2
  have hC_init_nn : 0 ≤ C_init :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (by norm_num) (sq_nonneg _)
  set C_E : ℝ := (C_init + C_res) * Real.exp (K * T)
  have hC_E_nn : 0 ≤ C_E := by positivity
  have hE_le (τ : ℝ) (hτ : τ ∈ Ioc (0 : ℝ) 1) :
      (weightedRelEntropyInit (spatialWeights m τ) (spatialOddWellPreparedInit m μ σ₀ u₀)
        (fun j ↦ evalJetInit L T m u u₀ τ (P j)) + C_res * τ ^ 2) * Real.exp (K * T) ≤
        C_E * τ ^ 2 := by
    have hw_le (j : Fin m) : spatialWeights m τ j / 2 ≤ 1 / 2 := by
      rw [spatialWeights_apply]; split_ifs <;> linarith [hτ.2]
    have hinit_le : weightedRelEntropyInit (spatialWeights m τ)
        (spatialOddWellPreparedInit m μ σ₀ u₀) (fun j ↦ evalJetInit L T m u u₀ τ (P j)) ≤
        C_init * τ ^ 2 := by
      rw [weightedRelEntropyInit_oddFullJet_eq_sum hodd hσ2 hcase hT hu hu₀ htr hqInit_l2 τ]
      calc ∑ j : Fin m, (spatialWeights m τ j / 2) * ∫ x : AddCircle L,
              (spatialOddWellPreparedInit m μ σ₀ u₀ j x - evalJetInit L T m u u₀ τ (P j) x) ^ 2
          ≤ ∑ j : Fin m, (1 / 2 : ℝ) * (C0 j * τ) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            have hij := hC0_bd j τ hτ
            rw [hinit_z j τ, show (fun x ↦ (evalJetInit L T m u u₀ τ (P j) x -
                spatialOddWellPreparedInit m μ σ₀ u₀ j x) ^ 2) =
                fun x ↦ (spatialOddWellPreparedInit m μ σ₀ u₀ j x -
                  evalJetInit L T m u u₀ τ (P j) x) ^ 2 by ext; ring] at hij
            exact mul_le_mul (hw_le j) hij (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num)
        _ = C_init * τ ^ 2 := by
            dsimp only [C_init]; rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
    dsimp only [C_E]
    have hsum : weightedRelEntropyInit (spatialWeights m τ)
        (spatialOddWellPreparedInit m μ σ₀ u₀) (fun j ↦ evalJetInit L T m u u₀ τ (P j)) +
        C_res * τ ^ 2 ≤ (C_init + C_res) * τ ^ 2 := by linarith
    exact (mul_le_mul_of_nonneg_right hsum (Real.exp_pos _).le).trans_eq (by ring)
  obtain ⟨C3, hC3_nn, h3⟩ := spatialOdd_threeTerm_le_of_relEntropy hodd hσ hcase hT hu hu₀
    (fun τ hτ j ↦ ((isSpatialOddEntropySolution_iff L T m f μ σ₀ τ
      (spatialOddWellPreparedInit m μ σ₀ u₀) (q τ)).1 (hq τ hτ.1)).memLinfL2 j)
    (E_bd := fun τ ↦ C_E * τ ^ 2) (fun τ hτ ↦ by positivity)
    (fun τ hτ ↦ (hrel τ hτ).mono fun t ht ↦ ht.trans (hE_le τ hτ))
  refine isBigO_id_nhdsWithin_Ioi_of_le ⟨C3 + (m + 1 : ℝ) * Real.sqrt (2 * C_E), by positivity,
    1, zero_lt_one, fun τ hτ ↦ ?_⟩
  have hτ_Ioc : τ ∈ Ioc (0 : ℝ) 1 := ⟨hτ.1, hτ.2.le⟩
  obtain ⟨h_nn, h_bd⟩ := h3 τ hτ_Ioc
  refine ⟨h_nn, h_bd.trans_eq ?_⟩
  rw [show 2 * (C_E * τ ^ 2) = (2 * C_E) * τ ^ 2 by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_sq hτ.1.le]; ring

/-- Repaired `O(τ)` convergence of the odd-order spatial hyperbolic relaxation for `Odd m`, `3 ≤ m`,
and `0 ≤ μ` under `spatialOddWellPreparedInit` when `f ∈ W^{2,∞}_{\mathrm{loc}}(ℝ)` has bounded
second weak derivative. -/
theorem convergence_spatial_odd_wellPrepared {L T : ℝ} [Fact (0 < L)] {m : ℕ}
    (hodd : Odd m) (hm : 3 ≤ m) {f : ℝ → ℝ} (hf : MemW2InftyLoc f)
    (hf₂ : HasBoundedSecondWeakDeriv f) {μ σ₀ : ℝ} (hμ : 0 ≤ μ) (hσ : σ₀ = 1 ∨ σ₀ = -1)
    (hT : 0 < T) {u : ℝ → AddCircle L → ℝ} {u₀ : AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T ⊤ m u) (hu₀ : MemPeriodicSpaceWkp L ⊤ m u₀)
    (hlim : IsSpatialOddLimitSolution L T m f μ σ₀ u₀ u)
    {q : ℝ → Fin m → ℝ → AddCircle L → ℝ}
    (hq : ∀ τ > 0,
      IsSpatialOddEntropySolution L T m f μ σ₀ τ (spatialOddWellPreparedInit m μ σ₀ u₀) (q τ)) :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Ioi 0))
      (fun τ ↦ linfL2Norm T (fun t x ↦ u t x - q τ ⟨0, hodd.pos⟩ t x) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ 1 ≤ j.val ∧ j.val < m - 1),
          Real.sqrt τ * linfL2Norm T (fun t x ↦ weakPartial L T ⊤ m 0 j.val u t x - q τ j t x) +
        Real.sqrt τ * linfL2Norm T (fun t x ↦
          σ₀ * weakPartial L T ⊤ m 0 (m - 1) u t x - μ * weakPartial L T ⊤ m 0 1 u t x -
            σ₀ * q τ ⟨m - 1, Nat.sub_lt hodd.pos zero_lt_one⟩ t x)) id := by
  obtain ⟨M, hM, htay, hlip⟩ := hf.exists_taylor_sq_and_lipschitz_deriv hf₂
  exact spatialOdd_wellPrepared_isBigO_of_taylor hodd hf.contDiff_one hμ hσ (Or.inr hm) hT
    hu hu₀ hlim hq hM (mul_nonneg zero_le_two hM)
    (fun _ _ ↦ .of_forall fun _ ↦ htay _ _) (fun _ _ ↦ .of_forall fun _ ↦ hlip _ _)

/-- Exact `O(τ)` convergence of the purely dispersive (`μ = 0`) odd-order spatial hyperbolic
relaxation for all `Odd m` with unmodified initial data `fun j ↦ spaceWeakDeriv j.val u₀`. -/
theorem convergence_spatial_odd_mu_zero {L T : ℝ} [Fact (0 < L)] {m : ℕ}
    (hodd : Odd m) {f : ℝ → ℝ} (hf : MemW2InftyLoc f) (hf₂ : HasBoundedSecondWeakDeriv f)
    {σ₀ : ℝ} (hσ : σ₀ = 1 ∨ σ₀ = -1) (hT : 0 < T)
    {u : ℝ → AddCircle L → ℝ} {u₀ : AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T ⊤ m u) (hu₀ : MemPeriodicSpaceWkp L ⊤ m u₀)
    (hlim : IsSpatialOddLimitSolution L T m f 0 σ₀ u₀ u)
    {q : ℝ → Fin m → ℝ → AddCircle L → ℝ}
    (hq : ∀ τ > 0,
      IsSpatialOddEntropySolution L T m f 0 σ₀ τ (fun j : Fin m ↦ spaceWeakDeriv j.val u₀) (q τ)) :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Ioi 0))
      (fun τ ↦ linfL2Norm T (fun t x ↦ u t x - q τ ⟨0, hodd.pos⟩ t x) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ 1 ≤ j.val ∧ j.val < m - 1),
          Real.sqrt τ * linfL2Norm T (fun t x ↦ weakPartial L T ⊤ m 0 j.val u t x - q τ j t x) +
        Real.sqrt τ * linfL2Norm T (fun t x ↦
          σ₀ * weakPartial L T ⊤ m 0 (m - 1) u t x - 0 * weakPartial L T ⊤ m 0 1 u t x -
            σ₀ * q τ ⟨m - 1, Nat.sub_lt hodd.pos zero_lt_one⟩ t x)) id := by
  have hcase : (m = 1 ∧ (0 : ℝ) = 0) ∨ 3 ≤ m := by
    obtain ⟨p, rfl⟩ := hodd
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (by omega)
  obtain ⟨M, hM, htay, hlip⟩ := hf.exists_taylor_sq_and_lipschitz_deriv hf₂
  exact spatialOdd_wellPrepared_isBigO_of_taylor hodd hf.contDiff_one le_rfl hσ hcase hT hu hu₀ hlim
    (by simpa [spatialOddWellPreparedInit_zero_mu] using hq) hM (mul_nonneg zero_le_two hM)
    (fun _ _ ↦ .of_forall fun _ ↦ htay _ _) (fun _ _ ↦ .of_forall fun _ ↦ hlip _ _)

/-- Sharp `O(√τ)` convergence of the odd-order spatial hyperbolic relaxation (`Odd m`, `3 ≤ m`,
`0 ≤ μ`) under literal unmodified initial data `fun j ↦ spaceWeakDeriv j.val u₀`. -/
theorem convergence_spatial_odd_unmodified_sqrt {L T : ℝ} [Fact (0 < L)] {m : ℕ}
    (hodd : Odd m) (hm : 3 ≤ m) {f : ℝ → ℝ} (hf : MemW2InftyLoc f)
    (hf₂ : HasBoundedSecondWeakDeriv f) {μ σ₀ : ℝ} (hμ : 0 ≤ μ) (hσ : σ₀ = 1 ∨ σ₀ = -1)
    (hT : 0 < T) {u : ℝ → AddCircle L → ℝ} {u₀ : AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T ⊤ m u) (hu₀ : MemPeriodicSpaceWkp L ⊤ m u₀)
    (hlim : IsSpatialOddLimitSolution L T m f μ σ₀ u₀ u)
    {q : ℝ → Fin m → ℝ → AddCircle L → ℝ}
    (hq : ∀ τ > 0,
      IsSpatialOddEntropySolution L T m f μ σ₀ τ (fun j : Fin m ↦ spaceWeakDeriv j.val u₀) (q τ)) :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Ioi 0))
      (fun τ ↦ linfL2Norm T (fun t x ↦ u t x - q τ ⟨0, hodd.pos⟩ t x) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ 1 ≤ j.val ∧ j.val < m - 1),
          Real.sqrt τ * linfL2Norm T (fun t x ↦ weakPartial L T ⊤ m 0 j.val u t x - q τ j t x) +
        Real.sqrt τ * linfL2Norm T (fun t x ↦
          σ₀ * weakPartial L T ⊤ m 0 (m - 1) u t x - μ * weakPartial L T ⊤ m 0 1 u t x -
            σ₀ * q τ ⟨m - 1, Nat.sub_lt hodd.pos zero_lt_one⟩ t x)) Real.sqrt := by
  have hm_pos : 0 < m := hodd.pos
  have hσ2 : σ₀ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have htr : HasInitialL2Trace L u u₀ :=
    ((isSpatialOddLimitSolution_iff L T m f μ σ₀ u₀ u).1 hlim).1
  have hcase : (m = 1 ∧ μ = 0) ∨ 3 ≤ m := Or.inr hm
  let P : Fin m → JetPoly := oddFullJet m μ σ₀
  obtain ⟨hP_max, hP_pure, -, hPj_z, hPm_z, -⟩ := oddFullJet_props hodd hσ2 hcase
  obtain ⟨M, hM, htay, hlip⟩ := hf.exists_taylor_sq_and_lipschitz_deriv hf₂
  obtain ⟨C_res, hC_res_nn, K, _, hrel⟩ := spatialOdd_relEntropy_bound hodd hf.contDiff_one hμ hσ
    hcase hT hu hu₀ hlim (fun τ hτ ↦ hq τ hτ.1) hM (mul_nonneg zero_le_two hM)
    (fun _ _ ↦ .of_forall fun _ ↦ htay _ _) (fun _ _ ↦ .of_forall fun _ ↦ hlip _ _)
  choose C0 hC0_nn hC0_bd using fun j : Fin m ↦
    let ⟨Cj, hCj0, hCj⟩ := exists_tau_error_bound_evalJetPoly hT hm_pos hu hu₀ (hP_max j)
    (⟨Cj, hCj0, fun τ hτ ↦ (hCj τ hτ).2⟩ : ∃ Cj ≥ 0, ∀ τ ∈ Ioc (0 : ℝ) 1,
      ∫ x : AddCircle L,
        (evalJetInit L T m u u₀ τ (P j) x - evalJetInit L T m u u₀ τ (P j).tauZeroPart x) ^ 2 ≤
          (Cj * τ) ^ 2)
  let qInit0 : Fin m → AddCircle L → ℝ := fun j ↦ spaceWeakDeriv j.val u₀
  have hqInit_l2 (j : Fin m) : MemLp (qInit0 j) 2 volume :=
    ((isSpatialOddEntropySolution_iff L T m f μ σ₀ 1 qInit0 (q 1)).1
      (hq 1 zero_lt_one)).memLp_init j
  have hux_l2 : MemLp (spaceWeakDeriv 1 u₀) 2 volume := hqInit_l2 ⟨1, by omega⟩
  have hux_int : Integrable (fun x : AddCircle L ↦ (σ₀ * μ * spaceWeakDeriv 1 u₀ x) ^ 2) volume :=
    (hux_l2.const_smul (σ₀ * μ)).integrable_sq
  set I_ux : ℝ := ∫ x : AddCircle L, (σ₀ * μ * spaceWeakDeriv 1 u₀ x) ^ 2
  have hI_ux_nn : 0 ≤ I_ux := integral_nonneg fun _ ↦ sq_nonneg _
  set C_init : ℝ := ∑ j : Fin m, ((C0 j) ^ 2 + I_ux)
  have hC_init_nn : 0 ≤ C_init := Finset.sum_nonneg fun j _ ↦ add_nonneg (sq_nonneg _) hI_ux_nn
  set C_E : ℝ := (C_init + C_res) * Real.exp (K * T)
  have hC_E_nn : 0 ≤ C_E := by positivity
  have hE_le (τ : ℝ) (hτ : τ ∈ Ioc (0 : ℝ) 1) :
      (weightedRelEntropyInit (spatialWeights m τ) qInit0
        (fun j ↦ evalJetInit L T m u u₀ τ (P j)) + C_res * τ ^ 2) * Real.exp (K * T) ≤
        C_E * τ := by
    have hinit_le : weightedRelEntropyInit (spatialWeights m τ) qInit0
        (fun j ↦ evalJetInit L T m u u₀ τ (P j)) ≤ C_init * τ := by
      rw [weightedRelEntropyInit_oddFullJet_eq_sum hodd hσ2 hcase hT hu hu₀ htr hqInit_l2 τ]
      calc ∑ j : Fin m, (spatialWeights m τ j / 2) *
              ∫ x : AddCircle L, (qInit0 j x - evalJetInit L T m u u₀ τ (P j) x) ^ 2
          ≤ ∑ j : Fin m, ((C0 j) ^ 2 + I_ux) * τ := Finset.sum_le_sum fun j _ ↦ by
            have hij := hC0_bd j τ hτ
            by_cases hj : j.val < m - 1
            · have hz_eq : evalJetInit L T m u u₀ τ (P j).tauZeroPart = qInit0 j := by
                rw [evalJetInit_tauZeroPart_of_tauZeroPureSpace L T m u u₀ τ (hP_pure j),
                  hPj_z j hj]; simp [JetPoly.single_def, qInit0]
              rw [hz_eq, show (fun x ↦ (evalJetInit L T m u u₀ τ (P j) x - qInit0 j x) ^ 2) =
                fun x ↦ (qInit0 j x - evalJetInit L T m u u₀ τ (P j) x) ^ 2 by ext; ring] at hij
              have hw_le : spatialWeights m τ j / 2 ≤ 1 := by
                rw [spatialWeights_apply]; split_ifs <;> linarith [hτ.2]
              have hτ2 : (C0 j * τ) ^ 2 ≤ (C0 j) ^ 2 * τ := by
                nlinarith [sq_nonneg (C0 j), hτ.1, hτ.2]
              have hint_nn : 0 ≤ ∫ x : AddCircle L,
                  (qInit0 j x - evalJetInit L T m u u₀ τ (P j) x) ^ 2 :=
                integral_nonneg fun _ ↦ sq_nonneg _
              calc (spatialWeights m τ j / 2) *
                      ∫ x : AddCircle L, (qInit0 j x - evalJetInit L T m u u₀ τ (P j) x) ^ 2
                  ≤ 1 * (C0 j * τ) ^ 2 := mul_le_mul hw_le hij hint_nn zero_le_one
                _ ≤ (C0 j) ^ 2 * τ := by linarith
                _ ≤ ((C0 j) ^ 2 + I_ux) * τ := by nlinarith [hI_ux_nn, hτ.1]
            · have hjm : j = ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩ :=
                Fin.ext (by have := j.isLt; dsimp only; omega)
              have hz_eq : evalJetInit L T m u u₀ τ (P j).tauZeroPart =
                  fun x ↦ qInit0 j x - σ₀ * μ * spaceWeakDeriv 1 u₀ x := by
                rw [evalJetInit_tauZeroPart_of_tauZeroPureSpace L T m u u₀ τ (hP_pure j),
                  hjm, hPm_z]
                ext x; simp [hm, JetPoly.single_def, JetPoly.add_def, qInit0]; ring
              have hw_eq : spatialWeights m τ j / 2 = τ / 2 := by
                rw [spatialWeights_apply]; simp [show j.val ≠ 0 by omega]
              have hp0_l2 : MemLp (evalJetInit L T m u u₀ τ (P j).tauZeroPart) 2 volume := by
                rw [hz_eq]; exact (hqInit_l2 j).sub (hux_l2.const_smul (σ₀ * μ))
              have hp_int : Integrable (fun x : AddCircle L ↦
                  (evalJetInit L T m u u₀ τ (P j) x -
                    evalJetInit L T m u u₀ τ (P j).tauZeroPart x) ^ 2) volume :=
                ((hasInitialL2Trace_iff.1 (hasInitialL2Trace_evalJetPoly hT hm_pos hu hu₀ htr τ
                  (hP_max j))).1.sub hp0_l2).integrable_sq
              have hpt_sq (x : AddCircle L) :
                  (qInit0 j x - evalJetInit L T m u u₀ τ (P j) x) ^ 2 ≤
                    2 * (σ₀ * μ * spaceWeakDeriv 1 u₀ x) ^ 2 +
                    2 * (evalJetInit L T m u u₀ τ (P j) x -
                      evalJetInit L T m u u₀ τ (P j).tauZeroPart x) ^ 2 := by
                have hz_x := congrFun hz_eq x
                change evalJetInit L T m u u₀ τ (P j).tauZeroPart x =
                  qInit0 j x - σ₀ * μ * spaceWeakDeriv 1 u₀ x at hz_x
                have hdiff_eq : qInit0 j x - evalJetInit L T m u u₀ τ (P j) x =
                    (σ₀ * μ * spaceWeakDeriv 1 u₀ x) -
                      (evalJetInit L T m u u₀ τ (P j) x -
                        evalJetInit L T m u u₀ τ (P j).tauZeroPart x) := by linarith
                rw [hdiff_eq]
                nlinarith [sq_nonneg ((σ₀ * μ * spaceWeakDeriv 1 u₀ x) +
                  (evalJetInit L T m u u₀ τ (P j) x -
                    evalJetInit L T m u u₀ τ (P j).tauZeroPart x))]
              have hint_diff : Integrable (fun x : AddCircle L ↦
                  (qInit0 j x - evalJetInit L T m u u₀ τ (P j) x) ^ 2) volume :=
                ((hqInit_l2 j).sub (hasInitialL2Trace_iff.1 (hasInitialL2Trace_evalJetPoly hT
                  hm_pos hu hu₀ htr τ (hP_max j))).1).integrable_sq
              have hint_le : ∫ x : AddCircle L,
                  (qInit0 j x - evalJetInit L T m u u₀ τ (P j) x) ^ 2 ≤
                  2 * I_ux + 2 * (C0 j * τ) ^ 2 := by
                refine (integral_mono hint_diff
                  (Integrable.fun_add (hux_int.const_mul 2) (hp_int.const_mul 2)) hpt_sq).trans ?_
                rw [integral_add (hux_int.const_mul 2) (hp_int.const_mul 2),
                  integral_const_mul, integral_const_mul]
                exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hij zero_le_two)
              rw [hw_eq]
              have hτ2 : (C0 j * τ) ^ 2 ≤ (C0 j) ^ 2 := by
                rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hτ.1.le hτ.2)
              nlinarith [hτ.1]
        _ = C_init * τ := by dsimp only [C_init]; rw [Finset.sum_mul]
    have hτ2_le : C_res * τ ^ 2 ≤ C_res * τ := by
      have hsq : τ ^ 2 ≤ τ := by nlinarith [hτ.1, hτ.2]
      exact mul_le_mul_of_nonneg_left hsq hC_res_nn
    dsimp only [C_E]
    exact (mul_le_mul_of_nonneg_right (add_le_add hinit_le hτ2_le)
      (Real.exp_pos _).le).trans_eq (by ring)
  obtain ⟨C3, hC3_nn, h3⟩ := spatialOdd_threeTerm_le_of_relEntropy hodd hσ hcase hT hu hu₀
    (fun τ hτ j ↦ ((isSpatialOddEntropySolution_iff L T m f μ σ₀ τ qInit0 (q τ)).1
      (hq τ hτ.1)).memLinfL2 j)
    (E_bd := fun τ ↦ C_E * τ) (fun τ hτ ↦ mul_nonneg hC_E_nn hτ.1.le)
    (fun τ hτ ↦ (hrel τ hτ).mono fun t ht ↦ ht.trans (hE_le τ hτ))
  refine Asymptotics.isBigO_iff.2 ⟨C3 + (m + 1 : ℝ) * Real.sqrt (2 * C_E), ?_⟩
  filter_upwards [inter_mem_nhdsWithin _ (Iio_mem_nhds zero_lt_one)] with τ hτ
  have hτ_Ioc : τ ∈ Ioc (0 : ℝ) 1 := ⟨hτ.1, hτ.2.le⟩
  obtain ⟨h_nn, h_bd⟩ := h3 τ hτ_Ioc
  rw [Real.norm_of_nonneg h_nn, Real.norm_of_nonneg (Real.sqrt_nonneg τ)]
  have hτ_le_sqrt : τ ≤ Real.sqrt τ := by
    have h1 : Real.sqrt τ ≤ 1 := by simpa using Real.sqrt_le_sqrt hτ.2.le
    calc τ = Real.sqrt τ * Real.sqrt τ := (Real.mul_self_sqrt hτ.1.le).symm
      _ ≤ 1 * Real.sqrt τ := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg τ)
      _ = Real.sqrt τ := one_mul _
  have hsq_eq : Real.sqrt (2 * (C_E * τ)) = Real.sqrt (2 * C_E) * Real.sqrt τ := by
    rw [← mul_assoc, Real.sqrt_mul (by positivity)]
  rw [hsq_eq] at h_bd
  nlinarith

/-- Compact-range `C^2(ℝ)` flux variant of odd-order `O(τ)` convergence (covering cubic Gardner
fluxes without requiring `f'' ∈ L^∞(ℝ)` globally). -/
theorem convergence_spatial_odd_of_compact_range {L T : ℝ} [Fact (0 < L)] {m : ℕ}
    (hodd : Odd m) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {μ σ₀ : ℝ} (hμ : 0 ≤ μ)
    (hσ : σ₀ = 1 ∨ σ₀ = -1) (hcase : (m = 1 ∧ μ = 0) ∨ 3 ≤ m) (hT : 0 < T)
    {u : ℝ → AddCircle L → ℝ} {u₀ : AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T ⊤ m u) (hu₀ : MemPeriodicSpaceWkp L ⊤ m u₀)
    (hlim : IsSpatialOddLimitSolution L T m f μ σ₀ u₀ u)
    {q : ℝ → Fin m → ℝ → AddCircle L → ℝ}
    (hq : ∀ τ > 0,
      IsSpatialOddEntropySolution L T m f μ σ₀ τ (spatialOddWellPreparedInit m μ σ₀ u₀) (q τ))
    {R : ℝ} (hR : 0 < R)
    (hu_R : ∀ᵐ z : ℝ × AddCircle L ∂((volume.restrict (Ioo 0 T)).prod volume), |u z.1 z.2| ≤ R)
    (hq_R : ∀ τ ∈ Ioc (0 : ℝ) 1,
      ∀ᵐ z : ℝ × AddCircle L ∂((volume.restrict (Ioo 0 T)).prod volume),
        |q τ ⟨0, hodd.pos⟩ z.1 z.2| ≤ R) :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Ioi 0))
      (fun τ ↦ linfL2Norm T (fun t x ↦ u t x - q τ ⟨0, hodd.pos⟩ t x) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ 1 ≤ j.val ∧ j.val < m - 1),
          Real.sqrt τ * linfL2Norm T (fun t x ↦ weakPartial L T ⊤ m 0 j.val u t x - q τ j t x) +
        Real.sqrt τ * linfL2Norm T (fun t x ↦
          σ₀ * weakPartial L T ⊤ m 0 (m - 1) u t x - μ * weakPartial L T ⊤ m 0 1 u t x -
            σ₀ * q τ ⟨m - 1, Nat.sub_lt hodd.pos zero_lt_one⟩ t x)) id := by
  have hm_pos : 0 < m := hodd.pos
  have hσ2 : σ₀ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨hP_max, -, -, -, -, -⟩ := oddFullJet_props hodd hσ2 hcase
  obtain ⟨B_bar, hB_bar_nn, hB_bar⟩ := exists_uniform_bound_evalJetPoly hu
    ((hP_max ⟨0, hm_pos⟩).mono (Nat.sub_le m 1))
  set R_tot : ℝ := R + B_bar
  have hR_tot : 0 < R_tot := by positivity
  obtain ⟨M_tay, hM_tay, htay_Icc⟩ := exists_taylor_sq_on_Icc_of_contDiff hf hR_tot
  have hdf1 : ContDiff ℝ 1 (deriv f) := by
    simpa only [show (2 : WithTop ℕ∞) = 1 + 1 from rfl] using (contDiff_succ_iff_deriv.1 hf).2.2
  obtain ⟨K_lip, hK_lip⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hdf1.continuous_deriv le_rfl).continuousOn :
      ContinuousOn (deriv (deriv f)) (Icc (-R_tot) R_tot))
  have hK_lip_nn : 0 ≤ K_lip := (norm_nonneg _).trans (hK_lip 0 ⟨by linarith, by linarith⟩)
  have hlip_Icc : ∀ x ∈ Icc (-R_tot) R_tot, ∀ y ∈ Icc (-R_tot) R_tot,
      |deriv f x - deriv f y| ≤ K_lip * |x - y| := fun x hx y hy ↦ by
    simpa only [Real.norm_eq_abs] using
      (convex_Icc (-R_tot) R_tot).norm_image_sub_le_of_norm_deriv_le
        (fun z _ ↦ hdf1.differentiable one_ne_zero z) (fun z hz ↦ hK_lip z hz) hy hx
  refine spatialOdd_wellPrepared_isBigO_of_taylor hodd (hf.of_le one_le_two) hμ hσ hcase hT
    hu hu₀ hlim hq hM_tay hK_lip_nn (fun τ hτ ↦ ?_) (fun τ hτ ↦ ?_)
  · filter_upwards [hq_R τ hτ, (hB_bar τ hτ).1] with z hqz hbz
    exact htay_Icc _ ⟨by linarith [(abs_le.1 hbz).1], by linarith [(abs_le.1 hbz).2]⟩
      _ ⟨by linarith [(abs_le.1 hqz).1], by linarith [(abs_le.1 hqz).2]⟩
  · filter_upwards [hu_R, (hB_bar τ hτ).1] with z huz hbz
    exact hlip_Icc _ ⟨by linarith [(abs_le.1 hbz).1], by linarith [(abs_le.1 hbz).2]⟩
      _ ⟨by linarith [(abs_le.1 huz).1], by linarith [(abs_le.1 huz).2]⟩

/-! ### Section 2: Fourier-1 ODE helper infrastructure, counterexamples, and witness -/

private instance instFactTwoPiPos_odd : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
private abbrev OddVec6 : Type := EuclideanSpace ℝ (Fin 6)
private def cos2Pi_odd : AddCircle (2 * Real.pi) → ℝ := Real.cos_periodic.lift
private def sin2Pi_odd : AddCircle (2 * Real.pi) → ℝ := Real.sin_periodic.lift
@[simp] private lemma cos2Pi_odd_coe (x : ℝ) :
    cos2Pi_odd (x : AddCircle (2 * Real.pi)) = Real.cos x := Real.cos_periodic.lift_coe x
@[simp] private lemma sin2Pi_odd_coe (x : ℝ) :
    sin2Pi_odd (x : AddCircle (2 * Real.pi)) = Real.sin x := Real.sin_periodic.lift_coe x

/-- Fourier-1 real `6 × 6` generator matrix for `spatialOddFlux 3 0 1 τ` and
`spatialOddSource 3 1 1 τ`:
`∂_t q_0 + ∂_x q_2 = 0`, `∂_t q_1 - τ⁻¹ ∂_x q_1 = τ⁻¹ (-q_2 - q_1)`,
`∂_t q_2 + τ⁻¹ ∂_x q_0 = τ⁻¹ q_1`. -/
private def oddFourierMat (τ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j : Fin 6 ↦ match i.val, j.val with
    | 0, 5 => -1 | 1, 4 => 1
    | 2, 2 => -τ⁻¹ | 2, 3 => τ⁻¹ | 2, 4 => -τ⁻¹
    | 3, 2 => -τ⁻¹ | 3, 3 => -τ⁻¹ | 3, 5 => -τ⁻¹
    | 4, 1 => -τ⁻¹ | 4, 2 => τ⁻¹
    | 5, 0 => τ⁻¹ | 5, 3 => τ⁻¹
    | _, _ => 0

private def oddFourierOp (τ : ℝ) : OddVec6 →L[ℝ] OddVec6 :=
  (Matrix.toEuclideanLin (oddFourierMat τ)).toContinuousLinearMap

private def oddFourierSol (init : OddVec6) (τ t : ℝ) : OddVec6 :=
  NormedSpace.exp (t • oddFourierOp τ) init

private lemma hasDerivAt_oddFourierSol (init : OddVec6) (τ t : ℝ) :
    HasDerivAt (oddFourierSol init τ) (oddFourierOp τ (oddFourierSol init τ t)) t := by
  change HasDerivAt (fun s ↦ (NormedSpace.exp (s • oddFourierOp τ)) init)
    ((oddFourierOp τ) ((NormedSpace.exp (t • oddFourierOp τ)) init)) t
  exact ((hasDerivAt_exp_smul_const' (oddFourierOp τ) t).clm_apply
    (hasDerivAt_const t init)).congr_deriv (by simp)

private lemma hasDerivAt_oddFourierSol_coord (init : OddVec6) (τ t : ℝ) (k : Fin 6) :
    HasDerivAt (fun s ↦ (oddFourierSol init τ s).ofLp k)
      ((oddFourierOp τ (oddFourierSol init τ t)).ofLp k) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_oddFourierSol init τ t)

private lemma contDiff_oddFourierSol_coord (init : OddVec6) (τ : ℝ) (k : Fin 6) :
    ContDiff ℝ 1 (fun s ↦ (oddFourierSol init τ s).ofLp k) := by
  have hdiff : Differentiable ℝ (oddFourierSol init τ) := fun t ↦
    (hasDerivAt_oddFourierSol init τ t).differentiableAt
  refine contDiff_one_iff_deriv.2
    ⟨fun t ↦ (hasDerivAt_oddFourierSol_coord init τ t k).differentiableAt, ?_⟩
  rw [funext fun t ↦ (hasDerivAt_oddFourierSol_coord init τ t k).deriv]
  exact (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp
    ((oddFourierOp τ).continuous.comp hdiff.continuous)

private def oddFourierField (init : OddVec6) (τ : ℝ) :
    Fin 3 → ℝ → AddCircle (2 * Real.pi) → ℝ :=
  ![fun t x ↦ (oddFourierSol init τ t).ofLp 0 * cos2Pi_odd x +
      (oddFourierSol init τ t).ofLp 1 * sin2Pi_odd x,
    fun t x ↦ (oddFourierSol init τ t).ofLp 2 * cos2Pi_odd x +
      (oddFourierSol init τ t).ofLp 3 * sin2Pi_odd x,
    fun t x ↦ (oddFourierSol init τ t).ofLp 4 * cos2Pi_odd x +
      (oddFourierSol init τ t).ofLp 5 * sin2Pi_odd x]

private lemma isSpatialOddEntropySolution_oddFourierField (init : OddVec6) {τ : ℝ} (hτ : 0 < τ) :
    IsSpatialOddEntropySolution (2 * Real.pi) 1 3 (fun _ ↦ 0) 1 1 τ
      ![fun x ↦ init.ofLp 0 * cos2Pi_odd x + init.ofLp 1 * sin2Pi_odd x,
        fun x ↦ init.ofLp 2 * cos2Pi_odd x + init.ofLp 3 * sin2Pi_odd x,
        fun x ↦ init.ofLp 4 * cos2Pi_odd x + init.ofLp 5 * sin2Pi_odd x]
      (oddFourierField init τ) := by
  have hq_c1 : ∀ j : Fin 3, ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ oddFourierField init τ j z.1 z.2) := by
    have hc (k₁ k₂ : Fin 6) : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦
        (oddFourierSol init τ z.1).ofLp k₁ * cos2Pi_odd z.2 +
          (oddFourierSol init τ z.1).ofLp k₂ * sin2Pi_odd z.2) := by
      rw [show (fun z : ℝ × ℝ ↦ (oddFourierSol init τ z.1).ofLp k₁ * cos2Pi_odd z.2 +
          (oddFourierSol init τ z.1).ofLp k₂ * sin2Pi_odd z.2) = fun z ↦
          (oddFourierSol init τ z.1).ofLp k₁ * Real.cos z.2 +
            (oddFourierSol init τ z.1).ofLp k₂ * Real.sin z.2 from funext fun ⟨_, _⟩ ↦ by simp]
      exact (((contDiff_oddFourierSol_coord init τ k₁).comp contDiff_fst).mul
        (Real.contDiff_cos.comp contDiff_snd)).add
        (((contDiff_oddFourierSol_coord init τ k₂).comp contDiff_fst).mul
          (Real.contDiff_sin.comp contDiff_snd))
    intro j; fin_cases j <;> exact hc _ _
  have hsol0 : oddFourierSol init τ 0 = init := by
    simp [oddFourierSol, zero_smul, NormedSpace.exp_zero]
  refine isSpatialOddEntropySolution_of_classical (by decide) contDiff_const one_pos hτ.ne' hq_c1
    (fun j x ↦ by fin_cases j <;> simp [oddFourierField, hsol0]) fun j t _ x ↦ ?_
  have hop (k : Fin 6) : (oddFourierOp τ (oddFourierSol init τ t)).ofLp k =
      ∑ l : Fin 6, oddFourierMat τ k l * (oddFourierSol init τ t).ofLp l := by
    simp [oddFourierOp, Matrix.mulVec, dotProduct]
  have hdt_pair (k₁ k₂ : Fin 6) : deriv (fun s ↦
      (oddFourierSol init τ s).ofLp k₁ * Real.cos x +
        (oddFourierSol init τ s).ofLp k₂ * Real.sin x) t =
      (∑ l : Fin 6, oddFourierMat τ k₁ l * (oddFourierSol init τ t).ofLp l) * Real.cos x +
        (∑ l : Fin 6, oddFourierMat τ k₂ l * (oddFourierSol init τ t).ofLp l) * Real.sin x := by
    rw [← hop k₁, ← hop k₂]
    exact (((hasDerivAt_oddFourierSol_coord init τ t k₁).mul_const (Real.cos x)).add
      ((hasDerivAt_oddFourierSol_coord init τ t k₂).mul_const (Real.sin x))).deriv
  have hdx_pair (c₁ c₂ : ℝ) : HasDerivAt (fun y : ℝ ↦ c₁ * Real.cos y + c₂ * Real.sin y)
      (-c₁ * Real.sin x + c₂ * Real.cos x) x :=
    (((Real.hasDerivAt_cos x).const_mul c₁).add
      ((Real.hasDerivAt_sin x).const_mul c₂)).congr_deriv (by ring)
  set y := (oddFourierSol init τ t).ofLp
  have hbal (j₀ : Fin 3) (k₁ k₂ : Fin 6) (c₁ c₂ s₁ s₂ : ℝ)
      (hq_eq : ∀ s : ℝ, oddFourierField init τ j₀ s (x : AddCircle (2 * Real.pi)) =
        (oddFourierSol init τ s).ofLp k₁ * Real.cos x +
          (oddFourierSol init τ s).ofLp k₂ * Real.sin x)
      (hf_eq : ∀ r : ℝ, spatialOddFlux 3 (fun _ ↦ 0) 1 τ j₀
        (fun i ↦ oddFourierField init τ i t (r : AddCircle (2 * Real.pi))) =
        c₁ * Real.cos r + c₂ * Real.sin r)
      (hs_eq : spatialOddSource 3 1 1 τ j₀
        (fun i ↦ oddFourierField init τ i t (x : AddCircle (2 * Real.pi))) =
        s₁ * Real.cos x + s₂ * Real.sin x)
      (hc : ((∑ l : Fin 6, oddFourierMat τ k₁ l * y l) + c₂) * Real.cos x +
        ((∑ l : Fin 6, oddFourierMat τ k₂ l * y l) - c₁) * Real.sin x =
        s₁ * Real.cos x + s₂ * Real.sin x) :
      deriv (fun s ↦ oddFourierField init τ j₀ s (x : AddCircle (2 * Real.pi))) t +
        deriv (fun r : ℝ ↦ spatialOddFlux 3 (fun _ ↦ 0) 1 τ j₀
          (fun i ↦ oddFourierField init τ i t (r : AddCircle (2 * Real.pi)))) x =
        spatialOddSource 3 1 1 τ j₀
          (fun i ↦ oddFourierField init τ i t (x : AddCircle (2 * Real.pi))) := by
    rw [funext hq_eq, hdt_pair k₁ k₂, funext hf_eq, (hdx_pair c₁ c₂).deriv, hs_eq, ← hc]; ring
  fin_cases j
  · exact hbal 0 0 1 (y 4) (y 5) 0 0 (fun _ ↦ by simp [oddFourierField])
      (fun r ↦ by simp [spatialOddFlux_apply, oddFourierField, y])
      (by simp [spatialOddSource_apply])
      (by simp [Fin.sum_univ_six, oddFourierMat, y])
  · exact hbal 1 2 3 (-τ⁻¹ * y 2) (-τ⁻¹ * y 3) (-τ⁻¹ * y 4 - τ⁻¹ * y 2) (-τ⁻¹ * y 5 - τ⁻¹ * y 3)
      (fun _ ↦ by simp [oddFourierField])
      (fun r ↦ by simp [spatialOddFlux_apply, oddFourierField]; dsimp [y]; ring)
      (by simp [spatialOddSource_apply, oddFourierField]; dsimp [y]; ring)
      (by simp [Fin.sum_univ_six, oddFourierMat, y]; ring)
  · exact hbal 2 4 5 (τ⁻¹ * y 0) (τ⁻¹ * y 1) (τ⁻¹ * y 2) (τ⁻¹ * y 3)
      (fun _ ↦ by simp [oddFourierField])
      (fun r ↦ by simp [spatialOddFlux_apply, oddFourierField]; dsimp [y]; ring)
      (by simp [spatialOddSource_apply, oddFourierField]; dsimp [y]; ring)
      (by simp [Fin.sum_univ_six, oddFourierMat, y])

private lemma integral_cos2Pi_sq : ∫ x : AddCircle (2 * Real.pi), (cos2Pi_odd x) ^ 2 = Real.pi := by
  have hquot : ∫ x : AddCircle (2 * Real.pi), (cos2Pi_odd x) ^ 2 =
      ∫ y in (0 : ℝ)..(2 * Real.pi), (Real.cos y) ^ 2 := by
    have hpre := (AddCircle.integral_preimage (T := 2 * Real.pi) 0
      (fun x : AddCircle (2 * Real.pi) ↦ (cos2Pi_odd x) ^ 2)).symm
    rw [zero_add, ← intervalIntegral.integral_of_le Real.two_pi_pos.le] at hpre
    simpa only [cos2Pi_odd_coe] using hpre
  rw [hquot, show (fun y : ℝ ↦ (Real.cos y) ^ 2) = fun y ↦ (1 + Real.cos (2 * y)) / 2 by
    ext y; rw [Real.cos_two_mul]; ring]
  have hprim : ∀ y : ℝ, HasDerivAt (fun s : ℝ ↦ s / 2 + Real.sin (2 * s) / 4)
      ((1 + Real.cos (2 * y)) / 2) y := fun y ↦
    (((hasDerivAt_id y).div_const 2).add
      ((((hasDerivAt_id y).const_mul 2).sin).div_const 4)).congr_deriv (by simp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hprim y)
    (((continuous_const.add (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
      |>.div_const 2).intervalIntegrable _ _)]
  have hsin4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
    rw [show 2 * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi by ring, Real.sin_periodic,
      Real.sin_two_pi]
  rw [hsin4]; simp

private lemma integral_sin2Pi_sq : ∫ x : AddCircle (2 * Real.pi), (sin2Pi_odd x) ^ 2 = Real.pi := by
  have hsum : ∫ x : AddCircle (2 * Real.pi), ((sin2Pi_odd x) ^ 2 + (cos2Pi_odd x) ^ 2) =
      2 * Real.pi := by
    have hone : (fun x : AddCircle (2 * Real.pi) ↦ (sin2Pi_odd x) ^ 2 + (cos2Pi_odd x) ^ 2) =
        fun _ ↦ (1 : ℝ) := by
      ext x; induction x using QuotientAddGroup.induction_on with
      | H y => simp [Real.sin_sq_add_cos_sq]
    rw [hone]
    simp [Measure.real, AddCircle.measure_univ, Real.pi_pos.le]
  have hs_cont : Continuous (fun x : AddCircle (2 * Real.pi) ↦ (sin2Pi_odd x) ^ 2) :=
    ((QuotientAddGroup.isOpenQuotientMap_mk
      (N := AddSubgroup.zmultiples (2 * Real.pi))).isQuotientMap.continuous_iff.2
      (by simpa [Function.comp_def] using Real.continuous_sin)).pow 2
  have hc_cont : Continuous (fun x : AddCircle (2 * Real.pi) ↦ (cos2Pi_odd x) ^ 2) :=
    ((QuotientAddGroup.isOpenQuotientMap_mk
      (N := AddSubgroup.zmultiples (2 * Real.pi))).isQuotientMap.continuous_iff.2
      (by simpa [Function.comp_def] using Real.continuous_cos)).pow 2
  rw [integral_add (hs_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hc_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    integral_cos2Pi_sq] at hsum
  linarith

private lemma oddLinearWave_props :
    let u : ℝ → AddCircle (2 * Real.pi) → ℝ := fun t x ↦
      Real.exp (-t) * (Real.sin t * cos2Pi_odd x + Real.cos t * sin2Pi_odd x)
    let u₀ : AddCircle (2 * Real.pi) → ℝ := sin2Pi_odd
    (∀ t x : ℝ, u t (x : AddCircle (2 * Real.pi)) = Real.exp (-t) * Real.sin (x + t)) ∧
    ContDiff ℝ (⊤ : ℕ∞) (spacetimeCover u) ∧
    MemPeriodicWkp (2 * Real.pi) 1 ⊤ 3 u ∧
    MemPeriodicSpaceWkp (2 * Real.pi) ⊤ 3 u₀ ∧
    IsSpatialOddLimitSolution (2 * Real.pi) 1 3 (fun _ ↦ 0) 1 1 u₀ u ∧
    spaceWeakDeriv 0 u₀ = sin2Pi_odd ∧
    spaceWeakDeriv 1 u₀ = cos2Pi_odd ∧
    spaceWeakDeriv 2 u₀ = -sin2Pi_odd := by
  let u : ℝ → AddCircle (2 * Real.pi) → ℝ := fun t x ↦
    Real.exp (-t) * (Real.sin t * cos2Pi_odd x + Real.cos t * sin2Pi_odd x)
  let u₀ : AddCircle (2 * Real.pi) → ℝ := sin2Pi_odd
  have hu_eval (t x : ℝ) :
      u t (x : AddCircle (2 * Real.pi)) = Real.exp (-t) * Real.sin (x + t) := by
    simp only [u, cos2Pi_odd_coe, sin2Pi_odd_coe, Real.sin_add]; ring
  have hu_cov : spacetimeCover u = fun z ↦
      Real.exp (-(WithLp.ofLp z).1) * Real.sin ((WithLp.ofLp z).2 + (WithLp.ofLp z).1) :=
    funext fun z ↦ (spacetimeCover_apply u z).trans (hu_eval (WithLp.ofLp z).1 (WithLp.ofLp z).2)
  have hu_smooth : ContDiff ℝ (⊤ : ℕ∞) (spacetimeCover u) := by
    rw [hu_cov]
    exact (Real.contDiff_exp.comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).contDiff.fst.neg)).mul
      (Real.contDiff_sin.comp
        (((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).contDiff.snd).add
          ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).contDiff.fst)))
  have hu_wkp : MemPeriodicWkp (2 * Real.pi) 1 ⊤ 3 u :=
    memPeriodicWkp_of_contDiff hu_smooth (by simp)
  have hu0_eq : u 0 = u₀ := by ext x; simp [u, u₀]
  have hu₀_wkp : MemPeriodicSpaceWkp (2 * Real.pi) ⊤ 3 u₀ :=
    hu0_eq ▸ memPeriodicSpaceWkp_zero_of_contDiff hu_smooth (by simp)
  have hu_dt (t x : ℝ) : iteratedPeriodicPartial 1 0 u t ↑x =
      Real.exp (-t) * (Real.cos (x + t) - Real.sin (x + t)) := by
    rw [iteratedPeriodicPartial_succ_zero, iteratedPeriodicPartial_zero_zero,
      periodicTimeDeriv_apply, funext fun s ↦ hu_eval s x]
    exact ((((hasDerivAt_id t).neg.exp).mul
      (((hasDerivAt_id t).const_add x).sin)).congr_deriv (by dsimp; ring)).deriv
  have hu_dx1 (t x : ℝ) :
      iteratedPeriodicPartial 0 1 u t ↑x = Real.exp (-t) * Real.cos (x + t) := by
    rw [iteratedPeriodicPartial_succ_right, iteratedPeriodicPartial_zero_zero]; dsimp only
    rw [periodicSpaceDeriv_coe, spaceCover_def, funext fun y ↦ hu_eval t y]
    exact ((((hasDerivAt_id x).add_const t).sin.const_mul (Real.exp (-t))).congr_deriv
      (by dsimp; ring)).deriv
  have hu_dx2 (t x : ℝ) :
      iteratedPeriodicPartial 0 2 u t ↑x = -Real.exp (-t) * Real.sin (x + t) := by
    rw [iteratedPeriodicPartial_succ_right]; dsimp only
    rw [periodicSpaceDeriv_coe, spaceCover_def, funext fun y ↦ hu_dx1 t y]
    exact ((((hasDerivAt_id x).add_const t).cos.const_mul (Real.exp (-t))).congr_deriv
      (by dsimp; ring)).deriv
  have hu_dx3 (t x : ℝ) :
      iteratedPeriodicPartial 0 3 u t ↑x = -Real.exp (-t) * Real.cos (x + t) := by
    rw [iteratedPeriodicPartial_succ_right]; dsimp only
    rw [periodicSpaceDeriv_coe, spaceCover_def, funext fun y ↦ hu_dx2 t y]
    exact ((((hasDerivAt_id x).add_const t).sin.const_mul (-Real.exp (-t))).congr_deriv
      (by dsimp; ring)).deriv
  have hlim : IsSpatialOddLimitSolution (2 * Real.pi) 1 3 (fun _ ↦ 0) 1 1 u₀ u :=
    isSpatialOddLimitSolution_of_classical hu_smooth (by simp) (congrFun hu0_eq) fun t _ x ↦ by
      induction x using QuotientAddGroup.induction_on with
      | H y => rw [hu_dt, hu_dx1, hu_dx2, hu_dx3]; simp; ring
  have hsc_sin : spaceCover sin2Pi_odd = Real.sin := by
    rw [spaceCover_def]; exact funext sin2Pi_odd_coe
  have hsc_cos : spaceCover cos2Pi_odd = Real.cos := by
    rw [spaceCover_def]; exact funext cos2Pi_odd_coe
  have hsw1 : spaceWeakDeriv 1 u₀ = cos2Pi_odd := by
    rw [spaceWeakDeriv_eq_periodicSpaceDeriv_of_contDiff u₀ (hsc_sin ▸ Real.contDiff_sin)]
    ext x; induction x using QuotientAddGroup.induction_on with
    | H y => rw [periodicSpaceDeriv_coe, hsc_sin, Real.deriv_sin, ← cos2Pi_odd_coe]
  have hsw2 : spaceWeakDeriv 2 u₀ = -sin2Pi_odd := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, spaceWeakDeriv_succ, hsw1,
      spaceWeakDeriv_eq_periodicSpaceDeriv_of_contDiff cos2Pi_odd (hsc_cos ▸ Real.contDiff_cos)]
    ext x; induction x using QuotientAddGroup.induction_on with
    | H y => rw [periodicSpaceDeriv_coe, hsc_cos, Real.deriv_cos]; simp
  exact ⟨hu_eval, hu_smooth, hu_wkp, hu₀_wkp, hlim, spaceWeakDeriv_zero u₀, hsw1, hsw2⟩

private lemma zero_flux_reg :
    MemW2InftyLoc (fun _ : ℝ ↦ 0) ∧ HasBoundedSecondWeakDeriv (fun _ : ℝ ↦ 0) := by
  refine ⟨memW2InftyLoc_of_contDiff contDiff_const, hasBoundedSecondWeakDeriv_iff.2
    ⟨fun _ ↦ 0, ?_, MemLp.zero⟩⟩
  rw [show deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 from funext fun _ ↦ deriv_const _ 0]
  exact TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
    (continuous_const.locallyIntegrable.locallyIntegrableOn _)
    (continuous_const.locallyIntegrable.locallyIntegrableOn _)
    fun x _ ↦ by simpa using (hasDerivAt_const x (0 : ℝ)).hasFDerivAt.hasLineDerivAt 1

/-- Counterexample 1 (`m = 3`, `μ = 1 > 0`): unmodified initial data
`fun j ↦ spaceWeakDeriv j.val u₀` fails to achieve `O(τ)` convergence in the three-term odd-order
error functional even for smooth `2π`-periodic solutions with `f = 0`. -/
theorem not_convergence_spatial_odd_unmodified_init_of_mu_pos :
    have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    ∃ (f : ℝ → ℝ) (μ σ₀ : ℝ) (u : ℝ → AddCircle (2 * Real.pi) → ℝ)
      (u₀ : AddCircle (2 * Real.pi) → ℝ)
      (q : ℝ → Fin 3 → ℝ → AddCircle (2 * Real.pi) → ℝ),
      0 < μ ∧ (σ₀ = 1 ∨ σ₀ = -1) ∧ MemW2InftyLoc f ∧ HasBoundedSecondWeakDeriv f ∧
      MemPeriodicWkp (2 * Real.pi) 1 ⊤ 3 u ∧ MemPeriodicSpaceWkp (2 * Real.pi) ⊤ 3 u₀ ∧
      IsSpatialOddLimitSolution (2 * Real.pi) 1 3 f μ σ₀ u₀ u ∧
      (∀ τ > 0, IsSpatialOddEntropySolution (2 * Real.pi) 1 3 f μ σ₀ τ
        (fun j : Fin 3 ↦ spaceWeakDeriv j.val u₀) (q τ)) ∧
      ¬ Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Ioi 0))
        (fun τ ↦ linfL2Norm 1 (fun t x ↦ u t x - q τ 0 t x) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ 1 ≤ j.val ∧ j.val < 2),
            Real.sqrt τ * linfL2Norm 1 (fun t x ↦
              weakPartial (2 * Real.pi) 1 ⊤ 3 0 j.val u t x - q τ j t x) +
          Real.sqrt τ * linfL2Norm 1 (fun t x ↦
            σ₀ * weakPartial (2 * Real.pi) 1 ⊤ 3 0 2 u t x -
              μ * weakPartial (2 * Real.pi) 1 ⊤ 3 0 1 u t x - σ₀ * q τ 2 t x)) id := by
  obtain ⟨hu_eval, hu_smooth, hu_wkp, hu₀_wkp, hlim, hsw0, hsw1, hsw2⟩ := oddLinearWave_props
  obtain ⟨hf_loc, hf_bdd⟩ := zero_flux_reg
  let u : ℝ → AddCircle (2 * Real.pi) → ℝ := fun t x ↦
    Real.exp (-t) * (Real.sin t * cos2Pi_odd x + Real.cos t * sin2Pi_odd x)
  let u₀ : AddCircle (2 * Real.pi) → ℝ := sin2Pi_odd
  let initUnmod : OddVec6 := WithLp.toLp 2 ![0, 1, 1, 0, 0, -1]
  have hinit_eq : (fun j : Fin 3 ↦ spaceWeakDeriv j.val u₀) =
      ![fun x ↦ initUnmod.ofLp 0 * cos2Pi_odd x + initUnmod.ofLp 1 * sin2Pi_odd x,
        fun x ↦ initUnmod.ofLp 2 * cos2Pi_odd x + initUnmod.ofLp 3 * sin2Pi_odd x,
        fun x ↦ initUnmod.ofLp 4 * cos2Pi_odd x + initUnmod.ofLp 5 * sin2Pi_odd x] := by
    ext j x; fin_cases j
    · change spaceWeakDeriv 0 u₀ x = _; rw [hsw0]; simp [initUnmod]
    · change spaceWeakDeriv 1 u₀ x = _; rw [hsw1]; simp [initUnmod]
    · change spaceWeakDeriv 2 u₀ x = _; rw [hsw2]; simp [initUnmod]
  refine ⟨fun _ ↦ 0, 1, 1, u, u₀, oddFourierField initUnmod, zero_lt_one, Or.inl rfl, hf_loc,
    hf_bdd, hu_wkp, hu₀_wkp, hlim, fun τ hτ ↦ hinit_eq ▸
      isSpatialOddEntropySolution_oddFourierField initUnmod hτ, ?_⟩
  refine not_isBigO_id_nhdsWithin_Ioi_of_sqrt_le ⟨Real.sqrt Real.pi,
    Real.sqrt_pos.2 Real.pi_pos, 1, zero_lt_one, fun τ hτ ↦ ?_⟩
  let g_cl : ℝ → AddCircle (2 * Real.pi) → ℝ := fun t x ↦
    iteratedPeriodicPartial 0 2 u t x - iteratedPeriodicPartial 0 1 u t x -
      oddFourierField initUnmod τ 2 t x
  let g_wk : ℝ → AddCircle (2 * Real.pi) → ℝ := fun t x ↦
    (1 : ℝ) * weakPartial (2 * Real.pi) 1 ⊤ 3 0 2 u t x -
      (1 : ℝ) * weakPartial (2 * Real.pi) 1 ⊤ 3 0 1 u t x -
      (1 : ℝ) * oddFourierField initUnmod τ 2 t x
  have hg_eq : g_wk = g_cl := by
    have h01 := weakPartial_eq_iteratedPeriodicPartial_of_contDiff
      (L := 2 * Real.pi) (T := 1) (p := ⊤) (m := 3) hu_smooth (by simp) (α := 0) (β := 1) (by omega)
    have h02 := weakPartial_eq_iteratedPeriodicPartial_of_contDiff
      (L := 2 * Real.pi) (T := 1) (p := ⊤) (m := 3) hu_smooth (by simp) (α := 0) (β := 2) (by omega)
    ext t x; dsimp only [g_wk, g_cl]; rw [h01, h02]; ring
  have hg_eq_norm : linfL2Norm 1 g_wk = linfL2Norm 1 g_cl := by rw [hg_eq]
  have hsol0 : oddFourierSol initUnmod τ 0 = initUnmod := by
    simp [oddFourierSol, zero_smul, NormedSpace.exp_zero]
  have hg_eval (t y : ℝ) : g_cl t (y : AddCircle (2 * Real.pi)) =
      (-Real.exp (-t) * (Real.sin t + Real.cos t) - (oddFourierSol initUnmod τ t).ofLp 4) *
        Real.cos y +
      (-Real.exp (-t) * (Real.cos t - Real.sin t) - (oddFourierSol initUnmod τ t).ofLp 5) *
        Real.sin y := by
    have hdx1 (r : ℝ) : iteratedPeriodicPartial 0 1 u t ↑r = Real.exp (-t) * Real.cos (r + t) := by
      rw [iteratedPeriodicPartial_succ_right, iteratedPeriodicPartial_zero_zero]; dsimp only
      rw [periodicSpaceDeriv_coe, spaceCover_def, funext fun z ↦ hu_eval t z]
      exact ((((hasDerivAt_id r).add_const t).sin.const_mul (Real.exp (-t))).congr_deriv
        (by dsimp; ring)).deriv
    have hdx2 : iteratedPeriodicPartial 0 2 u t ↑y = -Real.exp (-t) * Real.sin (y + t) := by
      rw [iteratedPeriodicPartial_succ_right]; dsimp only
      rw [periodicSpaceDeriv_coe, spaceCover_def, funext hdx1]
      exact ((((hasDerivAt_id y).add_const t).cos.const_mul (Real.exp (-t))).congr_deriv
        (by dsimp; ring)).deriv
    dsimp [g_cl, oddFourierField]; rw [hdx1 y, hdx2, cos2Pi_odd_coe, sin2Pi_odd_coe,
      Real.sin_add, Real.cos_add]; ring
  have hg0 : g_cl 0 = fun x ↦ -cos2Pi_odd x := by
    ext x; induction x using QuotientAddGroup.induction_on with
    | H y => rw [hg_eval 0 y, hsol0]; simp [initUnmod]
  have hg_cont : Continuous (fun z : ℝ × AddCircle (2 * Real.pi) ↦ g_cl z.1 z.2) := by
    have hq_prod : Topology.IsQuotientMap
        (Prod.map (id : ℝ → ℝ) ((↑) : ℝ → AddCircle (2 * Real.pi))) :=
      (IsOpenMap.id.prodMap (QuotientAddGroup.isOpenMap_coe
        (N := AddSubgroup.zmultiples (2 * Real.pi)))).isQuotientMap
        (continuous_id.prodMap (AddCircle.continuous_mk' (2 * Real.pi)))
        (Function.Surjective.prodMap Function.surjective_id QuotientAddGroup.mk_surjective)
    refine hq_prod.continuous_iff.2 ?_
    have heq : (fun z : ℝ × AddCircle (2 * Real.pi) ↦ g_cl z.1 z.2) ∘
          Prod.map (id : ℝ → ℝ) ((↑) : ℝ → AddCircle (2 * Real.pi)) =
        fun z : ℝ × ℝ ↦
          (-Real.exp (-z.1) * (Real.sin z.1 + Real.cos z.1) -
            (oddFourierSol initUnmod τ z.1).ofLp 4) * Real.cos z.2 +
          (-Real.exp (-z.1) * (Real.cos z.1 - Real.sin z.1) -
            (oddFourierSol initUnmod τ z.1).ofLp 5) * Real.sin z.2 := by
      ext ⟨t, y⟩; exact hg_eval t y
    rw [heq]
    exact (((((Real.continuous_exp.comp continuous_fst.neg).neg).mul
      ((Real.continuous_sin.comp continuous_fst).add
        (Real.continuous_cos.comp continuous_fst))).sub
      ((contDiff_oddFourierSol_coord initUnmod τ 4).continuous.comp continuous_fst)).mul
      (Real.continuous_cos.comp continuous_snd)).add
      (((((Real.continuous_exp.comp continuous_fst.neg).neg).mul
        ((Real.continuous_cos.comp continuous_fst).sub
          (Real.continuous_sin.comp continuous_fst))).sub
        ((contDiff_oddFourierSol_coord initUnmod τ 5).continuous.comp continuous_fst)).mul
        (Real.continuous_sin.comp continuous_snd))
  have hg_linf : MemLinfL2 1 g_cl := by
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_univ (X := AddCircle (2 * Real.pi))))
      |>.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1 ×ˢ univ) hg_cont.continuousOn
    exact (memLinfL2_and_linfL2Norm_le_of_ae_bound (C := max M 0) hg_cont.aestronglyMeasurable
      (le_max_right M 0)
      ((Measure.quasiMeasurePreserving_fst.ae (self_mem_ae_restrict measurableSet_Ioo)).mono
        fun z hz ↦ (by simpa [Real.norm_eq_abs] using hM z ⟨Ioo_subset_Icc_self hz, mem_univ z.2⟩
          : |g_cl z.1 z.2| ≤ M).trans (le_max_left M 0))).1
  have hint_cont : Continuous (fun t : ℝ ↦ ∫ x : AddCircle (2 * Real.pi), (g_cl t x) ^ 2) := by
    have hsq : Continuous (fun z : ℝ × AddCircle (2 * Real.pi) ↦ (g_cl z.1 z.2) ^ 2) :=
      hg_cont.pow 2
    exact continuous_iff_continuousAt.2 fun t₀ ↦ by
      obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_univ (X := AddCircle (2 * Real.pi))))
        |>.exists_bound_of_continuousOn (s := Icc (t₀ - 1) (t₀ + 1) ×ˢ univ) hsq.continuousOn
      exact continuousAt_of_dominated
        (.of_forall fun t ↦ (hsq.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (Filter.eventually_of_mem (Ioo_mem_nhds (by linarith) (by linarith)) fun t ht ↦
          .of_forall fun x ↦ hM (t, x) ⟨Ioo_subset_Icc_self ht, mem_univ x⟩)
        (integrable_const M) (.of_forall fun x ↦
          (hsq.comp (continuous_id.prodMk continuous_const)).continuousAt)
  have hlow0 := sqrt_integral_sq_zero_le_linfL2Norm_of_continuousWithinAt one_pos hg_linf
    hint_cont.continuousAt.continuousWithinAt
  rw [hg0, show (fun x : AddCircle (2 * Real.pi) ↦ (-cos2Pi_odd x) ^ 2) =
    fun x ↦ (cos2Pi_odd x) ^ 2 by ext; ring, integral_cos2Pi_sq, ← hg_eq_norm] at hlow0
  have hnn1 : 0 ≤ linfL2Norm 1 (fun t x ↦ u t x - oddFourierField initUnmod τ 0 t x) :=
    linfL2Norm_nonneg _ _
  have hnn2 : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ 1 ≤ j.val ∧ j.val < 2),
      Real.sqrt τ * linfL2Norm 1 (fun t x ↦
        weakPartial (2 * Real.pi) 1 ⊤ 3 0 j.val u t x - oddFourierField initUnmod τ j t x) :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (linfL2Norm_nonneg _ _)
  have hmul : Real.sqrt Real.pi * Real.sqrt τ ≤ Real.sqrt τ * linfL2Norm 1 g_wk := by
    nlinarith [Real.sqrt_nonneg τ]
  linarith

/-- Counterexample 2 (`m = 1`, `μ = 1 > 0`): at `m = 1`, the 1-component hyperbolic system omits
the `-μ ∂_{xx} u` dissipation term altogether, so `‖u - q_0‖_{L^∞ L^2}` stays bounded below by a
positive `τ`-independent constant and is not `O(τ)`. -/
theorem not_convergence_spatial_odd_m_eq_one :
    have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    ∃ (f : ℝ → ℝ) (μ σ₀ : ℝ) (u : ℝ → AddCircle (2 * Real.pi) → ℝ)
      (u₀ : AddCircle (2 * Real.pi) → ℝ)
      (q : ℝ → Fin 1 → ℝ → AddCircle (2 * Real.pi) → ℝ),
      0 < μ ∧ (σ₀ = 1 ∨ σ₀ = -1) ∧ MemW2InftyLoc f ∧ HasBoundedSecondWeakDeriv f ∧
      MemPeriodicWkp (2 * Real.pi) 1 ⊤ 1 u ∧ MemPeriodicSpaceWkp (2 * Real.pi) ⊤ 1 u₀ ∧
      IsSpatialOddLimitSolution (2 * Real.pi) 1 1 f μ σ₀ u₀ u ∧
      (∀ τ > 0, IsSpatialOddEntropySolution (2 * Real.pi) 1 1 f μ σ₀ τ
        (fun j : Fin 1 ↦ spaceWeakDeriv j.val u₀) (q τ)) ∧
      ¬ Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Ioi 0))
        (fun τ ↦ linfL2Norm 1 (fun t x ↦ u t x - q τ 0 t x)) id := by
  obtain ⟨hf_loc, hf_bdd⟩ := zero_flux_reg
  let u : ℝ → AddCircle (2 * Real.pi) → ℝ := fun t x ↦
    Real.exp (-t) * (-Real.sin t * cos2Pi_odd x + Real.cos t * sin2Pi_odd x)
  let q0 : ℝ → AddCircle (2 * Real.pi) → ℝ := fun t x ↦
    -Real.sin t * cos2Pi_odd x + Real.cos t * sin2Pi_odd x
  let u₀ : AddCircle (2 * Real.pi) → ℝ := sin2Pi_odd
  have hu_eval (t x : ℝ) :
      u t (x : AddCircle (2 * Real.pi)) = Real.exp (-t) * Real.sin (x - t) := by
    simp only [u, cos2Pi_odd_coe, sin2Pi_odd_coe, Real.sin_sub]; ring
  have hq0_eval (t x : ℝ) : q0 t (x : AddCircle (2 * Real.pi)) = Real.sin (x - t) := by
    simp only [q0, cos2Pi_odd_coe, sin2Pi_odd_coe, Real.sin_sub]; ring
  have hu_cov : spacetimeCover u = fun z ↦
      Real.exp (-(WithLp.ofLp z).1) * Real.sin ((WithLp.ofLp z).2 - (WithLp.ofLp z).1) :=
    funext fun z ↦ (spacetimeCover_apply u z).trans (hu_eval (WithLp.ofLp z).1 (WithLp.ofLp z).2)
  have hu_smooth : ContDiff ℝ (⊤ : ℕ∞) (spacetimeCover u) := by
    rw [hu_cov]
    exact (Real.contDiff_exp.comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).contDiff.fst.neg)).mul
      (Real.contDiff_sin.comp
        (((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).contDiff.snd).sub
          ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).contDiff.fst)))
  have hu_wkp : MemPeriodicWkp (2 * Real.pi) 1 ⊤ 1 u :=
    memPeriodicWkp_of_contDiff hu_smooth (by simp)
  have hu0_eq : u 0 = u₀ := by ext x; simp [u, u₀]
  have hu₀_wkp : MemPeriodicSpaceWkp (2 * Real.pi) ⊤ 1 u₀ :=
    hu0_eq ▸ memPeriodicSpaceWkp_zero_of_contDiff hu_smooth (by simp)
  have hu_dt (t x : ℝ) : iteratedPeriodicPartial 1 0 u t ↑x =
      Real.exp (-t) * (-Real.cos (x - t) - Real.sin (x - t)) := by
    rw [iteratedPeriodicPartial_succ_zero, iteratedPeriodicPartial_zero_zero,
      periodicTimeDeriv_apply, funext fun s ↦ hu_eval s x]
    exact ((((hasDerivAt_id t).neg.exp).mul
      (((hasDerivAt_id t).const_sub x).sin)).congr_deriv (by dsimp; ring)).deriv
  have hu_dx1 (t x : ℝ) :
      iteratedPeriodicPartial 0 1 u t ↑x = Real.exp (-t) * Real.cos (x - t) := by
    rw [iteratedPeriodicPartial_succ_right, iteratedPeriodicPartial_zero_zero]; dsimp only
    rw [periodicSpaceDeriv_coe, spaceCover_def, funext fun y ↦ hu_eval t y]
    exact ((((hasDerivAt_id x).sub_const t).sin.const_mul (Real.exp (-t))).congr_deriv
      (by dsimp; ring)).deriv
  have hu_dx2 (t x : ℝ) :
      iteratedPeriodicPartial 0 2 u t ↑x = -Real.exp (-t) * Real.sin (x - t) := by
    rw [iteratedPeriodicPartial_succ_right]; dsimp only
    rw [periodicSpaceDeriv_coe, spaceCover_def, funext fun y ↦ hu_dx1 t y]
    exact ((((hasDerivAt_id x).sub_const t).cos.const_mul (Real.exp (-t))).congr_deriv
      (by dsimp; ring)).deriv
  have hlim : IsSpatialOddLimitSolution (2 * Real.pi) 1 1 (fun _ ↦ 0) 1 1 u₀ u :=
    isSpatialOddLimitSolution_of_classical hu_smooth (by simp) (congrFun hu0_eq) fun t _ x ↦ by
      induction x using QuotientAddGroup.induction_on with
      | H y => rw [hu_dt, hu_dx1, hu_dx2]; simp; ring
  let q : ℝ → Fin 1 → ℝ → AddCircle (2 * Real.pi) → ℝ := fun _ _ ↦ q0
  have hq_ent : ∀ τ > 0, IsSpatialOddEntropySolution (2 * Real.pi) 1 1 (fun _ ↦ 0) 1 1 τ
      (fun j : Fin 1 ↦ spaceWeakDeriv j.val u₀) (q τ) := by
    intro τ hτ
    have hq_c1 : ∀ j : Fin 1, ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ q τ j z.1 z.2) := fun _ ↦ by
      rw [show (fun z : ℝ × ℝ ↦ q0 z.1 z.2) = fun z ↦ Real.sin (z.2 - z.1) from
        funext fun ⟨t, y⟩ ↦ hq0_eval t y]
      exact Real.contDiff_sin.comp (contDiff_snd.sub contDiff_fst)
    refine isSpatialOddEntropySolution_of_classical (by decide) contDiff_const one_pos hτ.ne' hq_c1
      (fun j x ↦ by fin_cases j; simp [q, q0, u₀]) fun j t _ x ↦ ?_
    fin_cases j; dsimp only
    have hd_t : deriv (fun s ↦ q0 s (x : AddCircle (2 * Real.pi))) t = -Real.cos (x - t) := by
      rw [funext fun s ↦ hq0_eval s x]
      exact (((hasDerivAt_id t).const_sub x).sin.congr_deriv (by dsimp; ring)).deriv
    have hd_x : deriv (fun y : ℝ ↦ spatialOddFlux 1 (fun _ ↦ 0) 1 τ 0
        (fun i ↦ q τ i t (y : AddCircle (2 * Real.pi)))) x = Real.cos (x - t) := by
      have hf_eq : (fun y : ℝ ↦ spatialOddFlux 1 (fun _ ↦ 0) 1 τ 0
          (fun i ↦ q τ i t (y : AddCircle (2 * Real.pi)))) = fun y ↦ Real.sin (y - t) := by
        ext y; simp [spatialOddFlux_apply, q, hq0_eval t y]
      rw [hf_eq]
      exact (((hasDerivAt_id x).sub_const t).sin.congr_deriv (by dsimp; ring)).deriv
    change deriv (fun s ↦ q0 s (x : AddCircle (2 * Real.pi))) t +
        deriv (fun y : ℝ ↦ spatialOddFlux 1 (fun _ ↦ 0) 1 τ 0
          (fun i ↦ q τ i t (y : AddCircle (2 * Real.pi)))) x =
      spatialOddSource 1 1 1 τ 0 (fun i ↦ q τ i t (x : AddCircle (2 * Real.pi)))
    rw [hd_t, hd_x, spatialOddSource_apply]; simp
  refine ⟨fun _ ↦ 0, 1, 1, u, u₀, q, zero_lt_one, Or.inl rfl, hf_loc, hf_bdd, hu_wkp, hu₀_wkp,
    hlim, hq_ent, ?_⟩
  let w : ℝ → AddCircle (2 * Real.pi) → ℝ := fun t x ↦ u t x - q0 t x
  have hw_cont : Continuous (fun z : ℝ × AddCircle (2 * Real.pi) ↦ w z.1 z.2) := by
    have hq_prod : Topology.IsQuotientMap
        (Prod.map (id : ℝ → ℝ) ((↑) : ℝ → AddCircle (2 * Real.pi))) :=
      (IsOpenMap.id.prodMap (QuotientAddGroup.isOpenMap_coe
        (N := AddSubgroup.zmultiples (2 * Real.pi)))).isQuotientMap
        (continuous_id.prodMap (AddCircle.continuous_mk' (2 * Real.pi)))
        (Function.Surjective.prodMap Function.surjective_id QuotientAddGroup.mk_surjective)
    refine hq_prod.continuous_iff.2 ?_
    rw [show (fun z : ℝ × AddCircle (2 * Real.pi) ↦ w z.1 z.2) ∘
        Prod.map (id : ℝ → ℝ) ((↑) : ℝ → AddCircle (2 * Real.pi)) =
        fun z : ℝ × ℝ ↦ (Real.exp (-z.1) - 1) * Real.sin (z.2 - z.1) by
      ext ⟨t, y⟩; dsimp [w]; rw [hu_eval, hq0_eval]; ring]
    exact ((Real.continuous_exp.comp continuous_fst.neg).sub continuous_const).mul
      (Real.continuous_sin.comp (continuous_snd.sub continuous_fst))
  have hw_linf : MemLinfL2 1 w := by
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_univ (X := AddCircle (2 * Real.pi))))
      |>.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1 ×ˢ univ) hw_cont.continuousOn
    exact (memLinfL2_and_linfL2Norm_le_of_ae_bound (C := max M 0) hw_cont.aestronglyMeasurable
      (le_max_right M 0)
      ((Measure.quasiMeasurePreserving_fst.ae (self_mem_ae_restrict measurableSet_Ioo)).mono
        fun z hz ↦ (by simpa [Real.norm_eq_abs] using hM z ⟨Ioo_subset_Icc_self hz, mem_univ z.2⟩
          : |w z.1 z.2| ≤ M).trans (le_max_left M 0))).1
  have hint_cont : Continuous (fun t : ℝ ↦ ∫ x : AddCircle (2 * Real.pi), (w t x) ^ 2) := by
    have hsq := hw_cont.pow 2
    exact continuous_iff_continuousAt.2 fun t₀ ↦ by
      obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_univ (X := AddCircle (2 * Real.pi))))
        |>.exists_bound_of_continuousOn (s := Icc (t₀ - 1) (t₀ + 1) ×ˢ univ) hsq.continuousOn
      exact continuousAt_of_dominated
        (.of_forall fun t ↦ (hsq.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (Filter.eventually_of_mem (Ioo_mem_nhds (by linarith) (by linarith)) fun t ht ↦
          .of_forall fun x ↦ hM (t, x) ⟨Ioo_subset_Icc_self ht, mem_univ x⟩)
        (integrable_const M) (.of_forall fun x ↦
          (hsq.comp (continuous_id.prodMk continuous_const)).continuousAt)
  have hlow := sqrt_integral_sq_le_linfL2Norm_of_continuousAt (t₀ := 1 / 2) hw_linf
    ⟨by norm_num, by norm_num⟩ hint_cont.continuousAt
  have hint_half : ∫ x : AddCircle (2 * Real.pi), (w (1 / 2) x) ^ 2 =
      (1 - Real.exp (-(1 / 2 : ℝ))) ^ 2 * Real.pi := by
    have hdecomp : (fun x : AddCircle (2 * Real.pi) ↦ (w (1 / 2) x) ^ 2) =
        fun x ↦ (1 - Real.exp (-(1 / 2 : ℝ))) ^ 2 *
          ((Real.sin (1 / 2)) ^ 2 * (cos2Pi_odd x) ^ 2 +
            (Real.cos (1 / 2)) ^ 2 * (sin2Pi_odd x) ^ 2 -
            2 * Real.sin (1 / 2) * Real.cos (1 / 2) * (sin2Pi_odd x * cos2Pi_odd x)) := by
      ext x; induction x using QuotientAddGroup.induction_on with
      | H y => dsimp [w]; rw [hu_eval, hq0_eval, cos2Pi_odd_coe, sin2Pi_odd_coe,
          Real.sin_sub]; ring
    have hs_int : Integrable (fun x : AddCircle (2 * Real.pi) ↦ (sin2Pi_odd x) ^ 2) volume :=
      (((QuotientAddGroup.isOpenQuotientMap_mk
        (N := AddSubgroup.zmultiples (2 * Real.pi))).isQuotientMap.continuous_iff.2
        (by simpa [Function.comp_def] using Real.continuous_sin)).pow 2)
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hc_int : Integrable (fun x : AddCircle (2 * Real.pi) ↦ (cos2Pi_odd x) ^ 2) volume :=
      (((QuotientAddGroup.isOpenQuotientMap_mk
        (N := AddSubgroup.zmultiples (2 * Real.pi))).isQuotientMap.continuous_iff.2
        (by simpa [Function.comp_def] using Real.continuous_cos)).pow 2)
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hsc_int : Integrable (fun x : AddCircle (2 * Real.pi) ↦
        sin2Pi_odd x * cos2Pi_odd x) volume :=
      (((QuotientAddGroup.isOpenQuotientMap_mk
        (N := AddSubgroup.zmultiples (2 * Real.pi))).isQuotientMap.continuous_iff.2
        (by simpa [Function.comp_def] using Real.continuous_sin)).mul
        ((QuotientAddGroup.isOpenQuotientMap_mk
          (N := AddSubgroup.zmultiples (2 * Real.pi))).isQuotientMap.continuous_iff.2
          (by simpa [Function.comp_def] using Real.continuous_cos)))
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hsc_zero : ∫ x : AddCircle (2 * Real.pi), sin2Pi_odd x * cos2Pi_odd x = 0 := by
      have hsc_sin : spaceCover sin2Pi_odd = Real.sin := by
        rw [spaceCover_def]; exact funext sin2Pi_odd_coe
      have hderiv : periodicSpaceDeriv (fun x ↦ (sin2Pi_odd x) ^ 2 / 2) =
          fun x ↦ sin2Pi_odd x * cos2Pi_odd x := by
        ext x; induction x using QuotientAddGroup.induction_on with
        | H y =>
          rw [periodicSpaceDeriv_coe, spaceCover_def]
          simp only [sin2Pi_odd_coe, cos2Pi_odd_coe]
          exact (((((Real.hasDerivAt_sin y).mul (Real.hasDerivAt_sin y)).div_const 2)
            |>.congr_of_eventuallyEq (.of_forall fun z ↦ by dsimp; ring)).congr_deriv
            (by ring)).deriv
      rw [← hderiv]
      refine integral_periodicSpaceDeriv_eq_zero ?_
      rw [spaceCover_def, show (fun y : ℝ ↦ (sin2Pi_odd (y : AddCircle (2 * Real.pi))) ^ 2 / 2) =
        fun y ↦ (Real.sin y * Real.sin y) / 2 by ext y; simp [sq]]
      exact (Real.contDiff_sin.mul Real.contDiff_sin).div_const 2
    have h_int_sub := integral_sub ((hc_int.const_mul (Real.sin (1 / 2) ^ 2)).add
      (hs_int.const_mul (Real.cos (1 / 2) ^ 2)))
      (hsc_int.const_mul (2 * Real.sin (1 / 2) * Real.cos (1 / 2)))
    have h_int_add := integral_add (hc_int.const_mul (Real.sin (1 / 2) ^ 2))
      (hs_int.const_mul (Real.cos (1 / 2) ^ 2))
    dsimp only [Pi.sub_apply, Pi.add_apply] at h_int_sub h_int_add
    rw [hdecomp, integral_const_mul, h_int_sub, h_int_add,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_cos2Pi_sq, integral_sin2Pi_sq, hsc_zero]
    linear_combination (1 - Real.exp (-(1 / 2 : ℝ))) ^ 2 * Real.pi * Real.sin_sq_add_cos_sq (1 / 2)
  have hexp_lt : Real.exp (-(1 / 2 : ℝ)) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hc_pos : 0 < (1 - Real.exp (-(1 / 2 : ℝ))) * Real.sqrt Real.pi :=
    mul_pos (sub_pos.2 hexp_lt) (Real.sqrt_pos.2 Real.pi_pos)
  rw [hint_half, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sub_pos.2 hexp_lt).le] at hlow
  refine not_isBigO_id_nhdsWithin_Ioi_of_sqrt_le
    ⟨(1 - Real.exp (-(1 / 2 : ℝ))) * Real.sqrt Real.pi, hc_pos, 1, zero_lt_one, fun τ hτ ↦ ?_⟩
  have hsqrt_le : Real.sqrt τ ≤ 1 := by simpa using Real.sqrt_le_sqrt hτ.2.le
  exact (mul_le_of_le_one_right hc_pos.le hsqrt_le).trans hlow

/-- Non-constant smooth `2π`-periodic witness for `convergence_spatial_odd_wellPrepared` with
`m = 3` and `μ = 1 > 0`: `u(t, x) = exp(-t) sin(x + t)` and exact matrix-exponential Fourier
entropy solutions `q τ` initialized at `spatialOddWellPreparedInit 3 1 1 u₀`. -/
theorem exists_nonconst_spatial_odd_convergence_witness :
    have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    ∃ (u : ℝ → AddCircle (2 * Real.pi) → ℝ) (u₀ : AddCircle (2 * Real.pi) → ℝ)
      (q : ℝ → Fin 3 → ℝ → AddCircle (2 * Real.pi) → ℝ),
      (∀ t x : ℝ, u t (x : AddCircle (2 * Real.pi)) = Real.exp (-t) * Real.sin (x + t)) ∧
      (∃ x₁ x₂ : AddCircle (2 * Real.pi), u 0 x₁ ≠ u 0 x₂) ∧
      (∃ t₁ t₂ : ℝ, t₁ ∈ Ioo 0 1 ∧ t₂ ∈ Ioo 0 1 ∧ u t₁ 0 ≠ u t₂ 0) ∧
      MemPeriodicWkp (2 * Real.pi) 1 ⊤ 3 u ∧ MemPeriodicSpaceWkp (2 * Real.pi) ⊤ 3 u₀ ∧
      IsSpatialOddLimitSolution (2 * Real.pi) 1 3 (fun _ ↦ 0) 1 1 u₀ u ∧
      (∀ τ > 0, IsSpatialOddEntropySolution (2 * Real.pi) 1 3 (fun _ ↦ 0) 1 1 τ
        (spatialOddWellPreparedInit 3 1 1 u₀) (q τ)) ∧
      Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Ioi 0))
        (fun τ ↦ linfL2Norm 1 (fun t x ↦ u t x - q τ 0 t x) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ 1 ≤ j.val ∧ j.val < 2),
            Real.sqrt τ * linfL2Norm 1 (fun t x ↦
              weakPartial (2 * Real.pi) 1 ⊤ 3 0 j.val u t x - q τ j t x) +
          Real.sqrt τ * linfL2Norm 1 (fun t x ↦
            (1 : ℝ) * weakPartial (2 * Real.pi) 1 ⊤ 3 0 2 u t x -
              (1 : ℝ) * weakPartial (2 * Real.pi) 1 ⊤ 3 0 1 u t x -
              (1 : ℝ) * q τ 2 t x)) id := by
  obtain ⟨hu_eval, _, hu_wkp, hu₀_wkp, hlim, hsw0, hsw1, hsw2⟩ := oddLinearWave_props
  obtain ⟨hf_loc, hf_bdd⟩ := zero_flux_reg
  let u : ℝ → AddCircle (2 * Real.pi) → ℝ := fun t x ↦
    Real.exp (-t) * (Real.sin t * cos2Pi_odd x + Real.cos t * sin2Pi_odd x)
  let u₀ : AddCircle (2 * Real.pi) → ℝ := sin2Pi_odd
  let initWP : OddVec6 := WithLp.toLp 2 ![0, 1, 1, 0, -1, -1]
  have hinit_eq : spatialOddWellPreparedInit 3 1 1 u₀ =
      ![fun x ↦ initWP.ofLp 0 * cos2Pi_odd x + initWP.ofLp 1 * sin2Pi_odd x,
        fun x ↦ initWP.ofLp 2 * cos2Pi_odd x + initWP.ofLp 3 * sin2Pi_odd x,
        fun x ↦ initWP.ofLp 4 * cos2Pi_odd x + initWP.ofLp 5 * sin2Pi_odd x] := by
    ext j x; dsimp only [u₀]; fin_cases j
    · simp [spatialOddWellPreparedInit_apply, initWP]
    · simp [spatialOddWellPreparedInit_apply, hsw1, initWP]
    · simp [spatialOddWellPreparedInit_apply, hsw2, hsw1, initWP]; ring
  have hq_ent : ∀ τ > 0, IsSpatialOddEntropySolution (2 * Real.pi) 1 3 (fun _ ↦ 0) 1 1 τ
      (spatialOddWellPreparedInit 3 1 1 u₀) (oddFourierField initWP τ) :=
    fun τ hτ ↦ hinit_eq ▸ isSpatialOddEntropySolution_oddFourierField initWP hτ
  have hnonconst_x : ∃ x₁ x₂ : AddCircle (2 * Real.pi), u 0 x₁ ≠ u 0 x₂ := by
    refine ⟨(0 : ℝ), (Real.pi / 2 : ℝ), ?_⟩
    change (fun t x ↦ Real.exp (-t) * (Real.sin t * cos2Pi_odd x + Real.cos t * sin2Pi_odd x))
        0 ((0 : ℝ) : AddCircle (2 * Real.pi)) ≠
      (fun t x ↦ Real.exp (-t) * (Real.sin t * cos2Pi_odd x + Real.cos t * sin2Pi_odd x))
        0 ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))
    rw [hu_eval, hu_eval]; simp
  have hnonconst_t : ∃ t₁ t₂ : ℝ, t₁ ∈ Ioo 0 1 ∧ t₂ ∈ Ioo 0 1 ∧ u t₁ 0 ≠ u t₂ 0 := by
    refine ⟨1 / 4, 1 / 2, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
    change (fun t x ↦ Real.exp (-t) * (Real.sin t * cos2Pi_odd x + Real.cos t * sin2Pi_odd x))
        (1 / 4) ((0 : ℝ) : AddCircle (2 * Real.pi)) ≠
      (fun t x ↦ Real.exp (-t) * (Real.sin t * cos2Pi_odd x + Real.cos t * sin2Pi_odd x))
        (1 / 2) ((0 : ℝ) : AddCircle (2 * Real.pi))
    rw [hu_eval, hu_eval, zero_add, zero_add]
    intro heq
    have hdt (t : ℝ) : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) * Real.sin s)
        (Real.exp (-t) * (Real.cos t - Real.sin t)) t :=
      ((((hasDerivAt_id t).neg.exp).mul (Real.hasDerivAt_sin t)).congr_deriv (by dsimp; ring))
    have hpos_deriv : ∀ t ∈ interior (Icc (1 / 4 : ℝ) (1 / 2)),
        0 < deriv (fun s : ℝ ↦ Real.exp (-s) * Real.sin s) t := by
      intro t ht; rw [(hdt t).deriv, interior_Icc] at *
      have hsin_lt : Real.sin t < Real.sin (Real.pi / 4) :=
        Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [ht.1, Real.two_le_pi])
          (by linarith [Real.two_le_pi]) (by linarith [ht.2, Real.two_le_pi])
      have hcos_gt : Real.cos (Real.pi / 4) < Real.cos t :=
        Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [ht.1])
          (by linarith [Real.two_le_pi]) (by linarith [ht.2, Real.two_le_pi])
      rw [Real.sin_pi_div_four] at hsin_lt
      rw [Real.cos_pi_div_four] at hcos_gt
      exact mul_pos (Real.exp_pos _) (by linarith)
    exact ((strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t _ ↦ (hdt t).continuousAt.continuousWithinAt) hpos_deriv)
      ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)).ne heq
  exact ⟨u, u₀, oddFourierField initWP, hu_eval, hnonconst_x, hnonconst_t, hu_wkp, hu₀_wkp, hlim,
    hq_ent, convergence_spatial_odd_wellPrepared (by decide) (by decide) hf_loc hf_bdd zero_le_one
      (Or.inl rfl) one_pos hu_wkp hu₀_wkp hlim hq_ent⟩

end Papers.arxiv_2508_04112
end
