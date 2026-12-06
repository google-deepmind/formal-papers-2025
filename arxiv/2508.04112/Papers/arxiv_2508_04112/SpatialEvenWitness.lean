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

public import Papers.arxiv_2508_04112.SpatialEven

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
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical

/-!
# Even-Order Spatial Hyperbolizations: Convergence Theorems and Bi-Harmonic Witness

Completes Section 3.4 of Giesselmann and Ranocha (`arXiv:2508.04112v2`) on top of
`SpatialEven.lean`, proving the `O(τ)` convergence theorems (`spatialEven_isBigO_of_taylor`,
`convergence_spatial_even`, and `convergence_spatial_even_of_compact_range`) and constructing a
non-constant smooth `2π`-periodic witness (`exists_nonconst_biharmonic_convergence_witness`) for
the linear bi-harmonic equation `∂_t u + ∂_x^4 u = 0` (`m = 4`, `σ₀ = 1`, `f = 0`).

## Main declarations
* `spatialEven_isBigO_of_taylor`, `convergence_spatial_even`,
  `convergence_spatial_even_of_compact_range`.
* `exists_nonconst_biharmonic_convergence_witness`.

## Source correspondence
* Section 3.4: Theorem 3.5, Eq. (3.76), and
  Section 3.4.1 (lines 1725–1807 of `arXiv:2508.04112v2`).

## Formalization notes
* In Theorem 3.5 (line 1725), `hm : 2 ≤ m` explicitly
  excludes `m = 0` in Lean's `ℕ` (`Even 0`), matching the paper's positive even leading order
  `m = 2p ≥ 2` (`p = m / 2 ≥ 1`).
-/

public section
noncomputable section
namespace Papers.arxiv_2508_04112

open Filter MeasureTheory Set TopologicalSpace Asymptotics
open scoped ContDiff ENNReal NNReal Topology

/-! ### Section 1: Asymptotic `O(τ)` convergence theorems for even `m ≥ 2` -/

private lemma neg_one_pow_sq_even_w (n : ℕ) : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]; simp

/-- Master asymptotic `O(τ)` convergence theorem for even-order spatial hyperbolizations under
local `C^1` flux Taylor/Lipschitz hypotheses. -/
theorem spatialEven_isBigO_of_taylor {L T : ℝ} [Fact (0 < L)] {m : ℕ}
    (heven : Even m) (hm : 2 ≤ m) {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f) {σ₀ : ℝ}
    (hσ : σ₀ = (-1 : ℝ) ^ (m / 2)) (hT : 0 < T)
    {u : ℝ → AddCircle L → ℝ} {u₀ : AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T ⊤ m u) (hu₀ : MemPeriodicSpaceWkp L ⊤ m u₀)
    (hlim : IsSpatialEvenLimitSolution L T m f σ₀ u₀ u)
    {q : ℝ → Fin m → ℝ → AddCircle L → ℝ}
    (hq : ∀ τ > 0, IsSpatialEvenEntropySolution L T m f σ₀ τ
      (fun j : Fin m ↦ spaceWeakDeriv j.val u₀) (q τ))
    {M_tay L_lip : ℝ} (hM_tay : 0 ≤ M_tay) (hL_lip : 0 ≤ L_lip)
    (htaylor : ∀ τ ∈ Ioc (0 : ℝ) 1,
      ∀ᵐ z : ℝ × AddCircle L ∂((volume.restrict (Ioo 0 T)).prod volume),
        |f (q τ ⟨0, by omega⟩ z.1 z.2) -
          f (evalJetPoly L T m u τ
            (evenApproxJet (m / 2) σ₀ ⟨0, by obtain ⟨p, rfl⟩ := heven; omega⟩) z.1 z.2) -
          deriv f (evalJetPoly L T m u τ
            (evenApproxJet (m / 2) σ₀ ⟨0, by obtain ⟨p, rfl⟩ := heven; omega⟩) z.1 z.2) *
            (q τ ⟨0, by omega⟩ z.1 z.2 - evalJetPoly L T m u τ
              (evenApproxJet (m / 2) σ₀ ⟨0, by obtain ⟨p, rfl⟩ := heven; omega⟩) z.1 z.2)| ≤
        M_tay * (q τ ⟨0, by omega⟩ z.1 z.2 - evalJetPoly L T m u τ
          (evenApproxJet (m / 2) σ₀ ⟨0, by obtain ⟨p, rfl⟩ := heven; omega⟩) z.1 z.2) ^ 2)
    (hlip : ∀ τ ∈ Ioc (0 : ℝ) 1,
      ∀ᵐ z : ℝ × AddCircle L ∂((volume.restrict (Ioo 0 T)).prod volume),
        |deriv f (evalJetPoly L T m u τ
          (evenApproxJet (m / 2) σ₀ ⟨0, by obtain ⟨p, rfl⟩ := heven; omega⟩) z.1 z.2) -
          deriv f (u z.1 z.2)| ≤
        L_lip * |evalJetPoly L T m u τ
          (evenApproxJet (m / 2) σ₀ ⟨0, by obtain ⟨p, rfl⟩ := heven; omega⟩) z.1 z.2 - u z.1 z.2|) :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Ioi 0))
      (fun τ ↦ linfL2Norm T (fun t x ↦ u t x - q τ ⟨0, by omega⟩ t x) +
        ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩,
          Real.sqrt τ * linfL2Norm T (fun t x ↦ weakPartial L T ⊤ m 0 j.val u t x - q τ j t x))
      id := by
  have hm_pos : 0 < m := by omega
  have hp1 : 1 ≤ m / 2 := by omega
  have hσ2 : σ₀ ^ 2 = 1 := by rw [hσ]; exact neg_one_pow_sq_even_w (m / 2)
  obtain ⟨htr, -⟩ := (isSpatialEvenLimitSolution_iff L T m f σ₀ u₀ u).1 hlim
  let P : Fin m → JetPoly := fun j ↦
    evenApproxJet (m / 2) σ₀ ⟨j.val, by obtain ⟨p, rfl⟩ := heven; omega⟩
  let i0 : Fin m := ⟨0, hm_pos⟩
  have hP_max (j : Fin m) : JetPoly.MaxOrder (m - 1) (P j) := by
    simpa [P, show 2 * (m / 2) - 1 = m - 1 by obtain ⟨p, rfl⟩ := heven; omega] using
      maxOrder_evenApproxJet hp1 hσ2 ⟨j.val, by obtain ⟨p, rfl⟩ := heven; omega⟩
  have hP_z (j : Fin m) : (P j).tauZeroPart = JetPoly.single 0 0 j.val 1 :=
    tauZeroPart_evenApproxJet hp1 hσ2 ⟨j.val, by obtain ⟨p, rfl⟩ := heven; omega⟩
  have hP_pure (j : Fin m) : JetPoly.TauZeroPureSpace (P j) :=
    tauZeroPureSpace_evenApproxJet hp1 hσ2 ⟨j.val, by obtain ⟨p, rfl⟩ := heven; omega⟩
  obtain ⟨C_res, hC_res_nn, K, _, hrel⟩ :=
    spatialEven_relEntropy_bound heven hm hf1 hσ hT hu hu₀ hlim hq hM_tay hL_lip htaylor hlip
  choose Cj hCj_nn hCj_bd using fun j : Fin m ↦
    exists_tau_error_bound_evalJetPoly hT hm_pos hu hu₀ (hP_max j)
  let qInit0 : Fin m → AddCircle L → ℝ := fun j ↦ spaceWeakDeriv j.val u₀
  have hqInit_l2 (j : Fin m) : MemLp (qInit0 j) 2 volume :=
    ((isSpatialEvenEntropySolution_iff L T m f σ₀ 1 qInit0 (q 1)).1
      (hq 1 zero_lt_one)).memLp_init j
  set C_init : ℝ := ∑ j : Fin m, (1 / 2 : ℝ) * (Cj j) ^ 2
  have hC_init_nn : 0 ≤ C_init :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (by norm_num) (sq_nonneg _)
  set C_E : ℝ := (C_init + C_res) * Real.exp (K * T)
  have hC_E_nn : 0 ≤ C_E := by positivity
  have hE_le (τ : ℝ) (hτ : τ ∈ Ioc (0 : ℝ) 1) :
      (weightedRelEntropyInit (spatialWeights m τ) qInit0
        (fun j ↦ evalJetInit L T m u u₀ τ (P j)) + C_res * τ ^ 2) * Real.exp (K * T) ≤
        C_E * τ ^ 2 := by
    have hw_le (j : Fin m) : spatialWeights m τ j / 2 ≤ 1 / 2 := by
      rw [spatialWeights_apply]; split_ifs <;> linarith [hτ.2]
    have hinit_sum : weightedRelEntropyInit (spatialWeights m τ) qInit0
        (fun j ↦ evalJetInit L T m u u₀ τ (P j)) =
        ∑ j : Fin m, (spatialWeights m τ j / 2) *
          ∫ x : AddCircle L, (qInit0 j x - evalJetInit L T m u u₀ τ (P j) x) ^ 2 := by
      rw [weightedRelEntropyInit_def]; simp_rw [weightedRelEntropyDensity_apply]
      rw [integral_finsetSum (Finset.univ : Finset (Fin m)) fun j _ ↦ ?_]
      · exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
      · exact (((hqInit_l2 j).sub (hasInitialL2Trace_iff.1 (hasInitialL2Trace_evalJetPoly hT hm_pos
          hu hu₀ htr τ (hP_max j))).1).integrable_sq).const_mul _
    have hinit_le : weightedRelEntropyInit (spatialWeights m τ) qInit0
        (fun j ↦ evalJetInit L T m u u₀ τ (P j)) ≤ C_init * τ ^ 2 := by
      rw [hinit_sum]
      calc ∑ j : Fin m, (spatialWeights m τ j / 2) *
              ∫ x : AddCircle L, (qInit0 j x - evalJetInit L T m u u₀ τ (P j) x) ^ 2
          ≤ ∑ j : Fin m, (1 / 2 : ℝ) * (Cj j * τ) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            have hij := (hCj_bd j τ hτ).2
            have hz : evalJetInit L T m u u₀ τ (P j).tauZeroPart = qInit0 j := by
              rw [evalJetInit_tauZeroPart_of_tauZeroPureSpace L T m u u₀ τ (hP_pure j), hP_z j]
              simp [JetPoly.single_def, qInit0]
            rw [hz, show (fun x ↦ (evalJetInit L T m u u₀ τ (P j) x - qInit0 j x) ^ 2) =
              fun x ↦ (qInit0 j x - evalJetInit L T m u u₀ τ (P j) x) ^ 2 by ext; ring] at hij
            exact mul_le_mul (hw_le j) hij (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num)
        _ = C_init * τ ^ 2 := by
            dsimp only [C_init]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    dsimp only [C_E]
    have hsum : weightedRelEntropyInit (spatialWeights m τ) qInit0
        (fun j ↦ evalJetInit L T m u u₀ τ (P j)) + C_res * τ ^ 2 ≤ (C_init + C_res) * τ ^ 2 := by
      linarith
    exact (mul_le_mul_of_nonneg_right hsum (Real.exp_pos _).le).trans_eq (by ring)
  set C_tot : ℝ := Cj i0 + (∑ j : Fin m, Cj j) + (m : ℝ) * Real.sqrt (2 * C_E)
  refine isBigO_id_nhdsWithin_Ioi_of_le ⟨C_tot, by
    have : 0 ≤ ∑ j : Fin m, Cj j := Finset.sum_nonneg fun j _ ↦ hCj_nn j
    have : 0 ≤ Cj i0 := hCj_nn i0
    positivity, 1, zero_lt_one, fun τ hτ_lt ↦ ?_⟩
  have hτ : τ ∈ Ioc (0 : ℝ) 1 := ⟨hτ_lt.1, hτ_lt.2.le⟩
  have hτ_pos : 0 < τ := hτ.1
  have hsqrt_le_one : Real.sqrt τ ≤ 1 := by simpa using Real.sqrt_le_sqrt hτ.2
  have hq_linf (j : Fin m) : MemLinfL2 T (q τ j) :=
    ((isSpatialEvenEntropySolution_iff L T m f σ₀ τ qInit0 (q τ)).1 (hq τ hτ_pos)).memLinfL2 j
  have hqBar_linf (j : Fin m) : MemLinfL2 T (fun t x ↦ evalJetPoly L T m u τ (P j) t x) :=
    memLinfL2_evalJetPoly hu τ ((hP_max j).mono (Nat.sub_le m 1))
  have hgron_τ := (hrel τ hτ).mono fun t ht ↦ ht.trans (hE_le τ hτ)
  have hcomp_le (j : Fin m) :
      linfL2Norm T (fun t x ↦ evalJetPoly L T m u τ (P j).tauZeroPart t x - q τ j t x) ≤
        Cj j * τ + Real.sqrt (2 * (C_E * τ ^ 2) / spatialWeights m τ j) := by
    have htri := linfL2Norm_sub_triangle
      (memLinfL2_sub (memLinfL2_evalJetPoly hu τ
        ((hP_max j).tauZeroPart.mono (Nat.sub_le m 1))) (hqBar_linf j))
      (memLinfL2_sub (hqBar_linf j) (hq_linf j))
    have h1 : linfL2Norm T (fun t x ↦
        evalJetPoly L T m u τ (P j).tauZeroPart t x - evalJetPoly L T m u τ (P j) t x) ≤
        Cj j * τ := by rw [linfL2Norm_sub_comm]; exact (hCj_bd j τ hτ).1
    have h2 := linfL2Norm_sub_le_sqrt_of_ae_weightedRelEntropy_le
      (spatialWeights_nonneg hτ_pos.le) (by positivity) hq_linf hqBar_linf hgron_τ
      (j := j) (spatialWeights_pos hτ_pos j)
    rw [linfL2Norm_sub_comm] at h2; linarith [h2.2]
  have hsq_tau2 : Real.sqrt (2 * (C_E * τ ^ 2)) = Real.sqrt (2 * C_E) * τ := by
    rw [show 2 * (C_E * τ ^ 2) = (2 * C_E) * τ ^ 2 by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hτ_pos.le]
  have hterm0 : linfL2Norm T (fun t x ↦ u t x - q τ i0 t x) ≤
      Cj i0 * τ + Real.sqrt (2 * C_E) * τ := by
    have hc0 := hcomp_le i0
    rw [show (fun t x ↦ evalJetPoly L T m u τ (P i0).tauZeroPart t x - q τ i0 t x) =
      fun t x ↦ u t x - q τ i0 t x by ext t x; rw [hP_z i0]; simp [i0, JetPoly.single_def]] at hc0
    simpa [i0, spatialWeights_apply, hsq_tau2] using hc0
  have hsq_div : Real.sqrt τ * Real.sqrt (2 * (C_E * τ ^ 2) / τ) = Real.sqrt (2 * C_E) * τ := by
    rw [← Real.sqrt_mul hτ_pos.le, mul_div_cancel₀ _ hτ_pos.ne', hsq_tau2]
  have hterm_rem : (∑ j ∈ Finset.univ.erase i0,
      Real.sqrt τ * linfL2Norm T (fun t x ↦ weakPartial L T ⊤ m 0 j.val u t x - q τ j t x)) ≤
      (∑ j : Fin m, Cj j) * τ + ((m - 1 : ℕ) : ℝ) * (Real.sqrt (2 * C_E) * τ) := by
    calc ∑ j ∈ Finset.univ.erase i0,
          Real.sqrt τ * linfL2Norm T (fun t x ↦ weakPartial L T ⊤ m 0 j.val u t x - q τ j t x)
        ≤ ∑ j ∈ Finset.univ.erase i0, (Cj j * τ + Real.sqrt (2 * C_E) * τ) :=
          Finset.sum_le_sum fun j hj ↦ by
            have hj_ne : j.val ≠ 0 := fun h ↦ (Finset.mem_erase.1 hj).1 (Fin.ext h)
            have hcj := hcomp_le j
            rw [show (fun t x ↦ evalJetPoly L T m u τ (P j).tauZeroPart t x - q τ j t x) =
              fun t x ↦ weakPartial L T ⊤ m 0 j.val u t x - q τ j t x by
                ext t x; rw [hP_z j]; simp [JetPoly.single_def]] at hcj
            simp only [spatialWeights_apply, hj_ne, ↓reduceIte] at hcj
            nlinarith [Real.sqrt_nonneg τ, mul_le_mul_of_nonneg_left hcj (Real.sqrt_nonneg τ),
              mul_le_of_le_one_left (mul_nonneg (hCj_nn j) hτ_pos.le) hsqrt_le_one]
      _ = (∑ j ∈ Finset.univ.erase i0, Cj j) * τ +
          ((Finset.univ.erase i0).card : ℝ) * (Real.sqrt (2 * C_E) * τ) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (∑ j : Fin m, Cj j) * τ + ((m - 1 : ℕ) : ℝ) * (Real.sqrt (2 * C_E) * τ) := by
          have hcard : ((Finset.univ.erase i0).card : ℝ) = ((m - 1 : ℕ) : ℝ) := by simp
          exact add_le_add (mul_le_mul_of_nonneg_right
            (Finset.sum_le_univ_sum_of_nonneg fun j ↦ hCj_nn j) hτ_pos.le) (by rw [hcard])
  refine ⟨add_nonneg (linfL2Norm_nonneg _ _)
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (linfL2Norm_nonneg _ _)), ?_⟩
  have hm_cast : (1 : ℝ) + ((m - 1 : ℕ) : ℝ) = (m : ℝ) := by
    exact_mod_cast Nat.add_sub_of_le hm_pos
  have hsum_le : linfL2Norm T (fun t x ↦ u t x - q τ ⟨0, hm_pos⟩ t x) +
      ∑ j ∈ Finset.univ.erase ⟨0, hm_pos⟩,
        Real.sqrt τ * linfL2Norm T (fun t x ↦ weakPartial L T ⊤ m 0 j.val u t x - q τ j t x) ≤
      (Cj i0 + (∑ j : Fin m, Cj j)) * τ + (1 + ((m - 1 : ℕ) : ℝ)) * (Real.sqrt (2 * C_E) * τ) := by
    change linfL2Norm T (fun t x ↦ u t x - q τ i0 t x) +
      ∑ j ∈ Finset.univ.erase i0,
        Real.sqrt τ * linfL2Norm T (fun t x ↦ weakPartial L T ⊤ m 0 j.val u t x - q τ j t x) ≤ _
    linarith [hterm0, hterm_rem]
  rw [hm_cast] at hsum_le
  exact hsum_le.trans_eq (by dsimp only [C_tot]; ring)

/-- `O(τ)` convergence of the even-order spatial hyperbolic relaxation for `Even m`, `2 ≤ m`, and
`σ₀ = (-1)^{m/2}` when `f ∈ W^{2,∞}_{\mathrm{loc}}(ℝ)` has bounded second weak derivative. -/
theorem convergence_spatial_even {L T : ℝ} [Fact (0 < L)] {m : ℕ}
    (heven : Even m) (hm : 2 ≤ m) {f : ℝ → ℝ} (hf : MemW2InftyLoc f)
    (hf₂ : HasBoundedSecondWeakDeriv f) {σ₀ : ℝ} (hσ : σ₀ = (-1 : ℝ) ^ (m / 2))
    (hT : 0 < T) {u : ℝ → AddCircle L → ℝ} {u₀ : AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T ⊤ m u) (hu₀ : MemPeriodicSpaceWkp L ⊤ m u₀)
    (hlim : IsSpatialEvenLimitSolution L T m f σ₀ u₀ u)
    {q : ℝ → Fin m → ℝ → AddCircle L → ℝ}
    (hq : ∀ τ > 0, IsSpatialEvenEntropySolution L T m f σ₀ τ
      (fun j : Fin m ↦ spaceWeakDeriv j.val u₀) (q τ)) :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Ioi 0))
      (fun τ ↦ linfL2Norm T (fun t x ↦ u t x - q τ ⟨0, by omega⟩ t x) +
        ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩,
          Real.sqrt τ * linfL2Norm T (fun t x ↦ weakPartial L T ⊤ m 0 j.val u t x - q τ j t x))
      id := by
  obtain ⟨M, hM, htay, hlip⟩ := hf.exists_taylor_sq_and_lipschitz_deriv hf₂
  exact spatialEven_isBigO_of_taylor heven hm hf.contDiff_one hσ hT hu hu₀ hlim hq hM
    (mul_nonneg zero_le_two hM) (fun _ _ ↦ .of_forall fun _ ↦ htay _ _)
    (fun _ _ ↦ .of_forall fun _ ↦ hlip _ _)

/-- Compact-range `C^2(ℝ)` flux variant of even-order `O(τ)` convergence without global boundedness
of `f''`. -/
theorem convergence_spatial_even_of_compact_range {L T : ℝ} [Fact (0 < L)] {m : ℕ}
    (heven : Even m) (hm : 2 ≤ m) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {σ₀ : ℝ}
    (hσ : σ₀ = (-1 : ℝ) ^ (m / 2)) (hT : 0 < T)
    {u : ℝ → AddCircle L → ℝ} {u₀ : AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T ⊤ m u) (hu₀ : MemPeriodicSpaceWkp L ⊤ m u₀)
    (hlim : IsSpatialEvenLimitSolution L T m f σ₀ u₀ u)
    {q : ℝ → Fin m → ℝ → AddCircle L → ℝ}
    (hq : ∀ τ > 0, IsSpatialEvenEntropySolution L T m f σ₀ τ
      (fun j : Fin m ↦ spaceWeakDeriv j.val u₀) (q τ))
    {R : ℝ} (hR : 0 < R)
    (hu_R : ∀ᵐ z : ℝ × AddCircle L ∂((volume.restrict (Ioo 0 T)).prod volume), |u z.1 z.2| ≤ R)
    (hq_R : ∀ τ ∈ Ioc (0 : ℝ) 1,
      ∀ᵐ z : ℝ × AddCircle L ∂((volume.restrict (Ioo 0 T)).prod volume),
        |q τ ⟨0, by omega⟩ z.1 z.2| ≤ R) :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Ioi 0))
      (fun τ ↦ linfL2Norm T (fun t x ↦ u t x - q τ ⟨0, by omega⟩ t x) +
        ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩,
          Real.sqrt τ * linfL2Norm T (fun t x ↦ weakPartial L T ⊤ m 0 j.val u t x - q τ j t x))
      id := by
  have hp1 : 1 ≤ m / 2 := by omega
  have hσ2 : σ₀ ^ 2 = 1 := by rw [hσ]; exact neg_one_pow_sq_even_w (m / 2)
  have h0_max : JetPoly.MaxOrder m
      (evenApproxJet (m / 2) σ₀ ⟨0, by obtain ⟨p, rfl⟩ := heven; omega⟩) :=
    (maxOrder_evenApproxJet hp1 hσ2 _).mono (by obtain ⟨p, rfl⟩ := heven; omega)
  obtain ⟨B_bar, _, hB_bar⟩ := exists_uniform_bound_evalJetPoly hu h0_max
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
  refine spatialEven_isBigO_of_taylor heven hm (hf.of_le one_le_two) hσ hT hu hu₀ hlim hq
    hM_tay hK_lip_nn (fun τ hτ ↦ ?_) (fun τ hτ ↦ ?_)
  · filter_upwards [hq_R τ hτ, (hB_bar τ hτ).1] with z hqz hbz
    exact htay_Icc _ ⟨by linarith [(abs_le.1 hbz).1], by linarith [(abs_le.1 hbz).2]⟩
      _ ⟨by linarith [(abs_le.1 hqz).1], by linarith [(abs_le.1 hqz).2]⟩
  · filter_upwards [hu_R, (hB_bar τ hτ).1] with z huz hbz
    exact hlip_Icc _ ⟨by linarith [(abs_le.1 hbz).1], by linarith [(abs_le.1 hbz).2]⟩
      _ ⟨by linarith [(abs_le.1 huz).1], by linarith [(abs_le.1 huz).2]⟩

/-! ### Section 2: Non-constant smooth `2π`-periodic linear bi-harmonic witness (`m = 4`) -/

private instance instFactTwoPiPos_even : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
private abbrev EvenVec4 : Type := EuclideanSpace ℝ (Fin 4)
private def cos2Pi_even : AddCircle (2 * Real.pi) → ℝ := Real.cos_periodic.lift
private def sin2Pi_even : AddCircle (2 * Real.pi) → ℝ := Real.sin_periodic.lift
@[simp] private lemma cos2Pi_even_coe (x : ℝ) :
    cos2Pi_even (x : AddCircle (2 * Real.pi)) = Real.cos x := Real.cos_periodic.lift_coe x
@[simp] private lemma sin2Pi_even_coe (x : ℝ) :
    sin2Pi_even (x : AddCircle (2 * Real.pi)) = Real.sin x := Real.sin_periodic.lift_coe x

/-- Fourier-1 real `4 × 4` ODE matrix for the `m = 4` (`σ₀ = 1`, `f = 0`) relaxation on
`(sin x, cos x, sin x, cos x)`: `a₀' = a₃`, `a₁' = τ⁻¹ (a₂ - a₃)`, `a₂' = τ⁻¹ (-a₁ - a₂)`,
`a₃' = τ⁻¹ (-a₀ + a₁)`. -/
private def evenBiharmonicMat (τ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j : Fin 4 ↦ match i.val, j.val with
    | 0, 3 => 1
    | 1, 2 => τ⁻¹ | 1, 3 => -τ⁻¹
    | 2, 1 => -τ⁻¹ | 2, 2 => -τ⁻¹
    | 3, 0 => -τ⁻¹ | 3, 1 => τ⁻¹
    | _, _ => 0

private def evenBiharmonicOp (τ : ℝ) : EvenVec4 →L[ℝ] EvenVec4 :=
  (Matrix.toEuclideanLin (evenBiharmonicMat τ)).toContinuousLinearMap

private def evenBiharmonicSol (init : EvenVec4) (τ t : ℝ) : EvenVec4 :=
  NormedSpace.exp (t • evenBiharmonicOp τ) init

private lemma hasDerivAt_evenBiharmonicSol (init : EvenVec4) (τ t : ℝ) :
    HasDerivAt (evenBiharmonicSol init τ) (evenBiharmonicOp τ (evenBiharmonicSol init τ t)) t := by
  change HasDerivAt (fun s ↦ (NormedSpace.exp (s • evenBiharmonicOp τ)) init)
    ((evenBiharmonicOp τ) ((NormedSpace.exp (t • evenBiharmonicOp τ)) init)) t
  exact ((hasDerivAt_exp_smul_const' (evenBiharmonicOp τ) t).clm_apply
    (hasDerivAt_const t init)).congr_deriv (by simp)

private lemma hasDerivAt_evenBiharmonicSol_coord (init : EvenVec4) (τ t : ℝ) (k : Fin 4) :
    HasDerivAt (fun s ↦ (evenBiharmonicSol init τ s).ofLp k)
      ((evenBiharmonicOp τ (evenBiharmonicSol init τ t)).ofLp k) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_evenBiharmonicSol init τ t)

private lemma contDiff_evenBiharmonicSol_coord (init : EvenVec4) (τ : ℝ) (k : Fin 4) :
    ContDiff ℝ 1 (fun s ↦ (evenBiharmonicSol init τ s).ofLp k) := by
  have hdiff : Differentiable ℝ (evenBiharmonicSol init τ) := fun t ↦
    (hasDerivAt_evenBiharmonicSol init τ t).differentiableAt
  refine contDiff_one_iff_deriv.2
    ⟨fun t ↦ (hasDerivAt_evenBiharmonicSol_coord init τ t k).differentiableAt, ?_⟩
  rw [funext fun t ↦ (hasDerivAt_evenBiharmonicSol_coord init τ t k).deriv]
  exact (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp
    ((evenBiharmonicOp τ).continuous.comp hdiff.continuous)

private def evenBiharmonicField (init : EvenVec4) (τ : ℝ) :
    Fin 4 → ℝ → AddCircle (2 * Real.pi) → ℝ :=
  ![fun t x ↦ (evenBiharmonicSol init τ t).ofLp 0 * sin2Pi_even x,
    fun t x ↦ (evenBiharmonicSol init τ t).ofLp 1 * cos2Pi_even x,
    fun t x ↦ (evenBiharmonicSol init τ t).ofLp 2 * sin2Pi_even x,
    fun t x ↦ (evenBiharmonicSol init τ t).ofLp 3 * cos2Pi_even x]

private lemma isSpatialEvenEntropySolution_biharmonicField (init : EvenVec4) {τ : ℝ} (hτ : 0 < τ) :
    IsSpatialEvenEntropySolution (2 * Real.pi) 1 4 (fun _ ↦ 0) 1 τ
      ![fun x ↦ init.ofLp 0 * sin2Pi_even x, fun x ↦ init.ofLp 1 * cos2Pi_even x,
        fun x ↦ init.ofLp 2 * sin2Pi_even x, fun x ↦ init.ofLp 3 * cos2Pi_even x]
      (evenBiharmonicField init τ) := by
  have hq_c1 : ∀ j : Fin 4,
      ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ evenBiharmonicField init τ j z.1 z.2) := by
    have hs (k : Fin 4) : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦
        (evenBiharmonicSol init τ z.1).ofLp k * sin2Pi_even z.2) := by
      rw [show (fun z : ℝ × ℝ ↦ (evenBiharmonicSol init τ z.1).ofLp k * sin2Pi_even z.2) =
          fun z ↦ (evenBiharmonicSol init τ z.1).ofLp k * Real.sin z.2 from
        funext fun ⟨_, _⟩ ↦ by simp]
      exact ((contDiff_evenBiharmonicSol_coord init τ k).comp contDiff_fst).mul
        (Real.contDiff_sin.comp contDiff_snd)
    have hc (k : Fin 4) : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦
        (evenBiharmonicSol init τ z.1).ofLp k * cos2Pi_even z.2) := by
      rw [show (fun z : ℝ × ℝ ↦ (evenBiharmonicSol init τ z.1).ofLp k * cos2Pi_even z.2) =
          fun z ↦ (evenBiharmonicSol init τ z.1).ofLp k * Real.cos z.2 from
        funext fun ⟨_, _⟩ ↦ by simp]
      exact ((contDiff_evenBiharmonicSol_coord init τ k).comp contDiff_fst).mul
        (Real.contDiff_cos.comp contDiff_snd)
    intro j; fin_cases j <;> [exact hs 0; exact hc 1; exact hs 2; exact hc 3]
  have hsol0 : evenBiharmonicSol init τ 0 = init := by
    simp [evenBiharmonicSol, zero_smul, NormedSpace.exp_zero]
  refine isSpatialEvenEntropySolution_of_classical (by decide) (by decide) contDiff_const one_pos
    hτ.ne' hq_c1 (fun j x ↦ by fin_cases j <;> simp [evenBiharmonicField, hsol0]) fun j t _ x ↦ ?_
  have hop (k : Fin 4) : (evenBiharmonicOp τ (evenBiharmonicSol init τ t)).ofLp k =
      ∑ l : Fin 4, evenBiharmonicMat τ k l * (evenBiharmonicSol init τ t).ofLp l := by
    simp [evenBiharmonicOp, Matrix.mulVec, dotProduct]
  set y := (evenBiharmonicSol init τ t).ofLp
  fin_cases j
  · have hdt : deriv (fun s ↦ evenBiharmonicField init τ 0 s (x : AddCircle (2 * Real.pi))) t =
        y 3 * Real.sin x := by
      have heq : (fun s ↦ evenBiharmonicField init τ 0 s (x : AddCircle (2 * Real.pi))) =
          fun s ↦ (evenBiharmonicSol init τ s).ofLp 0 * Real.sin x := by
        ext s; simp [evenBiharmonicField]
      rw [heq, ((hasDerivAt_evenBiharmonicSol_coord init τ t 0).mul_const (Real.sin x)).deriv,
        hop 0]
      simp [Fin.sum_univ_four, evenBiharmonicMat, y]
    have hdx : deriv (fun r : ℝ ↦ spatialEvenFlux 4 (fun _ ↦ 0) 1 τ 0
        (fun i ↦ evenBiharmonicField init τ i t (r : AddCircle (2 * Real.pi)))) x =
        -y 3 * Real.sin x := by
      have heq : (fun r : ℝ ↦ spatialEvenFlux 4 (fun _ ↦ 0) 1 τ 0
          (fun i ↦ evenBiharmonicField init τ i t (r : AddCircle (2 * Real.pi)))) =
          fun r ↦ y 3 * Real.cos r := by
        ext r; simp [spatialEvenFlux_apply, evenBiharmonicField, y]
      rw [heq, (((Real.hasDerivAt_cos x).const_mul (y 3)).congr_deriv
        (by ring : y 3 * -Real.sin x = -y 3 * Real.sin x)).deriv]
    rw [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, hdt, hdx, spatialEvenSource_apply]; simp
  · have hdt : deriv (fun s ↦ evenBiharmonicField init τ 1 s (x : AddCircle (2 * Real.pi))) t =
        (τ⁻¹ * y 2 - τ⁻¹ * y 3) * Real.cos x := by
      have heq : (fun s ↦ evenBiharmonicField init τ 1 s (x : AddCircle (2 * Real.pi))) =
          fun s ↦ (evenBiharmonicSol init τ s).ofLp 1 * Real.cos x := by
        ext s; simp [evenBiharmonicField]
      rw [heq, ((hasDerivAt_evenBiharmonicSol_coord init τ t 1).mul_const (Real.cos x)).deriv,
        hop 1]
      simp [Fin.sum_univ_four, evenBiharmonicMat, y, sub_eq_add_neg]
    have hdx : deriv (fun r : ℝ ↦ spatialEvenFlux 4 (fun _ ↦ 0) 1 τ 1
        (fun i ↦ evenBiharmonicField init τ i t (r : AddCircle (2 * Real.pi)))) x =
        -τ⁻¹ * y 2 * Real.cos x := by
      have heq : (fun r : ℝ ↦ spatialEvenFlux 4 (fun _ ↦ 0) 1 τ 1
          (fun i ↦ evenBiharmonicField init τ i t (r : AddCircle (2 * Real.pi)))) =
          fun r ↦ (-τ⁻¹ * y 2) * Real.sin r := by
        ext r; simp [spatialEvenFlux_apply, spatialEvenSign_apply, evenBiharmonicField, y]; ring
      rw [heq, (((Real.hasDerivAt_sin x).const_mul (-τ⁻¹ * y 2)).congr_deriv
        (by ring : -τ⁻¹ * y 2 * Real.cos x = -τ⁻¹ * y 2 * Real.cos x)).deriv]
    rw [show (⟨1, by decide⟩ : Fin 4) = 1 from rfl, hdt, hdx, spatialEvenSource_apply]
    simp [spatialEvenSign_apply, evenBiharmonicField, y]; ring
  · have hdt : deriv (fun s ↦ evenBiharmonicField init τ 2 s (x : AddCircle (2 * Real.pi))) t =
        (-τ⁻¹ * y 1 - τ⁻¹ * y 2) * Real.sin x := by
      have heq : (fun s ↦ evenBiharmonicField init τ 2 s (x : AddCircle (2 * Real.pi))) =
          fun s ↦ (evenBiharmonicSol init τ s).ofLp 2 * Real.sin x := by
        ext s; simp [evenBiharmonicField]
      rw [heq, ((hasDerivAt_evenBiharmonicSol_coord init τ t 2).mul_const (Real.sin x)).deriv,
        hop 2]
      simp [Fin.sum_univ_four, evenBiharmonicMat, y, sub_eq_add_neg]
    have hdx : deriv (fun r : ℝ ↦ spatialEvenFlux 4 (fun _ ↦ 0) 1 τ 2
        (fun i ↦ evenBiharmonicField init τ i t (r : AddCircle (2 * Real.pi)))) x =
        τ⁻¹ * y 1 * Real.sin x := by
      have heq : (fun r : ℝ ↦ spatialEvenFlux 4 (fun _ ↦ 0) 1 τ 2
          (fun i ↦ evenBiharmonicField init τ i t (r : AddCircle (2 * Real.pi)))) =
          fun r ↦ (-τ⁻¹ * y 1) * Real.cos r := by
        ext r; simp [spatialEvenFlux_apply, spatialEvenSign_apply, evenBiharmonicField, y]; ring
      rw [heq, (((Real.hasDerivAt_cos x).const_mul (-τ⁻¹ * y 1)).congr_deriv
        (by ring : -τ⁻¹ * y 1 * -Real.sin x = τ⁻¹ * y 1 * Real.sin x)).deriv]
    rw [show (⟨2, by decide⟩ : Fin 4) = 2 from rfl, hdt, hdx, spatialEvenSource_apply]
    simp [spatialEvenSign_apply, evenBiharmonicField, y]; ring
  · have hdt : deriv (fun s ↦ evenBiharmonicField init τ 3 s (x : AddCircle (2 * Real.pi))) t =
        (-τ⁻¹ * y 0 + τ⁻¹ * y 1) * Real.cos x := by
      have heq : (fun s ↦ evenBiharmonicField init τ 3 s (x : AddCircle (2 * Real.pi))) =
          fun s ↦ (evenBiharmonicSol init τ s).ofLp 3 * Real.cos x := by
        ext s; simp [evenBiharmonicField]
      rw [heq, ((hasDerivAt_evenBiharmonicSol_coord init τ t 3).mul_const (Real.cos x)).deriv,
        hop 3]
      simp [Fin.sum_univ_four, evenBiharmonicMat, y]
    have hdx : deriv (fun r : ℝ ↦ spatialEvenFlux 4 (fun _ ↦ 0) 1 τ 3
        (fun i ↦ evenBiharmonicField init τ i t (r : AddCircle (2 * Real.pi)))) x =
        τ⁻¹ * y 0 * Real.cos x := by
      have heq : (fun r : ℝ ↦ spatialEvenFlux 4 (fun _ ↦ 0) 1 τ 3
          (fun i ↦ evenBiharmonicField init τ i t (r : AddCircle (2 * Real.pi)))) =
          fun r ↦ (τ⁻¹ * y 0) * Real.sin r := by
        ext r
        simp [spatialEvenFlux_apply, spatialEvenSign_apply, evenBiharmonicField, y]
        norm_num [show (-1 : ℝ) ^ 6 = 1 by norm_num]; ring
      rw [heq, (((Real.hasDerivAt_sin x).const_mul (τ⁻¹ * y 0)).congr_deriv
        (by ring : τ⁻¹ * y 0 * Real.cos x = τ⁻¹ * y 0 * Real.cos x)).deriv]
    rw [show (⟨3, by decide⟩ : Fin 4) = 3 from rfl, hdt, hdx, spatialEvenSource_apply]
    simp [spatialEvenSign_apply, evenBiharmonicField, y]
    norm_num [show (-1 : ℝ) ^ 6 = 1 by norm_num]; ring

/-- Non-constant smooth `2π`-periodic witness for `convergence_spatial_even` on the linear
bi-harmonic equation `∂_t u + ∂_x^4 u = 0` (`m = 4`, `σ₀ = 1`, `f = 0`), with
`u(t, x) = exp(-t) sin x` and exact smooth `2π`-periodic entropy solutions `q τ`. -/
theorem exists_nonconst_biharmonic_convergence_witness :
    have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    ∃ (u : ℝ → AddCircle (2 * Real.pi) → ℝ) (u₀ : AddCircle (2 * Real.pi) → ℝ)
      (q : ℝ → Fin 4 → ℝ → AddCircle (2 * Real.pi) → ℝ),
      (∀ t x : ℝ, u t (x : AddCircle (2 * Real.pi)) = Real.exp (-t) * Real.sin x) ∧
      (∃ x₁ x₂ : AddCircle (2 * Real.pi), u 0 x₁ ≠ u 0 x₂) ∧
      (∃ t₁ t₂ : ℝ, t₁ ∈ Ioo 0 1 ∧ t₂ ∈ Ioo 0 1 ∧ u t₁ (Real.pi / 2 : ℝ) ≠ u t₂ (Real.pi / 2 : ℝ)) ∧
      MemPeriodicWkp (2 * Real.pi) 1 ⊤ 4 u ∧ MemPeriodicSpaceWkp (2 * Real.pi) ⊤ 4 u₀ ∧
      IsLinearBiharmonicLimitSolution (2 * Real.pi) 1 u₀ u ∧
      (∀ τ > 0, IsSpatialEvenEntropySolution (2 * Real.pi) 1 4 (fun _ ↦ 0) 1 τ
        (fun j : Fin 4 ↦ spaceWeakDeriv j.val u₀) (q τ)) ∧
      Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Ioi 0))
        (fun τ ↦ linfL2Norm 1 (fun t x ↦ u t x - q τ 0 t x) +
          ∑ j ∈ Finset.univ.erase 0,
            Real.sqrt τ * linfL2Norm 1 (fun t x ↦
              weakPartial (2 * Real.pi) 1 ⊤ 4 0 j.val u t x - q τ j t x)) id := by
  let u : ℝ → AddCircle (2 * Real.pi) → ℝ := fun t x ↦ Real.exp (-t) * sin2Pi_even x
  let u₀ : AddCircle (2 * Real.pi) → ℝ := sin2Pi_even
  have hu_eval (t x : ℝ) : u t (x : AddCircle (2 * Real.pi)) = Real.exp (-t) * Real.sin x := by
    simp [u]
  have hu_cov : spacetimeCover u = fun z ↦
      Real.exp (-(WithLp.ofLp z).1) * Real.sin (WithLp.ofLp z).2 :=
    funext fun z ↦ (spacetimeCover_apply u z).trans (hu_eval (WithLp.ofLp z).1 (WithLp.ofLp z).2)
  have hu_smooth : ContDiff ℝ (⊤ : ℕ∞) (spacetimeCover u) := by
    rw [hu_cov]
    exact (Real.contDiff_exp.comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).contDiff.fst.neg)).mul
      (Real.contDiff_sin.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).contDiff.snd)
  have hu_wkp : MemPeriodicWkp (2 * Real.pi) 1 ⊤ 4 u :=
    memPeriodicWkp_of_contDiff hu_smooth (by simp)
  have hu0_eq : u 0 = u₀ := by ext x; simp [u, u₀]
  have hu₀_wkp : MemPeriodicSpaceWkp (2 * Real.pi) ⊤ 4 u₀ :=
    hu0_eq ▸ memPeriodicSpaceWkp_zero_of_contDiff hu_smooth (by simp)
  have hu_dt (t x : ℝ) :
      iteratedPeriodicPartial 1 0 u t ↑x = -Real.exp (-t) * Real.sin x := by
    rw [iteratedPeriodicPartial_succ_zero, iteratedPeriodicPartial_zero_zero,
      periodicTimeDeriv_apply, funext fun s ↦ hu_eval s x]
    exact ((((hasDerivAt_id t).neg.exp).mul_const (Real.sin x)).congr_deriv (by dsimp; ring)).deriv
  have hu_dx1 (t x : ℝ) :
      iteratedPeriodicPartial 0 1 u t ↑x = Real.exp (-t) * Real.cos x := by
    rw [iteratedPeriodicPartial_succ_right, iteratedPeriodicPartial_zero_zero]; dsimp only
    rw [periodicSpaceDeriv_coe, spaceCover_def, funext fun y ↦ hu_eval t y]
    exact ((Real.hasDerivAt_sin x).const_mul (Real.exp (-t))).deriv
  have hu_dx2 (t x : ℝ) :
      iteratedPeriodicPartial 0 2 u t ↑x = -Real.exp (-t) * Real.sin x := by
    rw [iteratedPeriodicPartial_succ_right]; dsimp only
    rw [periodicSpaceDeriv_coe, spaceCover_def, funext fun y ↦ hu_dx1 t y]
    exact ((((Real.hasDerivAt_cos x).const_mul (Real.exp (-t)))).congr_deriv (by ring)).deriv
  have hu_dx3 (t x : ℝ) :
      iteratedPeriodicPartial 0 3 u t ↑x = -Real.exp (-t) * Real.cos x := by
    rw [iteratedPeriodicPartial_succ_right]; dsimp only
    rw [periodicSpaceDeriv_coe, spaceCover_def, funext fun y ↦ hu_dx2 t y]
    exact ((Real.hasDerivAt_sin x).const_mul (-Real.exp (-t))).deriv
  have hu_dx4 (t x : ℝ) :
      iteratedPeriodicPartial 0 4 u t ↑x = Real.exp (-t) * Real.sin x := by
    rw [iteratedPeriodicPartial_succ_right]; dsimp only
    rw [periodicSpaceDeriv_coe, spaceCover_def, funext fun y ↦ hu_dx3 t y]
    exact ((((Real.hasDerivAt_cos x).const_mul (-Real.exp (-t)))).congr_deriv (by ring)).deriv
  have hlim_sp : IsSpatialEvenLimitSolution (2 * Real.pi) 1 4 (fun _ ↦ 0) 1 u₀ u :=
    isSpatialEvenLimitSolution_of_classical hu_smooth (by simp) (congrFun hu0_eq) fun t _ x ↦ by
      induction x using QuotientAddGroup.induction_on with
      | H y => rw [hu_dt, hu_dx1, hu_dx4]; simp
  have hlim : IsLinearBiharmonicLimitSolution (2 * Real.pi) 1 u₀ u :=
    (isLinearBiharmonicLimitSolution_iff _ _ _ _).2 hlim_sp
  have hsc_sin : spaceCover sin2Pi_even = Real.sin := by
    rw [spaceCover_def]; exact funext sin2Pi_even_coe
  have hsc_cos : spaceCover cos2Pi_even = Real.cos := by
    rw [spaceCover_def]; exact funext cos2Pi_even_coe
  have hsw0 : spaceWeakDeriv 0 u₀ = sin2Pi_even := spaceWeakDeriv_zero u₀
  have hsw1 : spaceWeakDeriv 1 u₀ = cos2Pi_even := by
    rw [spaceWeakDeriv_eq_periodicSpaceDeriv_of_contDiff u₀ (hsc_sin ▸ Real.contDiff_sin)]
    ext x; induction x using QuotientAddGroup.induction_on with
    | H y => rw [periodicSpaceDeriv_coe, hsc_sin, Real.deriv_sin, ← cos2Pi_even_coe]
  have hsw2 : spaceWeakDeriv 2 u₀ = -sin2Pi_even := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, spaceWeakDeriv_succ, hsw1,
      spaceWeakDeriv_eq_periodicSpaceDeriv_of_contDiff cos2Pi_even (hsc_cos ▸ Real.contDiff_cos)]
    ext x; induction x using QuotientAddGroup.induction_on with
    | H y => rw [periodicSpaceDeriv_coe, hsc_cos, Real.deriv_cos]; simp
  have hsw3 : spaceWeakDeriv 3 u₀ = -cos2Pi_even := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, spaceWeakDeriv_succ, hsw2,
      spaceWeakDeriv_eq_periodicSpaceDeriv_of_contDiff (-sin2Pi_even)
        (by rw [show spaceCover (-sin2Pi_even) = -Real.sin by
          rw [spaceCover_def]; ext y; simp]; exact Real.contDiff_sin.neg)]
    ext x; induction x using QuotientAddGroup.induction_on with
    | H y =>
      have hd_neg : deriv (fun r : ℝ ↦ -Real.sin r) y = -Real.cos y :=
        ((Real.hasDerivAt_sin y).neg).deriv
      rw [periodicSpaceDeriv_coe, spaceCover_def,
        show (fun r : ℝ ↦ (-sin2Pi_even) (r : AddCircle (2 * Real.pi))) = fun r ↦ -Real.sin r by
          ext r; simp, hd_neg]
      simp
  let init4 : EvenVec4 := WithLp.toLp 2 ![1, 1, -1, -1]
  have hinit_eq : (fun j : Fin 4 ↦ spaceWeakDeriv j.val u₀) =
      ![fun x ↦ init4.ofLp 0 * sin2Pi_even x, fun x ↦ init4.ofLp 1 * cos2Pi_even x,
        fun x ↦ init4.ofLp 2 * sin2Pi_even x, fun x ↦ init4.ofLp 3 * cos2Pi_even x] := by
    ext j x; fin_cases j <;> simp [hsw0, hsw1, hsw2, hsw3, init4]
  have hq_ent : ∀ τ > 0, IsSpatialEvenEntropySolution (2 * Real.pi) 1 4 (fun _ ↦ 0) 1 τ
      (fun j : Fin 4 ↦ spaceWeakDeriv j.val u₀) (evenBiharmonicField init4 τ) :=
    fun τ hτ ↦ hinit_eq ▸ isSpatialEvenEntropySolution_biharmonicField init4 hτ
  have hnonconst_x : ∃ x₁ x₂ : AddCircle (2 * Real.pi), u 0 x₁ ≠ u 0 x₂ := by
    refine ⟨(0 : ℝ), (Real.pi / 2 : ℝ), ?_⟩; rw [hu_eval, hu_eval]; simp
  have hnonconst_t : ∃ t₁ t₂ : ℝ, t₁ ∈ Ioo 0 1 ∧ t₂ ∈ Ioo 0 1 ∧
      u t₁ (Real.pi / 2 : ℝ) ≠ u t₂ (Real.pi / 2 : ℝ) := by
    refine ⟨1 / 4, 1 / 2, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [hu_eval, hu_eval, Real.sin_pi_div_two, mul_one, mul_one]
    exact ne_of_gt (Real.exp_strictMono (by norm_num))
  have hf_loc : MemW2InftyLoc (fun _ : ℝ ↦ 0) := memW2InftyLoc_of_contDiff contDiff_const
  have hf_bdd : HasBoundedSecondWeakDeriv (fun _ : ℝ ↦ 0) := by
    refine hasBoundedSecondWeakDeriv_iff.2 ⟨fun _ ↦ 0, ?_, MemLp.zero⟩
    rw [show deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 from funext fun _ ↦ deriv_const _ 0]
    exact TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      (continuous_const.locallyIntegrable.locallyIntegrableOn _)
      (continuous_const.locallyIntegrable.locallyIntegrableOn _)
      fun x _ ↦ by simpa using (hasDerivAt_const x (0 : ℝ)).hasFDerivAt.hasLineDerivAt 1
  exact ⟨u, u₀, evenBiharmonicField init4, hu_eval, hnonconst_x, hnonconst_t, hu_wkp, hu₀_wkp,
    hlim, hq_ent, convergence_spatial_even (by decide) (by decide) hf_loc hf_bdd (by norm_num)
      one_pos hu_wkp hu₀_wkp hlim_sp hq_ent⟩

end Papers.arxiv_2508_04112
end
