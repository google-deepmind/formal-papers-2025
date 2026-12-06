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

public import Papers.arxiv_2508_04112.KuramotoSivashinskyDefs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2508_04112.KuramotoSivashinskyWitness

/-!
# Kuramoto-Sivashinsky Relative-Energy Convergence and Smooth Periodic Witnesses

Proves the uniform Dafermos relative-energy Grönwall bound and `O(τ)` convergence theorems for the
four-component hyperbolic relaxation of the Kuramoto-Sivashinsky and generalized
Kuramoto-Sivashinsky equations, together with non-constant smooth periodic steady witnesses and the
odd-order dispersion PDE discrepancy check under standard Lean axioms.

## Source correspondence
* Section 3.5 of `arXiv:2508.04112v2` (lines 1897–2014):
  Theorem 3.7 and Remark 3.8 (lines 1937–1939).

## Formalization notes
* In Theorem 3.7 (lines 1925–1928), the equations and initial
  tuple cite Eq. (3.6), Eq. (3.7), and
  `\partial_x^{m-1} u_0` instead of Eq. (3.79), Eq. (3.81), and
  `\partial_x^3 u_0`; `ks_wave_not_spatial_odd_limit` and `convergence_kuramoto_sivashinsky`
  establish both the odd-order discrepancy and the repaired `O(τ)` convergence theorem.
-/

public section
noncomputable section
namespace Papers.arxiv_2508_04112

open Asymptotics Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Matrix NNReal Topology

/-! ### Section 1: Relative-energy Grönwall bound and `O(τ)` convergence theorems -/

private theorem integrable_cutoff_mul_slab_ks {L T : ℝ} [Fact (0 < L)] {θ : ℝ → ℝ}
    (hθ : IsNonnegTimeCutoff T θ) {g : ℝ × AddCircle L → ℝ}
    (hg : Integrable g ((volume.restrict (Ioo 0 T)).prod volume)) :
    Integrable (fun z : ℝ × AddCircle L ↦ θ z.1 * g z)
      ((volume.restrict (Ioo 0 T)).prod volume) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T)
    hθ.contDiff.continuous.continuousOn
  exact hg.bdd_mul (hθ.contDiff.continuous.comp continuous_fst).aestronglyMeasurable
    ((Measure.quasiMeasurePreserving_fst.ae (self_mem_ae_restrict measurableSet_Ioo)).mono
      fun z hz ↦ hM z.1 (Ioo_subset_Icc_self hz))

private theorem integrable_cutoff_top_mul_slab_ks {L T : ℝ} [Fact (0 < L)] {θ : ℝ → ℝ}
    (hθ : IsNonnegTimeCutoff T θ) {v : ℝ → AddCircle L → ℝ}
    (hv : MemLp (Function.uncurry v) ⊤ ((volume.restrict (Ioo 0 T)).prod volume))
    {g : ℝ × AddCircle L → ℝ} (hg : Integrable g ((volume.restrict (Ioo 0 T)).prod volume)) :
    Integrable (fun z : ℝ × AddCircle L ↦ (θ z.1 * v z.1 z.2) * g z)
      ((volume.restrict (Ioo 0 T)).prod volume) := by
  let μP : Measure (ℝ × AddCircle L) := (volume.restrict (Ioo 0 T)).prod volume
  have hne : eLpNormEssSup (Function.uncurry v) μP ≠ ⊤ := by
    have h := hv.eLpNorm_ne_top; rwa [eLpNorm_exponent_top hv.aestronglyMeasurable] at h
  have hae : ∀ᵐ z : ℝ × AddCircle L ∂μP,
      ‖Function.uncurry v z‖ ≤ (eLpNormEssSup (Function.uncurry v) μP).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := Function.uncurry v) (μ := μP)] with z hz
    rw [Real.norm_eq_abs, ← ENNReal.toReal_ofReal (abs_nonneg _), ← Real.eNorm_eq_ofReal_abs]
    exact ENNReal.toReal_mono hne hz
  exact ((integrable_cutoff_mul_slab_ks hθ hg).bdd_mul hv.aestronglyMeasurable hae).congr
    (.of_forall fun _ ↦ by dsimp [Function.uncurry]; ring)

private lemma tauZeroPart_dt_ks (P : JetPoly) : P.dt.tauZeroPart = P.tauZeroPart.dt := by
  simp [JetPoly.dt_def, JetPoly.tauZeroPart_def, List.filter_map, Function.comp_def]
private lemma tauZeroPart_dx_ks (P : JetPoly) : P.dx.tauZeroPart = P.tauZeroPart.dx := by
  simp [JetPoly.dx_def, JetPoly.tauZeroPart_def, List.filter_map, Function.comp_def]
private lemma abs_add4_ks (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  linarith [abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]

private lemma ks_Res0_bound {L T : ℝ} [Fact (0 < L)] {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f)
    {u : ℝ → AddCircle L → ℝ} {u₀ : AddCircle L → ℝ} (hu : MemPeriodicWkp L T ⊤ 4 u)
    (hlim : IsGenKSLimitSolution L T f u₀ u) {L_lip : ℝ} (hL_lip : 0 ≤ L_lip)
    (hlip : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ᵐ z : ℝ × AddCircle L
      ∂((volume.restrict (Ioo 0 T)).prod volume),
        |deriv f (evalJetPoly L T 4 u τ (ksApproxJet 0) z.1 z.2) - deriv f (u z.1 z.2)| ≤
        L_lip * |evalJetPoly L T 4 u τ (ksApproxJet 0) z.1 z.2 - u z.1 z.2|) :
    ∃ B_bx ≥ 0, ∃ C_R ≥ 0, ∀ τ ∈ Ioc (0 : ℝ) 1,
      (∀ᵐ z : ℝ × AddCircle L ∂((volume.restrict (Ioo 0 T)).prod volume),
        |evalJetPoly L T 4 u τ (ksApproxJet 0).dx z.1 z.2| ≤ B_bx) ∧
      (∀ᵐ z : ℝ × AddCircle L ∂((volume.restrict (Ioo 0 T)).prod volume),
        |evalJetPoly L T 4 u τ (ksApproxJet 0).dt z.1 z.2 +
          deriv f (evalJetPoly L T 4 u τ (ksApproxJet 0) z.1 z.2) *
            evalJetPoly L T 4 u τ (ksApproxJet 0).dx z.1 z.2 +
          evalJetPoly L T 4 u τ (ksApproxJet 2) z.1 z.2 +
          evalJetPoly L T 4 u τ (ksApproxJet 3).dx z.1 z.2| ≤ C_R * τ) := by
  have hpde_ae := (isGenKSLimitSolution_iff.1 hlim).2; have hP_max := maxOrder_ksApproxJet
  obtain ⟨B_bx, hB_bx_nn, hB_bx⟩ := exists_uniform_bound_evalJetPoly hu (hP_max 0).dx
  obtain ⟨B_r0, _, hB_r0⟩ :=
    exists_uniform_bound_evalJetPoly hu ((hP_max 0).tauRemPart.mono (by omega))
  obtain ⟨B_rt, _, hB_rt⟩ := exists_uniform_bound_evalJetPoly hu (hP_max 0).dt.tauRemPart
  obtain ⟨B_rx, _, hB_rx⟩ := exists_uniform_bound_evalJetPoly hu (hP_max 0).dx.tauRemPart
  obtain ⟨B_r3, _, hB_r3⟩ := exists_uniform_bound_evalJetPoly hu (hP_max 3).dx.tauRemPart
  obtain ⟨B_u, _, hB_u⟩ := exists_uniform_bound_evalJetPoly hu
    (JetPoly.maxOrder_single (d := 0) (α := 0) (β := 0) 1 (Nat.zero_le 4))
  obtain ⟨M_df, hM_df⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-B_u) B_u)
    (hf1.continuous_deriv le_rfl).continuousOn
  set B_df : ℝ := max M_df 0; have hB_df_nn : 0 ≤ B_df := le_max_right _ _
  set C_R : ℝ := B_rt + L_lip * B_r0 * B_bx + B_df * B_rx + B_r3
  refine ⟨B_bx, hB_bx_nn, C_R, by positivity, fun τ hτ ↦ ⟨(hB_bx τ hτ).1, ?_⟩⟩
  have hτ_pos : 0 < τ := hτ.1; let ej := evalJetPoly L T 4 u τ
  filter_upwards [hpde_ae, (hB_bx τ hτ).1, (hB_r0 τ hτ).1, (hB_rt τ hτ).1, (hB_rx τ hτ).1,
    (hB_r3 τ hτ).1, (hB_u τ hτ).1, hlip τ hτ] with ⟨t, x⟩ hpde hbx hr0 hrt hrx hr3 hu_bd hlip_z
  have hu_abs : |u t x| ≤ B_u := by simpa [JetPoly.single_def] using hu_bd
  have hdf_u : |deriv f (u t x)| ≤ B_df :=
    (Real.norm_eq_abs _ ▸ hM_df (u t x) (abs_le.1 hu_abs)).trans (le_max_left _ _)
  have hd_q0 : ej (ksApproxJet 0) t x - u t x = τ * ej (ksApproxJet 0).tauRemPart t x := by
    have hd := congrFun (congrFun (evalJetPoly_decomp_tauZero L T 4 u τ (ksApproxJet 0)) t) x
    rw [tauZeroPart_ksApproxJet 0] at hd; simp [JetPoly.single_def] at hd; linarith
  have hd_q0t : ej (ksApproxJet 0).dt t x = weakPartial L T ⊤ 4 1 0 u t x +
      τ * ej ((ksApproxJet 0).dt).tauRemPart t x := by
    simpa [tauZeroPart_dt_ks, tauZeroPart_ksApproxJet 0, JetPoly.single_def] using
      congrFun (congrFun (evalJetPoly_decomp_tauZero L T 4 u τ (ksApproxJet 0).dt) t) x
  have hd_q0x : ej (ksApproxJet 0).dx t x = weakPartial L T ⊤ 4 0 1 u t x +
      τ * ej ((ksApproxJet 0).dx).tauRemPart t x := by
    simpa [tauZeroPart_dx_ks, tauZeroPart_ksApproxJet 0, JetPoly.single_def] using
      congrFun (congrFun (evalJetPoly_decomp_tauZero L T 4 u τ (ksApproxJet 0).dx) t) x
  have hd_q2 : ej (ksApproxJet 2) t x = weakPartial L T ⊤ 4 0 2 u t x := by
    have hd := congrFun (congrFun (evalJetPoly_decomp_tauZero L T 4 u τ (ksApproxJet 2)) t) x
    have hr : (ksApproxJet 2).tauRemPart = [] := by
      simp [ksApproxJet_def, JetPoly.tauRemPart_def, JetPoly.single_def]
    rw [tauZeroPart_ksApproxJet 2, hr] at hd; simpa [JetPoly.single_def] using hd
  have hd_q3x : ej (ksApproxJet 3).dx t x = weakPartial L T ⊤ 4 0 4 u t x +
      τ * ej ((ksApproxJet 3).dx).tauRemPart t x := by
    simpa [tauZeroPart_dx_ks, tauZeroPart_ksApproxJet 3, JetPoly.single_def] using
      congrFun (congrFun (evalJetPoly_decomp_tauZero L T 4 u τ (ksApproxJet 3).dx) t) x
  have hRes_eq : ej (ksApproxJet 0).dt t x + deriv f (ej (ksApproxJet 0) t x) *
      ej (ksApproxJet 0).dx t x + ej (ksApproxJet 2) t x + ej (ksApproxJet 3).dx t x =
      τ * ej ((ksApproxJet 0).dt).tauRemPart t x +
      (deriv f (ej (ksApproxJet 0) t x) - deriv f (u t x)) * ej (ksApproxJet 0).dx t x +
      τ * (deriv f (u t x) * ej ((ksApproxJet 0).dx).tauRemPart t x) +
      τ * ej ((ksApproxJet 3).dx).tauRemPart t x := by
    rw [show deriv f (ej (ksApproxJet 0) t x) * ej (ksApproxJet 0).dx t x =
      (deriv f (ej (ksApproxJet 0) t x) - deriv f (u t x)) * ej (ksApproxJet 0).dx t x +
        deriv f (u t x) * ej (ksApproxJet 0).dx t x by ring, hd_q0t, hd_q0x, hd_q2, hd_q3x]
    linarith
  have hlip_tau : |deriv f (ej (ksApproxJet 0) t x) - deriv f (u t x)| ≤ L_lip * B_r0 * τ :=
    hlip_z.trans <| by rw [hd_q0, abs_mul, abs_of_pos hτ_pos]; nlinarith
      [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr0 hτ_pos.le) hL_lip]
  have h1 : |τ * ej ((ksApproxJet 0).dt).tauRemPart t x| ≤ B_rt * τ := by
    rw [abs_mul, abs_of_pos hτ_pos, mul_comm]; exact mul_le_mul_of_nonneg_right hrt hτ_pos.le
  have h2 : |(deriv f (ej (ksApproxJet 0) t x) - deriv f (u t x)) * ej (ksApproxJet 0).dx t x| ≤
      L_lip * B_r0 * B_bx * τ := by
    rw [abs_mul]; exact (mul_le_mul hlip_tau hbx (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have h3 : |τ * (deriv f (u t x) * ej ((ksApproxJet 0).dx).tauRemPart t x)| ≤
      B_df * B_rx * τ := by
    rw [abs_mul, abs_mul, abs_of_pos hτ_pos]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hdf_u hrx (abs_nonneg _) hB_df_nn)
      hτ_pos.le).trans_eq (by ring)
  have h4 : |τ * ej ((ksApproxJet 3).dx).tauRemPart t x| ≤ B_r3 * τ := by
    rw [abs_mul, abs_of_pos hτ_pos, mul_comm]; exact mul_le_mul_of_nonneg_right hr3 hτ_pos.le
  dsimp only; rw [hRes_eq]; dsimp only [C_R]; linarith [abs_add4_ks
    (τ * ej ((ksApproxJet 0).dt).tauRemPart t x)
    ((deriv f (ej (ksApproxJet 0) t x) - deriv f (u t x)) * ej (ksApproxJet 0).dx t x)
    (τ * (deriv f (u t x) * ej ((ksApproxJet 0).dx).tauRemPart t x))
    (τ * ej ((ksApproxJet 3).dx).tauRemPart t x)]

/-- Uniform Dafermos relative-energy Grönwall bound for `IsGenKSEntropySolution` against
`ksApproxJet` under quadratic Taylor and local Lipschitz-derivative bounds on `f`. -/
theorem ks_relEntropy_bound {L T : ℝ} [hL : Fact (0 < L)] {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f)
    (hT : 0 < T) {u : ℝ → AddCircle L → ℝ} {u₀ : AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T ⊤ 4 u) (hu₀ : MemPeriodicSpaceWkp L ⊤ 4 u₀)
    (hlim : IsGenKSLimitSolution L T f u₀ u)
    {qInit : ℝ → Fin 4 → AddCircle L → ℝ} {q : ℝ → Fin 4 → ℝ → AddCircle L → ℝ}
    (hq : ∀ τ ∈ Ioc (0 : ℝ) 1, IsGenKSEntropySolution L T f τ (qInit τ) (q τ))
    {M_tay L_lip : ℝ} (hM_tay : 0 ≤ M_tay) (hL_lip : 0 ≤ L_lip)
    (htaylor : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ᵐ z : ℝ × AddCircle L
      ∂((volume.restrict (Ioo 0 T)).prod volume),
        |f (q τ 0 z.1 z.2) - f (evalJetPoly L T 4 u τ (ksApproxJet 0) z.1 z.2) -
          deriv f (evalJetPoly L T 4 u τ (ksApproxJet 0) z.1 z.2) *
            (q τ 0 z.1 z.2 - evalJetPoly L T 4 u τ (ksApproxJet 0) z.1 z.2)| ≤
        M_tay * (q τ 0 z.1 z.2 - evalJetPoly L T 4 u τ (ksApproxJet 0) z.1 z.2) ^ 2)
    (hlip : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ᵐ z : ℝ × AddCircle L
      ∂((volume.restrict (Ioo 0 T)).prod volume),
        |deriv f (evalJetPoly L T 4 u τ (ksApproxJet 0) z.1 z.2) - deriv f (u z.1 z.2)| ≤
        L_lip * |evalJetPoly L T 4 u τ (ksApproxJet 0) z.1 z.2 - u z.1 z.2|) :
    ∃ C_res ≥ 0, ∃ K ≥ 0, ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      weightedRelEntropySpatial (ksWeights τ) (q τ)
        (fun j ↦ evalJetPoly L T 4 u τ (ksApproxJet j)) t ≤
      (weightedRelEntropyInit (ksWeights τ) (qInit τ)
        (fun j ↦ evalJetInit L T 4 u u₀ τ (ksApproxJet j)) + C_res * τ ^ 2) *
        Real.exp (K * T) := by
  have hL_pos : 0 < L := hL.out; have := isFiniteMeasure_prod_slab L T
  let μP : Measure (ℝ × AddCircle L) := (volume.restrict (Ioo 0 T)).prod volume
  have htr := (isGenKSLimitSolution_iff.1 hlim).1; have hP_max := maxOrder_ksApproxJet
  obtain ⟨B_bx, hB_bx_nn, C_R, hC_R_nn, hB_res⟩ := ks_Res0_bound hf1 hu hlim hL_lip hlip
  set C_res : ℝ := T * ((L / 2) * C_R ^ 2); set K : ℝ := 2 * M_tay * B_bx + 2
  refine ⟨C_res, by positivity, K, by positivity, fun τ hτ ↦ ?_⟩
  have hτ_pos : 0 < τ := hτ.1; let w := ksWeights τ; have hw_nn := ksWeights_nonneg hτ_pos.le
  let qBar := fun j : Fin 4 ↦ evalJetPoly L T 4 u τ (ksApproxJet j)
  let qBart := fun j : Fin 4 ↦ evalJetPoly L T 4 u τ (ksApproxJet j).dt
  let qBarx := fun j : Fin 4 ↦ evalJetPoly L T 4 u τ (ksApproxJet j).dx
  have hqBar_bst (j : Fin 4) := isBoundedSmoothApproxTestField_evalJetPoly hT (by omega) hu hu₀
    htr τ (hP_max j)
  have hqτ := isGenKSEntropySolution_iff.1 (hq τ hτ)
  let Res0 : ℝ → AddCircle L → ℝ := fun t x ↦
    qBart 0 t x + deriv f (qBar 0 t x) * qBarx 0 t x + qBar 2 t x + qBarx 3 t x
  obtain ⟨hbx_ae, hRes0_ae⟩ := hB_res τ hτ
  let g_const : ℝ := (L / 2) * (C_R * τ) ^ 2
  have hfq0_int : Integrable (fun z : ℝ × AddCircle L ↦ f (q τ 0 z.1 z.2)) μP :=
    ((hqτ.integrable_flux 0).sub (hqτ.memLinfL2 3).integrable_prod).congr
      (.of_forall fun _ ↦ by simp)
  have hflux_diss : ∀ θ : ℝ → ℝ, IsNonnegTimeCutoff T θ →
      (∫ t in Ioo 0 T, θ t * ∫ x, ksEntropyProduction (fun i ↦ q τ i t x)) -
      (∑ j : Fin 4, w j * ∫ t in Ioo 0 T, ∫ x,
        ((θ t * qBart j t x) * q τ j t x + (θ t * qBarx j t x) * ksFlux f τ j (fun i ↦ q τ i t x) +
          (θ t * qBar j t x) * ksSource τ j (fun i ↦ q τ i t x))) +
      (∑ j : Fin 4, w j * ∫ t in Ioo 0 T, θ t * ∫ x, qBar j t x * qBart j t x) ≤
        ∫ t in Ioo 0 T, θ t * (K * weightedRelEntropySpatial w (q τ) qBar t + g_const) := by
    intro θ hθ
    have icut {g : ℝ × AddCircle L → ℝ} (hg : Integrable g μP) :=
      integrable_cutoff_mul_slab_ks hθ hg
    have itop {v : ℝ → AddCircle L → ℝ} {g : ℝ × AddCircle L → ℝ}
        (hv : MemLp (Function.uncurry v) ⊤ μP) (hg : Integrable g μP) :=
      integrable_cutoff_top_mul_slab_ks hθ hv hg
    let mTerm (j : Fin 4) (z : ℝ × AddCircle L) : ℝ :=
      (θ z.1 * qBart j z.1 z.2) * q τ j z.1 z.2 +
        (θ z.1 * qBarx j z.1 z.2) * ksFlux f τ j (fun i ↦ q τ i z.1 z.2) +
        (θ z.1 * qBar j z.1 z.2) * ksSource τ j (fun i ↦ q τ i z.1 z.2)
    have hi_D : Integrable (fun z : ℝ × AddCircle L ↦
        θ z.1 * ksEntropyProduction (fun i ↦ q τ i z.1 z.2)) μP := icut hqτ.integrable_dissipation
    have hi_mid (j : Fin 4) : Integrable (mTerm j) μP :=
      (((itop (hqBar_bst j).memLp_top_timeDeriv (hqτ.memLinfL2 j).integrable_prod).add
        (itop (hqBar_bst j).memLp_top_spaceDeriv (hqτ.integrable_flux j))).add
        (itop (hqBar_bst j).memLp_top_val (hqτ.integrable_source j))).congr (.of_forall fun _ ↦ rfl)
    have hi_bar (j : Fin 4) : Integrable (fun z : ℝ × AddCircle L ↦
        θ z.1 * (qBar j z.1 z.2 * qBart j z.1 z.2)) μP :=
      (itop (hqBar_bst j).memLp_top_val
        ((hqBar_bst j).toIsSmoothApproxTestField.memLp_timeDeriv.integrable one_le_two)).congr
        (.of_forall fun _ ↦ by dsimp [Function.uncurry]; ring)
    have hi_mid_sum := integrable_finsetSum Finset.univ fun j _ ↦ (hi_mid j).const_mul (w j)
    have hi_bar_sum := integrable_finsetSum Finset.univ fun j _ ↦ (hi_bar j).const_mul (w j)
    have hdiff_int : Integrable (fun z : ℝ × AddCircle L ↦
        θ z.1 * ksEntropyProduction (fun i ↦ q τ i z.1 z.2) - ∑ j, w j * mTerm j z) μP :=
      (hi_D.sub hi_mid_sum).congr (.of_forall fun _ ↦ rfl)
    have heq_D : (∫ t in Ioo 0 T, θ t * ∫ x, ksEntropyProduction (fun i ↦ q τ i t x)) =
        ∫ z, θ z.1 * ksEntropyProduction (fun i ↦ q τ i z.1 z.2) ∂μP := by
      simp_rw [← integral_const_mul]; exact (integral_prod _ hi_D).symm
    have heq_mid : (∑ j : Fin 4, w j * ∫ t in Ioo 0 T, ∫ x, mTerm j (t, x)) =
        ∫ z, (∑ j : Fin 4, w j * mTerm j z) ∂μP := by
      rw [integral_finsetSum _ fun j _ ↦ (hi_mid j).const_mul (w j)]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [integral_const_mul, (integral_prod _ (hi_mid j)).symm]
    have heq_bar : (∑ j : Fin 4, w j * ∫ t in Ioo 0 T, θ t * ∫ x, qBar j t x * qBart j t x) =
        ∫ z, (∑ j : Fin 4, w j * (θ z.1 * (qBar j z.1 z.2 * qBart j z.1 z.2))) ∂μP := by
      rw [integral_finsetSum _ fun j _ ↦ (hi_bar j).const_mul (w j)]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [integral_const_mul]; congr 1
        simp_rw [← integral_const_mul]; exact (integral_prod _ (hi_bar j)).symm
    change (∫ t in Ioo 0 T, θ t * ∫ x, ksEntropyProduction (fun i ↦ q τ i t x)) -
        (∑ j : Fin 4, w j * ∫ t in Ioo 0 T, ∫ x, mTerm j (t, x)) +
        (∑ j : Fin 4, w j * ∫ t in Ioo 0 T, θ t * ∫ x, qBar j t x * qBart j t x) ≤ _
    rw [heq_D, heq_mid, heq_bar, ← integral_sub hi_D hi_mid_sum,
      ← integral_add hdiff_int hi_bar_sum]
    let f_s1 := fun z : ℝ × AddCircle L ↦
      ((θ z.1 * (deriv f (qBar 0 z.1 z.2) * qBarx 0 z.1 z.2)) * q τ 0 z.1 z.2 -
        (θ z.1 * qBarx 0 z.1 z.2) * f (q τ 0 z.1 z.2)) -
      θ z.1 * (qBar 0 z.1 z.2 * (deriv f (qBar 0 z.1 z.2) * qBarx 0 z.1 z.2))
    let f_ibp03 := fun z : ℝ × AddCircle L ↦
      -θ z.1 * (qBar 0 z.1 z.2 * qBarx 3 z.1 z.2 + qBarx 0 z.1 z.2 * qBar 3 z.1 z.2)
    let f_ibp12 := fun z : ℝ × AddCircle L ↦
      θ z.1 * (qBar 1 z.1 z.2 * qBarx 2 z.1 z.2 + qBarx 1 z.1 z.2 * qBar 2 z.1 z.2)
    let f_rem := fun z : ℝ × AddCircle L ↦ θ z.1 *
      (-(q τ 0 z.1 z.2 - qBar 0 z.1 z.2) * (q τ 2 z.1 z.2 - qBar 2 z.1 z.2) -
        (q τ 2 z.1 z.2 - qBar 2 z.1 z.2) ^ 2 - Res0 z.1 z.2 * (q τ 0 z.1 z.2 - qBar 0 z.1 z.2))
    have hdf_top : MemLp (Function.uncurry fun t x ↦ deriv f (qBar 0 t x) * qBarx 0 t x) ⊤ μP := by
      have : ENNReal.HolderTriple (⊤ : ℝ≥0∞) ⊤ ⊤ := ⟨by simp⟩
      obtain ⟨R0, _, hae0⟩ := exists_uniform_bound_evalJetPoly hu ((hP_max 0).mono (by omega))
      obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-R0) R0)
        (hf1.continuous_deriv le_rfl).continuousOn
      exact ((memLp_top_of_bound ((hf1.continuous_deriv le_rfl).comp_aestronglyMeasurable
          (hqBar_bst 0).memLp_top_val.aestronglyMeasurable) M0
          ((hae0 τ hτ).1.mono fun z hz ↦ hM0 _ (abs_le.1 hz))).mul
        (hqBar_bst 0).memLp_top_spaceDeriv).ae_eq (.of_forall fun _ ↦ rfl)
    have hi_s1a := itop hdf_top (hqτ.memLinfL2 0).integrable_prod
    have hi_s1b := itop (hqBar_bst 0).memLp_top_spaceDeriv hfq0_int
    have hi_s1c : Integrable (fun z : ℝ × AddCircle L ↦
        θ z.1 * (qBar 0 z.1 z.2 * (deriv f (qBar 0 z.1 z.2) * qBarx 0 z.1 z.2))) μP :=
      (itop hdf_top ((hqBar_bst 0).toIsSmoothApproxTestField.memLp_val.integrable one_le_two)).congr
        (.of_forall fun _ ↦ by dsimp [qBar, Function.uncurry]; ring)
    have hi_s1 : Integrable f_s1 μP := (hi_s1a.sub hi_s1b).sub hi_s1c
    have hi_ibp03 : Integrable f_ibp03 μP :=
      ((((itop (hqBar_bst 0).memLp_top_val
          ((hqBar_bst 3).toIsSmoothApproxTestField.memLp_spaceDeriv.integrable one_le_two)).add
        (itop (hqBar_bst 0).memLp_top_spaceDeriv
          ((hqBar_bst 3).toIsSmoothApproxTestField.memLp_val.integrable one_le_two))).neg).congr
        (.of_forall fun _ ↦ by dsimp [f_ibp03, qBar, qBarx, Function.uncurry]; ring))
    have hi_ibp12 : Integrable f_ibp12 μP :=
      (((itop (hqBar_bst 1).memLp_top_val
          ((hqBar_bst 2).toIsSmoothApproxTestField.memLp_spaceDeriv.integrable one_le_two)).add
        (itop (hqBar_bst 1).memLp_top_spaceDeriv
          ((hqBar_bst 2).toIsSmoothApproxTestField.memLp_val.integrable one_le_two))).congr
        (.of_forall fun _ ↦ by dsimp [f_ibp12, qBar, qBarx, Function.uncurry]; ring))
    have hpt_decomp (z : ℝ × AddCircle L) :
        (θ z.1 * ksEntropyProduction (fun i ↦ q τ i z.1 z.2) - ∑ j : Fin 4, w j * mTerm j z) +
          (∑ j : Fin 4, w j * (θ z.1 * (qBar j z.1 z.2 * qBart j z.1 z.2))) =
        (f_s1 + (f_ibp03 + f_ibp12)) z + f_rem z := by
      rcases z with ⟨t, x⟩; have hτ_ne : τ ≠ 0 := hτ_pos.ne'
      have hb1 : τ * qBart 1 t x = qBarx 2 t x - qBar 3 t x := by
        linarith [evalJetPoly_ksApproxJet_eq_one L T u τ t x]
      have hb2 : τ * qBart 2 t x = qBarx 1 t x - qBar 2 t x := by
        linarith [evalJetPoly_ksApproxJet_eq_two L T u τ t x]
      have hb3 : τ * qBart 3 t x = -qBarx 0 t x + qBar 1 t x := by
        linarith [evalJetPoly_ksApproxJet_eq_three L T u τ t x]
      have hb0 : qBart 0 t x =
          -deriv f (qBar 0 t x) * qBarx 0 t x - qBar 2 t x - qBarx 3 t x + Res0 t x := by
        dsimp [Res0]; ring
      simp only [Pi.add_apply, Fin.sum_univ_four, mTerm, w, ksWeights_zero, ksWeights_one,
        ksWeights_two, ksWeights_three, ksFlux_zero, ksFlux_one, ksFlux_two, ksFlux_three,
        ksSource_zero, ksSource_one, ksSource_two, ksSource_three, ksEntropyProduction_apply, f_s1,
        f_ibp03, f_ibp12, f_rem]
      have hFp (a b : ℝ) : τ * (θ t * a * (τ⁻¹ * b)) = θ t * a * b := by field_simp
      have hFn (a b : ℝ) : τ * (θ t * a * (-τ⁻¹ * b)) = -θ t * a * b := by field_simp
      linear_combination -(θ t * (q τ 0 t x - qBar 0 t x)) * hb0 -
        (θ t * (q τ 1 t x - qBar 1 t x)) * hb1 - (θ t * (q τ 2 t x - qBar 2 t x)) * hb2 -
        (θ t * (q τ 3 t x - qBar 3 t x)) * hb3 - hFn (qBarx 1 t x) (q τ 2 t x) -
        hFn (qBar 1 t x) (q τ 3 t x) - hFn (qBarx 2 t x) (q τ 1 t x) -
        hFn (qBar 2 t x) (q τ 2 t x) - hFp (qBarx 3 t x) (q τ 0 t x) - hFp (qBar 3 t x) (q τ 1 t x)
    have hi_rem : Integrable f_rem μP :=
      ((hdiff_int.add hi_bar_sum).congr (.of_forall hpt_decomp)).sub
        (hi_s1.add (hi_ibp03.add hi_ibp12)) |>.congr (.of_forall fun _ ↦ by dsimp; ring)
    rw [integral_congr_ae (.of_forall hpt_decomp),
      integral_add (hi_s1.add (hi_ibp03.add hi_ibp12)) hi_rem,
      show (f_s1 + (f_ibp03 + f_ibp12)) = fun a ↦ f_s1 a + (f_ibp03 + f_ibp12) a from rfl,
      integral_add hi_s1 (hi_ibp03.add hi_ibp12),
      show (f_ibp03 + f_ibp12) = fun a ↦ f_ibp03 a + f_ibp12 a from rfl,
      integral_add hi_ibp03 hi_ibp12]
    have hibp03_eq : ∫ z, f_ibp03 z ∂μP = 0 := by
      have h := (hqBar_bst 0).toIsSmoothApproxTestField.time_cutoff_space_ibp hT
        (hqBar_bst 3).toIsSmoothApproxTestField hθ
      have hi_pos : Integrable (fun z : ℝ × AddCircle L ↦
          θ z.1 * (qBar 0 z.1 z.2 * qBarx 3 z.1 z.2 + qBarx 0 z.1 z.2 * qBar 3 z.1 z.2)) μP :=
        hi_ibp03.neg.congr (.of_forall fun _ ↦ by dsimp [f_ibp03]; ring)
      rw [show f_ibp03 = fun z ↦ -(θ z.1 * (qBar 0 z.1 z.2 * qBarx 3 z.1 z.2 +
          qBarx 0 z.1 z.2 * qBar 3 z.1 z.2)) by ext; dsimp [f_ibp03]; ring,
        integral_neg, integral_prod _ hi_pos]; simp_rw [integral_const_mul]; rw [h, neg_zero]
    have hibp12_eq : ∫ z, f_ibp12 z ∂μP = 0 := by
      rw [integral_prod _ hi_ibp12]; simp_rw [f_ibp12, integral_const_mul]
      exact (hqBar_bst 1).toIsSmoothApproxTestField.time_cutoff_space_ibp hT
        (hqBar_bst 2).toIsSmoothApproxTestField hθ
    rw [hibp03_eq, hibp12_eq, add_zero, add_zero]
    have hi_q0_sq := ((hqτ.memLinfL2 0).memLp_two_prod.sub
      (hqBar_bst 0).toIsSmoothApproxTestField.memLp_val).integrable_sq
    have hi_r1 : Integrable (fun z : ℝ × AddCircle L ↦
        θ z.1 * (M_tay * B_bx * (q τ 0 z.1 z.2 - qBar 0 z.1 z.2) ^ 2)) μP :=
      (icut (hi_q0_sq.const_mul (M_tay * B_bx))).congr (.of_forall fun _ ↦ rfl)
    have hi_r2 : Integrable (fun z : ℝ × AddCircle L ↦
        θ z.1 * ((q τ 0 z.1 z.2 - qBar 0 z.1 z.2) ^ 2 + (1 / 2 : ℝ) * (C_R * τ) ^ 2)) μP :=
      (icut (hi_q0_sq.add (integrable_const ((1 / 2 : ℝ) * (C_R * τ) ^ 2)))).congr
        (.of_forall fun _ ↦ rfl)
    have hs1_le : ∫ z, f_s1 z ∂μP ≤ ∫ z, θ z.1 *
        (M_tay * B_bx * (q τ 0 z.1 z.2 - qBar 0 z.1 z.2) ^ 2) ∂μP := by
      have h := time_cutoff_relative_scalar_flux_le hT hM_tay hB_bx_nn hf1
        (hqτ.memLinfL2 0).memLp_two_prod hfq0_int (hqBar_bst 0) hbx_ae (htaylor τ hτ) hθ
      have hi_s1ab : Integrable (fun z : ℝ × AddCircle L ↦
          (θ z.1 * (deriv f (qBar 0 z.1 z.2) * qBarx 0 z.1 z.2)) * q τ 0 z.1 z.2 -
            (θ z.1 * qBarx 0 z.1 z.2) * f (q τ 0 z.1 z.2)) μP :=
        (hi_s1a.sub hi_s1b).congr (.of_forall fun _ ↦ rfl)
      rw [show f_s1 = fun z ↦
          ((θ z.1 * (deriv f (qBar 0 z.1 z.2) * qBarx 0 z.1 z.2)) * q τ 0 z.1 z.2 -
            (θ z.1 * qBarx 0 z.1 z.2) * f (q τ 0 z.1 z.2)) -
          θ z.1 * (qBar 0 z.1 z.2 * (deriv f (qBar 0 z.1 z.2) * qBarx 0 z.1 z.2)) from rfl,
        integral_sub hi_s1ab hi_s1c, integral_prod _ hi_s1ab, integral_prod _ hi_s1c,
        integral_prod _ hi_r1]
      dsimp only [qBar, qBarx] at *; simp_rw [integral_const_mul] at h ⊢; exact h
    have hrem_le : ∫ z, f_rem z ∂μP ≤ ∫ z, θ z.1 *
        ((q τ 0 z.1 z.2 - qBar 0 z.1 z.2) ^ 2 + (1 / 2 : ℝ) * (C_R * τ) ^ 2) ∂μP := by
      refine integral_mono_ae hi_rem hi_r2 (hRes0_ae.mono fun ⟨t, x⟩ hR ↦ ?_)
      dsimp only [f_rem]; refine mul_le_mul_of_nonneg_left ?_ (hθ.nonneg t)
      nlinarith [abs_le.1 hR, mul_nonneg hC_R_nn hτ_pos.le,
        sq_nonneg ((q τ 0 t x - qBar 0 t x) / 2 + (q τ 2 t x - qBar 2 t x)),
        sq_nonneg (Res0 t x + (q τ 0 t x - qBar 0 t x))]
    have hi_rel1 : Integrable (fun z : ℝ × AddCircle L ↦
        θ z.1 * (K * weightedRelEntropyDensity w (fun i ↦ q τ i z.1 z.2)
          (fun i ↦ qBar i z.1 z.2))) μP :=
      (icut ((integrable_finsetSum Finset.univ fun j _ ↦
        (((hqτ.memLinfL2 j).memLp_two_prod.sub
          (hqBar_bst j).toIsSmoothApproxTestField.memLp_val).integrable_sq).const_mul
          (w j / 2)).const_mul K)).congr
        (.of_forall fun _ ↦ by simp [weightedRelEntropyDensity_apply, qBar, Function.uncurry])
    have hi_rel2 : Integrable (fun z : ℝ × AddCircle L ↦
        θ z.1 * ((1 / 2 : ℝ) * (C_R * τ) ^ 2)) μP :=
      (icut (integrable_const ((1 / 2 : ℝ) * (C_R * τ) ^ 2))).congr (.of_forall fun _ ↦ rfl)
    have hrhs_eq : ∫ z, (θ z.1 * (K * weightedRelEntropyDensity w (fun i ↦ q τ i z.1 z.2)
          (fun i ↦ qBar i z.1 z.2)) + θ z.1 * ((1 / 2 : ℝ) * (C_R * τ) ^ 2)) ∂μP =
        ∫ t in Ioo 0 T, θ t * (K * weightedRelEntropySpatial w (q τ) qBar t + g_const) := by
      have h_int_vol : (∫ _ : AddCircle L, (1 / 2 : ℝ) * (C_R * τ) ^ 2) = g_const := by
        simp [g_const, Measure.real, AddCircle.measure_univ, ENNReal.toReal_ofReal hL_pos.le]; ring
      have hi_t1 : Integrable (fun t : ℝ ↦ θ t * (K * weightedRelEntropySpatial w (q τ) qBar t))
          (volume.restrict (Ioo 0 T)) :=
        hi_rel1.integral_prod_left.congr (.of_forall fun t ↦ by
          dsimp only; simp_rw [integral_const_mul, weightedRelEntropySpatial_def])
      have hi_t2 : Integrable (fun t : ℝ ↦ θ t * g_const) (volume.restrict (Ioo 0 T)) :=
        hi_rel2.integral_prod_left.congr (.of_forall fun t ↦ by
          dsimp only; rw [integral_const_mul, h_int_vol])
      rw [integral_add hi_rel1 hi_rel2, integral_prod _ hi_rel1, integral_prod _ hi_rel2]
      simp_rw [mul_add]; rw [integral_add hi_t1 hi_t2]
      congr 1
      · exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
          simp_rw [integral_const_mul, weightedRelEntropySpatial_def]
      · exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
          rw [integral_const_mul, h_int_vol]
    rw [← hrhs_eq]
    refine (add_le_add hs1_le hrem_le).trans ?_
    rw [← integral_add hi_r1 hi_r2]
    refine integral_mono (hi_r1.add hi_r2) (hi_rel1.add hi_rel2) fun ⟨t, x⟩ ↦ ?_
    dsimp only [Pi.add_apply]; rw [← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hθ.nonneg t)
    have hw0 : (1 / 2 : ℝ) * (q τ 0 t x - qBar 0 t x) ^ 2 ≤
        weightedRelEntropyDensity w (fun i ↦ q τ i t x) (fun i ↦ qBar i t x) := by
      simpa [w, weightedRelEntropyDensity_apply] using Finset.single_le_sum
        (f := fun i : Fin 4 ↦ (w i / 2) * (q τ i t x - qBar i t x) ^ 2)
        (fun i _ ↦ mul_nonneg (div_nonneg (hw_nn i) zero_le_two) (sq_nonneg _))
        (Finset.mem_univ (0 : Fin 4))
    dsimp only [K]; nlinarith [mul_nonneg hM_tay hB_bx_nn]
  have hgron := weightedRelEntropy_gronwall_of_bounded hT (by positivity) w hw_nn hqτ hqBar_bst
    (integrable_const g_const) (fun _ _ ↦ by positivity) hflux_diss
  rwa [show ∫ _ in Ioo 0 T, g_const = C_res * τ ^ 2 by
    simp [g_const, C_res, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hT.le]; ring]
    at hgron

/-- Core `O(τ)` convergence theorem for `IsGenKSEntropySolution` initialized at
`![u₀, ∂_x u₀, ∂_x^2 u₀, ∂_x^3 u₀]` under Taylor and local Lipschitz-derivative bounds on `f`. -/
theorem convergence_gen_ks_of_taylor_bound {L T : ℝ} [Fact (0 < L)] (hT : 0 < T) {f : ℝ → ℝ}
    (hf1 : ContDiff ℝ 1 f) {u : ℝ → AddCircle L → ℝ} {u₀ : AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T ⊤ 4 u) (hu₀ : MemPeriodicSpaceWkp L ⊤ 4 u₀)
    (hlim : IsGenKSLimitSolution L T f u₀ u) {q : ℝ → Fin 4 → ℝ → AddCircle L → ℝ}
    (hq : ∀ τ > 0, IsGenKSEntropySolution L T f τ
      ![u₀, spaceWeakDeriv 1 u₀, spaceWeakDeriv 2 u₀, spaceWeakDeriv 3 u₀] (q τ))
    {M_tay L_lip : ℝ} (hM_tay : 0 ≤ M_tay) (hL_lip : 0 ≤ L_lip)
    (htaylor : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ᵐ z : ℝ × AddCircle L
      ∂((volume.restrict (Ioo 0 T)).prod volume),
        |f (q τ 0 z.1 z.2) - f (evalJetPoly L T 4 u τ (ksApproxJet 0) z.1 z.2) -
          deriv f (evalJetPoly L T 4 u τ (ksApproxJet 0) z.1 z.2) *
            (q τ 0 z.1 z.2 - evalJetPoly L T 4 u τ (ksApproxJet 0) z.1 z.2)| ≤
        M_tay * (q τ 0 z.1 z.2 - evalJetPoly L T 4 u τ (ksApproxJet 0) z.1 z.2) ^ 2)
    (hlip : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ᵐ z : ℝ × AddCircle L
      ∂((volume.restrict (Ioo 0 T)).prod volume),
        |deriv f (evalJetPoly L T 4 u τ (ksApproxJet 0) z.1 z.2) - deriv f (u z.1 z.2)| ≤
        L_lip * |evalJetPoly L T 4 u τ (ksApproxJet 0) z.1 z.2 - u z.1 z.2|) :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun τ ↦ linfL2Norm T (fun t x ↦ u t x - q τ 0 t x) +
        ∑ j : Fin 3, Real.sqrt τ * linfL2Norm T (fun t x ↦
          weakPartial L T ⊤ 4 0 (j.val + 1) u t x - q τ ⟨j.val + 1, by omega⟩ t x)) id := by
  let qInit : Fin 4 → AddCircle L → ℝ :=
    ![u₀, spaceWeakDeriv 1 u₀, spaceWeakDeriv 2 u₀, spaceWeakDeriv 3 u₀]
  have htr := (isGenKSLimitSolution_iff.1 hlim).1
  obtain ⟨C_res, hC_res_nn, K, hK_nn, hrel⟩ := ks_relEntropy_bound hf1 hT hu hu₀ hlim
    (qInit := fun _ ↦ qInit) (fun τ hτ ↦ hq τ hτ.1) hM_tay hL_lip htaylor hlip
  choose Cj hCj_nn hCj_bd using fun j : Fin 4 ↦
    exists_tau_error_bound_evalJetPoly hT (by omega) hu hu₀ (maxOrder_ksApproxJet j)
  set C_init : ℝ := ∑ j : Fin 4, (1 / 2 : ℝ) * (Cj j) ^ 2
  set C_E : ℝ := (C_init + C_res) * Real.exp (K * T); have hC_E_nn : 0 ≤ C_E := by positivity
  set C_tot : ℝ := (∑ j : Fin 4, Cj j) + 4 * Real.sqrt (2 * C_E)
  have hC_tot_nn : 0 ≤ C_tot := add_nonneg (Finset.sum_nonneg fun j _ ↦ hCj_nn j) (by positivity)
  refine isBigO_id_nhdsWithin_Ioi_of_le ⟨C_tot, hC_tot_nn, 1, one_pos, fun τ ⟨hτ_pos, hτ1⟩ ↦ ?_⟩
  have hτ : τ ∈ Ioc (0 : ℝ) 1 := ⟨hτ_pos, hτ1.le⟩
  have hqτ := isGenKSEntropySolution_iff.1 (hq τ hτ_pos); let eji := evalJetInit L T 4 u u₀ τ
  refine ⟨add_nonneg (linfL2Norm_nonneg _ _)
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (linfL2Norm_nonneg _ _)), ?_⟩
  have hqInit_eq (j : Fin 4) : qInit j = eji (ksApproxJet j).tauZeroPart := by
    dsimp only [eji]; rw [tauZeroPart_ksApproxJet j, evalJetInit_single_zero_zero, one_smul]
    fin_cases j <;> simp [qInit]
  have hi_init (j : Fin 4) : Integrable (fun x : AddCircle L ↦
      ksWeights τ j / 2 * (qInit j x - eji (ksApproxJet j) x) ^ 2) volume :=
    ((((hqτ.memLp_init j).sub (hasInitialL2Trace_iff.1 (hasInitialL2Trace_evalJetPoly hT (by omega)
      hu hu₀ htr τ (maxOrder_ksApproxJet j))).1).integrable_sq).const_mul
      (ksWeights τ j / 2)).congr (.of_forall fun _ ↦ rfl)
  have hinit_le : weightedRelEntropyInit (ksWeights τ) qInit
      (fun j ↦ eji (ksApproxJet j)) ≤ C_init * τ ^ 2 := by
    rw [weightedRelEntropyInit_def]; simp_rw [weightedRelEntropyDensity_apply]
    rw [integral_finsetSum _ fun j _ ↦ hi_init j]; dsimp only [C_init]; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [integral_const_mul, hqInit_eq j]; have hjb := (hCj_bd j τ hτ).2
    rw [show ∫ x : AddCircle L, (eji (ksApproxJet j).tauZeroPart x - eji (ksApproxJet j) x) ^ 2 =
        ∫ x : AddCircle L, (eji (ksApproxJet j) x - eji (ksApproxJet j).tauZeroPart x) ^ 2 from
      integral_congr_ae (.of_forall fun _ ↦ by ring)]
    have hw_le : ksWeights τ j ≤ 1 := by fin_cases j <;> simp [hτ.2]
    dsimp only [eji]
    nlinarith [ksWeights_nonneg hτ_pos.le j, integral_nonneg (μ := volume) (fun x : AddCircle L ↦
      sq_nonneg (evalJetInit L T 4 u u₀ τ (ksApproxJet j) x -
        evalJetInit L T 4 u u₀ τ (ksApproxJet j).tauZeroPart x))]
  have hE_ae : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), weightedRelEntropySpatial (ksWeights τ) (q τ)
      (fun j ↦ evalJetPoly L T 4 u τ (ksApproxJet j)) t ≤ C_E * τ ^ 2 :=
    (hrel τ hτ).mono fun t ht ↦ ht.trans (by
      dsimp only [C_E]; nlinarith [hinit_le, (Real.exp_pos (K * T)).le])
  have hqBar_linf (j : Fin 4) : MemLinfL2 T (evalJetPoly L T 4 u τ (ksApproxJet j)) :=
    memLinfL2_evalJetPoly hu τ ((maxOrder_ksApproxJet j).mono (by omega))
  have hcomp (j : Fin 4) : linfL2Norm T (fun t x ↦ weakPartial L T ⊤ 4 0 j.val u t x - q τ j t x) ≤
      Cj j * τ + Real.sqrt (2 * (C_E * τ ^ 2) / ksWeights τ j) := by
    have hz_eq :
        evalJetPoly L T 4 u τ (ksApproxJet j).tauZeroPart = weakPartial L T ⊤ 4 0 j.val u := by
      rw [tauZeroPart_ksApproxJet j]; ext t x; simp
    have htri := linfL2Norm_sub_triangle
      (memLinfL2_sub (hz_eq ▸ memLinfL2_evalJetPoly hu τ
        ((maxOrder_ksApproxJet j).tauZeroPart.mono (by omega))) (hqBar_linf j))
      (memLinfL2_sub (hqBar_linf j) (hqτ.memLinfL2 j))
    have h1 : linfL2Norm T (fun t x ↦ weakPartial L T ⊤ 4 0 j.val u t x -
        evalJetPoly L T 4 u τ (ksApproxJet j) t x) ≤ Cj j * τ := by
      rw [← hz_eq, linfL2Norm_sub_comm]; exact (hCj_bd j τ hτ).1
    have h2 := (linfL2Norm_sub_le_sqrt_of_ae_weightedRelEntropy_le
      (ksWeights_nonneg hτ_pos.le) (by positivity) (fun i ↦ hqτ.memLinfL2 i) hqBar_linf hE_ae
      (ksWeights_pos hτ_pos j)).2
    rw [linfL2Norm_sub_comm] at h2; linarith
  have hsqrt_E : Real.sqrt (2 * (C_E * τ ^ 2)) = Real.sqrt (2 * C_E) * τ := by
    rw [show 2 * (C_E * τ ^ 2) = (2 * C_E) * τ ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hτ_pos.le]
  have h0_le : linfL2Norm T (fun t x ↦ u t x - q τ 0 t x) ≤ (Cj 0 + Real.sqrt (2 * C_E)) * τ := by
    have h := hcomp 0; simp only [Fin.val_zero, weakPartial_zero_zero, ksWeights_zero, div_one,
      hsqrt_E] at h; linarith
  have hsqrt_le1 : Real.sqrt τ ≤ 1 := by simpa using Real.sqrt_le_sqrt hτ.2
  have hj_le (j : Fin 3) : Real.sqrt τ * linfL2Norm T (fun t x ↦
      weakPartial L T ⊤ 4 0 (j.val + 1) u t x - q τ ⟨j.val + 1, by omega⟩ t x) ≤
      (Cj ⟨j.val + 1, by omega⟩ + Real.sqrt (2 * C_E)) * τ := by
    let idx : Fin 4 := ⟨j.val + 1, by omega⟩
    have hw_idx : ksWeights τ idx = τ := by fin_cases j <;> simp [idx]
    have hc := mul_le_mul_of_nonneg_left (hcomp idx) (Real.sqrt_nonneg τ)
    have hsq_div : Real.sqrt τ * Real.sqrt (2 * (C_E * τ ^ 2) / ksWeights τ idx) =
        Real.sqrt (2 * C_E) * τ := by
      rw [hw_idx, ← Real.sqrt_mul hτ_pos.le, mul_div_cancel₀ _ hτ_pos.ne', hsqrt_E]
    nlinarith [hCj_nn idx, mul_le_of_le_one_left (mul_nonneg (hCj_nn idx) hτ_pos.le) hsqrt_le1]
  rw [Fin.sum_univ_three]
  exact (add_le_add h0_le (add_le_add (add_le_add (hj_le 0) (hj_le 1)) (hj_le 2))).trans_eq
    (by dsimp [C_tot]; rw [Fin.sum_univ_four]; ring)

/-- Rate-`O(τ)` convergence of periodic weak entropy solutions of the hyperbolic KS system
initialized at `(u₀, ∂_x u₀, ∂_x^2 u₀, ∂_x^3 u₀)` to a smooth `W^{4,∞}` solution of the
Kuramoto-Sivashinsky equation (`f(u) = u^2 / 2`). -/
theorem convergence_kuramoto_sivashinsky {L T : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {u : ℝ → AddCircle L → ℝ} {u₀ : AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T ⊤ 4 u) (hu₀ : MemPeriodicSpaceWkp L ⊤ 4 u₀)
    (hlim : IsKSLimitSolution L T u₀ u) {q : ℝ → Fin 4 → ℝ → AddCircle L → ℝ}
    (hq : ∀ τ > 0, IsKSEntropySolution L T τ
      ![u₀, spaceWeakDeriv 1 u₀, spaceWeakDeriv 2 u₀, spaceWeakDeriv 3 u₀] (q τ)) :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun τ ↦ linfL2Norm T (fun t x ↦ u t x - q τ 0 t x) +
        ∑ j : Fin 3, Real.sqrt τ * linfL2Norm T (fun t x ↦
          weakPartial L T ⊤ 4 0 (j.val + 1) u t x - q τ ⟨j.val + 1, by omega⟩ t x)) id := by
  obtain ⟨M, hM, htay, hlip⟩ :=
    memW2InftyLoc_burgersFlux.exists_taylor_sq_and_lipschitz_deriv
      hasBoundedSecondWeakDeriv_burgersFlux
  exact convergence_gen_ks_of_taylor_bound hT contDiff_burgersFlux hu hu₀
    (isKSLimitSolution_iff.1 hlim) (fun τ hτ ↦ isKSEntropySolution_iff.1 (hq τ hτ)) hM
    (by positivity) (fun _ _ ↦ .of_forall fun _ ↦ htay _ _) (fun _ _ ↦ .of_forall fun _ ↦ hlip _ _)

/-- Rate-`O(τ)` convergence for generalized Kuramoto-Sivashinsky equations with `f ∈ W^{2,∞}_loc`
and `f'' ∈ L^∞(ℝ)`. -/
theorem convergence_gen_ks {L T : ℝ} [Fact (0 < L)] (hT : 0 < T) {f : ℝ → ℝ}
    (hf_loc : MemW2InftyLoc f) (hf_bdd : HasBoundedSecondWeakDeriv f)
    {u : ℝ → AddCircle L → ℝ} {u₀ : AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T ⊤ 4 u) (hu₀ : MemPeriodicSpaceWkp L ⊤ 4 u₀)
    (hlim : IsGenKSLimitSolution L T f u₀ u) {q : ℝ → Fin 4 → ℝ → AddCircle L → ℝ}
    (hq : ∀ τ > 0, IsGenKSEntropySolution L T f τ
      ![u₀, spaceWeakDeriv 1 u₀, spaceWeakDeriv 2 u₀, spaceWeakDeriv 3 u₀] (q τ)) :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun τ ↦ linfL2Norm T (fun t x ↦ u t x - q τ 0 t x) +
        ∑ j : Fin 3, Real.sqrt τ * linfL2Norm T (fun t x ↦
          weakPartial L T ⊤ 4 0 (j.val + 1) u t x - q τ ⟨j.val + 1, by omega⟩ t x)) id := by
  obtain ⟨M, hM, htay, hlip⟩ := hf_loc.exists_taylor_sq_and_lipschitz_deriv hf_bdd
  exact convergence_gen_ks_of_taylor_bound hT hf_loc.contDiff_one hu hu₀ hlim hq hM (by positivity)
    (fun _ _ ↦ .of_forall fun _ ↦ htay _ _) (fun _ _ ↦ .of_forall fun _ ↦ hlip _ _)

/-- Rate-`O(τ)` convergence for generalized Kuramoto-Sivashinsky equations with `f ∈ C^2(ℝ)` when
`q̄₀` and `q τ 0` lie in a fixed compact interval `[-R, R]` almost everywhere for `τ ∈ (0, 1]`. -/
theorem convergence_gen_ks_of_compact_range {L T : ℝ} [Fact (0 < L)] (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) {u : ℝ → AddCircle L → ℝ} {u₀ : AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T ⊤ 4 u) (hu₀ : MemPeriodicSpaceWkp L ⊤ 4 u₀)
    (hlim : IsGenKSLimitSolution L T f u₀ u) {q : ℝ → Fin 4 → ℝ → AddCircle L → ℝ}
    (hq : ∀ τ > 0, IsGenKSEntropySolution L T f τ
      ![u₀, spaceWeakDeriv 1 u₀, spaceWeakDeriv 2 u₀, spaceWeakDeriv 3 u₀] (q τ))
    (hrange : ∃ R > 0, ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ᵐ z : ℝ × AddCircle L
      ∂((volume.restrict (Ioo 0 T)).prod volume),
        evalJetPoly L T 4 u τ (ksApproxJet 0) z.1 z.2 ∈ Icc (-R) R ∧
          q τ 0 z.1 z.2 ∈ Icc (-R) R) :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun τ ↦ linfL2Norm T (fun t x ↦ u t x - q τ 0 t x) +
        ∑ j : Fin 3, Real.sqrt τ * linfL2Norm T (fun t x ↦
          weakPartial L T ⊤ 4 0 (j.val + 1) u t x - q τ ⟨j.val + 1, by omega⟩ t x)) id := by
  obtain ⟨R₀, hR₀, hrg⟩ := hrange
  obtain ⟨B_u, _, hB_u⟩ := exists_uniform_bound_evalJetPoly hu
    (JetPoly.maxOrder_single (d := 0) (α := 0) (β := 0) 1 (Nat.zero_le 4))
  let R : ℝ := max R₀ B_u; have hR : 0 < R := hR₀.trans_le (le_max_left _ _)
  obtain ⟨M, hM, htay_Icc⟩ := exists_taylor_sq_on_Icc_of_contDiff hf hR
  have hdf1 : ContDiff ℝ 1 (deriv f) := by
    simpa only [show (2 : WithTop ℕ∞) = 1 + 1 from rfl] using (contDiff_succ_iff_deriv.1 hf).2.2
  obtain ⟨K_lip, hK_lip⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hdf1.continuous_deriv le_rfl).continuousOn : ContinuousOn (deriv (deriv f)) (Icc (-R) R))
  refine convergence_gen_ks_of_taylor_bound hT (hf.of_le one_le_two) hu hu₀ hlim hq hM
    (le_max_right K_lip 0) (fun τ hτ ↦ (hrg τ hτ).mono fun z ⟨hbz, hqz⟩ ↦
      htay_Icc _ ⟨(neg_le_neg (le_max_left _ _)).trans hbz.1, hbz.2.trans (le_max_left _ _)⟩
        _ ⟨(neg_le_neg (le_max_left _ _)).trans hqz.1, hqz.2.trans (le_max_left _ _)⟩)
    fun τ hτ ↦ ?_
  filter_upwards [hrg τ hτ, (hB_u τ hτ).1] with z ⟨hbz, _⟩ huz
  have hu_abs : |u z.1 z.2| ≤ B_u := by simpa [JetPoly.single_def] using huz
  simpa only [Real.norm_eq_abs] using (convex_Icc (-R) R).norm_image_sub_le_of_norm_deriv_le
    (fun y _ ↦ hdf1.differentiable one_ne_zero y)
    (fun y hy ↦ (hK_lip y hy).trans (le_max_left _ _))
    (abs_le.1 (hu_abs.trans (le_max_right _ _)))
    ⟨(neg_le_neg (le_max_left _ _)).trans hbz.1, hbz.2.trans (le_max_left _ _)⟩

/-! ### Section 2: Non-constant smooth periodic witnesses and odd-order PDE discrepancy -/

private lemma periodic_iteratedDeriv {ϕ : ℝ → ℝ} {L : ℝ} (hper : Function.Periodic ϕ L) :
    ∀ k : ℕ, Function.Periodic (iteratedDeriv k ϕ) L
  | 0 => by simpa using hper
  | k + 1 => fun x ↦ by
    have ih : (fun y ↦ iteratedDeriv k ϕ (y + L)) = iteratedDeriv k ϕ :=
      funext (periodic_iteratedDeriv hper k)
    simpa [iteratedDeriv_succ, deriv_comp_add_const] using congrFun (congrArg deriv ih) x

private lemma iteratedPeriodicPartial_steady_lift {L : ℝ} {ϕ : ℝ → ℝ}
    (hper : Function.Periodic ϕ L) : ∀ (β : ℕ) (t y : ℝ),
      iteratedPeriodicPartial 0 β (fun _ : ℝ ↦ hper.lift) t (y : AddCircle L) = iteratedDeriv β ϕ y
  | 0, _, y => by rw [iteratedPeriodicPartial_zero_zero]; exact hper.lift_coe y
  | β + 1, t, y => by
    rw [iteratedPeriodicPartial_succ_right]; dsimp; rw [periodicSpaceDeriv_coe, spaceCover_def,
      show (fun x : ℝ ↦ iteratedPeriodicPartial 0 β (fun _ ↦ hper.lift) t (x : AddCircle L)) =
        iteratedDeriv β ϕ from funext (iteratedPeriodicPartial_steady_lift hper β t),
      ← iteratedDeriv_succ]

private lemma contDiff_one_iteratedDeriv {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (k : ℕ) :
    ContDiff ℝ 1 (iteratedDeriv k ψ) :=
  contDiff_one_iff_deriv.2 ⟨fun y ↦
    (hψ.differentiable_iteratedDeriv k
      (WithTop.coe_lt_coe.2 (WithTop.coe_lt_top k))).differentiableAt,
    by rw [← iteratedDeriv_succ]; exact hψ.continuous_iteratedDeriv (k + 1) (by simp)⟩

private lemma spaceWeakDeriv_periodic_lift {L : ℝ} [Fact (0 < L)] {ϕ : ℝ → ℝ}
    (hper : Function.Periodic ϕ L) (hsm : ContDiff ℝ (⊤ : ℕ∞) ϕ) :
    ∀ β : ℕ, spaceWeakDeriv β hper.lift = (periodic_iteratedDeriv hper β).lift
  | 0 => by
    ext x; induction x using QuotientAddGroup.induction_on with | H y => simp [hper.lift_coe]
  | β + 1 => by
    have hcov : (fun r : ℝ ↦ (periodic_iteratedDeriv hper β).lift (r : AddCircle L)) =
        iteratedDeriv β ϕ := funext (periodic_iteratedDeriv hper β).lift_coe
    rw [spaceWeakDeriv_succ, spaceWeakDeriv_periodic_lift hper hsm β,
      spaceWeakDeriv_eq_periodicSpaceDeriv_of_contDiff]
    · ext x; induction x using QuotientAddGroup.induction_on with
      | H y => rw [periodicSpaceDeriv_coe, (periodic_iteratedDeriv hper (β + 1)).lift_coe,
          iteratedDeriv_succ, spaceCover_def, hcov]
    · rw [spaceCover_def, hcov]; exact contDiff_one_iteratedDeriv hsm β

private lemma periodic_eq_zero_of_Icc {ψ : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hper : Function.Periodic ψ L) (h0 : ∀ y ∈ Icc 0 L, ψ y = 0) (x : ℝ) : ψ x = 0 := by
  let k : ℤ := ⌊x / L⌋
  have hk_le : (k : ℝ) * L ≤ x := (le_div_iff₀ hL).1 (Int.floor_le (x / L))
  have hk_gt : x < ((k : ℝ) + 1) * L := (div_lt_iff₀ hL).1 (Int.lt_floor_add_one (x / L))
  simpa [sub_eq_add_neg] using (hper.sub_int_mul_eq k).symm.trans
    (h0 (x - k * L) ⟨by linarith, by linarith⟩)

private lemma integral_addCircle_eq_interval {L : ℝ} [hL : Fact (0 < L)] (g : AddCircle L → ℝ) :
    ∫ x : AddCircle L, g x = ∫ y in (0 : ℝ)..L, g (y : AddCircle L) := by
  have hmp : MeasurePreserving (fun x : AddCircle L ↦ (AddCircle.equivIoc L 0 x : ℝ))
      volume (volume.restrict (Ioc 0 (0 + L))) := by
    simpa only [Function.comp_def] using (measurePreserving_subtype_coe measurableSet_Ioc).comp
      (AddCircle.measurePreserving_equivIoc L (a := 0))
  have hemb : MeasurableEmbedding (fun x : AddCircle L ↦ (AddCircle.equivIoc L 0 x : ℝ)) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ioc).comp
      (AddCircle.measurableEquivIoc L 0).measurableEmbedding
  calc ∫ x : AddCircle L, g x
      = ∫ x : AddCircle L, g ((AddCircle.equivIoc L 0 x : ℝ) : AddCircle L) :=
          integral_congr_ae (.of_forall fun x ↦
            (congrArg g ((AddCircle.measurableEquivIoc L 0).symm_apply_apply x)).symm)
    _ = ∫ y in Ioc 0 (0 + L), g (y : AddCircle L) := hmp.integral_comp hemb fun y ↦ g y
    _ = ∫ y in (0 : ℝ)..L, g (y : AddCircle L) := by
          rw [zero_add, intervalIntegral.integral_of_le hL.out.le]

/-- Existence of a period `L > 0` and a non-constant smooth periodic steady solution of the
nonlinear Kuramoto-Sivashinsky equation (`f = burgersFlux`), together with a proof that it does
not satisfy the third-order spatial odd limit PDE for any nonzero dispersion coefficient `σ₀`. -/
theorem ks_wave_not_spatial_odd_limit {T : ℝ} (hT : 0 < T) :
    ∃ (L : ℝ) (hL : 0 < L), have : Fact (0 < L) := ⟨hL⟩
      ∃ (u₀ : AddCircle L → ℝ) (u : ℝ → AddCircle L → ℝ),
        MemPeriodicWkp L T ⊤ 4 u ∧ MemPeriodicSpaceWkp L ⊤ 4 u₀ ∧
        Continuous u₀ ∧ (∃ x : AddCircle L, u₀ x ≠ u₀ 0) ∧ IsKSLimitSolution L T u₀ u ∧
        ∀ σ₀ : ℝ, σ₀ ≠ 0 →
          ¬ (∀ᵐ z : ℝ × AddCircle L ∂((volume.restrict (Ioo 0 T)).prod volume),
            weakPartial L T ⊤ 3 1 0 u z.1 z.2 +
              deriv burgersFlux (u z.1 z.2) * weakPartial L T ⊤ 3 0 1 u z.1 z.2 +
              σ₀ * weakPartial L T ⊤ 3 0 3 u z.1 z.2 = 0) := by
  obtain ⟨L, hL_pos, ϕ, hϕ_per, hϕ_smooth, hode, ⟨x₀, hx₀⟩, hL2_pos⟩ :=
    WaveWitnesses.exists_steady_ks_wave
  have : Fact (0 < L) := ⟨hL_pos⟩
  let u₀ : AddCircle L → ℝ := hϕ_per.lift; let u : ℝ → AddCircle L → ℝ := fun _ x ↦ u₀ x
  have hu_cov : ContDiff ℝ (⊤ : ℕ∞) (spacetimeCover u) := by
    rw [show spacetimeCover u = fun z : WithLp 2 (ℝ × ℝ) ↦ ϕ (WithLp.ofLp z).2 by
      ext z; simp [spacetimeCover_apply, u, u₀, hϕ_per.lift_coe]]
    exact hϕ_smooth.comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).contDiff)
  have hu_wkp : MemPeriodicWkp L T ⊤ 4 u := memPeriodicWkp_of_contDiff hu_cov (by simp)
  have hu₀_wkp : MemPeriodicSpaceWkp L ⊤ 4 u₀ :=
    memPeriodicSpaceWkp_zero_of_contDiff hu_cov (by simp)
  have ht0 (t y : ℝ) : iteratedPeriodicPartial 1 0 u t (y : AddCircle L) = 0 := by
    rw [iteratedPeriodicPartial_succ_left hu_cov (by simp), iteratedPeriodicPartial_zero_zero,
      periodicTimeDeriv_apply]; exact deriv_const t _
  have hks : IsKSLimitSolution L T u₀ u := by
    rw [isKSLimitSolution_iff]
    refine isGenKSLimitSolution_of_classical hu_cov (by simp) (fun _ ↦ rfl) fun t _ x ↦ ?_
    induction x using QuotientAddGroup.induction_on with
    | H y =>
      rw [ht0 t y, zero_add, deriv_burgersFlux, show u t (y : AddCircle L) = ϕ y from
        hϕ_per.lift_coe y, iteratedPeriodicPartial_steady_lift hϕ_per 1 t y,
        iteratedPeriodicPartial_steady_lift hϕ_per 2 t y,
        iteratedPeriodicPartial_steady_lift hϕ_per 4 t y, iteratedDeriv_one]; exact hode y
  have hu₀_cont : Continuous u₀ := by
    rw [continuous_coinduced_dom]
    convert hϕ_smooth.continuous
    ext y
    exact (hϕ_per.lift_coe y).symm
  refine ⟨L, hL_pos, u₀, u, hu_wkp, hu₀_wkp, hu₀_cont, ⟨(x₀ : AddCircle L), by
    dsimp only [u₀]; rw [← QuotientAddGroup.mk_zero, hϕ_per.lift_coe, hϕ_per.lift_coe]; exact hx₀⟩,
    hks, fun σ₀ hσ₀ hodd_ae ↦ ?_⟩
  rw [weakPartial_eq_iteratedPeriodicPartial_of_contDiff (p := ⊤) hu_cov (by simp) (by omega),
      weakPartial_eq_iteratedPeriodicPartial_of_contDiff (p := ⊤) hu_cov (by simp) (by omega),
      weakPartial_eq_iteratedPeriodicPartial_of_contDiff (p := ⊤) hu_cov (by simp) (by omega)]
    at hodd_ae
  let g : AddCircle L → ℝ := fun x ↦
    u₀ x * iteratedPeriodicPartial 0 1 u 0 x + σ₀ * iteratedPeriodicPartial 0 3 u 0 x
  have hg_coe (y : ℝ) : g (y : AddCircle L) = ϕ y * deriv ϕ y + σ₀ * iteratedDeriv 3 ϕ y := by
    dsimp only [g, u, u₀]; rw [hϕ_per.lift_coe, iteratedPeriodicPartial_steady_lift hϕ_per 1 0 y,
      iteratedPeriodicPartial_steady_lift hϕ_per 3 0 y, iteratedDeriv_one]
  have hsq_ae : ∀ᵐ z : ℝ × AddCircle L ∂((volume.restrict (Ioo 0 T)).prod volume),
      (1 : ℝ) * (g z.2) ^ 2 = 0 := by
    filter_upwards [hodd_ae] with ⟨t, x⟩ hz
    induction x using QuotientAddGroup.induction_on with
    | H y =>
      rw [ht0 t y, zero_add, deriv_burgersFlux, show u t (y : AddCircle L) = ϕ y from
        hϕ_per.lift_coe y, iteratedPeriodicPartial_steady_lift hϕ_per 1 t y,
        iteratedPeriodicPartial_steady_lift hϕ_per 3 t y, iteratedDeriv_one] at hz
      rw [one_mul, hg_coe y, hz, sq, mul_zero]
  have hint_prod := integral_prod_mul (μ := volume.restrict (Ioo 0 T)) (ν := volume)
    (fun _ : ℝ ↦ (1 : ℝ)) (fun x : AddCircle L ↦ (g x) ^ 2)
  rw [integral_congr_ae hsq_ae, integral_zero, show ∫ _ in Ioo 0 T, (1 : ℝ) = T by
    simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hT.le],
    integral_addCircle_eq_interval] at hint_prod
  simp_rw [hg_coe] at hint_prod
  have hint_g0 : ∫ y in (0 : ℝ)..L, (ϕ y * deriv ϕ y + σ₀ * iteratedDeriv 3 ϕ y) ^ 2 = 0 :=
    (mul_eq_zero.1 hint_prod.symm).resolve_left hT.ne'
  have hg_cont : Continuous (fun y : ℝ ↦ ϕ y * deriv ϕ y + σ₀ * iteratedDeriv 3 ϕ y) :=
    (hϕ_smooth.continuous.mul (hϕ_smooth.continuous_deriv (by simp))).add
      (continuous_const.mul (hϕ_smooth.continuous_iteratedDeriv 3 (by simp)))
  have hg_zero (y : ℝ) (hy : y ∈ Icc 0 L) : ϕ y * deriv ϕ y + σ₀ * iteratedDeriv 3 ϕ y = 0 := by
    by_contra hne; exact absurd hint_g0 (intervalIntegral.integral_pos hL_pos
      (hg_cont.pow 2).continuousOn (fun _ _ ↦ sq_nonneg _) ⟨y, hy, sq_pos_iff.2 hne⟩).ne'
  have hd_i (k : ℕ) (y : ℝ) : HasDerivAt (iteratedDeriv k ϕ) (iteratedDeriv (k + 1) ϕ y) y := by
    rw [iteratedDeriv_succ]; exact (hϕ_smooth.differentiable_iteratedDeriv k
      (WithTop.coe_lt_coe.2 (WithTop.coe_lt_top k))).differentiableAt.hasDerivAt
  have hP_ftc : ∫ y in (0 : ℝ)..L,
      (iteratedDeriv 2 ϕ y * iteratedDeriv 3 ϕ y +
        iteratedDeriv 4 ϕ y * iteratedDeriv 3 ϕ y) = 0 := by
    let P : ℝ → ℝ := fun y ↦ (1 / 2 : ℝ) * (iteratedDeriv 2 ϕ y) ^ 2 +
      (1 / 2 : ℝ) * (iteratedDeriv 3 ϕ y) ^ 2
    have hP_d (y : ℝ) : HasDerivAt P
        (iteratedDeriv 2 ϕ y * iteratedDeriv 3 ϕ y + iteratedDeriv 4 ϕ y * iteratedDeriv 3 ϕ y) y :=
      ((((hd_i 2 y).pow 2).const_mul (1 / 2 : ℝ)).add (((hd_i 3 y).pow 2).const_mul (1 / 2 : ℝ))
        |>.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv (by dsimp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hP_d y)
      ((((hϕ_smooth.continuous_iteratedDeriv 2 (by simp)).mul
        (hϕ_smooth.continuous_iteratedDeriv 3 (by simp))).add
        ((hϕ_smooth.continuous_iteratedDeriv 4 (by simp)).mul
          (hϕ_smooth.continuous_iteratedDeriv 3 (by simp)))).intervalIntegrable 0 L)]
    have h2L := periodic_iteratedDeriv hϕ_per 2 0; have h3L := periodic_iteratedDeriv hϕ_per 3 0
    simp only [zero_add] at h2L h3L; simp [P, h2L, h3L]
  have hd3_int : σ₀ * ∫ y in (0 : ℝ)..L, (iteratedDeriv 3 ϕ y) ^ 2 = 0 := by
    rw [← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.integral_congr fun y hy ↦ ?_).trans hP_ftc
    rw [uIcc_of_le hL_pos.le] at hy
    have hrel : σ₀ * iteratedDeriv 3 ϕ y = iteratedDeriv 2 ϕ y + iteratedDeriv 4 ϕ y := by
      linarith [hg_zero y hy, hode y]
    rw [show σ₀ * (iteratedDeriv 3 ϕ y) ^ 2 = (σ₀ * iteratedDeriv 3 ϕ y) * iteratedDeriv 3 ϕ y
      by ring, hrel]; ring
  have hd3_all : ∀ y : ℝ, iteratedDeriv 3 ϕ y = 0 :=
    periodic_eq_zero_of_Icc hL_pos (periodic_iteratedDeriv hϕ_per 3) fun y hy ↦ by
      by_contra hne; exact absurd ((mul_eq_zero.1 hd3_int).resolve_left hσ₀)
        (intervalIntegral.integral_pos hL_pos
          ((hϕ_smooth.continuous_iteratedDeriv 3 (by simp)).pow 2).continuousOn
          (fun _ _ ↦ sq_nonneg _) ⟨y, hy, sq_pos_iff.2 hne⟩).ne'
  have hd4_all (y : ℝ) : iteratedDeriv 4 ϕ y = 0 := by
    rw [iteratedDeriv_succ, funext hd3_all, deriv_const]
  have hd2_all : ∀ y : ℝ, iteratedDeriv 2 ϕ y = 0 :=
    periodic_eq_zero_of_Icc hL_pos (periodic_iteratedDeriv hϕ_per 2) fun y hy ↦ by
      have h03 : σ₀ * iteratedDeriv 3 ϕ y = 0 := by rw [hd3_all y, mul_zero]
      linarith [hg_zero y hy, hode y, h03, hd4_all y]
  have hdiff1 : Differentiable ℝ (deriv ϕ) := by
    simpa only [iteratedDeriv_one] using
      hϕ_smooth.differentiable_iteratedDeriv 1 (WithTop.coe_lt_coe.2 (WithTop.coe_lt_top 1))
  have hd1_const (y : ℝ) : deriv ϕ y = deriv ϕ 0 := is_const_of_deriv_eq_zero hdiff1
    (fun x ↦ by simpa [iteratedDeriv_succ, iteratedDeriv_one] using hd2_all x) y 0
  have hint_d1 : ∫ y in (0 : ℝ)..L, deriv ϕ y = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ ↦ (hϕ_smooth.differentiable (by simp) y).hasDerivAt)
      ((hϕ_smooth.continuous_deriv (by simp)).intervalIntegrable 0 L)]
    have h0L := hϕ_per 0; simp only [zero_add] at h0L; linarith
  have hd1_zero : deriv ϕ 0 = 0 := by
    rw [intervalIntegral.integral_congr (fun y _ ↦ hd1_const y),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_d1
    exact (mul_eq_zero.1 hint_d1).resolve_left hL_pos.ne'
  exact hL2_pos.ne' (by simp [hd1_const, hd1_zero])

/-- Non-constant smooth periodic steady solution witness for the nonlinear Kuramoto-Sivashinsky
equation (`f = burgersFlux`). -/
theorem exists_nonconst_steady_ks_limit_solution {T : ℝ} (hT : 0 < T) :
    ∃ (L : ℝ) (hL : 0 < L), have : Fact (0 < L) := ⟨hL⟩
      ∃ (u₀ : AddCircle L → ℝ) (u : ℝ → AddCircle L → ℝ),
        MemPeriodicWkp L T ⊤ 4 u ∧ MemPeriodicSpaceWkp L ⊤ 4 u₀ ∧
        Continuous u₀ ∧ (∃ x : AddCircle L, u₀ x ≠ u₀ 0) ∧ IsKSLimitSolution L T u₀ u := by
  obtain ⟨L, hL, u₀, u, hu, hu₀, hcont, hnc, hks, _⟩ := ks_wave_not_spatial_odd_limit hT
  exact ⟨L, hL, u₀, u, hu, hu₀, hcont, hnc, hks⟩

/-- Non-constant smooth `2π`-periodic witness satisfying all hypotheses and the `O(τ)` convergence
conclusion of `convergence_gen_ks` (`f = 0`, `u(t, x) = sin x`). -/
theorem exists_nonconst_gen_ks_convergence_witness {T : ℝ} (hT : 0 < T) :
    have : Fact (0 < 2 * Real.pi) := ⟨mul_pos zero_lt_two Real.pi_pos⟩
    ∃ (u₀ : AddCircle (2 * Real.pi) → ℝ) (u : ℝ → AddCircle (2 * Real.pi) → ℝ)
      (q : ℝ → Fin 4 → ℝ → AddCircle (2 * Real.pi) → ℝ),
      MemPeriodicWkp (2 * Real.pi) T ⊤ 4 u ∧ MemPeriodicSpaceWkp (2 * Real.pi) ⊤ 4 u₀ ∧
      Continuous u₀ ∧ (∃ x : AddCircle (2 * Real.pi), u₀ x ≠ u₀ 0) ∧
      IsGenKSLimitSolution (2 * Real.pi) T 0 u₀ u ∧
      (∀ τ > 0, IsGenKSEntropySolution (2 * Real.pi) T 0 τ
        ![u₀, spaceWeakDeriv 1 u₀, spaceWeakDeriv 2 u₀, spaceWeakDeriv 3 u₀] (q τ)) ∧
      Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (fun τ ↦ linfL2Norm T (fun t x ↦ u t x - q τ 0 t x) +
          ∑ j : Fin 3, Real.sqrt τ * linfL2Norm T (fun t x ↦
            weakPartial (2 * Real.pi) T ⊤ 4 0 (j.val + 1) u t x -
              q τ ⟨j.val + 1, by omega⟩ t x)) id := by
  have : Fact (0 < 2 * Real.pi) := ⟨mul_pos zero_lt_two Real.pi_pos⟩
  let hper : Function.Periodic Real.sin (2 * Real.pi) := Real.sin_periodic
  let u₀ : AddCircle (2 * Real.pi) → ℝ := hper.lift
  let u : ℝ → AddCircle (2 * Real.pi) → ℝ := fun _ x ↦ u₀ x
  let qBase : Fin 4 → ℝ → AddCircle (2 * Real.pi) → ℝ :=
    fun j _ x ↦ (periodic_iteratedDeriv hper j.val).lift x
  let q : ℝ → Fin 4 → ℝ → AddCircle (2 * Real.pi) → ℝ := fun _ ↦ qBase
  have hu_cov : ContDiff ℝ (⊤ : ℕ∞) (spacetimeCover u) := by
    rw [show spacetimeCover u = fun z : WithLp 2 (ℝ × ℝ) ↦ Real.sin (WithLp.ofLp z).2 by
      ext z; simp [spacetimeCover_apply, u, u₀, hper.lift_coe]]
    exact Real.contDiff_sin.comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).contDiff)
  have hu_wkp : MemPeriodicWkp (2 * Real.pi) T ⊤ 4 u := memPeriodicWkp_of_contDiff hu_cov (by simp)
  have hu₀_wkp : MemPeriodicSpaceWkp (2 * Real.pi) ⊤ 4 u₀ :=
    memPeriodicSpaceWkp_zero_of_contDiff hu_cov (by simp)
  have hu₀_cont : Continuous u₀ := by
    rw [continuous_coinduced_dom]
    convert Real.continuous_sin
    ext y
    exact (hper.lift_coe y).symm
  have hnc : ∃ x : AddCircle (2 * Real.pi), u₀ x ≠ u₀ 0 :=
    ⟨((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)), by
      dsimp only [u₀]; rw [← QuotientAddGroup.mk_zero, hper.lift_coe, hper.lift_coe]; simp⟩
  have hsin2 (y : ℝ) : iteratedDeriv 2 Real.sin y = -Real.sin y := by simp [iteratedDeriv_succ]
  have hsin4 (y : ℝ) : iteratedDeriv 4 Real.sin y = Real.sin y := by simp [iteratedDeriv_succ]
  have hlim : IsGenKSLimitSolution (2 * Real.pi) T 0 u₀ u := by
    refine isGenKSLimitSolution_of_classical hu_cov (by simp) (fun _ ↦ rfl) fun t _ x ↦ ?_
    induction x using QuotientAddGroup.induction_on with
    | H y =>
      have ht0 : iteratedPeriodicPartial 1 0 u t (y : AddCircle (2 * Real.pi)) = 0 := by
        rw [iteratedPeriodicPartial_succ_left hu_cov (by simp), iteratedPeriodicPartial_zero_zero,
          periodicTimeDeriv_apply]; exact deriv_const t _
      rw [ht0, show (0 : ℝ → ℝ) = fun _ ↦ 0 from rfl, deriv_const, zero_mul, zero_add, zero_add,
        iteratedPeriodicPartial_steady_lift hper 2 t y,
        iteratedPeriodicPartial_steady_lift hper 4 t y, hsin2 y, hsin4 y]; ring
  have hq_ent : ∀ τ > 0, IsGenKSEntropySolution (2 * Real.pi) T 0 τ
      ![u₀, spaceWeakDeriv 1 u₀, spaceWeakDeriv 2 u₀, spaceWeakDeriv 3 u₀] (q τ) := by
    intro τ hτ
    refine isGenKSEntropySolution_of_classical hT hτ.ne' contDiff_const (fun j ↦ ?_)
      (fun j x ↦ by
        fin_cases j <;> simp [q, qBase, u₀, spaceWeakDeriv_periodic_lift hper Real.contDiff_sin])
      fun j t _ x ↦ ?_
    · rw [show (fun z : ℝ × ℝ ↦ q τ j z.1 z.2) = fun z : ℝ × ℝ ↦ iteratedDeriv j.val Real.sin z.2
        from funext fun ⟨_, y⟩ ↦ (periodic_iteratedDeriv hper j.val).lift_coe y]
      exact (contDiff_one_iteratedDeriv Real.contDiff_sin j.val).comp contDiff_snd
    · rw [show deriv (fun s : ℝ ↦ q τ j s (x : AddCircle (2 * Real.pi))) t = 0 from
        deriv_const _ _, zero_add]
      have hd_sin (k : ℕ) (c : ℝ) : deriv (fun y : ℝ ↦ c * (periodic_iteratedDeriv hper k).lift
          (y : AddCircle (2 * Real.pi))) x = c * iteratedDeriv (k + 1) Real.sin x := by
        rw [show (fun y : ℝ ↦
              c * (periodic_iteratedDeriv hper k).lift (y : AddCircle (2 * Real.pi))) =
            fun y ↦ c * iteratedDeriv k Real.sin y from
          funext fun y ↦ by rw [(periodic_iteratedDeriv hper k).lift_coe], iteratedDeriv_succ]
        exact (((Real.contDiff_sin.differentiable_iteratedDeriv k
          (WithTop.coe_lt_coe.2 (WithTop.coe_lt_top k))).differentiableAt.hasDerivAt.const_mul c)
          |>.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).deriv
      fin_cases j
      · have h := hd_sin 3 1
        simp [ksFlux_zero, ksSource_zero, q, qBase, hsin2 x, hsin4 x] at h ⊢
      · have h := hd_sin 2 (-τ⁻¹); simp [ksFlux_one, ksSource_one, q, qBase] at h ⊢
      · have h := hd_sin 1 (-τ⁻¹); simp [ksFlux_two, ksSource_two, q, qBase] at h ⊢
      · have h := hd_sin 0 τ⁻¹; simp [ksFlux_three, ksSource_three, q, qBase] at h ⊢
  have hf0_loc : MemW2InftyLoc (0 : ℝ → ℝ) :=
    memW2InftyLoc_of_contDiff (contDiff_const : ContDiff ℝ 2 (0 : ℝ → ℝ))
  have hf0_bdd : HasBoundedSecondWeakDeriv (0 : ℝ → ℝ) := by
    refine hasBoundedSecondWeakDeriv_iff.2 ⟨fun _ ↦ 0, ?_, MemLp.zero⟩
    rw [show deriv (0 : ℝ → ℝ) = fun _ ↦ 0 by ext; exact deriv_const _ 0]
    exact TauCeti.hasWeakLineDerivOn_zero
  exact ⟨u₀, u, q, hu_wkp, hu₀_wkp, hu₀_cont, hnc, hlim, hq_ent,
    convergence_gen_ks hT hf0_loc hf0_bdd hu_wkp hu₀_wkp hlim hq_ent⟩

end Papers.arxiv_2508_04112
