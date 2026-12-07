module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Leonte, Aamal Hussain, Raphael Huser,
   Francesco Belardinelli, Dario Paccagnan, "Convergence and Connectivity: Dynamics of
   Multi-Agent Q-Learning in Random Networks", arXiv:2503.10186 (v2),
   https://arxiv.org/abs/2503.10186. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Matrix Bernstein Concentration Tail and Quantile Inequalities

This module formalizes the $2N$-prefactor matrix Bernstein tail and quantile concentration
inequalities for sums of independent centered bounded symmetric real matrices.

## Main declarations

- **Matrix Bernstein tail and quantile bounds**:
  `Papers.arxiv_2503_10186.matrix_bernstein_norm`,
  `Papers.arxiv_2503_10186.matrix_bernstein_norm_le`,
  `Papers.arxiv_2503_10186.matrixBernsteinThreshold`,
  `Papers.arxiv_2503_10186.matrixBernsteinThreshold_def`,
  `Papers.arxiv_2503_10186.matrixBernsteinThreshold_mono_vSq`,
  `Papers.arxiv_2503_10186.matrix_bernstein_quantile`,
  `Papers.arxiv_2503_10186.matrix_bernstein_quantile_le`.

## Source correspondence

- `tex_files/appendix.tex`:
  - `\label{lemma:bernstein}`: `matrix_bernstein_norm`, `matrix_bernstein_norm_le`.
  - `\label{corollary_bern}`: `matrixBernsteinThreshold`, `matrixBernsteinThreshold_def`,
    `matrixBernsteinThreshold_mono_vSq`, `matrix_bernstein_quantile`,
    `matrix_bernstein_quantile_le`.

## Formalization notes

None.
-/

@[expose] public section

open Finset MeasureTheory NormedSpace ProbabilityTheory Set
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2503_10186

/-! ### 1. Matrix Bernstein Tail Inequality -/

section MatrixBernsteinTail

private lemma isSymm_finsetSum {d ι : Type*} {s : Finset ι} {f : ι → Matrix d d ℝ}
    (hf : ∀ i ∈ s, (f i).IsSymm) : (∑ i ∈ s, f i).IsSymm := by
  classical
  induction s using Finset.induction with
  | empty => simp [Matrix.IsSymm]
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isSymm_sum_ae {d ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : ι → Ω → Matrix d d ℝ} (s : Finset ι) (hZs : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) :
    ∀ᵐ ω ∂μ, (∑ i ∈ s, Z i ω).IsSymm := by
  filter_upwards [(ae_ball_iff s.countable_toSet).mpr hZs] with ω hω
  exact isSymm_finsetSum hω

private lemma aemeasurable_finsetSum {d ι Ω : Type*} [Finite d] [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : ι → Ω → Matrix d d ℝ} (hZm : ∀ i, AEMeasurable (Z i) μ) (s : Finset ι) :
    AEMeasurable (fun ω ↦ ∑ i ∈ s, Z i ω) μ := by
  classical
  let _ : Fintype d := Fintype.ofFinite d
  induction s using Finset.induction with
  | empty => exact aemeasurable_const
  | @insert a s' ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hZm a).add ih

private lemma norm_sum_le_ae {d ι Ω : Type*} [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : ι → Ω → Matrix d d ℝ} {b : ℝ} (s : Finset ι)
    (hZb : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b) : ∀ᵐ ω ∂μ, ‖∑ i ∈ s, Z i ω‖ ≤ (s.card : ℝ) * b := by
  classical
  filter_upwards [(ae_ball_iff s.countable_toSet).mpr hZb] with ω hω
  exact (norm_sum_le s fun i ↦ Z i ω).trans ((Finset.sum_le_sum fun i hi ↦ hω i hi).trans (by simp))

private lemma integrable_sq_of_bdd {d Ω : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {Z : Ω → Matrix d d ℝ} {L : ℝ}
    (hZm : AEMeasurable Z μ) (hZb : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ L) :
    Integrable (fun ω ↦ (Z ω) ^ 2) μ :=
  Integrable.of_bound (hZm.pow_const 2).aestronglyMeasurable (L ^ 2) (by
    filter_upwards [hZb] with ω hω
    exact (norm_pow_le' _ (by omega)).trans (pow_le_pow_left₀ (norm_nonneg _) hω 2))

private lemma cfc_real_exp_eq_exp_local {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} (hA : A.IsHermitian) :
    cfc Real.exp A = NormedSpace.exp A := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  exact CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint

private lemma trace_exp_smul_eq_sum {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} (hA : A.IsHermitian) (θ : ℝ) :
    (NormedSpace.exp (θ • A)).trace = ∑ i : d, Real.exp (θ * hA.eigenvalues i) := by
  have hθA : (θ • A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.eq]
  rw [← cfc_real_exp_eq_exp_local hθA,
    ← cfc_comp_smul θ Real.exp A Real.continuous_exp.continuousOn hA.isSelfAdjoint, hA.trace_cfc]
  rfl

private lemma exp_mul_le_trace_exp_smul {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {A : Matrix d d ℝ} (hA : A.IsSymm) {θ t : ℝ} (hθ : 0 ≤ θ) (hlam : t ≤ A.lambdaMax) :
    Real.exp (θ * t) ≤ (NormedSpace.exp (θ • A)).trace := by
  have hH := Matrix.isHermitian_iff_isSymm.mpr hA
  obtain ⟨i₀, hi₀⟩ := hH.exists_eigenvalues_eq_lambdaMax
  rw [trace_exp_smul_eq_sum hH θ]
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hi₀ ▸ hlam) hθ)).trans
    (Finset.single_le_sum (f := fun i ↦ Real.exp (θ * hH.eigenvalues i))
      (fun i _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i₀))

private lemma trace_exp_smul_le_card_mul_exp {d : Type*} [Fintype d] [DecidableEq d]
    {V : Matrix d d ℝ} (hV : V.PosSemidef) {g : ℝ} (hg : 0 ≤ g) :
    (NormedSpace.exp (g • V)).trace ≤ (Fintype.card d : ℝ) * Real.exp (g * ‖V‖) := by
  rw [trace_exp_smul_eq_sum hV.isHermitian g]
  refine (Finset.sum_le_sum (g := fun _ ↦ Real.exp (g * ‖V‖)) fun i _ ↦ ?_).trans_eq ?_
  · have heig : hV.isHermitian.eigenvalues i ≤ ‖V‖ := by
      rw [← hV.lambdaMax_eq_norm]
      exact hV.isHermitian.le_lambdaMax_eigenvalues i
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left heig hg)
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma integrable_trace_exp_smul {d Ω : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Ω → Matrix d d ℝ} (hSm : AEMeasurable S μ) (hSs : ∀ᵐ ω ∂μ, (S ω).IsSymm)
    {r : ℝ} (hSb : ∀ᵐ ω ∂μ, ‖S ω‖ ≤ r) {θ : ℝ} (hθ : 0 ≤ θ) :
    Integrable (fun ω ↦ (NormedSpace.exp (θ • S ω)).trace) μ := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix d d ℝ) := .restrictScalars ℚ ℝ (Matrix d d ℝ)
  have htr : Continuous (Matrix.trace : Matrix d d ℝ → ℝ) := by
    change Continuous fun M : Matrix d d ℝ ↦ ∑ i : d, M i i
    fun_prop
  have hc : Continuous fun M : Matrix d d ℝ ↦ (NormedSpace.exp (θ • M)).trace :=
    htr.comp (NormedSpace.exp_continuous.comp (continuous_const_smul θ))
  refine Integrable.of_bound (hc.measurable.comp_aemeasurable hSm).aestronglyMeasurable
    ((Fintype.card d : ℝ) * Real.exp (θ * r)) ?_
  filter_upwards [hSs, hSb] with ω hs hb
  refine (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have hH := Matrix.isHermitian_iff_isSymm.mpr (hs.smul θ)
  rw [← cfc_real_exp_eq_exp_local hH]
  refine norm_cfc_le (Real.exp_nonneg _) fun x hx ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg x)]
  rw [hH.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
  have hi : |hH.eigenvalues i| ≤ ‖θ • S ω‖ := by
    rw [hH.l2_opNorm_eq_norm_eigenvalues]
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm hH.eigenvalues i
  exact hi.trans ((by simpa only [norm_smul, Real.norm_of_nonneg hθ] using
    mul_le_mul_of_nonneg_left hb hθ))

private lemma posSemidef_integral_sq {d Ω : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : Ω → Matrix d d ℝ} {L : ℝ}
    (hZ_meas : AEMeasurable Z μ) (hZ_symm : ∀ᵐ ω ∂μ, (Z ω).IsSymm)
    (hZ_bdd : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ L) :
    (∫ ω, (Z ω) ^ 2 ∂μ).PosSemidef := by
  have hsq_int := integrable_sq_of_bdd hZ_meas hZ_bdd
  let trCLM : Matrix d d ℝ →L[ℝ] Matrix d d ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M.transpose, map_add' := Matrix.transpose_add,
      map_smul' := Matrix.transpose_smul }
  have hsymm : (∫ ω, (Z ω) ^ 2 ∂μ).IsSymm := by
    change trCLM (∫ ω, (Z ω) ^ 2 ∂μ) = ∫ ω, (Z ω) ^ 2 ∂μ
    rw [← trCLM.integral_comp_comm hsq_int]
    refine integral_congr_ae ?_
    filter_upwards [hZ_symm] with ω hω
    change ((Z ω) ^ 2).transpose = (Z ω) ^ 2
    rw [sq, Matrix.transpose_mul, hω.eq]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun v ↦ ?_
  let qCLM : Matrix d d ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ star v ⬝ᵥ M.mulVec v
      map_add' := fun M N ↦ by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
  change 0 ≤ qCLM (∫ ω, (Z ω) ^ 2 ∂μ)
  rw [← qCLM.integral_comp_comm hsq_int]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hZ_symm] with ω hω
  change 0 ≤ star v ⬝ᵥ ((Z ω) ^ 2).mulVec v
  have hsq_eq : (Z ω) ^ 2 = (Z ω).conjTranspose * (Z ω) := by
    rw [sq, Matrix.conjTranspose_eq_transpose_of_trivial, hω.eq]
  rw [hsq_eq]
  exact (Matrix.posSemidef_conjTranspose_mul_self (Z ω)).re_dotProduct_nonneg v

private lemma posSemidef_sum_integral_sq {d ι Ω : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y : ι → Ω → Matrix d d ℝ} {s : Finset ι} {L : ℝ}
    (hY_meas : ∀ k, AEMeasurable (Y k) μ)
    (hY_symm : ∀ k ∈ s, ∀ᵐ ω ∂μ, (Y k ω).IsSymm)
    (hY_bdd : ∀ k ∈ s, ∀ᵐ ω ∂μ, ‖Y k ω‖ ≤ L) :
    (∑ k ∈ s, ∫ ω, (Y k ω) ^ 2 ∂μ).PosSemidef := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha]
    exact (posSemidef_integral_sq (hY_meas a)
      (hY_symm a (Finset.mem_insert_self a s')) (hY_bdd a (Finset.mem_insert_self a s'))).add
      (ih (fun k hk ↦ hY_symm k (Finset.mem_insert_of_mem hk))
        (fun k hk ↦ hY_bdd k (Finset.mem_insert_of_mem hk)))

private lemma matrix_bernstein_lambdaMax {d ι Ω : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ι → Ω → Matrix d d ℝ} (hY_ind : ProbabilityTheory.iIndepFun Y μ)
    (hY_meas : ∀ k, AEMeasurable (Y k) μ) {s : Finset ι} {L : ℝ} (hL : 0 ≤ L)
    (hY_symm : ∀ k ∈ s, ∀ᵐ ω ∂μ, (Y k ω).IsSymm)
    (hY_mean : ∀ k ∈ s, ∫ ω, Y k ω ∂μ = 0)
    (hY_bdd : ∀ k ∈ s, ∀ᵐ ω ∂μ, ‖Y k ω‖ ≤ L)
    {V : Matrix d d ℝ} (hV_le : ∑ k ∈ s, ∫ ω, (Y k ω) ^ 2 ∂μ ≤ V)
    {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ (∑ k ∈ s, Y k ω).lambdaMax} ≤
      (Fintype.card d : ℝ) * Real.exp (-(t ^ 2 / 2) / (‖V‖ + L * t / 3)) := by
  by_cases hd : Nonempty d
  · have _ : Nonempty d := hd
    have hV_psd : V.PosSemidef := by
      simpa only [add_sub_cancel] using
        (posSemidef_sum_integral_sq hY_meas hY_symm hY_bdd).add (Matrix.le_iff.mp hV_le)
    let S : Ω → Matrix d d ℝ := fun ω ↦ ∑ k ∈ s, Y k ω
    have hSm : AEMeasurable S μ := aemeasurable_finsetSum hY_meas s
    have hSs : ∀ᵐ ω ∂μ, (S ω).IsSymm := isSymm_sum_ae s hY_symm
    have hSb : ∀ᵐ ω ∂μ, ‖S ω‖ ≤ (s.card : ℝ) * L := norm_sum_le_ae s hY_bdd
    have hmgf {θ : ℝ} (hθ : 0 ≤ θ) (hθL : θ * L < 3) :
        μ.real {ω | t ≤ (S ω).lambdaMax} ≤
          (Fintype.card d : ℝ) *
            Real.exp ((θ ^ 2 / (2 * (1 - θ * L / 3))) * ‖V‖ - θ * t) := by
      let g : ℝ := θ ^ 2 / (2 * (1 - θ * L / 3))
      have hg : 0 ≤ g := div_nonneg (sq_nonneg θ) (by linarith)
      have hbern := Matrix.integral_trace_exp_sum_sub_one_le hY_ind hY_meas hY_symm hY_mean
        hY_bdd hV_le hθ hθL
      have hexp_int := integrable_trace_exp_smul hSm hSs hSb hθ
      have htr_le : ∫ ω, (NormedSpace.exp (θ • S ω)).trace ∂μ ≤
          (Fintype.card d : ℝ) * Real.exp (g * ‖V‖) := by
        have hsub : (∫ ω, (NormedSpace.exp (θ • S ω)).trace ∂μ) - (1 : Matrix d d ℝ).trace ≤
            (NormedSpace.exp (g • V)).trace - (1 : Matrix d d ℝ).trace := by
          have h1 : ∫ ω, (NormedSpace.exp (θ • S ω) - 1).trace ∂μ =
              (∫ ω, (NormedSpace.exp (θ • S ω)).trace ∂μ) - (1 : Matrix d d ℝ).trace := by
            simp_rw [Matrix.trace_sub]
            rw [integral_sub hexp_int (integrable_const _), integral_const, probReal_univ,
              one_smul]
          rw [← h1, ← Matrix.trace_sub]
          exact hbern
        exact ((sub_le_sub_iff_right _).mp hsub).trans (trace_exp_smul_le_card_mul_exp hV_psd hg)
      have hsub_ev : {ω | t ≤ (S ω).lambdaMax} ⊆
          {ω | Real.exp (θ * t) ≤ (NormedSpace.exp (θ • S ω)).trace} ∪ {ω | ¬ (S ω).IsSymm} := by
        intro ω hω
        by_cases hsy : (S ω).IsSymm
        · exact Or.inl (exp_mul_le_trace_exp_smul hsy hθ hω)
        · exact Or.inr hsy
      have hmarkov : Real.exp (θ * t) * μ.real {ω | t ≤ (S ω).lambdaMax} ≤
          (Fintype.card d : ℝ) * Real.exp (g * ‖V‖) := by
        calc Real.exp (θ * t) * μ.real {ω | t ≤ (S ω).lambdaMax}
            ≤ Real.exp (θ * t) *
                μ.real {ω | Real.exp (θ * t) ≤ (NormedSpace.exp (θ • S ω)).trace} :=
              mul_le_mul_of_nonneg_left
                ((measureReal_mono hsub_ev).trans ((measureReal_union_le _ _).trans_eq (by
                  simp [Measure.real, ae_iff.mp hSs])))
                (Real.exp_pos _).le
          _ ≤ ∫ ω, (NormedSpace.exp (θ • S ω)).trace ∂μ :=
              mul_meas_ge_le_integral_of_nonneg (by
                filter_upwards [hSs] with ω hω
                rw [trace_exp_smul_eq_sum (Matrix.isHermitian_iff_isSymm.mpr hω) θ]
                exact Finset.sum_nonneg fun i _ ↦ (Real.exp_pos _).le) hexp_int (Real.exp (θ * t))
          _ ≤ (Fintype.card d : ℝ) * Real.exp (g * ‖V‖) := htr_le
      have hmul := mul_le_mul_of_nonneg_left hmarkov (Real.exp_pos (-(θ * t))).le
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
        mul_left_comm, ← Real.exp_add, add_comm (-(θ * t)), ← sub_eq_add_neg] at hmul
      exact hmul
    by_cases hVn : 0 < ‖V‖
    · let denom : ℝ := ‖V‖ + L * t / 3
      have hdenom : 0 < denom := by positivity
      let θ : ℝ := t / denom
      have hθ : 0 ≤ θ := div_nonneg ht.le hdenom.le
      have hθL : θ * L < 3 := by
        rw [show θ * L = t * L / denom by simp [θ, div_mul_eq_mul_div], div_lt_iff₀ hdenom]
        simp only [denom]
        linarith
      refine (hmgf hθ hθL).trans_eq ?_
      congr 2
      have h1sub : 1 - θ * L / 3 = ‖V‖ / denom := by
        simp only [θ, denom]
        field_simp [hdenom.ne']
        ring
      rw [h1sub]
      simp only [θ, denom]
      field_simp [hdenom.ne', hVn.ne']
      ring
    · have hV0 : ‖V‖ = 0 := le_antisymm (not_lt.mp hVn) (norm_nonneg V)
      rcases hL.eq_or_lt with rfl | hLpos
      · have hS0 : ∀ᵐ ω ∂μ, S ω = 0 := by
          have hk0 : ∀ k ∈ s, ∀ᵐ ω ∂μ, Y k ω = 0 := fun k hk ↦ by
            filter_upwards [hY_bdd k hk] with ω hω
            exact norm_le_zero_iff.mp hω
          filter_upwards [(ae_ball_iff s.countable_toSet).mpr hk0] with ω hω
          exact Finset.sum_eq_zero hω
        have hae : ∀ᵐ ω ∂μ, ¬ (t ≤ (S ω).lambdaMax) := by
          filter_upwards [hS0] with ω hω
          simp [hω, not_le.mpr ht]
        have hnull : μ.real {ω | t ≤ (S ω).lambdaMax} = 0 := by
          rw [measureReal_eq_zero_iff]
          simpa only [Classical.not_not] using ae_iff.mp hae
        rw [hnull]
        positivity
      · let θ : ℝ := 3 / (2 * L)
        have hθ : 0 ≤ θ := by positivity
        have hθL : θ * L < 3 := by
          have heq : θ * L = 3 / 2 := by
            simp only [θ]
            field_simp [hLpos.ne']
          linarith
        refine (hmgf hθ hθL).trans_eq ?_
        congr 2
        rw [hV0]
        simp only [θ, mul_zero, zero_sub, zero_add]
        field_simp [hLpos.ne', ht.ne']
  · have _ : IsEmpty d := not_nonempty_iff.mp hd
    have hempty : {ω | t ≤ (∑ k ∈ s, Y k ω).lambdaMax} = ∅ := by
      ext ω
      simp [Matrix.lambdaMax_empty, not_le.mpr ht]
    rw [hempty, measureReal_empty]
    positivity

/-- **Matrix Bernstein inequality (operator norm, non-strict tail)**: for independent centered
symmetric random matrices `Y k` (`k ∈ s`) with `‖Y k ω‖ ≤ L` (`0 ≤ L`) and
`∑ k ∈ s, ∫ ω, (Y k ω) ^ 2 ∂μ ≤ V`, and for any `t > 0`,
`μ.real {ω | t ≤ ‖∑ k ∈ s, Y k ω‖} ≤ 2 * (Fintype.card d : ℝ) *
Real.exp (-(t ^ 2 / 2) / (‖V‖ + L * t / 3))`. -/
theorem matrix_bernstein_norm {d ι Ω : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ι → Ω → Matrix d d ℝ} (hY_ind : ProbabilityTheory.iIndepFun Y μ)
    (hY_meas : ∀ k, AEMeasurable (Y k) μ) {s : Finset ι} {L : ℝ} (hL : 0 ≤ L)
    (hY_symm : ∀ k ∈ s, ∀ᵐ ω ∂μ, (Y k ω).IsSymm)
    (hY_mean : ∀ k ∈ s, ∫ ω, Y k ω ∂μ = 0)
    (hY_bdd : ∀ k ∈ s, ∀ᵐ ω ∂μ, ‖Y k ω‖ ≤ L)
    {V : Matrix d d ℝ} (hV_le : ∑ k ∈ s, ∫ ω, (Y k ω) ^ 2 ∂μ ≤ V)
    {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ ‖∑ k ∈ s, Y k ω‖} ≤
      2 * (Fintype.card d : ℝ) * Real.exp (-(t ^ 2 / 2) / (‖V‖ + L * t / 3)) := by
  have hpos := matrix_bernstein_lambdaMax hY_ind hY_meas hL hY_symm hY_mean hY_bdd hV_le ht
  have hneg := matrix_bernstein_lambdaMax (Y := fun k ω ↦ -Y k ω)
    (hY_ind.comp (fun _ M ↦ -M) (fun _ ↦ measurable_neg)) (fun k ↦ (hY_meas k).neg) hL
    (fun k hk ↦ by
      filter_upwards [hY_symm k hk] with ω hω
      exact hω.neg)
    (fun k hk ↦ by rw [integral_neg, hY_mean k hk, neg_zero])
    (fun k hk ↦ by
      filter_upwards [hY_bdd k hk] with ω hω
      simpa only [norm_neg] using hω)
    (by simpa only [neg_sq] using hV_le) ht
  have hSs := isSymm_sum_ae s hY_symm
  have hsub : {ω | t ≤ ‖∑ k ∈ s, Y k ω‖} ⊆
      ({ω | t ≤ (∑ k ∈ s, Y k ω).lambdaMax} ∪ {ω | t ≤ (∑ k ∈ s, -Y k ω).lambdaMax}) ∪
        {ω | ¬ (∑ k ∈ s, Y k ω).IsSymm} := by
    intro ω hω
    by_cases hsy : (∑ k ∈ s, Y k ω).IsSymm
    · refine Or.inl ?_
      dsimp only [Set.mem_ofPred_eq] at hω
      rw [hsy.l2_opNorm_eq_max_lambdaMax, le_max_iff] at hω
      rcases hω with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (by simpa [Finset.sum_neg_distrib] using h2)
    · exact Or.inr hsy
  have hunion : μ.real {ω | t ≤ ‖∑ k ∈ s, Y k ω‖} ≤
      μ.real {ω | t ≤ (∑ k ∈ s, Y k ω).lambdaMax} +
        μ.real {ω | t ≤ (∑ k ∈ s, -Y k ω).lambdaMax} :=
    (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
      ((by simp [Measure.real, ae_iff.mp hSs] : _ = _).trans_le (measureReal_union_le _ _)))
  linarith

/-- **Matrix Bernstein inequality (operator norm, strict tail)**: for independent centered
symmetric random matrices `Y k` (`k ∈ s`) with `‖Y k ω‖ ≤ L` (`0 ≤ L`) and
`∑ k ∈ s, ∫ ω, (Y k ω) ^ 2 ∂μ ≤ V`, and for any `t > 0`,
`μ.real {ω | t < ‖∑ k ∈ s, Y k ω‖} ≤ 2 * (Fintype.card d : ℝ) *
Real.exp (-(t ^ 2 / 2) / (‖V‖ + L * t / 3))`. -/
theorem matrix_bernstein_norm_le {d ι Ω : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ι → Ω → Matrix d d ℝ} (hY_ind : ProbabilityTheory.iIndepFun Y μ)
    (hY_meas : ∀ k, AEMeasurable (Y k) μ) {s : Finset ι} {L : ℝ} (hL : 0 ≤ L)
    (hY_symm : ∀ k ∈ s, ∀ᵐ ω ∂μ, (Y k ω).IsSymm)
    (hY_mean : ∀ k ∈ s, ∫ ω, Y k ω ∂μ = 0)
    (hY_bdd : ∀ k ∈ s, ∀ᵐ ω ∂μ, ‖Y k ω‖ ≤ L)
    {V : Matrix d d ℝ} (hV_le : ∑ k ∈ s, ∫ ω, (Y k ω) ^ 2 ∂μ ≤ V)
    {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t < ‖∑ k ∈ s, Y k ω‖} ≤
      2 * (Fintype.card d : ℝ) * Real.exp (-(t ^ 2 / 2) / (‖V‖ + L * t / 3)) :=
  (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ hω ↦ le_of_lt hω)).trans
    (matrix_bernstein_norm hY_ind hY_meas hL hY_symm hY_mean hY_bdd hV_le ht)

end MatrixBernsteinTail

/-! ### 2. Quantile Form of Matrix Bernstein -/

section MatrixBernsteinQuantile

/-- High-probability threshold
`\sqrt{2 v^2 \log(2N/\varepsilon)} + \frac{2L}{3} \log(2N/\varepsilon)`
in the quantile form of the matrix Bernstein inequality. -/
noncomputable def matrixBernsteinThreshold (N : ℕ) (vSq L ε : ℝ) : ℝ :=
  Real.sqrt (2 * vSq * Real.log (2 * (N : ℝ) / ε)) + (2 * L / 3) * Real.log (2 * (N : ℝ) / ε)

/-- Definitional unfolding of `matrixBernsteinThreshold`. -/
theorem matrixBernsteinThreshold_def (N : ℕ) (vSq L ε : ℝ) :
    matrixBernsteinThreshold N vSq L ε =
      Real.sqrt (2 * vSq * Real.log (2 * (N : ℝ) / ε)) + (2 * L / 3) * Real.log (2 * (N : ℝ) / ε) :=
  rfl

/-- Monotonicity of `matrixBernsteinThreshold` in the variance parameter `vSq ≥ 0`. -/
theorem matrixBernsteinThreshold_mono_vSq {N : ℕ} {v₁ v₂ L ε : ℝ}
    (hv₁ : 0 ≤ v₁) (hv : v₁ ≤ v₂) :
    matrixBernsteinThreshold N v₁ L ε ≤ matrixBernsteinThreshold N v₂ L ε := by
  unfold matrixBernsteinThreshold
  by_cases hlog : 0 ≤ Real.log (2 * (N : ℝ) / ε)
  · gcongr
  · push Not at hlog
    have h1 : 2 * v₁ * Real.log (2 * (N : ℝ) / ε) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog.le
    have h2 : 2 * v₂ * Real.log (2 * (N : ℝ) / ε) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hlog.le
    rw [Real.sqrt_eq_zero_of_nonpos h1, Real.sqrt_eq_zero_of_nonpos h2]

private lemma trace_sq_of_isSymm {d : Type*} [Fintype d] [DecidableEq d] {A : Matrix d d ℝ}
    (hA : A.IsSymm) :
    (A ^ 2).trace = ∑ i : d, ∑ j : d, A i j ^ 2 := by
  simp only [sq, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : A j i = A i j := congrFun (congrFun hA.eq i) j
  rw [hij]

private lemma sum_ae_eq_zero_of_norm_variance_eq_zero {d ι Ω : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y : ι → Ω → Matrix d d ℝ}
    (hY_meas : ∀ k, AEMeasurable (Y k) μ) {s : Finset ι} {L : ℝ}
    (hY_symm : ∀ k ∈ s, ∀ᵐ ω ∂μ, (Y k ω).IsSymm)
    (hY_bdd : ∀ k ∈ s, ∀ᵐ ω ∂μ, ‖Y k ω‖ ≤ L)
    {V : Matrix d d ℝ} (hV_le : ∑ k ∈ s, ∫ ω, (Y k ω) ^ 2 ∂μ ≤ V) (hV0 : ‖V‖ = 0) :
    ∀ᵐ ω ∂μ, ∑ k ∈ s, Y k ω = 0 := by
  have hV_eq : V = 0 := norm_eq_zero.mp hV0
  rw [hV_eq] at hV_le
  have hS_psd := posSemidef_sum_integral_sq hY_meas hY_symm hY_bdd
  have hneg_psd : (-(∑ k ∈ s, ∫ ω, (Y k ω) ^ 2 ∂μ)).PosSemidef := by
    simpa only [zero_sub] using Matrix.le_iff.mp hV_le
  have htr_nonneg : 0 ≤ (∑ k ∈ s, ∫ ω, (Y k ω) ^ 2 ∂μ).trace := by
    rw [hS_psd.isHermitian.trace_eq_sum_eigenvalues]
    exact Finset.sum_nonneg fun i _ ↦ hS_psd.eigenvalues_nonneg i
  have htr_nonpos : (∑ k ∈ s, ∫ ω, (Y k ω) ^ 2 ∂μ).trace ≤ 0 := by
    have h := hneg_psd.isHermitian.trace_eq_sum_eigenvalues
    rw [Matrix.trace_neg] at h
    have hnn : 0 ≤ -(∑ k ∈ s, ∫ ω, (Y k ω) ^ 2 ∂μ).trace := by
      rw [h]
      exact Finset.sum_nonneg fun i _ ↦ hneg_psd.eigenvalues_nonneg i
    linarith
  have htr_zero : (∑ k ∈ s, ∫ ω, (Y k ω) ^ 2 ∂μ).trace = 0 := le_antisymm htr_nonpos htr_nonneg
  let trCLM : Matrix d d ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := Matrix.trace, map_add' := Matrix.trace_add, map_smul' := fun _ _ ↦ by simp }
  have hsum_int : ∑ k ∈ s, ∫ ω, ((Y k ω) ^ 2).trace ∂μ = 0 := by
    rw [← htr_zero, Matrix.trace_sum]
    exact Finset.sum_congr rfl fun k hk ↦
      trCLM.integral_comp_comm (integrable_sq_of_bdd (hY_meas k) (hY_bdd k hk))
  have hterm_zero : ∀ k ∈ s, ∫ ω, ((Y k ω) ^ 2).trace ∂μ = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦ by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hY_symm k hk] with ω hω
      change 0 ≤ ((Y k ω) ^ 2).trace
      rw [trace_sq_of_isSymm hω]
      exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _).mp hsum_int
  have hk_ae : ∀ k ∈ s, ∀ᵐ ω ∂μ, Y k ω = 0 := fun k hk ↦ by
    have hae := (integral_eq_zero_iff_of_nonneg_ae (by
      filter_upwards [hY_symm k hk] with ω hω
      change 0 ≤ ((Y k ω) ^ 2).trace
      rw [trace_sq_of_isSymm hω]
      exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
      (trCLM.integrable_comp (integrable_sq_of_bdd (hY_meas k) (hY_bdd k hk)))).mp
      (hterm_zero k hk)
    filter_upwards [hae, hY_symm k hk] with ω htr hsy
    change ((Y k ω) ^ 2).trace = 0 at htr
    rw [trace_sq_of_isSymm hsy] at htr
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
      Finset.sum_nonneg fun c _ ↦ sq_nonneg (Y k ω r c)).mp htr i (Finset.mem_univ i)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦
      sq_nonneg (Y k ω i c)).mp hi j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hij
  filter_upwards [(ae_ball_iff s.countable_toSet).mpr hk_ae] with ω hω
  exact Finset.sum_eq_zero hω

private lemma matrix_bernstein_quantile_aux {d ι Ω : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ι → Ω → Matrix d d ℝ} (hY_ind : ProbabilityTheory.iIndepFun Y μ)
    (hY_meas : ∀ k, AEMeasurable (Y k) μ) {s : Finset ι} {L : ℝ} (hL : 0 ≤ L)
    (hY_symm : ∀ k ∈ s, ∀ᵐ ω ∂μ, (Y k ω).IsSymm)
    (hY_mean : ∀ k ∈ s, ∫ ω, Y k ω ∂μ = 0)
    (hY_bdd : ∀ k ∈ s, ∀ᵐ ω ∂μ, ‖Y k ω‖ ≤ L)
    {V : Matrix d d ℝ} (hV_le : ∑ k ∈ s, ∫ ω, (Y k ω) ^ 2 ∂μ ≤ V)
    {ε : ℝ} (hε : 0 < ε) :
    (0 < L → 1 - ε <
        μ.real {ω | ‖∑ k ∈ s, Y k ω‖ ≤ matrixBernsteinThreshold (Fintype.card d) ‖V‖ L ε}) ∧
      1 - ε ≤
        μ.real {ω | ‖∑ k ∈ s, Y k ω‖ ≤ matrixBernsteinThreshold (Fintype.card d) ‖V‖ L ε} := by
  let N : ℕ := Fintype.card d
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Fintype.card_pos (α := d)
  let t₀ : ℝ := matrixBernsteinThreshold N ‖V‖ L ε
  by_cases hε_big : 2 * (N : ℝ) ≤ ε
  · have hneg : 1 - ε < 0 := by linarith
    have hnn : 0 ≤ μ.real {ω | ‖∑ k ∈ s, Y k ω‖ ≤ t₀} := measureReal_nonneg
    exact ⟨fun _ ↦ hneg.trans_le hnn, (hneg.trans_le hnn).le⟩
  · push Not at hε_big
    let u : ℝ := Real.log (2 * (N : ℝ) / ε)
    have hu : 0 < u := Real.log_pos ((one_lt_div hε).mpr hε_big)
    have hSm : AEMeasurable (fun ω ↦ ∑ k ∈ s, Y k ω) μ := aemeasurable_finsetSum hY_meas s
    have hgt_null : NullMeasurableSet {ω | t₀ < ‖∑ k ∈ s, Y k ω‖} μ :=
      (continuous_norm.measurable.comp_aemeasurable hSm).nullMeasurable measurableSet_Ioi
    have hprob_compl : μ.real {ω | ‖∑ k ∈ s, Y k ω‖ ≤ t₀} =
        1 - μ.real {ω | t₀ < ‖∑ k ∈ s, Y k ω‖} := by
      have hcompl : {ω | ‖∑ k ∈ s, Y k ω‖ ≤ t₀} = {ω | t₀ < ‖∑ k ∈ s, Y k ω‖}ᶜ := by
        ext ω
        simp [not_lt]
      rw [hcompl, probReal_compl_eq_one_sub₀ hgt_null]
    by_cases hVn : 0 < ‖V‖
    · let s₀ : ℝ := Real.sqrt (2 * ‖V‖ * u)
      have hs₀_pos : 0 < s₀ := Real.sqrt_pos.mpr (by positivity)
      have hs₀_sq : s₀ ^ 2 = 2 * ‖V‖ * u := Real.sq_sqrt (by positivity)
      have ht₀_eq : t₀ = s₀ + (2 * L / 3) * u := rfl
      have ht₀_pos : 0 < t₀ := by
        rw [ht₀_eq]
        have : 0 ≤ (2 * L / 3) * u := by positivity
        linarith
      have hdenom_pos : 0 < ‖V‖ + L * t₀ / 3 := by positivity
      have hdiff : t₀ ^ 2 / 2 - u * (‖V‖ + L * t₀ / 3) = (L * u / 3) * s₀ := by
        rw [ht₀_eq]
        linear_combination (1 / 2 : ℝ) * hs₀_sq
      have hexp_eq : 2 * (N : ℝ) * Real.exp (-u) = ε := by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
        field_simp [hN1]
      have htail := matrix_bernstein_norm_le hY_ind hY_meas hL hY_symm hY_mean hY_bdd hV_le ht₀_pos
      refine ⟨fun hLpos ↦ ?_, ?_⟩
      · have hdiff_pos : 0 < (L * u / 3) * s₀ := by positivity
        have hlt_exp : -(t₀ ^ 2 / 2) / (‖V‖ + L * t₀ / 3) < -u := by
          rw [neg_div, neg_lt_neg_iff, lt_div_iff₀ hdenom_pos]
          linarith
        have hlt_ε : μ.real {ω | t₀ < ‖∑ k ∈ s, Y k ω‖} < ε :=
          htail.trans_lt ((mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hlt_exp)
            (by positivity)).trans_eq hexp_eq)
        linarith
      · have hdiff_nn : 0 ≤ (L * u / 3) * s₀ := by positivity
        have hle_exp : -(t₀ ^ 2 / 2) / (‖V‖ + L * t₀ / 3) ≤ -u := by
          rw [neg_div, neg_le_neg_iff, le_div_iff₀ hdenom_pos]
          linarith
        have hle_ε : μ.real {ω | t₀ < ‖∑ k ∈ s, Y k ω‖} ≤ ε :=
          htail.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle_exp)
            (by positivity)).trans_eq hexp_eq)
        linarith
    · have hV0 : ‖V‖ = 0 := le_antisymm (not_lt.mp hVn) (norm_nonneg V)
      have hS0 := sum_ae_eq_zero_of_norm_variance_eq_zero hY_meas hY_symm hY_bdd hV_le hV0
      have ht₀_nn : 0 ≤ t₀ := by
        simp only [t₀, matrixBernsteinThreshold, hV0, mul_zero, zero_mul, Real.sqrt_zero, zero_add]
        positivity
      have hae : ∀ᵐ ω ∂μ, ¬ (t₀ < ‖∑ k ∈ s, Y k ω‖) := by
        filter_upwards [hS0] with ω hω
        simp [hω, not_lt.mpr ht₀_nn]
      have hgt0 : μ.real {ω | t₀ < ‖∑ k ∈ s, Y k ω‖} = 0 := by
        rw [measureReal_eq_zero_iff]
        simpa only [Classical.not_not] using ae_iff.mp hae
      rw [hprob_compl, hgt0, sub_zero]
      exact ⟨fun _ ↦ by linarith, by linarith⟩

/-- **Quantile form of the matrix Bernstein inequality (strict version)**: for `0 < L` and
`0 < ε`, the operator norm `‖∑ k ∈ s, Y k ω‖` is at most
`matrixBernsteinThreshold (Fintype.card d) ‖V‖ L ε` with probability strictly greater than
`1 - ε`. -/
theorem matrix_bernstein_quantile {d ι Ω : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ι → Ω → Matrix d d ℝ} (hY_ind : ProbabilityTheory.iIndepFun Y μ)
    (hY_meas : ∀ k, AEMeasurable (Y k) μ) {s : Finset ι} {L : ℝ} (hL : 0 < L)
    (hY_symm : ∀ k ∈ s, ∀ᵐ ω ∂μ, (Y k ω).IsSymm)
    (hY_mean : ∀ k ∈ s, ∫ ω, Y k ω ∂μ = 0)
    (hY_bdd : ∀ k ∈ s, ∀ᵐ ω ∂μ, ‖Y k ω‖ ≤ L)
    {V : Matrix d d ℝ} (hV_eq : ∑ k ∈ s, ∫ ω, (Y k ω) ^ 2 ∂μ = V)
    {ε : ℝ} (hε : 0 < ε) :
    1 - ε < μ.real {ω | ‖∑ k ∈ s, Y k ω‖ ≤ matrixBernsteinThreshold (Fintype.card d) ‖V‖ L ε} :=
  (matrix_bernstein_quantile_aux hY_ind hY_meas hL.le hY_symm hY_mean hY_bdd hV_eq.le hε).1 hL

/-- **Quantile form of the matrix Bernstein inequality (non-strict version)**: for `0 ≤ L` and
`0 < ε`, the operator norm `‖∑ k ∈ s, Y k ω‖` is at most
`matrixBernsteinThreshold (Fintype.card d) ‖V‖ L ε` with probability at least `1 - ε`. -/
theorem matrix_bernstein_quantile_le {d ι Ω : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ι → Ω → Matrix d d ℝ} (hY_ind : ProbabilityTheory.iIndepFun Y μ)
    (hY_meas : ∀ k, AEMeasurable (Y k) μ) {s : Finset ι} {L : ℝ} (hL : 0 ≤ L)
    (hY_symm : ∀ k ∈ s, ∀ᵐ ω ∂μ, (Y k ω).IsSymm)
    (hY_mean : ∀ k ∈ s, ∫ ω, Y k ω ∂μ = 0)
    (hY_bdd : ∀ k ∈ s, ∀ᵐ ω ∂μ, ‖Y k ω‖ ≤ L)
    {V : Matrix d d ℝ} (hV_eq : ∑ k ∈ s, ∫ ω, (Y k ω) ^ 2 ∂μ = V)
    {ε : ℝ} (hε : 0 < ε) :
    1 - ε ≤ μ.real {ω | ‖∑ k ∈ s, Y k ω‖ ≤ matrixBernsteinThreshold (Fintype.card d) ‖V‖ L ε} :=
  (matrix_bernstein_quantile_aux hY_ind hY_meas hL hY_symm hY_mean hY_bdd hV_eq.le hε).2

end MatrixBernsteinQuantile

end Papers.arxiv_2503_10186
