module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanwen Zhang, "Constructing optimal Wannier
   functions via potential theory: isolated single band for matrix models", arXiv:2502.08641
   (v3), https://arxiv.org/abs/2502.08641v3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08641.AnalyticApparatus

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Optimal Wannier Gauge and Variance Decomposition

This file formalizes Sections 3.4, 5.5, and Appendix Section 10.2 of Hanwen Zhang, *"Constructing
optimal Wannier functions via potential theory: isolated single band for matrix models"*
(`arXiv:2502.08641v3`):

* Section 3.4 (`eq:Ru`, `eq:R2u`, `eq:var`): exponential decay of Fourier coefficients `uCoeff` for
  real-analytic $\Lambda^*$-periodic eigenvector assignments, Parseval identities equating the
  lattice-sum Wannier center and second moment with their Brillouin-zone integrals, and
  nonnegativity of the Wannier variance for normalized assignments.
* Section 5.5 and Section 10.2 (`eq:divless`, `lem:var`, `eq:mean2`, `eq:varr2`, `eq:ap3`,
  `eq:varr`): Helmholtz--Hodge variance decomposition of Wannier moments.
* Section 5.5 (`lem:phi`): classification of continuous and analytic gauge phases preserving
  $\Lambda^*$-periodicity.
* Section 5.5 (`thm:opt`, `eq:divless2`, `eq:adecom4`, `eq:center`, `eq:var2`): construction,
  divergence-free characterization, global optimality, and lattice-translation uniqueness of the
  optimal Wannier gauge, plus the calculus-of-variations harmonic rigidity remark.
-/

public section

noncomputable section

open Complex Filter Fourier Matrix MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.Elementwise Real RealInnerProductSpace

namespace Papers.arxiv_2502_08641

/-! ### 1. Exponential Fourier Decay and Wannier Moment Parseval Identities -/

section WannierMoments

private lemma intRec (L : Lattice2D) {E : Type*} [NormedAddCommGroup E]
    {f : EuclideanSpace ℝ (Fin 2) → E} (hf : Continuous f) : IntegrableOn f L.recCell :=
  hf.continuousOn.integrableOn_compact L.isCompact_recCell

private lemma analyticOnNhd_comp {n : Type*} [Fintype n]
    {u : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hu : AnalyticOnNhd ℝ u Set.univ) (i : n) :
    AnalyticOnNhd ℝ (fun k ↦ u k i) Set.univ := fun k hk ↦
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℂ) i).analyticAt _).comp (hu k hk)

private lemma isReciprocalPeriodic_comp {L : Lattice2D} {n : Type*}
    {u : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hu : L.IsReciprocalPeriodic u) (i : n) :
    L.IsReciprocalPeriodic (fun k ↦ u k i) := fun k m ↦ congrFun (hu k m) i

private lemma kDeriv_comp_apply {n : Type*} [Fintype n]
    {u : EuclideanSpace ℝ (Fin 2) → n → ℂ} {k : EuclideanSpace ℝ (Fin 2)}
    (hu : DifferentiableAt ℝ u k) (i : n) (j : Fin 2) :
    (if j = 0 then kDerivX u k else kDerivY u k) i =
      if j = 0 then kDerivX (fun x ↦ u x i) k else kDerivY (fun x ↦ u x i) k := by
  let P : (n → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℂ) i
  have hc := (P.hasFDerivAt.comp k hu.hasFDerivAt).fderiv
  have heq : P ∘ u = fun x ↦ u x i := rfl
  fin_cases j <;> [simp [kDerivX_def, ← heq, hc]; simp [kDerivY_def, ← heq, hc]] <;> rfl

private lemma re_dotProduct_self {n : Type*} [Fintype n] (v : n → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i : n, ‖v i‖ ^ 2 := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _), Complex.normSq_apply]; simp

/-- Exponential decay of Fourier coefficients `uCoeff L u i m` for a real-analytic
reciprocal-periodic vector family `u` on `ℝ²`. -/
theorem uCoeff_exp_decay {L : Lattice2D} {n : Type*} [Fintype n]
    {u : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hu_an : AnalyticOnNhd ℝ u Set.univ)
    (hu_per : L.IsReciprocalPeriodic u) (i : n) :
    ∃ C > (0 : ℝ), ∃ α > (0 : ℝ),
      ∀ m : Fin 2 → ℤ, ‖uCoeff L u i m‖ ≤ C * Real.exp (-α * ‖L.vec m‖) := by
  simpa [uCoeff_def] using exists_exp_decay_fourierCoeff_of_analytic_periodic L
    (analyticOnNhd_comp hu_an i) (isReciprocalPeriodic_comp hu_per i)

private lemma summable_norm_vec_pow_mul_uCoeff_sq {L : Lattice2D} {n : Type*} [Fintype n]
    {u : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hu_an : AnalyticOnNhd ℝ u Set.univ)
    (hu_per : L.IsReciprocalPeriodic u) (i : n) (r : ℕ) :
    Summable (fun m : Fin 2 → ℤ ↦ ‖L.vec m‖ ^ r * ‖uCoeff L u i m‖ ^ 2) := by
  obtain ⟨C, hC, α, hα, hb⟩ := uCoeff_exp_decay hu_an hu_per i
  have hc_sq : ∃ C' > (0 : ℝ), ∃ α' > (0 : ℝ),
      ∀ m : Fin 2 → ℤ, ‖((‖uCoeff L u i m‖ ^ 2 : ℝ) : ℂ)‖ ≤ C' * Real.exp (-α' * ‖L.vec m‖) :=
    ⟨C ^ 2, sq_pos_of_pos hC, 2 * α, by positivity, fun m ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      calc ‖uCoeff L u i m‖ ^ 2 ≤ (C * Real.exp (-α * ‖L.vec m‖)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hb m) 2
        _ = C ^ 2 * Real.exp (-(2 * α) * ‖L.vec m‖) := by
            rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring⟩
  exact (summable_norm_vec_pow_mul_of_exp_decay L hc_sq r).congr fun m ↦ by simp [Complex.norm_real]

private lemma fourierCoeff_kDeriv_dir {L : Lattice2D} {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf_an : AnalyticOnNhd ℝ f Set.univ) (hf_per : L.IsReciprocalPeriodic f) (m : Fin 2 → ℤ) :
    L.fourierCoeff (kDerivX f) m = Complex.I * (L.vec m 0 : ℂ) * L.fourierCoeff f m ∧
      L.fourierCoeff (kDerivY f) m = Complex.I * (L.vec m 1 : ℂ) * L.fourierCoeff f m := by
  have hc := exists_exp_decay_fourierCoeff_of_analytic_periodic L hf_an hf_per
  have hsum : ∀ j : Fin 2, Summable (fun p : Fin 2 → ℤ ↦
      Complex.I * (L.vec p j : ℂ) * L.fourierCoeff f p) := fun j ↦
    Summable.of_norm_bounded (summable_norm_vec_pow_mul_of_exp_decay L hc 1) fun p ↦ by
      have hj : |(L.vec p j : ℝ)| ≤ ‖L.vec p‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (L.vec p) j
      calc ‖Complex.I * (L.vec p j : ℂ) * L.fourierCoeff f p‖
          = |(L.vec p j : ℝ)| * ‖L.fourierCoeff f p‖ := by simp [Real.norm_eq_abs]
        _ ≤ ‖L.vec p‖ ^ 1 * ‖L.fourierCoeff f p‖ := by
            rw [pow_one]; exact mul_le_mul_of_nonneg_right hj (norm_nonneg _)
  have hsf := funext (fourierSeriesSum_fourierCoeff_eq L hf_an hf_per)
  have hfx : kDerivX f = fourierSeriesSum L (fun p ↦
      Complex.I * (L.vec p 0 : ℂ) * L.fourierCoeff f p) := funext fun k ↦ by
    have heq : kDerivX (fourierSeriesSum L (L.fourierCoeff f)) k = kDerivX f k := by
      rw [kDerivX_def, kDerivX_def, hsf]
    simpa [fourierSeriesSum_def] using heq.symm.trans (kDerivX_fourierSeriesSum L hc k)
  have hfy : kDerivY f = fourierSeriesSum L (fun p ↦
      Complex.I * (L.vec p 1 : ℂ) * L.fourierCoeff f p) := funext fun k ↦ by
    have heq : kDerivY (fourierSeriesSum L (L.fourierCoeff f)) k = kDerivY f k := by
      rw [kDerivY_def, kDerivY_def, hsf]
    simpa [fourierSeriesSum_def] using heq.symm.trans (kDerivY_fourierSeriesSum L hc k)
  exact ⟨by rw [hfx, fourierCoeff_fourierSeriesSum L (hsum 0) m],
    by rw [hfy, fourierCoeff_fourierSeriesSum L (hsum 1) m]⟩

private lemma fourierCoeff_add_smul {L : Lattice2D} {f g : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : Continuous f) (hg : Continuous g) (a b : ℂ) (m : Fin 2 → ℤ) :
    L.fourierCoeff (fun k ↦ a * f k + b * g k) m =
      a * L.fourierCoeff f m + b * L.fourierCoeff g m := by
  have hch : Continuous (fun k ↦ Complex.exp (-Complex.I * ⟪L.vec m, k⟫)) :=
    Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))
  rw [Lattice2D.fourierCoeff_def, Lattice2D.fourierCoeff_def, Lattice2D.fourierCoeff_def]
  have hrew : (fun k ↦ Complex.exp (-Complex.I * ⟪L.vec m, k⟫) * (a * f k + b * g k)) =
      fun k ↦ a * (Complex.exp (-Complex.I * ⟪L.vec m, k⟫) * f k) +
        b * (Complex.exp (-Complex.I * ⟪L.vec m, k⟫) * g k) := by ext k; ring
  have h1 : IntegrableOn (fun k ↦ a * (Complex.exp (-Complex.I * ⟪L.vec m, k⟫) * f k))
      L.recCell := intRec L (continuous_const.mul (hch.mul hf))
  have h2 : IntegrableOn (fun k ↦ b * (Complex.exp (-Complex.I * ⟪L.vec m, k⟫) * g k))
      L.recCell := intRec L (continuous_const.mul (hch.mul hg))
  rw [hrew, integral_add h1 h2, integral_const_mul, integral_const_mul]; ring

private lemma hasSum_wannierCenter_coord_comp {L : Lattice2D}
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf_an : AnalyticOnNhd ℝ f Set.univ)
    (hf_per : L.IsReciprocalPeriodic f) (j : Fin 2) :
    HasSum (fun m : Fin 2 → ℤ ↦ ‖L.fourierCoeff f m‖ ^ 2 * (-L.vec m j))
      ((L.cellArea / (2 * Real.pi) ^ 2) *
        (Complex.I * ∫ k in L.recCell, star (f k) *
          (if j = 0 then kDerivX f k else kDerivY f k)).re) := by
  let g : EuclideanSpace ℝ (Fin 2) → ℂ := if j = 0 then kDerivX f else kDerivY f
  have hg_an : AnalyticOnNhd ℝ g Set.univ := by
    fin_cases j <;> [exact analyticOnNhd_kDerivX hf_an; exact analyticOnNhd_kDerivY hf_an]
  have hg_per : L.IsReciprocalPeriodic g := by
    fin_cases j <;> [exact hf_per.kDerivX; exact hf_per.kDerivY]
  have hfc_g : ∀ m, L.fourierCoeff g m = Complex.I * (L.vec m j : ℂ) * L.fourierCoeff f m :=
    fun m ↦ by fin_cases j <;> simp [g, fourierCoeff_kDeriv_dir hf_an hf_per m]
  let hPlus : EuclideanSpace ℝ (Fin 2) → ℂ := fun k ↦ f k + Complex.I * g k
  let hMinus : EuclideanSpace ℝ (Fin 2) → ℂ := fun k ↦ f k - Complex.I * g k
  have hp_cont : Continuous hPlus := hf_an.continuous.add (continuous_const.mul hg_an.continuous)
  have hm_cont : Continuous hMinus := hf_an.continuous.sub (continuous_const.mul hg_an.continuous)
  have hdiff := (hasSum_norm_sq_fourierCoeff L hp_cont fun k m ↦ by
      simp [hPlus, hf_per k m, hg_per k m]).sub
    (hasSum_norm_sq_fourierCoeff L hm_cont fun k m ↦ by
      simp [hMinus, hf_per k m, hg_per k m])
  have hfc_pm : ∀ (a : ℂ) (s : ℝ), a * Complex.I = (s : ℂ) → ∀ m : Fin 2 → ℤ,
      L.fourierCoeff (fun k ↦ 1 * f k + a * g k) m =
        ((1 + s * L.vec m j : ℝ) : ℂ) * L.fourierCoeff f m := fun a s ha m ↦ by
    rw [fourierCoeff_add_smul hf_an.continuous hg_an.continuous 1 a m, one_mul, hfc_g m]
    calc L.fourierCoeff f m + a * (Complex.I * (L.vec m j : ℂ) * L.fourierCoeff f m)
        = (1 + (a * Complex.I) * (L.vec m j : ℂ)) * L.fourierCoeff f m := by ring
      _ = ((1 + s * L.vec m j : ℝ) : ℂ) * L.fourierCoeff f m := by rw [ha]; push_cast; ring
  have hterm : (fun m : Fin 2 → ℤ ↦ ‖L.fourierCoeff hPlus m‖ ^ 2 - ‖L.fourierCoeff hMinus m‖ ^ 2) =
      fun m ↦ 4 * (‖L.fourierCoeff f m‖ ^ 2 * (-L.vec m j)) := funext fun m ↦ by
    have h1 := hfc_pm Complex.I (-1) (by rw [Complex.I_mul_I]; push_cast; ring) m
    have h2 := hfc_pm (-Complex.I) 1 (by rw [neg_mul, Complex.I_mul_I]; push_cast; ring) m
    have hp_eq : hPlus = fun k ↦ 1 * f k + Complex.I * g k := funext fun k ↦ by simp [hPlus]
    have hm_eq : hMinus = fun k ↦ 1 * f k + (-Complex.I) * g k :=
      funext fun k ↦ by simp [hMinus, sub_eq_add_neg]
    rw [hp_eq, hm_eq, h1, h2, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]; ring
  have hint_diff : (L.cellArea / (2 * Real.pi) ^ 2) * (∫ k in L.recCell, ‖hPlus k‖ ^ 2) -
      (L.cellArea / (2 * Real.pi) ^ 2) * (∫ k in L.recCell, ‖hMinus k‖ ^ 2) =
      4 * ((L.cellArea / (2 * Real.pi) ^ 2) *
        (Complex.I * ∫ k in L.recCell, star (f k) * g k).re) := by
    have ip : IntegrableOn (fun k ↦ ‖hPlus k‖ ^ 2) L.recCell := intRec L (hp_cont.norm.pow 2)
    have im_int : IntegrableOn (fun k ↦ ‖hMinus k‖ ^ 2) L.recCell :=
      intRec L (hm_cont.norm.pow 2)
    have hpt : (fun k ↦ ‖hPlus k‖ ^ 2 - ‖hMinus k‖ ^ 2) =
        fun k ↦ 4 * (Complex.I * (star (f k) * g k)).re := funext fun k ↦ by
      rw [Complex.norm_def, Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _),
        Real.sq_sqrt (Complex.normSq_nonneg _)]
      simp only [hPlus, hMinus, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    have hre := Complex.reCLM.integral_comp_comm
      (intRec L ((continuous_const (y := Complex.I)).mul
        (hf_an.continuous.star.mul hg_an.continuous)))
    change (∫ x in L.recCell, (Complex.I * (star (f x) * g x)).re) =
      (∫ x in L.recCell, Complex.I * (star (f x) * g x)).re at hre
    rw [← mul_sub, ← integral_sub ip im_int, hpt, integral_const_mul, hre, integral_const_mul]; ring
  rw [hterm, hint_diff] at hdiff
  fin_cases j <;> simpa [g] using hdiff.mul_left (1 / 4 : ℝ)

/-- Integral formula for the Wannier center `⟨R⟩ = i (V_puc / (2π)^2) ∫_{D*} u^* ∇_k u dk`
(`eq:Ru`) for any real-analytic reciprocal-periodic vector assignment `u`. -/
theorem wannierCenter_eq_wannierCenterIntegral {L : Lattice2D} {n : Type*} [Fintype n]
    {u : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hu_an : AnalyticOnNhd ℝ u Set.univ)
    (hu_per : L.IsReciprocalPeriodic u) :
    wannierCenter L u = wannierCenterIntegral L u := by
  have hsum_vec : ∀ i : n,
      Summable (fun m : Fin 2 → ℤ ↦ ‖uCoeff L u i m‖ ^ 2 • (-L.vec m)) := fun i ↦
    Summable.of_norm_bounded (summable_norm_vec_pow_mul_uCoeff_sq hu_an hu_per i 1) fun m ↦ by
      rw [norm_smul, norm_neg, Real.norm_of_nonneg (sq_nonneg _), pow_one, mul_comm]
  have hcoord : ∀ j : Fin 2, wannierCenter L u j =
      (L.cellArea / (2 * Real.pi) ^ 2) *
        (Complex.I * ∫ k in L.recCell,
          star (u k) ⬝ᵥ (if j = 0 then kDerivX u k else kDerivY u k)).re := fun j ↦ by
    let projJ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hsum_proj : projJ (wannierCenter L u) =
        ∑ i : n, ∑' m : Fin 2 → ℤ, ‖uCoeff L u i m‖ ^ 2 * (-L.vec m j) := by
      rw [wannierCenter_def, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simpa [projJ] using projJ.map_tsum (hsum_vec i)
    have htsum_eq : ∀ i : n, (∑' m : Fin 2 → ℤ, ‖uCoeff L u i m‖ ^ 2 * (-L.vec m j)) =
        (L.cellArea / (2 * Real.pi) ^ 2) *
          (Complex.I * ∫ k in L.recCell, star (u k i) *
            (if j = 0 then kDerivX (fun x ↦ u x i) k else kDerivY (fun x ↦ u x i) k)).re :=
      fun i ↦ by
        simpa [uCoeff_def] using (hasSum_wannierCenter_coord_comp
          (analyticOnNhd_comp hu_an i) (isReciprocalPeriodic_comp hu_per i) j).tsum_eq
    have hder_int : ∀ i : n, IntegrableOn (fun k ↦ star (u k i) *
        (if j = 0 then kDerivX (fun x ↦ u x i) k else kDerivY (fun x ↦ u x i) k)) L.recCell :=
      fun i ↦ by
        fin_cases j
        · exact intRec L ((analyticOnNhd_comp hu_an i).continuous.star.mul
            (analyticOnNhd_kDerivX (analyticOnNhd_comp hu_an i)).continuous)
        · exact intRec L ((analyticOnNhd_comp hu_an i).continuous.star.mul
            (analyticOnNhd_kDerivY (analyticOnNhd_comp hu_an i)).continuous)
    change projJ (wannierCenter L u) = _
    rw [hsum_proj]
    simp_rw [htsum_eq, ← Finset.mul_sum, ← Complex.re_sum, ← Finset.mul_sum]
    rw [← MeasureTheory.integral_finsetSum _ (fun i _ ↦ hder_int i)]
    congr 3
    refine integral_congr_ae (.of_forall fun k ↦ ?_)
    have hud := (hu_an k (Set.mem_univ k)).differentiableAt
    simp only [dotProduct, Pi.star_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← kDeriv_comp_apply hud i j]
  ext j; fin_cases j <;> simp [hcoord, wannierCenterIntegral_def]

/-- Integral formula for the second moment
`⟨‖R‖^2⟩ = (V_puc / (2π)^2) ∫_{D*} ‖∇_k u(k)‖^2 dk` (`eq:R2u`) for any real-analytic
reciprocal-periodic vector assignment `u`. -/
theorem wannierSecondMoment_eq_wannierSecondMomentIntegral {L : Lattice2D} {n : Type*} [Fintype n]
    {u : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hu_an : AnalyticOnNhd ℝ u Set.univ)
    (hu_per : L.IsReciprocalPeriodic u) :
    wannierSecondMoment L u = wannierSecondMomentIntegral L u := by
  have hcomp : ∀ i : n,
      HasSum (fun m : Fin 2 → ℤ ↦ ‖uCoeff L u i m‖ ^ 2 * ‖L.vec m‖ ^ 2)
        ((L.cellArea / (2 * Real.pi) ^ 2) * ∫ k in L.recCell,
          (‖kDerivX (fun x ↦ u x i) k‖ ^ 2 + ‖kDerivY (fun x ↦ u x i) k‖ ^ 2)) := fun i ↦ by
    let f : EuclideanSpace ℝ (Fin 2) → ℂ := fun k ↦ u k i
    have hf_an := analyticOnNhd_comp hu_an i
    have hf_per := isReciprocalPeriodic_comp hu_per i
    have hfx_an := analyticOnNhd_kDerivX hf_an
    have hfy_an := analyticOnNhd_kDerivY hf_an
    have hsum := (hasSum_norm_sq_fourierCoeff L hfx_an.continuous hf_per.kDerivX).add
      (hasSum_norm_sq_fourierCoeff L hfy_an.continuous hf_per.kDerivY)
    have hterm : (fun m : Fin 2 → ℤ ↦
        ‖L.fourierCoeff (kDerivX f) m‖ ^ 2 + ‖L.fourierCoeff (kDerivY f) m‖ ^ 2) =
        fun m ↦ ‖uCoeff L u i m‖ ^ 2 * ‖L.vec m‖ ^ 2 := funext fun m ↦ by
      obtain ⟨hx, hy⟩ := fourierCoeff_kDeriv_dir hf_an hf_per m
      have hvec_sq : ‖L.vec m‖ ^ 2 = (L.vec m 0) ^ 2 + (L.vec m 1) ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      rw [hx, hy, uCoeff_def]
      simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
        sq_abs, hvec_sq]
      ring
    have ix : IntegrableOn (fun k ↦ ‖kDerivX f k‖ ^ 2) L.recCell :=
      intRec L (hfx_an.continuous.norm.pow 2)
    have iy : IntegrableOn (fun k ↦ ‖kDerivY f k‖ ^ 2) L.recCell :=
      intRec L (hfy_an.continuous.norm.pow 2)
    have hint : (L.cellArea / (2 * Real.pi) ^ 2) * (∫ k in L.recCell, ‖kDerivX f k‖ ^ 2) +
        (L.cellArea / (2 * Real.pi) ^ 2) * (∫ k in L.recCell, ‖kDerivY f k‖ ^ 2) =
        (L.cellArea / (2 * Real.pi) ^ 2) * ∫ k in L.recCell,
          (‖kDerivX f k‖ ^ 2 + ‖kDerivY f k‖ ^ 2) := by
      rw [← mul_add, ← integral_add ix iy]
    rwa [hterm, hint] at hsum
  have hint_i : ∀ i : n, IntegrableOn (fun k ↦
      ‖kDerivX (fun x ↦ u x i) k‖ ^ 2 + ‖kDerivY (fun x ↦ u x i) k‖ ^ 2) L.recCell := fun i ↦
    intRec L (((analyticOnNhd_kDerivX (analyticOnNhd_comp hu_an i)).continuous.norm.pow 2).add
      ((analyticOnNhd_kDerivY (analyticOnNhd_comp hu_an i)).continuous.norm.pow 2))
  rw [wannierSecondMoment_def, wannierSecondMomentIntegral_def]
  simp_rw [fun i ↦ (hcomp i).tsum_eq, ← Finset.mul_sum]
  rw [← MeasureTheory.integral_finsetSum _ (fun i _ ↦ hint_i i)]
  congr 1; refine integral_congr_ae (.of_forall fun k ↦ ?_)
  have hud := (hu_an k (Set.mem_univ k)).differentiableAt
  dsimp only
  rw [re_dotProduct_self (kDerivX u k), re_dotProduct_self (kDerivY u k), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    have h0 : kDerivX u k i = kDerivX (fun x ↦ u x i) k := by simpa using kDeriv_comp_apply hud i 0
    have h1 : kDerivY u k i = kDerivY (fun x ↦ u x i) k := by simpa using kDeriv_comp_apply hud i 1
    rw [h0, h1]

/-- Integral representation of the Wannier variance (`eq:var`):
`wannierVariance L u = wannierSecondMomentIntegral L u - ‖wannierCenterIntegral L u‖ ^ 2`. -/
theorem wannierVariance_eq_integral {L : Lattice2D} {n : Type*} [Fintype n]
    {u : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hu_an : AnalyticOnNhd ℝ u Set.univ)
    (hu_per : L.IsReciprocalPeriodic u) :
    wannierVariance L u = wannierSecondMomentIntegral L u - ‖wannierCenterIntegral L u‖ ^ 2 := by
  rw [wannierVariance_def, wannierCenter_eq_wannierCenterIntegral hu_an hu_per,
    wannierSecondMoment_eq_wannierSecondMomentIntegral hu_an hu_per]

/-- Nonnegativity of the Wannier variance (`eq:var`) for any normalized real-analytic
reciprocal-periodic assignment `u` (`∀ k, star (u k) ⬝ᵥ u k = 1`). -/
theorem wannierVariance_nonneg {L : Lattice2D} {n : Type*} [Fintype n]
    {u : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hu_an : AnalyticOnNhd ℝ u Set.univ)
    (hu_per : L.IsReciprocalPeriodic u) (hu_norm : ∀ k, star (u k) ⬝ᵥ u k = 1) :
    0 ≤ wannierVariance L u := by
  let c₀ := wannierCenter L u
  have hmass_i : ∀ i : n, HasSum (fun m : Fin 2 → ℤ ↦ ‖uCoeff L u i m‖ ^ 2)
      ((L.cellArea / (2 * Real.pi) ^ 2) * ∫ k in L.recCell, ‖u k i‖ ^ 2) := fun i ↦ by
    simpa [uCoeff_def] using hasSum_norm_sq_fourierCoeff L
      (analyticOnNhd_comp hu_an i).continuous (isReciprocalPeriodic_comp hu_per i)
  have hint_i : ∀ i : n, IntegrableOn (fun k ↦ ‖u k i‖ ^ 2) L.recCell := fun i ↦
    intRec L ((analyticOnNhd_comp hu_an i).continuous.norm.pow 2)
  have hmass_sum : (∑ i : n, ∑' m : Fin 2 → ℤ, ‖uCoeff L u i m‖ ^ 2) = 1 := by
    simp_rw [fun i ↦ (hmass_i i).tsum_eq, ← Finset.mul_sum]
    rw [← MeasureTheory.integral_finsetSum _ (fun i _ ↦ hint_i i)]
    have hpt : (fun k ↦ ∑ i : n, ‖u k i‖ ^ 2) = fun _ ↦ (1 : ℝ) := funext fun k ↦ by
      rw [← re_dotProduct_self (u k), hu_norm k]; simp
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have harea : L.cellArea ≠ 0 := L.cellArea_pos.ne'
    rw [hpt, integral_recCell_const, smul_eq_mul]; field_simp
  have hs0 : ∀ i : n, Summable (fun m : Fin 2 → ℤ ↦ ‖uCoeff L u i m‖ ^ 2) :=
    fun i ↦ (hmass_i i).summable
  have hs1 : ∀ i : n, Summable (fun m : Fin 2 → ℤ ↦ ‖uCoeff L u i m‖ ^ 2 • (-L.vec m)) :=
    fun i ↦ Summable.of_norm_bounded (summable_norm_vec_pow_mul_uCoeff_sq hu_an hu_per i 1)
      fun m ↦ by rw [norm_smul, norm_neg, Real.norm_of_nonneg (sq_nonneg _), pow_one, mul_comm]
  have hs2 : ∀ i : n, Summable (fun m : Fin 2 → ℤ ↦ ‖uCoeff L u i m‖ ^ 2 * ‖L.vec m‖ ^ 2) :=
    fun i ↦ by simpa [mul_comm] using summable_norm_vec_pow_mul_uCoeff_sq hu_an hu_per i 2
  have hdev : ∀ i : n, (∑' m : Fin 2 → ℤ, ‖uCoeff L u i m‖ ^ 2 * ‖-L.vec m - c₀‖ ^ 2) =
      (∑' m : Fin 2 → ℤ, ‖uCoeff L u i m‖ ^ 2 * ‖L.vec m‖ ^ 2) -
        2 * ⟪∑' m : Fin 2 → ℤ, ‖uCoeff L u i m‖ ^ 2 • (-L.vec m), c₀⟫ +
        (∑' m : Fin 2 → ℤ, ‖uCoeff L u i m‖ ^ 2) * ‖c₀‖ ^ 2 := fun i ↦ by
    have hpt : (fun m : Fin 2 → ℤ ↦ ‖uCoeff L u i m‖ ^ 2 * ‖-L.vec m - c₀‖ ^ 2) =
        fun m ↦ ‖uCoeff L u i m‖ ^ 2 * ‖L.vec m‖ ^ 2 -
          2 * ⟪‖uCoeff L u i m‖ ^ 2 • (-L.vec m), c₀⟫ + ‖uCoeff L u i m‖ ^ 2 * ‖c₀‖ ^ 2 :=
      funext fun m ↦ by
        simp only [norm_sub_sq_real, norm_neg, inner_smul_left, conj_trivial]
        rw [real_inner_comm]; ring
    have hs_in : Summable (fun m : Fin 2 → ℤ ↦ 2 * ⟪‖uCoeff L u i m‖ ^ 2 • (-L.vec m), c₀⟫) :=
      ((ContinuousLinearMap.summable (innerSL ℝ c₀) (hs1 i)).mul_left 2).congr fun m ↦ by
        simp [real_inner_comm]
    have hmap : ⟪∑' m : Fin 2 → ℤ, ‖uCoeff L u i m‖ ^ 2 • (-L.vec m), c₀⟫ =
        ∑' m : Fin 2 → ℤ, ⟪‖uCoeff L u i m‖ ^ 2 • (-L.vec m), c₀⟫ := by
      rw [real_inner_comm]
      simpa [real_inner_comm] using
        (innerSL ℝ c₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).map_tsum (hs1 i)
    rw [hpt, ((hs2 i).sub hs_in).tsum_add ((hs0 i).mul_right _), (hs2 i).tsum_sub hs_in,
      tsum_mul_left, tsum_mul_right, hmap]
  have hnonneg : 0 ≤ ∑ i : n, ∑' m : Fin 2 → ℤ, ‖uCoeff L u i m‖ ^ 2 * ‖-L.vec m - c₀‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ tsum_nonneg fun m ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  simp_rw [hdev, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    ← sum_inner, ← wannierCenter_def, ← wannierSecondMoment_def, hmass_sum, one_mul] at hnonneg
  dsimp only [c₀] at hnonneg
  rw [real_inner_self_eq_norm_sq] at hnonneg
  rw [wannierVariance_def]; linarith

end WannierMoments

/-! ### 2. Helmholtz--Hodge Variance Decomposition (`lem:var`) -/

section VarianceDecomp

private lemma intAdd (L : Lattice2D) {u v : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : IntegrableOn u L.recCell) (hv : IntegrableOn v L.recCell) :
    IntegrableOn (fun k ↦ u k + v k) L.recCell := funext (Pi.add_apply u v) ▸ hu.add hv

private lemma intNeg (L : Lattice2D) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : IntegrableOn u L.recCell) : IntegrableOn (fun k ↦ -u k) L.recCell :=
  funext (Pi.neg_apply u) ▸ hu.neg

private lemma cont_kDerivX {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (kDerivX f) := (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma cont_kDerivY {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (kDerivY f) := (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma cont_grad2D {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (grad2D f) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
    (continuous_pi (Fin.forall_fin_two.2 ⟨cont_kDerivX hf, cont_kDerivY hf⟩))

private lemma cont_perpGrad2D {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (perpGrad2D f) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
    (continuous_pi (Fin.forall_fin_two.2 ⟨cont_kDerivY hf, (cont_kDerivX hf).neg⟩))

private lemma integral_re_I_dotProduct (L : Lattice2D) {n : Type*} [Fintype n]
    {u d : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hu : Continuous u) (hd : Continuous d) :
    (Complex.I * ∫ k in L.recCell, star (u k) ⬝ᵥ d k).re =
      ∫ k in L.recCell, (Complex.I * (star (u k) ⬝ᵥ d k)).re := by
  have hc : Continuous (fun k ↦ Complex.I * (star (u k) ⬝ᵥ d k)) := by
    change Continuous (fun k ↦ Complex.I * ∑ i : n, star (u k i) * d k i); fun_prop
  have hre := Complex.reCLM.integral_comp_comm (intRec L hc)
  change (∫ x in L.recCell, (Complex.I * (star (u x) ⬝ᵥ d x)).re) =
    (∫ x in L.recCell, Complex.I * (star (u x) ⬝ᵥ d x)).re at hre
  rw [← integral_const_mul, ← hre]

private lemma integrableOn_projDerivSq {L : Lattice2D} {n : Type*} [Fintype n]
    (M : BlochBandModel L n) {u : EuclideanSpace ℝ (Fin 2) → n → ℂ}
    (hu_an : AnalyticOnNhd ℝ u Set.univ) :
    IntegrableOn (fun k ↦
      (star (kDerivX M.projector k *ᵥ u k) ⬝ᵥ (kDerivX M.projector k *ᵥ u k)).re +
        (star (kDerivY M.projector k *ᵥ u k) ⬝ᵥ (kDerivY M.projector k *ᵥ u k)).re)
      L.recCell := by
  have hpx := (analyticOnNhd_kDerivX M.projector_analyticOnNhd).continuous
  have hpy := (analyticOnNhd_kDerivY M.projector_analyticOnNhd).continuous
  have hu' := hu_an.continuous
  refine intRec L ?_
  change Continuous fun k ↦
    (∑ i : n, star (∑ j : n, kDerivX M.projector k i j * u k j) *
      (∑ j : n, kDerivX M.projector k i j * u k j)).re +
    (∑ i : n, star (∑ j : n, kDerivY M.projector k i j * u k j) *
      (∑ j : n, kDerivY M.projector k i j * u k j)).re
  fun_prop

private lemma analyticOnNhd_berryConnComp {n : Type*} [Fintype n]
    {u d : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hu : AnalyticOnNhd ℝ u Set.univ)
    (hd : AnalyticOnNhd ℝ d Set.univ) :
    AnalyticOnNhd ℝ (fun k ↦ (Complex.I * (star (u k) ⬝ᵥ d k)).re) Set.univ := fun k hk ↦ by
  have hsum : (fun x ↦ Complex.I * (star (u x) ⬝ᵥ d x)) =
      fun x ↦ ∑ i : n, Complex.I * ((Complex.conjCLE (u x i)) * d x i) := by
    ext x; simp only [dotProduct, Pi.star_apply, Finset.mul_sum]; rfl
  have hdot : AnalyticAt ℝ (fun x ↦ Complex.I * (star (u x) ⬝ᵥ d x)) k := by
    rw [hsum]
    refine Finset.analyticAt_fun_sum _ fun i _ ↦ analyticAt_const.mul ?_
    exact (((Complex.conjCLE : ℂ →L[ℝ] ℂ).analyticAt _).comp
      ((analyticOnNhd_comp hu i) k hk)).mul ((analyticOnNhd_comp hd i) k hk)
  exact (Complex.reCLM.analyticAt _).comp hdot

private lemma analyticOnNhd_berryConnection {n : Type*} [Fintype n]
    {u : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hu : AnalyticOnNhd ℝ u Set.univ) :
    AnalyticOnNhd ℝ (berryConnection u) Set.univ := fun k hk ↦ by
  have hx := analyticOnNhd_berryConnComp hu (analyticOnNhd_kDerivX hu)
  have hy := analyticOnNhd_berryConnComp hu (analyticOnNhd_kDerivY hu)
  have hvec : berryConnection u = fun x ↦
      berryConnectionX u x • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) +
        berryConnectionY u x • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) := by
    ext x i; fin_cases i <;> simp
  rw [hvec, show berryConnectionX u = _ from funext fun x ↦ berryConnectionX_def u x,
    show berryConnectionY u = _ from funext fun x ↦ berryConnectionY_def u x]
  exact ((hx k hk).smul analyticAt_const).add ((hy k hk).smul analyticAt_const)

private lemma isReciprocalPeriodic_berryConnection {L : Lattice2D} {n : Type*} [Fintype n]
    {u : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hu : L.IsReciprocalPeriodic u) :
    L.IsReciprocalPeriodic (berryConnection u) := fun k m ↦ by
  ext i; fin_cases i <;> simp [berryConnectionX_def, berryConnectionY_def, hu k m,
    hu.kDerivX k m, hu.kDerivY k m]

/-- The divergence-free Helmholtz potential `Φ` of `berryConnection u` solves
`Δ Φ = -Ω_{xy}` (`eq:divless`). -/
theorem laplacian2D_divFreePotential_eq_neg_berryCurvatureXY {L : Lattice2D} {n : Type*}
    [Fintype n] {M : BlochBandModel L n} {u : EuclideanSpace ℝ (Fin 2) → n → ℂ}
    (hu : IsPeriodicAnalyticBlochFrame M u) (k : EuclideanSpace ℝ (Fin 2)) :
    laplacian2D (helmholtzDivFreePotential L (berryConnection u)) k = -berryCurvatureXY M k := by
  obtain ⟨hu_an, hu_per, hu_frame⟩ := (isPeriodicAnalyticBlochFrame_iff M u).mp hu
  have hdec := helmholtz_hodge_decomposition L (analyticOnNhd_berryConnection hu_an)
    (isReciprocalPeriodic_berryConnection hu_per)
  rw [hdec.2.2.2.2.1.2 k, berryCurvatureXY_eq_curl2D_berryConnection M isOpen_univ
    (hu_an.contDiff (n := 2)).contDiffOn hu_frame (Set.mem_univ k)]

private lemma kDerivX_kDerivY_comm_real {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 2 u)
    (k : EuclideanSpace ℝ (Fin 2)) : kDerivX (kDerivY u) k = kDerivY (kDerivX u) k := by
  have hfd := ((contDiff_succ_iff_fderiv.1 hu).2.2).differentiable one_ne_zero
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hxy : kDerivX (kDerivY u) k = fderiv ℝ (fderiv ℝ u) k e₀ e₁ := congrArg (fun T ↦ T e₀)
    ((ContinuousLinearMap.apply ℝ ℝ e₁).hasFDerivAt.comp k (hfd k).hasFDerivAt).fderiv
  have hyx : kDerivY (kDerivX u) k = fderiv ℝ (fderiv ℝ u) k e₁ e₀ := congrArg (fun T ↦ T e₁)
    ((ContinuousLinearMap.apply ℝ ℝ e₀).hasFDerivAt.comp k (hfd k).hasFDerivAt).fderiv
  rw [hxy, hyx]
  exact (hu.contDiffAt.isSymmSndFDerivAt (by simp)).eq e₀ e₁

private lemma orthog_grad_perpGrad_of_c2 (L : Lattice2D)
    {ψ Φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : ContDiff ℝ 2 ψ) (hψ_per : L.IsReciprocalPeriodic ψ)
    (hΦ : ContDiff ℝ 2 Φ) (hΦ_per : L.IsReciprocalPeriodic Φ) :
    ∫ k in L.recCell, ⟪-grad2D ψ k, perpGrad2D Φ k⟫ = 0 := by
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hΦx : ContDiff ℝ 1 (kDerivX Φ) :=
    ((contDiff_succ_iff_fderiv.1 hΦ).2.2).clm_apply contDiff_const
  have hΦy : ContDiff ℝ 1 (kDerivY Φ) :=
    ((contDiff_succ_iff_fderiv.1 hΦ).2.2).clm_apply contDiff_const
  let f₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun k ↦ -(kDerivX ψ k * kDerivY Φ k)
  let f₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun k ↦ kDerivY ψ k * kDerivX Φ k
  have hinner : (fun k ↦ ⟪-grad2D ψ k, perpGrad2D Φ k⟫) = fun k ↦ f₁ k + f₂ k := by
    ext k; simp [f₁, f₂, PiLp.inner_apply, Fin.sum_univ_two]; ring
  rw [hinner, integral_add (f := f₁) (g := f₂)
      (intNeg L (intRec L ((cont_kDerivX hψ1).mul hΦy.continuous)))
      (intRec L ((cont_kDerivY hψ1).mul hΦx.continuous)),
    integral_neg (f := fun k ↦ kDerivX ψ k * kDerivY Φ k)]
  have hx' : ∫ k in L.recCell, kDerivX ψ k * kDerivY Φ k =
      -∫ k in L.recCell, kDerivX (kDerivY Φ) k * ψ k := by
    simpa [mul_comm] using integral_recCell_mul_kDerivX L hΦy hΦ_per.kDerivY hψ1 hψ_per
  have hy' : ∫ k in L.recCell, kDerivY ψ k * kDerivX Φ k =
      -∫ k in L.recCell, kDerivY (kDerivX Φ) k * ψ k := by
    simpa [mul_comm] using integral_recCell_mul_kDerivY L hΦx hΦ_per.kDerivX hψ1 hψ_per
  have hcomm : (∫ k in L.recCell, kDerivX (kDerivY Φ) k * ψ k) =
      ∫ k in L.recCell, kDerivY (kDerivX Φ) k * ψ k :=
    integral_congr_ae (.of_forall fun k ↦ by dsimp only; rw [kDerivX_kDerivY_comm_real hΦ k])
  dsimp only [f₂]; linarith

private lemma orthog_grad_const_of_c1 (L : Lattice2D) {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hψ_per : L.IsReciprocalPeriodic ψ) (h : EuclideanSpace ℝ (Fin 2)) :
    (∫ k in L.recCell, ⟪-grad2D ψ k, h⟫ = 0) ∧ (∫ k in L.recCell, ⟪perpGrad2D ψ k, h⟫ = 0) := by
  have hxc := cont_kDerivX hψ; have hyc := cont_kDerivY hψ
  have hx0 := integral_recCell_kDerivX_eq_zero L hψ hψ_per
  have hy0 := integral_recCell_kDerivY_eq_zero L hψ hψ_per
  refine ⟨?_, ?_⟩
  · have heq : (fun k ↦ ⟪-grad2D ψ k, h⟫) =
        fun k ↦ -(h 0) * kDerivX ψ k + -(h 1) * kDerivY ψ k := by
      ext k; simp [PiLp.inner_apply, Fin.sum_univ_two]; ring
    rw [heq, integral_add (f := fun k ↦ -(h 0) * kDerivX ψ k) (g := fun k ↦ -(h 1) * kDerivY ψ k)
        (intRec L (hxc.const_mul _)) (intRec L (hyc.const_mul _)),
      integral_const_mul, integral_const_mul, hx0, hy0, mul_zero, mul_zero, add_zero]
  · have heq : (fun k ↦ ⟪perpGrad2D ψ k, h⟫) =
        fun k ↦ h 0 * kDerivY ψ k + -(h 1) * kDerivX ψ k := by
      ext k; simp [PiLp.inner_apply, Fin.sum_univ_two]
    rw [heq, integral_add (f := fun k ↦ h 0 * kDerivY ψ k) (g := fun k ↦ -(h 1) * kDerivX ψ k)
        (intRec L (hyc.const_mul _)) (intRec L (hxc.const_mul _)),
      integral_const_mul, integral_const_mul, hy0, hx0, mul_zero, mul_zero, add_zero]

private lemma norm_sq_kDeriv_eq_projector_add {n : Type*} [Fintype n]
    {P_k : Matrix n n ℂ} {u_k : n → ℂ} {a : ℝ}
    (hP_ort : star u_k ⬝ᵥ (P_k *ᵥ u_k) = 0) (hu_norm : star u_k ⬝ᵥ u_k = 1) :
    (star (P_k *ᵥ u_k - (Complex.I * (a : ℂ)) • u_k) ⬝ᵥ
      (P_k *ᵥ u_k - (Complex.I * (a : ℂ)) • u_k)).re =
      (star (P_k *ᵥ u_k) ⬝ᵥ (P_k *ᵥ u_k)).re + a ^ 2 := by
  have hP_ort' : star (P_k *ᵥ u_k) ⬝ᵥ u_k = 0 := by
    simpa [dotProduct, mul_comm] using congrArg star hP_ort
  have hdot : star (P_k *ᵥ u_k - (Complex.I * (a : ℂ)) • u_k) ⬝ᵥ
      (P_k *ᵥ u_k - (Complex.I * (a : ℂ)) • u_k) =
      star (P_k *ᵥ u_k) ⬝ᵥ (P_k *ᵥ u_k) + ((a ^ 2 : ℝ) : ℂ) := by
    simp only [star_sub, sub_dotProduct, dotProduct_sub, star_smul, smul_dotProduct,
      dotProduct_smul, hP_ort, hP_ort', hu_norm, star_mul', Complex.star_def, Complex.conj_I,
      Complex.conj_ofReal, smul_eq_mul, mul_zero, sub_zero, zero_sub, mul_one]
    push_cast; linear_combination (-((a : ℂ) ^ 2)) * Complex.I_sq
  rw [hdot, Complex.add_re, Complex.ofReal_re]

/-- Wannier moment and variance decomposition (`lem:var`, `eq:mean2`, `eq:varr2`, `eq:ap3`,
`eq:varr`) for a real-analytic periodic Bloch frame solving the Pfaffian Berry transport system
with Helmholtz-decomposed Berry connection `A = -∇ψ + ∇⊥Φ + h`. -/
theorem wannierMoments_of_helmholtz_decomp {L : Lattice2D} {n : Type*} [Fintype n]
    (M : BlochBandModel L n) {ψ Φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ_cd : ContDiff ℝ 2 ψ) (hψ_per : L.IsReciprocalPeriodic ψ)
    (hΦ_cd : ContDiff ℝ 2 Φ) (hΦ_per : L.IsReciprocalPeriodic Φ)
    (h : EuclideanSpace ℝ (Fin 2)) {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hA : ∀ k, A k = -grad2D ψ k + perpGrad2D Φ k + h)
    {u : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hu_an : AnalyticOnNhd ℝ u Set.univ)
    (hu_per : L.IsReciprocalPeriodic u) (hu_frame : IsBlochFrame M u Set.univ)
    (hu_bt : HasBerryTransport M A u Set.univ) :
    wannierCenter L u = h ∧
      wannierSecondMoment L u = (L.cellArea / (2 * Real.pi) ^ 2) * ∫ k in L.recCell,
        ((star (kDerivX M.projector k *ᵥ u k) ⬝ᵥ (kDerivX M.projector k *ᵥ u k)).re +
          (star (kDerivY M.projector k *ᵥ u k) ⬝ᵥ (kDerivY M.projector k *ᵥ u k)).re +
          ‖A k‖ ^ 2) ∧
      (L.cellArea / (2 * Real.pi) ^ 2) * ∫ k in L.recCell, ‖A k‖ ^ 2 =
        (L.cellArea / (2 * Real.pi) ^ 2) *
          ((∫ k in L.recCell, ‖grad2D ψ k‖ ^ 2) + ∫ k in L.recCell, ‖grad2D Φ k‖ ^ 2) +
          ‖h‖ ^ 2 ∧
      wannierVariance L u = (L.cellArea / (2 * Real.pi) ^ 2) * ∫ k in L.recCell,
        ((star (kDerivX M.projector k *ᵥ u k) ⬝ᵥ (kDerivX M.projector k *ᵥ u k)).re +
          (star (kDerivY M.projector k *ᵥ u k) ⬝ᵥ (kDerivY M.projector k *ᵥ u k)).re +
          ‖grad2D ψ k‖ ^ 2 + ‖grad2D Φ k‖ ^ 2) := by
  have hu_frame' := (isBlochFrame_iff M u Set.univ).mp hu_frame
  have hbt' := (hasBerryTransport_iff M A u Set.univ).mp hu_bt
  have hbc_eq : ∀ k, berryConnection u k = A k := fun k ↦
    berryConnection_eq_of_hasBerryTransport M hu_bt (Set.mem_univ k)
      (hu_frame' k (Set.mem_univ k)).1 (hu_frame' k (Set.mem_univ k)).2
  have hψ1 : ContDiff ℝ 1 ψ := hψ_cd.of_le (by norm_num)
  have hΦ1 : ContDiff ℝ 1 Φ := hΦ_cd.of_le (by norm_num)
  have hgc := cont_grad2D hψ1; have hpc := cont_perpGrad2D hΦ1
  have hAc : Continuous A := (funext hA) ▸ (hgc.neg.add hpc).add continuous_const
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have harea : L.cellArea ≠ 0 := L.cellArea_pos.ne'
  have hmean : wannierCenter L u = h := by
    rw [wannierCenter_eq_wannierCenterIntegral hu_an hu_per, wannierCenterIntegral_def]
    have hint_c : ∀ p q : EuclideanSpace ℝ (Fin 2) → ℝ, Continuous p → Continuous q →
        (∫ k in L.recCell, p k = 0) → (∫ k in L.recCell, q k = 0) → ∀ c : ℝ,
        ∫ k in L.recCell, (p k + q k + c) = ((2 * Real.pi) ^ 2 / L.cellArea) * c :=
      fun p q hp hq ip iq c ↦ by
        rw [integral_add (f := fun k ↦ p k + q k) (g := fun _ ↦ c)
            (intAdd L (intRec L hp) (intRec L hq)) (intRec L continuous_const),
          integral_add (intRec L hp) (intRec L hq), ip, iq, zero_add, zero_add,
          integral_recCell_const, smul_eq_mul]
    have hx_int : (Complex.I * ∫ k in L.recCell, star (u k) ⬝ᵥ kDerivX u k).re =
        ((2 * Real.pi) ^ 2 / L.cellArea) * h 0 := by
      rw [integral_re_I_dotProduct L hu_an.continuous (analyticOnNhd_kDerivX hu_an).continuous]
      have hcon : ∫ k in L.recCell, (Complex.I * (star (u k) ⬝ᵥ kDerivX u k)).re =
          ∫ k in L.recCell, (-kDerivX ψ k + kDerivY Φ k + h 0) :=
        integral_congr_ae (.of_forall fun k ↦ by
          dsimp only; rw [← berryConnectionX_def, ← berryConnection_apply_zero, hbc_eq k, hA k]
          simp)
      rw [hcon]; exact hint_c _ _ (cont_kDerivX hψ1).neg (cont_kDerivY hΦ1)
        (by
          simp only [Pi.neg_apply]
          rw [integral_neg, integral_recCell_kDerivX_eq_zero L hψ1 hψ_per, neg_zero])
        (integral_recCell_kDerivY_eq_zero L hΦ1 hΦ_per) (h 0)
    have hy_int : (Complex.I * ∫ k in L.recCell, star (u k) ⬝ᵥ kDerivY u k).re =
        ((2 * Real.pi) ^ 2 / L.cellArea) * h 1 := by
      rw [integral_re_I_dotProduct L hu_an.continuous (analyticOnNhd_kDerivY hu_an).continuous]
      have hcon : ∫ k in L.recCell, (Complex.I * (star (u k) ⬝ᵥ kDerivY u k)).re =
          ∫ k in L.recCell, (-kDerivY ψ k + -kDerivX Φ k + h 1) :=
        integral_congr_ae (.of_forall fun k ↦ by
          dsimp only; rw [← berryConnectionY_def, ← berryConnection_apply_one, hbc_eq k, hA k]
          simp)
      rw [hcon]; exact hint_c _ _ (cont_kDerivY hψ1).neg (cont_kDerivX hΦ1).neg
        (by
          simp only [Pi.neg_apply]
          rw [integral_neg, integral_recCell_kDerivY_eq_zero L hψ1 hψ_per, neg_zero])
        (by
          simp only [Pi.neg_apply]
          rw [integral_neg, integral_recCell_kDerivX_eq_zero L hΦ1 hΦ_per, neg_zero]) (h 1)
    ext i; fin_cases i
    · change (L.cellArea / (2 * Real.pi) ^ 2) *
        (Complex.I * ∫ k in L.recCell, star (u k) ⬝ᵥ kDerivX u k).re = h 0
      rw [hx_int]; field_simp
    · change (L.cellArea / (2 * Real.pi) ^ 2) *
        (Complex.I * ∫ k in L.recCell, star (u k) ⬝ᵥ kDerivY u k).re = h 1
      rw [hy_int]; field_simp
  have hvar2 : wannierSecondMoment L u = (L.cellArea / (2 * Real.pi) ^ 2) * ∫ k in L.recCell,
      ((star (kDerivX M.projector k *ᵥ u k) ⬝ᵥ (kDerivX M.projector k *ᵥ u k)).re +
        (star (kDerivY M.projector k *ᵥ u k) ⬝ᵥ (kDerivY M.projector k *ᵥ u k)).re +
        ‖A k‖ ^ 2) := by
    rw [wannierSecondMoment_eq_wannierSecondMomentIntegral hu_an hu_per,
      wannierSecondMomentIntegral_def]
    congr 1; refine integral_congr_ae (.of_forall fun k ↦ ?_); dsimp only
    obtain ⟨_, hx_bt, hy_bt⟩ := hbt' k (Set.mem_univ k)
    obtain ⟨hu_eig, hu_norm⟩ := hu_frame' k (Set.mem_univ k)
    have hu_proj := (M.mulVec_eq_smul_iff_projector_mulVec_eq k (u k)).mp hu_eig
    rw [hx_bt, hy_bt,
      norm_sq_kDeriv_eq_projector_add (dotProduct_star_kDerivX_projector_eq_zero M k hu_proj)
        hu_norm,
      norm_sq_kDeriv_eq_projector_add (dotProduct_star_kDerivY_projector_eq_zero M k hu_proj)
        hu_norm,
      show ‖A k‖ ^ 2 = (A k 0) ^ 2 + (A k 1) ^ 2 by
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]]
    ring
  have ig : IntegrableOn (fun k ↦ ‖grad2D ψ k‖ ^ 2) L.recCell :=
    intRec L (show Continuous fun k ↦ ‖grad2D ψ k‖ ^ 2 from hgc.norm.pow 2)
  have iΦ : IntegrableOn (fun k ↦ ‖grad2D Φ k‖ ^ 2) L.recCell :=
    intRec L (show Continuous fun k ↦ ‖grad2D Φ k‖ ^ 2 from (cont_grad2D hΦ1).norm.pow 2)
  have hap3 : (L.cellArea / (2 * Real.pi) ^ 2) * ∫ k in L.recCell, ‖A k‖ ^ 2 =
      (L.cellArea / (2 * Real.pi) ^ 2) *
        ((∫ k in L.recCell, ‖grad2D ψ k‖ ^ 2) + ∫ k in L.recCell, ‖grad2D Φ k‖ ^ 2) + ‖h‖ ^ 2 := by
    have hpt : (fun k ↦ ‖A k‖ ^ 2) = fun k ↦
        (‖grad2D ψ k‖ ^ 2 + ‖perpGrad2D Φ k‖ ^ 2 + ‖h‖ ^ 2) +
          (2 * ⟪-grad2D ψ k, perpGrad2D Φ k⟫ + 2 * ⟪-grad2D ψ k, h⟫ +
            2 * ⟪perpGrad2D Φ k, h⟫) := by
      ext k; rw [hA k]
      simp only [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_two, Real.norm_eq_abs,
        sq_abs, RCLike.inner_apply, conj_trivial, PiLp.add_apply, PiLp.neg_apply]; ring
    have ip : IntegrableOn (fun k ↦ ‖perpGrad2D Φ k‖ ^ 2) L.recCell :=
      intRec L (show Continuous fun k ↦ ‖perpGrad2D Φ k‖ ^ 2 from hpc.norm.pow 2)
    have ih : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ ‖h‖ ^ 2) L.recCell :=
      intRec L continuous_const
    have i12 : IntegrableOn (fun k ↦ 2 * ⟪-grad2D ψ k, perpGrad2D Φ k⟫) L.recCell :=
      intRec L ((Continuous.inner (𝕜 := ℝ) hgc.neg hpc).const_mul 2)
    have i13 : IntegrableOn (fun k ↦ 2 * ⟪-grad2D ψ k, h⟫) L.recCell :=
      intRec L ((Continuous.inner (𝕜 := ℝ) hgc.neg continuous_const).const_mul 2)
    have i23 : IntegrableOn (fun k ↦ 2 * ⟪perpGrad2D Φ k, h⟫) L.recCell :=
      intRec L ((Continuous.inner (𝕜 := ℝ) hpc continuous_const).const_mul 2)
    have hintA : ∫ k in L.recCell, ‖A k‖ ^ 2 =
        (∫ k in L.recCell, ‖grad2D ψ k‖ ^ 2) + (∫ k in L.recCell, ‖grad2D Φ k‖ ^ 2) +
          ((2 * Real.pi) ^ 2 / L.cellArea) * ‖h‖ ^ 2 := by
      rw [hpt, integral_add (intAdd L (intAdd L ig ip) ih) (intAdd L (intAdd L i12 i13) i23),
        integral_add (intAdd L ig ip) ih, integral_add ig ip,
        integral_add (intAdd L i12 i13) i23, integral_add i12 i13,
        integral_const_mul, integral_const_mul, integral_const_mul,
        orthog_grad_perpGrad_of_c2 L hψ_cd hψ_per hΦ_cd hΦ_per,
        (orthog_grad_const_of_c1 L hψ1 hψ_per h).1, (orthog_grad_const_of_c1 L hΦ1 hΦ_per h).2,
        integral_recCell_const, smul_eq_mul]
      simp_rw [norm_sq_perpGrad2D]; ring
    rw [hintA]; field_simp
  have hvar : wannierVariance L u = (L.cellArea / (2 * Real.pi) ^ 2) * ∫ k in L.recCell,
      ((star (kDerivX M.projector k *ᵥ u k) ⬝ᵥ (kDerivX M.projector k *ᵥ u k)).re +
        (star (kDerivY M.projector k *ᵥ u k) ⬝ᵥ (kDerivY M.projector k *ᵥ u k)).re +
        ‖grad2D ψ k‖ ^ 2 + ‖grad2D Φ k‖ ^ 2) := by
    have iP := integrableOn_projDerivSq M hu_an
    have iA : IntegrableOn (fun k ↦ ‖A k‖ ^ 2) L.recCell :=
      intRec L (show Continuous fun k ↦ ‖A k‖ ^ 2 from hAc.norm.pow 2)
    have hassoc : (fun k ↦
        (star (kDerivX M.projector k *ᵥ u k) ⬝ᵥ (kDerivX M.projector k *ᵥ u k)).re +
          (star (kDerivY M.projector k *ᵥ u k) ⬝ᵥ (kDerivY M.projector k *ᵥ u k)).re +
          ‖grad2D ψ k‖ ^ 2 + ‖grad2D Φ k‖ ^ 2) = fun k ↦
        ((star (kDerivX M.projector k *ᵥ u k) ⬝ᵥ (kDerivX M.projector k *ᵥ u k)).re +
          (star (kDerivY M.projector k *ᵥ u k) ⬝ᵥ (kDerivY M.projector k *ᵥ u k)).re) +
          (‖grad2D ψ k‖ ^ 2 + ‖grad2D Φ k‖ ^ 2) := funext fun k ↦ by ring
    rw [wannierVariance_def, hvar2, hmean, integral_add iP iA, mul_add, hap3,
      hassoc, integral_add iP (intAdd L ig iΦ), integral_add ig iΦ, mul_add]
    ring
  exact ⟨hmean, hvar2, hap3, hvar⟩

/-- Helmholtz--Hodge Wannier moment and variance decomposition corollary for any global
real-analytic periodic Bloch frame `u`. -/
theorem wannierMoments_helmholtz {L : Lattice2D} {n : Type*} [Fintype n]
    (M : BlochBandModel L n) {u : EuclideanSpace ℝ (Fin 2) → n → ℂ}
    (hu : IsPeriodicAnalyticBlochFrame M u) :
    let ψ := helmholtzCurlFreePotential L (berryConnection u)
    let Φ := helmholtzDivFreePotential L (berryConnection u)
    let h := helmholtzHarmonicPart L (berryConnection u)
    wannierCenter L u = h ∧
      wannierSecondMoment L u = (L.cellArea / (2 * Real.pi) ^ 2) * ∫ k in L.recCell,
        ((star (kDerivX M.projector k *ᵥ u k) ⬝ᵥ (kDerivX M.projector k *ᵥ u k)).re +
          (star (kDerivY M.projector k *ᵥ u k) ⬝ᵥ (kDerivY M.projector k *ᵥ u k)).re +
          ‖berryConnection u k‖ ^ 2) ∧
      (L.cellArea / (2 * Real.pi) ^ 2) * ∫ k in L.recCell, ‖berryConnection u k‖ ^ 2 =
        (L.cellArea / (2 * Real.pi) ^ 2) *
          ((∫ k in L.recCell, ‖grad2D ψ k‖ ^ 2) + ∫ k in L.recCell, ‖grad2D Φ k‖ ^ 2) +
          ‖h‖ ^ 2 ∧
      wannierVariance L u = (L.cellArea / (2 * Real.pi) ^ 2) * ∫ k in L.recCell,
        ((star (kDerivX M.projector k *ᵥ u k) ⬝ᵥ (kDerivX M.projector k *ᵥ u k)).re +
          (star (kDerivY M.projector k *ᵥ u k) ⬝ᵥ (kDerivY M.projector k *ᵥ u k)).re +
          ‖grad2D ψ k‖ ^ 2 + ‖grad2D Φ k‖ ^ 2) := by
  obtain ⟨hu_an, hu_per, hu_frame⟩ := (isPeriodicAnalyticBlochFrame_iff M u).mp hu
  have hdec := helmholtz_hodge_decomposition L (analyticOnNhd_berryConnection hu_an)
    (isReciprocalPeriodic_berryConnection hu_per)
  exact wannierMoments_of_helmholtz_decomp M (hdec.1.1.contDiff (n := 2)) hdec.2.1.1
    (hdec.1.2.contDiff (n := 2)) hdec.2.1.2 _ hdec.2.2.2.1 hu_an hu_per hu_frame
    (hasBerryTransport_of_isBlochFrame M isOpen_univ
      (fun k hk ↦ (hu_an k hk).differentiableAt) hu_frame)

end VarianceDecomp

/-! ### 3. Admissible Periodic-Preserving Gauge Phases (`lem:phi`) -/

section AdmissibleGauge

private lemma exists_int_mul_two_pi_of_exp_neg_I_eq {a b : ℝ}
    (h : Complex.exp (-Complex.I * (a : ℂ)) = Complex.exp (-Complex.I * (b : ℂ))) :
    ∃ l : ℤ, a - b = (l : ℝ) * (2 * Real.pi) := by
  obtain ⟨n₀, hn₀⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hI2 : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I]; ring
  have hterm : Complex.I * ((n₀ : ℂ) * (2 * Real.pi * Complex.I)) =
      ((-(n₀ : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
    push_cast; linear_combination ((n₀ : ℂ) * (2 * (Real.pi : ℂ))) * Complex.I_sq
  have hre := congrArg (fun z : ℂ ↦ (Complex.I * z).re) hn₀
  rw [← mul_assoc, hI2, one_mul, Complex.ofReal_re, mul_add, ← mul_assoc, hI2, one_mul,
    hterm, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re] at hre
  exact ⟨-n₀, by push_cast; linarith⟩

/-- Classification of continuous periodic-preserving gauge phases (`lem:phi`): if `u` is
$\Lambda^*$-periodic and pointwise normalized, `φ : ℝ² → ℝ` is continuous, and
`gaugeTransform φ u` is $\Lambda^*$-periodic, then `φ(k) = ⟪L.vec R₀, k⟫ + f(k)` for some
direct lattice vector `R₀ ∈ ℤ²` and $\Lambda^*$-periodic `f`. -/
theorem admissibleGaugeTransform_form {L : Lattice2D} {n : Type*} [Fintype n]
    {u : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hu_per : L.IsReciprocalPeriodic u)
    (hu_norm : ∀ k, star (u k) ⬝ᵥ u k = 1) {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ_cont : Continuous φ) (hgu_per : L.IsReciprocalPeriodic (gaugeTransform φ u)) :
    ∃ R₀ : Fin 2 → ℤ, ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ,
      L.IsReciprocalPeriodic f ∧ ∀ k, φ k = ⟪L.vec R₀, k⟫ + f k := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hz : ∀ (m : Fin 2 → ℤ) (k : EuclideanSpace ℝ (Fin 2)),
      ∃ l : ℤ, (φ (k + L.recVec m) - φ k) / (2 * Real.pi) = (l : ℝ) := fun m k ↦ by
    have hgu := hgu_per k m
    rw [gaugeTransform_def, gaugeTransform_def, hu_per k m] at hgu
    have hdot := congrArg (fun v ↦ star (u k) ⬝ᵥ v) hgu
    simp only [dotProduct_smul, hu_norm k, smul_eq_mul, mul_one] at hdot
    obtain ⟨l, hl⟩ := exists_int_mul_two_pi_of_exp_neg_I_eq hdot
    exact ⟨l, by rw [hl]; field_simp⟩
  have hconst : ∀ m : Fin 2 → ℤ, ∃ l : ℤ, ∀ k : EuclideanSpace ℝ (Fin 2),
      φ (k + L.recVec m) - φ k = 2 * Real.pi * (l : ℝ) := fun m ↦ by
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun k ↦ (φ (k + L.recVec m) - φ k) / (2 * Real.pi)
    have hg_cont : Continuous g :=
      ((hφ_cont.comp (continuous_id.add continuous_const)).sub hφ_cont).div_const _
    obtain ⟨l₀, hl₀⟩ := hz m 0
    let S : Set (EuclideanSpace ℝ (Fin 2)) := g ⁻¹' {(l₀ : ℝ)}
    have hS_eq : S = g ⁻¹' Metric.ball (l₀ : ℝ) (1 / 2) := by
      ext k; simp only [S, Set.mem_preimage, Set.mem_singleton_iff, Metric.mem_ball, Real.dist_eq]
      refine ⟨fun h ↦ by rw [h, sub_self, abs_zero]; norm_num, fun hlt ↦ ?_⟩
      obtain ⟨l, hl⟩ := hz m k
      dsimp only [g] at hlt ⊢; rw [hl] at hlt ⊢
      have h1 : ((-1 : ℤ) : ℝ) < ((l - l₀ : ℤ) : ℝ) := by push_cast; linarith [(abs_lt.mp hlt).1]
      have h2 : ((l - l₀ : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [(abs_lt.mp hlt).2]
      have heq : l = l₀ := by have := Int.cast_lt.mp h1; have := Int.cast_lt.mp h2; omega
      rw [heq]
    have hSuniv : S = Set.univ := IsClopen.eq_univ
      ⟨isClosed_singleton.preimage hg_cont, hS_eq ▸ Metric.isOpen_ball.preimage hg_cont⟩ ⟨0, hl₀⟩
    refine ⟨l₀, fun k ↦ ?_⟩
    have hkmem : k ∈ S := hSuniv ▸ Set.mem_univ k
    have hkS : g k = (l₀ : ℝ) := by simpa [S] using hkmem
    dsimp only [g] at hkS; rw [← hkS]; field_simp
  choose l hl using hconst
  let lHom : (Fin 2 → ℤ) →+ ℤ :=
    { toFun := l
      map_zero' := by
        have h0 := hl 0 0
        simp only [L.recVec_zero, add_zero, sub_self] at h0
        exact Int.cast_injective
          (show ((l 0 : ℤ) : ℝ) = ((0 : ℤ) : ℝ) by
            simpa using (mul_eq_zero.mp h0.symm).resolve_left h2pi)
      map_add' := fun m n ↦ by
        have hmn := hl (m + n) 0; have hm := hl m 0; have hn := hl n (L.recVec m)
        rw [zero_add, L.recVec_add] at hmn; rw [zero_add] at hm
        exact Int.cast_injective (mul_left_cancel₀ h2pi
          (show 2 * Real.pi * ((l (m + n) : ℤ) : ℝ) = 2 * Real.pi * ((l m + l n : ℤ) : ℝ) by
            push_cast; linarith)) }
  let R₀ : Fin 2 → ℤ := ![l ![1, 0], l ![0, 1]]
  have hl_eq : ∀ m : Fin 2 → ℤ, l m = R₀ 0 * m 0 + R₀ 1 * m 1 := fun m ↦ by
    have hm_dec : m = m 0 • ![1, 0] + m 1 • ![0, 1] := by ext i; fin_cases i <;> simp
    have hl0 : l m = lHom m := rfl
    conv_lhs => rw [hl0, hm_dec, map_add, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
    simp only [lHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, R₀, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_id]
    ring
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun k ↦ φ k - ⟪L.vec R₀, k⟫
  refine ⟨R₀, f, fun k m ↦ ?_, fun k ↦ by simp [f]⟩
  have hinner : ⟪L.vec R₀, L.recVec m⟫ = 2 * Real.pi * (l m : ℝ) := by
    rw [L.inner_vec_recVec, hl_eq m]; push_cast; ring
  dsimp only [f]; rw [inner_add_right, hinner]; linarith [hl m k]

/-- Analytic version of `admissibleGaugeTransform_form` (`lem:phi`): when `φ` is real-analytic on
`ℝ²`, the $\Lambda^*$-periodic remainder `f` in `φ(k) = ⟪L.vec R₀, k⟫ + f(k)` is also
real-analytic on `ℝ²`. -/
theorem admissibleGaugeTransform_analytic_form {L : Lattice2D} {n : Type*} [Fintype n]
    {u : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hu_per : L.IsReciprocalPeriodic u)
    (hu_norm : ∀ k, star (u k) ⬝ᵥ u k = 1) {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ_an : AnalyticOnNhd ℝ φ Set.univ) (hgu_per : L.IsReciprocalPeriodic (gaugeTransform φ u)) :
    ∃ R₀ : Fin 2 → ℤ, ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ,
      AnalyticOnNhd ℝ f Set.univ ∧ L.IsReciprocalPeriodic f ∧ ∀ k, φ k = ⟪L.vec R₀, k⟫ + f k := by
  obtain ⟨R₀, f, hf_per, hφ_eq⟩ :=
    admissibleGaugeTransform_form hu_per hu_norm hφ_an.continuous hgu_per
  refine ⟨R₀, f, fun k hk ↦ ?_, hf_per, hφ_eq⟩
  rw [show f = fun x ↦ φ x - (innerSL ℝ (L.vec R₀)) x from
    funext fun x ↦ eq_sub_of_add_eq' (hφ_eq x).symm]
  exact (hφ_an k hk).sub ((innerSL ℝ (L.vec R₀)).analyticAt k)

end AdmissibleGauge

/-! ### 4. Optimal Wannier Gauge and Uniqueness (`thm:opt`) -/

section OptimalGauge

private lemma hasDerivAt_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin 2) → E} {k v : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f k) :
    HasDerivAt (fun t : ℝ ↦ f (k + t • v)) (fderiv ℝ f k v) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ k + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add k
  have hf' : HasFDerivAt f (fderiv ℝ f k) (k + (0 : ℝ) • v) := by
    simpa using hf.hasFDerivAt
  exact hf'.comp_hasDerivAt 0 hline

private lemma gaugeTransform_analyticOnNhd {n : Type*} [Fintype n]
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {u : EuclideanSpace ℝ (Fin 2) → n → ℂ}
    (hφ : AnalyticOnNhd ℝ φ Set.univ) (hu : AnalyticOnNhd ℝ u Set.univ) :
    AnalyticOnNhd ℝ (gaugeTransform φ u) Set.univ := fun k hk ↦ by
  have harg : AnalyticAt ℝ (fun x ↦ -Complex.I * (φ x : ℂ)) k := by
    have h1 : AnalyticAt ℝ (fun x ↦ (φ x : ℂ)) k :=
      (Complex.ofRealCLM.analyticAt (φ k)).comp (hφ k hk)
    exact analyticAt_const.mul h1
  have hexp : AnalyticAt ℝ (fun x ↦ Complex.exp (-Complex.I * (φ x : ℂ))) k :=
    ((AnalyticAt.cexp (analyticAt_id (𝕜 := ℂ))).restrictScalars (𝕜 := ℝ)).comp harg
  rw [show gaugeTransform φ u = (fun x ↦ Complex.exp (-Complex.I * (φ x : ℂ))) • u from
    funext fun x ↦ gaugeTransform_def φ u x]
  exact hexp.smul (hu k hk)

private lemma gaugeTransform_isReciprocalPeriodic {L : Lattice2D} {n : Type*}
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {u : EuclideanSpace ℝ (Fin 2) → n → ℂ}
    (hφ : L.IsReciprocalPeriodic φ) (hu : L.IsReciprocalPeriodic u) :
    L.IsReciprocalPeriodic (gaugeTransform φ u) := fun k m ↦ by
  simp only [gaugeTransform_def, hφ k m, hu k m]

private lemma gaugeTransform_isBlochFrame {L : Lattice2D} {n : Type*} [Fintype n]
    (M : BlochBandModel L n) (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    {u : EuclideanSpace ℝ (Fin 2) → n → ℂ} {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hu : IsBlochFrame M u S) : IsBlochFrame M (gaugeTransform φ u) S := by
  rw [isBlochFrame_iff] at hu ⊢
  intro k hk
  obtain ⟨heig, hnorm⟩ := hu k hk
  refine ⟨by rw [gaugeTransform_def, Matrix.mulVec_smul, heig, smul_comm], ?_⟩
  have hcc : star (Complex.exp (-Complex.I * (φ k : ℂ))) *
      Complex.exp (-Complex.I * (φ k : ℂ)) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; simp
  calc star (gaugeTransform φ u k) ⬝ᵥ gaugeTransform φ u k
      = (star (Complex.exp (-Complex.I * (φ k : ℂ))) *
          Complex.exp (-Complex.I * (φ k : ℂ))) * (star (u k) ⬝ᵥ u k) := by
        simp only [gaugeTransform_def, dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
          star_mul', Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = 1 := by rw [hcc, hnorm, mul_one]

private lemma berryConnection_gaugeTransform {n : Type*} [Fintype n]
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {u : EuclideanSpace ℝ (Fin 2) → n → ℂ}
    {k : EuclideanSpace ℝ (Fin 2)} (hφ : DifferentiableAt ℝ φ k) (hu : DifferentiableAt ℝ u k)
    (hu_norm : star (u k) ⬝ᵥ u k = 1) :
    berryConnection (gaugeTransform φ u) k = berryConnection u k + grad2D φ k := by
  let c : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ Complex.exp (-Complex.I * (φ x : ℂ))
  have hc_diff : DifferentiableAt ℝ c k :=
    ((Complex.ofRealCLM.differentiableAt.comp k hφ).const_mul (-Complex.I)).cexp
  have hgu_diff : DifferentiableAt ℝ (gaugeTransform φ u) k := by
    simpa [show gaugeTransform φ u = fun x ↦ c x • u x from
      funext fun x ↦ gaugeTransform_def φ u x] using hc_diff.smul hu
  have hcc : star (c k) * c k = 1 := by
    dsimp only [c]; rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; simp
  have hdir : ∀ v : EuclideanSpace ℝ (Fin 2),
      (Complex.I * (star (gaugeTransform φ u k) ⬝ᵥ fderiv ℝ (gaugeTransform φ u) k v)).re =
      (Complex.I * (star (u k) ⬝ᵥ fderiv ℝ u k v)).re + fderiv ℝ φ k v := fun v ↦ by
    have hφ_d := hasDerivAt_line (v := v) hφ
    have harg_d : HasDerivAt (fun t : ℝ ↦ -Complex.I * (φ (k + t • v) : ℂ))
        (-Complex.I * (fderiv ℝ φ k v : ℂ)) (0 : ℝ) := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hφ_d).const_mul
        (-Complex.I)
    have hgu_d : HasDerivAt (fun t : ℝ ↦ gaugeTransform φ u (k + t • v))
        (((-Complex.I * (fderiv ℝ φ k v : ℂ)) * c k) • u k + c k • fderiv ℝ u k v) (0 : ℝ) := by
      have hsm := (harg_d.cexp.smul (hasDerivAt_line (v := v) hu)).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ gaugeTransform_def φ u (k + t • v))
      exact hsm.congr_deriv (by simp [c, mul_comm, add_comm])
    have hfdv := (hasDerivAt_line (v := v) hgu_diff).unique hgu_d
    have hdot : star (gaugeTransform φ u k) ⬝ᵥ fderiv ℝ (gaugeTransform φ u) k v =
        -Complex.I * (fderiv ℝ φ k v : ℂ) + star (u k) ⬝ᵥ fderiv ℝ u k v := by
      rw [gaugeTransform_def, hfdv, dotProduct_add, star_smul, smul_dotProduct, dotProduct_smul,
        smul_dotProduct, dotProduct_smul, hu_norm]
      simp only [smul_eq_mul, mul_one]
      dsimp only [c] at hcc ⊢
      calc star (Complex.exp (-Complex.I * (φ k : ℂ))) *
              (-Complex.I * (fderiv ℝ φ k v : ℂ) * Complex.exp (-Complex.I * (φ k : ℂ))) +
            star (Complex.exp (-Complex.I * (φ k : ℂ))) *
              (Complex.exp (-Complex.I * (φ k : ℂ)) * (star (u k) ⬝ᵥ fderiv ℝ u k v))
          = (star (Complex.exp (-Complex.I * (φ k : ℂ))) *
                Complex.exp (-Complex.I * (φ k : ℂ))) * (-Complex.I * (fderiv ℝ φ k v : ℂ)) +
              (star (Complex.exp (-Complex.I * (φ k : ℂ))) *
                Complex.exp (-Complex.I * (φ k : ℂ))) * (star (u k) ⬝ᵥ fderiv ℝ u k v) := by
            ring
        _ = _ := by rw [hcc, one_mul, one_mul]
    rw [hdot, mul_add]
    have hI : Complex.I * (-Complex.I * (fderiv ℝ φ k v : ℂ)) = (fderiv ℝ φ k v : ℂ) := by
      linear_combination -(fderiv ℝ φ k v : ℂ) * Complex.I_sq
    rw [hI, Complex.add_re, Complex.ofReal_re, add_comm]
  ext i; fin_cases i <;> simp [berryConnectionX_def, berryConnectionY_def, kDerivX_def, kDerivY_def,
    hdir]

private lemma kDeriv_projector_norm_sq_eq {L : Lattice2D} {n : Type*} [Fintype n]
    (M : BlochBandModel L n) (k : EuclideanSpace ℝ (Fin 2)) {v₁ v₂ : n → ℂ}
    (hv₁_eig : M.H k *ᵥ v₁ = (M.E k : ℂ) • v₁) (hv₁_norm : star v₁ ⬝ᵥ v₁ = 1)
    (hv₂_eig : M.H k *ᵥ v₂ = (M.E k : ℂ) • v₂) (hv₂_norm : star v₂ ⬝ᵥ v₂ = 1) :
    (star (kDerivX M.projector k *ᵥ v₁) ⬝ᵥ (kDerivX M.projector k *ᵥ v₁)).re =
      (star (kDerivX M.projector k *ᵥ v₂) ⬝ᵥ (kDerivX M.projector k *ᵥ v₂)).re ∧
    (star (kDerivY M.projector k *ᵥ v₁) ⬝ᵥ (kDerivY M.projector k *ᵥ v₁)).re =
      (star (kDerivY M.projector k *ᵥ v₂) ⬝ᵥ (kDerivY M.projector k *ᵥ v₂)).re := by
  obtain ⟨c, hc⟩ := (M.E_simple k).2 v₁ v₂ hv₁_eig hv₂_eig fun h ↦ by simpa [h] using hv₁_norm.symm
  have hscale : ∀ (w : n → ℂ), star (c • w) ⬝ᵥ (c • w) = (star c * c) * (star w ⬝ᵥ w) :=
    fun w ↦ by
      simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcc : star c * c = 1 := by
    have h1 := hv₂_norm
    rw [hc, hscale, hv₁_norm, mul_one] at h1
    exact h1
  have hmat : ∀ A : Matrix n n ℂ,
      star (A *ᵥ v₂) ⬝ᵥ (A *ᵥ v₂) = star (A *ᵥ v₁) ⬝ᵥ (A *ᵥ v₁) := fun A ↦ by
    rw [hc, Matrix.mulVec_smul, hscale, hcc, one_mul]
  exact ⟨congrArg Complex.re (hmat _).symm, congrArg Complex.re (hmat _).symm⟩

private lemma laplacian2D_sub_real {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (k : EuclideanSpace ℝ (Fin 2)) :
    laplacian2D (fun x ↦ f x - g x) k = laplacian2D f k - laplacian2D g k := by
  have hd_sub : ∀ {p q : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)},
      DifferentiableAt ℝ p x → DifferentiableAt ℝ q x →
      fderiv ℝ (fun y ↦ p y - q y) x = fderiv ℝ p x - fderiv ℝ q x := fun hp hq ↦
    (hp.hasFDerivAt.sub hq.hasFDerivAt).fderiv
  have hdx : kDerivX (fun x ↦ f x - g x) = fun x ↦ kDerivX f x - kDerivX g x := funext fun x ↦ by
    rw [kDerivX_def, hd_sub (hf.differentiable (by norm_num) x) (hg.differentiable (by norm_num) x)]
    rfl
  have hdy : kDerivY (fun x ↦ f x - g x) = fun x ↦ kDerivY f x - kDerivY g x := funext fun x ↦ by
    rw [kDerivY_def, hd_sub (hf.differentiable (by norm_num) x) (hg.differentiable (by norm_num) x)]
    rfl
  have hdxf := ((contDiff_succ_iff_fderiv.1 hf).2.2).differentiable one_ne_zero
  have hdxg := ((contDiff_succ_iff_fderiv.1 hg).2.2).differentiable one_ne_zero
  have hfx_d : Differentiable ℝ (kDerivX f) := hdxf.clm_apply (differentiable_const _)
  have hgx_d : Differentiable ℝ (kDerivX g) := hdxg.clm_apply (differentiable_const _)
  have hfy_d : Differentiable ℝ (kDerivY f) := hdxf.clm_apply (differentiable_const _)
  have hgy_d : Differentiable ℝ (kDerivY g) := hdxg.clm_apply (differentiable_const _)
  rw [laplacian2D_def, hdx, hdy, kDerivX_def, hd_sub (hfx_d k) (hgx_d k),
    kDerivY_def, hd_sub (hfy_d k) (hgy_d k)]
  simp only [sub_apply, ← kDerivX_def, ← kDerivY_def, laplacian2D_def]; ring

private lemma grad2D_divFreePotential_eq {L : Lattice2D} {n : Type*} [Fintype n]
    (M : BlochBandModel L n) {v₁ v₂ : EuclideanSpace ℝ (Fin 2) → n → ℂ}
    (hv₁ : IsPeriodicAnalyticBlochFrame M v₁) (hv₂ : IsPeriodicAnalyticBlochFrame M v₂) :
    ∀ k, grad2D (helmholtzDivFreePotential L (berryConnection v₁)) k =
      grad2D (helmholtzDivFreePotential L (berryConnection v₂)) k := by
  obtain ⟨hv₁_an, hv₁_per, _⟩ := (isPeriodicAnalyticBlochFrame_iff M v₁).mp hv₁
  obtain ⟨hv₂_an, hv₂_per, _⟩ := (isPeriodicAnalyticBlochFrame_iff M v₂).mp hv₂
  have hdec₁ := helmholtz_hodge_decomposition L (analyticOnNhd_berryConnection hv₁_an)
    (isReciprocalPeriodic_berryConnection hv₁_per)
  have hdec₂ := helmholtz_hodge_decomposition L (analyticOnNhd_berryConnection hv₂_an)
    (isReciprocalPeriodic_berryConnection hv₂_per)
  have hΦ₁_cd := hdec₁.1.2.contDiff (n := 2); have hΦ₂_cd := hdec₂.1.2.contDiff (n := 2)
  obtain ⟨c, hc⟩ := eq_const_of_laplacian2D_eq_zero L (hΦ₁_cd.sub hΦ₂_cd)
    (hdec₁.2.1.2.sub hdec₂.2.1.2) fun k ↦ by
      rw [laplacian2D_sub_real hΦ₁_cd hΦ₂_cd k,
        laplacian2D_divFreePotential_eq_neg_berryCurvatureXY hv₁ k,
        laplacian2D_divFreePotential_eq_neg_berryCurvatureXY hv₂ k, sub_self]
  have hΦ_eq : helmholtzDivFreePotential L (berryConnection v₁) =
      fun x ↦ helmholtzDivFreePotential L (berryConnection v₂) x + c :=
    funext fun x ↦ eq_add_of_sub_eq' (hc x)
  intro k; ext i; fin_cases i <;> simp [kDerivX_def, kDerivY_def, hΦ_eq]

private lemma exists_add_recVec_mem_recCell (L : Lattice2D) (k : EuclideanSpace ℝ (Fin 2)) :
    ∃ m : Fin 2 → ℤ, k + L.recVec m ∈ L.recCell := by
  let m : Fin 2 → ℤ := fun i ↦ -round (L.kEquiv.symm k i)
  refine ⟨m, fun i ↦ L.kEquiv.symm k i - round (L.kEquiv.symm k i), fun i _ ↦ ?_, ?_⟩
  · rw [Set.mem_Icc]; simpa [neg_div] using abs_le.1 (abs_sub_round (L.kEquiv.symm k i))
  · have harg : (fun i ↦ (L.kEquiv.symm k i - round (L.kEquiv.symm k i) : ℝ)) =
        L.kEquiv.symm k + fun i ↦ (m i : ℝ) := by ext i; simp [m, sub_eq_add_neg]
    rw [harg, map_add, L.kEquiv.apply_symm_apply, L.kEquiv_int_eq_recVec]

/-- Optimal Wannier gauge construction (`thm:opt`): applies the gauge transformation with
the curl-free Helmholtz potential `ψ = helmholtzCurlFreePotential L (berryConnection u)`. -/
def optimalWannierGauge {n : Type*} [Fintype n] (L : Lattice2D)
    (u : EuclideanSpace ℝ (Fin 2) → n → ℂ) : EuclideanSpace ℝ (Fin 2) → n → ℂ :=
  gaugeTransform (helmholtzCurlFreePotential L (berryConnection u)) u

theorem optimalWannierGauge_def {n : Type*} [Fintype n] (L : Lattice2D)
    (u : EuclideanSpace ℝ (Fin 2) → n → ℂ) :
    optimalWannierGauge L u =
      gaugeTransform (helmholtzCurlFreePotential L (berryConnection u)) u := by
  rw [optimalWannierGauge]

/-- Optimal Wannier gauge theorem (`thm:opt`, `eq:divless2`, `eq:adecom4`, `eq:center`,
`eq:var2`): `u_opt = optimalWannierGauge L u` is a real-analytic $\Lambda^*$-periodic Bloch frame
with divergence-free Berry connection `∇⊥Φ + h`, Wannier center `h`, and minimum Wannier
variance among all global real-analytic $\Lambda^*$-periodic Bloch frames, with equality if and
only if the competing frame has divergence-free Berry connection. -/
theorem optimalWannierGauge_spec {L : Lattice2D} {n : Type*} [Fintype n]
    (M : BlochBandModel L n) {u : EuclideanSpace ℝ (Fin 2) → n → ℂ}
    (hu : IsPeriodicAnalyticBlochFrame M u) :
    let ψ := helmholtzCurlFreePotential L (berryConnection u)
    let Φ := helmholtzDivFreePotential L (berryConnection u)
    let h := helmholtzHarmonicPart L (berryConnection u)
    let u_opt := optimalWannierGauge L u
    (∀ k, laplacian2D ψ k = -div2D (berryConnection u) k) ∧
      IsPeriodicAnalyticBlochFrame M u_opt ∧
      ((∀ k, berryConnection u_opt k = perpGrad2D Φ k + h) ∧
        (∀ k, div2D (berryConnection u_opt) k = 0)) ∧
      wannierCenter L u_opt = h ∧
      wannierVariance L u_opt = (L.cellArea / (2 * Real.pi) ^ 2) * ∫ k in L.recCell,
        ((star (kDerivX M.projector k *ᵥ u_opt k) ⬝ᵥ (kDerivX M.projector k *ᵥ u_opt k)).re +
          (star (kDerivY M.projector k *ᵥ u_opt k) ⬝ᵥ (kDerivY M.projector k *ᵥ u_opt k)).re +
          ‖grad2D Φ k‖ ^ 2) ∧
      (∀ v : EuclideanSpace ℝ (Fin 2) → n → ℂ, IsPeriodicAnalyticBlochFrame M v →
        wannierVariance L u_opt ≤ wannierVariance L v ∧
          (wannierVariance L u_opt = wannierVariance L v ↔
            ∀ k, div2D (berryConnection v) k = 0)) := by
  intro ψ Φ h u_opt
  obtain ⟨hu_an, hu_per, hu_frame⟩ := (isPeriodicAnalyticBlochFrame_iff M u).mp hu
  have hu_frame' := (isBlochFrame_iff M u Set.univ).mp hu_frame
  have hdec := helmholtz_hodge_decomposition L (analyticOnNhd_berryConnection hu_an)
    (isReciprocalPeriodic_berryConnection hu_per)
  have hψ_an := hdec.1.1; have hΦ_an := hdec.1.2
  have hΦ_cd := hΦ_an.contDiff (n := 2)
  have hu_opt_eq : u_opt = gaugeTransform ψ u := optimalWannierGauge_def L u
  have hu_opt_an : AnalyticOnNhd ℝ u_opt Set.univ :=
    hu_opt_eq ▸ gaugeTransform_analyticOnNhd hψ_an hu_an
  have hu_opt_per : L.IsReciprocalPeriodic u_opt :=
    hu_opt_eq ▸ gaugeTransform_isReciprocalPeriodic hdec.2.1.1 hu_per
  have hu_opt_frame : IsBlochFrame M u_opt Set.univ :=
    hu_opt_eq ▸ gaugeTransform_isBlochFrame M ψ hu_frame
  have hu_opt_pab : IsPeriodicAnalyticBlochFrame M u_opt :=
    (isPeriodicAnalyticBlochFrame_iff M u_opt).mpr ⟨hu_opt_an, hu_opt_per, hu_opt_frame⟩
  have hbc_opt : ∀ k, berryConnection u_opt k = perpGrad2D Φ k + h := fun k ↦ by
    rw [hu_opt_eq, berryConnection_gaugeTransform (hψ_an k (Set.mem_univ k)).differentiableAt
      (hu_an k (Set.mem_univ k)).differentiableAt (hu_frame' k (Set.mem_univ k)).2,
      hdec.2.2.2.1 k]
    abel
  have hdiv_opt : ∀ k, div2D (berryConnection u_opt) k = 0 := fun k ↦ by
    have hc0 : (fun x ↦ berryConnection u_opt x 0) = fun x ↦ kDerivY Φ x + h 0 :=
      funext fun x ↦ by simp [hbc_opt x]
    have hc1 : (fun x ↦ berryConnection u_opt x 1) = fun x ↦ -kDerivX Φ x + h 1 :=
      funext fun x ↦ by simp [hbc_opt x]
    have hx : kDerivX (fun x ↦ kDerivY Φ x + h 0) k = kDerivX (kDerivY Φ) k := by
      simp [kDerivX_def]
    have hy : kDerivY (fun x ↦ -kDerivX Φ x + h 1) k = kDerivY (fun x ↦ -kDerivX Φ x) k := by
      simp [kDerivY_def]
    rw [div2D_def, hc0, hc1, hx, hy]
    simpa [div2D_def] using div2D_perpGrad2D_eq_zero hΦ_cd k
  have hgrad0 : ∀ k, grad2D (0 : EuclideanSpace ℝ (Fin 2) → ℝ) k = 0 := fun k ↦ by
    ext i; fin_cases i <;> simp [kDerivX_def, kDerivY_def]
  have hmom_opt := wannierMoments_of_helmholtz_decomp M (contDiff_const : ContDiff ℝ 2 (0 : _))
    (Lattice2D.IsReciprocalPeriodic.const L (0 : ℝ)) hΦ_cd hdec.2.1.2 h
    (fun k ↦ by rw [hgrad0 k, neg_zero, zero_add, hbc_opt k]) hu_opt_an hu_opt_per hu_opt_frame
    (hasBerryTransport_of_isBlochFrame M isOpen_univ
      (fun k hk ↦ (hu_opt_an k hk).differentiableAt) hu_opt_frame)
  have hvar_opt : wannierVariance L u_opt = (L.cellArea / (2 * Real.pi) ^ 2) * ∫ k in L.recCell,
      ((star (kDerivX M.projector k *ᵥ u_opt k) ⬝ᵥ (kDerivX M.projector k *ᵥ u_opt k)).re +
        (star (kDerivY M.projector k *ᵥ u_opt k) ⬝ᵥ (kDerivY M.projector k *ᵥ u_opt k)).re +
        ‖grad2D Φ k‖ ^ 2) := by
    rw [hmom_opt.2.2.2]
    congr 1; exact integral_congr_ae (.of_forall fun k ↦ by dsimp only [Φ]; rw [hgrad0 k]; simp)
  refine ⟨hdec.2.2.2.2.1.1, hu_opt_pab, ⟨hbc_opt, hdiv_opt⟩, hmom_opt.1, hvar_opt, fun v hv ↦ ?_⟩
  obtain ⟨hv_an, hv_per, hv_frame⟩ := (isPeriodicAnalyticBlochFrame_iff M v).mp hv
  have hv_frame' := (isBlochFrame_iff M v Set.univ).mp hv_frame
  have hu_opt_frame' := (isBlochFrame_iff M u_opt Set.univ).mp hu_opt_frame
  have hdec_v := helmholtz_hodge_decomposition L (analyticOnNhd_berryConnection hv_an)
    (isReciprocalPeriodic_berryConnection hv_per)
  let ψ_v := helmholtzCurlFreePotential L (berryConnection v)
  let Φ_v := helmholtzDivFreePotential L (berryConnection v)
  have hψ_v_cd := hdec_v.1.1.contDiff (n := 2)
  have hψ_v_cd1 : ContDiff ℝ 1 ψ_v := hψ_v_cd.of_le (by norm_num)
  have hΦ_cd1 : ContDiff ℝ 1 Φ := hΦ_cd.of_le (by norm_num)
  have hψ_v_cont : Continuous (fun k ↦ ‖grad2D ψ_v k‖ ^ 2) := (cont_grad2D hψ_v_cd1).norm.pow 2
  have hdiff_var : wannierVariance L v =
      wannierVariance L u_opt +
        (L.cellArea / (2 * Real.pi) ^ 2) * ∫ k in L.recCell, ‖grad2D ψ_v k‖ ^ 2 := by
    rw [(wannierMoments_helmholtz M hv).2.2.2, hvar_opt]
    have heq_fn : (fun k ↦
        (star (kDerivX M.projector k *ᵥ v k) ⬝ᵥ (kDerivX M.projector k *ᵥ v k)).re +
          (star (kDerivY M.projector k *ᵥ v k) ⬝ᵥ (kDerivY M.projector k *ᵥ v k)).re +
          ‖grad2D ψ_v k‖ ^ 2 + ‖grad2D Φ_v k‖ ^ 2) = fun k ↦
        ((star (kDerivX M.projector k *ᵥ u_opt k) ⬝ᵥ (kDerivX M.projector k *ᵥ u_opt k)).re +
          (star (kDerivY M.projector k *ᵥ u_opt k) ⬝ᵥ (kDerivY M.projector k *ᵥ u_opt k)).re +
          ‖grad2D Φ k‖ ^ 2) + ‖grad2D ψ_v k‖ ^ 2 := funext fun k ↦ by
      obtain ⟨hx, hy⟩ := kDeriv_projector_norm_sq_eq M k
        (hu_opt_frame' k (Set.mem_univ k)).1 (hu_opt_frame' k (Set.mem_univ k)).2
        (hv_frame' k (Set.mem_univ k)).1 (hv_frame' k (Set.mem_univ k)).2
      rw [hx, hy, grad2D_divFreePotential_eq M hv hu k]; ring
    have i_opt := intAdd L (integrableOn_projDerivSq M hu_opt_an)
      (intRec L (show Continuous fun k ↦ ‖grad2D Φ k‖ ^ 2 from (cont_grad2D hΦ_cd1).norm.pow 2))
    rw [heq_fn, integral_add i_opt (intRec L hψ_v_cont), mul_add]
  have hpref : 0 < L.cellArea / (2 * Real.pi) ^ 2 := div_pos L.cellArea_pos (by positivity)
  have hnn : 0 ≤ ∫ k in L.recCell, ‖grad2D ψ_v k‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  refine ⟨by linarith [mul_nonneg hpref.le hnn], ⟨fun heq k ↦ ?_, fun hdiv0 ↦ ?_⟩⟩
  · have hint0 : ∫ x in L.recCell, ‖grad2D ψ_v x‖ ^ 2 = 0 :=
      (mul_eq_zero.mp (by linarith [hdiff_var, heq])).resolve_left hpref.ne'
    have hcell := eq_zero_on_recCell_of_integral_eq_zero L hψ_v_cont (fun _ ↦ sq_nonneg _) hint0
    have hgrad0_v : ∀ x, grad2D ψ_v x = 0 := fun x ↦ by
      obtain ⟨m, hm⟩ := exists_add_recVec_mem_recCell L x
      have hx0 := hcell _ hm
      have hn0 : ‖grad2D ψ_v (x + L.recVec m)‖ = 0 := by
        nlinarith [norm_nonneg (grad2D ψ_v (x + L.recVec m))]
      rw [norm_eq_zero, hdec_v.2.1.1.grad2D x m] at hn0; exact hn0
    have hkx0 : kDerivX ψ_v = 0 := funext fun x ↦ by
      simpa [grad2D_apply_zero] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) (hgrad0_v x)
    have hky0 : kDerivY ψ_v = 0 := funext fun x ↦ by
      simpa [grad2D_apply_one] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) (hgrad0_v x)
    have hlap0 : laplacian2D ψ_v k = 0 := by
      simp [laplacian2D_def, hkx0, hky0, kDerivX_def, kDerivY_def]
    linarith [hdec_v.2.2.2.2.1.1 k]
  · obtain ⟨c, hc⟩ := eq_const_of_laplacian2D_eq_zero L hψ_v_cd hdec_v.2.1.1 fun k ↦ by
      rw [hdec_v.2.2.2.2.1.1 k, hdiv0 k, neg_zero]
    have hgrad0_v : ∀ x, ‖grad2D ψ_v x‖ ^ 2 = 0 := fun x ↦ by
      have hg : grad2D ψ_v x = 0 := by
        rw [show ψ_v = fun _ ↦ c from funext hc]
        ext i; fin_cases i <;> simp [kDerivX_def, kDerivY_def]
      simp [hg]
    rw [hdiff_var, show ∫ x in L.recCell, ‖grad2D ψ_v x‖ ^ 2 = 0 by simp [hgrad0_v], mul_zero,
      add_zero]

/-- Uniqueness of divergence-free Bloch frames up to a lattice translation and a global constant
phase (`thm:opt` uniqueness): any two global real-analytic $\Lambda^*$-periodic Bloch frames
`v₁, v₂` with `div2D (berryConnection vᵢ) = 0` satisfy `berryConnection v₁ - berryConnection v₂
= L.vec R₀` for some `R₀ ∈ ℤ²`, and `v₁(k) = exp (i (⟪L.vec R₀', k⟫ + θ₀)) • v₂(k)`. -/
theorem divFree_berryConnection_unique_up_to_lattice {L : Lattice2D} {n : Type*} [Fintype n]
    (M : BlochBandModel L n) {v₁ v₂ : EuclideanSpace ℝ (Fin 2) → n → ℂ}
    (hv₁ : IsPeriodicAnalyticBlochFrame M v₁) (hv₂ : IsPeriodicAnalyticBlochFrame M v₂)
    (hdiv₁ : ∀ k, div2D (berryConnection v₁) k = 0)
    (hdiv₂ : ∀ k, div2D (berryConnection v₂) k = 0) :
    (∃ R₀ : Fin 2 → ℤ, ∀ k, berryConnection v₁ k - berryConnection v₂ k = L.vec R₀) ∧
      (∃ (R₀ : Fin 2 → ℤ) (θ₀ : ℝ),
        ∀ k, v₁ k = Complex.exp (Complex.I * ((⟪L.vec R₀, k⟫ + θ₀ : ℝ) : ℂ)) • v₂ k) := by
  obtain ⟨hv₁_an, hv₁_per, hv₁_frame⟩ := (isPeriodicAnalyticBlochFrame_iff M v₁).mp hv₁
  obtain ⟨hv₂_an, hv₂_per, hv₂_frame⟩ := (isPeriodicAnalyticBlochFrame_iff M v₂).mp hv₂
  have hv₁_frame' := (isBlochFrame_iff M v₁ Set.univ).mp hv₁_frame
  have hv₂_frame' := (isBlochFrame_iff M v₂ Set.univ).mp hv₂_frame
  have hdec₁ := helmholtz_hodge_decomposition L (analyticOnNhd_berryConnection hv₁_an)
    (isReciprocalPeriodic_berryConnection hv₁_per)
  have hdec₂ := helmholtz_hodge_decomposition L (analyticOnNhd_berryConnection hv₂_an)
    (isReciprocalPeriodic_berryConnection hv₂_per)
  obtain ⟨c₁, hc₁⟩ := eq_const_of_laplacian2D_eq_zero L (hdec₁.1.1.contDiff (n := 2))
    hdec₁.2.1.1 fun k ↦ by rw [hdec₁.2.2.2.2.1.1 k, hdiv₁ k, neg_zero]
  obtain ⟨c₂, hc₂⟩ := eq_const_of_laplacian2D_eq_zero L (hdec₂.1.1.contDiff (n := 2))
    hdec₂.2.1.1 fun k ↦ by rw [hdec₂.2.2.2.2.1.1 k, hdiv₂ k, neg_zero]
  let d : EuclideanSpace ℝ (Fin 2) :=
    helmholtzHarmonicPart L (berryConnection v₁) - helmholtzHarmonicPart L (berryConnection v₂)
  have hbc_diff : ∀ k, berryConnection v₁ k - berryConnection v₂ k = d := fun k ↦ by
    have hg_const : ∀ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (c : ℝ),
        (∀ x, ψ x = c) → grad2D ψ k = 0 := fun ψ c hψc ↦ by
      rw [show ψ = fun _ ↦ c from funext hψc]
      ext i; fin_cases i <;> simp [kDerivX_def, kDerivY_def]
    have hp : perpGrad2D (helmholtzDivFreePotential L (berryConnection v₁)) k =
        perpGrad2D (helmholtzDivFreePotential L (berryConnection v₂)) k := by
      have hgrad := grad2D_divFreePotential_eq M hv₁ hv₂ k
      have hkx := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hgrad
      have hky := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hgrad
      simp only [grad2D_apply_zero, grad2D_apply_one] at hkx hky
      ext i; fin_cases i <;> simp [hkx, hky]
    rw [hdec₁.2.2.2.1 k, hdec₂.2.2.2.1 k, hg_const _ c₁ hc₁, hg_const _ c₂ hc₂, hp]
    dsimp only [d]; abel
  let z : EuclideanSpace ℝ (Fin 2) → ℂ := fun k ↦ star (v₂ k) ⬝ᵥ v₁ k
  have hv₁_smul : ∀ k, v₁ k = z k • v₂ k := fun k ↦ by
    obtain ⟨c, hc⟩ := (M.E_simple k).2 (v₂ k) (v₁ k) (hv₂_frame' k (Set.mem_univ k)).1
      (hv₁_frame' k (Set.mem_univ k)).1 fun h0 ↦ by
        simpa [h0] using (hv₂_frame' k (Set.mem_univ k)).2.symm
    have hzc : z k = c := by
      calc z k = star (v₂ k) ⬝ᵥ (c • v₂ k) := by simp [z, hc]
        _ = c := by rw [dotProduct_smul, (hv₂_frame' k (Set.mem_univ k)).2, smul_eq_mul, mul_one]
    rw [hzc, hc]
  have hzz : ∀ k, star (z k) * z k = 1 := fun k ↦ by
    have h1 := (hv₁_frame' k (Set.mem_univ k)).2
    have h2 : star (z k • v₂ k) ⬝ᵥ (z k • v₂ k) =
        (star (z k) * z k) * (star (v₂ k) ⬝ᵥ v₂ k) := by
      simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hv₁_smul k, h2, (hv₂_frame' k (Set.mem_univ k)).2, mul_one] at h1; exact h1
  have hz_an : AnalyticOnNhd ℝ z Set.univ := fun k hk ↦ by
    rw [show z = fun x ↦ ∑ i : n, Complex.conjCLE (v₂ x i) * v₁ x i by ext x; simp [z, dotProduct]]
    exact Finset.analyticAt_fun_sum _ fun i _ ↦ (((Complex.conjCLE : ℂ →L[ℝ] ℂ).analyticAt _).comp
      ((analyticOnNhd_comp hv₂_an i) k hk)).mul ((analyticOnNhd_comp hv₁_an i) k hk)
  have hz_per : L.IsReciprocalPeriodic z := fun k m ↦ by simp only [z, hv₁_per k m, hv₂_per k m]
  have hz_fderiv : ∀ k (j : Fin 2),
      fderiv ℝ z k (EuclideanSpace.single j 1) = -Complex.I * (d j : ℂ) * z k := fun k j ↦ by
    let e := (EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin 2))
    have hfd₁ : fderiv ℝ v₁ k e = fderiv ℝ z k e • v₂ k + z k • fderiv ℝ v₂ k e := by
      have hsm := (hasDerivAt_line (v := e) (hz_an k (Set.mem_univ k)).differentiableAt).smul
        (hasDerivAt_line (v := e) (hv₂_an k (Set.mem_univ k)).differentiableAt)
      have hsm' : HasDerivAt (fun t : ℝ ↦ z (k + t • e) • v₂ (k + t • e))
          (fderiv ℝ z k e • v₂ k + z k • fderiv ℝ v₂ k e) 0 :=
        hsm.congr_deriv (by simp [add_comm])
      exact (hasDerivAt_line (v := e) (hv₁_an k (Set.mem_univ k)).differentiableAt).unique
        (hsm'.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ hv₁_smul (k + t • e)))
    have hbc_at : ∀ (w : EuclideanSpace ℝ (Fin 2) → n → ℂ),
        DifferentiableAt ℝ w k → (∀ y, star (w y) ⬝ᵥ w y = 1) →
        star (w k) ⬝ᵥ fderiv ℝ w k e = -Complex.I * (berryConnection w k j : ℂ) :=
      fun w hw hwn ↦ by
        fin_cases j
        · dsimp [e]; rw [berryConnection_apply_zero,
            ofReal_berryConnectionX hw (Eventually.of_forall hwn), kDerivX_def]
          linear_combination (star (w k) ⬝ᵥ fderiv ℝ w k (EuclideanSpace.single 0 1)) * Complex.I_sq
        · dsimp [e]; rw [berryConnection_apply_one,
            ofReal_berryConnectionY hw (Eventually.of_forall hwn), kDerivY_def]
          linear_combination (star (w k) ⬝ᵥ fderiv ℝ w k (EuclideanSpace.single 1 1)) * Complex.I_sq
    have hdot := congrArg (fun w ↦ star (v₁ k) ⬝ᵥ w) hfd₁
    have h1 := hbc_at v₁ (hv₁_an k (Set.mem_univ k)).differentiableAt
      fun y ↦ (hv₁_frame' y (Set.mem_univ y)).2
    have h2 := hbc_at v₂ (hv₂_an k (Set.mem_univ k)).differentiableAt
      fun y ↦ (hv₂_frame' y (Set.mem_univ y)).2
    have hrhs : star (v₁ k) ⬝ᵥ (fderiv ℝ z k e • v₂ k + z k • fderiv ℝ v₂ k e) =
        star (z k) * fderiv ℝ z k e + -Complex.I * (berryConnection v₂ k j : ℂ) := by
      rw [hv₁_smul k, dotProduct_add, star_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct,
        dotProduct_smul, (hv₂_frame' k (Set.mem_univ k)).2, h2]
      simp only [smul_eq_mul, mul_one]
      calc star (z k) * fderiv ℝ z k e +
            star (z k) * (z k * (-Complex.I * ↑(berryConnection v₂ k j)))
          = star (z k) * fderiv ℝ z k e +
              (star (z k) * z k) * (-Complex.I * ↑(berryConnection v₂ k j)) := by ring
        _ = _ := by rw [hzz k, one_mul]
    rw [h1, hrhs] at hdot
    have hstar_fd : star (z k) * fderiv ℝ z k e = -Complex.I * (d j : ℂ) := by
      have hd_j : (d j : ℂ) = (berryConnection v₁ k j : ℂ) - (berryConnection v₂ k j : ℂ) := by
        rw [← hbc_diff k]; simp [PiLp.sub_apply]
      rw [hd_j]; linear_combination -hdot
    calc fderiv ℝ z k e
        = (z k * star (z k)) * fderiv ℝ z k e := by rw [mul_comm (z k), hzz k, one_mul]
      _ = z k * (star (z k) * fderiv ℝ z k e) := by ring
      _ = -Complex.I * (d j : ℂ) * z k := by rw [hstar_fd]; ring
  let q : EuclideanSpace ℝ (Fin 2) → ℂ := fun k ↦ z k * Complex.exp (Complex.I * (⟪d, k⟫ : ℂ))
  have hq_diff : Differentiable ℝ q := fun k ↦
    (hz_an k (Set.mem_univ k)).differentiableAt.mul
      (((Complex.ofRealCLM.differentiableAt.comp k (innerSL ℝ d).differentiableAt).const_mul
        Complex.I).cexp)
  have hq_fd : ∀ k, fderiv ℝ q k = 0 := fun k ↦ by
    have hdir0 : ∀ j : Fin 2, fderiv ℝ q k (EuclideanSpace.single j 1) = 0 := fun j ↦ by
      let e := (EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin 2))
      have hdj : ⟪d, e⟫ = d j := by fin_cases j <;> simp [e, PiLp.inner_apply]
      have hin : HasDerivAt (fun t : ℝ ↦ ⟪d, k + t • e⟫) (d j) (0 : ℝ) := by
        simpa [hdj, inner_add_right, inner_smul_right] using
          ((hasDerivAt_id (0 : ℝ)).smul_const (d j)).const_add ⟪d, k⟫
      have he_d : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (⟪d, k + t • e⟫ : ℂ)))
          ((Complex.I * (d j : ℂ)) * Complex.exp (Complex.I * (⟪d, k⟫ : ℂ))) (0 : ℝ) := by
        have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (⟪d, k + t • e⟫ : ℂ))
            (Complex.I * (d j : ℂ)) (0 : ℝ) := by
          simpa using
            (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hin).const_mul Complex.I
        simpa [mul_comm] using h1.cexp
      have hqd := (hasDerivAt_line (v := e) (hz_an k (Set.mem_univ k)).differentiableAt).mul he_d
      have hqd' : HasDerivAt (fun t : ℝ ↦ q (k + t • e))
          (fderiv ℝ z k e * Complex.exp (Complex.I * (⟪d, k⟫ : ℂ)) +
            z k * ((Complex.I * (d j : ℂ)) * Complex.exp (Complex.I * (⟪d, k⟫ : ℂ)))) 0 :=
        hqd.congr_deriv (by simp)
      have hfd := (hasDerivAt_line (v := e) (hq_diff k)).unique hqd'
      rw [hfd, hz_fderiv k j]; ring
    ext w
    have hw : w = w 0 • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) +
        w 1 • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) := by
      ext i; fin_cases i <;> simp
    rw [hw, map_add, map_smul, map_smul, hdir0 0, hdir0 1]
    simp
  have hz_eq : ∀ k, z k = z 0 * Complex.exp (-Complex.I * (⟪d, k⟫ : ℂ)) := fun k ↦ by
    have h1 := congrArg (fun w : ℂ ↦ w * Complex.exp (-Complex.I * (⟪d, k⟫ : ℂ)))
      (show q k = z 0 by simpa [q] using is_const_of_fderiv_eq_zero hq_diff hq_fd k 0)
    dsimp only [q] at h1; rw [mul_assoc, ← Complex.exp_add] at h1; simpa using h1
  have hz0_ne : z 0 ≠ 0 := fun h0 ↦ by simpa [h0] using (hzz 0).symm
  have hper_b : ∀ v : EuclideanSpace ℝ (Fin 2), z (0 + v) = z 0 →
      ∃ l : ℤ, ⟪d, v⟫ = (l : ℝ) * (2 * Real.pi) := fun v hv ↦ by
    rw [hz_eq (0 + v), zero_add] at hv
    have hexp :
        Complex.exp (-Complex.I * (⟪d, v⟫ : ℂ)) = Complex.exp (-Complex.I * ((0 : ℝ) : ℂ)) := by
      simpa using mul_left_cancel₀ hz0_ne (by simpa using hv)
    simpa using exists_int_mul_two_pi_of_exp_neg_I_eq hexp
  obtain ⟨l₁, hl₁⟩ := hper_b L.b₁ (by simpa using hz_per.add_b₁ 0)
  obtain ⟨l₂, hl₂⟩ := hper_b L.b₂ (by simpa using hz_per.add_b₂ 0)
  let R₁ : Fin 2 → ℤ := ![l₁, l₂]
  have hd_eq : d = L.vec R₁ := by
    let w := d - L.vec R₁
    have hwb₁ : ⟪w, L.b₁⟫ = 0 := by
      have hiv : ⟪L.vec R₁, L.b₁⟫ = (l₁ : ℝ) * (2 * Real.pi) := by
        rw [show L.b₁ = L.recVec ![1, 0] by simp [L.recVec_def], L.inner_vec_recVec]
        simp [R₁, mul_comm]
      rw [inner_sub_left, hl₁, hiv, sub_self]
    have hwb₂ : ⟪w, L.b₂⟫ = 0 := by
      have hiv : ⟪L.vec R₁, L.b₂⟫ = (l₂ : ℝ) * (2 * Real.pi) := by
        rw [show L.b₂ = L.recVec ![0, 1] by simp [L.recVec_def], L.inner_vec_recVec]
        simp [R₁, mul_comm]
      rw [inner_sub_left, hl₂, hiv, sub_self]
    have hw_exp : w = (L.kEquiv.symm w 0) • L.b₁ + (L.kEquiv.symm w 1) • L.b₂ := by
      simpa [L.kEquiv_apply] using (L.kEquiv.apply_symm_apply w).symm
    have hw_sq : ‖w‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      calc ⟪w, w⟫
          = ⟪w, (L.kEquiv.symm w 0) • L.b₁ + (L.kEquiv.symm w 1) • L.b₂⟫ :=
            congrArg (⟪w, ·⟫) hw_exp
        _ = (L.kEquiv.symm w 0) * ⟪w, L.b₁⟫ + (L.kEquiv.symm w 1) * ⟪w, L.b₂⟫ := by
            rw [inner_add_right, inner_smul_right, inner_smul_right]
        _ = 0 := by rw [hwb₁, hwb₂]; ring
    have hw0 : w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hw_sq)
    exact sub_eq_zero.mp hw0
  refine ⟨⟨R₁, fun k ↦ (hbc_diff k).trans hd_eq⟩, ⟨-R₁, (z 0).arg, fun k ↦ ?_⟩⟩
  have hnorm0 : ‖z 0‖ = 1 := by
    have hsq : ‖z 0‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simpa [Complex.mul_re, sq] using congrArg Complex.re (hzz 0)
    nlinarith [norm_nonneg (z 0)]
  have hz0_exp : z 0 = Complex.exp (Complex.I * ((z 0).arg : ℂ)) := by
    have h := Complex.norm_mul_exp_arg_mul_I (z 0)
    rw [hnorm0, Complex.ofReal_one, one_mul, mul_comm] at h; exact h.symm
  conv_lhs => rw [hv₁_smul k, hz_eq k, hz0_exp, hd_eq, ← Complex.exp_add]
  congr 2; rw [L.vec_neg, inner_neg_left]; push_cast; ring

/-- Harmonic rigidity from the calculus-of-variations Euler--Lagrange equation for the Wannier
variance (`main.tex:1538-1544`): any $C^2$ $\Lambda^*$-periodic potential `ψ` satisfying
`laplacian2D ψ = 0` is constant. -/
theorem variational_laplacian_potential_const (L : Lattice2D)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hψ_per : L.IsReciprocalPeriodic ψ) (hlap : ∀ k, laplacian2D ψ k = 0) :
    ∃ c : ℝ, ∀ k, ψ k = c := eq_const_of_laplacian2D_eq_zero L hψ hψ_per hlap

end OptimalGauge

end Papers.arxiv_2502_08641
