module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hendrik Bernd Zarucha, Peter Jung, Giuseppe
   Caire, "Robustness of Covariance Estimators with Application in Activity Detection",
   arXiv:2510.07044 (v2), https://arxiv.org/abs/2510.07044. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07044.Concentration
public import Papers.arxiv_2510_07044.SampleRate
public import Papers.arxiv_2510_07044.TraceLogDet
public import TauCeti.Analysis.Matrix.SampleSecondMoment

import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Activity Detection Guarantees, Relaxed ML Robustness, and Thresholding

Establishes operator-norm robustness (`skcRobustDelta`) and exact infinite-antenna recovery
equivalence for the relaxed ML estimator under the signed kernel condition (SKC), non-asymptotic
sample-complexity guarantees for NNLS and relaxed ML activity detection, support recovery via
magnitude and top-$k$ thresholding, $O(\varepsilon^{-2})$ antenna-threshold scaling, and a joint
non-vacuity witness for `arXiv:2510.07044v2`.

## Source correspondence

* `Sections/proof_signed_kernel_condition.tex`:
  `\label{Theorem:skc}`,
  `\label{Equation:Theorem:skc_recovery:kernel}`.
* `Sections/result_activity_detection.tex`:
  `\label{Theorem:ad_errors}`, `\label{Remark:thresholding}`.
* `Sections/proof_concentration_argument.tex`:
  `\label{Equation:Theorem:nnlr_errors:def_K}`, `\label{Equation:Theorem:ml_errors:def_K}`.
* `Sections/number_of_receive_antennas.tex`:
  `\label{Section:number_of_receive_antennas}`, `\label{Equation:scaling_K_est_error}` (using the
  Frobenius norm for the NNLS robustness constant, matching `nnlsFrobObj` and lines 63--64, rather
  than the spectral norm mentioned on line 243 of `Sections/proof_concentration_argument.tex`).

## Formalization Notes

In `Sections/proof_signed_kernel_condition.tex` (line 150), the proof states
$\delta_{\mathrm{skc}}(\epsilon) = \delta_{\mathrm{tld}}(\frac{\tau(\mathcal{A})}{2}\epsilon)$,
whereas Eq. `Equation:Theorem:skc:delta_def` (lines 108--141) equals
$\delta_{\mathrm{tld}}(2\tau(\mathcal{A})\epsilon)$ (`skcRobustDelta_eq_traceLogDetRobustDelta`),
refuted for small $\epsilon > 0$ by `exists_skcRobustDelta_ne_traceLogDetRobustDelta_half` and
`exists_concrete_skcRobustDelta_ne_traceLogDetRobustDelta_half`. Both the verbatim modulus
`skcRobustDelta` and `relaxedML_error_le_of_skcRobustDelta` remain unconditionally valid via the
direct SKC bound $\|x - z\|_2 \le \tau(\mathcal{A})^{-1}\|Z - X\|_{2\to 2}$ and an asymmetric
split for $x - \ln x$.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_07044

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

/-! ### 1. Relaxed ML Robustness Under the Signed Kernel Condition -/

section SKCRobustness

open scoped Matrix.Norms.L2Operator

/-- Explicit robustness modulus $\delta_{\mathrm{skc}}(\varepsilon)$ for the relaxed ML estimator
under the signed kernel condition (spectral operator norm for `robustnessConstant A_op S`). -/
def skcRobustDelta {M N : ℕ} [NeZero M]
    (A_op : (Fin N → ℂ) →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ) (S : ℕ)
    (Sigma : Matrix (Fin M) (Fin M) ℂ) (x : EuclideanSpace ℝ (Fin N))
    (hX : (A_op (realVecToComplex x) + Sigma).PosDef) (β η ε : ℝ) : ℝ :=
  let τ := robustnessConstant A_op S
  let r := Real.sqrt ((hX.isHermitian.minEigenvalue - β) / (hX.isHermitian.maxEigenvalue + β))
  let r_inv :=
    Real.sqrt ((hX.isHermitian.maxEigenvalue + β) / (hX.isHermitian.minEigenvalue - β))
  min
    (min
      ((((1 - Real.log 2) * (M : ℝ)⁻¹ * τ) / Real.log 2) *
        (hX.isHermitian.minEigenvalue / hX.isHermitian.maxEigenvalue) *
        ((hX.isHermitian.minEigenvalue - β) / (hX.isHermitian.maxEigenvalue + β)) *
        (Real.lambertW (-Real.exp (-(1 + η))) / Real.lambertWNeg (-Real.exp (-(1 + η)))) * ε)
      (τ * ε))
    (min
      (min
        ((Real.log 4 - 1) * (M : ℝ) * hX.isHermitian.maxEigenvalue * r_inv *
          (Real.lambertWNeg (-Real.exp (-(1 + η))) / Real.lambertW (-Real.exp (-(1 + η)))))
        (hX.isHermitian.minEigenvalue * r *
          (1 + Real.lambertW (-Real.exp (-(1 + η / (M : ℝ)))))))
      (min ((1 - Real.log 2) * hX.isHermitian.minEigenvalue * r) β))

/-- Definitional unfolding of `skcRobustDelta`. -/
theorem skcRobustDelta_def {M N : ℕ} [NeZero M]
    (A_op : (Fin N → ℂ) →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ) (S : ℕ)
    (Sigma : Matrix (Fin M) (Fin M) ℂ) (x : EuclideanSpace ℝ (Fin N))
    (hX : (A_op (realVecToComplex x) + Sigma).PosDef) (β η ε : ℝ) :
    skcRobustDelta A_op S Sigma x hX β η ε =
      let τ := robustnessConstant A_op S
      let r := Real.sqrt ((hX.isHermitian.minEigenvalue - β) / (hX.isHermitian.maxEigenvalue + β))
      let r_inv :=
        Real.sqrt ((hX.isHermitian.maxEigenvalue + β) / (hX.isHermitian.minEigenvalue - β))
      min
        (min
          ((((1 - Real.log 2) * (M : ℝ)⁻¹ * τ) / Real.log 2) *
            (hX.isHermitian.minEigenvalue / hX.isHermitian.maxEigenvalue) *
            ((hX.isHermitian.minEigenvalue - β) / (hX.isHermitian.maxEigenvalue + β)) *
            (Real.lambertW (-Real.exp (-(1 + η))) /
              Real.lambertWNeg (-Real.exp (-(1 + η)))) * ε)
          (τ * ε))
        (min
          (min
            ((Real.log 4 - 1) * (M : ℝ) * hX.isHermitian.maxEigenvalue * r_inv *
              (Real.lambertWNeg (-Real.exp (-(1 + η))) / Real.lambertW (-Real.exp (-(1 + η)))))
            (hX.isHermitian.minEigenvalue * r *
              (1 + Real.lambertW (-Real.exp (-(1 + η / (M : ℝ)))))))
          (min ((1 - Real.log 2) * hX.isHermitian.minEigenvalue * r) β)) := by rfl

/-- Exact identification $\delta_{\mathrm{skc}}(\varepsilon) =
\delta_{\mathrm{tld}}(2\tau(\mathcal{A})\varepsilon)$ relating `skcRobustDelta` to
`traceLogDetRobustDelta`. -/
theorem skcRobustDelta_eq_traceLogDetRobustDelta {M N : ℕ} [NeZero M]
    (A_op : (Fin N → ℂ) →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ) (S : ℕ)
    (Sigma : Matrix (Fin M) (Fin M) ℂ) (x : EuclideanSpace ℝ (Fin N))
    (hX : (A_op (realVecToComplex x) + Sigma).PosDef) (β η ε : ℝ) :
    skcRobustDelta A_op S Sigma x hX β η ε =
      traceLogDetRobustDelta hX β η (2 * robustnessConstant A_op S * ε) := by
  rw [skcRobustDelta_def, traceLogDetRobustDelta_def]; dsimp only
  rw [show ((((1 - Real.log 2) * (M : ℝ)⁻¹ * robustnessConstant A_op S) / Real.log 2) *
      (hX.isHermitian.minEigenvalue / hX.isHermitian.maxEigenvalue) *
      ((hX.isHermitian.minEigenvalue - β) / (hX.isHermitian.maxEigenvalue + β)) *
      (Real.lambertW (-Real.exp (-(1 + η))) / Real.lambertWNeg (-Real.exp (-(1 + η)))) * ε) =
      ((((1 - Real.log 2) * (M : ℝ)⁻¹) / (2 * Real.log 2)) *
        (hX.isHermitian.minEigenvalue / hX.isHermitian.maxEigenvalue) *
        ((hX.isHermitian.minEigenvalue - β) / (hX.isHermitian.maxEigenvalue + β)) *
        (Real.lambertW (-Real.exp (-(1 + η))) / Real.lambertWNeg (-Real.exp (-(1 + η)))) *
        (2 * robustnessConstant A_op S * ε)) by ring,
    show robustnessConstant A_op S * ε =
      (1 / 2 : ℝ) * (2 * robustnessConstant A_op S * ε) by ring]

/-- The scaled trace-log-det modulus
$\delta_{\mathrm{tld}}(\frac{1}{2}\tau(\mathcal{A})\varepsilon)$ is bounded above by
`skcRobustDelta` for $\varepsilon \ge 0$. -/
theorem traceLogDetRobustDelta_half_le_skcRobustDelta {M N : ℕ} [NeZero M]
    (A_op : (Fin N → ℂ) →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ) (S : ℕ)
    (Sigma : Matrix (Fin M) (Fin M) ℂ) (x : EuclideanSpace ℝ (Fin N))
    (hX : (A_op (realVecToComplex x) + Sigma).PosDef) {β η ε : ℝ}
    (hβ_pos : 0 < β) (hβ_lt : β < hX.isHermitian.minEigenvalue) (hη : 0 < η) (hε : 0 ≤ ε) :
    traceLogDetRobustDelta hX β η (robustnessConstant A_op S / 2 * ε) ≤
      skcRobustDelta A_op S Sigma x hX β η ε := by
  rw [skcRobustDelta_eq_traceLogDetRobustDelta, traceLogDetRobustDelta_def,
    traceLogDetRobustDelta_def]; dsimp only
  have hτ := robustnessConstant_nonneg A_op S
  have hX_min := hX.minEigenvalue_pos
  have hX_max := lt_of_lt_of_le hX_min hX.isHermitian.minEigenvalue_le_maxEigenvalue
  have hl2_gt := Real.log_two_gt_d9; have hl2_lt := Real.log_two_lt_d9
  have hnice := isSufficientlyConvexTuple_traceLogDet.toSufficientlyNiceTuple
  have hhy : traceLogDetGenerator 1 ≤ traceLogDetGenerator 1 + η := by linarith
  have hlam : 0 ≤ Real.lambertW (-Real.exp (-(1 + η))) /
      Real.lambertWNeg (-Real.exp (-(1 + η))) := by
    have h1 := (hnice.g₁_mem hhy).1
    have h2 : 0 < traceLogDetInvRight (traceLogDetGenerator 1 + η) :=
      lt_of_lt_of_le zero_lt_one (hnice.g₂_mem hhy)
    rw [traceLogDetInvLeft_apply, traceLogDetGenerator_apply, Real.log_one, sub_zero] at h1
    rw [traceLogDetInvRight_apply, traceLogDetGenerator_apply, Real.log_one, sub_zero] at h2
    simpa [neg_div_neg_eq] using (div_pos h1 h2).le
  have hle : robustnessConstant A_op S / 2 * ε ≤ 2 * robustnessConstant A_op S * ε := by
    nlinarith
  have hM : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hsub : 0 ≤ hX.isHermitian.minEigenvalue - β := (sub_pos.mpr hβ_lt).le
  have hadd : 0 ≤ hX.isHermitian.maxEigenvalue + β := (add_pos hX_max hβ_pos).le
  have h1m : 0 ≤ 1 - Real.log 2 := by linarith
  refine min_le_min (min_le_min (mul_le_mul_of_nonneg_left hle ?_)
    (mul_le_mul_of_nonneg_left hle (by norm_num))) le_rfl
  exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg h1m (by positivity))
    (by linarith)) (div_nonneg hX_min.le hX_max.le)) (div_nonneg hsub hadd)) hlam

/-- Positivity of `skcRobustDelta` under `HasSignedKernelCondition` when `M > 0`, `N > 0`,
`0 < β < λ_1(A_op x + Sigma)`, `0 < η`, and `0 < ε`. -/
theorem skcRobustDelta_pos {M N : ℕ} [NeZero M] [NeZero N]
    {A_op : (Fin N → ℂ) →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ} {S : ℕ}
    (hSKC : HasSignedKernelCondition A_op S) (Sigma : Matrix (Fin M) (Fin M) ℂ)
    (x : EuclideanSpace ℝ (Fin N)) (hX : (A_op (realVecToComplex x) + Sigma).PosDef)
    {β η ε : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < hX.isHermitian.minEigenvalue)
    (hη : 0 < η) (hε : 0 < ε) : 0 < skcRobustDelta A_op S Sigma x hX β η ε := by
  rw [skcRobustDelta_eq_traceLogDetRobustDelta]
  have hτ := robustnessConstant_pos A_op hSKC
  exact traceLogDetRobustDelta_pos hX hβ_pos hβ_lt hη (by positivity)

/-- Local linear scaling of `skcRobustDelta` in a right neighborhood `(0, r)` of `0`. -/
theorem skcRobustDelta_eventually_linear {M N : ℕ} [NeZero M] [NeZero N]
    {A_op : (Fin N → ℂ) →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ} {S : ℕ}
    (hSKC : HasSignedKernelCondition A_op S) (Sigma : Matrix (Fin M) (Fin M) ℂ)
    (x : EuclideanSpace ℝ (Fin N)) (hX : (A_op (realVecToComplex x) + Sigma).PosDef)
    {β η : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < hX.isHermitian.minEigenvalue) (hη : 0 < η) :
    ∃ c > 0, ∃ r > 0, ∀ ε ∈ Ioo 0 r, skcRobustDelta A_op S Sigma x hX β η ε = c * ε := by
  have hτ := robustnessConstant_pos A_op hSKC
  obtain ⟨c, hc, r, hr, hlin⟩ := traceLogDetRobustDelta_eventually_linear hX hβ_pos hβ_lt hη
  refine ⟨c * (2 * robustnessConstant A_op S), by positivity,
    r / (2 * robustnessConstant A_op S), by positivity, fun ε hε ↦ ?_⟩
  rw [skcRobustDelta_eq_traceLogDetRobustDelta, hlin _
    ⟨mul_pos (mul_pos two_pos hτ) hε.1, (lt_div_iff₀' (mul_pos two_pos hτ)).mp hε.2⟩]; ring

private lemma bernoulli_log_div_le {M : ℕ} (hM : 0 < M) {w : ℝ} (hw : 0 ≤ w) :
    w - Real.log (1 + w) ≤ ((M : ℝ) * w - Real.log (1 + (M : ℝ) * w)) / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hlog : Real.log (1 + (M : ℝ) * w) ≤ (M : ℝ) * Real.log (1 + w) := by
    simpa [Real.log_pow] using Real.log_le_log (by positivity : 0 < 1 + (M : ℝ) * w)
      (one_add_mul_le_pow (by linarith) M)
  rw [le_div_iff₀ hM_pos]; linarith

private lemma traceLogDet_asym_ineq {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 2 * Real.log 2 - 1) :
    traceLogDetGenerator (1 - ((1 - Real.log 2) / (2 * Real.log 2 - 1)) * w) ≤
      traceLogDetGenerator (1 + w) := by
  have hl2_gt := Real.log_two_gt_d9; have hl2_lt := Real.log_two_lt_d9
  set b := 2 * Real.log 2 - 1; set c := (1 - Real.log 2) / b; set t₀ := (1 - c) / c
  have hb : 0 < b := by dsimp only [b]; linarith
  have hc0 : 0 < c := div_pos (by linarith) hb
  have hc1 : c < 1 := (div_lt_one hb).mpr (by dsimp only [b]; linarith)
  have h1mc_ne : 1 - Real.log 2 ≠ 0 := by linarith
  have hcb : c * b = 1 - Real.log 2 := by dsimp only [c]; field_simp [hb.ne']
  have ht₀0 : 0 < t₀ := div_pos (sub_pos.mpr hc1) hc0
  have ht₀1 : t₀ ≤ b := by
    have h1mc : 1 - c = (3 * Real.log 2 - 2) / b := by
      dsimp only [c]; rw [one_sub_div hb.ne']; dsimp only [b]; ring
    have h1 : t₀ = (3 * Real.log 2 - 2) / (1 - Real.log 2) := by
      dsimp only [t₀]; rw [h1mc]; dsimp only [c]; exact div_div_div_cancel_right₀ hb.ne' _ _
    rw [h1, div_le_iff₀ (by linarith : 0 < 1 - Real.log 2)]; dsimp only [b]; nlinarith
  let φ : ℝ → ℝ := fun t ↦ (1 + t - Real.log (1 + t)) - (1 - c * t - Real.log (1 - c * t))
  have hct (t : ℝ) (ht : t ≤ b) : 0 < 1 - c * t := by
    have := mul_le_mul_of_nonneg_left ht hc0.le; linarith
  have hcont : ContinuousOn φ (Icc 0 b) := by
    have h1 : ContinuousOn (fun t : ℝ ↦ Real.log (1 + t)) (Icc 0 b) :=
      Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id)
        fun t ht ↦ (by linarith [ht.1] : 1 + t ≠ 0)
    have h2 : ContinuousOn (fun t : ℝ ↦ Real.log (1 - c * t)) (Icc 0 b) :=
      Real.continuousOn_log.comp (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
        fun t ht ↦ (hct t ht.2).ne'
    exact ((continuousOn_const.add continuousOn_id).sub h1).sub
      ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).sub h2)
  have hd (t : ℝ) (ht0 : 0 < t) (htb : t < b) :
      HasDerivAt φ (t * (1 + c) * ((1 - c) - c * t) / ((1 + t) * (1 - c * t))) t := by
    have h1p : 0 < 1 + t := by linarith
    have h1m : 0 < 1 - c * t := hct t htb.le
    have ha : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 t := by
      rw [show (fun u : ℝ ↦ 1 + u) = (fun _ ↦ (1 : ℝ)) + id by ext; simp]
      simpa using (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)
    have hm : HasDerivAt (fun u : ℝ ↦ 1 - c * u) (-c) t := by
      rw [show (fun u : ℝ ↦ 1 - c * u) = (fun _ ↦ (1 : ℝ)) - fun y ↦ c * y by ext; simp]
      simpa using (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul c)
    have hd1 : HasDerivAt (fun u : ℝ ↦ 1 + u - Real.log (1 + u)) (1 - (1 + t)⁻¹ * 1) t := by
      rw [show (fun u : ℝ ↦ 1 + u - Real.log (1 + u)) =
        (fun u ↦ 1 + u) - Real.log ∘ (fun u ↦ 1 + u) by ext; simp]
      exact ha.sub ((Real.hasDerivAt_log h1p.ne').comp t ha)
    have hd2 : HasDerivAt (fun u : ℝ ↦ 1 - c * u - Real.log (1 - c * u))
        (-c - (1 - c * t)⁻¹ * (-c)) t := by
      rw [show (fun u : ℝ ↦ 1 - c * u - Real.log (1 - c * u)) =
        (fun u ↦ 1 - c * u) - Real.log ∘ (fun u ↦ 1 - c * u) by ext; simp]
      exact hm.sub ((Real.hasDerivAt_log h1m.ne').comp t hm)
    refine (hd1.sub hd2).congr_deriv ?_
    have hA : 1 - (1 + t)⁻¹ * 1 = t / (1 + t) := by
      rw [mul_one, ← one_div, one_sub_div h1p.ne', add_sub_cancel_left]
    have hB : -c - (1 - c * t)⁻¹ * (-c) = c ^ 2 * t / (1 - c * t) := by
      rw [← one_div, div_mul_eq_mul_div, one_mul]
      calc -c - (-c) / (1 - c * t)
          = (-c * (1 - c * t) - (-c)) / (1 - c * t) := by
            rw [sub_div, mul_div_cancel_right₀ _ h1m.ne']
        _ = c ^ 2 * t / (1 - c * t) := by ring
    rw [hA, hB, div_sub_div _ _ h1p.ne' h1m.ne']
    congr 1; ring
  have hct₀ : c * t₀ = 1 - c := by dsimp only [t₀]; field_simp [hc0.ne']
  have hφ : 0 ≤ φ w := by
    rcases le_or_gt w t₀ with hwt₀ | hwt₀
    · have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 t₀)
        (hcont.mono (Icc_subset_Icc_right ht₀1))
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact (hd t ht.1 (ht.2.trans_le ht₀1)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht; rw [(hd t ht.1 (ht.2.trans_le ht₀1)).deriv]
          have := mul_le_mul_of_nonneg_left ht.2.le hc0.le
          exact div_nonneg (mul_nonneg (mul_nonneg ht.1.le (by positivity)) (by linarith))
            (mul_nonneg (by linarith [ht.1]) (hct t (ht.2.le.trans ht₀1)).le))
      have := hmono (left_mem_Icc.mpr ht₀0.le) ⟨hw0, hwt₀⟩ hw0
      have h0 : φ 0 = 0 := by simp [φ]
      linarith
    · have hanti := antitoneOn_of_deriv_nonpos (convex_Icc t₀ b)
        (hcont.mono (Icc_subset_Icc_left ht₀0.le))
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact (hd t (ht₀0.trans ht.1) ht.2).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht; rw [(hd t (ht₀0.trans ht.1) ht.2).deriv]
          have := mul_le_mul_of_nonneg_left ht.1.le hc0.le
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (ht₀0.trans ht.1).le (by positivity))
              (by linarith))
            (mul_nonneg (by linarith [ht₀0.trans ht.1]) (hct t ht.2.le).le))
      have := hanti ⟨hwt₀.le, hw1⟩ (right_mem_Icc.mpr ht₀1) hw1
      have hfb : φ b = 0 := by
        have h1 : 1 + b = 2 * Real.log 2 := by dsimp only [b]; ring
        have h2 : 1 - c * b = Real.log 2 := by linarith [hcb]
        dsimp only [φ]
        rw [h1, h2, Real.log_mul two_ne_zero (by linarith : Real.log 2 ≠ 0)]; ring
      linarith
  simpa [φ, traceLogDetGenerator_apply] using hφ

private lemma skcRobustDelta_le_convexDelta1_term {M N : ℕ} [NeZero M]
    (A_op : (Fin N → ℂ) →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ) (S : ℕ)
    (Sigma : Matrix (Fin M) (Fin M) ℂ) (x : EuclideanSpace ℝ (Fin N))
    (hX : (A_op (realVecToComplex x) + Sigma).PosDef) {β η ε : ℝ}
    (hβ_pos : 0 < β) (hβ_lt : β < hX.isHermitian.minEigenvalue) (hη : 0 < η) (hε : 0 < ε)
    (hτ_nn : 0 ≤ robustnessConstant A_op S) :
    let θ := (2 * Real.log 2 - 1) / Real.log 2
    let r := Real.sqrt ((hX.isHermitian.minEigenvalue - β) / (hX.isHermitian.maxEigenvalue + β))
    let ε' := θ * (1 / hX.isHermitian.maxEigenvalue) * r *
      (traceLogDetInvLeft (traceLogDetGenerator 1 + η) /
        traceLogDetInvRight (traceLogDetGenerator 1 + η)) * (robustnessConstant A_op S * ε)
    skcRobustDelta A_op S Sigma x hX β η ε ≤
      hX.isHermitian.minEigenvalue * r *
        convexDelta1 traceLogDetGenerator traceLogDetInvLeft
          ((M : ℝ)⁻¹ * convexDelta2 traceLogDetGenerator ε') := by
  intro θ r ε'
  have hM : 0 < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hX_min := hX.minEigenvalue_pos
  have hX_max := lt_of_lt_of_le hX_min hX.isHermitian.minEigenvalue_le_maxEigenvalue
  have hsub := sub_pos.mpr hβ_lt; have hadd := add_pos hX_max hβ_pos
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hsub hadd)
  have hrr_eq : r * r = (hX.isHermitian.minEigenvalue - β) / (hX.isHermitian.maxEigenvalue + β) :=
    Real.mul_self_sqrt (div_pos hsub hadd).le
  have hl2_gt := Real.log_two_gt_d9; have hl2_lt := Real.log_two_lt_d9
  have hconv := isSufficientlyConvexTuple_traceLogDet
  have hy_η : traceLogDetGenerator 1 ≤ traceLogDetGenerator 1 + η := by linarith
  have hg₁_pos : 0 < traceLogDetInvLeft (traceLogDetGenerator 1 + η) := (hconv.g₁_mem hy_η).1
  have hg₂_pos : 0 < traceLogDetInvRight (traceLogDetGenerator 1 + η) :=
    lt_of_lt_of_le zero_lt_one (hconv.g₂_mem hy_η)
  have hθ_pos : 0 < θ := div_pos (by linarith) (by linarith)
  have hε'_nn : 0 ≤ ε' := by positivity
  have hl4_eq : Real.log 4 - 1 = 2 * Real.log 2 - 1 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; ring
  have hl4_pos : 0 < Real.log 4 - 1 := by rw [hl4_eq]; linarith
  have hl4_ne : 2 * Real.log 2 - 1 ≠ 0 := by linarith
  have hl2_ne : Real.log 2 ≠ 0 := by linarith
  rw [skcRobustDelta_def]
  rcases le_or_gt ε' ((Real.log 4 - 1) * (M : ℝ)) with hε'_le | hε'_gt
  · set w : ℝ := (M : ℝ)⁻¹ * ε'; set c : ℝ := (1 - Real.log 2) / (2 * Real.log 2 - 1)
    have hw_nn : 0 ≤ w := by positivity
    have hw_le : w ≤ 2 * Real.log 2 - 1 := by
      rw [← hl4_eq]
      exact (mul_le_mul_of_nonneg_left hε'_le (by positivity)).trans_eq (by field_simp [hM.ne'])
    have hbern := bernoulli_log_div_le (NeZero.pos M) hw_nn
    have hMw_eq : (M : ℝ) * w = ε' := by dsimp only [w]; field_simp [hM.ne']
    have h1mcw_mem : 1 - c * w ∈ Ioc 0 1 := by
      have hc_pos : 0 < c := div_pos (by linarith) (by linarith)
      have hcw_le : c * w ≤ 1 - Real.log 2 :=
        (mul_le_mul_of_nonneg_left hw_le hc_pos.le).trans_eq
          (by dsimp only [c]; exact div_mul_cancel₀ _ hl4_ne)
      exact ⟨by linarith, by linarith [mul_nonneg hc_pos.le hw_nn]⟩
    have hy1 := hconv.toSufficientlyNiceTuple.apply_ge_one h1mcw_mem.1
    have h1pw_ge : traceLogDetGenerator (1 + w) ≤
        traceLogDetGenerator 1 + (M : ℝ)⁻¹ * convexDelta2 traceLogDetGenerator ε' := by
      rw [convexDelta2_apply, traceLogDetGenerator_apply, traceLogDetGenerator_apply,
        traceLogDetGenerator_apply, Real.log_one, sub_zero, ← hMw_eq, ← div_eq_inv_mul,
        show 1 + (M : ℝ) * w - Real.log (1 + (M : ℝ) * w) - 1 =
          (M : ℝ) * w - Real.log (1 + (M : ℝ) * w) by ring]
      linarith
    have hasym := traceLogDet_asym_ineq hw_nn hw_le
    have hg₁_anti := hconv.strictAntiOn_g₁.antitoneOn hy1 (hy1.trans (hasym.trans h1pw_ge))
      (hasym.trans h1pw_ge)
    rw [hconv.g₁_left_inv h1mcw_mem] at hg₁_anti
    have hcw_le_δ₁ : c * w ≤ convexDelta1 traceLogDetGenerator traceLogDetInvLeft
        ((M : ℝ)⁻¹ * convexDelta2 traceLogDetGenerator ε') := by
      rw [convexDelta1_apply]; linarith
    have hlam_l : traceLogDetInvLeft (traceLogDetGenerator 1 + η) =
        -Real.lambertW (-Real.exp (-(1 + η))) := by
      rw [traceLogDetInvLeft_apply, traceLogDetGenerator_apply, Real.log_one, sub_zero]
    have hlam_r : traceLogDetInvRight (traceLogDetGenerator 1 + η) =
        -Real.lambertWNeg (-Real.exp (-(1 + η))) := by
      rw [traceLogDetInvRight_apply, traceLogDetGenerator_apply, Real.log_one, sub_zero]
    have hlam_r_ne : Real.lambertWNeg (-Real.exp (-(1 + η))) ≠ 0 := by linarith
    have hθc : c * θ = (1 - Real.log 2) / Real.log 2 := by
      dsimp only [c, θ]
      rw [div_mul_div_comm, mul_comm (2 * Real.log 2 - 1) (Real.log 2),
        mul_div_mul_right _ _ hl4_ne]
    have hid : hX.isHermitian.minEigenvalue * r * (c * w) =
        (((1 - Real.log 2) * (M : ℝ)⁻¹ * robustnessConstant A_op S) / Real.log 2) *
          (hX.isHermitian.minEigenvalue / hX.isHermitian.maxEigenvalue) *
          ((hX.isHermitian.minEigenvalue - β) / (hX.isHermitian.maxEigenvalue + β)) *
          (Real.lambertW (-Real.exp (-(1 + η))) /
            Real.lambertWNeg (-Real.exp (-(1 + η)))) * ε := by
      calc hX.isHermitian.minEigenvalue * r * (c * w)
          = hX.isHermitian.minEigenvalue * (r * r) * (M : ℝ)⁻¹ * (c * θ) *
              (1 / hX.isHermitian.maxEigenvalue) *
              (traceLogDetInvLeft (traceLogDetGenerator 1 + η) /
                traceLogDetInvRight (traceLogDetGenerator 1 + η)) *
              (robustnessConstant A_op S * ε) := by dsimp only [w, ε']; ring
        _ = _ := by
            rw [hrr_eq, hθc, hlam_l, hlam_r, neg_div_neg_eq]; ring
    refine (min_le_left _ _).trans ((min_le_left _ _).trans ?_)
    rw [← hid]; exact mul_le_mul_of_nonneg_left hcw_le_δ₁ (mul_nonneg hX_min.le hr_pos.le)
  · have hM_inv : (M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (NeZero.pos M))
    have hmono_ε' : traceLogDetGenerator (1 + (Real.log 4 - 1) * (M : ℝ)) ≤
        traceLogDetGenerator (1 + ε') :=
      hconv.strictMonoOn_Ici.monotoneOn
        (mem_Ici.mpr (by linarith [mul_pos hl4_pos hM]))
        (mem_Ici.mpr (by linarith [mul_pos hl4_pos hM]))
        (by linarith)
    have hconv_ε' : traceLogDetGenerator (1 + (Real.log 4 - 1)) ≤
        traceLogDetGenerator 1 + (M : ℝ)⁻¹ *
          (traceLogDetGenerator (1 + (Real.log 4 - 1) * (M : ℝ)) - traceLogDetGenerator 1) := by
      have hc := hconv.convexOn_Ici.2 self_mem_Ici
        (by linarith [mul_pos hl4_pos hM] : (1 : ℝ) ≤ 1 + (Real.log 4 - 1) * (M : ℝ))
        (sub_nonneg.mpr hM_inv) (inv_nonneg.mpr hM.le) (by ring)
      have hcomb : (1 - (M : ℝ)⁻¹) • (1 : ℝ) + (M : ℝ)⁻¹ • (1 + (Real.log 4 - 1) * (M : ℝ)) =
          1 + (Real.log 4 - 1) := by simp only [smul_eq_mul]; field_simp [hM.ne']; ring
      rw [hcomb] at hc; simp only [smul_eq_mul] at hc; linarith
    have hg_le : traceLogDetGenerator (1 + (Real.log 4 - 1)) ≤
        traceLogDetGenerator 1 + (M : ℝ)⁻¹ * convexDelta2 traceLogDetGenerator ε' := by
      rw [convexDelta2_apply]
      have hm := mul_le_mul_of_nonneg_left hmono_ε' (inv_nonneg.mpr hM.le); linarith
    have hy_ε₀ :=
      hconv.toSufficientlyNiceTuple.apply_ge_one (by linarith : 0 < 1 + (Real.log 4 - 1))
    have hg₁_le := hconv.strictAntiOn_g₁.antitoneOn hy_ε₀ (hy_ε₀.trans hg_le) hg_le
    have hlog4_val : 1 - traceLogDetInvLeft (traceLogDetGenerator (1 + (Real.log 4 - 1))) =
        1 - Real.log 2 := by
      have hlog4_pos : 0 < Real.log 4 := by linarith [hl4_eq]
      rw [show 1 + (Real.log 4 - 1) = Real.log 4 by ring, traceLogDetInvLeft_apply,
        traceLogDetGenerator_apply]
      have hexp4 : -Real.exp (-(Real.log 4 - Real.log (Real.log 4))) = -Real.log 4 / 4 := by
        rw [neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log hlog4_pos, Real.exp_neg,
          Real.exp_log (by norm_num : (0 : ℝ) < 4)]; ring
      rw [hexp4, lambertW_neg_log_four_div_four]; ring
    have hc5 : hX.isHermitian.minEigenvalue * r * (1 - Real.log 2) ≤
        hX.isHermitian.minEigenvalue * r * convexDelta1 traceLogDetGenerator traceLogDetInvLeft
          ((M : ℝ)⁻¹ * convexDelta2 traceLogDetGenerator ε') := by
      rw [← hlog4_val, convexDelta1_apply]
      exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hX_min.le hr_pos.le)
    refine (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans ?_))
    exact hc5.trans_eq' (by ring)

private lemma norm_wz_le_of_sandwich_bounds {M : ℕ} [NeZero M]
    {g g₁ g₂ δ₁ δ₂ : ℝ → ℝ} (hg : IsSufficientlyNiceTuple g g₁ g₂ δ₁ δ₂)
    {H : Set (Matrix (Fin M) (Fin M) ℂ)} (hH_sub : H ⊆ {A | A.PosDef})
    {X W Z : Matrix (Fin M) (Fin M) ℂ} (hX_mem : X ∈ H) (hW : W.PosDef)
    {β η ε' : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < (hH_sub hX_mem).isHermitian.minEigenvalue)
    (hη : 0 < η) (hε' : 0 < ε') (hXW_β : ‖X - W‖ ≤ β)
    (hXW_1 : ‖X - W‖ ≤ (hH_sub hX_mem).isHermitian.minEigenvalue *
      Real.sqrt (((hH_sub hX_mem).isHermitian.minEigenvalue - β) /
        ((hH_sub hX_mem).isHermitian.maxEigenvalue + β)) * δ₁ ((M : ℝ)⁻¹ * δ₂ ε'))
    (hXW_η : ‖X - W‖ ≤ (hH_sub hX_mem).isHermitian.minEigenvalue *
      Real.sqrt (((hH_sub hX_mem).isHermitian.minEigenvalue - β) /
        ((hH_sub hX_mem).isHermitian.maxEigenvalue + β)) * δ₁ (η / (M : ℝ)))
    (hZ_mem : Z ∈ H) (hZ_min : IsMinOn (fun Z' ↦ covEstimatorObj g Z' W) H Z) :
    ‖W - Z‖ ≤ (hH_sub hX_mem).isHermitian.maxEigenvalue /
      Real.sqrt (((hH_sub hX_mem).isHermitian.minEigenvalue - β) /
        ((hH_sub hX_mem).isHermitian.maxEigenvalue + β)) *
      (g₂ (g 1 + η) / g₁ (g 1 + η)) * ε' := by
  set hX : X.PosDef := hH_sub hX_mem; have hZ : Z.PosDef := hH_sub hZ_mem
  set r : ℝ := Real.sqrt ((hX.isHermitian.minEigenvalue - β) / (hX.isHermitian.maxEigenvalue + β))
  have hX_max := lt_of_lt_of_le hX.minEigenvalue_pos hX.isHermitian.minEigenvalue_le_maxEigenvalue
  have hadd := add_pos hX_max hβ_pos
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hβ_lt) hadd)
  have hy_η : g 1 ≤ g 1 + η := by linarith
  have hg₁_pos : 0 < g₁ (g 1 + η) := (hg.g₁_mem hy_η).1
  have hfZW_ε' : covEstimatorObj g Z W ≤ (M : ℝ) * g 1 + δ₂ ε' :=
    (hZ_min hX_mem).trans (covEstimatorObj_le_of_opNorm_le_niceDelta3 hg hX hW hβ_pos hβ_lt
      (hg.δ₂_pos hε')
      (by rw [niceDelta3_def, ← inv_mul_eq_div (M : ℝ) (δ₂ ε')]; exact le_min hXW_1 hXW_β))
  have hS := isHermitian_sandwichMatrix hZ.isHermitian W
  have hS1_norm : ‖sandwichMatrix Z W - 1‖ ≤ ε' := by
    have hS_eig : ∀ m : Fin M, |sortedEig hS m - 1| ≤ ε' := fun m ↦ by
      refine hg.explicit_minimizer hε' (sortedEig_pos_of_posDef (posDef_sandwichMatrix hZ hW) m) ?_
      have hsplit :=
        Finset.add_sum_erase Finset.univ (fun m' ↦ g (sortedEig hS m')) (Finset.mem_univ m)
      have hcard : ((Finset.univ.erase m).card : ℝ) = (M : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_fin,
          Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)), Nat.cast_one]
      have hrest : ((M : ℝ) - 1) * g 1 ≤ ∑ m' ∈ Finset.univ.erase m, g (sortedEig hS m') := by
        rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun m' _ ↦
          hg.apply_ge_one (sortedEig_pos_of_posDef (posDef_sandwichMatrix hZ hW) m')
      rw [covEstimatorObj_of_isHermitian g hS] at hfZW_ε'; linarith
    have hI : (1 : Matrix (Fin M) (Fin M) ℂ).IsHermitian := isHermitian_one; have hS1 := hS.sub hI
    have hmin_eq : hS1.minEigenvalue = sortedEig hS 0 - 1 := by
      rw [sortedEig_zero]; refine le_antisymm ?_ ?_
      · have hle := hS1.le_minEigenvalue_add hI
        rw [(hS1.add hI).minEigenvalue_congr (sub_add_cancel _ 1) hS,
          IsHermitian.minEigenvalue_one] at hle; linarith
      · have hle := hS.le_minEigenvalue_add hI.neg
        rw [(hS.add hI.neg).minEigenvalue_congr (sub_eq_add_neg _ 1).symm hS1,
          hI.minEigenvalue_neg, IsHermitian.maxEigenvalue_one] at hle; linarith
    have hmax_congr : ∀ {A B : Matrix (Fin M) (Fin M) ℂ} (h : A = B) (hA : A.IsHermitian)
        (hB : B.IsHermitian), hA.maxEigenvalue = hB.maxEigenvalue := fun h _ _ ↦ by subst h; rfl
    have hmax_eq : hS1.maxEigenvalue =
        sortedEig hS ⟨M - 1, Nat.sub_lt (NeZero.pos M) Nat.one_pos⟩ - 1 := by
      rw [sortedEig_last]; refine le_antisymm ?_ ?_
      · have hle := hS.maxEigenvalue_add_le hI.neg
        rw [hmax_congr (sub_eq_add_neg _ 1).symm (hS.add hI.neg) hS1,
          hI.maxEigenvalue_neg, IsHermitian.minEigenvalue_one] at hle; linarith
      · have hle := hS1.maxEigenvalue_add_le hI
        rw [hmax_congr (sub_add_cancel _ 1) (hS1.add hI) hS,
          IsHermitian.maxEigenvalue_one] at hle; linarith
    rw [hS1.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue, hmin_eq, hmax_eq]
    exact max_le (hS_eig 0) (hS_eig _)
  have hW_nn : 0 ≤ W := hW.posSemidef.nonneg
  have hsqrt_unit : IsUnit (CFC.sqrt W).det := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_of_mul_isUnit_left (by rw [CFC.sqrt_mul_sqrt_self W]; exact hW.isUnit))
  have hWZ_fac : W - Z = Z * (CFC.sqrt W)⁻¹ * (sandwichMatrix Z W - 1) * CFC.sqrt W := by
    have hZ_det := (Matrix.isUnit_iff_isUnit_det Z).mp hZ.isUnit; symm
    rw [sandwichMatrix_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.mul_assoc Z (CFC.sqrt W)⁻¹ (CFC.sqrt W), Matrix.nonsing_inv_mul _ hsqrt_unit,
      Matrix.mul_one]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (CFC.sqrt W)⁻¹, Matrix.nonsing_inv_mul _ hsqrt_unit, Matrix.one_mul,
      CFC.sqrt_mul_sqrt_self W, ← Matrix.mul_assoc Z Z⁻¹, Matrix.mul_nonsing_inv Z hZ_det,
      Matrix.one_mul]
  have hW_min := hW.minEigenvalue_pos
  have hW_max := le_trans hW_min.le hW.isHermitian.minEigenvalue_le_maxEigenvalue
  have hWZ_1 : ‖W - Z‖ ≤ hZ.isHermitian.maxEigenvalue *
      Real.sqrt (hW.isHermitian.maxEigenvalue / hW.isHermitian.minEigenvalue) * ε' := by
    rw [hWZ_fac]
    have hmul : ‖Z * (CFC.sqrt W)⁻¹ * (sandwichMatrix Z W - 1) * CFC.sqrt W‖ ≤
        ‖Z‖ * ‖(CFC.sqrt W)⁻¹‖ * ‖sandwichMatrix Z W - 1‖ * ‖CFC.sqrt W‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
        (norm_nonneg _))
    refine hmul.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS1_norm
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))) (norm_nonneg _)).trans_eq ?_)
    have hnorm_inv : ‖(CFC.sqrt W)⁻¹‖ = (Real.sqrt hW.isHermitian.minEigenvalue)⁻¹ := by
      have hWinv_nn : 0 ≤ W⁻¹ := hW.inv.posSemidef.nonneg
      rw [hW.posSemidef.inv_sqrt, CFC.norm_sqrt W⁻¹ hWinv_nn,
        hW.l2_opNorm_inv_eq_inv_minEigenvalue, Real.sqrt_inv]
    rw [hZ.posSemidef.l2_opNorm_eq_maxEigenvalue, hnorm_inv, CFC.norm_sqrt W hW_nn,
      hW.posSemidef.l2_opNorm_eq_maxEigenvalue, Real.sqrt_div hW_max, div_eq_mul_inv]; ring
  have hWX_β : ‖W - X‖ ≤ β := norm_sub_rev X W ▸ hXW_β
  have hr_mul :
      Real.sqrt (hW.isHermitian.maxEigenvalue / hW.isHermitian.minEigenvalue) * r ≤ 1 := by
    have hW_lo := sortedEig_zero hW.isHermitian ▸ (opNormBall_ev_bound hX hW hWX_β 0).1
    have hW_hi := sortedEig_last hW.isHermitian ▸ (opNormBall_ev_bound hX hW hWX_β _).2
    rw [← Real.sqrt_mul (div_nonneg hW_max hW_min.le), ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by
      rw [div_mul_div_comm, div_le_one (mul_pos hW_min hadd), mul_comm hW.isHermitian.minEigenvalue]
      exact mul_le_mul hW_hi hW_lo (sub_pos.mpr hβ_lt).le hadd.le)
  have hfXW_η := covEstimatorObj_le_of_opNorm_le_niceDelta3 hg hX hW hβ_pos hβ_lt hη
    (by rw [niceDelta3_def]; exact le_min hXW_η hXW_β)
  have hγ_η : (M : ℝ) * g 1 ≤ (M : ℝ) * g 1 + η := by linarith
  have hγ_sub : (M : ℝ) * g 1 + η - ((M : ℝ) - 1) * g 1 = g 1 + η := by ring
  have hZ_hi : hZ.isHermitian.maxEigenvalue ≤ hW.isHermitian.maxEigenvalue / g₁ (g 1 + η) := by
    rw [← sortedEig_last hZ.isHermitian, ← hγ_sub]
    exact (levelSet_ev_bound_one hg hH_sub hW hγ_η hZ_mem ((hZ_min hX_mem).trans hfXW_η) _).2
  have hW_hi_η : hW.isHermitian.maxEigenvalue ≤ hX.isHermitian.maxEigenvalue * g₂ (g 1 + η) := by
    rw [← sortedEig_last hW.isHermitian, ← hγ_sub]
    exact (levelSet_ev_bound_two hg hX hW hγ_η hfXW_η _).2
  have hZ_bound : hZ.isHermitian.maxEigenvalue ≤
      hX.isHermitian.maxEigenvalue * (g₂ (g 1 + η) / g₁ (g 1 + η)) :=
    hZ_hi.trans ((div_le_div_of_nonneg_right hW_hi_η hg₁_pos.le).trans_eq (mul_div_assoc _ _ _))
  have hcond_le : Real.sqrt (hW.isHermitian.maxEigenvalue / hW.isHermitian.minEigenvalue) ≤ 1 / r :=
    (le_div_iff₀ hr_pos).mpr hr_mul
  have hg₂_pos : 0 < g₂ (g 1 + η) := lt_of_lt_of_le zero_lt_one (hg.g₂_mem hy_η)
  have hX_max_nn := hX_max.le
  have hZ_max_nn := le_trans hZ.minEigenvalue_pos.le hZ.isHermitian.minEigenvalue_le_maxEigenvalue
  calc ‖W - Z‖
      ≤ hZ.isHermitian.maxEigenvalue *
          Real.sqrt (hW.isHermitian.maxEigenvalue / hW.isHermitian.minEigenvalue) * ε' := hWZ_1
    _ ≤ (hX.isHermitian.maxEigenvalue * (g₂ (g 1 + η) / g₁ (g 1 + η))) * (1 / r) * ε' := by
        gcongr
    _ = hX.isHermitian.maxEigenvalue / r * (g₂ (g 1 + η) / g₁ (g 1 + η)) * ε' := by ring

/-- **Relaxed ML robustness under SKC**: if `A_op` has SKC of order `S`, `H = {A_op z + Sigma}`
lies in `HPD^M`, `x ∈ Σ_S^N ∩ ℝ_+^N`, `0 < β < λ_1(A_op x + Sigma)`, `η > 0`, `ε > 0`, and
`W ∈ HPD^M` satisfies `‖W - (A_op x + Sigma)‖_{2 → 2} ≤ skcRobustDelta ... ε`, then a minimizer of
`z ↦ traceLogDetObj (A_op z + Sigma) W` on `ℝ_+^N` exists and every such minimizer `z` satisfies
`‖x - z‖_2 ≤ ε`. -/
theorem relaxedML_error_le_of_skcRobustDelta {M N : ℕ} [NeZero M] [NeZero N]
    {A_op : (Fin N → ℂ) →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ} {S : ℕ}
    (hSKC : HasSignedKernelCondition A_op S) {Sigma : Matrix (Fin M) (Fin M) ℂ}
    (hH : ∀ z ∈ nonnegVecSet N, (A_op (realVecToComplex z) + Sigma).PosDef)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ sparseVecSet N S ∩ nonnegVecSet N)
    {β η ε : ℝ} (hβ_pos : 0 < β)
    (hβ_lt : β < (hH x hx.2).isHermitian.minEigenvalue) (hη : 0 < η) (hε : 0 < ε)
    {W : Matrix (Fin M) (Fin M) ℂ} (hW : W.PosDef)
    (hWX : ‖W - (A_op (realVecToComplex x) + Sigma)‖ ≤
      skcRobustDelta A_op S Sigma x (hH x hx.2) β η ε) :
    (∃ z ∈ nonnegVecSet N,
      IsMinOn (fun z' ↦ traceLogDetObj (A_op (realVecToComplex z') + Sigma) W)
        (nonnegVecSet N) z) ∧
    ∀ z ∈ nonnegVecSet N,
      IsMinOn (fun z' ↦ traceLogDetObj (A_op (realVecToComplex z') + Sigma) W)
        (nonnegVecSet N) z → ‖x - z‖ ≤ ε := by
  let H : Set (Matrix (Fin M) (Fin M) ℂ) := {A_op (realVecToComplex z) + Sigma | z ∈ nonnegVecSet N}
  have hH_sub : H ⊆ {A | A.PosDef} := by rintro Z ⟨z, hz, rfl⟩; exact hH z hz
  have hH_closed :
      IsClosed ((Subtype.val : {A : Matrix (Fin M) (Fin M) ℂ | A.PosDef} → _) ⁻¹' H) :=
    (isClosed_add_image_nonnegVecSet hSKC Sigma).preimage continuous_subtype_val
  have hX_mem : A_op (realVecToComplex x) + Sigma ∈ H := ⟨x, hx.2, rfl⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨Z, ⟨z, hz, rfl⟩, hZ_min⟩ :=
      exists_traceLogDet_minimizer hH_sub hH_closed ⟨_, hX_mem⟩ hW
    exact ⟨z, hz, fun z' hz' ↦ hZ_min ⟨z', hz', rfl⟩⟩
  · intro z hz hz_min
    have hZ_mem : A_op (realVecToComplex z) + Sigma ∈ H := ⟨z, hz, rfl⟩
    have hZ_min : IsMinOn (fun Z' ↦ covEstimatorObj traceLogDetGenerator Z' W) H
        (A_op (realVecToComplex z) + Sigma) := by
      rintro Z' ⟨z', hz', rfl⟩
      have hle := hz_min hz'; dsimp only [Set.mem_ofPred_eq] at hle ⊢
      rw [traceLogDetObj_eq_covEstimatorObj_add_log_det (hH z hz) hW,
        traceLogDetObj_eq_covEstimatorObj_add_log_det (hH z' hz') hW] at hle
      linarith
    have hX := hH x hx.2; have hτ := robustnessConstant_pos A_op hSKC
    have hX_min := hX.minEigenvalue_pos
    have hX_max := lt_of_lt_of_le hX_min hX.isHermitian.minEigenvalue_le_maxEigenvalue
    have hl2_gt := Real.log_two_gt_d9; have hl2_lt := Real.log_two_lt_d9
    set θ := (2 * Real.log 2 - 1) / Real.log 2
    set r := Real.sqrt ((hX.isHermitian.minEigenvalue - β) / (hX.isHermitian.maxEigenvalue + β))
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hβ_lt) (add_pos hX_max hβ_pos))
    have hconv := isSufficientlyConvexTuple_traceLogDet
    have hy_η : traceLogDetGenerator 1 ≤ traceLogDetGenerator 1 + η := by linarith
    have hg₁_pos : 0 < traceLogDetInvLeft (traceLogDetGenerator 1 + η) := (hconv.g₁_mem hy_η).1
    have hg₁_le_one : traceLogDetInvLeft (traceLogDetGenerator 1 + η) ≤ 1 := (hconv.g₁_mem hy_η).2
    have hg₂_ge : 1 ≤ traceLogDetInvRight (traceLogDetGenerator 1 + η) := hconv.g₂_mem hy_η
    have hg₂_pos : 0 < traceLogDetInvRight (traceLogDetGenerator 1 + η) :=
      lt_of_lt_of_le zero_lt_one hg₂_ge
    have hlam_l : traceLogDetInvLeft (traceLogDetGenerator 1 + η) =
        -Real.lambertW (-Real.exp (-(1 + η))) := by
      rw [traceLogDetInvLeft_apply, traceLogDetGenerator_apply, Real.log_one, sub_zero]
    have hlam_r : traceLogDetInvRight (traceLogDetGenerator 1 + η) =
        -Real.lambertWNeg (-Real.exp (-(1 + η))) := by
      rw [traceLogDetInvRight_apply, traceLogDetGenerator_apply, Real.log_one, sub_zero]
    have hM_inv : (M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (NeZero.pos M))
    have hlam_eig : hX.isHermitian.minEigenvalue / hX.isHermitian.maxEigenvalue ≤ 1 :=
      (div_le_one hX_max).mpr hX.isHermitian.minEigenvalue_le_maxEigenvalue
    have hbeta_rat : (hX.isHermitian.minEigenvalue - β) / (hX.isHermitian.maxEigenvalue + β) ≤ 1 :=
      (div_le_one (add_pos hX_max hβ_pos)).mpr
        (by linarith [hX.isHermitian.minEigenvalue_le_maxEigenvalue])
    have hlam_rat : Real.lambertW (-Real.exp (-(1 + η))) /
        Real.lambertWNeg (-Real.exp (-(1 + η))) ≤ 1 := by
      rw [← neg_div_neg_eq, ← hlam_l, ← hlam_r]
      exact (div_le_one hg₂_pos).mpr (hg₁_le_one.trans hg₂_ge)
    have hlam_nn : 0 ≤ Real.lambertW (-Real.exp (-(1 + η))) /
        Real.lambertWNeg (-Real.exp (-(1 + η))) := by
      rw [← neg_div_neg_eq, ← hlam_l, ← hlam_r]; positivity
    have h1m : 0 ≤ 1 - Real.log 2 := by linarith
    have hX_eig_nn : 0 ≤ hX.isHermitian.minEigenvalue / hX.isHermitian.maxEigenvalue := by
      positivity
    have hbeta_nn : 0 ≤ (hX.isHermitian.minEigenvalue - β) /
        (hX.isHermitian.maxEigenvalue + β) :=
      div_nonneg (sub_pos.mpr hβ_lt).le (add_pos hX_max hβ_pos).le
    have hXW_1mθ : ‖(A_op (realVecToComplex x) + Sigma) - W‖ ≤
        (1 - θ) * (robustnessConstant A_op S * ε) := by
      have h1 : skcRobustDelta A_op S Sigma x hX β η ε ≤
          ((((1 - Real.log 2) * (M : ℝ)⁻¹ * robustnessConstant A_op S) / Real.log 2) *
            (hX.isHermitian.minEigenvalue / hX.isHermitian.maxEigenvalue) *
            ((hX.isHermitian.minEigenvalue - β) / (hX.isHermitian.maxEigenvalue + β)) *
            (Real.lambertW (-Real.exp (-(1 + η))) /
              Real.lambertWNeg (-Real.exp (-(1 + η)))) * ε) := by
        rw [skcRobustDelta_def]; exact (min_le_left _ _).trans (min_le_left _ _)
      have h1mθ_eq : 1 - θ = (1 - Real.log 2) / Real.log 2 := by
        dsimp only [θ]; field_simp [(by linarith : Real.log 2 ≠ 0)]; ring
      refine (norm_sub_rev W _ ▸ hWX).trans (h1.trans ?_)
      calc _ ≤ (((1 - Real.log 2) * 1 * robustnessConstant A_op S) / Real.log 2) *
            1 * 1 * 1 * ε := by gcongr
        _ = (1 - θ) * (robustnessConstant A_op S * ε) := by rw [h1mθ_eq]; ring
    have hXW_β : ‖(A_op (realVecToComplex x) + Sigma) - W‖ ≤ β := by
      refine (norm_sub_rev W _ ▸ hWX).trans ?_; rw [skcRobustDelta_def]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hXW_η : ‖(A_op (realVecToComplex x) + Sigma) - W‖ ≤
        hX.isHermitian.minEigenvalue * r *
          convexDelta1 traceLogDetGenerator traceLogDetInvLeft (η / (M : ℝ)) := by
      refine (norm_sub_rev W _ ▸ hWX).trans ?_
      rw [skcRobustDelta_def, convexDelta1_apply, traceLogDetInvLeft_apply,
        traceLogDetGenerator_apply, Real.log_one, sub_zero, sub_neg_eq_add]
      exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    set ε' := θ * (1 / hX.isHermitian.maxEigenvalue) * r *
      (traceLogDetInvLeft (traceLogDetGenerator 1 + η) /
        traceLogDetInvRight (traceLogDetGenerator 1 + η)) * (robustnessConstant A_op S * ε)
    have hθ_pos : 0 < θ := div_pos (by linarith) (by linarith)
    have hε'_pos : 0 < ε' := by positivity
    have hXW_1 := (norm_sub_rev W _ ▸ hWX).trans
      (skcRobustDelta_le_convexDelta1_term A_op S Sigma x hX hβ_pos hβ_lt hη hε hτ.le)
    have hWZ_θ : ‖W - (A_op (realVecToComplex z) + Sigma)‖ ≤
        θ * (robustnessConstant A_op S * ε) := by
      have hraw := norm_wz_le_of_sandwich_bounds hconv.toSufficientlyNiceTuple hH_sub hX_mem hW
        hβ_pos hβ_lt hη hε'_pos hXW_β hXW_1 hXW_η hZ_mem hZ_min
      change ‖W - (A_op (realVecToComplex z) + Sigma)‖ ≤
        hX.isHermitian.maxEigenvalue / r *
          (traceLogDetInvRight (traceLogDetGenerator 1 + η) /
            traceLogDetInvLeft (traceLogDetGenerator 1 + η)) * ε' at hraw
      refine hraw.trans_eq ?_; dsimp only [ε']
      field_simp [hX_max.ne', hr_pos.ne', hg₁_pos.ne', hg₂_pos.ne']
    have hXZ_le : ‖(A_op (realVecToComplex x) + Sigma) - (A_op (realVecToComplex z) + Sigma)‖ ≤
        robustnessConstant A_op S * ε :=
      (norm_sub_le_norm_sub_add_norm_sub _ W _).trans
        ((add_le_add hXW_1mθ hWZ_θ).trans_eq (by ring))
    by_cases hzx : z = x
    · subst hzx; simpa using hε.le
    · have hτ_mul : robustnessConstant A_op S * ‖z - x‖ ≤ ‖A_op (realVecToComplex (z - x))‖ :=
        (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hzx))).mp
          (robustnessConstant_le_div A_op S hz hx hzx)
      have hAZX : A_op (realVecToComplex (z - x)) =
          (A_op (realVecToComplex z) + Sigma) - (A_op (realVecToComplex x) + Sigma) := by
        rw [realVecToComplex_sub, map_sub]; abel
      rw [norm_sub_rev x z]
      refine le_of_mul_le_mul_left (hτ_mul.trans ?_) hτ
      rwa [hAZX, norm_sub_rev]

/-- Existential robustness modulus for the relaxed ML estimator under SKC (all `N : ℕ`). -/
theorem exists_skc_robust_modulus {M N : ℕ} [NeZero M]
    {A_op : (Fin N → ℂ) →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ} {S : ℕ}
    (hSKC : HasSignedKernelCondition A_op S) {Sigma : Matrix (Fin M) (Fin M) ℂ}
    (hH : ∀ z ∈ nonnegVecSet N, (A_op (realVecToComplex z) + Sigma).PosDef)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ sparseVecSet N S ∩ nonnegVecSet N)
    {β η : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < (hH x hx.2).isHermitian.minEigenvalue) (hη : 0 < η) :
    ∃ δ : ℝ → ℝ, (∀ ε > 0, 0 < δ ε) ∧
      ∀ ε > 0, ∀ W : Matrix (Fin M) (Fin M) ℂ, W.PosDef →
        ‖W - (A_op (realVecToComplex x) + Sigma)‖ ≤ δ ε →
        (∃ z ∈ nonnegVecSet N,
          IsMinOn (fun z' ↦ traceLogDetObj (A_op (realVecToComplex z') + Sigma) W)
            (nonnegVecSet N) z) ∧
        ∀ z ∈ nonnegVecSet N,
          IsMinOn (fun z' ↦ traceLogDetObj (A_op (realVecToComplex z') + Sigma) W)
            (nonnegVecSet N) z → ‖x - z‖ ≤ ε := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨fun ε ↦ ε, fun _ hε ↦ hε, fun _ hε _ _ _ ↦
      ⟨⟨0, zero_mem_nonnegVecSet 0, fun z' _ ↦ by dsimp; rw [Subsingleton.elim z' 0]⟩,
        fun z _ _ ↦ by rw [Subsingleton.elim x z, sub_self, norm_zero]; exact hε.le⟩⟩
  · have : NeZero N := ⟨Nat.ne_of_gt hN⟩
    exact ⟨fun ε ↦ skcRobustDelta A_op S Sigma x (hH x hx.2) β η ε,
      fun _ hε ↦ skcRobustDelta_pos hSKC Sigma x (hH x hx.2) hβ_pos hβ_lt hη hε,
      fun _ hε _ hW hWX ↦ relaxedML_error_le_of_skcRobustDelta hSKC hH hx hβ_pos hβ_lt hη hε hW hWX⟩

/-- Universal small-$\varepsilon$ separation between `skcRobustDelta` and the scaled
trace-log-det modulus $\delta_{\mathrm{tld}}(\frac{\tau(\mathcal{A})}{2}\varepsilon)$:
`skcRobustDelta` equals $4\,\delta_{\mathrm{tld}}(\frac{\tau(\mathcal{A})}{2}\varepsilon)$ and
is strictly unequal to $\delta_{\mathrm{tld}}(\frac{\tau(\mathcal{A})}{2}\varepsilon)$ for all
sufficiently small $\varepsilon > 0$, refuting the factor-of-$4$ identification on line 150 of
`Sections/proof_signed_kernel_condition.tex`. -/
theorem exists_skcRobustDelta_ne_traceLogDetRobustDelta_half {M N : ℕ} [NeZero M] [NeZero N]
    {A_op : (Fin N → ℂ) →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ} {S : ℕ}
    (hSKC : HasSignedKernelCondition A_op S) (Sigma : Matrix (Fin M) (Fin M) ℂ)
    (x : EuclideanSpace ℝ (Fin N)) (hX : (A_op (realVecToComplex x) + Sigma).PosDef)
    {β η : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < hX.isHermitian.minEigenvalue) (hη : 0 < η) :
    ∃ r > 0, ∀ ε ∈ Ioo 0 r,
      skcRobustDelta A_op S Sigma x hX β η ε =
        4 * traceLogDetRobustDelta hX β η (robustnessConstant A_op S / 2 * ε) ∧
      skcRobustDelta A_op S Sigma x hX β η ε ≠
        traceLogDetRobustDelta hX β η (robustnessConstant A_op S / 2 * ε) := by
  have hτ := robustnessConstant_pos A_op hSKC
  obtain ⟨c, hc, r, hr, hlin⟩ := traceLogDetRobustDelta_eventually_linear hX hβ_pos hβ_lt hη
  refine ⟨r / (2 * robustnessConstant A_op S), by positivity, fun ε hε ↦ ?_⟩
  have hlt2 : 2 * robustnessConstant A_op S * ε < r := (lt_div_iff₀' (by positivity)).mp hε.2
  have hlt_half : robustnessConstant A_op S / 2 * ε < r := by nlinarith [hε.1]
  have h1 : skcRobustDelta A_op S Sigma x hX β η ε =
      c * (2 * robustnessConstant A_op S * ε) := by
    rw [skcRobustDelta_eq_traceLogDetRobustDelta, hlin _ ⟨mul_pos (mul_pos two_pos hτ) hε.1, hlt2⟩]
  have h2 : traceLogDetRobustDelta hX β η (robustnessConstant A_op S / 2 * ε) =
      c * (robustnessConstant A_op S / 2 * ε) :=
    hlin _ ⟨mul_pos (half_pos hτ) hε.1, hlt_half⟩
  rw [h1, h2]
  exact ⟨by ring, fun h ↦ by linarith [mul_pos (mul_pos hc hτ) hε.1]⟩

end SKCRobustness

/-! ### 2. Exact Minimizer Equivalence Under the Signed Kernel Condition -/

section SKCRecovery

/-- Kernel characterization of unperturbed relaxed ML minimizers: for $x, z \in \mathbb{R}_+^N$,
`z` minimizes `z' ↦ traceLogDetObj (A_op z' + Sigma) (A_op x + Sigma)` on $\mathbb{R}_+^N$ iff
$z - x \in \ker \mathcal{A}$. -/
theorem isMinOn_traceLogDetObj_add_iff_sub_ker {M N : ℕ}
    {A_op : (Fin N → ℂ) →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ} {Sigma : Matrix (Fin M) (Fin M) ℂ}
    (hH : ∀ z ∈ nonnegVecSet N, (A_op (realVecToComplex z) + Sigma).PosDef)
    {x z : EuclideanSpace ℝ (Fin N)} (hx : x ∈ nonnegVecSet N) (hz : z ∈ nonnegVecSet N) :
    IsMinOn (fun z' ↦ traceLogDetObj (A_op (realVecToComplex z') + Sigma)
      (A_op (realVecToComplex x) + Sigma)) (nonnegVecSet N) z ↔
      A_op (realVecToComplex (z - x)) = 0 := by
  have hX := hH x hx; have hZ := hH z hz
  constructor
  · intro hmin
    have hZX := (traceLogDetObj_eq_self_iff hX hZ).mp
      (le_antisymm (hmin hx) (traceLogDetObj_self_le hX hZ))
    rw [realVecToComplex_sub, map_sub]
    have hsub := congrArg (fun M' ↦ M' - Sigma) hZX
    simp only [add_sub_cancel_right] at hsub
    exact sub_eq_zero.mpr hsub
  · intro hker z' hz'
    rw [realVecToComplex_sub, map_sub, sub_eq_zero] at hker
    dsimp only [Set.mem_ofPred_eq]; rw [hker]; exact traceLogDetObj_self_le hX (hH z' hz')

/-- Uniform exact recovery equivalence: `A_op` satisfies `HasSignedKernelCondition A_op S` iff
every $x \in \Sigma_S^N \cap \mathbb{R}_+^N$ is the unique minimizer of
`z ↦ traceLogDetObj (A_op z + Sigma) (A_op x + Sigma)` on $\mathbb{R}_+^N$. -/
theorem hasSignedKernelCondition_iff_unique_traceLogDet_minimizer {M N : ℕ}
    {A_op : (Fin N → ℂ) →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ} {Sigma : Matrix (Fin M) (Fin M) ℂ}
    (hH : ∀ z ∈ nonnegVecSet N, (A_op (realVecToComplex z) + Sigma).PosDef) (S : ℕ) :
    HasSignedKernelCondition A_op S ↔
      ∀ x ∈ sparseVecSet N S ∩ nonnegVecSet N,
        IsMinOn (fun z ↦ traceLogDetObj (A_op (realVecToComplex z) + Sigma)
          (A_op (realVecToComplex x) + Sigma)) (nonnegVecSet N) x ∧
        ∀ z ∈ nonnegVecSet N,
          IsMinOn (fun z' ↦ traceLogDetObj (A_op (realVecToComplex z') + Sigma)
            (A_op (realVecToComplex x) + Sigma)) (nonnegVecSet N) z → z = x := by
  rw [hasSignedKernelCondition_iff_diff_inter_ker_eq_zero A_op S]
  refine ⟨fun hker x hx ↦ ⟨(isMinOn_traceLogDetObj_add_iff_sub_ker hH hx.2 hx.2).mpr (by simp),
    fun z hz hmin ↦ hker z hz x hx ((isMinOn_traceLogDetObj_add_iff_sub_ker hH hx.2 hz).mp hmin)⟩,
    fun huniq z hz x hx hker ↦
      (huniq x hx).2 z hz ((isMinOn_traceLogDetObj_add_iff_sub_ker hH hx.2 hz).mpr hker)⟩

end SKCRecovery

/-! ### 3. Activity Detection Error Bounds and Quantitative Antenna Thresholds -/

private lemma log_prob_div_neg {M : ℕ} [NeZero M] {p : ℝ} (hp : p ∈ Ioo 0 1) :
    Real.log ((1 - p) / ((M : ℝ) * ((M : ℝ) + 1))) < 0 := by
  have hM : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr (NeZero.pos M)
  exact Real.log_neg (div_pos (sub_pos.mpr hp.2) (by positivity))
    ((div_lt_one (by positivity : 0 < (M : ℝ) * ((M : ℝ) + 1))).mpr (by nlinarith [hp.1]))

private lemma max_div_sq_eq_of_lt {a b ε : ℝ} (hb : 0 < b) (hε0 : 0 < ε) (hε1 : ε < a / b) :
    max (a / ε ^ 2) (b / ε) = a * ε⁻¹ ^ 2 := by
  rw [max_eq_left]
  · rw [div_eq_mul_inv, inv_pow]
  · rw [div_le_div_iff₀ hε0 (pow_pos hε0 2)]
    nlinarith [(lt_div_iff₀ hb).mp hε1]

private lemma concentration_prob_ge_of_threshold {M K : ℕ} [NeZero M]
    {c B ξ p : ℝ} (hc : 0 < c) (hB : 0 < B) (hξ : 0 < ξ) (hp : p ∈ Ioo 0 1)
    (hK : -(1 / c) * Real.log ((1 - p) / ((M : ℝ) * ((M : ℝ) + 1))) *
      max (128 * (M : ℝ) ^ 2 * B ^ 2 / (9 * ξ ^ 2))
          (8 * Real.sqrt 2 * (M : ℝ) * B / (3 * ξ)) ≤ (K : ℝ)) :
    p ≤ 1 - (M : ℝ) * ((M : ℝ) + 1) * Real.exp (-c * (K : ℝ) *
      min (9 * ξ ^ 2 / (128 * (M : ℝ) ^ 2 * B ^ 2))
          (3 * ξ / (8 * Real.sqrt 2 * (M : ℝ) * B))) := by
  have hM : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hq_pos : 0 < (1 - p) / ((M : ℝ) * ((M : ℝ) + 1)) :=
    div_pos (sub_pos.mpr hp.2) (by positivity)
  set r₁ := 9 * ξ ^ 2 / (128 * (M : ℝ) ^ 2 * B ^ 2)
  set r₂ := 3 * ξ / (8 * Real.sqrt 2 * (M : ℝ) * B)
  have hr₁ : 0 < r₁ := by positivity
  have hr₂ : 0 < r₂ := by positivity
  have hmin_pos : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  have hmax_eq : max (128 * (M : ℝ) ^ 2 * B ^ 2 / (9 * ξ ^ 2))
      (8 * Real.sqrt 2 * (M : ℝ) * B / (3 * ξ)) = (min r₁ r₂)⁻¹ := by
    rw [show 128 * (M : ℝ) ^ 2 * B ^ 2 / (9 * ξ ^ 2) = r₁⁻¹ by dsimp only [r₁]; rw [inv_div],
      show 8 * Real.sqrt 2 * (M : ℝ) * B / (3 * ξ) = r₂⁻¹ by dsimp only [r₂]; rw [inv_div]]
    rcases le_total r₁ r₂ with h | h
    · rw [min_eq_left h, max_eq_left ((inv_le_inv₀ hr₂ hr₁).mpr h)]
    · rw [min_eq_right h, max_eq_right ((inv_le_inv₀ hr₁ hr₂).mpr h)]
  rw [hmax_eq] at hK
  have hmul : -Real.log ((1 - p) / ((M : ℝ) * ((M : ℝ) + 1))) ≤ c * (K : ℝ) * min r₁ r₂ := by
    have h1 := mul_le_mul_of_nonneg_right hK (mul_pos hc hmin_pos).le
    have hinv : (-(1 / c) * Real.log ((1 - p) / ((M : ℝ) * ((M : ℝ) + 1))) * (min r₁ r₂)⁻¹) *
        (c * min r₁ r₂) = -Real.log ((1 - p) / ((M : ℝ) * ((M : ℝ) + 1))) := by
      field_simp [hc.ne', hmin_pos.ne']
    linarith
  have hexp : Real.exp (-c * (K : ℝ) * min r₁ r₂) ≤ (1 - p) / ((M : ℝ) * ((M : ℝ) + 1)) :=
    (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log hq_pos)
  have hprob :=
    (mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ (M : ℝ) * ((M : ℝ) + 1))).trans_eq
      (by field_simp [hM.ne', (by positivity : (M : ℝ) + 1 ≠ 0)] :
        (M : ℝ) * ((M : ℝ) + 1) * ((1 - p) / ((M : ℝ) * ((M : ℝ) + 1))) = 1 - p)
  linarith

section ActivityDetectionNNLS

open scoped Matrix.Norms.Frobenius

/-- Explicit receive-antenna threshold $K_0$ for NNLS activity detection with target error `ε` and
confidence `p` (Frobenius-norm `robustnessConstant` of `codebookOp A`). -/
def adErrorsNNLSThreshold {M N : ℕ} [NeZero M] (c : ℝ) (A : Matrix (Fin M) (Fin N) ℂ)
    (Sigma : Matrix (Fin M) (Fin M) ℂ) (x : EuclideanSpace ℝ (Fin N)) (S : ℕ) (ε p : ℝ) : ℝ :=
  let B := maxDiagRe (codebookOp A (realVecToComplex x) + Sigma)
  let τ := robustnessConstant (codebookOp A) S;
  -(1 / c) * Real.log ((1 - p) / ((M : ℝ) * ((M : ℝ) + 1))) *
    max (512 * (M : ℝ) ^ 2 * B ^ 2 / (9 * τ ^ 2 * ε ^ 2))
        (16 * Real.sqrt 2 * (M : ℝ) * B / (3 * τ * ε))

/-- Definitional unfolding of `adErrorsNNLSThreshold`. -/
theorem adErrorsNNLSThreshold_def {M N : ℕ} [NeZero M] (c : ℝ) (A : Matrix (Fin M) (Fin N) ℂ)
    (Sigma : Matrix (Fin M) (Fin M) ℂ) (x : EuclideanSpace ℝ (Fin N)) (S : ℕ) (ε p : ℝ) :
    adErrorsNNLSThreshold c A Sigma x S ε p =
      let B := maxDiagRe (codebookOp A (realVecToComplex x) + Sigma)
      let τ := robustnessConstant (codebookOp A) S;
      -(1 / c) * Real.log ((1 - p) / ((M : ℝ) * ((M : ℝ) + 1))) *
        max (512 * (M : ℝ) ^ 2 * B ^ 2 / (9 * τ ^ 2 * ε ^ 2))
            (16 * Real.sqrt 2 * (M : ℝ) * B / (3 * τ * ε)) := by rfl

/-- Positivity of `adErrorsNNLSThreshold` for `c > 0`, `N > 0`, `p ∈ (0, 1)`, `ε > 0`, under SKC
and `Sigma ∈ HPD^M`. -/
theorem adErrorsNNLSThreshold_pos {M N : ℕ} [NeZero M] [NeZero N] {c : ℝ} (hc : 0 < c)
    (A : Matrix (Fin M) (Fin N) ℂ) {Sigma : Matrix (Fin M) (Fin M) ℂ} (hSigma : Sigma.PosDef)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ nonnegVecSet N) {S : ℕ}
    (hSKC : HasSignedKernelCondition (codebookOp A) S) {ε p : ℝ} (hε : 0 < ε)
    (hp : p ∈ Ioo 0 1) : 0 < adErrorsNNLSThreshold c A Sigma x S ε p := by
  rw [adErrorsNNLSThreshold_def]
  have hM : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hB := maxDiagRe_pos (posDef_codebookOp_add A hSigma hx)
  have hτ := robustnessConstant_pos (codebookOp A) hSKC
  have hL : 0 < -(1 / c) * Real.log ((1 - p) / ((M : ℝ) * ((M : ℝ) + 1))) :=
    mul_pos_of_neg_of_neg (neg_lt_zero.mpr (one_div_pos.mpr hc)) (log_prob_div_neg hp)
  exact mul_pos hL (lt_max_of_lt_left (by positivity))

/-- Inverse-quadratic scaling $K_0(\varepsilon) = C \varepsilon^{-2}$ of `adErrorsNNLSThreshold`
for sufficiently small $\varepsilon > 0$. -/
theorem adErrorsNNLSThreshold_eventually_inv_sq {M N : ℕ} [NeZero M] [NeZero N] {c : ℝ}
    (hc : 0 < c) (A : Matrix (Fin M) (Fin N) ℂ) {Sigma : Matrix (Fin M) (Fin M) ℂ}
    (hSigma : Sigma.PosDef) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ nonnegVecSet N) {S : ℕ}
    (hSKC : HasSignedKernelCondition (codebookOp A) S) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    ∃ C > 0, ∃ r > 0, ∀ ε ∈ Ioo 0 r, adErrorsNNLSThreshold c A Sigma x S ε p = C * ε⁻¹ ^ 2 := by
  have hM : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hL : 0 < -(1 / c) * Real.log ((1 - p) / ((M : ℝ) * ((M : ℝ) + 1))) :=
    mul_pos_of_neg_of_neg (neg_lt_zero.mpr (one_div_pos.mpr hc)) (log_prob_div_neg hp)
  set B := maxDiagRe (codebookOp A (realVecToComplex x) + Sigma)
  set τ := robustnessConstant (codebookOp A) S
  have hB := maxDiagRe_pos (posDef_codebookOp_add A hSigma hx)
  have hτ := robustnessConstant_pos (codebookOp A) hSKC
  set A₁ := 512 * (M : ℝ) ^ 2 * B ^ 2 / (9 * τ ^ 2)
  set A₂ := 16 * Real.sqrt 2 * (M : ℝ) * B / (3 * τ)
  have hA₁ : 0 < A₁ := by positivity
  have hA₂ : 0 < A₂ := by positivity
  refine ⟨-(1 / c) * Real.log ((1 - p) / ((M : ℝ) * ((M : ℝ) + 1))) * A₁,
    mul_pos hL hA₁, A₁ / A₂, div_pos hA₁ hA₂, fun ε hε ↦ ?_⟩
  rw [adErrorsNNLSThreshold_def]; dsimp only
  have h1 : 512 * (M : ℝ) ^ 2 * B ^ 2 / (9 * τ ^ 2 * ε ^ 2) = A₁ / ε ^ 2 := by dsimp only [A₁]; ring
  have h2 : 16 * Real.sqrt 2 * (M : ℝ) * B / (3 * τ * ε) = A₂ / ε := by dsimp only [A₂]; ring
  rw [h1, h2, max_div_sq_eq_of_lt hA₂ hε.1 hε.2]; ring

/-- **Activity detection error guarantee for NNLS**: under
`HasSignedKernelCondition (codebookOp A) S` and `Sigma ∈ HPD^M`, for every $S$-sparse
$x \in \Sigma_S^N \cap \mathbb{R}_+^N$, `ε > 0`, and `p ∈ (0, 1)`, there exists `K₀ > 0` such that
for all `K ≥ K₀`, with probability at least `p`, a minimizer of
`nnlsFrobObj A Sigma (Matrix.sampleCovariance Y)` on $\mathbb{R}_+^N$ exists and every minimizer
`z` satisfies `‖x - z‖_2 ≤ ε`. -/
theorem adErrorsNNLS_prob_ge {M N : ℕ} [NeZero M] (A : Matrix (Fin M) (Fin N) ℂ)
    {S : ℕ} (hSKC : HasSignedKernelCondition (codebookOp A) S)
    {Sigma : Matrix (Fin M) (Fin M) ℂ} (hSigma : Sigma.PosDef)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ sparseVecSet N S ∩ nonnegVecSet N)
    {ε p : ℝ} (hε : 0 < ε) (hp : p ∈ Ioo 0 1) :
    ∃ K₀ : ℕ, 0 < K₀ ∧ ∀ (K : ℕ), K₀ ≤ K →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {H : Ω → Matrix (Fin N) (Fin K) ℂ},
        (∀ k : Fin K, ProbabilityTheory.HasLaw (fun ω ↦ (H ω).col k)
          (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) →
        ProbabilityTheory.iIndepFun (fun (k : Fin K) ω ↦ (H ω).col k) P →
        ∀ {E : Ω → Matrix (Fin M) (Fin K) ℂ},
        (∀ k : Fin K, ProbabilityTheory.HasLaw (fun ω ↦ (E ω).col k)
          (TauCeti.Probability.properComplexGaussianMeasure 0 Sigma) P) →
        ProbabilityTheory.iIndepFun (fun (k : Fin K) ω ↦ (E ω).col k) P →
        ProbabilityTheory.IndepFun H E P →
        ∀ {Y : Ω → Matrix (Fin M) (Fin K) ℂ}, (∀ ω, Y ω = A * sqrtDiag x * H ω + E ω) →
        p ≤ P.real {ω |
          (∃ z ∈ nonnegVecSet N,
            IsMinOn (nnlsFrobObj A Sigma (Matrix.sampleCovariance (Y ω))) (nonnegVecSet N) z) ∧
          ∀ z ∈ nonnegVecSet N,
            IsMinOn (nnlsFrobObj A Sigma (Matrix.sampleCovariance (Y ω)))
              (nonnegVecSet N) z → ‖x - z‖ ≤ ε} := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · refine ⟨1, Nat.one_pos, fun K _ Ω _ P _ H _ _ E _ _ _ Y _ ↦ ?_⟩
    have huniv : {ω : Ω |
        (∃ z ∈ nonnegVecSet 0,
          IsMinOn (nnlsFrobObj A Sigma (Matrix.sampleCovariance (Y ω))) (nonnegVecSet 0) z) ∧
        ∀ z ∈ nonnegVecSet 0,
          IsMinOn (nnlsFrobObj A Sigma (Matrix.sampleCovariance (Y ω)))
            (nonnegVecSet 0) z → ‖x - z‖ ≤ ε} =
        Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      refine ⟨⟨0, zero_mem_nonnegVecSet 0, fun z' _ ↦ by
        dsimp only [Set.mem_ofPred_eq]; rw [Subsingleton.elim z' 0]⟩,
        fun z _ _ ↦ by rw [Subsingleton.elim x z, sub_self, norm_zero]; exact hε.le⟩
    rw [huniv, MeasureTheory.probReal_univ]; exact hp.2.le
  · have : NeZero N := ⟨Nat.ne_of_gt hN_pos⟩
    obtain ⟨c, hc_pos, hconc⟩ := exists_sampleCov_concentration_constant
    refine ⟨Nat.ceil (adErrorsNNLSThreshold c A Sigma x S ε p) + 1, Nat.succ_pos _,
      fun K hK Ω _ P _ H hLawH hIndepH E hLawE hIndepE hHE Y hY ↦ ?_⟩
    have : NeZero K := ⟨Nat.ne_of_gt (lt_of_lt_of_le (Nat.succ_pos _) hK)⟩
    have hK_thresh : adErrorsNNLSThreshold c A Sigma x S ε p ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_succ _) hK)
    set X := codebookOp A (realVecToComplex x) + Sigma
    have hX := posDef_codebookOp_add A hSigma hx.2
    have hB := maxDiagRe_pos hX; have hτ := robustnessConstant_pos (codebookOp A) hSKC
    have hξ : 0 < robustnessConstant (codebookOp A) S / 2 * ε := by positivity
    obtain ⟨hLawY, hIndepY⟩ :=
      hasLaw_and_iIndepFun_measurement_cols P A hSigma hx.2 hLawH hIndepH hLawE hIndepE hHE hY
    have hprob_conc := hconc P Y hX hLawY hIndepY hξ
    have hp_le : p ≤ 1 - (M : ℝ) * ((M : ℝ) + 1) * Real.exp (-c * (K : ℝ) *
        min (9 * (robustnessConstant (codebookOp A) S / 2 * ε) ^ 2 /
              (128 * (M : ℝ) ^ 2 * maxDiagRe X ^ 2))
            (3 * (robustnessConstant (codebookOp A) S / 2 * ε) /
              (8 * Real.sqrt 2 * (M : ℝ) * maxDiagRe X))) := by
      refine concentration_prob_ge_of_threshold hc_pos hB hξ hp ?_
      rw [adErrorsNNLSThreshold_def] at hK_thresh; dsimp only at hK_thresh
      rwa [show 128 * (M : ℝ) ^ 2 * maxDiagRe X ^ 2 /
          (9 * (robustnessConstant (codebookOp A) S / 2 * ε) ^ 2) =
          512 * (M : ℝ) ^ 2 * maxDiagRe X ^ 2 /
          (9 * robustnessConstant (codebookOp A) S ^ 2 * ε ^ 2) by ring,
        show 8 * Real.sqrt 2 * (M : ℝ) * maxDiagRe X /
          (3 * (robustnessConstant (codebookOp A) S / 2 * ε)) =
          16 * Real.sqrt 2 * (M : ℝ) * maxDiagRe X /
          (3 * robustnessConstant (codebookOp A) S * ε) by ring]
    have hsub :
        {ω | ‖Matrix.sampleCovariance (Y ω) - X‖ ≤ robustnessConstant (codebookOp A) S / 2 * ε} ⊆
        {ω | (∃ z ∈ nonnegVecSet N,
            IsMinOn (nnlsFrobObj A Sigma (Matrix.sampleCovariance (Y ω))) (nonnegVecSet N) z) ∧
          ∀ z ∈ nonnegVecSet N,
            IsMinOn (nnlsFrobObj A Sigma (Matrix.sampleCovariance (Y ω)))
              (nonnegVecSet N) z → ‖x - z‖ ≤ ε} := by
      intro ω hω
      let W' := Matrix.sampleCovariance (Y ω) - Sigma
      have hobj_eq : nnlsFrobObj A Sigma (Matrix.sampleCovariance (Y ω)) =
          fun z' ↦ ‖codebookOp A (realVecToComplex z') - W'‖ := by
        ext z'; rw [nnlsFrobObj_def]; congr 1; simp only [W']; abel
      have hex : ∃ z ∈ nonnegVecSet N,
          IsMinOn (nnlsFrobObj A Sigma (Matrix.sampleCovariance (Y ω))) (nonnegVecSet N) z := by
        let γ := ‖codebookOp A (realVecToComplex x) - W'‖
        have hcomp := isCompact_nnlr_levelSet_of_normed hSKC W' γ
        have hrc : Continuous (realVecToComplex (N := N)) := continuous_pi_iff.mpr fun n ↦ by
          simpa only [Function.comp_def, realVecToComplex_apply] using
            Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) n)
        have hcont : Continuous (fun z' : EuclideanSpace ℝ (Fin N) ↦
            ‖codebookOp A (realVecToComplex z') - W'‖) :=
          continuous_norm.comp
            (((codebookOp A).continuous_of_finiteDimensional.comp hrc).sub continuous_const)
        obtain ⟨z, hz_mem, hz_min⟩ := hcomp.exists_isMinOn ⟨x, hx.2, le_rfl⟩ hcont.continuousOn
        refine ⟨z, hz_mem.1, ?_⟩; rw [hobj_eq]
        exact fun z' hz' ↦ (le_or_gt ‖codebookOp A (realVecToComplex z') - W'‖ γ).elim
          (fun hle ↦ hz_min ⟨hz', hle⟩) fun hgt ↦ hz_mem.2.trans hgt.le
      refine ⟨hex, fun z hz hz_min ↦ ?_⟩
      rw [hobj_eq] at hz_min
      have hbd := nnlr_error_bound_of_hasSignedKernelCondition (codebookOp A) hSKC hx W' hz hz_min
      rw [show W' - codebookOp A (realVecToComplex x) = Matrix.sampleCovariance (Y ω) - X by
        simp only [W', X]; abel] at hbd
      exact (hbd.trans (mul_le_mul_of_nonneg_left hω (by positivity))).trans_eq
        (by field_simp [hτ.ne'])
    exact hp_le.trans (hprob_conc.trans (measureReal_mono hsub))

end ActivityDetectionNNLS

section ActivityDetectionRelaxedML

open scoped Matrix.Norms.L2Operator

/-- Explicit receive-antenna threshold $K_0$ for relaxed ML activity detection with target error
`ε`, confidence `p`, and auxiliary parameters `β, η`. -/
def adErrorsMLThreshold {M N : ℕ} [NeZero M] (c : ℝ) (A : Matrix (Fin M) (Fin N) ℂ)
    (Sigma : Matrix (Fin M) (Fin M) ℂ) (x : EuclideanSpace ℝ (Fin N)) (S : ℕ)
    (hX : (codebookOp A (realVecToComplex x) + Sigma).PosDef) (β η ε p : ℝ) : ℝ :=
  let B := maxDiagRe (codebookOp A (realVecToComplex x) + Sigma)
  let δ := skcRobustDelta (codebookOp A) S Sigma x hX β η ε
  max (M : ℝ) (-(1 / c) * Real.log ((1 - p) / ((M : ℝ) * ((M : ℝ) + 1))) *
    max (128 * (M : ℝ) ^ 2 * B ^ 2 / (9 * δ ^ 2)) (8 * Real.sqrt 2 * (M : ℝ) * B / (3 * δ)))

/-- Definitional unfolding of `adErrorsMLThreshold`. -/
theorem adErrorsMLThreshold_def {M N : ℕ} [NeZero M] (c : ℝ) (A : Matrix (Fin M) (Fin N) ℂ)
    (Sigma : Matrix (Fin M) (Fin M) ℂ) (x : EuclideanSpace ℝ (Fin N)) (S : ℕ)
    (hX : (codebookOp A (realVecToComplex x) + Sigma).PosDef) (β η ε p : ℝ) :
    adErrorsMLThreshold c A Sigma x S hX β η ε p =
      let B := maxDiagRe (codebookOp A (realVecToComplex x) + Sigma)
      let δ := skcRobustDelta (codebookOp A) S Sigma x hX β η ε
      max (M : ℝ) (-(1 / c) * Real.log ((1 - p) / ((M : ℝ) * ((M : ℝ) + 1))) *
        max (128 * (M : ℝ) ^ 2 * B ^ 2 / (9 * δ ^ 2))
            (8 * Real.sqrt 2 * (M : ℝ) * B / (3 * δ))) := by rfl

/-- Positivity of `adErrorsMLThreshold` for `M > 0`. -/
theorem adErrorsMLThreshold_pos {M N : ℕ} [NeZero M] (c : ℝ) (A : Matrix (Fin M) (Fin N) ℂ)
    (Sigma : Matrix (Fin M) (Fin M) ℂ) (x : EuclideanSpace ℝ (Fin N)) (S : ℕ)
    (hX : (codebookOp A (realVecToComplex x) + Sigma).PosDef) (β η ε p : ℝ) :
    0 < adErrorsMLThreshold c A Sigma x S hX β η ε p := by
  rw [adErrorsMLThreshold_def]; exact lt_max_of_lt_left (Nat.cast_pos.mpr (NeZero.pos M))

/-- Inverse-quadratic scaling $K_0(\varepsilon) = C \varepsilon^{-2}$ of `adErrorsMLThreshold`
for sufficiently small $\varepsilon > 0$. -/
theorem adErrorsMLThreshold_eventually_inv_sq {M N : ℕ} [NeZero M] [NeZero N] {c : ℝ}
    (hc : 0 < c) (A : Matrix (Fin M) (Fin N) ℂ) {Sigma : Matrix (Fin M) (Fin M) ℂ}
    (hSigma : Sigma.PosDef) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ nonnegVecSet N) {S : ℕ}
    (hSKC : HasSignedKernelCondition (codebookOp A) S) {β η p : ℝ} (hβ_pos : 0 < β)
    (hβ_lt : β < (posDef_codebookOp_add A hSigma hx).isHermitian.minEigenvalue)
    (hη : 0 < η) (hp : p ∈ Ioo 0 1) :
    ∃ C > 0, ∃ r > 0, ∀ ε ∈ Ioo 0 r,
      adErrorsMLThreshold c A Sigma x S (posDef_codebookOp_add A hSigma hx) β η ε p =
        C * ε⁻¹ ^ 2 := by
  have hM : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  set L := -(1 / c) * Real.log ((1 - p) / ((M : ℝ) * ((M : ℝ) + 1)))
  have hL : 0 < L :=
    mul_pos_of_neg_of_neg (neg_lt_zero.mpr (one_div_pos.mpr hc)) (log_prob_div_neg hp)
  set hX := posDef_codebookOp_add A hSigma hx
  set B := maxDiagRe (codebookOp A (realVecToComplex x) + Sigma)
  have hB := maxDiagRe_pos hX
  obtain ⟨cδ, hcδ, r₁, hr₁, hlin⟩ :=
    skcRobustDelta_eventually_linear hSKC Sigma x hX hβ_pos hβ_lt hη
  set A₁ := 128 * (M : ℝ) ^ 2 * B ^ 2 / (9 * cδ ^ 2)
  set A₂ := 8 * Real.sqrt 2 * (M : ℝ) * B / (3 * cδ)
  have hA₁ : 0 < A₁ := by positivity
  have hA₂ : 0 < A₂ := by positivity
  set r₂ := A₁ / A₂; set r₃ := Real.sqrt (L * A₁ / (M : ℝ))
  refine ⟨L * A₁, mul_pos hL hA₁, min r₁ (min r₂ r₃),
    lt_min hr₁ (lt_min (div_pos hA₁ hA₂) (Real.sqrt_pos.mpr (by positivity))), fun ε hε ↦ ?_⟩
  rw [adErrorsMLThreshold_def]; dsimp only
  have hε₁ : ε < r₁ := lt_of_lt_of_le hε.2 (min_le_left _ _)
  have hε₂ : ε < r₂ := lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_left _ _))
  have hε₃ : ε < r₃ := lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_right _ _))
  rw [hlin ε ⟨hε.1, hε₁⟩]
  have h1 : 128 * (M : ℝ) ^ 2 * B ^ 2 / (9 * (cδ * ε) ^ 2) = A₁ / ε ^ 2 := by dsimp only [A₁]; ring
  have h2 : 8 * Real.sqrt 2 * (M : ℝ) * B / (3 * (cδ * ε)) = A₂ / ε := by dsimp only [A₂]; ring
  have hM_le : (M : ℝ) ≤ L * (A₁ * ε⁻¹ ^ 2) := by
    have hsq : ε ^ 2 ≤ L * A₁ / (M : ℝ) :=
      (pow_lt_pow_left₀ hε₃ hε.1.le (by norm_num)).le.trans_eq (Real.sq_sqrt (by positivity))
    rw [← mul_assoc, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hε.1 2)]
    exact (mul_le_mul_of_nonneg_left hsq hM.le).trans_eq (by field_simp [hM.ne'])
  rw [h1, h2, max_div_sq_eq_of_lt hA₂ hε.1 hε₂, max_eq_right hM_le]; ring

private lemma posDef_of_frobenius_sub_le_half_minEigenvalue {M : ℕ} [NeZero M]
    {X W : Matrix (Fin M) (Fin M) ℂ} (hX : X.PosDef) (hW_psd : W.PosSemidef)
    (hWX : @Norm.norm (Matrix (Fin M) (Fin M) ℂ) Matrix.frobeniusNormedAddCommGroup.toNorm
      (W - X) ≤ (1 / 2 : ℝ) * hX.isHermitian.minEigenvalue) : W.PosDef := by
  have hop : ‖W - X‖ ≤ (1 / 2 : ℝ) * hX.isHermitian.minEigenvalue :=
    (Matrix.l2_opNorm_le_frobeniusNorm (W - X)).trans hWX
  exact hX.posDef_of_l2_opNorm_sub_le hW_psd.isHermitian (by norm_num : (1 / 2 : ℝ) < 1)
    (by rwa [norm_sub_rev])

/-- **Activity detection error guarantee for relaxed ML**: under
`HasSignedKernelCondition (codebookOp A) S` and `Sigma ∈ HPD^M`, for every $S$-sparse
$x \in \Sigma_S^N \cap \mathbb{R}_+^N$, `ε > 0`, and `p ∈ (0, 1)`, there exists `K₀ > 0` such that
for all `K ≥ K₀`, with probability at least `p`, `Matrix.sampleCovariance Y` is positive definite,
a minimizer of `relaxedMLObj A Sigma (Matrix.sampleCovariance Y)` on $\mathbb{R}_+^N$ exists, and
every minimizer `z` obeys `‖x - z‖_2 ≤ ε`. -/
theorem adErrorsRelaxedML_prob_ge {M N : ℕ} [NeZero M] (A : Matrix (Fin M) (Fin N) ℂ)
    {S : ℕ} (hSKC : HasSignedKernelCondition (codebookOp A) S)
    {Sigma : Matrix (Fin M) (Fin M) ℂ} (hSigma : Sigma.PosDef)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ sparseVecSet N S ∩ nonnegVecSet N)
    {ε p : ℝ} (hε : 0 < ε) (hp : p ∈ Ioo 0 1) :
    ∃ K₀ : ℕ, 0 < K₀ ∧ ∀ (K : ℕ), K₀ ≤ K →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {H : Ω → Matrix (Fin N) (Fin K) ℂ},
        (∀ k : Fin K, ProbabilityTheory.HasLaw (fun ω ↦ (H ω).col k)
          (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) →
        ProbabilityTheory.iIndepFun (fun (k : Fin K) ω ↦ (H ω).col k) P →
        ∀ {E : Ω → Matrix (Fin M) (Fin K) ℂ},
        (∀ k : Fin K, ProbabilityTheory.HasLaw (fun ω ↦ (E ω).col k)
          (TauCeti.Probability.properComplexGaussianMeasure 0 Sigma) P) →
        ProbabilityTheory.iIndepFun (fun (k : Fin K) ω ↦ (E ω).col k) P →
        ProbabilityTheory.IndepFun H E P →
        ∀ {Y : Ω → Matrix (Fin M) (Fin K) ℂ}, (∀ ω, Y ω = A * sqrtDiag x * H ω + E ω) →
        p ≤ P.real {ω |
          (Matrix.sampleCovariance (Y ω)).PosDef ∧
          (∃ z ∈ nonnegVecSet N,
            IsMinOn (relaxedMLObj A Sigma (Matrix.sampleCovariance (Y ω)))
              (nonnegVecSet N) z) ∧
          ∀ z ∈ nonnegVecSet N,
            IsMinOn (relaxedMLObj A Sigma (Matrix.sampleCovariance (Y ω)))
              (nonnegVecSet N) z → ‖x - z‖ ≤ ε} := by
  obtain ⟨c, hc_pos, hconc⟩ := exists_sampleCov_concentration_constant
  set X := codebookOp A (realVecToComplex x) + Sigma
  have hX := posDef_codebookOp_add A hSigma hx.2; have hB := maxDiagRe_pos hX
  set β : ℝ := (1 / 2 : ℝ) * hX.isHermitian.minEigenvalue
  have hβ_pos : 0 < β := mul_pos (by norm_num) hX.minEigenvalue_pos
  have hβ_lt : β < hX.isHermitian.minEigenvalue := by
    dsimp only [β]; linarith [hX.minEigenvalue_pos]
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · set T₀ := -(1 / c) * Real.log ((1 - p) / ((M : ℝ) * ((M : ℝ) + 1))) *
      max (128 * (M : ℝ) ^ 2 * maxDiagRe X ^ 2 / (9 * β ^ 2))
          (8 * Real.sqrt 2 * (M : ℝ) * maxDiagRe X / (3 * β))
    refine ⟨Nat.ceil (max (M : ℝ) T₀) + 1, Nat.succ_pos _,
      fun K hK Ω _ P _ H hLawH hIndepH E hLawE hIndepE hHE Y hY ↦ ?_⟩
    have : NeZero K := ⟨Nat.ne_of_gt (lt_of_lt_of_le (Nat.succ_pos _) hK)⟩
    have hK_T₀ : T₀ ≤ (K : ℝ) :=
      (le_max_right (M : ℝ) T₀).trans ((Nat.le_ceil _).trans
        (by exact_mod_cast le_trans (Nat.le_succ _) hK))
    obtain ⟨hLawY, hIndepY⟩ :=
      hasLaw_and_iIndepFun_measurement_cols P A hSigma hx.2 hLawH hIndepH hLawE hIndepE hHE hY
    refine (concentration_prob_ge_of_threshold hc_pos hB hβ_pos hp hK_T₀).trans
      ((hconc P Y hX hLawY hIndepY hβ_pos).trans (measureReal_mono fun ω hω ↦ ?_))
    exact ⟨posDef_of_frobenius_sub_le_half_minEigenvalue hX
        (Matrix.posSemidef_sampleCovariance (Y ω)) hω,
      ⟨0, zero_mem_nonnegVecSet 0, fun z' _ ↦ by
        dsimp only [Set.mem_ofPred_eq]; rw [Subsingleton.elim z' 0]⟩,
      fun z _ _ ↦ by rw [Subsingleton.elim x z, sub_self, norm_zero]; exact hε.le⟩
  · have : NeZero N := ⟨Nat.ne_of_gt hN_pos⟩
    refine ⟨Nat.ceil (adErrorsMLThreshold c A Sigma x S hX β 1 ε p) + 1, Nat.succ_pos _,
      fun K hK Ω _ P _ H hLawH hIndepH E hLawE hIndepE hHE Y hY ↦ ?_⟩
    have : NeZero K := ⟨Nat.ne_of_gt (lt_of_lt_of_le (Nat.succ_pos _) hK)⟩
    have hK_thresh : adErrorsMLThreshold c A Sigma x S hX β 1 ε p ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_succ _) hK)
    set δ := skcRobustDelta (codebookOp A) S Sigma x hX β 1 ε
    have hδ_pos := skcRobustDelta_pos hSKC Sigma x hX hβ_pos hβ_lt zero_lt_one hε
    have hδ_le_β : δ ≤ β := by
      dsimp only [δ]; rw [skcRobustDelta_def]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨hLawY, hIndepY⟩ :=
      hasLaw_and_iIndepFun_measurement_cols P A hSigma hx.2 hLawH hIndepH hLawE hIndepE hHE hY
    have hp_le : p ≤ 1 - (M : ℝ) * ((M : ℝ) + 1) * Real.exp (-c * (K : ℝ) *
        min (9 * δ ^ 2 / (128 * (M : ℝ) ^ 2 * maxDiagRe X ^ 2))
            (3 * δ / (8 * Real.sqrt 2 * (M : ℝ) * maxDiagRe X))) := by
      refine concentration_prob_ge_of_threshold hc_pos hB hδ_pos hp ?_
      rw [adErrorsMLThreshold_def] at hK_thresh; exact (le_max_right _ _).trans hK_thresh
    refine hp_le.trans ((hconc P Y hX hLawY hIndepY hδ_pos).trans (measureReal_mono fun ω hω ↦ ?_))
    dsimp only [Set.mem_ofPred_eq]
    have hW_pd := posDef_of_frobenius_sub_le_half_minEigenvalue hX
      (Matrix.posSemidef_sampleCovariance (Y ω)) (hω.trans hδ_le_β)
    have hskc := relaxedML_error_le_of_skcRobustDelta hSKC
      (fun z hz ↦ posDef_codebookOp_add A hSigma hz) hx hβ_pos hβ_lt zero_lt_one hε hW_pd
      ((Matrix.l2_opNorm_le_frobeniusNorm (Matrix.sampleCovariance (Y ω) - X)).trans hω)
    have hobj : relaxedMLObj A Sigma (Matrix.sampleCovariance (Y ω)) =
        fun z' ↦ traceLogDetObj (codebookOp A (realVecToComplex z') + Sigma)
          (Matrix.sampleCovariance (Y ω)) := by
      ext z'; exact relaxedMLObj_apply A Sigma (Matrix.sampleCovariance (Y ω)) z'
    rw [hobj]
    exact ⟨hW_pd, hskc.1, hskc.2⟩

end ActivityDetectionRelaxedML

/-! ### 4. Support Recovery by Magnitude and Top-$k$ Thresholding -/

section Thresholding

/-- The true active user support $T = \{n : x_n \ne 0\}$. -/
def activeSupport {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : Finset (Fin N) :=
  Finset.univ.filter fun n ↦ x n ≠ 0

/-- Definitional unfolding of `activeSupport`. -/
theorem activeSupport_def {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    activeSupport x = Finset.univ.filter fun n ↦ x n ≠ 0 := by rfl

/-- Membership characterization for `activeSupport`. -/
@[simp]
theorem mem_activeSupport {N : ℕ} {x : EuclideanSpace ℝ (Fin N)} {n : Fin N} :
    n ∈ activeSupport x ↔ x n ≠ 0 := by simp [activeSupport_def]

/-- The magnitude-thresholded support $T_1 = \{n : z_n > \varepsilon\}$. -/
def thresholdSupport {N : ℕ} (z : EuclideanSpace ℝ (Fin N)) (ε : ℝ) : Finset (Fin N) :=
  Finset.univ.filter fun n ↦ ε < z n

/-- Definitional unfolding of `thresholdSupport`. -/
theorem thresholdSupport_def {N : ℕ} (z : EuclideanSpace ℝ (Fin N)) (ε : ℝ) :
    thresholdSupport z ε = Finset.univ.filter fun n ↦ ε < z n := by rfl

/-- Membership characterization for `thresholdSupport`. -/
@[simp]
theorem mem_thresholdSupport {N : ℕ} {z : EuclideanSpace ℝ (Fin N)} {ε : ℝ} {n : Fin N} :
    n ∈ thresholdSupport z ε ↔ ε < z n := by simp [thresholdSupport_def]

/-- Predicate asserting that `S` consists of `k` largest coordinates of `z`. -/
def IsTopKSupport {N : ℕ} (z : EuclideanSpace ℝ (Fin N)) (k : ℕ) (S : Finset (Fin N)) : Prop :=
  S.card = k ∧ ∀ n ∈ S, ∀ m ∉ S, z m ≤ z n

/-- Definitional unfolding of `IsTopKSupport`. -/
@[simp]
theorem isTopKSupport_iff {N : ℕ} (z : EuclideanSpace ℝ (Fin N)) (k : ℕ) (S : Finset (Fin N)) :
    IsTopKSupport z k S ↔ S.card = k ∧ ∀ n ∈ S, ∀ m ∉ S, z m ≤ z n := by rfl

/-- Equivalence between `ε < (1 / 2) * min_{n ∈ activeSupport x} |x_n|` and pointwise gaps. -/
theorem lt_half_inf'_abs_iff {N : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    (hne : (activeSupport x).Nonempty) {ε : ℝ} :
    ε < (1 / 2 : ℝ) * (activeSupport x).inf' hne (fun n ↦ |x n|) ↔
      ∀ n ∈ activeSupport x, ε < (1 / 2 : ℝ) * |x n| := by
  refine ⟨fun h n hn ↦ lt_of_lt_of_le h (mul_le_mul_of_nonneg_left
    (Finset.inf'_le (fun m ↦ |x m|) hn) (by norm_num)), fun h ↦ ?_⟩
  obtain ⟨n, hn, hmin⟩ := Finset.exists_mem_eq_inf' hne (fun m ↦ |x m|)
  rw [hmin]; exact h n hn

/-- Deterministic support recovery: if `x, z ∈ ℝ_+^N`, `ε < (1 / 2) * |x_n|` on `activeSupport x`,
and `‖x - z‖_2 ≤ ε`, then both `thresholdSupport z ε` and any top-`|activeSupport x|` set `T₂`
equal `activeSupport x`. -/
theorem thresholding_supports_eq_of_norm_sub_le {N : ℕ} {x z : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ nonnegVecSet N) (hz : z ∈ nonnegVecSet N) {ε : ℝ}
    (hε_lt : ∀ n ∈ activeSupport x, ε < (1 / 2 : ℝ) * |x n|) (hxz : ‖x - z‖ ≤ ε) :
    thresholdSupport z ε = activeSupport x ∧
      ∀ T₂ : Finset (Fin N), IsTopKSupport z (activeSupport x).card T₂ ↔ T₂ = activeSupport x := by
  have hcoord : ∀ n : Fin N, |x n - z n| ≤ ε := fun n ↦
    (Real.norm_eq_abs ((x - z) n) ▸ PiLp.norm_apply_le (x - z) n).trans hxz
  have hact : ∀ n ∈ activeSupport x, ε < z n := fun n hn ↦ by
    have hx_pos := lt_of_le_of_ne (mem_nonnegVecSet.mp hx n) (mem_activeSupport.mp hn).symm
    have hlt := hε_lt n hn; rw [abs_of_pos hx_pos] at hlt
    linarith [(abs_le.mp (hcoord n)).2]
  have hinact : ∀ n : Fin N, n ∉ activeSupport x → z n ≤ ε := fun n hn ↦ by
    have hx0 : x n = 0 := not_not.mp (by simpa [mem_activeSupport] using hn)
    have hle := hcoord n
    rw [hx0, zero_sub, abs_neg, abs_of_nonneg (mem_nonnegVecSet.mp hz n)] at hle
    exact (le_abs_self (z n)).trans (by rwa [abs_of_nonneg (mem_nonnegVecSet.mp hz n)])
  refine ⟨?_, fun T₂ ↦ ⟨fun htop ↦ ?_, fun hT₂ ↦ ?_⟩⟩
  · ext n; rw [mem_thresholdSupport]
    exact ⟨fun hzn ↦ by_contra fun hn ↦ not_le_of_gt hzn (hinact n hn), fun hn ↦ hact n hn⟩
  · by_contra hne
    obtain ⟨m, hmT, hmA⟩ := Finset.not_subset.mp fun hsub ↦
      hne (Finset.eq_of_subset_of_card_le hsub htop.1.symm.le)
    obtain ⟨n, hnA, hnT⟩ := Finset.not_subset.mp fun hsub ↦
      hne (Finset.eq_of_subset_of_card_le hsub htop.1.le).symm
    linarith [htop.2 m hmT n hnT, hact n hnA, hinact m hmA]
  · subst hT₂; exact ⟨rfl, fun n hn m hm ↦ (hinact m hm).trans (hact n hn).le⟩

/-- Active-set thresholding guarantee for NNLS activity detection. -/
theorem adThresholdingNNLS_prob_ge {M N : ℕ} [NeZero M] (A : Matrix (Fin M) (Fin N) ℂ)
    {S : ℕ} (hSKC : HasSignedKernelCondition (codebookOp A) S)
    {Sigma : Matrix (Fin M) (Fin M) ℂ} (hSigma : Sigma.PosDef)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ sparseVecSet N S ∩ nonnegVecSet N)
    {ε p : ℝ} (hε : 0 < ε) (hε_lt : ∀ n ∈ activeSupport x, ε < (1 / 2 : ℝ) * |x n|)
    (hp : p ∈ Ioo 0 1) :
    ∃ K₀ : ℕ, 0 < K₀ ∧ ∀ (K : ℕ), K₀ ≤ K →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {H : Ω → Matrix (Fin N) (Fin K) ℂ},
        (∀ k : Fin K, ProbabilityTheory.HasLaw (fun ω ↦ (H ω).col k)
          (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) →
        ProbabilityTheory.iIndepFun (fun (k : Fin K) ω ↦ (H ω).col k) P →
        ∀ {E : Ω → Matrix (Fin M) (Fin K) ℂ},
        (∀ k : Fin K, ProbabilityTheory.HasLaw (fun ω ↦ (E ω).col k)
          (TauCeti.Probability.properComplexGaussianMeasure 0 Sigma) P) →
        ProbabilityTheory.iIndepFun (fun (k : Fin K) ω ↦ (E ω).col k) P →
        ProbabilityTheory.IndepFun H E P →
        ∀ {Y : Ω → Matrix (Fin M) (Fin K) ℂ}, (∀ ω, Y ω = A * sqrtDiag x * H ω + E ω) →
        p ≤ P.real {ω |
          (∃ z ∈ nonnegVecSet N,
            IsMinOn (nnlsFrobObj A Sigma (Matrix.sampleCovariance (Y ω))) (nonnegVecSet N) z) ∧
          ∀ z ∈ nonnegVecSet N,
            IsMinOn (nnlsFrobObj A Sigma (Matrix.sampleCovariance (Y ω))) (nonnegVecSet N) z →
            thresholdSupport z ε = activeSupport x ∧
              ∀ T₂ : Finset (Fin N),
                IsTopKSupport z (activeSupport x).card T₂ ↔ T₂ = activeSupport x} := by
  obtain ⟨K₀, hK₀, hprob⟩ := adErrorsNNLS_prob_ge A hSKC hSigma hx hε hp
  refine ⟨K₀, hK₀, fun K hK Ω _ P _ H hLawH hIndepH E hLawE hIndepE hHE Y hY ↦
    (hprob K hK P hLawH hIndepH hLawE hIndepE hHE hY).trans (measureReal_mono ?_)⟩
  rintro ω ⟨hex, hmin⟩
  exact ⟨hex, fun z hz hz_min ↦
    thresholding_supports_eq_of_norm_sub_le hx.2 hz hε_lt (hmin z hz hz_min)⟩

/-- Active-set thresholding guarantee for relaxed ML activity detection. -/
theorem adThresholdingRelaxedML_prob_ge {M N : ℕ} [NeZero M] (A : Matrix (Fin M) (Fin N) ℂ)
    {S : ℕ} (hSKC : HasSignedKernelCondition (codebookOp A) S)
    {Sigma : Matrix (Fin M) (Fin M) ℂ} (hSigma : Sigma.PosDef)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ sparseVecSet N S ∩ nonnegVecSet N)
    {ε p : ℝ} (hε : 0 < ε) (hε_lt : ∀ n ∈ activeSupport x, ε < (1 / 2 : ℝ) * |x n|)
    (hp : p ∈ Ioo 0 1) :
    ∃ K₀ : ℕ, 0 < K₀ ∧ ∀ (K : ℕ), K₀ ≤ K →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {H : Ω → Matrix (Fin N) (Fin K) ℂ},
        (∀ k : Fin K, ProbabilityTheory.HasLaw (fun ω ↦ (H ω).col k)
          (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) →
        ProbabilityTheory.iIndepFun (fun (k : Fin K) ω ↦ (H ω).col k) P →
        ∀ {E : Ω → Matrix (Fin M) (Fin K) ℂ},
        (∀ k : Fin K, ProbabilityTheory.HasLaw (fun ω ↦ (E ω).col k)
          (TauCeti.Probability.properComplexGaussianMeasure 0 Sigma) P) →
        ProbabilityTheory.iIndepFun (fun (k : Fin K) ω ↦ (E ω).col k) P →
        ProbabilityTheory.IndepFun H E P →
        ∀ {Y : Ω → Matrix (Fin M) (Fin K) ℂ}, (∀ ω, Y ω = A * sqrtDiag x * H ω + E ω) →
        p ≤ P.real {ω |
          (Matrix.sampleCovariance (Y ω)).PosDef ∧
          (∃ z ∈ nonnegVecSet N,
            IsMinOn (relaxedMLObj A Sigma (Matrix.sampleCovariance (Y ω)))
              (nonnegVecSet N) z) ∧
          ∀ z ∈ nonnegVecSet N,
            IsMinOn (relaxedMLObj A Sigma (Matrix.sampleCovariance (Y ω)))
              (nonnegVecSet N) z →
            thresholdSupport z ε = activeSupport x ∧
              ∀ T₂ : Finset (Fin N),
                IsTopKSupport z (activeSupport x).card T₂ ↔ T₂ = activeSupport x} := by
  obtain ⟨K₀, hK₀, hprob⟩ := adErrorsRelaxedML_prob_ge A hSKC hSigma hx hε hp
  refine ⟨K₀, hK₀, fun K hK Ω _ P _ H hLawH hIndepH E hLawE hIndepE hHE Y hY ↦
    (hprob K hK P hLawH hIndepH hLawE hIndepE hHE hY).trans (measureReal_mono ?_)⟩
  rintro ω ⟨hpd, hex, hmin⟩
  exact ⟨hpd, hex, fun z hz hz_min ↦
    thresholding_supports_eq_of_norm_sub_le hx.2 hz hε_lt (hmin z hz hz_min)⟩

end Thresholding

/-! ### 5. Non-Degenerate Intended-Domain Joint Non-Vacuity Check -/

section JointNonVacuity

open scoped Matrix.Norms.L2Operator

/-- Joint non-vacuity check at `(M, N, S) = (3, 8, 4)` (`S = ⌈(1/2) 3^2⌉ - 1 = 4`, `N > M^2 / 2`):
exhibits `A : Matrix (Fin 3) (Fin 8) ℂ` with `HasSignedKernelCondition (codebookOp A) 4`,
`Sigma = 1`, and a `4`-sparse vector `x ∈ ℝ_+^8` jointly fulfilling all hypotheses and conclusions.
-/
theorem joint_nonvacuity_activity_detection :
    ∃ (A : Matrix (Fin 3) (Fin 8) ℂ) (x : EuclideanSpace ℝ (Fin 8))
      (hX : (codebookOp A (realVecToComplex x) + (1 : Matrix (Fin 3) (Fin 3) ℂ)).PosDef),
      (4 : ℤ) ≤ ⌈(1 / 2 : ℝ) * (3 : ℝ) ^ 2⌉ - 1 ∧
      HasSignedKernelCondition (codebookOp A) 4 ∧
      x ∈ sparseVecSet 8 4 ∩ nonnegVecSet 8 ∧ (activeSupport x).card = 4 ∧
      0 < skcRobustDelta (codebookOp A) 4 1 x hX
        ((1 / 2 : ℝ) * hX.isHermitian.minEigenvalue) 1 (1 / 4) ∧
      (∀ z ∈ nonnegVecSet 8,
        IsMinOn (fun z' ↦ traceLogDetObj (codebookOp A (realVecToComplex z') + 1)
          (codebookOp A (realVecToComplex x) + 1)) (nonnegVecSet 8) z → z = x) ∧
      (∀ ε ∈ Ioo (0 : ℝ) (1 / 2 : ℝ), ∀ n ∈ activeSupport x, ε < (1 / 2 : ℝ) * |x n|) := by
  obtain ⟨A, hA⟩ := exists_codebook_hasSignedKernelCondition 3 8
  have hS : (4 : ℤ) ≤ ⌈(1 / 2 : ℝ) * (3 : ℝ) ^ 2⌉ - 1 := sampleRateBound_iff.mpr (by norm_num)
  have hSKC := hA 4 hS
  let x : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 fun n : Fin 8 ↦ if n.1 < 4 then (1 : ℝ) else 0
  have hx_nn : x ∈ nonnegVecSet 8 := mem_nonnegVecSet.mpr fun n ↦ by
    dsimp only [x]; split_ifs <;> norm_num
  have hsupp : activeSupport x = Finset.univ.filter fun n : Fin 8 ↦ n.1 < 4 := by
    ext n; simp [x]
  have hcard : (activeSupport x).card = 4 := by rw [hsupp]; decide
  have hx : x ∈ sparseVecSet 8 4 ∩ nonnegVecSet 8 :=
    ⟨by simpa [activeSupport_def] using hcard.le, hx_nn⟩
  have hH : ∀ z ∈ nonnegVecSet 8,
      (codebookOp A (realVecToComplex z) + (1 : Matrix (Fin 3) (Fin 3) ℂ)).PosDef :=
    fun z hz ↦ posDef_codebookOp_add A Matrix.PosDef.one hz
  have hX := hH x hx_nn
  refine ⟨A, x, hX, hS, hSKC, hx, hcard,
    skcRobustDelta_pos hSKC 1 x hX (mul_pos (by norm_num) hX.minEigenvalue_pos)
      (by linarith [hX.minEigenvalue_pos]) zero_lt_one (by norm_num),
    ((hasSignedKernelCondition_iff_unique_traceLogDet_minimizer hH 4).mp hSKC x hx).2,
    fun ε hε n hn ↦ ?_⟩
  rw [hsupp, Finset.mem_filter] at hn
  have hxn : x n = 1 := by simp [x, hn.2]
  rw [hxn, abs_one, mul_one]; exact hε.2

/-- Concrete `(M, N, S) = (3, 8, 4)` witness jointly satisfying all hypotheses of the SKC
robustness theorem while exhibiting `skcRobustDelta ≠ traceLogDetRobustDelta (τ / 2 * ε)`. -/
theorem exists_concrete_skcRobustDelta_ne_traceLogDetRobustDelta_half :
    ∃ (A : Matrix (Fin 3) (Fin 8) ℂ) (x : EuclideanSpace ℝ (Fin 8))
      (hX : (codebookOp A (realVecToComplex x) + (1 : Matrix (Fin 3) (Fin 3) ℂ)).PosDef)
      (β η ε : ℝ),
      HasSignedKernelCondition (codebookOp A) 4 ∧
      x ∈ sparseVecSet 8 4 ∩ nonnegVecSet 8 ∧
      0 < β ∧ β < hX.isHermitian.minEigenvalue ∧ 0 < η ∧ 0 < ε ∧
      skcRobustDelta (codebookOp A) 4 1 x hX β η ε =
        4 * traceLogDetRobustDelta hX β η (robustnessConstant (codebookOp A) 4 / 2 * ε) ∧
      skcRobustDelta (codebookOp A) 4 1 x hX β η ε ≠
        traceLogDetRobustDelta hX β η (robustnessConstant (codebookOp A) 4 / 2 * ε) := by
  obtain ⟨A, x, hX, _, hSKC, hx, _, _, _, _⟩ := joint_nonvacuity_activity_detection
  let β : ℝ := (1 / 2 : ℝ) * hX.isHermitian.minEigenvalue
  have hβ_pos : 0 < β := mul_pos (by norm_num) hX.minEigenvalue_pos
  have hβ_lt : β < hX.isHermitian.minEigenvalue := by
    dsimp only [β]; linarith [hX.minEigenvalue_pos]
  obtain ⟨r, hr, hsep⟩ := exists_skcRobustDelta_ne_traceLogDetRobustDelta_half
    hSKC 1 x hX hβ_pos hβ_lt zero_lt_one
  have hε_pos : 0 < r / 2 := half_pos hr
  have hε_mem : r / 2 ∈ Ioo 0 r := ⟨hε_pos, half_lt_self hr⟩
  obtain ⟨heq, hne⟩ := hsep (r / 2) hε_mem
  exact ⟨A, x, hX, β, 1, r / 2, hSKC, hx, hβ_pos, hβ_lt, zero_lt_one, hε_pos, heq, hne⟩

end JointNonVacuity

end Papers.arxiv_2510_07044

end
