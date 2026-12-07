module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swantje Mahncke, Malte Ott, Lars C.
   Reining, Thomas S. A. Wallis, "Ideal Observer for Segmentation of Dead Leaves Images",
   arXiv:2512.05539 (v3), https://arxiv.org/abs/2512.05539. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Clausen
public import Papers.arxiv_2512_05539.LeafProbabilityTheorem

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Constructive Leaf Probability via Clausen Functions and Prior Computation (`alg:prior`)

Formalization of the closed-form radius antiderivative `b(r; x_{ij±})` in terms of the Clausen
function `Cl_2` (`Real.multipleClausen [2]`), the constructive leaf probability formula
(Proposition 1, `prior.tex:900-1144`), the singleton integral before
the first critical radius (Corollary 1, `prior.tex:1149-1171`), and the
interval-sum and powerset-sum building blocks of Algorithm 2 (`prior.tex:1178-1240`; the
recursive `algPrior` definition and end-to-end correctness theorem `algPrior_eq_unorderedPrior`
live in `PosteriorIdealObserver.lean`) of Mahncke, Ott, Reining, and Wallis, *"Ideal Observer for
Segmentation of Dead Leaves Images"* (`arXiv:2512.05539v3`), proved under standard Lean axioms.

## Formalization notes
* `prior.tex:906, 925, 931-937, 1126, 1136` & Algorithm 2 (`prior.tex:1226, 1231`):
  (a) factor `2 / ‖x_i - x_j‖` corrected to `1 / ‖x_i - x_j‖` in the last term of `b(r; x_{ij±})`;
  (b) singular-point indicator `δ_{v, r}` and boundary orientation `c_v` evaluated at an interior
  midpoint `r_{l+1/2} = (r_l + r_{l+1}) / 2` rather than the left endpoint `r_l`;
  (c) full-circle wrap term `2π m_l log(r_{l+1} / r_l)` retained in the interval sum rather than
  discarded via `mod 2π log(r_{l+1} / r_l)`.
* `prior.tex:1150-1152`: upper limit of the pre-critical singleton integral clamped at `r_max`
  (`min(r_i^*, r_max)`).
-/

public section

namespace Papers.arxiv_2512_05539

open MeasureTheory ProbabilityTheory Set
open scoped Real RealInnerProductSpace Papers.arxiv_2512_05539

/-! ### Derivative of `Real.multipleClausen [2]` and closed-form radius antiderivative -/

section ClausenAntiderivative

private lemma norm_one_sub_exp_I_mul_ofReal (θ : ℝ) :
    ‖1 - Complex.exp (Complex.I * θ)‖ = 2 * |Real.sin (θ / 2)| := by
  have hexp : Complex.exp (Complex.I * θ) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hnsq : Complex.normSq (1 - Complex.exp (Complex.I * θ)) =
      (2 * |Real.sin (θ / 2)|) ^ 2 := by
    rw [hexp, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
      sub_zero, Complex.sub_im, Complex.one_im, Complex.add_im, Complex.mul_im,
      zero_add, zero_sub]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (θ / 2)
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      have hhalf : 2 * (θ / 2) = θ := by ring
      rw [hhalf] at h2
      linarith
    have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have h2 := Real.sin_two_mul (θ / 2)
      have hhalf : 2 * (θ / 2) = θ := by ring
      rwa [hhalf] at h2
    rw [hcos, hsin]
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    have habs : |Real.sin (θ / 2)| ^ 2 = Real.sin (θ / 2) ^ 2 := sq_abs _
    nlinarith
  rw [Complex.norm_def, hnsq, Real.sqrt_sq (by positivity)]

private lemma hasDerivAt_multipleClausen_two {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi)) :
    HasDerivAt (Real.multipleClausen [2]) (-Real.log (2 * |Real.sin (θ / 2)|)) θ := by
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
  have hnorm_pos : 0 < ‖1 - Complex.exp (Complex.I * θ)‖ := by
    rw [norm_one_sub_exp_I_mul_ofReal]; positivity
  have hne : 1 - Complex.exp (Complex.I * θ) ≠ 0 := norm_ne_zero_iff.mp hnorm_pos.ne'
  have hpoly := MultipleZeta.hasDerivAt_multiplePolylog_two_exp_I_mul 0 hθ
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hpoly
  have heq_fn : (Complex.imCLM ∘ fun t : ℝ ↦ MultipleZeta.multiplePolylog
      (2 :: List.replicate 0 1) (Complex.exp (Complex.I * t))) = Real.multipleClausen [2] := by
    funext t
    exact (Real.multipleClausen_of_even (by decide : Even ([2] : List ℕ).sum) t).symm
  rw [heq_fn] at him
  have hval : Complex.imCLM
      (Complex.I * (-Complex.log (1 - Complex.exp (Complex.I * θ))) ^ (0 + 1) /
        (((0 + 1).factorial : ℕ) : ℂ)) = -Real.log (2 * |Real.sin (θ / 2)|) := by
    simp only [Complex.imCLM_apply, pow_one, Nat.factorial_one, Nat.cast_one,
      div_one, Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_add,
      Complex.neg_re, Complex.log_re, norm_one_sub_exp_I_mul_ofReal]
  rwa [hval] at him

/-- Closed-form radius antiderivative `b(r; x_{ij±})` of `(2 * r ^ (-3 : ℤ)) * A(x_{ij±}; r)`
expressed via `Cl_2(2β_{ij}(r) + π)` (Proposition 1,
`prior.tex:920-926`, with the factor `2 / ‖x_i - x_j‖` repaired to `1 / ‖x_i - x_j‖`). -/
@[expose] noncomputable def leafAntideriv (x y : EuclideanSpace ℝ (Fin 2)) (isPos : Bool)
    (r : ℝ) : ℝ :=
  paperAngle x y * Real.log r -
    (if isPos then (1 : ℝ) else -1) *
      ((1 / 2) * Real.multipleClausen [2] (2 * halfChordAngle x y r + Real.pi) +
        halfChordAngle x y r * Real.log (dist x y / r)) -
    (dist x y / (4 * r ^ 2)) * ⟪x, EuclideanGeometry.unitDir (paperAngle x y - Real.pi / 2)⟫ +
    (if isPos then (1 : ℝ) else -1) *
      ((⟪x, EuclideanGeometry.unitDir (paperAngle x y)⟫ / dist x y) *
        (halfChordAngle x y r - (1 / 2) * Real.sin (2 * halfChordAngle x y r)))

lemma leafAntideriv_def (x y : EuclideanSpace ℝ (Fin 2)) (isPos : Bool) (r : ℝ) :
    leafAntideriv x y isPos r =
      paperAngle x y * Real.log r -
        (if isPos then (1 : ℝ) else -1) *
          ((1 / 2) * Real.multipleClausen [2] (2 * halfChordAngle x y r + Real.pi) +
            halfChordAngle x y r * Real.log (dist x y / r)) -
        (dist x y / (4 * r ^ 2)) *
          ⟪x, EuclideanGeometry.unitDir (paperAngle x y - Real.pi / 2)⟫ +
        (if isPos then (1 : ℝ) else -1) *
          ((⟪x, EuclideanGeometry.unitDir (paperAngle x y)⟫ / dist x y) *
            (halfChordAngle x y r - (1 / 2) * Real.sin (2 * halfChordAngle x y r))) := rfl

private lemma hasDerivAt_clausen_log_part {x y : EuclideanSpace ℝ (Fin 2)} (hne : x ≠ y)
    {r : ℝ} (hr : 0 < r) (hlt : dist x y < 2 * r) :
    HasDerivAt
      (fun t : ℝ ↦
        (1 / 2) * Real.multipleClausen [2] (2 * halfChordAngle x y t + Real.pi) +
          halfChordAngle x y t * Real.log (dist x y / t))
      (-(halfChordAngle x y r / r)) r := by
  set β : ℝ := halfChordAngle x y r
  set β' : ℝ := dist x y / (r * Real.sqrt (4 * r ^ 2 - dist x y ^ 2))
  have hβ_ioo : β ∈ Set.Ioo 0 (Real.pi / 2) := halfChordAngle_mem_Ioo hne hr hlt
  have hθ_ioo : 2 * β + Real.pi ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) :=
    ⟨by linarith [hβ_ioo.1, Real.pi_pos], by linarith [hβ_ioo.2]⟩
  have hβ_deriv : HasDerivAt (fun t : ℝ ↦ halfChordAngle x y t) β' r :=
    hasDerivAt_halfChordAngle hne hr hlt
  have hθ_deriv : HasDerivAt (fun t : ℝ ↦ 2 * halfChordAngle x y t + Real.pi) (2 * β') r := by
    simpa only [mul_one, add_zero] using (hβ_deriv.const_mul 2).add_const Real.pi
  have hcl_deriv :=
    ((hasDerivAt_multipleClausen_two hθ_ioo).comp r hθ_deriv).const_mul (1 / 2 : ℝ)
  have hd_pos : 0 < dist x y := dist_pos.mpr hne
  have hdiv_pos : 0 < dist x y / r := div_pos hd_pos hr
  have hdiv_deriv : HasDerivAt (fun t : ℝ ↦ dist x y / t) (-(dist x y / r ^ 2)) r := by
    have h := ((hasDerivAt_id r).inv hr.ne').const_mul (dist x y)
    convert h using 1
    · ext t; simp [div_eq_mul_inv]
    · simp only [id_eq]; ring
  have hlog_deriv : HasDerivAt (fun t : ℝ ↦ Real.log (dist x y / t)) (-(1 / r)) r := by
    refine (hdiv_deriv.log hdiv_pos.ne').congr_deriv ?_
    field_simp [hd_pos.ne', hr.ne']
  have hprod_deriv := hβ_deriv.mul hlog_deriv
  have hsin_eq : 2 * |Real.sin ((2 * β + Real.pi) / 2)| = dist x y / r := by
    have harg : (2 * β + Real.pi) / 2 = β + Real.pi / 2 := by ring
    rw [harg, Real.sin_add_pi_div_two]
    have hcos_eq : Real.cos β = dist x y / (2 * r) := by
      rw [show β = halfChordAngle x y r from rfl, halfChordAngle_def]
      exact Real.cos_arccos (by linarith [div_nonneg hd_pos.le (by positivity : 0 ≤ 2 * r)])
        ((div_le_one (by positivity)).mpr hlt.le)
    rw [abs_of_pos (by rw [hcos_eq]; positivity), hcos_eq]
    field_simp [hr.ne']
  refine (hcl_deriv.add hprod_deriv).congr_deriv ?_
  rw [hsin_eq]
  ring

private lemma hasDerivAt_sine_part {x y : EuclideanSpace ℝ (Fin 2)} (hne : x ≠ y)
    {r : ℝ} (hr : 0 < r) (hlt : dist x y < 2 * r) :
    HasDerivAt
      (fun t : ℝ ↦ halfChordAngle x y t - (1 / 2) * Real.sin (2 * halfChordAngle x y t))
      (dist x y * Real.sqrt (4 * r ^ 2 - dist x y ^ 2) / (2 * r ^ 3)) r := by
  set β : ℝ := halfChordAngle x y r
  set β' : ℝ := dist x y / (r * Real.sqrt (4 * r ^ 2 - dist x y ^ 2))
  have hβ_deriv : HasDerivAt (fun t : ℝ ↦ halfChordAngle x y t) β' r :=
    hasDerivAt_halfChordAngle hne hr hlt
  have hsin_deriv : HasDerivAt (fun t : ℝ ↦ (1 / 2) * Real.sin (2 * halfChordAngle x y t))
      ((1 / 2) * (Real.cos (2 * β) * (2 * β'))) r := by
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * halfChordAngle x y t) (2 * β') r :=
      hβ_deriv.const_mul 2
    exact ((Real.hasDerivAt_sin (2 * β)).comp r h2).const_mul (1 / 2 : ℝ)
  refine (hβ_deriv.sub hsin_deriv).congr_deriv ?_
  have hcos2 : 1 - Real.cos (2 * β) = 2 * Real.sin β ^ 2 := by
    have h2 := Real.cos_two_mul β
    have hsc := Real.sin_sq_add_cos_sq β
    linarith
  have hsin_sq : Real.sin β ^ 2 = (4 * r ^ 2 - dist x y ^ 2) / (4 * r ^ 2) := by
    have hsin : Real.sin β = Real.sqrt (1 - (dist x y / (2 * r)) ^ 2) := by
      rw [show β = halfChordAngle x y r from rfl, halfChordAngle_def]
      exact Real.sin_arccos _
    rw [hsin, Real.sq_sqrt (by
      have hle1 : (dist x y / (2 * r)) ^ 2 ≤ 1 := by
        rw [sq_le_one_iff_abs_le_one, abs_of_nonneg (div_nonneg dist_nonneg (by positivity))]
        exact (div_le_one (by positivity)).mpr hlt.le
      linarith)]
    field_simp [hr.ne']; ring
  have hrad_pos : 0 < 4 * r ^ 2 - dist x y ^ 2 := by nlinarith [dist_nonneg (x := x) (y := y)]
  have hsqrt_ne : Real.sqrt (4 * r ^ 2 - dist x y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
  have hsq_rad : Real.sqrt (4 * r ^ 2 - dist x y ^ 2) ^ 2 = 4 * r ^ 2 - dist x y ^ 2 :=
    Real.sq_sqrt hrad_pos.le
  calc β' - (1 / 2) * (Real.cos (2 * β) * (2 * β'))
      = (1 - Real.cos (2 * β)) * β' := by ring
    _ = 2 * ((4 * r ^ 2 - dist x y ^ 2) / (4 * r ^ 2)) * β' := by rw [hcos2, hsin_sq]
    _ = 2 * (Real.sqrt (4 * r ^ 2 - dist x y ^ 2) ^ 2 / (4 * r ^ 2)) *
          (dist x y / (r * Real.sqrt (4 * r ^ 2 - dist x y ^ 2))) := by
        rw [hsq_rad]
    _ = dist x y * Real.sqrt (4 * r ^ 2 - dist x y ^ 2) / (2 * r ^ 3) := by
        field_simp [hr.ne', hsqrt_ne]
        norm_num

/-- Fundamental Theorem of Calculus derivative identity for `leafAntideriv`:
`(d/dr) leafAntideriv x y isPos r = (2 * r ^ (-3 : ℤ)) * arcAreaAntideriv x y isPos r`
for `x ≠ y`, `0 < r`, and `dist x y < 2 * r` (`prior.tex:1078-1137`). -/
theorem hasDerivAt_leafAntideriv {x y : EuclideanSpace ℝ (Fin 2)} (hne : x ≠ y)
    (isPos : Bool) {r : ℝ} (hr : 0 < r) (hlt : dist x y < 2 * r) :
    HasDerivAt (leafAntideriv x y isPos)
      ((2 * r ^ (-3 : ℤ)) * arcAreaAntideriv x y isPos r) r := by
  let sgn : ℝ := if isPos then 1 else -1
  let α : ℝ := paperAngle x y
  let β : ℝ := halfChordAngle x y r
  let ip1 : ℝ := ⟪x, EuclideanGeometry.unitDir (α - Real.pi / 2)⟫
  let ip2 : ℝ := ⟪x, EuclideanGeometry.unitDir α⟫
  have hd_pos : 0 < dist x y := dist_pos.mpr hne
  have h1 : HasDerivAt (fun t : ℝ ↦ α * Real.log t) (α * r⁻¹) r :=
    (Real.hasDerivAt_log hr.ne').const_mul α
  have h2 : HasDerivAt
      (fun t : ℝ ↦ sgn * ((1 / 2) * Real.multipleClausen [2] (2 * halfChordAngle x y t + Real.pi) +
        halfChordAngle x y t * Real.log (dist x y / t)))
      (sgn * (-(β / r))) r :=
    (hasDerivAt_clausen_log_part hne hr hlt).const_mul sgn
  have h3 : HasDerivAt (fun t : ℝ ↦ (dist x y / (4 * t ^ 2)) * ip1)
      (-(dist x y / (2 * r ^ 3)) * ip1) r := by
    have hpow : HasDerivAt (fun t : ℝ ↦ (t ^ 2)⁻¹) (-2 * r / (r ^ 2) ^ 2) r := by
      have h := HasDerivAt.inv (𝕜 := ℝ) (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr.ne')
      convert h using 1
      ring
    have hscaled := (hpow.const_mul (dist x y / 4)).mul_const ip1
    convert hscaled using 1
    · ext t; simp only [div_eq_mul_inv]; ring
    · field_simp [hr.ne']; ring
  have h4 : HasDerivAt
      (fun t : ℝ ↦ sgn * ((ip2 / dist x y) *
        (halfChordAngle x y t - (1 / 2) * Real.sin (2 * halfChordAngle x y t))))
      (sgn * ((ip2 / dist x y) *
        (dist x y * Real.sqrt (4 * r ^ 2 - dist x y ^ 2) / (2 * r ^ 3)))) r :=
    ((hasDerivAt_sine_part hne hr hlt).const_mul (ip2 / dist x y)).const_mul sgn
  have hcomb := ((h1.sub h2).sub h3).add h4
  refine hcomb.congr_deriv ?_
  rw [arcAreaAntideriv_def, show (-3 : ℤ) = -(3 : ℕ) by rfl, zpow_neg, zpow_natCast]
  have hid : (2 * r) ^ 2 * (1 - (dist x y / (2 * r)) ^ 2) = 4 * r ^ 2 - dist x y ^ 2 := by
    field_simp [hr.ne']; ring
  have hsqrt : 2 * r * Real.sqrt (1 - (dist x y / (2 * r)) ^ 2) =
      Real.sqrt (4 * r ^ 2 - dist x y ^ 2) := by
    conv_lhs => lhs; rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * r)]
    rw [← Real.sqrt_mul (sq_nonneg _), hid]
  dsimp only [sgn, α, β, ip1, ip2]
  rw [← hsqrt]
  field_simp [hr.ne', hd_pos.ne']
  ring

private lemma continuous_multipleClausen_two : Continuous (Real.multipleClausen [2]) := by
  have hcont_poly : ContinuousOn (MultipleZeta.multiplePolylog [2]) (Metric.closedBall 0 1) :=
    MultipleZeta.continuousOn_multiplePolylog_cons_replicate_one (k := 2) le_rfl 0
  have hcont_circ : Continuous (fun θ : ℝ ↦
      MultipleZeta.multiplePolylog [2] (Complex.exp (Complex.I * θ))) :=
    hcont_poly.comp_continuous (by fun_prop) fun θ ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp_I_mul_ofReal]
  have heq : Real.multipleClausen [2] = fun θ : ℝ ↦
      (MultipleZeta.multiplePolylog [2] (Complex.exp (Complex.I * θ))).im :=
    funext (Real.multipleClausen_of_even (by decide : Even ([2] : List ℕ).sum))
  rw [heq]
  exact Complex.continuous_im.comp hcont_circ

/-- Continuity of `leafAntideriv x y isPos` on `[r_l, r_r]` whenever `0 < r_l`. -/
lemma continuousOn_leafAntideriv (x y : EuclideanSpace ℝ (Fin 2)) (isPos : Bool)
    {r_l r_r : ℝ} (hr_l : 0 < r_l) :
    ContinuousOn (leafAntideriv x y isPos) (Set.Icc r_l r_r) := by
  have hIcc_pos : ∀ r ∈ Set.Icc r_l r_r, r ≠ 0 := fun r hr ↦ (hr_l.trans_le hr.1).ne'
  have hβ_cont : ContinuousOn (fun r ↦ halfChordAngle x y r) (Set.Icc r_l r_r) :=
    (continuousOn_halfChordAngle x y).mono fun r hr ↦ Set.mem_Ioi.mpr (hr_l.trans_le hr.1)
  have hlog1 : ContinuousOn (fun r ↦ paperAngle x y * Real.log r) (Set.Icc r_l r_r) :=
    continuousOn_const.mul (Real.continuousOn_log.mono hIcc_pos)
  have hcl : ContinuousOn
      (fun r ↦ Real.multipleClausen [2] (2 * halfChordAngle x y r + Real.pi)) (Set.Icc r_l r_r) :=
    continuous_multipleClausen_two.comp_continuousOn
      ((continuousOn_const.mul hβ_cont).add continuousOn_const)
  have hlog2 : ContinuousOn
      (fun r ↦ halfChordAngle x y r * Real.log (dist x y / r)) (Set.Icc r_l r_r) := by
    by_cases hd0 : dist x y = 0
    · have hzero : (fun r ↦ halfChordAngle x y r * Real.log (dist x y / r)) = fun _ ↦ 0 := by
        funext r; simp [hd0]
      rw [hzero]; exact continuousOn_const
    · refine hβ_cont.mul (Real.continuousOn_log.comp
        (continuousOn_const.div continuousOn_id hIcc_pos) fun r hr ↦ ?_)
      exact div_ne_zero hd0 (hIcc_pos r hr)
  have hpoly : ContinuousOn
      (fun r ↦ (dist x y / (4 * r ^ 2)) *
        ⟪x, EuclideanGeometry.unitDir (paperAngle x y - Real.pi / 2)⟫) (Set.Icc r_l r_r) :=
    (continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 2))
      fun r hr ↦ mul_ne_zero four_ne_zero (pow_ne_zero 2 (hIcc_pos r hr))).mul continuousOn_const
  have hsin : ContinuousOn
      (fun r ↦ halfChordAngle x y r - (1 / 2) * Real.sin (2 * halfChordAngle x y r))
      (Set.Icc r_l r_r) :=
    hβ_cont.sub (continuousOn_const.mul
      (Real.continuous_sin.comp_continuousOn (continuousOn_const.mul hβ_cont)))
  exact ((hlog1.sub (continuousOn_const.mul ((continuousOn_const.mul hcl).add hlog2))).sub
    hpoly).add (continuousOn_const.mul (continuousOn_const.mul hsin))

private lemma intervalIntegrable_two_zpow_neg_three_mul_arcAreaAntideriv_lp
    {r_l r_r : ℝ} (hl : 0 < r_l) (hle : r_l ≤ r_r)
    (x y : EuclideanSpace ℝ (Fin 2)) (isPos : Bool) :
    IntervalIntegrable (fun r : ℝ ↦ (2 * r ^ (-3 : ℤ)) * arcAreaAntideriv x y isPos r)
      MeasureTheory.volume r_l r_r := by
  have hsub : Set.Icc r_l r_r ⊆ Set.Ioi 0 := fun r hr ↦ Set.mem_Ioi.mpr (hl.trans_le hr.1)
  have hcont : ContinuousOn (fun r : ℝ ↦ (2 * r ^ (-3 : ℤ)) * arcAreaAntideriv x y isPos r)
      (Set.Icc r_l r_r) :=
    (continuousOn_const.mul ((continuousOn_zpow₀ (-3)).mono fun r hr ↦
      Set.mem_compl_singleton_iff.mpr (hl.trans_le (Set.mem_Icc.mp hr).1).ne')).mul
      ((arcAreaAntideriv_continuousOn x y isPos).mono hsub)
  exact hcont.intervalIntegrable_of_Icc hle

/-- Exact evaluation of `∫ r in r_l..r_r, (2 * r ^ (-3 : ℤ)) * arcAreaAntideriv x y isPos r`
as `leafAntideriv x y isPos r_r - leafAntideriv x y isPos r_l` (`prior.tex:906, 1078-1137`). -/
theorem integral_two_zpow_neg_three_mul_arcAreaAntideriv_eq_sub
    {x y : EuclideanSpace ℝ (Fin 2)} (hne : x ≠ y) (isPos : Bool)
    {r_l r_r : ℝ} (hr_l : 0 < r_l) (hle : r_l ≤ r_r) (hd_le : dist x y ≤ 2 * r_l) :
    (∫ r in r_l..r_r, (2 * r ^ (-3 : ℤ)) * arcAreaAntideriv x y isPos r) =
      leafAntideriv x y isPos r_r - leafAntideriv x y isPos r_l :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
    (continuousOn_leafAntideriv x y isPos hr_l)
    (fun r hr ↦ hasDerivAt_leafAntideriv hne isPos (hr_l.trans hr.1)
      (hd_le.trans_lt (by linarith [hr.1])))
    (intervalIntegrable_two_zpow_neg_three_mul_arcAreaAntideriv_lp hr_l hle x y isPos)

end ClausenAntiderivative

/-! ### Constructive leaf probability formula (Proposition 1) -/

section ConstructiveLeafProbability

/-- Left endpoint `r_l` of the `l`-th critical-radius subinterval. -/
@[expose] noncomputable def critRadLeft (a : Finset (EuclideanSpace ℝ (Fin 2)))
    (rMin rMax : ℝ) (hrlt : rMin < rMax)
    (l : Fin ((sortedCriticalRadii a rMin rMax).length - 1)) : ℝ :=
  (sortedCriticalRadii a rMin rMax)[l.1]'(by
    have h2 := sortedCriticalRadii_length_ge_two a hrlt; omega)

/-- Definitional unfolding of `critRadLeft`. -/
lemma critRadLeft_def (a : Finset (EuclideanSpace ℝ (Fin 2)))
    (rMin rMax : ℝ) (hrlt : rMin < rMax)
    (l : Fin ((sortedCriticalRadii a rMin rMax).length - 1)) :
    critRadLeft a rMin rMax hrlt l =
      (sortedCriticalRadii a rMin rMax)[l.1]'(by
        have h2 := sortedCriticalRadii_length_ge_two a hrlt; omega) := rfl

/-- Right endpoint `r_{l+1}` of the `l`-th critical-radius subinterval. -/
@[expose] noncomputable def critRadRight (a : Finset (EuclideanSpace ℝ (Fin 2)))
    (rMin rMax : ℝ) (hrlt : rMin < rMax)
    (l : Fin ((sortedCriticalRadii a rMin rMax).length - 1)) : ℝ :=
  (sortedCriticalRadii a rMin rMax)[l.1 + 1]'(by
    have h2 := sortedCriticalRadii_length_ge_two a hrlt; omega)

/-- Definitional unfolding of `critRadRight`. -/
lemma critRadRight_def (a : Finset (EuclideanSpace ℝ (Fin 2)))
    (rMin rMax : ℝ) (hrlt : rMin < rMax)
    (l : Fin ((sortedCriticalRadii a rMin rMax).length - 1)) :
    critRadRight a rMin rMax hrlt l =
      (sortedCriticalRadii a rMin rMax)[l.1 + 1]'(by
        have h2 := sortedCriticalRadii_length_ge_two a hrlt; omega) := rfl

private lemma adj_sortedCriticalRadii_mem_Icc_lp {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {rMin rMax : ℝ} (hlt : rMin < rMax) {l : ℕ}
    (hl : l + 1 < (sortedCriticalRadii a rMin rMax).length) :
    (sortedCriticalRadii a rMin rMax)[l] ∈ Set.Icc rMin rMax ∧
      (sortedCriticalRadii a rMin rMax)[l + 1] ∈ Set.Icc rMin rMax :=
  ⟨mem_criticalRadiusSet_mem_Icc hlt.le (mem_sortedCriticalRadii_iff.mp (List.getElem_mem _)),
   mem_criticalRadiusSet_mem_Icc hlt.le (mem_sortedCriticalRadii_iff.mp (List.getElem_mem _))⟩

private lemma adj_sortedCriticalRadii_props {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {rMin rMax : ℝ} (hrMin : 0 < rMin) (hrlt : rMin < rMax)
    (l : Fin ((sortedCriticalRadii a rMin rMax).length - 1)) :
    let r_l := critRadLeft a rMin rMax hrlt l
    let r_r := critRadRight a rMin rMax hrlt l
    let r_m := (r_l + r_r) / 2
    0 < r_l ∧ rMin ≤ r_l ∧ r_r ≤ rMax ∧ r_l < r_r ∧
      r_m ∈ Set.Ioo r_l r_r ∧
      Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ) := by
  have hl : l.1 + 1 < (sortedCriticalRadii a rMin rMax).length := by
    have h2 := sortedCriticalRadii_length_ge_two a hrlt; omega
  obtain ⟨hmem_l, hmem_r⟩ := adj_sortedCriticalRadii_mem_Icc_lp hrlt hl
  obtain ⟨hadj_lt, hdisj⟩ := disjoint_Ioo_criticalRadiusSet_of_adj hl
  refine ⟨hrMin.trans_le hmem_l.1, hmem_l.1, hmem_r.2, hadj_lt,
    ⟨by dsimp [critRadLeft, critRadRight]; linarith,
     by dsimp [critRadLeft, critRadRight]; linarith⟩, hdisj⟩

/-- Constructive closed-form evaluation of `inclusionProb env 0 a v` for a power-law disk dead
leaves environment (Proposition 1, `prior.tex:900-926`, repaired with
midpoint indicators and explicit full-circle wrap logarithms). -/
theorem inclusionProb_constructive
    {Ω : Type*} [MeasurableSpace Ω] (env : DeadLeavesEnvironment Ω)
    {rad : Ω → ℝ} {rMin rMax : ℝ} (hrMin : 0 < rMin) (hrlt : rMin < rMax)
    (hshape : env.shape 0 = fun ω ↦ closedBallClosed 0 (rad ω))
    (hrad : HasLaw rad
      (MeasureTheory.volume.withDensity fun r ↦ ENNReal.ofReal (powerLawDensity rMin rMax r))
      env.measure)
    {a v : Finset (EuclideanSpace ℝ (Fin 2))} (hv : v.Nonempty) (hva : v ⊆ a)
    (hsub : ∀ r ∈ Set.Icc rMin rMax, possiblePos a v r ⊆ env.boundSet) :
    inclusionProb env 0 a v =
      (MeasureTheory.volume.real env.boundSet * (rMin⁻¹ ^ 2 - rMax⁻¹ ^ 2))⁻¹ *
        ∑ l : Fin ((sortedCriticalRadii a rMin rMax).length - 1),
          let r_l := critRadLeft a rMin rMax hrlt l
          let r_r := critRadRight a rMin rMax hrlt l
          let r_m := (r_l + r_r) / 2
          2 * Real.pi * (possiblePosWrapCount a v r_m : ℝ) * Real.log (r_r / r_l) +
            ∑ x ∈ a, ∑ y ∈ a, ∑ isPos : Bool,
              relevantCircleInterBool a v r_m x y isPos * boundaryOrientSign v x y isPos *
                (leafAntideriv x y isPos r_r - leafAntideriv x y isPos r_l) := by
  rw [inclusionProb_powerLaw_eq_sum_antideriv_integrals env hrMin hrlt hshape hrad hv hva hsub]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  dsimp only
  obtain ⟨hr_l_pos, hlo, hhi, hadj_lt, hrm_ioo, hdisj⟩ := adj_sortedCriticalRadii_props hrMin hrlt l
  set r_l := critRadLeft a rMin rMax hrlt l
  set r_r := critRadRight a rMin rMax hrlt l
  set r_m := (r_l + r_r) / 2
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
    Finset.sum_congr rfl fun isPos _ ↦ ?_
  change relevantCircleInterBool a v r_m x y isPos * boundaryOrientSign v x y isPos *
      (∫ r in r_l..r_r, (2 * r ^ (-3 : ℤ)) * arcAreaAntideriv x y isPos r) =
    relevantCircleInterBool a v r_m x y isPos * boundaryOrientSign v x y isPos *
      (leafAntideriv x y isPos r_r - leafAntideriv x y isPos r_l)
  by_cases hrel : relevantCircleInterBool a v r_m x y isPos = 0
  · simp only [hrel, zero_mul]
  · obtain ⟨_, _, hne, hd_l, _⟩ :=
      dist_le_two_mul_left_of_relevantCircleInterBool_ne_zero hlo hhi hdisj hrm_ioo hrel
    rw [integral_two_zpow_neg_three_mul_arcAreaAntideriv_eq_sub
      hne isPos hr_l_pos hadj_lt.le hd_l]

/-- Constructive closed-form evaluation of `(env.measure (leafHitNonempty env.leaf 0 a)).toReal`
for a power-law disk dead leaves environment (Proposition 1,
`prior.tex:931-937`, repaired with midpoint indicators and explicit branch-wrap logarithms). -/
theorem prob_leafHitNonempty_constructive
    {Ω : Type*} [MeasurableSpace Ω] (env : DeadLeavesEnvironment Ω)
    {rad : Ω → ℝ} {rMin rMax : ℝ} (hrMin : 0 < rMin) (hrlt : rMin < rMax)
    (hshape : env.shape 0 = fun ω ↦ closedBallClosed 0 (rad ω))
    (hrad : HasLaw rad
      (MeasureTheory.volume.withDensity fun r ↦ ENNReal.ofReal (powerLawDensity rMin rMax r))
      env.measure)
    {a : Finset (EuclideanSpace ℝ (Fin 2))}
    (hsub : ∀ r ∈ Set.Icc rMin rMax, nonEmptyPos a r ⊆ env.boundSet) :
    (env.measure (leafHitNonempty env.leaf 0 a)).toReal =
      (MeasureTheory.volume.real env.boundSet * (rMin⁻¹ ^ 2 - rMax⁻¹ ^ 2))⁻¹ *
        ∑ l : Fin ((sortedCriticalRadii a rMin rMax).length - 1),
          let r_l := critRadLeft a rMin rMax hrlt l
          let r_r := critRadRight a rMin rMax hrlt l
          let r_m := (r_l + r_r) / 2
          2 * Real.pi * (nonEmptyPosWrapCount a r_m : ℝ) * Real.log (r_r / r_l) +
            ∑ x ∈ a, ∑ y ∈ a, ∑ isPos : Bool,
              nonEmptyRelevantCircleInterBool a r_m x y isPos * nonEmptyBoundaryOrientSign isPos *
                (leafAntideriv x y isPos r_r - leafAntideriv x y isPos r_l) := by
  rw [prob_leafHitNonempty_powerLaw_eq_sum_antideriv_integrals env hrMin hrlt hshape hrad hsub]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  dsimp only
  obtain ⟨hr_l_pos, hlo, hhi, hadj_lt, hrm_ioo, hdisj⟩ := adj_sortedCriticalRadii_props hrMin hrlt l
  set r_l := critRadLeft a rMin rMax hrlt l
  set r_r := critRadRight a rMin rMax hrlt l
  set r_m := (r_l + r_r) / 2
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
    Finset.sum_congr rfl fun isPos _ ↦ ?_
  change nonEmptyRelevantCircleInterBool a r_m x y isPos * nonEmptyBoundaryOrientSign isPos *
      (∫ r in r_l..r_r, (2 * r ^ (-3 : ℤ)) * arcAreaAntideriv x y isPos r) =
    nonEmptyRelevantCircleInterBool a r_m x y isPos * nonEmptyBoundaryOrientSign isPos *
      (leafAntideriv x y isPos r_r - leafAntideriv x y isPos r_l)
  by_cases hrel : nonEmptyRelevantCircleInterBool a r_m x y isPos = 0
  · simp only [hrel, zero_mul]
  · obtain ⟨_, _, hne, hd_l, _⟩ :=
      dist_le_two_mul_left_of_nonEmptyRelevantCircleInterBool_ne_zero hlo hhi hdisj hrm_ioo hrel
    rw [integral_two_zpow_neg_three_mul_arcAreaAntideriv_eq_sub
      hne isPos hr_l_pos hadj_lt.le hd_l]

end ConstructiveLeafProbability

/-! ### Pre-critical singleton integral (Corollary 1) and Algorithm 2 -/

section SingletonBeforeCriticalAndPriorAlg

private lemma integral_zpow_neg_one_lp {r_l r_r : ℝ} (hl : 0 < r_l) (hlt : r_l < r_r) :
    ∫ r in r_l..r_r, r ^ (-1 : ℤ) = Real.log (r_r / r_l) := by
  have hr : 0 < r_r := hl.trans hlt
  have hcont : ContinuousOn (fun r : ℝ ↦ r ^ (-1 : ℤ)) (Set.Icc r_l r_r) :=
    (continuousOn_zpow₀ (-1)).mono fun r hm ↦
      Set.mem_compl_singleton_iff.mpr (hl.trans_le (Set.mem_Icc.mp hm).1).ne'
  have hderiv : ∀ r ∈ Set.uIcc r_l r_r, HasDerivAt Real.log (r ^ (-1 : ℤ)) r := fun r hm ↦ by
    rw [Set.uIcc_of_le hlt.le] at hm
    have hrpos : 0 < r := hl.trans_le hm.1
    simpa [zpow_neg, zpow_one] using Real.hasDerivAt_log hrpos.ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable_of_Icc hlt.le), Real.log_div hr.ne' hl.ne']

private lemma intervalIntegrable_two_zpow_neg_one_lp {r_l r_r : ℝ}
    (hl : 0 < r_l) (hle : r_l ≤ r_r) :
    IntervalIntegrable (fun r : ℝ ↦ (2 * r ^ (-3 : ℤ)) * r ^ 2) MeasureTheory.volume r_l r_r := by
  have hcont : ContinuousOn (fun r : ℝ ↦ (2 * r ^ (-3 : ℤ)) * r ^ 2) (Set.Icc r_l r_r) :=
    (continuousOn_const.mul ((continuousOn_zpow₀ (-3)).mono fun r hr ↦
      Set.mem_compl_singleton_iff.mpr (hl.trans_le (Set.mem_Icc.mp hr).1).ne')).mul
      (continuousOn_id.pow 2)
  exact hcont.intervalIntegrable_of_Icc hle

private lemma integral_two_zpow_neg_three_mul_sq_lp {r_l r_r : ℝ} (hl : 0 < r_l) (hle : r_l ≤ r_r) :
    ∫ r in r_l..r_r, (2 * r ^ (-3 : ℤ)) * r ^ 2 = 2 * Real.log (r_r / r_l) := by
  have hr : 0 < r_r := hl.trans_le hle
  have hderiv : ∀ r ∈ Set.uIcc r_l r_r,
      HasDerivAt (fun t : ℝ ↦ 2 * Real.log t) ((2 * r ^ (-3 : ℤ)) * r ^ 2) r := fun r hm ↦ by
    rw [Set.uIcc_of_le hle] at hm
    have hrpos : 0 < r := hl.trans_le hm.1
    refine ((Real.hasDerivAt_log hrpos.ne').const_mul 2).congr_deriv ?_
    rw [zpow_neg]; norm_cast; field_simp [hrpos.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_two_zpow_neg_one_lp hl hle), ← mul_sub, Real.log_div hr.ne' hl.ne']

private lemma intervalIntegrable_finset_sum_lp {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun r ↦ ∑ i ∈ s, f i r) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | insert x s hx ih =>
    have hfun : (fun r ↦ ∑ i ∈ insert x s, f i r) = fun r ↦ f x r + ∑ i ∈ s, f i r := by
      ext r; exact Finset.sum_insert hx
    rw [hfun]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_finset_sum_lp {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ r in a..b, ∑ i ∈ s, f i r) = ∑ i ∈ s, ∫ r in a..b, f i r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hfun : (fun r ↦ ∑ i ∈ insert x s, f i r) = fun r ↦ f x r + ∑ i ∈ s, f i r := by
      ext r; exact Finset.sum_insert hx
    rw [hfun, Finset.sum_insert hx,
      intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s))
        (intervalIntegrable_finset_sum_lp s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Clamped first critical radius `min(r_max, min_{y ∈ a \ {x}} r^*_{xy})` for a pixel `x ∈ a`
(Corollary 1, `prior.tex:1150-1152`, repaired by clamping at `r_max`). -/
@[expose] noncomputable def firstCriticalRadius (a : Finset (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) (rMax : ℝ) : ℝ :=
  (a.erase x).fold min rMax (fun y ↦ pairCriticalRadius x y)

/-- Definitional unfolding of `firstCriticalRadius`. -/
lemma firstCriticalRadius_def (a : Finset (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) (rMax : ℝ) :
    firstCriticalRadius a x rMax =
      (a.erase x).fold min rMax (fun y ↦ pairCriticalRadius x y) := rfl

lemma firstCriticalRadius_le_rMax (a : Finset (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) (rMax : ℝ) :
    firstCriticalRadius a x rMax ≤ rMax := by
  rw [firstCriticalRadius]
  refine Finset.induction_on (a.erase x) (by simp) fun y s hy ih ↦ ?_
  rw [Finset.fold_insert hy]
  exact (min_le_right _ _).trans ih

lemma firstCriticalRadius_le_pairCriticalRadius {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {x y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ a.erase x) (rMax : ℝ) :
    firstCriticalRadius a x rMax ≤ pairCriticalRadius x y := by
  rw [firstCriticalRadius]
  generalize a.erase x = s at hy ⊢
  induction s using Finset.induction_on with
  | empty => simp at hy
  | @insert z s hz ih =>
    rw [Finset.fold_insert hz]
    rcases Finset.mem_insert.mp hy with rfl | hys
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hys)

lemma possiblePos_singleton_eq_closedBall {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} {rMax r : ℝ} (hr : r < firstCriticalRadius a x rMax) :
    possiblePos a {x} r = Metric.closedBall x r := by
  ext p
  simp only [mem_possiblePos_iff, Finset.mem_sdiff, Finset.mem_singleton, Metric.mem_closedBall]
  refine ⟨fun h ↦ h.1 x rfl, fun hpx ↦ ⟨?_, fun y ⟨hya, hyx⟩ ↦ ?_⟩⟩
  · intro z hz
    rw [hz]
    exact hpx
  · have hle_cr := firstCriticalRadius_le_pairCriticalRadius (Finset.mem_erase.mpr ⟨hyx, hya⟩) rMax
    have h2r : 2 * r < dist x y := by
      have hlt_p : r < pairCriticalRadius x y := lt_of_lt_of_le hr hle_cr
      rw [pairCriticalRadius_def] at hlt_p
      linarith
    have htri : dist x y ≤ dist p x + dist p y := by
      calc dist x y ≤ dist x p + dist p y := dist_triangle x p y
        _ = dist p x + dist p y := by rw [dist_comm]
    linarith

/-- Pre-critical singleton integral (Corollary 1, `prior.tex:1149-1171`,
repaired with upper bound `min(r_i^*, r_max)`). -/
theorem singleton_before_first_critical_radius_integral
    {Ω : Type*} [MeasurableSpace Ω] (env : DeadLeavesEnvironment Ω)
    {rMin rMax : ℝ} (hrMin : 0 < rMin)
    {a : Finset (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin 2)}
    (hr_upper : rMin < firstCriticalRadius a x rMax) :
    (MeasureTheory.volume.real env.boundSet)⁻¹ *
        ∫ r in rMin..(firstCriticalRadius a x rMax),
          powerLawDensity rMin rMax r * MeasureTheory.volume.real (possiblePos a {x} r) =
      (2 * Real.pi / (MeasureTheory.volume.real env.boundSet * (rMin⁻¹ ^ 2 - rMax⁻¹ ^ 2))) *
        Real.log (firstCriticalRadius a x rMax / rMin) := by
  set r₁ : ℝ := firstCriticalRadius a x rMax
  have hr₁_le : r₁ ≤ rMax := firstCriticalRadius_le_rMax a x rMax
  have hrlt : rMin < rMax := lt_of_lt_of_le hr_upper hr₁_le
  rw [intervalIntegral.integral_of_le hr_upper.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hcongr : ∫ r in Set.Ioo rMin r₁,
        powerLawDensity rMin rMax r * MeasureTheory.volume.real (possiblePos a {x} r) =
      ∫ r in Set.Ioo rMin r₁,
        ((2 * Real.pi) / (rMin⁻¹ ^ 2 - rMax⁻¹ ^ 2)) * (r ^ (-1 : ℤ)) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hr_pos : 0 < r := hrMin.trans hr.1
    rw [powerLawDensity_of_mem ⟨hr.1.le, hr.2.le.trans hr₁_le⟩,
      possiblePos_singleton_eq_closedBall hr.2]
    have hvol : MeasureTheory.volume.real (Metric.closedBall x r) = Real.pi * r ^ 2 := by
      rw [MeasureTheory.Measure.real, InnerProductSpace.volume_closedBall]
      simp only [finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hr_pos.le]
      have hgam : Real.Gamma ((↑(2 : ℕ) : ℝ) / 2 + 1) = 1 := by norm_num
      rw [hgam, div_one, Real.sq_sqrt Real.pi_pos.le, ENNReal.toReal_ofReal Real.pi_pos.le,
        mul_comm]
    rw [hvol, show (-3 : ℤ) = -(3 : ℕ) by rfl, show (-1 : ℤ) = -(1 : ℕ) by rfl,
      zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, pow_one]
    field_simp [hr_pos.ne']
  rw [hcongr, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hr_upper.le, intervalIntegral.integral_const_mul,
    integral_zpow_neg_one_lp hrMin hr_upper]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Non-empty leaf probability via inclusion-exclusion / partition sum over non-empty subsets
`\sum_{v ∈ P(a) \ {∅}} P(L_a = v)` (Algorithm 2, `prior.tex:1185, 1236`). -/
theorem prob_leafHitNonempty_eq_sum_powerset_erase_empty
    {Ω : Type*} [MeasurableSpace Ω] (env : DeadLeavesEnvironment Ω)
    (a : Finset (EuclideanSpace ℝ (Fin 2))) :
    (env.measure (leafHitNonempty env.leaf 0 a)).toReal =
      ∑ v ∈ a.powerset.erase ∅, (env.measure (leafHitEq env.leaf 0 a v)).toReal := by
  classical
  have := env.isProb
  have hunion : leafHitNonempty env.leaf 0 a =
      ⋃ v ∈ a.powerset.erase ∅, leafHitEq env.leaf 0 a v := by
    ext ω
    simp only [mem_leafHitNonempty_iff, Set.mem_iUnion, Finset.mem_erase, Finset.mem_powerset,
      mem_leafHitEq_iff, exists_prop]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx0, hxa⟩
      let v0 : Finset (EuclideanSpace ℝ (Fin 2)) := a.filter fun y ↦
        y ∈ (env.leaf 0 ω : Set (EuclideanSpace ℝ (Fin 2)))
      refine ⟨v0, ⟨Finset.nonempty_iff_ne_empty.mp
        ⟨x, Finset.mem_filter.mpr ⟨hxa, hx0⟩⟩, Finset.filter_subset _ _⟩, ?_⟩
      ext y; simp [v0, and_comm]
    · rintro ⟨v, ⟨hvne, hva⟩, heq⟩
      obtain ⟨x, hxv⟩ := Finset.nonempty_iff_ne_empty.mpr hvne
      have hx0 : x ∈ (env.leaf 0 ω : Set (EuclideanSpace ℝ (Fin 2))) :=
        ((Set.ext_iff.mp heq x).mpr (Finset.mem_coe.mpr hxv)).1
      exact ⟨x, hx0, hva hxv⟩
  have hdisj : Set.PairwiseDisjoint (a.powerset.erase ∅ : Set (Finset (EuclideanSpace ℝ (Fin 2))))
      (fun v ↦ leafHitEq env.leaf 0 a v) := by
    intro v₁ _ v₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    apply hne
    apply Finset.coe_injective
    exact (mem_leafHitEq_iff.mp h1).symm.trans (mem_leafHitEq_iff.mp h2)
  have hm_leaf0 : Measurable (env.leaf 0) :=
    (isConnectedRandomClosedSet_iff.mp (env.isConnectedRandomClosedSet_leaf 0)).1.2
  rw [hunion, MeasureTheory.measure_biUnion_finset hdisj
    (fun v _ ↦ measurableSet_leafHitEq hm_leaf0 a v),
    ENNReal.toReal_sum (fun v _ ↦ measure_ne_top env.measure _)]

/-- Unreduced critical-radius interval contribution in Algorithm 2 (`prior.tex:1222-1231`):
the exact interval integral of `2 * r ^ (-3 : ℤ) * volume.real (possiblePos a v r)` on `(r_l, r_r)`
equals the sum of antiderivative differences plus the explicit full-circle branch-wrap term
`2π m_l log(r_r / r_l)` (which `prior.tex:1231` erroneously reduced modulo `2π log(r_r / r_l)`). -/
theorem interval_integral_possiblePos_eq_antideriv_sum_add_wrap
    {a v : Finset (EuclideanSpace ℝ (Fin 2))} (hv : v.Nonempty) (hva : v ⊆ a)
    {rMin rMax : ℝ} (hrMin : 0 < rMin) (hrlt : rMin < rMax)
    (l : Fin ((sortedCriticalRadii a rMin rMax).length - 1)) :
    let r_l := critRadLeft a rMin rMax hrlt l
    let r_r := critRadRight a rMin rMax hrlt l
    let r_m := (r_l + r_r) / 2
    (∫ r in r_l..r_r, (2 * r ^ (-3 : ℤ)) * MeasureTheory.volume.real (possiblePos a v r)) =
      2 * Real.pi * (possiblePosWrapCount a v r_m : ℝ) * Real.log (r_r / r_l) +
        ∑ x ∈ a, ∑ y ∈ a, ∑ isPos : Bool,
          relevantCircleInterBool a v r_m x y isPos * boundaryOrientSign v x y isPos *
            (leafAntideriv x y isPos r_r - leafAntideriv x y isPos r_l) := by
  dsimp only
  obtain ⟨hr_l_pos, hlo, hhi, hadj_lt, hrm_ioo, hdisj⟩ := adj_sortedCriticalRadii_props hrMin hrlt l
  set r_l := critRadLeft a rMin rMax hrlt l
  set r_r := critRadRight a rMin rMax hrlt l
  set r_m := (r_l + r_r) / 2
  rw [intervalIntegral.integral_of_le hadj_lt.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hcongr : ∫ r in Set.Ioo r_l r_r,
        (2 * r ^ (-3 : ℤ)) * MeasureTheory.volume.real (possiblePos a v r) =
      ∫ r in Set.Ioo r_l r_r,
        (((possiblePosWrapCount a v r_m : ℝ) * Real.pi) * ((2 * r ^ (-3 : ℤ)) * r ^ 2) +
          ∑ x ∈ a, ∑ y ∈ a, ∑ isPos : Bool,
            (relevantCircleInterBool a v r_m x y isPos * boundaryOrientSign v x y isPos) *
              ((2 * r ^ (-3 : ℤ)) * arcAreaAntideriv x y isPos r)) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    rw [volume_possiblePos_eq_const_on_Ioo hv hva hrMin.le hlo hhi hdisj hadj_lt hr, mul_add]
    congr 1
    · ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun isPos _ ↦ by ring
  rw [hcongr, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hadj_lt.le]
  have h1 : IntervalIntegrable (fun r : ℝ ↦
      ((possiblePosWrapCount a v r_m : ℝ) * Real.pi) * ((2 * r ^ (-3 : ℤ)) * r ^ 2))
      MeasureTheory.volume r_l r_r :=
    (intervalIntegrable_two_zpow_neg_one_lp hr_l_pos hadj_lt.le).const_mul _
  have hint_term : ∀ (x y : EuclideanSpace ℝ (Fin 2)) (isPos : Bool),
      IntervalIntegrable (fun r : ℝ ↦
        (relevantCircleInterBool a v r_m x y isPos * boundaryOrientSign v x y isPos) *
          ((2 * r ^ (-3 : ℤ)) * arcAreaAntideriv x y isPos r))
        MeasureTheory.volume r_l r_r := fun x y isPos ↦
    (intervalIntegrable_two_zpow_neg_three_mul_arcAreaAntideriv_lp
      hr_l_pos hadj_lt.le x y isPos).const_mul _
  have h2 : IntervalIntegrable (fun r : ℝ ↦
      ∑ x ∈ a, ∑ y ∈ a, ∑ isPos : Bool,
        (relevantCircleInterBool a v r_m x y isPos * boundaryOrientSign v x y isPos) *
          ((2 * r ^ (-3 : ℤ)) * arcAreaAntideriv x y isPos r))
      MeasureTheory.volume r_l r_r :=
    intervalIntegrable_finset_sum_lp a fun x _ ↦
      intervalIntegrable_finset_sum_lp a fun y _ ↦
        intervalIntegrable_finset_sum_lp Finset.univ fun isPos _ ↦ hint_term x y isPos
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
    integral_two_zpow_neg_three_mul_sq_lp hr_l_pos hadj_lt.le]
  congr 1
  · ring
  · rw [intervalIntegral_finset_sum_lp a fun x _ ↦
      intervalIntegrable_finset_sum_lp a fun y _ ↦
        intervalIntegrable_finset_sum_lp Finset.univ fun isPos _ ↦ hint_term x y isPos]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [intervalIntegral_finset_sum_lp a fun y _ ↦
      intervalIntegrable_finset_sum_lp Finset.univ fun isPos _ ↦ hint_term x y isPos]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [intervalIntegral_finset_sum_lp Finset.univ fun isPos _ ↦ hint_term x y isPos]
    refine Finset.sum_congr rfl fun isPos _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    by_cases hrel : relevantCircleInterBool a v r_m x y isPos = 0
    · simp only [hrel, zero_mul]
    · obtain ⟨_, _, hne, hd_l, _⟩ :=
        dist_le_two_mul_left_of_relevantCircleInterBool_ne_zero
          hlo hhi hdisj hrm_ioo hrel
      rw [integral_two_zpow_neg_three_mul_arcAreaAntideriv_eq_sub
        hne isPos hr_l_pos hadj_lt.le hd_l]

end SingletonBeforeCriticalAndPriorAlg

end Papers.arxiv_2512_05539
