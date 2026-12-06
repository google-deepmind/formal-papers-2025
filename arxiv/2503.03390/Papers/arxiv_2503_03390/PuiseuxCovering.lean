module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sonia Pérez-Díaz, Li-Yong Shen, Xin-Yu Wang,
   R. Magdalena-Benedicto, "Infinity Branches and Asymptotic Analysis of Algebraic Space Curves:
   New Techniques and Applications", arXiv:2503.03390v1, https://arxiv.org/abs/2503.03390v1.
   Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_2503_03390.PuiseuxEval

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.RingTheory.Polynomial.ScaleRoots
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Analysis.Polynomial.Puiseux.Nonmonic.Basic
import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval
import TauCeti.Topology.Algebra.Projectivization.ZeroLocus

/-!
# Analytic Power Series Bridge and Finite Puiseux Coverings for Plane and Space Curves

This module develops the analytic-to-algebraic Puiseux bridge and finite Puiseux covering theorems
for complex algebraic plane and space curves used in Sonia Pérez-Díaz, Li-Yong Shen, Xin-Yu Wang,
and R. Magdalena-Benedicto (*Infinity Branches and Asymptotic Analysis of Algebraic Space Curves:
New Techniques and Applications*, `arXiv:2503.03390`), proved entirely under standard Lean axioms.

## Main results

* `analyticAt_to_powerSeries`: converts any germ `AnalyticAt ℂ f 0` into a convergent
  `PowerSeries ℂ` with `PowerSeries.OnOpenDisc R` agreeing with `f` on `Metric.ball 0 R`.
* `isClosed_projectiveClosure`, `mem_projectiveClosure_of_mem_spaceCurveLocus`: closedness of
  the projective closure `C* ⊆ ℙ³(ℂ)` and embedding of affine curve points into `C*`.
* `analyticAt_pow_mul_of_coeff_zero`, `exists_convergent_puiseux_quotient`,
  `isConvergentAtZero_quotient_of_bounded_real`, `isConvergentAtZero_quotient_of_bounded`:
  analytic factorization, vanishing-order quotient convergence, and asymptotic boundedness
  criterion for convergent Puiseux quotients.
* `mvPolyToPolyX2`, `exists_puiseux_branches_plane_of_no_vertical_inf`: finite Puiseux branch
  covering at infinity for plane curves without `(0 : 1 : 0)` at infinity and nonzero
  discriminant, constructed from
  `TauCeti.Polynomial.exists_analyticOnNhd_nonmonic_powerSubstitution`.
* `planeBranch_lift_to_space_with_eval`, `planeBranch_lift_to_space`,
  `exists_puiseux_branches_space`: lifting planar infinity branches through a valid
  `x₃`-projection under `HasAllInfinityPointsStandard` and finite Puiseux covering for space
  curves.

## Source correspondence

From `SpacialCurves-Method.tex` (`arXiv:2503.03390`):
* Section 2 (Puiseux series at infinity and projective closure): `analyticAt_to_powerSeries`,
  `isClosed_projectiveClosure`, `exists_puiseux_branches_plane_of_no_vertical_inf`.
* Subsection 2.1 (birational `x₃`-projection lift):
  `planeBranch_lift_to_space`, `exists_puiseux_branches_space`.
-/

public section

open Filter Topology Bornology
open scoped LaurentSeries LinearAlgebra.Projectivization ENNReal Polynomial

namespace Papers.arxiv_2503_03390

/-! ### Internal Helpers for Power Series, Shifts, and Roots at Infinity -/

private lemma evalAt_pow_X_local (k : ℕ) (w : ℂ) :
    PowerSeries.evalAt ((PowerSeries.X : PowerSeries ℂ) ^ k) w = w ^ k := by
  induction k with
  | zero => simp [PowerSeries.evalAt_one]
  | succ k ih =>
    have h1 : (PowerSeries.X : PowerSeries ℂ).OnOpenDisc (‖w‖ + 1) := PowerSeries.onOpenDisc_X
    rw [pow_succ, PowerSeries.OnOpenDisc.evalAt_mul (h1.pow k) h1 (lt_add_one ‖w‖), ih,
      PowerSeries.evalAt_X, pow_succ]

private lemma evalAt_pow_of_onOpenDisc {g : PowerSeries ℂ} {R : ℝ} (hg : g.OnOpenDisc R)
    {w : ℂ} (hw : ‖w‖ < R) (k : ℕ) :
    PowerSeries.evalAt (A := ℂ) (g ^ k) w = (PowerSeries.evalAt (A := ℂ) g w) ^ k := by
  induction k with
  | zero => simp [PowerSeries.evalAt_one]
  | succ k ih =>
    rw [pow_succ, PowerSeries.OnOpenDisc.evalAt_mul (hg.pow k) hg hw, ih, pow_succ]

private lemma powerSeries_shift_of_coeff_zero {h : PowerSeries ℂ} {R : ℝ}
    (hh : h.OnOpenDisc R) {k : ℕ} (hk : ∀ j < k, PowerSeries.coeff j h = 0) :
    ∃ s : PowerSeries ℂ, s.OnOpenDisc R ∧
      PowerSeries.coeff 0 s = PowerSeries.coeff k h ∧
      h = PowerSeries.X ^ k * s := by
  let s : PowerSeries ℂ := PowerSeries.mk (fun j ↦ PowerSeries.coeff (j + k) h)
  refine ⟨s, ?_, by simp [s], ?_⟩
  · rw [PowerSeries.onOpenDisc_iff]
    intro r hr hrR
    have hres : h.IsRestricted r := (PowerSeries.onOpenDisc_iff.mp hh) r hr hrR
    rw [PowerSeries.isRestricted_iff'] at hres ⊢
    have hscaled : Tendsto
        (fun j : ℕ ↦ (‖PowerSeries.coeff (j + k) h‖ * r ^ (j + k)) * (r ^ k)⁻¹)
        atTop (𝓝 (0 * (r ^ k)⁻¹)) :=
      (hres.comp (Filter.tendsto_add_atTop_nat k)).mul_const (r ^ k)⁻¹
    rw [zero_mul] at hscaled
    refine hscaled.congr fun j ↦ ?_
    have hrk : r ^ k ≠ 0 := pow_ne_zero k hr.ne'
    simp only [s, PowerSeries.coeff_mk, pow_add]
    field_simp [hrk]
  · ext m
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with hm
    · simp [s, Nat.sub_add_cancel hm]
    · push Not at hm
      exact hk m hm

private lemma hasFPowerSeriesOnBall_evalAt_local {g : PowerSeries ℂ} {R : ℝ} (hR : 0 < R)
    (hg : g.OnOpenDisc R) :
    HasFPowerSeriesOnBall (PowerSeries.evalAt (A := ℂ) g)
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ PowerSeries.coeff n g) 0
      (ENNReal.ofReal R) where
  r_le := by
    rw [← PowerSeries.radius_eq_radius_ofScalars ℂ g]
    refine le_of_forall_lt fun c hc ↦ ?_
    have hc_ne : c ≠ ⊤ := ne_top_of_lt hc
    obtain ⟨r, hcr, hrR⟩ := exists_between ((ENNReal.lt_ofReal_iff_toReal_lt hc_ne).mp hc)
    have hr_pos : 0 < r := lt_of_le_of_lt ENNReal.toReal_nonneg hcr
    have hle : ‖r‖ₑ ≤ g.radius :=
      PowerSeries.le_radius_of_isRestricted ((PowerSeries.onOpenDisc_iff.mp hg) r hr_pos hrR)
    have hcr' : c < ‖r‖ₑ := by
      rw [Real.eNorm_eq_ofReal hr_pos.le, ← ENNReal.ofReal_toReal hc_ne]
      exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr hcr
    exact hcr'.trans_le hle
  r_pos := ENNReal.ofReal_pos.mpr hR
  hasSum := by
    intro y hy
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm] at hy
    have hyR : ‖y‖ < R := by
      have : ENNReal.ofReal ‖y‖ < ENNReal.ofReal R := by
        simpa [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg y)] using hy
      exact (ENNReal.ofReal_lt_ofReal_iff hR).mp this
    rw [zero_add]
    refine (hg.hasSum_evalAt hyR).congr_fun fun n ↦ ?_
    exact FormalMultilinearSeries.ofScalars_apply_eq (c := fun m ↦ PowerSeries.coeff m g) y n

private lemma powerSeries_eq_zero_of_eventually_evalAt_zero {h : PowerSeries ℂ} {R : ℝ}
    (hR : 0 < R) (hh : h.OnOpenDisc R)
    (heq : ∀ᶠ w in 𝓝 (0 : ℂ), PowerSeries.evalAt (A := ℂ) h w = 0) :
    h = 0 := by
  have hp : HasFPowerSeriesAt (PowerSeries.evalAt (A := ℂ) h)
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ PowerSeries.coeff n h) 0 :=
    (hasFPowerSeriesOnBall_evalAt_local hR hh).hasFPowerSeriesAt
  have h0 : HasFPowerSeriesAt (fun _ : ℂ ↦ (0 : ℂ)) (0 : FormalMultilinearSeries ℂ ℂ ℂ) 0 := by
    simpa [constFormalMultilinearSeries_zero] using
      hasFPowerSeriesAt_const (𝕜 := ℂ) (E := ℂ) (c := (0 : ℂ)) (e := (0 : ℂ))
  have hser : FormalMultilinearSeries.ofScalars ℂ (fun n ↦ PowerSeries.coeff n h) = 0 :=
    hp.eq_formalMultilinearSeries_of_eventually h0 heq
  have hfn : (fun n ↦ PowerSeries.coeff n h) = 0 :=
    (FormalMultilinearSeries.ofScalars_series_eq_zero (E := ℂ)).mp hser
  ext n
  simpa using congrFun hfn n

private lemma norm_invRoot_lt_of_gt_local (N : ℕ+) {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : r⁻¹ ^ (N : ℕ) < ‖z‖) : ‖invRoot N z‖ < r := by
  have hz_ne : z ≠ 0 := norm_pos_iff.mp ((pow_pos (inv_pos.mpr hr) (N : ℕ)).trans hz)
  have hpow : ‖invRoot N z‖ ^ (N : ℕ) < r ^ (N : ℕ) := by
    rw [norm_invRoot_pow N hz_ne]
    calc ‖z‖⁻¹ < (r⁻¹ ^ (N : ℕ))⁻¹ := inv_strictAnti₀ (pow_pos (inv_pos.mpr hr) _) hz
      _ = r ^ (N : ℕ) := by rw [← inv_pow, inv_inv]
  exact lt_of_pow_lt_pow_left₀ (N : ℕ) hr.le hpow

private lemma invRoot_inv_pow_real_local (N : ℕ+) {t : ℝ} (ht : 0 < t) :
    invRoot N (((t ^ (N : ℕ))⁻¹ : ℝ) : ℂ) = (t : ℂ) := by
  rw [invRoot_def]
  have hinv : ((((t ^ (N : ℕ))⁻¹ : ℝ) : ℂ))⁻¹ = (((t ^ (N : ℕ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_inv, inv_inv]
  rw [hinv, ← Complex.ofReal_log (pow_pos ht _).le, Real.log_pow]
  have hN : ((N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
  have hdiv : (((N : ℕ) * Real.log t : ℝ) : ℂ) / (N : ℂ) = (Real.log t : ℂ) := by
    push_cast
    exact mul_div_cancel_left₀ _ hN
  rw [hdiv, ← Complex.ofReal_exp, Real.exp_log ht]

private lemma rat_eq_intCast_div_of_den_dvd_local {q : ℚ} {N : ℕ+} (hd : q.den ∣ (N : ℕ)) :
    ((q.num * ((N : ℕ) / q.den : ℤ) : ℤ) : ℚ) / (N : ℕ) = q := by
  have hN : ((N : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmul : (q.den : ℕ) * ((N : ℕ) / q.den) = (N : ℕ) := Nat.mul_div_cancel' hd
  have hq : (q.num : ℚ) = q * (q.den : ℚ) := by
    rw [eq_comm, ← eq_div_iff hden]
    exact (Rat.num_div_den q).symm
  have hdivZ : ((((N : ℕ) / q.den : ℕ) : ℤ) : ℚ) = (((N : ℕ) / q.den : ℕ) : ℚ) :=
    Int.cast_natCast _
  have hdivInt : ((N : ℕ) : ℤ) / (q.den : ℤ) = (((N : ℕ) / q.den : ℕ) : ℤ) :=
    (Int.natCast_ediv (N : ℕ) q.den).symm
  rw [div_eq_iff hN, Int.cast_mul, hdivInt, hdivZ, hq]
  calc q * (q.den : ℚ) * ((N : ℕ) / q.den : ℕ)
      = q * (((q.den : ℕ) * ((N : ℕ) / q.den) : ℕ) : ℚ) := by rw [Nat.cast_mul]; ring
    _ = q * (N : ℕ) := by rw [hmul]

/-! ### Section 1: Analytic Germ to Convergent Power Series -/

/-- Any function `f : ℂ → ℂ` analytic at `0` is represented on a positive open disc
`Metric.ball 0 R` by a formal power series `s : PowerSeries ℂ` satisfying `s.OnOpenDisc R`. -/
theorem analyticAt_to_powerSeries {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∃ (s : PowerSeries ℂ) (R : ℝ), 0 < R ∧ s.OnOpenDisc R ∧
      ∀ w ∈ Metric.ball (0 : ℂ) R, PowerSeries.evalAt (A := ℂ) s w = f w := by
  obtain ⟨p, r, hp⟩ := hf
  let s : PowerSeries ℂ := PowerSeries.mk (fun n ↦ p.coeff n)
  have hs_rad : s.radius = p.radius :=
    PowerSeries.radius_eq_radius_of_norm_eq p fun n ↦ by
      simp [s, FormalMultilinearSeries.norm_apply_eq_norm_coef]
  obtain ⟨c, hc0, hcr⟩ := exists_between (lt_min hp.r_pos (zero_lt_one : (0 : ℝ≥0∞) < 1))
  have hc_ne_top : c ≠ ⊤ :=
    ne_top_of_lt ((hcr.trans_le (min_le_right _ _)).trans ENNReal.one_lt_top)
  let R : ℝ := c.toReal
  have hR_pos : 0 < R := ENNReal.toReal_pos hc0.ne' hc_ne_top
  have hofReal_R : ENNReal.ofReal R = c := ENNReal.ofReal_toReal hc_ne_top
  have hR_lt_r : ENNReal.ofReal R < r := hofReal_R.symm ▸ hcr.trans_le (min_le_left _ _)
  have hs_disc : s.OnOpenDisc R := by
    rw [PowerSeries.onOpenDisc_iff]
    intro ρ hρ hρR
    apply PowerSeries.isRestricted_of_lt_radius
    rw [hs_rad, Real.eNorm_eq_ofReal hρ.le]
    exact ((ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr hρR).trans (hR_lt_r.trans_le hp.r_le)
  refine ⟨s, R, hR_pos, hs_disc, fun w hw ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hw
  have hw_eball : w ∈ Metric.eball (0 : ℂ) r := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    have h1 : (‖w‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖w‖ :=
      (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg w)).symm
    rw [h1]
    exact ((ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr hw).trans hR_lt_r
  have hsum_f : HasSum (fun n : ℕ ↦ PowerSeries.coeff n s • w ^ n) (f w) := by
    refine (hp.hasSum_sub hw_eball).congr_fun fun n ↦ ?_
    simp only [sub_zero, FormalMultilinearSeries.apply_eq_pow_smul_coeff, s, PowerSeries.coeff_mk,
      smul_eq_mul, mul_comm]
  exact (hs_disc.hasSum_evalAt hw).unique hsum_f

/-! ### Section 2: Projective Closure Closedness and Affine Embedding -/

/-- The projective closure `C* ⊆ ℙ³(ℂ)` of any affine ideal `I ⊆ ℂ[x₁, x₂, x₃]` is closed in
`ℙ³(ℂ)`. -/
theorem isClosed_projectiveClosure (I : Ideal (MvPolynomial (Fin 3) ℂ)) :
    IsClosed (projectiveClosure I) := by
  let S :=
    {p : MvPolynomial (Fin 4) ℂ // ∃ d : ℕ, p.IsHomogeneous d ∧ TauCeti.dehomogenize 3 p ∈ I}
  have heq : projectiveClosure I =
      TauCeti.complexProjectiveZeroLocus (fun p : S ↦ (p : MvPolynomial (Fin 4) ℂ)) := by
    ext L
    rw [mem_projectiveClosure_iff, TauCeti.mem_complexProjectiveZeroLocus]
    constructor
    · intro h p v hv
      rcases p.2 with ⟨d, hd, hdeh⟩
      exact h d p.1 hd hdeh v hv
    · intro h d p hp hdeh v hv
      exact h ⟨p, d, hp, hdeh⟩ v hv
  rw [heq]
  exact TauCeti.isClosed_complexProjectiveZeroLocus _

/-- Every affine point `x ∈ spaceCurveLocus I` embeds into `projectiveClosure I` as
`(x 0 : x 1 : x 2 : 1) ∈ ℙ³(ℂ)`. -/
theorem mem_projectiveClosure_of_mem_spaceCurveLocus {I : Ideal (MvPolynomial (Fin 3) ℂ)}
    {x : Fin 3 → ℂ} (hx : x ∈ spaceCurveLocus I) :
    Projectivization.mk ℂ ![x 0, x 1, x 2, 1]
      (by intro h; have := congrFun h 3; simp at this) ∈ projectiveClosure I := by
  rw [mem_projectiveClosure_iff]
  intro d p hp hdeh v hv
  rw [Projectivization.submodule_mk, Submodule.mem_span_singleton] at hv
  obtain ⟨c, rfl⟩ := hv
  rw [hp.eval_smul]
  have hins : (![x 0, x 1, x 2, 1] : Fin 4 → ℂ) = (3 : Fin 4).insertNth 1 x := by
    ext i
    fin_cases i <;> rfl
  rw [hins, ← TauCeti.eval_dehomogenize (3 : Fin 4) p x,
    mem_spaceCurveLocus.mp hx _ hdeh, mul_zero]

/-! ### Section 3: Analytic Division and Convergent Puiseux Quotients -/

/-- If `sf : PowerSeries ℂ` converges on `Metric.ball 0 R`, represents `f` there, and has
vanishing coefficients below `j₀`, then `f t = t ^ j₀ * u t` near `0` for an analytic function `u`
with `u 0 = PowerSeries.coeff j₀ sf`. -/
theorem analyticAt_pow_mul_of_coeff_zero {f : ℂ → ℂ} {sf : PowerSeries ℂ} {R : ℝ}
    (hR : 0 < R) (hsf : sf.OnOpenDisc R)
    (heq : ∀ w ∈ Metric.ball (0 : ℂ) R, PowerSeries.evalAt (A := ℂ) sf w = f w)
    {j₀ : ℕ} (hcoeff : ∀ s < j₀, PowerSeries.coeff s sf = 0) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 = PowerSeries.coeff j₀ sf ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), f t = t ^ j₀ * u t := by
  obtain ⟨s, hs_disc, hs0, hfactor⟩ := powerSeries_shift_of_coeff_zero hsf hcoeff
  refine ⟨PowerSeries.evalAt (A := ℂ) s, ?_, ?_, ?_⟩
  · exact evalAt_analyticOnNhd hR hs_disc 0 (Metric.mem_ball_self hR)
  · rw [PowerSeries.evalAt_at_zero, ← PowerSeries.coeff_zero_eq_constantCoeff, hs0]
    simp
  · filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hR] with t ht
    have ht_norm : ‖t‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using ht
    rw [← heq t ht, hfactor,
      PowerSeries.OnOpenDisc.evalAt_mul (PowerSeries.onOpenDisc_X.pow j₀) hs_disc ht_norm,
      evalAt_pow_X_local]

private lemma exists_onOpenDisc_quotient {gnum gden : PowerSeries ℂ} {R : ℝ} (hR : 0 < R)
    (hnum : gnum.OnOpenDisc R) (hden : gden.OnOpenDisc R)
    {k₀ : ℕ} (hden_k₀ : PowerSeries.coeff k₀ gden ≠ 0)
    (hden_lt : ∀ j < k₀, PowerSeries.coeff j gden = 0)
    (hnum_lt : ∀ j < k₀, PowerSeries.coeff j gnum = 0) :
    ∃ (gquot : PowerSeries ℂ) (R₁ : ℝ), 0 < R₁ ∧ gquot.OnOpenDisc R₁ ∧ gquot * gden = gnum := by
  obtain ⟨snum, hsnum_disc, -, hfac_num⟩ := powerSeries_shift_of_coeff_zero hnum hnum_lt
  obtain ⟨sden, hsden_disc, hsden0, hfac_den⟩ := powerSeries_shift_of_coeff_zero hden hden_lt
  have hana_num : AnalyticAt ℂ (PowerSeries.evalAt (A := ℂ) snum) 0 :=
    evalAt_analyticOnNhd hR hsnum_disc 0 (Metric.mem_ball_self hR)
  have hana_den : AnalyticAt ℂ (PowerSeries.evalAt (A := ℂ) sden) 0 :=
    evalAt_analyticOnNhd hR hsden_disc 0 (Metric.mem_ball_self hR)
  have hden0_ne : PowerSeries.evalAt (A := ℂ) sden 0 ≠ 0 := by
    rw [PowerSeries.evalAt_at_zero, ← PowerSeries.coeff_zero_eq_constantCoeff, hsden0]
    simpa using hden_k₀
  have hana_quot : AnalyticAt ℂ
      (fun w ↦ PowerSeries.evalAt (A := ℂ) snum w / PowerSeries.evalAt (A := ℂ) sden w) 0 :=
    hana_num.div hana_den hden0_ne
  obtain ⟨gquot, R₁, hR₁, hquot_disc, hquot_eq⟩ := analyticAt_to_powerSeries hana_quot
  let R₂ : ℝ := min R R₁
  have hR₂ : 0 < R₂ := lt_min hR hR₁
  have hdiff_disc : (gquot * sden - snum).OnOpenDisc R₂ :=
    ((hquot_disc.mono (min_le_right _ _)).mul (hsden_disc.mono (min_le_left _ _))).sub
      (hsnum_disc.mono (min_le_left _ _))
  have hden_ev_ne : ∀ᶠ w in 𝓝 (0 : ℂ), PowerSeries.evalAt (A := ℂ) sden w ≠ 0 :=
    hana_den.continuousAt.eventually_ne hden0_ne
  have hdiff_ev : ∀ᶠ w in 𝓝 (0 : ℂ), PowerSeries.evalAt (A := ℂ) (gquot * sden - snum) w = 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hR₂, hden_ev_ne] with w hw hw_ne
    have hw_norm : ‖w‖ < R₂ := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hw_R₁ : w ∈ Metric.ball (0 : ℂ) R₁ :=
      Metric.ball_subset_ball (min_le_right _ _) hw
    have hsub : PowerSeries.evalAt (A := ℂ) (gquot * sden - snum) w =
        PowerSeries.evalAt (A := ℂ) gquot w * PowerSeries.evalAt (A := ℂ) sden w -
          PowerSeries.evalAt (A := ℂ) snum w := by
      rw [sub_eq_add_neg,
        PowerSeries.OnOpenDisc.evalAt_add
          ((hquot_disc.mono (min_le_right _ _)).mul (hsden_disc.mono (min_le_left _ _)))
          (hsnum_disc.mono (min_le_left _ _)).neg hw_norm,
        PowerSeries.OnOpenDisc.evalAt_mul (hquot_disc.mono (min_le_right _ _))
          (hsden_disc.mono (min_le_left _ _)) hw_norm,
        PowerSeries.evalAt_neg, ← sub_eq_add_neg]
    rw [hsub, hquot_eq w hw_R₁, div_mul_cancel₀ _ hw_ne, sub_self]
  have hzero : gquot * sden - snum = 0 :=
    powerSeries_eq_zero_of_eventually_evalAt_zero hR₂ hdiff_disc hdiff_ev
  have hmul : gquot * sden = snum := sub_eq_zero.mp hzero
  refine ⟨gquot, R₁, hR₁, hquot_disc, ?_⟩
  calc gquot * gden = gquot * (PowerSeries.X ^ k₀ * sden) := by rw [hfac_den]
    _ = PowerSeries.X ^ k₀ * (gquot * sden) := by ring
    _ = PowerSeries.X ^ k₀ * snum := by rw [hmul]
    _ = gnum := hfac_num.symm

/-- If two convergent Puiseux series `φnum` and `φden ≠ 0` satisfy `ord φden ≤ ord φnum`
(whenever `φden` vanishes on all exponents `≤ q₀`, so does `φnum` at `q₀`), then there exists a
convergent Puiseux series `φquot` with `φquot * φden = φnum`. -/
theorem exists_convergent_puiseux_quotient {φnum φden : TauCeti.puiseuxField ℂ}
    (hnum : IsConvergentAtZero φnum) (hden : IsConvergentAtZero φden) (hden_ne : φden ≠ 0)
    (hord : ∀ q₀ : ℚ, (∀ q < q₀, puiseuxCoeff φden q = 0) → puiseuxCoeff φden q₀ = 0 →
      puiseuxCoeff φnum q₀ = 0) :
    ∃ φquot : TauCeti.puiseuxField ℂ, IsConvergentAtZero φquot ∧ φquot * φden = φnum := by
  obtain ⟨N, gnum, gden, R, hR, hd_num, hd_den, hEq_num, hEq_den⟩ :=
    isConvergentAtZero_of_common_level hnum hden
  have hgden_ne : gden ≠ 0 := by
    intro h0
    apply hden_ne
    rw [← hEq_den, h0, map_zero, map_zero]
  have hex : ∃ k : ℕ, PowerSeries.coeff k gden ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hgden_ne (PowerSeries.ext fun k ↦ by simpa using hall k)
  classical
  let k₀ : ℕ := Nat.find hex
  have hk₀_ne : PowerSeries.coeff k₀ gden ≠ 0 := Nat.find_spec hex
  have hk₀_lt : ∀ j < k₀, PowerSeries.coeff j gden = 0 := fun j hj ↦ by
    by_contra hne
    exact Nat.find_min hex hj hne
  have hnum_lt : ∀ j < k₀, PowerSeries.coeff j gnum = 0 := by
    intro j hj
    set q₀ : ℚ := ((j : ℤ) : ℚ) / (N : ℕ)
    have hlt_den : ∀ q < q₀, puiseuxCoeff φden q = 0 := by
      intro q hq
      by_cases hneg : q < 0
      · exact puiseuxCoeff_eq_zero_of_lt_zero hden hneg
      · push Not at hneg
        by_cases hdvd : q.den ∣ (N : ℕ)
        · have hq_eq := rat_eq_intCast_div_of_den_dvd_local hdvd
          set k : ℤ := q.num * ((N : ℕ) / q.den : ℤ)
          have hk_nonneg : 0 ≤ k := by
            have h1 : (0 : ℚ) ≤ (k : ℚ) / (N : ℕ) := hq_eq.symm ▸ hneg
            have h2 : (0 : ℚ) ≤ (k : ℚ) :=
              (div_nonneg_iff.mp h1).elim (fun h ↦ h.1)
                (fun h ↦ absurd h.2 (not_le.mpr (Nat.cast_pos.mpr N.pos)))
            exact_mod_cast h2
          lift k to ℕ using hk_nonneg with m hm
          have hm_lt : m < j := by
            have h1 : ((m : ℚ) / (N : ℕ)) < ((j : ℚ) / (N : ℕ)) := by
              simpa [q₀] using (hq_eq.symm ▸ hq)
            have h2 : (m : ℚ) < (j : ℚ) :=
              (div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr N.pos)).mp h1
            exact_mod_cast h2
          rw [← hq_eq, ← hEq_den, puiseuxCoeff_levelEmbedding_intCast_div]
          simpa [HahnSeries.ofPowerSeries_apply_coeff] using hk₀_lt m (hm_lt.trans hj)
        · rw [← hEq_den]
          exact puiseuxCoeff_levelEmbedding_of_not_dvd N _ hdvd
    have hq₀_den : puiseuxCoeff φden q₀ = 0 := by
      rw [← hEq_den, puiseuxCoeff_levelEmbedding_intCast_div]
      simpa [HahnSeries.ofPowerSeries_apply_coeff] using hk₀_lt j hj
    have hq₀_num := hord q₀ hlt_den hq₀_den
    rw [← hEq_num, puiseuxCoeff_levelEmbedding_intCast_div] at hq₀_num
    simpa [HahnSeries.ofPowerSeries_apply_coeff] using hq₀_num
  obtain ⟨gquot, R₁, hR₁, hquot_disc, hmul⟩ :=
    exists_onOpenDisc_quotient hR hd_num hd_den hk₀_ne hk₀_lt hnum_lt
  refine ⟨TauCeti.puiseuxField.levelEmbedding ℂ N (HahnSeries.ofPowerSeries ℤ ℂ gquot), ?_, ?_⟩
  · exact (isConvergentAtZero_iff_onOpenDisc _).mpr ⟨N, gquot, R₁, hR₁, hquot_disc, rfl⟩
  · rw [← hEq_den, ← hEq_num, ← map_mul, ← map_mul, hmul]

/-- Asymptotic boundedness along the positive real ray forces the quotient `φnum / φden` of two
convergent Puiseux series (`φden ≠ 0`) to be convergent at `0`. -/
theorem isConvergentAtZero_quotient_of_bounded_real {φnum φden : TauCeti.puiseuxField ℂ}
    (hnum : IsConvergentAtZero φnum) (hden : IsConvergentAtZero φden) (hden_ne : φden ≠ 0)
    (hbdd : ∃ C M : ℝ, 0 < M ∧ ∀ x : ℝ, M < x →
      ‖evalAtInv φnum (x : ℂ)‖ ≤ C * ‖evalAtInv φden (x : ℂ)‖) :
    IsConvergentAtZero (φnum / φden) := by
  obtain ⟨C, M, hM, hle⟩ := hbdd
  obtain ⟨N, gnum, gden, R, hR, hd_num, hd_den, hEq_num, hEq_den⟩ :=
    isConvergentAtZero_of_common_level hnum hden
  have hgden_ne : gden ≠ 0 := by
    intro h0
    apply hden_ne
    rw [← hEq_den, h0, map_zero, map_zero]
  have hex : ∃ k : ℕ, PowerSeries.coeff k gden ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hgden_ne (PowerSeries.ext fun k ↦ by simpa using hall k)
  classical
  let k₀ : ℕ := Nat.find hex
  have hk₀_ne : PowerSeries.coeff k₀ gden ≠ 0 := Nat.find_spec hex
  have hk₀_lt : ∀ j < k₀, PowerSeries.coeff j gden = 0 := fun j hj ↦ by
    by_contra hne
    exact Nat.find_min hex hj hne
  have hnum_lt : ∀ j < k₀, PowerSeries.coeff j gnum = 0 := by
    by_contra hnot
    push Not at hnot
    let j₀ : ℕ := Nat.find hnot
    have hj₀_spec : j₀ < k₀ ∧ PowerSeries.coeff j₀ gnum ≠ 0 := Nat.find_spec hnot
    have hj₀_lt : ∀ s < j₀, PowerSeries.coeff s gnum = 0 := fun s hs ↦ by
      by_contra hne
      exact Nat.find_min hnot hs ⟨hs.trans hj₀_spec.1, hne⟩
    obtain ⟨snum, hsnum_disc, hsnum0, hfac_num⟩ := powerSeries_shift_of_coeff_zero hd_num hj₀_lt
    obtain ⟨sden, hsden_disc, hsden0, hfac_den⟩ := powerSeries_shift_of_coeff_zero hd_den hk₀_lt
    let t : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ)⁻¹
    have ht_pos : ∀ n, 0 < t n := fun n ↦ inv_pos.mpr (by positivity)
    have ht_tendsto : Tendsto t atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have htC_tendsto : Tendsto (fun n ↦ (t n : ℂ)) atTop (𝓝 (0 : ℂ)) := by
      simpa [Function.comp_def] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp ht_tendsto
    have hsnum_lim : Tendsto (fun n ↦ ‖PowerSeries.evalAt (A := ℂ) snum (t n : ℂ)‖)
        atTop (𝓝 ‖PowerSeries.coeff j₀ gnum‖) := by
      have hval : PowerSeries.evalAt (A := ℂ) snum 0 = PowerSeries.coeff j₀ gnum := by
        rw [PowerSeries.evalAt_at_zero, ← PowerSeries.coeff_zero_eq_constantCoeff, hsnum0]; simp
      rw [← hval]
      have hcont := (evalAt_analyticOnNhd hR hsnum_disc 0 (Metric.mem_ball_self hR)).continuousAt
      exact (hcont.tendsto.comp htC_tendsto).norm
    have hsden_lim : Tendsto (fun n ↦ ‖PowerSeries.evalAt (A := ℂ) sden (t n : ℂ)‖)
        atTop (𝓝 ‖PowerSeries.coeff k₀ gden‖) := by
      have hval : PowerSeries.evalAt (A := ℂ) sden 0 = PowerSeries.coeff k₀ gden := by
        rw [PowerSeries.evalAt_at_zero, ← PowerSeries.coeff_zero_eq_constantCoeff, hsden0]; simp
      rw [← hval]
      have hcont := (evalAt_analyticOnNhd hR hsden_disc 0 (Metric.mem_ball_self hR)).continuousAt
      exact (hcont.tendsto.comp htC_tendsto).norm
    have hrhs_lim : Tendsto
        (fun n ↦ C * (t n ^ (k₀ - j₀) * ‖PowerSeries.evalAt (A := ℂ) sden (t n : ℂ)‖))
        atTop (𝓝 0) := by
      have hpow0 : Tendsto (fun n ↦ t n ^ (k₀ - j₀)) atTop (𝓝 (0 : ℝ)) := by
        simpa [zero_pow (Nat.sub_ne_zero_of_lt hj₀_spec.1)] using ht_tendsto.pow (k₀ - j₀)
      simpa using (hpow0.mul hsden_lim).const_mul C
    have hpow_inv_tendsto : Tendsto (fun n ↦ (t n ^ (N : ℕ))⁻¹) atTop atTop := by
      have hrew : (fun n ↦ (t n ^ (N : ℕ))⁻¹) = fun n ↦ (((n + 1 : ℕ) : ℝ) ^ (N : ℕ)) := by
        ext n; simp [t, inv_pow]
      rw [hrew]
      exact (tendsto_pow_atTop N.ne_zero).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hev : ∀ᶠ n in atTop,
        ‖PowerSeries.evalAt (A := ℂ) snum (t n : ℂ)‖ ≤
          C * (t n ^ (k₀ - j₀) * ‖PowerSeries.evalAt (A := ℂ) sden (t n : ℂ)‖) := by
      filter_upwards [ht_tendsto.eventually (Iio_mem_nhds hR),
        hpow_inv_tendsto.eventually (Filter.eventually_gt_atTop M)] with n hnR hnM
      have htn_norm : ‖(t n : ℂ)‖ < R := by
        rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ht_pos n)]
      have hbound := hle ((t n ^ (N : ℕ))⁻¹) hnM
      rw [evalAtInv_eq_evalAt hnum hEq_num, evalAtInv_eq_evalAt hden hEq_den,
        invRoot_inv_pow_real_local N (ht_pos n), hfac_num, hfac_den,
        PowerSeries.OnOpenDisc.evalAt_mul (PowerSeries.onOpenDisc_X.pow j₀) hsnum_disc htn_norm,
        PowerSeries.OnOpenDisc.evalAt_mul (PowerSeries.onOpenDisc_X.pow k₀) hsden_disc htn_norm,
        evalAt_pow_X_local, evalAt_pow_X_local, norm_mul, norm_mul, norm_pow, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ht_pos n)] at hbound
      have hk_split : t n ^ k₀ = t n ^ j₀ * t n ^ (k₀ - j₀) := by
        rw [← pow_add, Nat.add_sub_of_le hj₀_spec.1.le]
      rw [hk_split] at hbound
      have hpos_j₀ : 0 < t n ^ j₀ := pow_pos (ht_pos n) j₀
      exact le_of_mul_le_mul_left
        (by simpa [mul_assoc, mul_left_comm] using hbound) hpos_j₀
    exact hj₀_spec.2 (norm_le_zero_iff.mp (le_of_tendsto_of_tendsto hsnum_lim hrhs_lim hev))
  obtain ⟨gquot, R₁, hR₁, hquot_disc, hmul⟩ :=
    exists_onOpenDisc_quotient hR hd_num hd_den hk₀_ne hk₀_lt hnum_lt
  have hquot_eq : TauCeti.puiseuxField.levelEmbedding ℂ N (HahnSeries.ofPowerSeries ℤ ℂ gquot) =
      φnum / φden := by
    rw [eq_div_iff hden_ne, ← hEq_den, ← hEq_num, ← map_mul, ← map_mul, hmul]
  rw [← hquot_eq]
  exact (isConvergentAtZero_iff_onOpenDisc _).mpr ⟨N, gquot, R₁, hR₁, hquot_disc, rfl⟩

/-- Asymptotic boundedness on `{z : ℂ | M < ‖z‖}` implies convergence at `0` of the Puiseux
quotient `φnum / φden`. -/
theorem isConvergentAtZero_quotient_of_bounded {φnum φden : TauCeti.puiseuxField ℂ}
    (hnum : IsConvergentAtZero φnum) (hden : IsConvergentAtZero φden) (hden_ne : φden ≠ 0)
    (hbdd : ∃ C M : ℝ, 0 < M ∧ ∀ z : ℂ, M < ‖z‖ →
      ‖evalAtInv φnum z‖ ≤ C * ‖evalAtInv φden z‖) :
    IsConvergentAtZero (φnum / φden) := by
  obtain ⟨C, M, hM, hle⟩ := hbdd
  refine isConvergentAtZero_quotient_of_bounded_real hnum hden hden_ne ⟨C, M, hM, fun x hx ↦ ?_⟩
  have hx_norm : M < ‖(x : ℂ)‖ := by
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hM.trans hx)]
  exact hle (x : ℂ) hx_norm

/-! ### Section 4: Plane-Curve Polynomial Bridge and Finite Puiseux Covering -/

/-- View a bivariate polynomial `f ∈ ℂ[x₁, x₂]` as a univariate polynomial in `x₂` with
coefficients in `ℂ[x₁]`. -/
@[nolint defsWithUnderscore]
noncomputable def mvPolyToPolyX2 (f : MvPolynomial (Fin 2) ℂ) : Polynomial (Polynomial ℂ) :=
  MvPolynomial.aeval
    (![Polynomial.C Polynomial.X, Polynomial.X] : Fin 2 → Polynomial (Polynomial ℂ)) f

theorem mvPolyToPolyX2_def (f : MvPolynomial (Fin 2) ℂ) :
    mvPolyToPolyX2 f =
      MvPolynomial.aeval
        (![Polynomial.C Polynomial.X, Polynomial.X] : Fin 2 → Polynomial (Polynomial ℂ)) f := by
  rw [mvPolyToPolyX2]

/-- Evaluating `mvPolyToPolyX2 f` first at `x₁ = z` and then at `x₂ = y` recovers
`MvPolynomial.eval ![z, y] f`. -/
theorem eval_mvPolyToPolyX2 (f : MvPolynomial (Fin 2) ℂ) (z y : ℂ) :
    ((mvPolyToPolyX2 f).map (Polynomial.evalRingHom z)).eval y = MvPolynomial.eval ![z, y] f := by
  rw [mvPolyToPolyX2_def, Polynomial.eval_map]
  let φ : Polynomial (Polynomial ℂ) →+* ℂ := Polynomial.eval₂RingHom (Polynomial.evalRingHom z) y
  let vals : Fin 2 → Polynomial (Polynomial ℂ) := ![Polynomial.C Polynomial.X, Polynomial.X]
  change φ (MvPolynomial.aeval vals f) = MvPolynomial.eval ![z, y] f
  have hring : ∀ p : MvPolynomial (Fin 2) ℂ,
      φ (MvPolynomial.aeval vals p) = MvPolynomial.eval ![z, y] p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      simp [φ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    | add p q hp hq =>
      simp [map_add, hp, hq]
    | mul_X p i hp =>
      fin_cases i
      · simp [φ, vals, map_mul, hp, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      · simp [φ, vals, map_mul, hp, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  exact hring f

private lemma finset_sum_coeff_poly {R ι : Type*} [Semiring R] (s : Finset ι)
    (p : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, p i).coeff n = ∑ i ∈ s, (p i).coeff n := by
  have h := map_sum (Polynomial.lcoeff R n) p s
  simp only [Polynomial.lcoeff_apply] at h
  exact h

/-- Explicit formula for the `i`-th coefficient of `mvPolyToPolyX2 f` in `ℂ[x₁]`. -/
theorem coeff_mvPolyToPolyX2 (f : MvPolynomial (Fin 2) ℂ) (i : ℕ) :
    (mvPolyToPolyX2 f).coeff i =
      ∑ m ∈ f.support.filter (fun m ↦ m 1 = i),
        Polynomial.C (f.coeff m) * Polynomial.X ^ (m 0) := by
  rw [mvPolyToPolyX2_def]
  conv_lhs => rw [f.as_sum]
  rw [map_sum, finset_sum_coeff_poly, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fin.prod_univ_two]
  have h0 : (![Polynomial.C Polynomial.X, Polynomial.X] : Fin 2 → Polynomial (Polynomial ℂ)) 0 =
      Polynomial.C Polynomial.X := rfl
  have h1 : (![Polynomial.C Polynomial.X, Polynomial.X] : Fin 2 → Polynomial (Polynomial ℂ)) 1 =
      Polynomial.X := rfl
  have halg : (algebraMap ℂ (Polynomial (Polynomial ℂ))) (f.coeff m) =
      Polynomial.C (Polynomial.C (f.coeff m)) := by
    rw [IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) (Polynomial (Polynomial ℂ)),
      Polynomial.algebraMap_eq, Polynomial.algebraMap_eq]
  rw [h0, h1, halg, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
    Polynomial.coeff_C_mul_X_pow]
  by_cases h : m 1 = i
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma support_filter_eq_single_totalDegree {f : MvPolynomial (Fin 2) ℂ}
    (hnoVert : f.coeff (Finsupp.single (1 : Fin 2) f.totalDegree) ≠ 0) :
    f.support.filter (fun m ↦ m 1 = f.totalDegree) =
      {Finsupp.single (1 : Fin 2) f.totalDegree} := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_singleton, MvPolynomial.mem_support_iff]
  constructor
  · rintro ⟨hm_supp, hm1⟩
    have hdeg : m 0 + m 1 ≤ f.totalDegree := by
      have hsum : m.sum (fun _ k ↦ k) = m 0 + m 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
      rw [← hsum]
      exact MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hm_supp)
    have hm0 : m 0 = 0 := by omega
    ext k
    fin_cases k
    · simp [hm0]
    · simp [hm1]
  · rintro rfl
    exact ⟨hnoVert, by simp⟩

/-- If `f.coeff (Finsupp.single 1 f.totalDegree) ≠ 0`, then `mvPolyToPolyX2 f` has degree
`f.totalDegree`. -/
theorem natDegree_mvPolyToPolyX2 {f : MvPolynomial (Fin 2) ℂ}
    (hnoVert : f.coeff (Finsupp.single (1 : Fin 2) f.totalDegree) ≠ 0) :
    (mvPolyToPolyX2 f).natDegree = f.totalDegree := by
  set d := f.totalDegree
  have hgt : ∀ i, d < i → (mvPolyToPolyX2 f).coeff i = 0 := by
    intro i hi
    rw [coeff_mvPolyToPolyX2]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.mem_filter] at hm
    have hdeg : m 0 + m 1 ≤ d := by
      have hsum : m.sum (fun _ k ↦ k) = m 0 + m 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
      rw [← hsum]
      exact MvPolynomial.le_totalDegree hm.1
    omega
  have htop : (mvPolyToPolyX2 f).coeff d =
      Polynomial.C (f.coeff (Finsupp.single (1 : Fin 2) d)) := by
    rw [coeff_mvPolyToPolyX2, support_filter_eq_single_totalDegree hnoVert, Finset.sum_singleton]
    simp [d]
  apply le_antisymm
  · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ hgt i hi
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [htop]
    exact Polynomial.C_ne_zero.mpr hnoVert

/-- If `f.coeff (Finsupp.single 1 f.totalDegree) ≠ 0`, the leading coefficient of
`mvPolyToPolyX2 f` is the constant polynomial `C (f.coeff (Finsupp.single 1 f.totalDegree))`. -/
theorem leadingCoeff_mvPolyToPolyX2 {f : MvPolynomial (Fin 2) ℂ}
    (hnoVert : f.coeff (Finsupp.single (1 : Fin 2) f.totalDegree) ≠ 0) :
    (mvPolyToPolyX2 f).leadingCoeff =
      Polynomial.C (f.coeff (Finsupp.single (1 : Fin 2) f.totalDegree)) := by
  rw [Polynomial.leadingCoeff, natDegree_mvPolyToPolyX2 hnoVert, coeff_mvPolyToPolyX2,
    support_filter_eq_single_totalDegree hnoVert, Finset.sum_singleton]
  simp

private noncomputable def wCoeff (f : MvPolynomial (Fin 2) ℂ) (d i : ℕ) (w : ℂ) : ℂ :=
  ∑ m ∈ f.support.filter (fun m ↦ m 1 = i), f.coeff m * w ^ (d - m 0 - m 1)

private noncomputable def wPoly (f : MvPolynomial (Fin 2) ℂ) (d : ℕ) (w : ℂ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range (d + 1), Polynomial.C (wCoeff f d i w) * Polynomial.X ^ i

private lemma coeff_wPoly (f : MvPolynomial (Fin 2) ℂ) (d i : ℕ) (w : ℂ) :
    (wPoly f d w).coeff i = if i ≤ d then wCoeff f d i w else 0 := by
  rw [wPoly, finset_sum_coeff_poly]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

private lemma wPoly_eq_scaleRoots {f : MvPolynomial (Fin 2) ℂ}
    (hnoVert : f.coeff (Finsupp.single (1 : Fin 2) f.totalDegree) ≠ 0) {w : ℂ} (hw : w ≠ 0) :
    wPoly f f.totalDegree w =
      ((mvPolyToPolyX2 f).map (Polynomial.evalRingHom w⁻¹)).scaleRoots w := by
  set d := f.totalDegree
  have hlc_eval : (Polynomial.evalRingHom w⁻¹) (mvPolyToPolyX2 f).leadingCoeff ≠ 0 := by
    rw [leadingCoeff_mvPolyToPolyX2 hnoVert]
    simpa using hnoVert
  have hdeg_map : ((mvPolyToPolyX2 f).map (Polynomial.evalRingHom w⁻¹)).natDegree = d := by
    rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hlc_eval,
      natDegree_mvPolyToPolyX2 hnoVert]
  ext i
  rw [coeff_wPoly, Polynomial.coeff_scaleRoots, hdeg_map, Polynomial.coeff_map,
    coeff_mvPolyToPolyX2, map_sum]
  simp only [Polynomial.coe_evalRingHom]
  split_ifs with hi
  · rw [wCoeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_filter] at hm
    have hdeg_m : m 0 + m 1 ≤ d := by
      have hsum : m.sum (fun _ k ↦ k) = m 0 + m 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
      rw [← hsum]
      exact MvPolynomial.le_totalDegree hm.1
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [mul_assoc]
    congr 1
    have hexp : d - i = (d - m 0 - m 1) + m 0 := by omega
    rw [hexp, pow_add, inv_pow]
    field_simp [pow_ne_zero _ hw]
  · push Not at hi
    have hempty : f.support.filter (fun m ↦ m 1 = i) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro m hm
      have hdeg_m : m 0 + m 1 ≤ d := by
        have hsum : m.sum (fun _ k ↦ k) = m 0 + m 1 := by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
        rw [← hsum]
        exact MvPolynomial.le_totalDegree hm
      omega
    simp [hempty]

/-- **Finite Puiseux Covering for Plane Curves**: if `f ∈ ℂ[x₁, x₂]` has positive total degree
`d = f.totalDegree`, does not pass through `(0 : 1 : 0)` at infinity, and has nonzero discriminant
in `x₂`, then there exist `M > 0` and `d` pairwise distinct plane infinity branches covering all
points `(x₀, x₁) ∈ V(f)` with `‖x₀‖ > M`. -/
theorem exists_puiseux_branches_plane_of_no_vertical_inf {f : MvPolynomial (Fin 2) ℂ}
    (hd : 0 < f.totalDegree)
    (hnoVert : f.coeff (Finsupp.single (1 : Fin 2) f.totalDegree) ≠ 0)
    (hdiscr : (mvPolyToPolyX2 f).discr ≠ 0) :
    ∃ (M : ℝ) (Bs : Fin f.totalDegree → PlaneInfinityBranch),
      0 < M ∧
      (∀ i, IsPlaneInfinityBranchOf f (Bs i)) ∧
      (∀ z : ℂ, M < ‖z‖ →
        Pairwise (fun i j ↦ branchEval (Bs i).φ₂ z ≠ branchEval (Bs j).φ₂ z)) ∧
      (∀ x : Fin 2 → ℂ, M < ‖x 0‖ → x ∈ planeCurveLocus f →
        ∃ i : Fin f.totalDegree, x 1 = branchEval (Bs i).φ₂ (x 0)) := by
  set d := f.totalDegree
  set c : ℂ := f.coeff (Finsupp.single (1 : Fin 2) d)
  let Dpoly : Polynomial ℂ := (mvPolyToPolyX2 f).discr
  let B : ℝ := (∑ r ∈ Dpoly.roots.toFinset, ‖r‖) + 1
  have hB_pos : 0 < B := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) one_pos
  let R : ℝ := B⁻¹
  have hR_pos : 0 < R := inv_pos.mpr hB_pos
  let R' : ℝ := min (R / 2) (1 / 2)
  have hR'_pos : 0 < R' := lt_min (half_pos hR_pos) (by norm_num)
  have hR'_le_1 : R' ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let n : ℕ := d.factorial
  have hn_pos : 0 < n := Nat.factorial_pos d
  have hn_ne : n ≠ 0 := Nat.factorial_ne_zero d
  have hR'_pow : R' ^ n ≤ R := by
    calc R' ^ n ≤ R' ^ 1 := pow_le_pow_of_le_one hR'_pos.le hR'_le_1 hn_pos
      _ = R' := pow_one R'
      _ ≤ R / 2 := min_le_left _ _
      _ ≤ R := half_le_self hR_pos.le
  let U : Set ℂ := Metric.ball (0 : ℂ) 1
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hU_sc : SimplyConnectedSpace U :=
    ((convex_ball (0 : ℂ) 1).isSimplyConnected
      ⟨0, Metric.mem_ball_self one_pos⟩).simplyConnectedSpace
  let F : ℂ × ℂ → Polynomial ℂ := fun b ↦ wPoly f d b.2
  have hF_ana : ∀ i ≤ d,
      AnalyticOnNhd ℂ (fun b : ℂ × ℂ ↦ (F b).coeff i) (U ×ˢ Metric.ball 0 R) := by
    intro i hi
    have hfun : (fun b : ℂ × ℂ ↦ (F b).coeff i) = fun b : ℂ × ℂ ↦ wCoeff f d i b.2 := by
      ext b; simp [F, coeff_wPoly, hi]
    rw [hfun]
    refine Finset.analyticOnNhd_fun_sum _ fun m _ ↦ ?_
    exact analyticOnNhd_const.mul (AnalyticOnNhd.pow (fun _ _ ↦ analyticAt_snd) _)
  have hF_lc : ∀ b ∈ U ×ˢ (Metric.ball (0 : ℂ) R \ {0}), (F b).coeff d = b.2 ^ 0 * c := by
    intro b _
    rw [pow_zero, one_mul]
    simp only [F, coeff_wPoly, le_refl, ↓reduceIte, wCoeff]
    rw [support_filter_eq_single_totalDegree hnoVert, Finset.sum_singleton]
    simp [c, d]
  have hF_deg : ∀ b ∈ U ×ˢ (Metric.ball (0 : ℂ) R \ {0}), (F b).natDegree = d := by
    intro b hb
    have hw_ne : b.2 ≠ 0 := hb.2.2
    have hlc_eval : (Polynomial.evalRingHom b.2⁻¹) (mvPolyToPolyX2 f).leadingCoeff ≠ 0 := by
      rw [leadingCoeff_mvPolyToPolyX2 hnoVert]; simpa using hnoVert
    change (wPoly f d b.2).natDegree = d
    rw [wPoly_eq_scaleRoots hnoVert hw_ne, Polynomial.natDegree_scaleRoots,
      Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hlc_eval,
      natDegree_mvPolyToPolyX2 hnoVert]
  have hF_discr : ∀ b ∈ U ×ˢ (Metric.ball (0 : ℂ) R \ {0}), (F b).discr ≠ 0 := by
    intro b hb
    have hw_ne : b.2 ≠ 0 := hb.2.2
    have hw_lt : ‖b.2‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hb.2.1
    have hlc_eval : (Polynomial.evalRingHom b.2⁻¹) (mvPolyToPolyX2 f).leadingCoeff ≠ 0 := by
      rw [leadingCoeff_mvPolyToPolyX2 hnoVert]; simpa using hnoVert
    have hdeg_map : ((mvPolyToPolyX2 f).map (Polynomial.evalRingHom b.2⁻¹)).natDegree =
        (mvPolyToPolyX2 f).natDegree :=
      Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hlc_eval
    have hD_ne : Dpoly.eval b.2⁻¹ ≠ 0 := by
      intro heval0
      have hmem : b.2⁻¹ ∈ Dpoly.roots.toFinset :=
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hdiscr).mpr heval0)
      have hle_sum : ‖b.2⁻¹‖ ≤ ∑ r ∈ Dpoly.roots.toFinset, ‖r‖ :=
        Finset.single_le_sum (f := fun r ↦ ‖r‖) (fun _ _ ↦ norm_nonneg _) hmem
      have hgt_B : B < ‖b.2⁻¹‖ := by
        rw [norm_inv]
        have := inv_strictAnti₀ (norm_pos_iff.mpr hw_ne) hw_lt
        simpa [R] using this
      linarith
    change (wPoly f d b.2).discr ≠ 0
    rw [wPoly_eq_scaleRoots hnoVert hw_ne, Polynomial.discr_scaleRoots,
      Polynomial.discr_map_of_natDegree_eq _ hdeg_map]
    exact mul_ne_zero (pow_ne_zero _ hw_ne) hD_ne
  obtain ⟨r, g, -, hg, hr⟩ :=
    TauCeti.Polynomial.exists_analyticOnNhd_nonmonic_powerSubstitution (E := ℂ) (U := U)
      (F := F) (u := fun _ ↦ c) (d := d) (n := n) (a := 0) (R := R) (R' := R')
      hU_open hn_ne hR'_pow dvd_rfl hF_ana hF_deg hF_discr analyticOnNhd_const
      (fun _ _ ↦ hnoVert) hF_lc
  have hg_slice : ∀ i : Fin d, AnalyticAt ℂ (fun w : ℂ ↦ g i (0, w)) 0 := fun i ↦ by
    have h0mem : ((0 : ℂ), (0 : ℂ)) ∈ U ×ˢ Metric.ball (0 : ℂ) R' :=
      ⟨Metric.mem_ball_self one_pos, Metric.mem_ball_self hR'_pos⟩
    have hpair : AnalyticAt ℂ (fun w : ℂ ↦ ((0 : ℂ), w)) 0 :=
      analyticAt_const.prod analyticAt_id
    exact ((hg i).1 _ h0mem).comp hpair
  choose s rs hrs_pos hs_disc hs_eq using fun i ↦ analyticAt_to_powerSeries (hg_slice i)
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let r₀ : ℝ := min R' (Finset.univ.inf' Finset.univ_nonempty rs)
  have hr₀_pos : 0 < r₀ :=
    lt_min hR'_pos ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hrs_pos i)
  have hr₀_le_R' : r₀ ≤ R' := min_le_left _ _
  have hr₀_le_rs : ∀ i : Fin d, r₀ ≤ rs i := fun i ↦
    (min_le_right _ _).trans (Finset.inf'_le rs (Finset.mem_univ i))
  let N : ℕ+ := ⟨n, hn_pos⟩
  let Bs : Fin d → PlaneInfinityBranch := fun i ↦
    { φ₂ := TauCeti.puiseuxField.levelEmbedding ℂ N (HahnSeries.ofPowerSeries ℤ ℂ (s i))
      hconv₂ := (isConvergentAtZero_iff_onOpenDisc _).mpr
        ⟨N, s i, rs i, hrs_pos i, hs_disc i, rfl⟩ }
  let M : ℝ := r₀⁻¹ ^ (N : ℕ)
  have hM_pos : 0 < M := pow_pos (inv_pos.mpr hr₀_pos) (N : ℕ)
  have hmem_punct : ∀ {z : ℂ}, M < ‖z‖ →
      ((0 : ℂ), invRoot N z) ∈ U ×ˢ (Metric.ball (0 : ℂ) R' \ {0}) := by
    intro z hz
    have hw_lt : ‖invRoot N z‖ < r₀ := norm_invRoot_lt_of_gt_local N hr₀_pos hz
    exact ⟨Metric.mem_ball_self one_pos,
      ⟨by rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hw_lt hr₀_le_R',
        Set.mem_compl_singleton_iff.mpr (invRoot_ne_zero N z)⟩⟩
  have hbranch_eq : ∀ {z : ℂ}, M < ‖z‖ → ∀ i : Fin d,
      branchEval (Bs i).φ₂ z = z * r i (0, invRoot N z) := by
    intro z hz i
    have hw_lt : ‖invRoot N z‖ < r₀ := norm_invRoot_lt_of_gt_local N hr₀_pos hz
    have hw_rs : invRoot N z ∈ Metric.ball (0 : ℂ) (rs i) := by
      rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hw_lt (hr₀_le_rs i)
    rw [branchEval_def, evalAtInv_eq_evalAt (Bs i).hconv₂ rfl, hs_eq i _ hw_rs]
    have hgr := (hg i).2 (hmem_punct hz)
    simpa [mul_zero, pow_zero, one_mul] using congrArg (z * ·) hgr
  have hF_eval : ∀ {z : ℂ} (hz : M < ‖z‖) (y : ℂ),
      (F (0, (invRoot N z) ^ n)).eval (z⁻¹ * y) =
        (z⁻¹) ^ d * MvPolynomial.eval ![z, y] f := by
    intro z hz y
    have hz_ne : z ≠ 0 := norm_pos_iff.mp (hM_pos.trans hz)
    have hpow : (invRoot N z) ^ n = z⁻¹ := invRoot_pow N hz_ne
    have hlc_eval : (Polynomial.evalRingHom z) (mvPolyToPolyX2 f).leadingCoeff ≠ 0 := by
      rw [leadingCoeff_mvPolyToPolyX2 hnoVert]; simpa using hnoVert
    have hdeg_map : ((mvPolyToPolyX2 f).map (Polynomial.evalRingHom z)).natDegree = d := by
      rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hlc_eval,
        natDegree_mvPolyToPolyX2 hnoVert]
    change (wPoly f d ((invRoot N z) ^ n)).eval (z⁻¹ * y) = _
    rw [hpow, wPoly_eq_scaleRoots hnoVert (inv_ne_zero hz_ne), inv_inv,
      Polynomial.scaleRoots_eval_mul, hdeg_map, eval_mvPolyToPolyX2]
  refine ⟨M, Bs, hM_pos, ?_, ?_, ?_⟩
  · intro i
    rw [isPlaneInfinityBranchOf_iff]
    refine ⟨M, hM_pos, fun z hz ↦ ?_⟩
    rw [mem_planeCurveLocus, planeBranchCoords_def]
    have hz_ne : z ≠ 0 := norm_pos_iff.mp (hM_pos.trans hz)
    have hfac := (hr _ (hmem_punct hz)).2
    have hroot : (F (0, (invRoot N z) ^ n)).eval (r i (0, invRoot N z)) = 0 := by
      rw [hfac, Polynomial.eval_mul, Polynomial.eval_prod]
      have hprod0 : ∏ j : Fin d, (Polynomial.X - Polynomial.C (r j (0, invRoot N z))).eval
          (r i (0, invRoot N z)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      rw [hprod0, mul_zero]
    have hy_eq : z⁻¹ * branchEval (Bs i).φ₂ z = r i (0, invRoot N z) := by
      rw [hbranch_eq hz i, inv_mul_cancel_left₀ hz_ne]
    rw [← hy_eq, hF_eval hz] at hroot
    exact (mul_eq_zero.mp hroot).resolve_left (pow_ne_zero d (inv_ne_zero hz_ne))
  · intro z hz i j hij
    have hz_ne : z ≠ 0 := norm_pos_iff.mp (hM_pos.trans hz)
    rw [hbranch_eq hz i, hbranch_eq hz j]
    intro heq
    exact hij ((hr _ (hmem_punct hz)).1 (mul_left_cancel₀ hz_ne heq))
  · intro x hx0 hx_mem
    have hz_ne : x 0 ≠ 0 := norm_pos_iff.mp (hM_pos.trans hx0)
    have hx_vec : ![x 0, x 1] = x := by
      ext k; fin_cases k <;> rfl
    have heval0 : MvPolynomial.eval ![x 0, x 1] f = 0 := by
      rw [hx_vec]; exact mem_planeCurveLocus.mp hx_mem
    have hF0 : (F (0, (invRoot N (x 0)) ^ n)).eval ((x 0)⁻¹ * x 1) = 0 := by
      rw [hF_eval hx0 (x 1), heval0, mul_zero]
    have hfac := (hr _ (hmem_punct hx0)).2
    rw [hfac, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] at hF0
    have hcoeff_ne : (F (0, (invRoot N (x 0)) ^ n)).coeff d ≠ 0 := by
      have hpow : (invRoot N (x 0)) ^ n = (x 0)⁻¹ := invRoot_pow N hz_ne
      have hmem_z : ((0 : ℂ), (x 0)⁻¹) ∈ U ×ˢ (Metric.ball (0 : ℂ) R \ {0}) := by
        refine ⟨Metric.mem_ball_self one_pos, ?_,
          Set.mem_compl_singleton_iff.mpr (inv_ne_zero hz_ne)⟩
        have hw_lt : ‖invRoot N (x 0)‖ < r₀ := norm_invRoot_lt_of_gt_local N hr₀_pos hx0
        rw [Metric.mem_ball, dist_zero_right, ← hpow, norm_pow]
        calc ‖invRoot N (x 0)‖ ^ n < r₀ ^ n := pow_lt_pow_left₀ hw_lt (norm_nonneg _) hn_ne
          _ ≤ R' ^ n := pow_le_pow_left₀ hr₀_pos.le hr₀_le_R' n
          _ ≤ R := hR'_pow
      have hlc := hF_lc _ hmem_z
      rw [hpow, hlc, pow_zero, one_mul]
      exact hnoVert
    have hprod0 : ∏ i : Fin d,
        (Polynomial.X - Polynomial.C (r i (0, invRoot N (x 0)))).eval ((x 0)⁻¹ * x 1) = 0 :=
      (mul_eq_zero.mp hF0).resolve_left hcoeff_ne
    obtain ⟨i, -, hi0⟩ := Finset.prod_eq_zero_iff.mp hprod0
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi0
    refine ⟨i, ?_⟩
    rw [hbranch_eq hx0 i, ← hi0, mul_inv_cancel_left₀ hz_ne]

/-! ### Section 5: Lifting Plane Branches and Finite Puiseux Covering for Space Curves -/

private noncomputable def planeHomogSeries (N : ℕ+) (D : ℕ) (g₂ : PowerSeries ℂ)
    (h : MvPolynomial (Fin 2) ℂ) : PowerSeries ℂ :=
  ∑ m ∈ h.support,
    PowerSeries.C (h.coeff m) *
      PowerSeries.X ^ ((N : ℕ) * (D - (m 0 + m 1))) * g₂ ^ (m 1)

private lemma planeHomogSeries_onOpenDisc (N : ℕ+) (D : ℕ) {g₂ : PowerSeries ℂ} {R : ℝ}
    (hg₂ : g₂.OnOpenDisc R) (h : MvPolynomial (Fin 2) ℂ) :
    (planeHomogSeries N D g₂ h).OnOpenDisc R := by
  rw [planeHomogSeries]
  refine PowerSeries.OnOpenDisc.sum fun m _ ↦ ?_
  exact ((PowerSeries.onOpenDisc_C _).mul (PowerSeries.onOpenDisc_X.pow _)).mul (hg₂.pow _)

private lemma evalAt_planeHomogSeries (N : ℕ+) {D : ℕ} {g₂ : PowerSeries ℂ} {R : ℝ}
    (hg₂ : g₂.OnOpenDisc R) {h : MvPolynomial (Fin 2) ℂ} (hD : h.totalDegree ≤ D)
    {z : ℂ} (hz : z ≠ 0) (hw : ‖invRoot N z‖ < R) :
    PowerSeries.evalAt (A := ℂ) (planeHomogSeries N D g₂ h) (invRoot N z) =
      (z⁻¹) ^ D * MvPolynomial.eval ![z, z * PowerSeries.evalAt (A := ℂ) g₂ (invRoot N z)] h := by
  let t : ℂ := invRoot N z
  have ht_pow : t ^ (N : ℕ) = z⁻¹ := invRoot_pow N hz
  rw [planeHomogSeries,
    PowerSeries.OnOpenDisc.evalAt_sum _ (fun m _ ↦
      ((PowerSeries.onOpenDisc_C _).mul (PowerSeries.onOpenDisc_X.pow _)).mul (hg₂.pow _)) hw,
    MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hdeg_m : m 0 + m 1 ≤ D := by
    have hsum : m.sum (fun _ k ↦ k) = m 0 + m 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    rw [← hsum]
    exact (MvPolynomial.le_totalDegree hm).trans hD
  rw [PowerSeries.OnOpenDisc.evalAt_mul
      ((PowerSeries.onOpenDisc_C _).mul (PowerSeries.onOpenDisc_X.pow _)) (hg₂.pow _) hw,
    PowerSeries.OnOpenDisc.evalAt_mul (PowerSeries.onOpenDisc_C _)
      (PowerSeries.onOpenDisc_X.pow _) hw,
    PowerSeries.evalAt_C, evalAt_pow_X_local, evalAt_pow_of_onOpenDisc hg₂ hw]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  have hprod : (∏ i : Fin 2,
      (![z, z * PowerSeries.evalAt (A := ℂ) g₂ t] i) ^ (m i)) =
      z ^ (m 0 + m 1) * PowerSeries.evalAt (A := ℂ) g₂ t ^ (m 1) := by
    rw [Fin.prod_univ_two]
    have h0 : (![z, z * PowerSeries.evalAt (A := ℂ) g₂ t] : Fin 2 → ℂ) 0 = z := rfl
    have h1 : (![z, z * PowerSeries.evalAt (A := ℂ) g₂ t] : Fin 2 → ℂ) 1 =
        z * PowerSeries.evalAt (A := ℂ) g₂ t := rfl
    rw [h0, h1, mul_pow, pow_add]
    ring
  rw [hprod, pow_mul, ht_pow]
  have hpow_eq : (z⁻¹) ^ D * z ^ (m 0 + m 1) = (z⁻¹) ^ (D - (m 0 + m 1)) := by
    have hsplit : D = (D - (m 0 + m 1)) + (m 0 + m 1) := (Nat.sub_add_cancel hdeg_m).symm
    conv_lhs => rw [hsplit, pow_add]
    rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hz, one_pow, mul_one]
  calc h.coeff m * (z⁻¹) ^ (D - (m 0 + m 1)) * PowerSeries.evalAt g₂ t ^ m 1
      = h.coeff m * ((z⁻¹) ^ D * z ^ (m 0 + m 1)) * PowerSeries.evalAt g₂ t ^ m 1 := by
        rw [hpow_eq]
    _ = (z⁻¹) ^ D * (h.coeff m * (z ^ (m 0 + m 1) * PowerSeries.evalAt g₂ t ^ m 1)) := by ring

/-- Lifting a plane infinity branch `Bp` of `V(fp)` to a spatial infinity branch of `V(I)` via a
valid `x₃`-projection `IsValidX3Projection I fp h₁ h₂` under `HasAllInfinityPointsStandard I`,
also yielding the eventual rational lift identity
`branchEval φ₃ z = eval (planeBranchCoords Bp z) h₁ / eval (planeBranchCoords Bp z) h₂`. -/
theorem planeBranch_lift_to_space_with_eval
    {I : Ideal (MvPolynomial (Fin 3) ℂ)} {fp h₁ h₂ : MvPolynomial (Fin 2) ℂ}
    (hproj : IsValidX3Projection I fp h₁ h₂)
    (hstd : HasAllInfinityPointsStandard I)
    {Bp : PlaneInfinityBranch}
    (hBp : IsPlaneInfinityBranchOf fp Bp)
    (hden : ∀ᶠ z in cobounded ℂ, MvPolynomial.eval (planeBranchCoords Bp z) h₂ ≠ 0) :
    ∃ (φ₃ : TauCeti.puiseuxField ℂ) (h₃ : IsConvergentAtZero φ₃),
      IsSpaceInfinityBranchOf I ⟨Bp.φ₂, φ₃, Bp.hconv₂, h₃⟩ ∧
      ∀ᶠ z in cobounded ℂ,
        branchEval φ₃ z =
          MvPolynomial.eval (planeBranchCoords Bp z) h₁ /
            MvPolynomial.eval (planeBranchCoords Bp z) h₂ := by
  obtain ⟨-, hproj_lift⟩ := (isValidX3Projection_iff I fp h₁ h₂).mp hproj
  obtain ⟨N, g₂, R, hR, hg₂, hEq₂⟩ := (isConvergentAtZero_iff_onOpenDisc Bp.φ₂).mp Bp.hconv₂
  let D : ℕ := max h₁.totalDegree (h₂.totalDegree + 1)
  have hD₁ : h₁.totalDegree ≤ D := le_max_left _ _
  have hD₂ : h₂.totalDegree ≤ D - 1 := by
    have : h₂.totalDegree + 1 ≤ D := le_max_right _ _
    omega
  have hD_pos : 1 ≤ D := (Nat.succ_le_succ (Nat.zero_le _)).trans (le_max_right _ _)
  let G₁ : PowerSeries ℂ := planeHomogSeries N D g₂ h₁
  let G₂ : PowerSeries ℂ := planeHomogSeries N (D - 1) g₂ h₂
  have hG₁_disc : G₁.OnOpenDisc R := planeHomogSeries_onOpenDisc N D hg₂ h₁
  have hG₂_disc : G₂.OnOpenDisc R := planeHomogSeries_onOpenDisc N (D - 1) hg₂ h₂
  have hG₁_eval : ∀ {z : ℂ}, z ≠ 0 → ‖invRoot N z‖ < R →
      PowerSeries.evalAt (A := ℂ) G₁ (invRoot N z) =
        (z⁻¹) ^ D * MvPolynomial.eval (planeBranchCoords Bp z) h₁ := by
    intro z hz hw
    have hcoords : ![z, z * PowerSeries.evalAt (A := ℂ) g₂ (invRoot N z)] =
        planeBranchCoords Bp z := by
      rw [planeBranchCoords_def, branchEval_def, evalAtInv_eq_evalAt Bp.hconv₂ hEq₂ z]
    rw [← hcoords]
    exact evalAt_planeHomogSeries N hg₂ hD₁ hz hw
  have hG₂_eval : ∀ {z : ℂ}, z ≠ 0 → ‖invRoot N z‖ < R →
      PowerSeries.evalAt (A := ℂ) G₂ (invRoot N z) =
        (z⁻¹) ^ D * (z * MvPolynomial.eval (planeBranchCoords Bp z) h₂) := by
    intro z hz hw
    have hcoords : ![z, z * PowerSeries.evalAt (A := ℂ) g₂ (invRoot N z)] =
        planeBranchCoords Bp z := by
      rw [planeBranchCoords_def, branchEval_def, evalAtInv_eq_evalAt Bp.hconv₂ hEq₂ z]
    have h1 := evalAt_planeHomogSeries N hg₂ hD₂ hz hw
    rw [hcoords] at h1
    change PowerSeries.evalAt (A := ℂ) (planeHomogSeries N (D - 1) g₂ h₂) (invRoot N z) = _
    rw [h1]
    have hpow_split : (z⁻¹) ^ D * z = (z⁻¹) ^ (D - 1) := by
      conv_lhs => rw [show D = (D - 1) + 1 by omega, pow_succ]
      rw [mul_assoc, inv_mul_cancel₀ hz, mul_one]
    rw [← mul_assoc, hpow_split]
  have hG₂_ne : G₂ ≠ 0 := by
    intro h0
    have hev_z : ∀ᶠ z : ℂ in cobounded ℂ,
        z ≠ 0 ∧ ‖invRoot N z‖ < R ∧ MvPolynomial.eval (planeBranchCoords Bp z) h₂ ≠ 0 := by
      have hz_ne : ∀ᶠ z : ℂ in cobounded ℂ, z ≠ 0 := by
        filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with z hz
        exact norm_pos_iff.mp (lt_of_lt_of_le one_pos hz)
      have hw_lt : ∀ᶠ z : ℂ in cobounded ℂ, ‖invRoot N z‖ < R := by
        filter_upwards [eventually_cobounded_le_norm (E := ℂ) (R⁻¹ ^ (N : ℕ) + 1)] with z hz
        exact norm_invRoot_lt_of_gt_local N hR (lt_of_lt_of_le (lt_add_one _) hz)
      filter_upwards [hz_ne, hw_lt, hden] with z h1 h2 h3
      exact ⟨h1, h2, h3⟩
    obtain ⟨z, hz_ne, hw_lt, hh₂_ne⟩ := hev_z.exists
    have hev := hG₂_eval hz_ne hw_lt
    rw [h0, PowerSeries.evalAt_zero] at hev
    exact mul_ne_zero (pow_ne_zero D (inv_ne_zero hz_ne)) (mul_ne_zero hz_ne hh₂_ne) hev.symm
  have hex : ∃ k : ℕ, PowerSeries.coeff k G₂ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hG₂_ne (PowerSeries.ext fun k ↦ by simpa using hall k)
  classical
  let k₀ : ℕ := Nat.find hex
  have hk₀_ne : PowerSeries.coeff k₀ G₂ ≠ 0 := Nat.find_spec hex
  have hk₀_lt : ∀ j < k₀, PowerSeries.coeff j G₂ = 0 := fun j hj ↦ by
    by_contra hne
    exact Nat.find_min hex hj hne
  have hG₁_lt : ∀ j < k₀, PowerSeries.coeff j G₁ = 0 := by
    by_contra hnot
    push Not at hnot
    let j₀ : ℕ := Nat.find hnot
    have hj₀_spec : j₀ < k₀ ∧ PowerSeries.coeff j₀ G₁ ≠ 0 := Nat.find_spec hnot
    have hj₀_lt : ∀ s < j₀, PowerSeries.coeff s G₁ = 0 := fun s hs ↦ by
      by_contra hne
      exact Nat.find_min hnot hs ⟨hs.trans hj₀_spec.1, hne⟩
    obtain ⟨s₁, hs₁_disc, hs₁0, hfac₁⟩ := powerSeries_shift_of_coeff_zero hG₁_disc hj₀_lt
    obtain ⟨s₂, hs₂_disc, hs₂0, hfac₂⟩ := powerSeries_shift_of_coeff_zero hG₂_disc hk₀_lt
    let t : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ)⁻¹
    let z : ℕ → ℂ := fun n ↦ (((t n ^ (N : ℕ))⁻¹ : ℝ) : ℂ)
    have ht_pos : ∀ n, 0 < t n := fun n ↦ inv_pos.mpr (by positivity)
    have hz_ne : ∀ n, z n ≠ 0 := fun n ↦
      Complex.ofReal_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ (ht_pos n).ne'))
    have ht_lim : Tendsto t atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have htC_lim : Tendsto (fun n ↦ (t n : ℂ)) atTop (𝓝 (0 : ℂ)) := by
      simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp ht_lim
    have hz_norm_lim : Tendsto (fun n ↦ ‖z n‖) atTop atTop := by
      have hrew : (fun n ↦ ‖z n‖) = fun n ↦ (((n + 1 : ℕ) : ℝ) ^ (N : ℕ)) := by
        ext n
        simp only [z, t, Complex.norm_real, Real.norm_eq_abs, inv_pow, inv_inv]
        exact abs_of_nonneg (by positivity)
      rw [hrew]
      exact (tendsto_pow_atTop N.ne_zero).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hz_cob : Tendsto z atTop (cobounded ℂ) := tendsto_norm_atTop_iff_cobounded.mp hz_norm_lim
    have hs₁_lim : Tendsto (fun n ↦ PowerSeries.evalAt (A := ℂ) s₁ (t n : ℂ))
        atTop (𝓝 (PowerSeries.coeff j₀ G₁)) := by
      have hval : PowerSeries.evalAt (A := ℂ) s₁ 0 = PowerSeries.coeff j₀ G₁ := by
        rw [PowerSeries.evalAt_at_zero, ← PowerSeries.coeff_zero_eq_constantCoeff, hs₁0]; simp
      rw [← hval]
      have hcont := (evalAt_analyticOnNhd hR hs₁_disc 0 (Metric.mem_ball_self hR)).continuousAt
      exact hcont.tendsto.comp htC_lim
    have hs₂_lim : Tendsto (fun n ↦ PowerSeries.evalAt (A := ℂ) s₂ (t n : ℂ))
        atTop (𝓝 (PowerSeries.coeff k₀ G₂)) := by
      have hval : PowerSeries.evalAt (A := ℂ) s₂ 0 = PowerSeries.coeff k₀ G₂ := by
        rw [PowerSeries.evalAt_at_zero, ← PowerSeries.coeff_zero_eq_constantCoeff, hs₂0]; simp
      rw [← hval]
      have hcont := (evalAt_analyticOnNhd hR hs₂_disc 0 (Metric.mem_ball_self hR)).continuousAt
      exact hcont.tendsto.comp htC_lim
    let y₃ : ℕ → ℂ := fun n ↦
      MvPolynomial.eval (planeBranchCoords Bp (z n)) h₁ /
        MvPolynomial.eval (planeBranchCoords Bp (z n)) h₂
    have hratio_lim : Tendsto (fun n ↦ z n / y₃ n) atTop (𝓝 (0 : ℂ)) := by
      have hpow0 : Tendsto (fun n ↦ (t n : ℂ) ^ (k₀ - j₀)) atTop (𝓝 (0 : ℂ)) := by
        simpa [zero_pow (Nat.sub_ne_zero_of_lt hj₀_spec.1)] using htC_lim.pow (k₀ - j₀)
      have hdiv_lim : Tendsto
          (fun n ↦ (t n : ℂ) ^ (k₀ - j₀) *
            (PowerSeries.evalAt (A := ℂ) s₂ (t n : ℂ) /
              PowerSeries.evalAt (A := ℂ) s₁ (t n : ℂ)))
          atTop (𝓝 (0 : ℂ)) := by
        simpa using hpow0.mul (hs₂_lim.div hs₁_lim hj₀_spec.2)
      refine hdiv_lim.congr' ?_
      filter_upwards [ht_lim.eventually (Iio_mem_nhds hR), hz_cob.eventually hden,
        hs₁_lim.eventually_ne hj₀_spec.2, hs₂_lim.eventually_ne hk₀_ne]
        with n hnR hh₂_ne hs₁_ne hs₂_ne
      have htn_norm : ‖(t n : ℂ)‖ < R := by
        rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ht_pos n)]
      have hw_eq : invRoot N (z n) = (t n : ℂ) := invRoot_inv_pow_real_local N (ht_pos n)
      have hw_norm : ‖invRoot N (z n)‖ < R := hw_eq.symm ▸ htn_norm
      have h1 := hG₁_eval (hz_ne n) hw_norm
      have h2 := hG₂_eval (hz_ne n) hw_norm
      rw [hw_eq, hfac₁,
        PowerSeries.OnOpenDisc.evalAt_mul (PowerSeries.onOpenDisc_X.pow j₀) hs₁_disc htn_norm,
        evalAt_pow_X_local] at h1
      rw [hw_eq, hfac₂,
        PowerSeries.OnOpenDisc.evalAt_mul (PowerSeries.onOpenDisc_X.pow k₀) hs₂_disc htn_norm,
        evalAt_pow_X_local] at h2
      have htn_ne : (t n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ht_pos n).ne'
      have hG₁_val_ne : (t n : ℂ) ^ j₀ * PowerSeries.evalAt (A := ℂ) s₁ (t n : ℂ) ≠ 0 :=
        mul_ne_zero (pow_ne_zero j₀ htn_ne) hs₁_ne
      have hh₁_ne : MvPolynomial.eval (planeBranchCoords Bp (z n)) h₁ ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at h1
        exact hG₁_val_ne h1
      have hquot_eq : z n / y₃ n =
          ((t n : ℂ) ^ k₀ * PowerSeries.evalAt (A := ℂ) s₂ (t n : ℂ)) /
            ((t n : ℂ) ^ j₀ * PowerSeries.evalAt (A := ℂ) s₁ (t n : ℂ)) := by
        rw [h1, h2]
        have hzD : ((z n)⁻¹) ^ D ≠ 0 := pow_ne_zero D (inv_ne_zero (hz_ne n))
        rw [mul_div_mul_left _ _ hzD]
        simp only [y₃, div_div_eq_mul_div, mul_comm (z n)]
      rw [hquot_eq]
      have hk_split : (t n : ℂ) ^ k₀ = (t n : ℂ) ^ j₀ * (t n : ℂ) ^ (k₀ - j₀) := by
        rw [← pow_add, Nat.add_sub_of_le hj₀_spec.1.le]
      rw [hk_split]
      field_simp [pow_ne_zero j₀ htn_ne, hs₁_ne]
    let v : ℕ → Fin 4 → ℂ := fun n ↦
      ![z n / y₃ n, branchEval Bp.φ₂ (z n) / y₃ n, 1, (y₃ n)⁻¹]
    let v₀ : Fin 4 → ℂ := ![0, 0, 1, 0]
    have hv_ne : ∀ n, v n ≠ 0 := fun n h ↦ by
      have := congrFun h 2; simp [v] at this
    have hv₀_ne : v₀ ≠ 0 := fun h ↦ by
      have := congrFun h 2; simp [v₀] at this
    have hv_lim : Tendsto v atTop (𝓝 v₀) := by
      rw [tendsto_pi_nhds]
      intro idx
      fin_cases idx
      · simpa [v, v₀] using hratio_lim
      · have hφ₂_lim : Tendsto (fun n ↦ evalAtInv Bp.φ₂ (z n)) atTop
            (𝓝 (puiseuxCoeff Bp.φ₂ 0)) :=
          (evalAtInv_tendsto_coeff_zero Bp.hconv₂).comp hz_cob
        have hprod :
            Tendsto (fun n ↦ evalAtInv Bp.φ₂ (z n) * (z n / y₃ n)) atTop (𝓝 (0 : ℂ)) := by
          simpa using hφ₂_lim.mul hratio_lim
        refine hprod.congr fun n ↦ ?_
        change evalAtInv Bp.φ₂ (z n) * (z n / y₃ n) = branchEval Bp.φ₂ (z n) / y₃ n
        rw [branchEval_def]
        ring
      · simp [v, v₀]
      · have hzinv_lim : Tendsto (fun n ↦ (z n)⁻¹) atTop (𝓝 (0 : ℂ)) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          simpa [Function.comp_def, norm_inv] using tendsto_inv_atTop_zero.comp hz_norm_lim
        have hprod : Tendsto (fun n ↦ (z n)⁻¹ * (z n / y₃ n)) atTop (𝓝 (0 : ℂ)) := by
          simpa using hzinv_lim.mul hratio_lim
        refine hprod.congr fun n ↦ ?_
        change (z n)⁻¹ * (z n / y₃ n) = (y₃ n)⁻¹
        rw [← mul_div_assoc, inv_mul_cancel₀ (hz_ne n), one_div]
    have hproj_lim : Tendsto (fun n ↦ Projectivization.mk ℂ (v n) (hv_ne n))
        atTop (𝓝 (Projectivization.mk ℂ v₀ hv₀_ne)) := by
      have hsub : Tendsto (fun n ↦ (⟨v n, hv_ne n⟩ : {w : Fin 4 → ℂ // w ≠ 0}))
          atTop (𝓝 ⟨v₀, hv₀_ne⟩) := tendsto_subtype_rng.mpr hv_lim
      have hproj :=
        (Projectivization.continuous_mk' (K := ℂ) (V := Fin 4 → ℂ)).continuousAt.tendsto.comp hsub
      simpa [Function.comp_def, Projectivization.mk'_eq_mk] using hproj
    obtain ⟨M_bp, hM_bp, hBp_mem⟩ := (isPlaneInfinityBranchOf_iff fp Bp).mp hBp
    have hmem_ev : ∀ᶠ n in atTop,
        Projectivization.mk ℂ (v n) (hv_ne n) ∈ projectiveClosure I := by
      filter_upwards [hz_norm_lim.eventually (Filter.eventually_gt_atTop M_bp),
        hz_cob.eventually hden, ht_lim.eventually (Iio_mem_nhds hR),
        hs₁_lim.eventually_ne hj₀_spec.2] with n hnM hh₂_ne hnR hs₁_ne
      have htn_norm : ‖(t n : ℂ)‖ < R := by
        rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ht_pos n)]
      have hw_eq : invRoot N (z n) = (t n : ℂ) := invRoot_inv_pow_real_local N (ht_pos n)
      have h1 := hG₁_eval (hz_ne n) (hw_eq.symm ▸ htn_norm)
      rw [hw_eq, hfac₁,
        PowerSeries.OnOpenDisc.evalAt_mul (PowerSeries.onOpenDisc_X.pow j₀) hs₁_disc htn_norm,
        evalAt_pow_X_local] at h1
      have hh₁_ne : MvPolynomial.eval (planeBranchCoords Bp (z n)) h₁ ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at h1
        exact mul_ne_zero (pow_ne_zero j₀ (Complex.ofReal_ne_zero.mpr (ht_pos n).ne')) hs₁_ne h1
      have hy₃_ne : y₃ n ≠ 0 := div_ne_zero hh₁_ne hh₂_ne
      let x : Fin 3 → ℂ := ![z n, branchEval Bp.φ₂ (z n), y₃ n]
      have hx_mem : x ∈ spaceCurveLocus I := by
        refine hproj_lift x ?_ ?_ ?_
        · simpa [x, planeBranchCoords_def] using hBp_mem (z n) hnM
        · simpa [x, planeBranchCoords_def] using hh₂_ne
        · have hx01 : (![x 0, x 1] : Fin 2 → ℂ) = planeBranchCoords Bp (z n) := by
            rw [planeBranchCoords_def]; rfl
          have hx2 : x 2 = y₃ n := rfl
          rw [hx01, hx2]
          exact sub_eq_zero.mpr (mul_div_cancel₀ _ hh₂_ne)
      have hmk_eq : Projectivization.mk ℂ (v n) (hv_ne n) =
          Projectivization.mk ℂ ![x 0, x 1, x 2, 1]
            (by intro h; have := congrFun h 3; simp at this) := by
        rw [Projectivization.mk_eq_mk_iff]
        refine ⟨(Units.mk0 (y₃ n) hy₃_ne)⁻¹, ?_⟩
        ext idx
        fin_cases idx
        · change (y₃ n)⁻¹ * z n = z n / y₃ n
          rw [div_eq_inv_mul]
        · change (y₃ n)⁻¹ * branchEval Bp.φ₂ (z n) = branchEval Bp.φ₂ (z n) / y₃ n
          rw [div_eq_inv_mul]
        · change (y₃ n)⁻¹ * y₃ n = 1
          exact inv_mul_cancel₀ hy₃_ne
        · change (y₃ n)⁻¹ * 1 = (y₃ n)⁻¹
          rw [mul_one]
      rw [hmk_eq]
      exact mem_projectiveClosure_of_mem_spaceCurveLocus hx_mem
    have hlim_mem : Projectivization.mk ℂ v₀ hv₀_ne ∈ projectiveClosure I :=
      (isClosed_projectiveClosure I).mem_of_tendsto hproj_lim hmem_ev
    have hv₀_sub : v₀ ∈ (Projectivization.mk ℂ v₀ hv₀_ne).submodule := by
      rw [Projectivization.submodule_mk]
      exact Submodule.mem_span_singleton_self v₀
    have hv₀_0_ne := (hasAllInfinityPointsStandard_iff I).mp hstd _ hlim_mem v₀ hv₀_sub hv₀_ne rfl
    exact hv₀_0_ne rfl
  obtain ⟨G₃, R₁, hR₁, hG₃_disc, hmul⟩ :=
    exists_onOpenDisc_quotient hR hG₁_disc hG₂_disc hk₀_ne hk₀_lt hG₁_lt
  let φ₃ : TauCeti.puiseuxField ℂ :=
    TauCeti.puiseuxField.levelEmbedding ℂ N (HahnSeries.ofPowerSeries ℤ ℂ G₃)
  have h₃ : IsConvergentAtZero φ₃ :=
    (isConvergentAtZero_iff_onOpenDisc φ₃).mpr ⟨N, G₃, R₁, hR₁, hG₃_disc, rfl⟩
  let R₂ : ℝ := min R R₁
  have hR₂ : 0 < R₂ := lt_min hR hR₁
  have hrat_ev : ∀ᶠ z in cobounded ℂ,
      branchEval φ₃ z =
        MvPolynomial.eval (planeBranchCoords Bp z) h₁ /
          MvPolynomial.eval (planeBranchCoords Bp z) h₂ := by
    have hz_ne : ∀ᶠ z : ℂ in cobounded ℂ, z ≠ 0 := by
      filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with z hz
      exact norm_pos_iff.mp (lt_of_lt_of_le one_pos hz)
    have hw_lt : ∀ᶠ z : ℂ in cobounded ℂ, ‖invRoot N z‖ < R₂ := by
      filter_upwards [eventually_cobounded_le_norm (E := ℂ) (R₂⁻¹ ^ (N : ℕ) + 1)] with z hz
      exact norm_invRoot_lt_of_gt_local N hR₂ (lt_of_lt_of_le (lt_add_one _) hz)
    filter_upwards [hz_ne, hw_lt, hden] with z hz hw hh₂_ne
    have hw_R : ‖invRoot N z‖ < R := lt_of_lt_of_le hw (min_le_left _ _)
    have heval_mul : PowerSeries.evalAt (A := ℂ) G₃ (invRoot N z) *
        PowerSeries.evalAt (A := ℂ) G₂ (invRoot N z) =
        PowerSeries.evalAt (A := ℂ) G₁ (invRoot N z) := by
      rw [← PowerSeries.OnOpenDisc.evalAt_mul (hG₃_disc.mono (min_le_right _ _))
        (hG₂_disc.mono (min_le_left _ _)) hw, hmul]
    rw [hG₁_eval hz hw_R, hG₂_eval hz hw_R] at heval_mul
    have hzD : (z⁻¹) ^ D ≠ 0 := pow_ne_zero D (inv_ne_zero hz)
    have hcancel : PowerSeries.evalAt (A := ℂ) G₃ (invRoot N z) *
        (z * MvPolynomial.eval (planeBranchCoords Bp z) h₂) =
        MvPolynomial.eval (planeBranchCoords Bp z) h₁ :=
      mul_left_cancel₀ hzD (by simpa [mul_left_comm, mul_assoc] using heval_mul)
    rw [branchEval_def, evalAtInv_eq_evalAt h₃ rfl z, eq_div_iff hh₂_ne]
    simpa [mul_left_comm, mul_assoc] using hcancel
  refine ⟨φ₃, h₃, ?_, hrat_ev⟩
  obtain ⟨M_bp, hM_bp, hBp_mem⟩ := (isPlaneInfinityBranchOf_iff fp Bp).mp hBp
  have hmem_cob : ∀ᶠ z in cobounded ℂ,
      spaceBranchCoords ⟨Bp.φ₂, φ₃, Bp.hconv₂, h₃⟩ z ∈ spaceCurveLocus I := by
    have hgt_bp : ∀ᶠ z : ℂ in cobounded ℂ, M_bp < ‖z‖ := by
      filter_upwards [eventually_cobounded_le_norm (E := ℂ) (M_bp + 1)] with z hz
      linarith
    filter_upwards [hgt_bp, hden, hrat_ev] with z hz hh₂_ne hrat
    let B : SpaceInfinityBranch := ⟨Bp.φ₂, φ₃, Bp.hconv₂, h₃⟩
    refine hproj_lift (spaceBranchCoords B z) ?_ ?_ ?_
    · simpa [B, spaceBranchCoords_def, planeBranchCoords_def] using hBp_mem z hz
    · simpa [B, spaceBranchCoords_def, planeBranchCoords_def] using hh₂_ne
    · have h01 : (![spaceBranchCoords B z 0, spaceBranchCoords B z 1] : Fin 2 → ℂ) =
          planeBranchCoords Bp z := by
        rw [planeBranchCoords_def, spaceBranchCoords_zero, spaceBranchCoords_one]
      rw [h01, spaceBranchCoords_two]
      exact sub_eq_zero.mpr (by rw [hrat, mul_div_cancel₀ _ hh₂_ne])
  obtain ⟨M₀, -, hM₀⟩ :=
    (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.mp hmem_cob
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  rw [isSpaceInfinityBranchOf_iff]
  refine ⟨M, hM_pos, fun z hz ↦ hM₀ ?_⟩
  simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
  exact lt_of_le_of_lt (le_max_left _ _) hz

/-- Lifting a plane infinity branch `Bp` of `V(fp)` to a spatial infinity branch of `V(I)` under
`IsValidX3Projection I fp h₁ h₂` and `HasAllInfinityPointsStandard I`. -/
theorem planeBranch_lift_to_space
    {I : Ideal (MvPolynomial (Fin 3) ℂ)} {fp h₁ h₂ : MvPolynomial (Fin 2) ℂ}
    (hproj : IsValidX3Projection I fp h₁ h₂)
    (hstd : HasAllInfinityPointsStandard I)
    {Bp : PlaneInfinityBranch}
    (hBp : IsPlaneInfinityBranchOf fp Bp)
    (hden : ∀ᶠ z in cobounded ℂ, MvPolynomial.eval (planeBranchCoords Bp z) h₂ ≠ 0) :
    ∃ (φ₃ : TauCeti.puiseuxField ℂ) (h₃ : IsConvergentAtZero φ₃),
      IsSpaceInfinityBranchOf I ⟨Bp.φ₂, φ₃, Bp.hconv₂, h₃⟩ := by
  obtain ⟨φ₃, h₃, hbranch, -⟩ := planeBranch_lift_to_space_with_eval hproj hstd hBp hden
  exact ⟨φ₃, h₃, hbranch⟩

/-- **Finite Puiseux Covering for Space Curves**: under a valid `x₃`-projection onto a
non-vertical separable plane curve `V(fp)` with finitely many denominator zeros on `V(fp)` and
standard points at infinity `HasAllInfinityPointsStandard I`, there exist `M > 0` and
`fp.totalDegree` spatial infinity branches of `V(I)` covering every point `x ∈ V(I)` with
`‖x 0‖ > M`. -/
theorem exists_puiseux_branches_space
    {I : Ideal (MvPolynomial (Fin 3) ℂ)} {fp h₁ h₂ : MvPolynomial (Fin 2) ℂ}
    (hproj : IsValidX3Projection I fp h₁ h₂)
    (hstd : HasAllInfinityPointsStandard I)
    (hd : 0 < fp.totalDegree)
    (hnoVert : fp.coeff (Finsupp.single (1 : Fin 2) fp.totalDegree) ≠ 0)
    (hdiscr : (mvPolyToPolyX2 fp).discr ≠ 0)
    (hdenFin : {p : Fin 2 → ℂ | p ∈ planeCurveLocus fp ∧ MvPolynomial.eval p h₂ = 0}.Finite) :
    ∃ (M : ℝ) (Bs : Fin fp.totalDegree → SpaceInfinityBranch),
      0 < M ∧
      (∀ i, IsSpaceInfinityBranchOf I (Bs i)) ∧
      (∀ x : Fin 3 → ℂ, M < ‖x 0‖ → x ∈ spaceCurveLocus I →
        ∃ i : Fin fp.totalDegree, x = spaceBranchCoords (Bs i) (x 0)) := by
  obtain ⟨hproj_fwd, -⟩ := (isValidX3Projection_iff I fp h₁ h₂).mp hproj
  obtain ⟨M_plane, Bsp, hM_plane, hBsp, -, hcov_plane⟩ :=
    exists_puiseux_branches_plane_of_no_vertical_inf hd hnoVert hdiscr
  let M_den : ℝ := (∑ p ∈ hdenFin.toFinset, ‖p 0‖) + 1
  have hM_den_pos : 0 < M_den := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) one_pos
  have hh₂_ne_of_gt : ∀ p : Fin 2 → ℂ, M_den < ‖p 0‖ → p ∈ planeCurveLocus fp →
      MvPolynomial.eval p h₂ ≠ 0 := by
    intro p hpM hp_mem hh₂0
    have hp_fin : p ∈ hdenFin.toFinset := hdenFin.mem_toFinset.mpr ⟨hp_mem, hh₂0⟩
    have hle : ‖p 0‖ ≤ ∑ q ∈ hdenFin.toFinset, ‖q 0‖ :=
      Finset.single_le_sum (f := fun q : Fin 2 → ℂ ↦ ‖q 0‖) (fun _ _ ↦ norm_nonneg _) hp_fin
    linarith
  have hden_ev : ∀ i : Fin fp.totalDegree,
      ∀ᶠ z in cobounded ℂ, MvPolynomial.eval (planeBranchCoords (Bsp i) z) h₂ ≠ 0 := by
    intro i
    obtain ⟨M_i, -, hBp_i⟩ := (isPlaneInfinityBranchOf_iff fp (Bsp i)).mp (hBsp i)
    filter_upwards [eventually_cobounded_le_norm (E := ℂ) (max M_i M_den + 1)] with z hz
    have hgt_i : M_i < ‖z‖ := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le (lt_add_one _) hz)
    have hgt_d : M_den < ‖z‖ :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le (lt_add_one _) hz)
    exact hh₂_ne_of_gt (planeBranchCoords (Bsp i) z) (by simpa using hgt_d) (hBp_i z hgt_i)
  choose φ₃ h₃ hSpace hrat using fun i ↦
    planeBranch_lift_to_space_with_eval hproj hstd (hBsp i) (hden_ev i)
  let Bs : Fin fp.totalDegree → SpaceInfinityBranch := fun i ↦
    ⟨(Bsp i).φ₂, φ₃ i, (Bsp i).hconv₂, h₃ i⟩
  have hrat_bound : ∀ i : Fin fp.totalDegree, ∃ M_i : ℝ, 0 < M_i ∧
      ∀ z : ℂ, M_i < ‖z‖ →
        branchEval (Bs i).φ₃ z =
          MvPolynomial.eval (planeBranchCoords (Bsp i) z) h₁ /
            MvPolynomial.eval (planeBranchCoords (Bsp i) z) h₂ := by
    intro i
    obtain ⟨M₀, -, hM₀⟩ :=
      (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.mp (hrat i)
    refine ⟨max M₀ 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun z hz ↦ hM₀ ?_⟩
    simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
    exact lt_of_le_of_lt (le_max_left _ _) hz
  choose M_rat hM_rat_pos hM_rat using hrat_bound
  let M : ℝ := max M_plane M_den + ∑ i : Fin fp.totalDegree, M_rat i
  have hsum_nonneg : 0 ≤ ∑ i : Fin fp.totalDegree, M_rat i :=
    Finset.sum_nonneg fun i _ ↦ (hM_rat_pos i).le
  have hM_pos : 0 < M :=
    add_pos_of_pos_of_nonneg (lt_of_lt_of_le hM_plane (le_max_left _ _)) hsum_nonneg
  have hM_ge_plane : M_plane ≤ M :=
    (le_max_left _ _).trans (le_add_of_nonneg_right hsum_nonneg)
  have hM_ge_den : M_den ≤ M :=
    (le_max_right _ _).trans (le_add_of_nonneg_right hsum_nonneg)
  have hM_ge_rat : ∀ i, M_rat i ≤ M := fun i ↦
    (Finset.single_le_sum (fun j _ ↦ (hM_rat_pos j).le) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (lt_of_lt_of_le hM_plane (le_max_left _ _)).le)
  refine ⟨M, Bs, hM_pos, hSpace, fun x hxM hx_mem ↦ ?_⟩
  obtain ⟨hx_fp, hx_eq⟩ := hproj_fwd x hx_mem
  have hx_plane_gt : M_plane < ‖(![x 0, x 1] : Fin 2 → ℂ) 0‖ :=
    lt_of_le_of_lt hM_ge_plane hxM
  obtain ⟨i, hi_x1⟩ := hcov_plane ![x 0, x 1] hx_plane_gt hx_fp
  have hcoords_p : ![x 0, x 1] = planeBranchCoords (Bsp i) (x 0) := by
    ext k
    fin_cases k
    · simp
    · simpa [planeBranchCoords_def] using hi_x1
  have hh₂_ne : MvPolynomial.eval ![x 0, x 1] h₂ ≠ 0 :=
    hh₂_ne_of_gt ![x 0, x 1] (lt_of_le_of_lt hM_ge_den hxM) hx_fp
  have hx₂_eq : x 2 = MvPolynomial.eval ![x 0, x 1] h₁ / MvPolynomial.eval ![x 0, x 1] h₂ := by
    rw [eq_div_iff hh₂_ne]
    exact eq_of_sub_eq_zero (by simpa [mul_comm] using hx_eq)
  have hbranch₃ : branchEval (Bs i).φ₃ (x 0) = x 2 := by
    rw [hM_rat i (x 0) (lt_of_le_of_lt (hM_ge_rat i) hxM), ← hcoords_p, hx₂_eq]
  refine ⟨i, ?_⟩
  ext k
  fin_cases k
  · simp
  · simpa [spaceBranchCoords_def, Bs] using hi_x1
  · simpa [spaceBranchCoords_def] using hbranch₃.symm

end Papers.arxiv_2503_03390
