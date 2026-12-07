module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Yang, "Geometric flows and
   space-periodic solitons on the light-cone", arXiv:2502.06035v1,
   https://arxiv.org/abs/2502.06035, DOI: https://doi.org/10.1016/j.jde.2026.114666. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06035.Defs
public import Papers.arxiv_2502_06035.LightConeGeometry
public import Papers.arxiv_2502_06035.CubicElliptic
public import Papers.arxiv_2502_06035.LorentzSymmetries
public import Papers.arxiv_2502_06035.ProgressionAngle
import Papers.arxiv_2502_06035.TimelikeSolitons
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Classification and Existence of Closed Solitons on the Light-Cone

This module formalizes Remark 4.7 (every closed soliton on `LC*` has a strictly time-like Killing
axis `μ > 0`) and Theorem 1.3 (`cfc250204.tex:316-323`, complete classification of
closed solitons into planar ellipses and non-planar closed solitons `x_{p,q}` with coprime `(p, q)`
satisfying `√(2 / 3) < p / q < 1`, together with converse existence for every such pair `(p, q)`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_06035.closed_soliton_axis_timelike`: Remark 4.7 (non-closure of solitons
  with `μ ≤ 0`; every closed soliton on `LC*` has strictly time-like Killing axis `μ > 0`).
* `Papers.arxiv_2502_06035.closed_soliton_classification`: classification of every closed
  light-cone soliton into either a planar ellipse (`k_g ≡ c < 0`, `r(s) ∈ P(v, 1)` with `v`
  time-like) or a non-planar soliton `x_{p,q}` closing in `q ≥ 2` curvature periods with coprime
  rotation index `p ≥ 1` satisfying `√(2 / 3) < p / q < 1`.
* `Papers.arxiv_2502_06035.exists_closed_timelike_soliton_pq`: converse existence of a closed
  non-planar soliton `x_{p,q}` for every coprime pair `(p, q)` with `√(2 / 3) < p / q < 1` and
  every `μ > 0`.

## Source correspondence

* `cfc250204.tex` (`arXiv:2502.06035v1`): Section 1 (closed soliton
  classification theorem at lines 316–323) and Section 4.1 (Remark 4.7).
-/

public section

namespace Papers.arxiv_2502_06035

open Filter Matrix MeasureTheory Real Set TauCeti.Real
open scoped ContDiff Interval Topology

/-! ### Auxiliary private helpers -/

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma exists_globalMax_of_periodic {f : ℝ → ℝ} {P : ℝ} (hP : 0 < P)
    (hcont : Continuous f) (hper : Function.Periodic f P) :
    ∃ m : ℝ, ∀ s, f s ≤ f m := by
  obtain ⟨m, _, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hP.le) hcont.continuousOn
  refine ⟨m, fun s ↦ ?_⟩
  let n : ℤ := ⌊s / P⌋
  have hsub : s - n * P ∈ Icc 0 P := ⟨by
    have h1 := (mul_le_mul_of_nonneg_right (Int.floor_le _) hP.le).trans_eq
      (div_mul_cancel₀ s hP.ne')
    linarith only [h1], by
    have h1 := (div_mul_cancel₀ s hP.ne').symm.trans_lt
      (mul_lt_mul_of_pos_right (Int.lt_floor_add_one _) hP)
    linarith only [h1]⟩
  have hpeq : f (s - n * P) = f s := by
    simpa [sub_eq_add_neg, neg_mul] using hper.int_mul (-n) s
  rw [← hpeq]; exact hm hsub

private lemma second_deriv_nonpos_of_isLocalMax {f : ℝ → ℝ} {m : ℝ}
    (hCD : ContDiff ℝ 2 f) (hloc : IsLocalMax f m) :
    deriv f m = 0 ∧ deriv (deriv f) m ≤ 0 := by
  refine ⟨hloc.deriv_eq_zero, ?_⟩
  by_contra hpos; push Not at hpos
  have hf'' : HasDerivAt (deriv f) (deriv (deriv f) m) m :=
    (((contDiff_succ_iff_deriv (n := 1)).mp hCD).2.2.differentiable (by norm_num) m).hasDerivAt
  rcases Metric.mem_nhdsWithin_iff.mp
    ((tendsto_order.mp hf''.tendsto_slope_zero_right).1 0 hpos) with ⟨δ₁, hδ₁, hB1⟩
  rcases Metric.mem_nhds_iff.mp hloc with ⟨δ₂, hδ₂, hB2⟩
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hδ1 : δ ≤ δ₁ := min_le_left δ₁ δ₂
  have hδ2 : δ ≤ δ₂ := min_le_right δ₁ δ₂
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope f (show m < m + δ / 2 by linarith only [hδ])
    (fun t _ ↦ (hCD.differentiable (by norm_num) t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hCD.differentiable (by norm_num) t).differentiableWithinAt)
  have hξ_mem : ξ - m ∈ Metric.ball (0 : ℝ) δ₁ ∩ Ioi 0 :=
    ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr hξ.1)]
        linarith only [hξ.2, hδ, hδ1], sub_pos.mpr hξ.1⟩
  have hsl : 0 < (ξ - m)⁻¹ • (deriv f (m + (ξ - m)) - deriv f m) := hB1 hξ_mem
  rw [smul_eq_mul, add_sub_cancel, hloc.deriv_eq_zero, sub_zero] at hsl
  have hf'ξ : 0 < deriv f ξ := pos_of_mul_pos_right hsl (inv_pos.mpr (sub_pos.mpr hξ.1)).le
  have hmem2 : m + δ / 2 ∈ Metric.ball m δ₂ := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
    linarith only [hδ, hδ2]
  have hsl_le : (f (m + δ / 2) - f m) / (m + δ / 2 - m) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hB2 hmem2)) (by linarith only [hδ])
  linarith only [hslope, hf'ξ, hsl_le]

private lemma period_nat_mul_of_isLeast {f : ℝ → ℝ} {T L : ℝ}
    (hleast : IsLeast {p | 0 < p ∧ Function.Periodic f p} T)
    (hL : 0 < L) (hper : Function.Periodic f L) :
    ∃ q : ℕ, 1 ≤ q ∧ L = (q : ℝ) * T := by
  have hT : 0 < T := hleast.1.1
  have hTL : T ≤ L := hleast.2 ⟨hL, hper⟩
  set q : ℕ := ⌊L / T⌋₊
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    have hlt := Nat.lt_floor_add_one (L / T)
    have hge : 1 ≤ L / T := (one_le_div hT).mpr hTL
    simp only [q, h0, Nat.cast_zero, zero_add] at hlt; linarith only [hlt, hge]
  have hq_le : (q : ℝ) * T ≤ L :=
    (mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hL.le hT.le)) hT.le).trans_eq
      (div_mul_cancel₀ L hT.ne')
  have hq_lt : L < ((q : ℝ) + 1) * T :=
    (div_mul_cancel₀ L hT.ne').symm.trans_lt (mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) hT)
  have hrem_per : Function.Periodic f (L - (q : ℝ) * T) := fun s ↦ by
    have h1 := hleast.1.2.nat_mul q (s + (L - (q : ℝ) * T))
    rw [show s + (L - (q : ℝ) * T) + (q : ℝ) * T = s + L by ring, hper s] at h1
    exact h1.symm
  have hrem0 : L - (q : ℝ) * T = 0 := by
    by_contra hne
    have hle := hleast.2 ⟨lt_of_le_of_ne (sub_nonneg.mpr hq_le) (Ne.symm hne), hrem_per⟩
    linarith only [hle, hq_lt]
  exact ⟨q, hq1, by linarith only [hrem0]⟩

private lemma conj_pow_eq_one {M M_inv A : Matrix (Fin 3) (Fin 3) ℝ} {q : ℕ}
    (hMM : M * M_inv = 1) (hinvM : M_inv * M = 1) (hAq : A ^ q = 1) :
    (M * A * M_inv) ^ q = 1 := by
  have hpow : ∀ n : ℕ, (M * A * M_inv) ^ n = M * A ^ n * M_inv := fun n ↦ by
    induction n with
    | zero => simp [hMM]
    | succ n ih =>
      rw [pow_succ, ih, pow_succ]
      calc M * A ^ n * M_inv * (M * A * M_inv)
          = M * A ^ n * (M_inv * M) * A * M_inv := by simp only [Matrix.mul_assoc]
        _ = M * (A ^ n * A) * M_inv := by rw [hinvM]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [hpow q, hAq, Matrix.mul_one, hMM]

private lemma lorentz_shift_frenet {M : Matrix (Fin 3) (Fin 3) ℝ} {r T Y : ℝ → Fin 3 → ℝ}
    {kg kg₁ : ℝ → ℝ} {s₀ : ℝ} (hM : IsProperOrthochronousLorentz M)
    (hLC : HasLightConeFrenet r T Y kg) (hshift : ∀ s, kg (s + s₀) = kg₁ s) :
    HasLightConeFrenet (fun s ↦ M.mulVec (r (s + s₀))) (fun s ↦ M.mulVec (T (s + s₀)))
      (fun s ↦ M.mulVec (Y (s + s₀))) kg₁ := by
  have hLC_M := hM.hasLightConeFrenet hLC
  refine ⟨fun s ↦ hLC_M.mem_rightLightCone (s + s₀),
    fun s ↦ hLC_M.inner_T_self (s + s₀), fun s ↦ hLC_M.inner_Y_self (s + s₀),
    fun s ↦ hLC_M.inner_r_T (s + s₀), fun s ↦ hLC_M.inner_T_Y (s + s₀),
    fun s ↦ hLC_M.inner_r_Y (s + s₀),
    fun s ↦ (hLC_M.hasDerivAt_r (s + s₀)).comp_add_const s s₀,
    fun s ↦ by simpa only [hshift s] using (hLC_M.hasDerivAt_T (s + s₀)).comp_add_const s s₀,
    fun s ↦ by simpa only [hshift s] using (hLC_M.hasDerivAt_Y (s + s₀)).comp_add_const s s₀⟩

private lemma lorentz_conj_periodic {M M_inv A : Matrix (Fin 3) (Fin 3) ℝ}
    {r : ℝ → Fin 3 → ℝ} {T₀ : ℝ} (hinvM : M_inv * M = 1)
    (hA_r : ∀ s, r (s + T₀) = A.mulVec (r s)) (hA₁ : M * A * M_inv = 1) :
    Function.Periodic (fun s ↦ M.mulVec (r s)) T₀ := fun s ↦ by
  calc M.mulVec (r (s + T₀)) = (M * A).mulVec (r s) := by rw [hA_r s, Matrix.mulVec_mulVec]
    _ = (M * A * (M_inv * M)).mulVec (r s) := by rw [hinvM, Matrix.mul_one]
    _ = ((M * A * M_inv) * M).mulVec (r s) := by simp only [Matrix.mul_assoc]
    _ = M.mulVec (r s) := by rw [hA₁, Matrix.one_mul]

private lemma timelikeRotMatrix_two_pi_mul_nat (n : ℕ) :
    timelikeRotMatrix (2 * π * (n : ℝ)) = 1 := by
  have hcos : cos (2 * π * (n : ℝ)) = 1 := by
    simpa only [mul_comm (2 * π)] using Real.cos_nat_mul_two_pi n
  have hsin : sin (2 * π * (n : ℝ)) = 0 := by
    have h := sin_sq_add_cos_sq (2 * π * (n : ℝ))
    rw [hcos, one_pow] at h
    exact sq_eq_zero_iff.mp (by linarith only [h])
  ext i j; fin_cases i <;> fin_cases j <;> simp [timelikeRotMatrix_def, hcos, hsin]

/-! ### 1. Remark 4.7: non-closure of solitons with `μ ≤ 0` -/

/-- A closed light-cone soliton with constant curvature `k_g ≡ c` has `c < 0`, lies in a
time-like pseudo-plane (hence is a planar ellipse), and its Killing axis `v` is strictly
time-like (`⟨v, v⟩_L = 2 c³ < 0`). -/
private lemma closed_const_kg_axis_timelike {L c : ℝ} {r T Y : ℝ → Fin 3 → ℝ}
    {kg ψ θ : ℝ → ℝ} {v : Fin 3 → ℝ} (hClosed : IsClosedLightConeSoliton L r T Y kg ψ θ)
    (hconst : ∀ s, kg s = c)
    (hAxis : ∀ s, deriv kg s • r s - kg s • T s = lorentzCross3 v (r s)) :
    c < 0 ∧ (∃ u : Fin 3 → ℝ, IsTimelikeMinkowski u ∧ ∀ s, r s ∈ pseudoPlane u 1) ∧
      lorentzInner3 v v < 0 := by
  have hLC := hClosed.soliton.frenet; have hLift := hClosed.polar
  have hper_ψ : Function.Periodic ψ L := fun s ↦ by
    simpa [hLift.eq_polar] using congrArg (fun x : Fin 3 → ℝ ↦ x 0) (hClosed.periodic_r s)
  obtain ⟨m, hm_glob⟩ := exists_globalMax_of_periodic hClosed.length_pos
    hLift.contDiff_ψ.continuous hper_ψ
  obtain ⟨hdψ_m, hddψ_m⟩ := second_deriv_nonpos_of_isLocalMax (hLift.contDiff_ψ.of_le (by simp))
    (Filter.Eventually.of_forall hm_glob)
  have hode_ψ := (satisfiesSolitonPsiODE_iff.mp (hLift.satisfiesSolitonPsiODE hLC)).2.2 m
  rw [hdψ_m, hconst m, zero_pow two_ne_zero, zero_add] at hode_ψ
  have hc_neg : c < 0 := by
    have hψm := hLift.ψ_pos m; have hinv : 0 < 1 / (2 * ψ m) := by positivity
    nlinarith only [hode_ψ, hddψ_m, hψm, hinv]
  obtain ⟨u, hu_plane⟩ := (hasLightConeFrenet_mem_pseudoPlane_iff_const_kg hLC).mpr ⟨c, hconst⟩
  have hu_tl : IsTimelikeMinkowski u :=
    (hasLightConeFrenet_plane_conic_classification hLC hu_plane).1.mpr fun s ↦ by
      rw [hconst s]; exact hc_neg
  rcases hLift.soliton_axis_conservation hLC (hClosed.soliton.contDiff_kg.of_le (by simp)) hAxis
    with ⟨hvr, _, hvT, hvY, _⟩
  have hkg_eq : kg = fun _ ↦ c := funext hconst
  have hdkg0 : deriv kg 0 = 0 := by rw [hkg_eq]; exact deriv_const 0 c
  have hddkg0 : deriv (deriv kg) 0 = 0 := by
    rw [show deriv kg = fun _ ↦ 0 from funext fun t ↦ by rw [hkg_eq]; exact deriv_const t c]
    exact deriv_const 0 0
  have hr0 := (mem_rightLightCone_iff.mp (hLC.mem_rightLightCone 0)).2
  have hnorm := lightConeFrame_inner_self hr0 (hLC.inner_T_self 0) (hLC.inner_Y_self 0)
    (hLC.inner_r_T 0) (hLC.inner_T_Y 0) (hLC.inner_r_Y 0) v
  rw [hvr 0, hvT 0, hvY 0, hconst 0, hdkg0, hddkg0] at hnorm
  exact ⟨hc_neg, ⟨u, hu_tl, hu_plane⟩, by nlinarith only [hnorm, sq_pos_of_neg hc_neg, hc_neg]⟩

/-- Spinor ODE contradiction for an aligned `T₀`-periodic space-like (`μ < 0`) soliton with
`r 0 1 = 0` and `r (T₀ / 2) 1 = 0`. -/
private lemma spacelike_spinor_absurd {lam μ : ℝ} {r T Y : ℝ → Fin 3 → ℝ}
    (hμ : μ < 0) (hroots : HasThreeRealCubicRoots lam μ)
    (hLC : HasLightConeFrenet r T Y
      (jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ) (cubicRoot3 lam μ)))
    (hCross : ∀ s, lorentzCross3 (r s) (T s) = -r s ∧ lorentzCross3 (Y s) (r s) = -T s)
    (hAxis : ∀ s, deriv (jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ)
      (cubicRoot3 lam μ)) s • r s -
      jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ) (cubicRoot3 lam μ) s • T s =
      lorentzCross3 ((-√(-μ)) • vec3 0 0 1) (r s))
    (hr01 : r 0 1 = 0) (hr_half1 : r (solitonPeriod (cubicRoot1 lam μ) (cubicRoot2 lam μ)
      (cubicRoot3 lam μ) / 2) 1 = 0) : False := by
  set x₁ := cubicRoot1 lam μ; set x₂ := cubicRoot2 lam μ; set x₃ := cubicRoot3 lam μ
  set kg : ℝ → ℝ := jacobiSolitonCurvature x₁ x₂ x₃
  set T₀ : ℝ := solitonPeriod x₁ x₂ x₃; set c : ℝ := √(-μ)
  have hc : 0 < c := sqrt_pos.mpr (neg_pos.mpr hμ)
  have hcsq : c ^ 2 = -μ := sq_sqrt (neg_pos.mpr hμ).le
  have h12 := cubicRoot1_lt_cubicRoot2 hroots; have h23 := cubicRoot2_lt_cubicRoot3 hroots
  have hsum : x₁ + x₂ + x₃ = 0 := cubicRoot_sum
  have hx1_neg : x₁ < 0 := cubicRoot1_neg hroots
  have hx2_pos : 0 < x₂ := cubicRoot2_pos_of_mu_neg hroots hμ
  have hT2 : 0 < T₀ / 2 := half_pos (solitonPeriod_pos h12 h23)
  have hkg0 : kg 0 = x₁ := jacobiSolitonCurvature_zero x₁ x₂ x₃
  have hkg_half : kg (T₀ / 2) = x₂ := jacobiSolitonCurvature_half_period h12 h23
  have hkg_cd : ContDiff ℝ (⊤ : ℕ∞) kg := contDiff_jacobiSolitonCurvature hsum h12 h23
  have hdkg_cd := (contDiff_infty_iff_deriv.mp hkg_cd).2
  have hode_all := satisfiesSolitonCurvatureODE_iff.mp (by
    have h := satisfiesSolitonCurvatureODE_jacobiSolitonCurvature hsum h12 h23
    rwa [cubicRoot_sum_mul hroots, neg_neg, cubicRoot_prod hroots] at h)
  obtain ⟨hvr, _, _⟩ := soliton_axis_inner_frame hLC (hkg_cd.of_le (by simp)) hCross hAxis
  have hr2 : ∀ s, r s 2 = -kg s / c := fun s ↦ by
    have h := hvr s
    simp only [lorentzInner3_apply, Pi.smul_apply, smul_eq_mul, vec3_zero, vec3_one, vec3_two,
      mul_zero, zero_mul, add_zero, mul_one] at h
    exact eq_div_of_mul_eq hc.ne' (by linarith only [h])
  let w := fun s ↦ r s 0 - r s 1; let u := fun s ↦ r s 0 + r s 1
  have hw_d : ∀ s, HasDerivAt w (T s 0 - T s 1) s := fun s ↦
    ((hasDerivAt_pi.mp (hLC.hasDerivAt_r s)) 0).sub ((hasDerivAt_pi.mp (hLC.hasDerivAt_r s)) 1)
  have hw_eq : ∀ s, kg s * (T s 0 - T s 1) = (deriv kg s - c) * w s ∧
      kg s * (T s 0 + T s 1) = (deriv kg s + c) * u s := fun s ↦ by
    have h0 := congrArg (fun x : Fin 3 → ℝ ↦ x 0) (hAxis s)
    have h1 := congrArg (fun x : Fin 3 → ℝ ↦ x 1) (hAxis s)
    rw [lorentzCross3_smul_left, ← killingSpacelike_eq_cross] at h0 h1
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, killingSpacelike_apply,
      vec3_zero, vec3_one] at h0 h1
    exact ⟨by simp only [w]; linarith only [h0, h1], by simp only [u]; linarith only [h0, h1]⟩
  have hdkg_nn : ∀ s ∈ Icc 0 (T₀ / 2), 0 ≤ deriv kg s := fun s hs ↦ by
    have hmono := strictMonoOn_jacobiSolitonCurvature h12 h23
    rcases eq_or_lt_of_le hs.1 with rfl | hpos
    · rw [deriv_jacobiSolitonCurvature_zero h12 h23]
    · rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · rw [deriv_jacobiSolitonCurvature_half_period h12 h23]
      · refine ge_of_tendsto (hkg_cd.differentiable (by simp) s).hasDerivAt.tendsto_slope_zero_right
          ?_
        filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hlt)] with δ hδ
        have hst := hmono ⟨hpos.le, hlt.le⟩
          ⟨by linarith only [hpos, hδ.1], by linarith only [hlt, hδ.2]⟩
          (lt_add_of_pos_right s hδ.1)
        change 0 ≤ δ⁻¹ • (kg (s + δ) - kg s)
        rw [smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr hδ.1.le) (sub_nonneg.mpr hst.le)
  have hden_pos : ∀ s ∈ Icc 0 (T₀ / 2), 0 < deriv kg s + c := fun s hs ↦
    by linarith only [hdkg_nn s hs, hc]
  have hw_pos : ∀ s ∈ Icc 0 (T₀ / 2), 0 < w s := fun s hs ↦ by
    have hc' := mem_rightLightCone_iff.mp (hLC.mem_rightLightCone s)
    have hsq := hc'.2; rw [lorentzInner3_apply] at hsq
    by_cases hkg0' : kg s = 0
    · have h := (hw_eq s).2; rw [hkg0', zero_mul] at h
      have hu0 : u s = 0 := (mul_eq_zero.mp h.symm).resolve_left (hden_pos s hs).ne'
      simp only [u, w] at hu0 ⊢; linarith only [hc'.1, hu0]
    · have hr2_ne : r s 2 ≠ 0 := by rw [hr2 s]; exact div_ne_zero (neg_ne_zero.mpr hkg0') hc.ne'
      simp only [w]; nlinarith only [hc'.1, hsq, sq_pos_of_ne_zero hr2_ne]
  let q := fun s ↦ (kg s ^ 2 - lam) / (deriv kg s + c)
  have hkg_q : ∀ s ∈ Icc 0 (T₀ / 2), kg s * q s = deriv kg s - c := fun s hs ↦ by
    have hode2 : deriv kg s ^ 2 - kg s ^ 3 + lam * kg s + μ = 0 := hode_all.2.2 s
    simp only [q]; rw [mul_div_assoc', div_eq_iff (hden_pos s hs).ne']
    linear_combination -hode2 + hcsq
  have h0_mem : (0 : ℝ) ∈ Icc (kg 0) (kg (T₀ / 2)) := by
    rw [hkg0, hkg_half]; exact ⟨hx1_neg.le, hx2_pos.le⟩
  obtain ⟨s₁, hs₁_mem, hs₁_eq⟩ :=
    intermediate_value_Icc hT2.le hkg_cd.continuous.continuousOn h0_mem
  have hs₁_ioo : s₁ ∈ Ioo 0 (T₀ / 2) :=
    ⟨lt_of_le_of_ne hs₁_mem.1
      (fun h ↦ by rw [← h] at hs₁_eq; linarith only [hs₁_eq, hkg0, hx1_neg]),
     lt_of_le_of_ne hs₁_mem.2
      (fun h ↦ by rw [h] at hs₁_eq; linarith only [hs₁_eq, hkg_half, hx2_pos])⟩
  have hw'_eq : ∀ s ∈ Icc 0 (T₀ / 2), T s 0 - T s 1 = q s * w s := fun s hs ↦ by
    by_cases hkg0' : kg s = 0
    · have hmono := strictMonoOn_jacobiSolitonCurvature h12 h23
      have hs_eq : s = s₁ := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hlt' := hmono hs hs₁_mem hlt; change kg s < kg s₁ at hlt'
          linarith only [hlt', hkg0', hs₁_eq]
        · have hgt' := hmono hs₁_mem hs hgt; change kg s₁ < kg s at hgt'
          linarith only [hgt', hkg0', hs₁_eq]
      rw [hs_eq] at hs ⊢
      have hcontL := (((hasDerivAt_pi.mp (hLC.hasDerivAt_T s₁)) 0).continuousAt).sub
        (((hasDerivAt_pi.mp (hLC.hasDerivAt_T s₁)) 1).continuousAt)
      have hcontR : ContinuousAt (fun x ↦ q x * w x) s₁ :=
        (((hkg_cd.continuous.pow 2).sub (continuous_const (y := lam))).continuousAt.div
          ((hdkg_cd.continuous.add continuous_const).continuousAt)
          (hden_pos s₁ hs).ne').mul (hw_d s₁).continuousAt
      refine tendsto_nhds_unique
        ((hcontL.continuousWithinAt (s := ({s₁}ᶜ : Set ℝ))).tendsto.congr' ?_)
        (hcontR.continuousWithinAt (s := ({s₁}ᶜ : Set ℝ))).tendsto
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hs₁_ioo.1 hs₁_ioo.2),
        self_mem_nhdsWithin] with t ht hne
      have hkg_ne : kg t ≠ 0 := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hlt' := hmono (Ioo_subset_Icc_self ht) hs₁_mem hlt; change kg t < kg s₁ at hlt'
          rw [hs₁_eq] at hlt'; exact hlt'.ne
        · have hgt' := hmono hs₁_mem (Ioo_subset_Icc_self ht) hgt; change kg s₁ < kg t at hgt'
          rw [hs₁_eq] at hgt'; exact hgt'.ne'
      have h1 : kg t * (T t 0 - T t 1) = kg t * (q t * w t) := by
        have h := (hw_eq t).1; rw [← hkg_q t (Ioo_subset_Icc_self ht)] at h; linarith
      exact mul_left_cancel₀ hkg_ne h1
    · have h1 : kg s * (T s 0 - T s 1) = kg s * (q s * w s) := by
        have h := (hw_eq s).1; rw [← hkg_q s hs] at h; linarith
      exact mul_left_cancel₀ hkg0' h1
  let b := fun s ↦ √(w s); let a := fun s ↦ -kg s / (c * b s); let f := fun s ↦ a s + b s
  let b' := fun s ↦ q s / 2 * b s; let a' := fun s ↦ -(deriv kg s + c) / (2 * c * b s)
  let f' := fun s ↦ a' s + b' s
  have hb_pos : ∀ s ∈ Icc 0 (T₀ / 2), 0 < b s := fun s hs ↦ sqrt_pos.mpr (hw_pos s hs)
  have hb_d : ∀ s ∈ Icc 0 (T₀ / 2), HasDerivAt b (b' s) s := fun s hs ↦ by
    refine ((hw_d s).sqrt (hw_pos s hs).ne').congr_deriv ?_
    rw [hw'_eq s hs]; dsimp only [b, b']
    have hsb_ne : √(w s) ≠ 0 := (hb_pos s hs).ne'
    have hmul1 : (q s * w s * (2 * √(w s))⁻¹) * (2 * √(w s)) = q s * w s :=
      div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hsb_ne)
    have hmul2 : (q s / 2 * √(w s)) * (2 * √(w s)) = q s * (√(w s) * √(w s)) := by ring
    rw [mul_self_sqrt (hw_pos s hs).le] at hmul2
    exact mul_right_cancel₀ (mul_ne_zero two_ne_zero hsb_ne) (hmul1.trans hmul2.symm)
  have ha_d : ∀ s ∈ Icc 0 (T₀ / 2), HasDerivAt a (a' s) s := fun s hs ↦ by
    have h1 := ((hkg_cd.differentiable (by simp) s).hasDerivAt.neg).div
      ((hb_d s hs).const_mul c) (mul_ne_zero hc.ne' (hb_pos s hs).ne')
    refine h1.congr_deriv ?_
    have hkq := hkg_q s hs
    have hnum : -deriv kg s * (c * b s) - (-kg s) * (c * b' s) =
        -(deriv kg s + c) / 2 * (c * b s) := by
      dsimp only [b']; linear_combination (c * b s / 2) * hkq
    dsimp only [a']; rw [show (-kg) s = -kg s from rfl, hnum, sq, div_mul_eq_div_div,
      mul_div_cancel_right₀ _ (mul_ne_zero hc.ne' (hb_pos s hs).ne')]; ring
  have hq_d : ∀ s ∈ Icc 0 (T₀ / 2), HasDerivAt q (kg s - q s ^ 2 / 2) s := fun s hs ↦ by
    have hnum : HasDerivAt (fun t ↦ kg t ^ 2 - lam) (2 * kg s * deriv kg s) s := by
      convert ((hkg_cd.differentiable (by simp) s).hasDerivAt.pow 2).sub_const lam using 1; ring
    have hden : HasDerivAt (fun t ↦ deriv kg t + c) (deriv (deriv kg) s) s :=
      (hdkg_cd.differentiable (by simp) s).hasDerivAt.add_const c
    refine (hnum.div hden (hden_pos s hs).ne').congr_deriv ?_
    have hq_mul : q s * (deriv kg s + c) = kg s ^ 2 - lam :=
      div_mul_cancel₀ _ (hden_pos s hs).ne'
    have hode1 : deriv (deriv kg) s - 3 / 2 * kg s ^ 2 + lam / 2 = 0 := hode_all.2.1 s
    have hode2 : deriv kg s ^ 2 - kg s ^ 3 + lam * kg s + μ = 0 := hode_all.2.2 s
    have hq2 : q s ^ 2 * (deriv kg s + c) ^ 2 = (kg s ^ 2 - lam) ^ 2 := by
      linear_combination (q s * (deriv kg s + c) + (kg s ^ 2 - lam)) * hq_mul
    rw [div_eq_iff (pow_ne_zero 2 (hden_pos s hs).ne')]
    linear_combination hq2 / 2 - (kg s ^ 2 - lam) * hode1 + kg s * hode2 - kg s * hcsq
  have hf_d : ∀ s ∈ Icc 0 (T₀ / 2), HasDerivAt f (f' s) s := fun s hs ↦ (ha_d s hs).add (hb_d s hs)
  have hf'_d : ∀ s ∈ Icc 0 (T₀ / 2), HasDerivAt f' (kg s / 2 * f s) s := fun s hs ↦ by
    have hb'_d : HasDerivAt b' (kg s / 2 * b s) s := by
      convert ((hq_d s hs).div_const 2).mul (hb_d s hs) using 1; simp only [b']; ring
    have ha'_d : HasDerivAt a' (kg s / 2 * a s) s := by
      have hnum : HasDerivAt (fun t ↦ -(deriv kg t + c)) (-deriv (deriv kg) s) s :=
        ((hdkg_cd.differentiable (by simp) s).hasDerivAt.add_const c).neg
      refine (hnum.div ((hb_d s hs).const_mul (2 * c))
        (mul_ne_zero (mul_ne_zero two_ne_zero hc.ne') (hb_pos s hs).ne')).congr_deriv ?_
      have hq_mul : q s * (deriv kg s + c) = kg s ^ 2 - lam :=
        div_mul_cancel₀ _ (hden_pos s hs).ne'
      have hode1 : deriv (deriv kg) s - 3 / 2 * kg s ^ 2 + lam / 2 = 0 := hode_all.2.1 s
      have hnum_eq : -deriv (deriv kg) s * (2 * c * b s) -
          -(deriv kg s + c) * (2 * c * b' s) = c * b s * (-2 * kg s ^ 2) := by
        dsimp only [b']; linear_combination -(2 * c * b s) * hode1 + c * b s * hq_mul
      rw [hnum_eq, show (2 * c * b s) ^ 2 = (2 * c * b s) * (2 * c * b s) by ring]
      dsimp only [a]; field_simp [hc.ne', (hb_pos s hs).ne']
    convert ha'_d.add hb'_d using 1; simp only [f]; ring
  have hf0_pos : 0 < f 0 := by
    have hb0 := hb_pos 0 ⟨le_rfl, hT2.le⟩
    have ha0 : 0 < a 0 := by
      simp only [a, hkg0]; exact div_pos (neg_pos.mpr hx1_neg) (mul_pos hc hb0)
    simp only [f]; linarith only [ha0, hb0]
  have hf'0 : f' 0 = 0 := by
    have hcone := mem_rightLightCone_iff.mp (hLC.mem_rightLightCone 0)
    have hsq := hcone.2; rw [lorentzInner3_apply, hr01, hr2 0, hkg0] at hsq
    have hsq' : r 0 0 ^ 2 = (-x₁ / c) ^ 2 := by linear_combination -hsq
    have hw0_eq : w 0 = -x₁ / c := by
      simp only [w, hr01, sub_zero]; nlinarith only [hcone.1, hsq',
        div_pos (neg_pos.mpr hx1_neg) hc]
    have hb0 := hb_pos 0 ⟨le_rfl, hT2.le⟩
    have hb0_sq : b 0 ^ 2 = -x₁ / c := by
      rw [← hw0_eq]; exact sq_sqrt (hw_pos 0 ⟨le_rfl, hT2.le⟩).le
    have hdkg0 : deriv kg 0 = 0 := deriv_jacobiSolitonCurvature_zero h12 h23
    have ha'0 : a' 0 = -c / (2 * c * b 0) := by simp only [a', hdkg0, zero_add]
    have hb'0 : b' 0 = (x₁ ^ 2 - lam) / (2 * c) * b 0 := by
      simp only [b', q, hkg0, hdkg0, zero_add]; ring
    have hxb : -c * b 0 ^ 2 = x₁ := by
      have h := congrArg (c * ·) hb0_sq; rw [mul_div_cancel₀ _ hc.ne'] at h; linarith only [h]
    have hroot1 : x₁ * (x₁ ^ 2 - lam) = -c ^ 2 := by
      linarith only [cubicRoot1_eq_root hroots, hcsq]
    have hnum : -c + (x₁ ^ 2 - lam) * b 0 ^ 2 = 0 :=
      mul_left_cancel₀ (neg_ne_zero.mpr hc.ne')
        (by linear_combination hroot1 + (x₁ ^ 2 - lam) * hxb)
    have hsum0 : a' 0 + b' 0 = (-c + (x₁ ^ 2 - lam) * b 0 ^ 2) / (2 * c * b 0) := by
      rw [ha'0, hb'0]; field_simp [hc.ne', hb0.ne']
    change a' 0 + b' 0 = 0
    rw [hsum0, hnum, zero_div]
  have hf_half : f (T₀ / 2) = 0 := by
    have hcone := mem_rightLightCone_iff.mp (hLC.mem_rightLightCone (T₀ / 2))
    have hsq := hcone.2; rw [lorentzInner3_apply, hr_half1, hr2 (T₀ / 2), hkg_half] at hsq
    have hsq' : r (T₀ / 2) 0 ^ 2 = (x₂ / c) ^ 2 := by linear_combination -hsq
    have hw_h : w (T₀ / 2) = x₂ / c := by
      simp only [w, hr_half1, sub_zero]; nlinarith only [hcone.1, hsq', div_pos hx2_pos hc]
    have hb_h := hb_pos (T₀ / 2) ⟨hT2.le, le_rfl⟩
    have hb_sq : b (T₀ / 2) ^ 2 = x₂ / c := by
      rw [← hw_h]; exact sq_sqrt (hw_pos (T₀ / 2) ⟨hT2.le, le_rfl⟩).le
    simp only [f, a, hkg_half]; field_simp [hc.ne', hb_h.ne']
    have h := congrArg (c * ·) hb_sq; rw [mul_div_cancel₀ _ hc.ne'] at h; linarith only [h]
  have hf_pos_L : ∀ s ∈ Icc 0 s₁, 0 < f s := fun s hs ↦ by
    have hle : kg s ≤ 0 := by
      rw [← hs₁_eq]
      exact (strictMonoOn_jacobiSolitonCurvature h12 h23).monotoneOn
        ⟨hs.1, le_trans hs.2 hs₁_mem.2⟩ hs₁_mem hs.2
    have hb := hb_pos s ⟨hs.1, le_trans hs.2 hs₁_mem.2⟩
    simp only [f]; linarith only [hb, div_nonneg (neg_nonneg.mpr hle) (mul_pos hc hb).le]
  exact spacelike_sturm_absurd hsum h12 h23 hx2_pos hs₁_mem hs₁_eq hf_d hf'_d hf0_pos hf'0
    hf_half hf_pos_L

/-- Impossibility of a `T₀`-periodic space-like (`μ < 0`) soliton with curvature
`jacobiSolitonCurvature x₁ x₂ x₃`. -/
private lemma not_periodic_spacelike_soliton {lam μ : ℝ} {r T Y : ℝ → Fin 3 → ℝ}
    (hμ : μ < 0) (hroots : HasThreeRealCubicRoots lam μ)
    (hLC : HasLightConeFrenet r T Y
      (jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ) (cubicRoot3 lam μ)))
    (hCross : ∀ s, lorentzCross3 (r s) (T s) = -r s ∧ lorentzCross3 (Y s) (r s) = -T s)
    (hAxis : ∀ s, deriv (jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ)
      (cubicRoot3 lam μ)) s • r s -
      jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ) (cubicRoot3 lam μ) s • T s =
      lorentzCross3 ((-√(-μ)) • vec3 0 0 1) (r s))
    (hper_r : Function.Periodic r
      (solitonPeriod (cubicRoot1 lam μ) (cubicRoot2 lam μ) (cubicRoot3 lam μ))) : False := by
  set x₁ := cubicRoot1 lam μ; set x₂ := cubicRoot2 lam μ; set x₃ := cubicRoot3 lam μ
  set kg : ℝ → ℝ := jacobiSolitonCurvature x₁ x₂ x₃
  set T₀ : ℝ := solitonPeriod x₁ x₂ x₃; set c : ℝ := √(-μ)
  have hc : 0 < c := sqrt_pos.mpr (neg_pos.mpr hμ)
  have h12 := cubicRoot1_lt_cubicRoot2 hroots; have h23 := cubicRoot2_lt_cubicRoot3 hroots
  have hx1_neg : x₁ < 0 := cubicRoot1_neg hroots
  have hkg0 : kg 0 = x₁ := jacobiSolitonCurvature_zero x₁ x₂ x₃
  have hkg_cd : ContDiff ℝ (⊤ : ℕ∞) kg := contDiff_jacobiSolitonCurvature cubicRoot_sum h12 h23
  obtain ⟨hvr0, _, _⟩ := soliton_axis_inner_frame hLC (hkg_cd.of_le (by simp)) hCross hAxis
  have hr0_2 : r 0 2 = -x₁ / c := by
    have h := hvr0 0
    simp only [lorentzInner3_apply, Pi.smul_apply, smul_eq_mul, vec3_zero, vec3_one, vec3_two,
      mul_zero, zero_mul, add_zero, mul_one, hkg0] at h
    exact eq_div_of_mul_eq hc.ne' (by linarith only [h])
  have hr0_c := mem_rightLightCone_iff.mp (hLC.mem_rightLightCone 0)
  have hr0_sq : r 0 0 ^ 2 = r 0 1 ^ 2 + r 0 2 ^ 2 := by
    have h := hr0_c.2; rw [lorentzInner3_apply] at h; linarith only [h]
  have hr0_2pos : 0 < r 0 2 := by rw [hr0_2]; exact div_pos (neg_pos.mpr hx1_neg) hc
  have hw0_p : 0 < r 0 0 - r 0 1 := by nlinarith only [hr0_c.1, hr0_sq, sq_pos_of_pos hr0_2pos]
  have hu0_p : 0 < r 0 0 + r 0 1 := by nlinarith only [hr0_c.1, hr0_sq, sq_pos_of_pos hr0_2pos]
  set β : ℝ := (1 / 2 : ℝ) * log ((r 0 0 - r 0 1) / (r 0 0 + r 0 1))
  set B := spacelikeRotMatrix β; have hB := isProperOrthochronousLorentz_spacelikeRotMatrix β
  let r₂ := fun s ↦ B.mulVec (r s); let T₂ := fun s ↦ B.mulVec (T s)
  let Y₂ := fun s ↦ B.mulVec (Y s)
  have hLC₂ : HasLightConeFrenet r₂ T₂ Y₂ kg := hB.hasLightConeFrenet hLC
  have hCross₂ : ∀ s, lorentzCross3 (r₂ s) (T₂ s) = -r₂ s ∧ lorentzCross3 (Y₂ s) (r₂ s) = -T₂ s :=
    fun s ↦ ⟨by rw [← hB.preserves_cross, (hCross s).1, Matrix.mulVec_neg],
      by rw [← hB.preserves_cross, (hCross s).2, Matrix.mulVec_neg]⟩
  have hAxis₂ : ∀ s, deriv kg s • r₂ s - kg s • T₂ s =
      lorentzCross3 ((-c) • vec3 0 0 1) (r₂ s) := fun s ↦ by
    simpa only [Matrix.mulVec_smul, spacelikeRotMatrix_mulVec_axis] using hB.soliton_axis hAxis s
  have hper₂ : Function.Periodic r₂ T₀ := fun s ↦ by simp only [r₂, hper_r s]
  have hr₂_01 : r₂ 0 1 = 0 := by
    simp only [r₂, B, spacelikeRotMatrix_mulVec, vec3_one]
    have hexp_pos : 0 < exp β := exp_pos β
    have hsq : exp β ^ 2 = (r 0 0 - r 0 1) / (r 0 0 + r 0 1) := by
      rw [← exp_nat_mul, show (2 : ℕ) * β = log ((r 0 0 - r 0 1) / (r 0 0 + r 0 1)) by
        dsimp [β]; ring]
      exact exp_log (div_pos hw0_p hu0_p)
    rw [sinh_eq, cosh_eq, exp_neg]; field_simp [hexp_pos.ne']
    have hcr : exp β ^ 2 * (r 0 0 + r 0 1) = r 0 0 - r 0 1 := by
      rw [hsq, div_mul_cancel₀ _ hu0_p.ne']
    linarith only [hcr]
  obtain ⟨hvr₂, _, _⟩ := soliton_axis_inner_frame hLC₂ (hkg_cd.of_le (by simp)) hCross₂ hAxis₂
  have hr₂_02 : r₂ 0 2 = -x₁ / c := by
    have h := hvr₂ 0
    simp only [lorentzInner3_apply, Pi.smul_apply, smul_eq_mul, vec3_zero, vec3_one, vec3_two,
      mul_zero, zero_mul, add_zero, mul_one, hkg0] at h
    exact eq_div_of_mul_eq hc.ne' (by linarith only [h])
  have hT₂_0 : T₂ 0 = vec3 0 (-1) 0 := by
    have hax := hAxis₂ 0
    rw [deriv_jacobiSolitonCurvature_zero h12 h23, zero_smul, zero_sub, hkg0,
      lorentzCross3_smul_left, ← killingSpacelike_eq_cross] at hax
    have hc0 := mem_rightLightCone_iff.mp (hLC₂.mem_rightLightCone 0)
    have hr₂_00 : r₂ 0 0 = -x₁ / c := by
      have hsq := hc0.2; rw [lorentzInner3_apply, hr₂_01, hr₂_02] at hsq
      have hsq' : r₂ 0 0 ^ 2 = (-x₁ / c) ^ 2 := by linear_combination -hsq
      nlinarith only [hc0.1, hsq', div_pos (neg_pos.mpr hx1_neg) hc]
    ext i; have hi := congrArg (fun x : Fin 3 → ℝ ↦ x i) hax
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, killingSpacelike_apply,
        vec3_zero, vec3_one, vec3_two, hr₂_01, hr₂_00] at hi ⊢
    · exact mul_left_cancel₀ hx1_neg.ne (by linarith only [hi])
    · have hcx : -c * (-x₁ / c) = x₁ := by field_simp [hc.ne']
      exact mul_left_cancel₀ hx1_neg.ne (by linarith only [hi, hcx])
    · exact mul_left_cancel₀ hx1_neg.ne (by linarith only [hi])
  have hY₂_01 : Y₂ 0 1 = 0 := by
    have h := hLC₂.inner_T_Y 0; rw [hT₂_0, lorentzInner3_apply] at h
    simp only [vec3_zero, vec3_one, vec3_two, neg_zero, zero_mul, neg_mul, one_mul, add_zero,
      zero_add, neg_eq_zero] at h; exact h
  have huniq := (hasLightConeFrenet_unique
    (spacelike_refl_frenet hLC₂ (jacobiSolitonCurvature_neg x₁ x₂ x₃)) hLC₂ hkg_cd.continuous
    (s₀ := 0)
    (by ext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp [neg_zero, hr₂_01])
    (by ext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp [neg_zero, hT₂_0])
    (by ext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp [neg_zero, hY₂_01])).1
  have hr₂_half1 : r₂ (T₀ / 2) 1 = 0 := by
    have h1 := congrArg (fun f : ℝ → Fin 3 → ℝ ↦ f (T₀ / 2) 1) huniq
    have hp := hper₂ (-T₀ / 2); rw [show -T₀ / 2 + T₀ = T₀ / 2 by ring] at hp
    have h2 := congrArg (fun x : Fin 3 → ℝ ↦ x 1) hp.symm
    simp only [vec3_one] at h1; rw [show -(T₀ / 2) = -T₀ / 2 by ring] at h1; linarith only [h1, h2]
  exact spacelike_spinor_absurd hμ hroots hLC₂ hCross₂ hAxis₂ hr₂_01 hr₂_half1

/-- Remark 4.7: every closed soliton on `LC*` (planar or non-planar) has a strictly time-like
Killing axis `⟨v, v⟩_L < 0` (so `μ = -⟨v, v⟩_L > 0`); equivalently, no closed soliton on `LC*`
can have `μ ≤ 0` (space-like or light-like rotation axis). -/
theorem closed_soliton_axis_timelike {L : ℝ} {r T Y : ℝ → Fin 3 → ℝ} {kg ψ θ : ℝ → ℝ}
    {v : Fin 3 → ℝ} (hClosed : IsClosedLightConeSoliton L r T Y kg ψ θ)
    (hAxis : ∀ s, deriv kg s • r s - kg s • T s = lorentzCross3 v (r s)) :
    IsTimelikeMinkowski v ∧ 0 < -lorentzInner3 v v ∧
      ∃ lam : ℝ, SatisfiesSolitonCurvatureODE kg lam (-lorentzInner3 v v) := by
  have hLC := hClosed.soliton.frenet; have hLift := hClosed.polar
  have hCD3 : ContDiff ℝ 3 kg := hClosed.soliton.contDiff_kg.of_le (by simp)
  rcases hLift.soliton_axis_conservation hLC hCD3 hAxis with ⟨hvr, _, _, _, lam, hODE⟩
  set μ : ℝ := -lorentzInner3 v v
  by_cases hconst : ∃ c, ∀ s, kg s = c
  · rcases hconst with ⟨c, hc⟩
    have hvv := (closed_const_kg_axis_timelike hClosed hc hAxis).2.2
    exact ⟨isTimelikeMinkowski_iff.mpr (by rw [← lorentzInner3_def]; exact hvv),
      neg_pos.mpr hvv, lam, hODE⟩
  · have hper_kg : Function.Periodic kg L := fun s ↦ by
      rw [← hvr (s + L), ← hvr s, hClosed.periodic_r s]
    obtain ⟨hroots, s₀, hshift⟩ :=
      exists_translate_jacobiSolitonCurvature_of_periodic hODE hClosed.length_pos hper_kg hconst
    set x₁ := cubicRoot1 lam μ; set x₂ := cubicRoot2 lam μ; set x₃ := cubicRoot3 lam μ
    set T₀ := solitonPeriod x₁ x₂ x₃
    have h12 := cubicRoot1_lt_cubicRoot2 hroots; have h23 := cubicRoot2_lt_cubicRoot3 hroots
    have hleast_j := isLeast_jacobiSolitonCurvature_period h12 h23
    have hleast_kg : IsLeast {p | 0 < p ∧ Function.Periodic kg p} T₀ := by
      refine ⟨⟨hleast_j.1.1, fun s ↦ ?_⟩, fun p hp ↦ ?_⟩
      · rw [hshift (s + T₀), hshift s, show s + T₀ - s₀ = (s - s₀) + T₀ by ring,
          hleast_j.1.2 (s - s₀)]
      · refine hleast_j.2 ⟨hp.1, fun s ↦ ?_⟩
        have h := hp.2 (s + s₀)
        rw [hshift (s + s₀ + p), hshift (s + s₀)] at h
        simpa only [show s + s₀ + p - s₀ = s + p by ring, add_sub_cancel_right] using h
    obtain ⟨q, hq1, hLqT⟩ := period_nat_mul_of_isLeast hleast_kg hClosed.length_pos hper_kg
    obtain ⟨A, ⟨hA_lor, hA_fix, hA_r⟩, _⟩ :=
      existsUnique_lorentz_periodic hLC hLift (hCD3.of_le (by norm_num)) hleast_kg.1.2 hAxis
    have hA_T : ∀ s, T (s + T₀) = A.mulVec (T s) := fun s ↦ by
      have h1 := (hLC.hasDerivAt_r (s + T₀)).comp_add_const s T₀
      rw [show (fun t ↦ r (t + T₀)) = fun t ↦ A.mulVec (r t) from funext hA_r] at h1
      exact h1.unique (hasDerivAt_mulVec A (hLC.hasDerivAt_r s))
    have hA_Y : ∀ s, Y (s + T₀) = A.mulVec (Y s) := fun s ↦ by
      have h1 := (hLC.hasDerivAt_T (s + T₀)).comp_add_const s T₀
      rw [show (fun t ↦ T (t + T₀)) = fun t ↦ A.mulVec (T t) from funext hA_T,
        hleast_kg.1.2 s, hA_r s] at h1
      have heq := h1.unique (hasDerivAt_mulVec A (hLC.hasDerivAt_T s))
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul] at heq
      ext i; have hi := congrArg (fun x : Fin 3 → ℝ ↦ x i) heq; simp at hi; linarith only [hi]
    have hiter : ∀ (f : ℝ → Fin 3 → ℝ), (∀ s, f (s + T₀) = A.mulVec (f s)) →
        ∀ s, (A ^ q).mulVec (f s) = f (s + L) := fun f hf s ↦ by
      rw [hLqT]; clear hLqT hq1
      induction q with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Nat.cast_succ, add_mul, one_mul, ← add_assoc, hf]
    have hper_T : Function.Periodic T L := fun s ↦ by
      have h1 := (hLC.hasDerivAt_r (s + L)).comp_add_const s L
      rw [show (fun t ↦ r (t + L)) = r from funext hClosed.periodic_r] at h1
      exact h1.unique (hLC.hasDerivAt_r s)
    have hper_Y : Function.Periodic Y L := fun s ↦ by
      have h1 := (hLC.hasDerivAt_T (s + L)).comp_add_const s L
      rw [show (fun t ↦ T (t + L)) = T from funext hper_T, hper_kg s, hClosed.periodic_r s] at h1
      have heq := h1.unique (hLC.hasDerivAt_T s)
      ext i; have hi := congrArg (fun x : Fin 3 → ℝ ↦ x i) heq; simp at hi; linarith only [hi]
    have hAq_one : A ^ q = 1 :=
      matrix_eq_of_mulVec_eq_on_frame (mem_rightLightCone_iff.mp (hLC.mem_rightLightCone 0)).2
        (hLC.inner_T_self 0) (hLC.inner_Y_self 0) (hLC.inner_r_T 0) (hLC.inner_T_Y 0)
        (hLC.inner_r_Y 0)
        (by rw [hiter r hA_r 0, hClosed.periodic_r 0, Matrix.one_mulVec])
        (by rw [hiter T hA_T 0, hper_T 0, Matrix.one_mulVec])
        (by rw [hiter Y hA_Y 0, hper_Y 0, Matrix.one_mulVec])
    have hkg_sh0 : ∀ s, kg (s + s₀) = jacobiSolitonCurvature x₁ x₂ x₃ s := fun s ↦ by
      rw [hshift (s + s₀), add_sub_cancel_right]
    have hdkg_sh0 : ∀ s, deriv (jacobiSolitonCurvature x₁ x₂ x₃) s = deriv kg (s + s₀) := fun s ↦ by
      have h1 := ((hCD3.differentiable (by simp) (s + s₀)).hasDerivAt).comp_add_const s s₀
      rw [show (fun t ↦ kg (t + s₀)) = jacobiSolitonCurvature x₁ x₂ x₃ from funext hkg_sh0] at h1
      exact h1.deriv
    have hconj_fix : ∀ {M M_inv : Matrix (Fin 3) (Fin 3) ℝ}, M_inv * M = 1 →
        (M * A * M_inv).mulVec (M.mulVec v) = M.mulVec v := fun {M M_inv} hinvM ↦ by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hinvM, Matrix.mul_one,
        ← Matrix.mulVec_mulVec, hA_fix]
    have hCross_M : ∀ {M : Matrix (Fin 3) (Fin 3) ℝ}, IsProperOrthochronousLorentz M →
        ∀ s, lorentzCross3 (M.mulVec (r (s + s₀))) (M.mulVec (T (s + s₀))) =
          -(M.mulVec (r (s + s₀))) ∧
          lorentzCross3 (M.mulVec (Y (s + s₀))) (M.mulVec (r (s + s₀))) =
          -(M.mulVec (T (s + s₀))) := fun hM s ↦
      ⟨by rw [← hM.preserves_cross, (hLift.frame_cross hLC (s + s₀)).1, Matrix.mulVec_neg],
       by rw [← hM.preserves_cross, (hLift.frame_cross hLC (s + s₀)).2.2, Matrix.mulVec_neg]⟩
    have hvv_neg : lorentzInner3 v v < 0 := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with hvv0 | hvv_pos
      · have hμ0 : μ = 0 := show -lorentzInner3 v v = 0 by rw [← hvv0, neg_zero]
        have hv_ne : v ≠ 0 := fun hv0 ↦
          hconst ⟨0, fun s ↦ by rw [← hvr s, hv0, lorentzInner3_zero_left]⟩
        obtain ⟨M, c, hM_lor, hc_ne, _, _, hMv⟩ := exists_lorentz_align_lightlike
          (isLightlikeMinkowski_iff.mpr ⟨by rw [← lorentzInner3_def]; exact hvv0.symm, hv_ne⟩)
        obtain ⟨M_inv, hMinv_lor, hMM, hinvM⟩ := hM_lor.exists_inv
        set A₁ := M * A * M_inv
        have hsc : vec3 c c 0 = c • vec3 1 1 0 := by
          ext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp
        have hA₁_fix : A₁.mulVec (vec3 1 1 0) = vec3 1 1 0 := by
          have h1 := hconj_fix hinvM; rw [hMv, hsc, Matrix.mulVec_smul] at h1
          exact smul_right_injective (Fin 3 → ℝ) hc_ne h1
        obtain ⟨w, hw_eq⟩ :=
          ((hM_lor.mul hA_lor).mul hMinv_lor).eq_lightlikeRotMatrix_of_fix_axis hA₁_fix
        have hw0 : w = 0 := by
          have hpow_ll : ∀ n : ℕ, lightlikeRotMatrix w ^ n = lightlikeRotMatrix (n * w) :=
            fun n ↦ by
            induction n with
            | zero => simp [lightlikeRotMatrix_zero]
            | succ n ih => rw [pow_succ, ih, lightlikeRotMatrix_mul, Nat.cast_succ]; ring_nf
          have hq1' := conj_pow_eq_one hMM hinvM hAq_one
          rw [hw_eq, hpow_ll q] at hq1'
          have h20 := congrArg (fun X : Matrix (Fin 3) (Fin 3) ℝ ↦ X.mulVec (vec3 1 0 0) 2) hq1'
          simp only [lightlikeRotMatrix_mulVec, Matrix.one_mulVec, vec3_zero, vec3_one, vec3_two,
            mul_one, mul_zero, sub_zero, add_zero] at h20
          exact (mul_eq_zero.mp h20).resolve_left (Nat.cast_pos.mpr hq1).ne'
        have hA₁_one : M * A * M_inv = 1 := by
          rw [hw_eq, hw0, lightlikeRotMatrix_zero]
        have hper_Mr := lorentz_conj_periodic hinvM hA_r hA₁_one
        have hroots0 : HasThreeRealCubicRoots lam 0 := hμ0 ▸ hroots
        have hlam_pos : 0 < lam := (hasThreeRealCubicRoots_iff_disc.mp hroots0).1
        obtain ⟨hx1_0, hx2_0, hx3_0⟩ := cubicRoot_of_mu_zero hroots0
        have hkg_sh : ∀ s, kg (s + s₀) = jacobiSolitonCurvature (-√lam) 0 (√lam) s := fun s ↦ by
          rw [hkg_sh0 s]; simp only [x₁, x₂, x₃, hμ0, hx1_0, hx2_0, hx3_0]
        have hdkg_sh : ∀ s, deriv (jacobiSolitonCurvature (-√lam) 0 (√lam)) s = deriv kg (s + s₀) :=
          fun s ↦ by rw [← hdkg_sh0 s]; simp only [x₁, x₂, x₃, hμ0, hx1_0, hx2_0, hx3_0]
        have hT₀_eq : T₀ = solitonPeriod (-√lam) 0 (√lam) := by
          simp only [T₀, x₁, x₂, x₃, hμ0, hx1_0, hx2_0, hx3_0]
        have hc_pos : 0 < c := by
          have h1 : lorentzInner3 (c • vec3 1 1 0) (M.mulVec (r s₀)) = -√lam := by
            rw [← hsc, ← hMv, hM_lor.preserves_inner, hvr s₀]
            have h := hkg_sh 0; rw [zero_add, jacobiSolitonCurvature_zero] at h; exact h
          simp only [lorentzInner3_apply, Pi.smul_apply, smul_eq_mul, vec3_zero, vec3_one, vec3_two,
            mul_one, mul_zero, zero_mul, add_zero] at h1
          have hrc := mem_rightLightCone_iff.mp
            (hM_lor.preserves_cone _ (hLC.mem_rightLightCone s₀))
          have hsq := hrc.2; rw [lorentzInner3_apply] at hsq
          have hdiff : 0 ≤ M.mulVec (r s₀) 0 - M.mulVec (r s₀) 1 := by
            nlinarith only [hrc.1, hsq, sq_nonneg (M.mulVec (r s₀) 2)]
          nlinarith only [h1, hdiff, sqrt_pos.mpr hlam_pos]
        exact not_periodic_lightlike_soliton hlam_pos (inv_pos.mpr hc_pos)
          (lorentz_shift_frenet hM_lor hLC hkg_sh)
          ((contDiff_mulVec M hClosed.soliton.contDiff_r).comp (contDiff_id.add contDiff_const))
          (hCross_M hM_lor) (fun s ↦ by
            rw [inv_inv, hdkg_sh s, ← hkg_sh s, ← hsc, ← hMv]
            exact hM_lor.soliton_axis hAxis (s + s₀))
          (fun s ↦ by
            rw [← hT₀_eq, show s + T₀ + s₀ = (s + s₀) + T₀ by ring]; exact hper_Mr (s + s₀))
      · have hμ_neg : μ < 0 := neg_lt_zero.mpr hvv_pos
        obtain ⟨M, hM_lor, hMv⟩ := exists_lorentz_align_spacelike_neg hvv_pos
        obtain ⟨M_inv, hMinv_lor, hMM, hinvM⟩ := hM_lor.exists_inv
        set A₁ := M * A * M_inv
        have hsc : vec3 0 0 (-√(lorentzInner3 v v)) = (-√(-μ)) • vec3 0 0 1 := by
          rw [show -μ = lorentzInner3 v v by dsimp only [μ]; ring]
          ext i; rcases fin3_cases i with rfl | rfl | rfl <;>
            simp only [Pi.smul_apply, smul_eq_mul, vec3_zero, vec3_one, vec3_two, mul_zero, mul_one]
        have hA₁_fix : A₁.mulVec (vec3 0 0 1) = vec3 0 0 1 := by
          have h1 := hconj_fix hinvM; rw [hMv, hsc, Matrix.mulVec_smul] at h1
          exact smul_right_injective (Fin 3 → ℝ)
            (neg_ne_zero.mpr (sqrt_pos.mpr (neg_pos.mpr hμ_neg)).ne') h1
        obtain ⟨w, hw_eq⟩ :=
          ((hM_lor.mul hA_lor).mul hMinv_lor).eq_spacelikeRotMatrix_of_fix_axis hA₁_fix
        have hw0 : w = 0 := by
          have hpow_sl : ∀ n : ℕ, spacelikeRotMatrix w ^ n = spacelikeRotMatrix (n * w) :=
            fun n ↦ by
            induction n with
            | zero => simp [spacelikeRotMatrix_zero]
            | succ n ih => rw [pow_succ, ih, spacelikeRotMatrix_mul, Nat.cast_succ]; ring_nf
          have hq1' := conj_pow_eq_one hMM hinvM hAq_one
          rw [hw_eq, hpow_sl q] at hq1'
          have h10 := congrArg (fun X : Matrix (Fin 3) (Fin 3) ℝ ↦ X.mulVec (vec3 1 0 0) 1) hq1'
          simp only [spacelikeRotMatrix_mulVec, Matrix.one_mulVec, vec3_zero, vec3_one,
            mul_one, mul_zero, add_zero] at h10
          exact (mul_eq_zero.mp (sinh_eq_zero.mp h10)).resolve_left (Nat.cast_pos.mpr hq1).ne'
        have hA₁_one : M * A * M_inv = 1 := by
          rw [hw_eq, hw0, spacelikeRotMatrix_zero]
        have hper_Mr := lorentz_conj_periodic hinvM hA_r hA₁_one
        exact not_periodic_spacelike_soliton hμ_neg hroots
          (lorentz_shift_frenet hM_lor hLC hkg_sh0) (hCross_M hM_lor)
          (fun s ↦ by
            rw [hdkg_sh0 s, ← hkg_sh0 s, ← hsc, ← hMv]
            exact hM_lor.soliton_axis hAxis (s + s₀))
          (fun s ↦ by
            rw [show s + T₀ + s₀ = (s + s₀) + T₀ by ring]; exact hper_Mr (s + s₀))
    exact ⟨isTimelikeMinkowski_iff.mpr (by rw [← lorentzInner3_def]; exact hvv_neg),
      neg_pos.mpr hvv_neg, lam, hODE⟩

/-! ### 2. Polar lifts and winding-number preservation under Lorentz isometries -/

/-- Any unit-circle pair `a² + b² = 1` admits an angle `α` with `cos α = a` and `sin α = b`. -/
private lemma exists_cos_sin_eq {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ∃ α : ℝ, cos α = a ∧ sin α = b := by
  have ha2 : a ^ 2 ≤ 1 ^ 2 := by linarith only [hab, sq_nonneg b]
  have ha : |a| ≤ 1 := by simpa only [abs_one] using sq_le_sq.mp ha2
  rcases abs_le.mp ha with ⟨hlo, hhi⟩
  set α := arccos a
  have hcos : cos α = a := cos_arccos hlo hhi
  have hsin_sq : sin α ^ 2 = b ^ 2 := by
    have h := sin_sq_add_cos_sq α; rw [hcos] at h; linarith only [hab, h]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsin_sq with hpos | hneg
  · exact ⟨α, hcos, hpos⟩
  · exact ⟨-α, by rw [cos_neg, hcos], by rw [sin_neg, hneg, neg_neg]⟩

/-- From two differentiable unit-circle coordinates `(u, v)` with `u' = -v / R`, `v' = u / R`, and
`θ' = R⁻¹`, `(u, v) = (cos θ, sin θ)` globally if it holds at `0`. -/
private lemma circle_eq_cos_sin_of_ode {u v θ R : ℝ → ℝ}
    (hu0 : u 0 = cos (θ 0)) (hv0 : v 0 = sin (θ 0))
    (hu_d : ∀ t, HasDerivAt u (-v t / R t) t) (hv_d : ∀ t, HasDerivAt v (u t / R t) t)
    (hθ_d : ∀ t, HasDerivAt θ ((R t)⁻¹) t) (t : ℝ) :
    u t = cos (θ t) ∧ v t = sin (θ t) := by
  let c := fun s ↦ u s * cos (θ s) + v s * sin (θ s)
  let d := fun s ↦ v s * cos (θ s) - u s * sin (θ s)
  have hc_d : ∀ s, HasDerivAt c 0 s := fun s ↦ by
    refine (((hu_d s).mul ((hasDerivAt_cos (θ s)).comp s (hθ_d s))).add
      ((hv_d s).mul ((hasDerivAt_sin (θ s)).comp s (hθ_d s)))).congr_deriv ?_
    simp only [Function.comp_apply]; ring
  have hd_d : ∀ s, HasDerivAt d 0 s := fun s ↦ by
    refine (((hv_d s).mul ((hasDerivAt_cos (θ s)).comp s (hθ_d s))).sub
      ((hu_d s).mul ((hasDerivAt_sin (θ s)).comp s (hθ_d s)))).congr_deriv ?_
    simp only [Function.comp_apply]; ring
  have hc1 : c t = 1 := by
    have h := is_const_of_deriv_eq_zero (fun s ↦ (hc_d s).differentiableAt)
      (fun s ↦ (hc_d s).deriv) t 0
    rw [h]; simp only [c, hu0, hv0]; simpa only [sq] using cos_sq_add_sin_sq (θ 0)
  have hd0 : d t = 0 := by
    have h := is_const_of_deriv_eq_zero (fun s ↦ (hd_d s).differentiableAt)
      (fun s ↦ (hd_d s).deriv) t 0
    rw [h]; simp only [d, hu0, hv0]; ring
  have hsc := sin_sq_add_cos_sq (θ t)
  exact ⟨by linear_combination cos (θ t) * hc1 - sin (θ t) * hd0 - u t * hsc,
    by linear_combination sin (θ t) * hc1 + cos (θ t) * hd0 - v t * hsc⟩

/-- Shared polar-angle lift for any `C¹` curve `f : ℝ → LC*` with `f ×_L f' = -f`. -/
private lemma polarLift_of_cross {f f' : ℝ → Fin 3 → ℝ}
    (hf_d : ∀ s, HasDerivAt f (f' s) s) (hf_cone : ∀ s, f s ∈ rightLightCone)
    (hf_cross : ∀ s, lorentzCross3 (f s) (f' s) = -f s) :
    ∃ θ : ℝ → ℝ, (∀ s, HasDerivAt θ ((f s 0)⁻¹) s) ∧
      (∀ s, f s = f s 0 • lightConePolar 1 (θ s)) := by
  let R : ℝ → ℝ := fun s ↦ f s 0
  have hR_pos : ∀ s, 0 < R s := fun s ↦ (mem_rightLightCone_iff.mp (hf_cone s)).1
  have hR_cont : Continuous R :=
    continuous_iff_continuousAt.mpr fun s ↦ ((hasDerivAt_pi.mp (hf_d s)) 0).continuousAt
  have hsq : ∀ s, (f s 1 / R s) ^ 2 + (f s 2 / R s) ^ 2 = 1 := fun s ↦ by
    have h := (mem_rightLightCone_iff.mp (hf_cone s)).2
    rw [lorentzInner3_apply] at h; field_simp [(hR_pos s).ne']; linarith only [h]
  obtain ⟨θ₀, hcos0, hsin0⟩ := exists_cos_sin_eq (hsq 0)
  let θ : ℝ → ℝ := fun s ↦ θ₀ + ∫ t in (0 : ℝ)..s, (R t)⁻¹
  have hRinv_cont : Continuous (fun t ↦ (R t)⁻¹) := hR_cont.inv₀ fun t ↦ (hR_pos t).ne'
  have hθ_d : ∀ s, HasDerivAt θ ((R s)⁻¹) s := fun s ↦ by
    have h := intervalIntegral.integral_hasDerivAt_right (hRinv_cont.intervalIntegrable 0 s)
      (hRinv_cont.stronglyMeasurableAtFilter _ _) hRinv_cont.continuousAt
    exact (hasDerivAt_const s θ₀).add h |>.congr_deriv (by ring)
  have hu_d : ∀ s, HasDerivAt (fun t ↦ f t 1 / R t) (-(f s 2 / R s) / R s) s := fun s ↦ by
    have h1 := ((hasDerivAt_pi.mp (hf_d s)) 1).div ((hasDerivAt_pi.mp (hf_d s)) 0) (hR_pos s).ne'
    have h2 := congrArg (fun x : Fin 3 → ℝ ↦ x 2) (hf_cross s)
    simp only [lorentzCross3_two, Pi.neg_apply] at h2
    have hR0 : f s 0 ≠ 0 := (hR_pos s).ne'
    refine h1.congr_deriv ?_; dsimp only [R]; field_simp [hR0]; linarith only [h2]
  have hv_d : ∀ s, HasDerivAt (fun t ↦ f t 2 / R t) ((f s 1 / R s) / R s) s := fun s ↦ by
    have h1 := ((hasDerivAt_pi.mp (hf_d s)) 2).div ((hasDerivAt_pi.mp (hf_d s)) 0) (hR_pos s).ne'
    have h2 := congrArg (fun x : Fin 3 → ℝ ↦ x 1) (hf_cross s)
    simp only [lorentzCross3_one, Pi.neg_apply] at h2
    have hR0 : f s 0 ≠ 0 := (hR_pos s).ne'
    refine h1.congr_deriv ?_; dsimp only [R]; field_simp [hR0]; linarith only [h2]
  have hθ0 : θ 0 = θ₀ := by simp [θ]
  refine ⟨θ, hθ_d, fun s ↦ ?_⟩
  obtain ⟨hc, hs⟩ :=
    circle_eq_cos_sin_of_ode (hθ0 ▸ hcos0.symm) (hθ0 ▸ hsin0.symm) hu_d hv_d hθ_d s
  ext i; rcases fin3_cases i with rfl | rfl | rfl
  · rw [Pi.smul_apply, smul_eq_mul, lightConePolar_zero, mul_one]
  · rw [Pi.smul_apply, smul_eq_mul, lightConePolar_one, one_mul, ← hc,
      mul_div_cancel₀ _ (hR_pos s).ne']
  · rw [Pi.smul_apply, smul_eq_mul, lightConePolar_two, one_mul, ← hs,
      mul_div_cancel₀ _ (hR_pos s).ne']

/-- Construct a `HasPolarLift` for any positively-oriented smooth Frenet curve on `LC*`. -/
private lemma exists_polarLift_of_frenet {r T Y : ℝ → Fin 3 → ℝ} {kg : ℝ → ℝ}
    (hr_cd : ContDiff ℝ (⊤ : ℕ∞) r) (hLC : HasLightConeFrenet r T Y kg)
    (hCross : ∀ s, lorentzCross3 (r s) (T s) = -r s) :
    ∃ ψ θ : ℝ → ℝ, HasPolarLift r ψ θ := by
  obtain ⟨θ, hθ_d, hpol⟩ := polarLift_of_cross hLC.hasDerivAt_r hLC.mem_rightLightCone hCross
  let ψ : ℝ → ℝ := fun s ↦ r s 0
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := (contDiff_pi.mp hr_cd) 0
  have hψ_pos : ∀ s, 0 < ψ s := fun s ↦ (mem_rightLightCone_iff.mp (hLC.mem_rightLightCone s)).1
  have hθ_cd : ContDiff ℝ (⊤ : ℕ∞) θ := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun s ↦ (hθ_d s).differentiableAt, ?_⟩
    rw [show deriv θ = fun s ↦ (ψ s)⁻¹ from funext fun s ↦ (hθ_d s).deriv]
    exact hψ_cd.inv fun s ↦ (hψ_pos s).ne'
  refine ⟨ψ, θ, hψ_cd, hθ_cd, hψ_pos, fun s ↦ ?_, hθ_d⟩
  rw [hpol s]; ext i; rcases fin3_cases i with rfl | rfl | rfl <;>
    simp only [Pi.smul_apply, smul_eq_mul, lightConePolar_zero, lightConePolar_one,
      lightConePolar_two, mul_one, one_mul, ψ]

/-- Polar angle representation of the action of a proper orthochronous Lorentz matrix `M` on the
unit light-cone circle `φ ↦ vec3 1 (cos φ) (sin φ)`, with winding number `≥ 1`. -/
private lemma lorentz_circle_lift {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : IsProperOrthochronousLorentz M) :
    ∃ (R α : ℝ → ℝ) (k : ℕ), 1 ≤ k ∧
      (∀ φ, 0 < R φ) ∧
      (∀ φ, HasDerivAt α ((R φ)⁻¹) φ) ∧
      (∀ φ, M.mulVec (lightConePolar 1 φ) = R φ • lightConePolar 1 (α φ)) ∧
      (∀ φ, α (φ + 2 * π) - α φ = 2 * π * (k : ℝ)) := by
  let u : ℝ → Fin 3 → ℝ := fun φ ↦ lightConePolar 1 φ
  let u' : ℝ → Fin 3 → ℝ := fun φ ↦ vec3 0 (-sin φ) (cos φ)
  have hu_d : ∀ φ, HasDerivAt u (u' φ) φ := fun φ ↦
    (hasDerivAt_lightConePolar_theta 1 φ).congr_deriv
      (by ext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp [u', polarCoordVec_apply])
  have hcr_u : ∀ φ, lorentzCross3 (u φ) (u' φ) = -u φ := fun φ ↦ by
    have hsc := sin_sq_add_cos_sq φ
    ext i; rcases fin3_cases i with rfl | rfl | rfl <;>
      simp [u, u', lorentzCross3_zero, lorentzCross3_one, lorentzCross3_two,
        lightConePolar_zero, lightConePolar_one, lightConePolar_two]
    linarith only [hsc]
  let f : ℝ → Fin 3 → ℝ := fun φ ↦ M.mulVec (u φ)
  let f' : ℝ → Fin 3 → ℝ := fun φ ↦ M.mulVec (u' φ)
  obtain ⟨α, hα_d, hpol⟩ := polarLift_of_cross (fun φ ↦ hasDerivAt_mulVec M (hu_d φ))
    (fun φ ↦ hM.preserves_cone _ (lightConePolar_mem_rightLightCone one_pos φ))
    (fun φ ↦ by rw [← hM.preserves_cross, hcr_u φ, Matrix.mulVec_neg])
  let R : ℝ → ℝ := fun φ ↦ f φ 0
  have hR_pos : ∀ φ, 0 < R φ := fun φ ↦
    (mem_rightLightCone_iff.mp
      (hM.preserves_cone _ (lightConePolar_mem_rightLightCone one_pos φ))).1
  have hu_per : ∀ φ, u (φ + 2 * π) = u φ := fun φ ↦ by
    ext i; rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [u, lightConePolar_zero, lightConePolar_one, lightConePolar_two, cos_add_two_pi,
        sin_add_two_pi]
  have hR_per : Function.Periodic R (2 * π) := fun φ ↦ by simp only [R, f, hu_per φ]
  have hα_per_diff : ∀ φ, α (φ + 2 * π) - α φ = α (2 * π) - α 0 := fun φ ↦ by
    have hd : ∀ t, HasDerivAt (fun s ↦ α (s + 2 * π) - α s) 0 t := fun t ↦ by
      convert ((hα_d (t + 2 * π)).comp_add_const t (2 * π)).sub (hα_d t) using 1
      rw [hu_per t, sub_self]
    have hc := is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt)
      (fun t ↦ (hd t).deriv) φ 0
    simpa only [zero_add] using hc
  have hcos_eq : cos (α (2 * π) - α 0) = 1 := by
    have hfe : M.mulVec (u (2 * π)) = M.mulVec (u 0) := by
      rw [show (2 * π : ℝ) = 0 + 2 * π by ring, hu_per]
    have hf2 := hpol (2 * π)
    rw [hfe] at hf2
    have heq : R 0 • lightConePolar 1 (α (2 * π)) = R 0 • lightConePolar 1 (α 0) :=
      hf2.symm.trans (hpol 0)
    have h1 := congrArg (fun x : Fin 3 → ℝ ↦ x 1) heq
    have h2 := congrArg (fun x : Fin 3 → ℝ ↦ x 2) heq
    simp only [Pi.smul_apply, smul_eq_mul, lightConePolar_one, lightConePolar_two, one_mul] at h1 h2
    have hc : cos (α (2 * π)) = cos (α 0) := mul_left_cancel₀ (hR_pos 0).ne' h1
    have hs : sin (α (2 * π)) = sin (α 0) := mul_left_cancel₀ (hR_pos 0).ne' h2
    rw [cos_sub, hc, hs]; simpa only [sq] using cos_sq_add_sin_sq (α 0)
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp hcos_eq
  have hα_mono : StrictMono α :=
    strictMono_of_deriv_pos fun φ ↦ by rw [(hα_d φ).deriv]; exact inv_pos.mpr (hR_pos φ)
  have hα_pos : 0 < α (2 * π) - α 0 := sub_pos.mpr (hα_mono two_pi_pos)
  have hk_pos : (0 : ℤ) < k := by
    have hk' : (0 : ℝ) < (k : ℝ) := by nlinarith only [hα_pos, hk, pi_pos]
    exact_mod_cast hk'
  lift k to ℕ using hk_pos.le
  push_cast at hk
  exact ⟨R, α, k, by omega, hR_pos, hα_d, hpol, fun φ ↦ by rw [hα_per_diff φ, ← hk]; ring⟩

/-- Over a period `L > 0` of a closed light-cone curve `r`, any two polar lifts of `r` and
`M *ᵥ r` (for proper orthochronous Lorentz `M`) have the same integer rotation index `p ≥ 1`. -/
private lemma polarLift_lorentz_period_angle {L : ℝ} {r : ℝ → Fin 3 → ℝ}
    {ψ θ ψ₁ θ₁ : ℝ → ℝ} {M : Matrix (Fin 3) (Fin 3) ℝ} (hL : 0 < L)
    (hM : IsProperOrthochronousLorentz M) (hLift : HasPolarLift r ψ θ)
    (hLift₁ : HasPolarLift (fun s ↦ M.mulVec (r s)) ψ₁ θ₁) (hper : Function.Periodic r L) :
    ∃ p : ℕ, 1 ≤ p ∧ (∀ s, θ (s + L) - θ s = 2 * π * (p : ℝ)) ∧
      (∀ s, θ₁ (s + L) - θ₁ s = 2 * π * (p : ℝ)) := by
  have hper_ψ : Function.Periodic ψ L := fun s ↦ by
    simpa [hLift.eq_polar] using congrArg (fun x : Fin 3 → ℝ ↦ x 0) (hper s)
  have hθ_const : ∀ s, θ (s + L) - θ s = θ L - θ 0 := fun s ↦ by
    have hd : ∀ t, HasDerivAt (fun x ↦ θ (x + L) - θ x) 0 t := fun t ↦ by
      convert ((hLift.hasDerivAt_θ (t + L)).comp_add_const t L).sub (hLift.hasDerivAt_θ t) using 1
      rw [hper_ψ t, sub_self]
    have hc := is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt)
      (fun t ↦ (hd t).deriv) s 0
    simpa only [zero_add] using hc
  have hcos_θ : cos (θ L - θ 0) = 1 := by
    have h0 := hper 0; rw [zero_add, hLift.eq_polar L, hLift.eq_polar 0,
      show ψ L = ψ 0 by simpa using hper_ψ 0] at h0
    have h1 := congrArg (fun x : Fin 3 → ℝ ↦ x 1) h0
    have h2 := congrArg (fun x : Fin 3 → ℝ ↦ x 2) h0
    simp only [lightConePolar_one, lightConePolar_two] at h1 h2
    have hc : cos (θ L) = cos (θ 0) := mul_left_cancel₀ (hLift.ψ_pos 0).ne' h1
    have hs : sin (θ L) = sin (θ 0) := mul_left_cancel₀ (hLift.ψ_pos 0).ne' h2
    rw [cos_sub, hc, hs]; simpa only [sq] using cos_sq_add_sin_sq (θ 0)
  obtain ⟨p, hp⟩ := (Real.cos_eq_one_iff _).mp hcos_θ
  have hθ_mono : StrictMono θ :=
    strictMono_of_deriv_pos fun s ↦ by
      rw [(hLift.hasDerivAt_θ s).deriv]; exact inv_pos.mpr (hLift.ψ_pos s)
  have hp_pos : (0 : ℤ) < p := by
    have : (0 : ℝ) < (p : ℝ) := by nlinarith only [hp, pi_pos, hθ_mono hL]
    exact_mod_cast this
  lift p to ℕ using hp_pos.le
  push_cast at hp
  have hp1 : 1 ≤ p := by omega
  have hθ_inc : ∀ s, θ (s + L) - θ s = 2 * π * (p : ℝ) := fun s ↦ by
    rw [hθ_const s, ← hp]; ring
  obtain ⟨R, α, k, _, hR_pos, hα_d, hpol_M, hα_per⟩ := lorentz_circle_lift hM
  obtain ⟨M_inv, hMinv, _, hinvM⟩ := hM.exists_inv
  obtain ⟨R_inv, β, m, _, hRinv_pos, hβ_d, hpol_Minv, hβ_per⟩ := lorentz_circle_lift hMinv
  have hRR : ∀ φ, R_inv (α φ) * R φ = 1 := fun φ ↦ by
    have h1 : lightConePolar 1 φ = (R φ * R_inv (α φ)) • lightConePolar 1 (β (α φ)) := by
      calc lightConePolar 1 φ
          = (M_inv * M).mulVec (lightConePolar 1 φ) := by rw [hinvM, Matrix.one_mulVec]
        _ = M_inv.mulVec (M.mulVec (lightConePolar 1 φ)) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = M_inv.mulVec (R φ • lightConePolar 1 (α φ)) := by rw [hpol_M φ]
        _ = R φ • M_inv.mulVec (lightConePolar 1 (α φ)) := Matrix.mulVec_smul _ _ _
        _ = R φ • (R_inv (α φ) • lightConePolar 1 (β (α φ))) := by rw [hpol_Minv (α φ)]
        _ = (R φ * R_inv (α φ)) • lightConePolar 1 (β (α φ)) := smul_smul _ _ _
    have h0 := congrArg (fun x : Fin 3 → ℝ ↦ x 0) h1
    simp only [lightConePolar_zero, Pi.smul_apply, smul_eq_mul] at h0
    linarith only [h0]
  have hβα : ∀ φ, β (α φ) - β (α 0) = φ := fun φ ↦ by
    have hd : ∀ t, HasDerivAt (fun x ↦ β (α x) - x) 0 t := fun t ↦ by
      refine (((hβ_d (α t)).comp t (hα_d t)).sub (hasDerivAt_id t)).congr_deriv ?_
      rw [← mul_inv, hRR t, inv_one, sub_self]
    have hc := is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt)
      (fun t ↦ (hd t).deriv) φ 0
    simp only [sub_zero] at hc; linarith only [hc]
  have hα_nat : ∀ (n : ℕ) (φ : ℝ), α (φ + 2 * π * (n : ℝ)) = α φ + 2 * π * (k * n : ℕ) := by
    intro n φ; induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, sub_eq_iff_eq_add.mp (hα_per _), ih,
        Nat.mul_succ]; push_cast; ring
  have hβ_nat : ∀ (n : ℕ) (φ : ℝ), β (φ + 2 * π * (n : ℝ)) = β φ + 2 * π * (m * n : ℕ) := by
    intro n φ; induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, sub_eq_iff_eq_add.mp (hβ_per _), ih,
        Nat.mul_succ]; push_cast; ring
  have hk_eq1 : k = 1 := by
    have h2π := hβα (2 * π)
    have hα2π : α (2 * π) = α 0 + 2 * π * (k : ℝ) := by
      have := hα_per 0; rw [zero_add] at this; linarith only [this]
    have hmk : 2 * π * ((m * k : ℕ) : ℝ) = 2 * π * 1 := by
      have h := hβ_nat k (α 0); rw [← hα2π] at h; linarith only [h, h2π]
    have hmk' : ((m * k : ℕ) : ℝ) = 1 := mul_left_cancel₀ two_pi_pos.ne' hmk
    have hmk_nat : m * k = 1 := by exact_mod_cast hmk'
    exact Nat.eq_one_of_mul_eq_one_left hmk_nat
  have hψ₁_eq : ∀ s, ψ₁ s = ψ s * R (θ s) := fun s ↦ by
    have h1 : M.mulVec (r s) = (ψ s * R (θ s)) • lightConePolar 1 (α (θ s)) := by
      have hpolar : r s = ψ s • lightConePolar 1 (θ s) := by
        rw [hLift.eq_polar s]; ext i; rcases fin3_cases i with rfl | rfl | rfl <;>
          simp [lightConePolar_zero, lightConePolar_one, lightConePolar_two]
      rw [hpolar, Matrix.mulVec_smul, hpol_M (θ s), smul_smul]
    have h0 := congrArg (fun x : Fin 3 → ℝ ↦ x 0) h1
    rw [hLift₁.eq_polar s] at h0
    simp only [lightConePolar_zero, Pi.smul_apply, smul_eq_mul, mul_one] at h0; exact h0
  have hθ₁_diff : ∀ s, θ₁ s - α (θ s) = θ₁ 0 - α (θ 0) := fun s ↦ by
    have hd : ∀ t, HasDerivAt (fun x ↦ θ₁ x - α (θ x)) 0 t := fun t ↦ by
      refine ((hLift₁.hasDerivAt_θ t).sub
        ((hα_d (θ t)).comp t (hLift.hasDerivAt_θ t))).congr_deriv ?_
      rw [hψ₁_eq t, _root_.mul_inv_rev]; ring
    exact is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) s 0
  refine ⟨p, hp1, hθ_inc, fun s ↦ ?_⟩
  have h1 := hθ₁_diff (s + L); have h0 := hθ₁_diff s
  have hα_step := hα_nat p (θ s); rw [hk_eq1, one_mul] at hα_step
  rw [show θ (s + L) = θ s + 2 * π * (p : ℝ) by linarith only [hθ_inc s], hα_step] at h1
  linarith only [h1, h0]

/-! ### 3. Theorem 1.3: Complete classification and converse existence of closed solitons -/

/-- Theorem 1.3 (`cfc250204.tex:316-323`), classification direction: every closed soliton
`(L, r, T, Y, kg, ψ, θ)` on `LC*` is either:
1. a planar ellipse (`kg ≡ c < 0`, lying in a pseudo-plane `P(v, 1)` with `v` time-like); or
2. a non-planar closed soliton `x_{p,q}` closing up in `q ≥ 2` fundamental periods `T₀ > 0` of
   `kg` (`L = q * T₀`) with coprime rotation index `p ≥ 1` (`θ(s + L) - θ(s) = 2 π p`)
   satisfying `√(2 / 3) < p / q < 1`. -/
theorem closed_soliton_classification {L : ℝ} {r T Y : ℝ → Fin 3 → ℝ} {kg ψ θ : ℝ → ℝ}
    (hClosed : IsClosedLightConeSoliton L r T Y kg ψ θ) :
    ((∃ c : ℝ, c < 0 ∧ ∀ s, kg s = c) ∧
      ∃ v : Fin 3 → ℝ, IsTimelikeMinkowski v ∧ ∀ s, r s ∈ pseudoPlane v 1) ∨
    (∃ (p q : ℕ) (T₀ : ℝ), 1 ≤ p ∧ 2 ≤ q ∧ Nat.Coprime p q ∧ 0 < T₀ ∧
      L = (q : ℝ) * T₀ ∧
      IsLeast {P | 0 < P ∧ Function.Periodic kg P} T₀ ∧
      (∀ s, θ (s + L) - θ s = 2 * π * (p : ℝ)) ∧
      √(2 / 3) < (p : ℝ) / q ∧ (p : ℝ) / q < 1) := by
  obtain ⟨v, hAxis⟩ := hClosed.soliton.exists_axis
  by_cases hconst : ∃ c, ∀ s, kg s = c
  · rcases hconst with ⟨c, hc⟩
    obtain ⟨hc_neg, hu, _⟩ := closed_const_kg_axis_timelike hClosed hc hAxis
    exact Or.inl ⟨⟨c, hc_neg, hc⟩, hu⟩
  · right
    have hLC := hClosed.soliton.frenet; have hLift := hClosed.polar
    have hCD3 : ContDiff ℝ 3 kg := hClosed.soliton.contDiff_kg.of_le (by simp)
    obtain ⟨hv_tl, hμ_pos, lam, hODE⟩ := closed_soliton_axis_timelike hClosed hAxis
    set μ : ℝ := -lorentzInner3 v v
    obtain ⟨hvr, _, _, _, _⟩ := hLift.soliton_axis_conservation hLC hCD3 hAxis
    have hper_kg : Function.Periodic kg L := fun s ↦ by
      rw [← hvr (s + L), ← hvr s, hClosed.periodic_r s]
    obtain ⟨hroots, s₀, hshift⟩ :=
      exists_translate_jacobiSolitonCurvature_of_periodic hODE hClosed.length_pos hper_kg hconst
    set x₁ := cubicRoot1 lam μ; set x₂ := cubicRoot2 lam μ; set x₃ := cubicRoot3 lam μ
    set T₀ := solitonPeriod x₁ x₂ x₃
    have h12 := cubicRoot1_lt_cubicRoot2 hroots; have h23 := cubicRoot2_lt_cubicRoot3 hroots
    have hleast_j := isLeast_jacobiSolitonCurvature_period h12 h23
    have hleast_kg : IsLeast {P | 0 < P ∧ Function.Periodic kg P} T₀ := by
      refine ⟨⟨hleast_j.1.1, fun s ↦ ?_⟩, fun P hP ↦ ?_⟩
      · rw [hshift (s + T₀), hshift s, show s + T₀ - s₀ = (s - s₀) + T₀ by ring,
          hleast_j.1.2 (s - s₀)]
      · refine hleast_j.2 ⟨hP.1, fun s ↦ ?_⟩
        have h := hP.2 (s + s₀)
        rw [hshift (s + s₀ + P), hshift (s + s₀)] at h
        simpa only [show s + s₀ + P - s₀ = s + P by ring, add_sub_cancel_right] using h
    obtain ⟨q, hq1, hLqT⟩ := period_nat_mul_of_isLeast hleast_kg hClosed.length_pos hper_kg
    obtain ⟨M, c, hM_lor, hc_ne, hc_sq, _, _, hMv⟩ := exists_lorentz_align_timelike hv_tl
    obtain ⟨M_inv, _, _, hinvM⟩ := hM_lor.exists_inv
    let r₁ := fun s ↦ M.mulVec (r s); let T₁ := fun s ↦ M.mulVec (T s)
    let Y₁ := fun s ↦ M.mulVec (Y s)
    have hLC₁ : HasLightConeFrenet r₁ T₁ Y₁ kg := hM_lor.hasLightConeFrenet hLC
    have hr₁_cd : ContDiff ℝ (⊤ : ℕ∞) r₁ := contDiff_mulVec M hClosed.soliton.contDiff_r
    have hCross₁ : ∀ s, lorentzCross3 (r₁ s) (T₁ s) = -r₁ s := fun s ↦ by
      rw [← hM_lor.preserves_cross, (hLift.frame_cross hLC s).1, Matrix.mulVec_neg]
    obtain ⟨ψ₁, θ₁, hLift₁⟩ := exists_polarLift_of_frenet hr₁_cd hLC₁ hCross₁
    have hAxis₁ : ∀ s, deriv kg s • r₁ s - kg s • T₁ s =
        lorentzCross3 (c • vec3 1 0 0) (r₁ s) := fun s ↦ by
      have hsc : vec3 c 0 0 = c • vec3 1 0 0 := by
        ext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp
      simpa only [hMv, hsc] using hM_lor.soliton_axis hAxis s
    obtain ⟨_, _, _, hψ₁_eq, _⟩ := timelike_soliton_axis_pos_of_periodic hc_ne hClosed.length_pos
      hLift₁ hLC₁ hCD3 hper_kg hAxis₁
    have hc_sq' : c ^ 2 = μ := hc_sq
    have hψ₁_mu : ∀ s, ψ₁ s = -kg s / √μ := fun s ↦ by rw [← hc_sq']; exact hψ₁_eq s
    obtain ⟨_, hθ₁_inc, hr₁_rot, _⟩ := timelike_soliton_progressionAngle hμ_pos hClosed.length_pos
      hLift₁ hODE hper_kg hconst hψ₁_mu
    obtain ⟨p, hp1, hθ_inc, hθ₁_L⟩ :=
      polarLift_lorentz_period_angle hClosed.length_pos hM_lor hLift hLift₁ hClosed.periodic_r
    have hθ₁_iter : ∀ (n : ℕ) (s : ℝ),
        θ₁ (s + (n : ℝ) * T₀) - θ₁ s = (n : ℝ) * progressionAngle lam μ := by
      intro n s; induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc,
          show θ₁ (s + (n : ℝ) * T₀ + T₀) - θ₁ s =
            (θ₁ (s + (n : ℝ) * T₀ + T₀) - θ₁ (s + (n : ℝ) * T₀)) +
            (θ₁ (s + (n : ℝ) * T₀) - θ₁ s) by ring,
          hθ₁_inc, ih]; ring
    have hprog_eq : progressionAngle lam μ = 2 * π * ((p : ℝ) / q) := by
      have h1 := hθ₁_L 0; have h2 := hθ₁_iter q 0; rw [← hLqT] at h2
      have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
      field_simp [hq_pos.ne']; linarith only [h1, h2]
    obtain ⟨hprog_lo, hprog_hi⟩ := progressionAngle_mem_Ioo hμ_pos hroots
    have hratio_lo : √(2 / 3) < (p : ℝ) / q := by
      rw [hprog_eq] at hprog_lo
      exact (mul_lt_mul_iff_right₀ two_pi_pos).mp (by linarith only [hprog_lo])
    have hratio_hi : (p : ℝ) / q < 1 := by
      rw [hprog_eq] at hprog_hi; nlinarith only [hprog_hi, pi_pos]
    have hq2 : 2 ≤ q := by
      by_contra hlt; have hq_eq1 : q = 1 := by omega
      rw [hq_eq1, Nat.cast_one, div_one] at hratio_lo hratio_hi
      have hp_ge1 : (1 : ℝ) ≤ p := by exact_mod_cast hp1
      linarith only [hratio_hi, hp_ge1]
    have hcop : Nat.Coprime p q := by
      by_contra hncop
      set d := Nat.gcd p q
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left q hp1
      have hd_gt1 : 1 < d := by by_contra hle; exact hncop (by rw [Nat.Coprime]; omega)
      set p' := p / d; set q' := q / d
      have hp_eq : p = d * p' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)).symm
      have hq_eq : q = d * q' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)).symm
      have hq'_pos : 0 < q' := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right p q)) hd_pos
      have hq'_lt : q' < q := by rw [hq_eq]; exact lt_mul_of_one_lt_left hq'_pos hd_gt1
      set L' := (q' : ℝ) * T₀
      have hL'_pos : 0 < L' := mul_pos (Nat.cast_pos.mpr hq'_pos) hleast_kg.1.1
      have hL'_lt : L' < L := by
        rw [hLqT]; exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hq'_lt) hleast_kg.1.1
      have hr₁_iter : ∀ (n : ℕ) (s : ℝ),
          r₁ (s + (n : ℝ) * T₀) =
            (timelikeRotMatrix ((n : ℝ) * progressionAngle lam μ)).mulVec (r₁ s) := by
        intro n s; induction n with
        | zero => simp
        | succ n ih =>
          rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hr₁_rot, ih,
            timelikeRotMatrix_mulVec_mulVec]; ring_nf
      have hper_r₁ : Function.Periodic r₁ L' := fun s ↦ by
        have hang : (q' : ℝ) * progressionAngle lam μ = 2 * π * (p' : ℝ) := by
          rw [hprog_eq, hp_eq, hq_eq]; push_cast
          have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd_pos).ne'
          have hq'_ne : (q' : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq'_pos).ne'
          field_simp [hd_ne, hq'_ne]
        rw [show L' = (q' : ℝ) * T₀ from rfl, hr₁_iter q' s, hang,
          timelikeRotMatrix_two_pi_mul_nat p', Matrix.one_mulVec]
      have hper_rL' : Function.Periodic r L' := fun s ↦ by
        calc r (s + L') = (M_inv * M).mulVec (r (s + L')) := by rw [hinvM, Matrix.one_mulVec]
          _ = M_inv.mulVec (r₁ (s + L')) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = M_inv.mulVec (r₁ s) := by rw [hper_r₁ s]
          _ = (M_inv * M).mulVec (r s) := Matrix.mulVec_mulVec _ _ _
          _ = r s := by rw [hinvM, Matrix.one_mulVec]
      linarith only [hL'_lt, hClosed.minimal_period_r L' hL'_pos hper_rL']
    exact ⟨p, q, T₀, hp1, hq2, hcop, hleast_kg.1.1, hLqT, hleast_kg, hθ_inc, hratio_lo, hratio_hi⟩

/-- Theorem 1.3 (`cfc250204.tex:316-323`), converse existence direction: for every coprime pair
`(p, q)` of positive integers satisfying `√(2 / 3) < p / q < 1` and every `μ > 0`, there exists a
closed non-planar light-cone soliton `IsClosedLightConeSoliton (q * T₀) r T Y kg ψ θ` of rotation
index `p` closing up in `q` fundamental periods `T₀` of its curvature `kg`. -/
theorem exists_closed_timelike_soliton_pq {p q : ℕ} {μ : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hcop : Nat.Coprime p q) (hμ : 0 < μ) (hlo : √(2 / 3) < (p : ℝ) / q)
    (hhi : (p : ℝ) / q < 1) :
    ∃ (lam T₀ : ℝ) (r T Y : ℝ → Fin 3 → ℝ) (kg ψ θ : ℝ → ℝ),
      HasThreeRealCubicRoots lam μ ∧
      0 < T₀ ∧
      IsLeast {P | 0 < P ∧ Function.Periodic kg P} T₀ ∧
      IsClosedLightConeSoliton ((q : ℝ) * T₀) r T Y kg ψ θ ∧
      (∀ s, θ (s + (q : ℝ) * T₀) - θ s = 2 * π * (p : ℝ)) ∧
      ¬ ∃ c : ℝ, ∀ s, kg s = c := by
  set α : ℝ := 2 * π * ((p : ℝ) / q)
  have hα1 : 2 * √(2 / 3) * π < α := by
    have := mul_lt_mul_of_pos_left hlo two_pi_pos; dsimp only [α]; linarith only [this]
  have hα2 : α < 2 * π := by
    have := mul_lt_mul_of_pos_left hhi two_pi_pos; dsimp only [α]; linarith only [this]
  obtain ⟨lam, ⟨hroots, hprog⟩, _⟩ := existsUnique_lam_of_progressionAngle_mem_Ioo hμ hα1 hα2
  set kg := timelikeSolitonKg lam μ
  set ψ := timelikeSolitonPsi lam μ
  set θ := timelikeSolitonTheta lam μ
  set r := timelikeSolitonCurve lam μ
  let T_vec : ℝ → Fin 3 → ℝ := fun s ↦
    vec3 (deriv ψ s) (deriv ψ s * cos (θ s) - sin (θ s)) (deriv ψ s * sin (θ s) + cos (θ s))
  let Y_vec : ℝ → Fin 3 → ℝ := fun s ↦
    (2 * ψ s)⁻¹ • vec3 (-(1 + deriv ψ s ^ 2))
      ((1 - deriv ψ s ^ 2) * cos (θ s) + 2 * deriv ψ s * sin (θ s))
      (-(2 * deriv ψ s) * cos (θ s) + (1 - deriv ψ s ^ 2) * sin (θ s))
  set T₀ := solitonPeriod (cubicRoot1 lam μ) (cubicRoot2 lam μ) (cubicRoot3 lam μ)
  obtain ⟨hLift, hLC, hSol, hAxis, hθ_inc, hr_rot, hθ0, _, _, _⟩ :=
    timelikeSoliton_exists_global hμ hroots
  have h12 := cubicRoot1_lt_cubicRoot2 hroots; have h23 := cubicRoot2_lt_cubicRoot3 hroots
  have hT₀ : 0 < T₀ := solitonPeriod_pos h12 h23
  have hleast_kg : IsLeast {P | 0 < P ∧ Function.Periodic kg P} T₀ := by
    simpa only [kg, timelikeSolitonKg_def, T₀] using isLeast_jacobiSolitonCurvature_period h12 h23
  have hθ_iter : ∀ (n : ℕ) (s : ℝ),
      θ (s + (n : ℝ) * T₀) - θ s = (n : ℝ) * progressionAngle lam μ := by
    intro n s; induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc,
        show θ (s + (n : ℝ) * T₀ + T₀) - θ s =
          (θ (s + (n : ℝ) * T₀ + T₀) - θ (s + (n : ℝ) * T₀)) +
          (θ (s + (n : ℝ) * T₀) - θ s) by ring,
        hθ_inc, ih]; ring
  have hr_iter : ∀ (n : ℕ) (s : ℝ),
      r (s + (n : ℝ) * T₀) =
        (timelikeRotMatrix ((n : ℝ) * progressionAngle lam μ)).mulVec (r s) := by
    intro n s; induction n with
    | zero => simp
    | succ n ih =>
      dsimp only [r] at *
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hr_rot, ih,
        timelikeRotMatrix_mulVec_mulVec]; ring_nf
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hθ_q : ∀ s, θ (s + (q : ℝ) * T₀) - θ s = 2 * π * (p : ℝ) := fun s ↦ by
    rw [hθ_iter q s, hprog]; dsimp only [α]; field_simp [hq_pos.ne']
  have hper_r : Function.Periodic r ((q : ℝ) * T₀) := fun s ↦ by
    have hq_prog : (q : ℝ) * progressionAngle lam μ = 2 * π * (p : ℝ) := by
      rw [hprog]; dsimp only [α]; field_simp [hq_pos.ne']
    rw [hr_iter q s, hq_prog, timelikeRotMatrix_two_pi_mul_nat p, Matrix.one_mulVec]
  have hmin_r : ∀ L' : ℝ, 0 < L' → Function.Periodic r L' → (q : ℝ) * T₀ ≤ L' := by
    intro L' hL' hper'
    have hvr := (hLift.soliton_axis_conservation hLC (hSol.contDiff_kg.of_le (by simp)) hAxis).1
    have hper_kg' : Function.Periodic kg L' := fun s ↦ by
      dsimp only [kg]; rw [← hvr (s + L'), ← hvr s]; exact congrArg (lorentzInner3 _) (hper' s)
    obtain ⟨m, hm1, hL'm⟩ := period_nat_mul_of_isLeast hleast_kg hL' hper_kg'
    have hr0' : r (0 + (m : ℝ) * T₀) = r 0 := by
      have h := hper' 0; rw [hL'm] at h; exact h
    rw [hr_iter m 0] at hr0'
    have hr0_pol : r 0 = vec3 (ψ 0) (ψ 0) 0 := by
      dsimp only [r, ψ]; rw [hLift.eq_polar 0, hθ0]
      ext i; rcases fin3_cases i with rfl | rfl | rfl <;>
        simp [lightConePolar_zero, lightConePolar_one, lightConePolar_two]
    rw [hr0_pol, timelikeRotMatrix_mulVec] at hr0'
    have hcos1 : cos ((m : ℝ) * progressionAngle lam μ) = 1 := by
      have h1 := congrArg (fun x : Fin 3 → ℝ ↦ x 1) hr0'
      simp only [vec3_one, vec3_two, mul_zero, sub_zero] at h1
      exact mul_right_cancel₀ (hLift.ψ_pos 0).ne' (by dsimp only [ψ] at h1; linarith only [h1])
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp hcos1
    have hk_pos : (0 : ℤ) < k := by
      have hprog_pos : 0 < progressionAngle lam μ := by
        rw [hprog]; exact mul_pos two_pi_pos (div_pos (Nat.cast_pos.mpr hp) hq_pos)
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
      have : (0 : ℝ) < (k : ℝ) := by nlinarith only [hk, hprog_pos, hm_pos, pi_pos]
      exact_mod_cast this
    lift k to ℕ using hk_pos.le
    have hmk_nat : m * p = k * q := by
      have hprog' : progressionAngle lam μ = 2 * π * ((p : ℝ) / q) := hprog
      have h1 : (m : ℝ) * (2 * π * ((p : ℝ) / q)) = (k : ℝ) * (2 * π) := by
        rw [← hprog']; exact hk.symm
      have h2 : (m : ℝ) * p = (k : ℝ) * q := by
        have := congrArg (· * (q : ℝ)) h1
        field_simp [hq_pos.ne'] at this; linarith only [this]
      exact_mod_cast h2
    have hq_dvd : q ∣ m := hcop.symm.dvd_of_dvd_mul_right ⟨k, by linarith only [hmk_nat]⟩
    have hqm : q ≤ m := Nat.le_of_dvd hm1 hq_dvd
    rw [hL'm]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hqm) hT₀.le
  have hnc_kg : ¬ ∃ c : ℝ, ∀ s, kg s = c := by
    rintro ⟨c, hc⟩
    have h0 := hc 0; have h2 := hc (T₀ / 2)
    simp only [kg, timelikeSolitonKg_apply, jacobiSolitonCurvature_zero] at h0
    have hh := jacobiSolitonCurvature_half_period h12 h23
    simp only [kg, timelikeSolitonKg_apply, T₀] at h2
    linarith only [h0, h2, hh, cubicRoot1_lt_cubicRoot2 hroots]
  exact ⟨lam, T₀, r, T_vec, Y_vec, kg, ψ, θ, hroots, hT₀, hleast_kg,
    ⟨mul_pos hq_pos hT₀, hSol, hLift, hper_r, hmin_r⟩, hθ_q, hnc_kg⟩

end Papers.arxiv_2502_06035
