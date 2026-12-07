module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shifan Kang, Bingsong Long, Hairong Yuan,
   "Hypersonic similarity law for steady compressible Euler flows past slender bodies within the
   framework of Radon measure solutions", arXiv:2508.16909, https://arxiv.org/abs/2508.16909.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/
public import Papers.arxiv_2508_16909.ConeSolutions
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
/-! # Axisymmetric Slender-Cone Source Discrepancy Witnesses
Concrete real-carrier witnesses and sharp comparisons for the five compiled axisymmetric-cone
discrepancies in `arXiv:2508.16909v2` (`Main-v6.tex`, §§4.1, 4.3, 4.4) under standard Lean axioms,
satisfying all standing physical and geometric assumptions (`1 < γ`, `0 < K`, `0 < τ`, `0 < ρ_inf`,
`0 < u_inf`, `ContDiffOn ℝ 2 f (Ici 0)`, `f 0 = 0`, `∀ x ≥ 0, 0 < bSlope f x`):
1. `not_strict_pos_cone_hsd_at_zero` (`Main-v6.tex:1474`, `\label{existence condition Problem B'}`).
2. `counterexample_cone_slip_3d_printed` (`Main-v6.tex:952, 1300`, `\label{slipcondition 3D}`,
   `\label{3.35}`).
3. `counterexample_cone_wp_sign` (`Main-v6.tex:1225`, `\label{existence condition problem A'}`).
4. `counterexample_cone_euler_printed_hoop` (`Main-v6.tex:1214, 1248`).
5. `counterexample_cone_hsd_printed_hoop` (`Main-v6.tex:1462, 1485`). -/
@[expose] public section
noncomputable section
namespace Papers.arxiv_2508_16909
open Filter MeasureTheory Set Topology LocallyFiniteSignedMeasure
open scoped ContDiff ENNReal NNReal
/-! ### 1. Straight-cone calculus and HSD apex strict-inequality witness -/
private lemma bSlope_id_Ici {x : ℝ} (hx : 0 ≤ x) : bSlope id x = 1 := by
  rw [bSlope_def]; exact (hasDerivWithinAt_id x (Ici 0)).derivWithin (uniqueDiffOn_Ici 0 x hx)
private lemma bCurv_id_Ici {x : ℝ} (hx : 0 ≤ x) : bCurv id x = 0 := by
  rw [bCurv_def, iteratedDerivWithin_succ]
  exact ((hasDerivWithinAt_const x (Ici 0) (1 : ℝ)).congr
    (fun y ht ↦ by
      rw [iteratedDerivWithin_one]; exact derivWithin_id y (Ici 0) (uniqueDiffOn_Ici 0 y ht))
    (by
      rw [iteratedDerivWithin_one]; exact derivWithin_id x (Ici 0) (uniqueDiffOn_Ici 0 x hx)))
    |>.derivWithin (uniqueDiffOn_Ici 0 x hx)
private lemma coneM_id_Ici (τ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    coneM τ id x = x ^ 2 / (2 * √(1 + τ ^ 2)) := by
  have heq : EqOn (fun t ↦ id t * bSlope id t / √(1 + τ ^ 2 * bSlope id t ^ 2))
      (fun t ↦ (2 * id t * bSlope id t) / (2 * √(1 + τ ^ 2))) (uIcc 0 x) := fun t ht ↦ by
    rw [uIcc_of_le hx] at ht; simp only [id_eq, bSlope_id_Ici ht.1, one_pow, mul_one]
    field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 1 + τ ^ 2)).ne']
  have hd : ∀ t ∈ Ioo 0 x, HasDerivWithinAt (fun s : ℝ ↦ s ^ 2 / (2 * √(1 + τ ^ 2)))
      ((2 * id t * bSlope id t) / (2 * √(1 + τ ^ 2))) (Ioi t) t := fun t ht ↦ by
    simp only [id_eq, bSlope_id_Ici ht.1.le, mul_one]
    exact (((hasDerivAt_pow 2 t).div_const (2 * √(1 + τ ^ 2))).congr_deriv
      (by norm_num)).hasDerivWithinAt
  have hcont : Continuous (fun t : ℝ ↦ (2 * id t * (1 : ℝ)) / (2 * √(1 + τ ^ 2))) := by fun_prop
  have hint : IntervalIntegrable (fun t ↦ (2 * id t * bSlope id t) / (2 * √(1 + τ ^ 2)))
      volume 0 x := (hcont.continuousOn.congr fun t ht ↦ by
        rw [uIcc_of_le hx] at ht; simp [bSlope_id_Ici ht.1]).intervalIntegrable
  rw [coneM_def, intervalIntegral.integral_congr heq,
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx
      ((continuous_pow 2).div_const _).continuousOn hd hint]; ring
private lemma coneBoundaryU_id_Ici (τ u_inf : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    coneBoundaryU τ u_inf id x = u_inf / (1 + τ ^ 2) := by
  rw [coneBoundaryU_def]; split_ifs with h
  · obtain rfl : x = 0 := le_antisymm h hx; simp [bSlope_id_Ici le_rfl]
  · have hxp : 0 < x := not_le.mp h; have hz : 0 < 1 + τ ^ 2 := by positivity
    rw [coneM_id_Ici τ hx, bSlope_id_Ici hx]; simp only [id_eq, one_pow, mul_one]
    field_simp [hxp.ne', hz.ne', (Real.sqrt_pos.mpr hz).ne']; rw [Real.sq_sqrt hz.le]
/-- In Theorem 4.3 (`Main-v6.tex:1474`, `\label{existence condition Problem B'}`), any profile with
$f(0) = 0$ evaluates to $0$ at $\bar{x} = 0$, so strict positivity on $[0, \infty)$ fails at the
apex whereas the straight cone $f(x) = x$ satisfies the repaired $(0, \infty)$ condition, positive
wall pressure on $[0, \infty)$, and `IsConeHSDAxisymRadonSolution`. -/
theorem not_strict_pos_cone_hsd_at_zero (γ K : ℝ) {f : ℝ → ℝ} (hf0 : f 0 = 0) :
    ¬ (0 < 2 * f 0 + γ * K ^ 2 * (2 * f 0 * bSlope f 0 ^ 2 + f 0 ^ 2 * bCurv f 0)) := by simp [hf0]
theorem straight_cone_hsd_repaired_witness :
    ContDiffOn ℝ 2 (id : ℝ → ℝ) (Ici 0) ∧ (id : ℝ → ℝ) 0 = 0 ∧ (∀ x ≥ 0, 0 < bSlope id x) ∧
    ¬ (∀ x ≥ 0, 0 < 2 * id x + 2 * 1 ^ 2 *
        (2 * id x * bSlope id x ^ 2 + id x ^ 2 * bCurv id x)) ∧
    (∀ x > 0, 0 < 2 * id x + 2 * 1 ^ 2 *
        (2 * id x * bSlope id x ^ 2 + id x ^ 2 * bCurv id x)) ∧
    (∀ x ≥ 0, 0 < coneHSDWallPressure 2 1 id x) ∧
    IsConeHSDAxisymRadonSolution 2 1 id (contDiffOn_id.of_le one_le_two)
      (coneHSDVarrho id) (coneHSDU id) (coneHSDV id) (coneHSDE 2 1 id) := by
  have hp : ∀ x ≥ 0, 0 < bSlope id x := fun _ hx ↦ by rw [bSlope_id_Ici hx]; exact one_pos
  have hex : ∀ x > 0, 0 < 2 * id x + 2 * 1 ^ 2 *
      (2 * id x * bSlope id x ^ 2 + id x ^ 2 * bCurv id x) := fun x hx ↦ by
    rw [bSlope_id_Ici hx.le, bCurv_id_Ici hx.le]; simp only [id_eq]; linarith
  refine ⟨contDiffOn_id, rfl, hp, fun h ↦ not_strict_pos_cone_hsd_at_zero 2 1 rfl (h 0 le_rfl),
    hex, fun _ hx ↦ coneHSDWallPressure_pos two_pos one_pos
      (contDiffOn_id.of_le one_le_two) rfl hp hex hx,
    thm_cone_hsd_solution one_lt_two one_pos contDiffOn_id rfl hp hex⟩
/-! ### 2. Printed 3D Cartesian slip condition and $w_b^0$ exponent witness -/
/-- On the straight cone $f(x) = x$ with $\gamma = 2$, $K = 1$, $\tau = 1 / 2$, $\rho_\infty = 1$,
$u_\infty = 1$, the Theorem 4.2 Euler velocity reconstructed via `cartVelOfAxisym` satisfies
`IsConeSlip3DRepaired` (`\tau^2` factor) and `coneWb0 = \tau f' w_a^0`, yet violates the printed
single-$\tau$ Cartesian slip condition `IsConeSlip3D` (`Main-v6.tex:952`) at $(1, 1/2, 0)$
and differs from the printed single-$\tau$ $w_b^0$ formula (`Main-v6.tex:1300`). -/
theorem counterexample_cone_slip_3d_printed :
    let u_cyl := coneEulerU (1 / 2) 1 id; let v_cyl := coneEulerV (1 / 2) 1 id
    let U := cartVelOfAxisym u_cyl v_cyl
    ContDiffOn ℝ 2 (id : ℝ → ℝ) (Ici 0) ∧ (id : ℝ → ℝ) 0 = 0 ∧ (∀ x ≥ 0, 0 < bSlope id x) ∧
    IsConeEulerAxisymRadonSolution 2 1 (1 / 2) 1 1 id (contDiffOn_id.of_le one_le_two)
      (coneEulerVarrho (1 / 2) 1 id) u_cyl v_cyl (coneEulerE 2 1 (1 / 2) 1 id) ∧
    IsConeSlip3DRepaired (1 / 2) id (fun p ↦ (U p).1) (fun p ↦ (U p).2.1) (fun p ↦ (U p).2.2) ∧
    ¬ IsConeSlip3D (1 / 2) id (fun p ↦ (U p).1) (fun p ↦ (U p).2.1) (fun p ↦ (U p).2.2) ∧
    coneWb0 (1 / 2) 1 1 id 1 = (1 / 2) * bSlope id 1 * coneWa0 (1 / 2) 1 1 id 1 ∧
    (1 / 2 : ℝ) * 1 * 1 * id 1 * bSlope id 1 / (2 * √(1 + (1 / 2) ^ 2 * bSlope id 1 ^ 2)) ≠
      (1 / 2) * bSlope id 1 * coneWa0 (1 / 2) 1 1 id 1 := by
  intro u_cyl v_cyl U
  have hp : ∀ x ≥ 0, 0 < bSlope id x := fun _ hx ↦ by rw [bSlope_id_Ici hx]; exact one_pos
  have hex : ∀ x ≥ 0, 0 ≤ id x * (1 + (1 / 2) ^ 2 * bSlope id x ^ 2) ^ ((3 : ℝ) / 2) +
      2 * 1 ^ 2 * (bCurv id x * coneM (1 / 2) id x +
        √(1 + (1 / 2) ^ 2 * bSlope id x ^ 2) * id x * bSlope id x ^ 2) := fun x hx ↦ by
    rw [bSlope_id_Ici hx, bCurv_id_Ici hx]; simp only [id_eq, zero_mul, zero_add]; positivity
  refine ⟨contDiffOn_id, rfl, hp,
    thm_cone_euler_solution one_lt_two one_pos (by norm_num) one_pos
      contDiffOn_id rfl hp hex,
    isConeSlip3DRepaired_of_isConeSlipCyl (by norm_num) (fun _ hx ↦ hx)
      (isConeSlipCyl_coneEuler (1 / 2) 1 id), ?_, ?_, ?_⟩
  · intro hslip
    have hmem : ((1 : ℝ), (1 / 2 : ℝ), (0 : ℝ)) ∈ coneBoundary3D (1 / 2) id := by
      rw [mem_coneBoundary3D]; dsimp only [id]; norm_num
    have h1 := hslip 1 (1 / 2) 0 hmem; dsimp only [U] at h1
    have hr : cylRadius (1, 1 / 2, 0) = 1 / 2 := by
      rw [cylRadius_def]; dsimp only
      rw [show (1 / 2 : ℝ) ^ 2 + 0 ^ 2 = (1 / 2) ^ 2 by ring, Real.sqrt_sq (by norm_num)]
    have hbdy : ((1 : ℝ), (1 / 2 : ℝ)) ∈ coneBoundaryCyl (1 / 2) id := ⟨zero_le_one, by simp⟩
    have hdom : ((1 : ℝ), (1 / 2 : ℝ)) ∉ coneDomainCyl (1 / 2) id := fun hd ↦ hd.2.ne' hbdy.2
    have hu_val : u_cyl (1, 1 / 2) = 4 / 5 := by
      simp only [u_cyl, coneEulerU_def, indicator_of_notMem hdom, indicator_of_mem hbdy, zero_add,
        coneBoundaryU_id_Ici (1 / 2) 1 zero_le_one]; norm_num
    have hv_val : v_cyl (1, 1 / 2) = 2 / 5 := by
      simp only [v_cyl, coneEulerV_def, indicator_of_mem hbdy, coneBoundaryV_def,
        bSlope_id_Ici zero_le_one, coneBoundaryU_id_Ici (1 / 2) 1 zero_le_one]; norm_num
    have h1' : (1 / 2 : ℝ) * (cartVelOfAxisym u_cyl v_cyl (1, 1 / 2, 0)).1 * id 1 * bSlope id 1 =
        (1 / 2) * (cartVelOfAxisym u_cyl v_cyl (1, 1 / 2, 0)).2.1 +
          0 * (cartVelOfAxisym u_cyl v_cyl (1, 1 / 2, 0)).2.2 := h1
    simp only [cartVelOfAxisym_eq_div] at h1'
    rw [hr, hu_val, hv_val, bSlope_id_Ici zero_le_one, id_eq] at h1'; norm_num at h1'
  · simp only [coneWb0_def, coneWa0_def]; ring
  · rw [coneWa0_def, bSlope_id_Ici zero_le_one, id_eq]; intro heq
    have hs : 0 < √(1 + (1 / 2 : ℝ) ^ 2 * 1 ^ 2) := Real.sqrt_pos.mpr (by norm_num)
    field_simp [hs.ne'] at heq; linarith
/-! ### 3. Unparenthesized Euler cone wall-pressure sign witness -/
/-- Concave smooth profile $f(x) = 32 (1 - e^{-x})$ witnessing negativity of `coneWallPressure`
under the unparenthesized printed inequality of Theorem 4.2 (`Main-v6.tex:1225`). -/
def errataConcaveProfile (x : ℝ) : ℝ := 32 * (1 - Real.exp (-x))
private lemma hasDerivAt_errataConcaveProfile (x : ℝ) :
    HasDerivAt errataConcaveProfile (32 * Real.exp (-x)) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
    simpa using ((hasDerivAt_neg x).exp).congr_deriv (by ring)
  exact ((hd.const_sub 1).const_mul 32).congr_deriv (by ring)
private lemma contDiffOn_errataConcaveProfile : ContDiffOn ℝ 2 errataConcaveProfile (Ici 0) := by
  have h : ContDiff ℝ 2 errataConcaveProfile := by unfold errataConcaveProfile; fun_prop
  exact h.contDiffOn
private lemma bSlope_errataConcaveProfile {x : ℝ} (hx : 0 ≤ x) :
    bSlope errataConcaveProfile x = 32 * Real.exp (-x) := by
  rw [bSlope_def]
  exact (hasDerivAt_errataConcaveProfile x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 x hx)
private lemma bCurv_errataConcaveProfile {x : ℝ} (hx : 0 ≤ x) :
    bCurv errataConcaveProfile x = -32 * Real.exp (-x) := by
  rw [bCurv_def, iteratedDerivWithin_succ]
  have hd : HasDerivWithinAt (fun t ↦ 32 * Real.exp (-t)) (-32 * Real.exp (-x)) (Ici 0) x := by
    simpa [mul_comm, mul_neg] using (((hasDerivAt_neg x).exp).const_mul 32).hasDerivWithinAt
  exact (hd.congr (fun _ ht ↦ by rw [iteratedDerivWithin_one, ← bSlope_def,
    bSlope_errataConcaveProfile ht])
    (by rw [iteratedDerivWithin_one, ← bSlope_def, bSlope_errataConcaveProfile hx])).derivWithin
    (uniqueDiffOn_Ici 0 x hx)
private lemma errataConcaveProfile_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ errataConcaveProfile x := by
  unfold errataConcaveProfile; linarith [Real.exp_le_one_iff.mpr (by linarith : -x ≤ 0)]
private lemma integral_errataConcaveProfile_mul_bSlope {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, errataConcaveProfile t * bSlope errataConcaveProfile t =
      errataConcaveProfile x ^ 2 / 2 := by
  let f := errataConcaveProfile; have hf1 := contDiffOn_errataConcaveProfile.of_le one_le_two
  have hd : ∀ t ∈ Ioo 0 x, HasDerivWithinAt (fun s ↦ f s ^ 2 / 2) (f t * bSlope f t) (Ioi t) t :=
    fun t ht ↦ ((((hasDerivAt_errataConcaveProfile t).pow 2).div_const 2).congr_deriv
      (by rw [bSlope_errataConcaveProfile ht.1.le]; ring)).hasDerivWithinAt
  have hc : ContinuousOn (fun t ↦ f t * bSlope f t) (Icc 0 x) :=
    (hf1.continuousOn.mul (hf1.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl)).mono
      Icc_subset_Ici_self
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx
    (((hf1.continuousOn.fun_pow 2).div_const 2).mono Icc_subset_Ici_self) hd
    (hc.intervalIntegrable_of_Icc hx)]; simp [errataConcaveProfile]
private lemma coneM_errataConcaveProfile_le {x : ℝ} (hx : 0 ≤ x) :
    coneM (1 / 32) errataConcaveProfile x ≤ errataConcaveProfile x ^ 2 / 2 := by
  let f := errataConcaveProfile; have hf1 := contDiffOn_errataConcaveProfile.of_le one_le_two
  have hc_num : ContinuousOn (fun t ↦ f t * bSlope f t) (Ici 0) := hf1.continuousOn.mul (cSl hf1)
  have hc_int : ContinuousOn (fun t ↦ f t * bSlope f t / √(1 + (1 / 32) ^ 2 * bSlope f t ^ 2))
      (Ici 0) := hc_num.div (cSq hf1 (1 / 32)).sqrt fun _ _ ↦
    (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [coneM_def, ← integral_errataConcaveProfile_mul_bSlope hx]
  refine intervalIntegral.integral_mono_on hx
    ((hc_int.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hx)
    ((hc_num.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hx) fun t ht ↦ ?_
  have hfn : 0 ≤ f t * bSlope f t := mul_nonneg (errataConcaveProfile_nonneg ht.1)
    (by rw [bSlope_errataConcaveProfile ht.1]; positivity)
  exact div_le_self hfn (Real.one_le_sqrt.mpr (by norm_num; positivity))
private lemma coneM_errataConcaveProfile_log10_ge :
    (6912 : ℝ) / 25 ≤ coneM (1 / 32) errataConcaveProfile (Real.log 10) := by
  let f := errataConcaveProfile; let x₀ := Real.log 10
  have hx₀ : 0 ≤ x₀ := (Real.log_pos (by norm_num)).le
  have hf1 := contDiffOn_errataConcaveProfile.of_le one_le_two
  have hc_num : ContinuousOn (fun t ↦ (2 / 3 : ℝ) * (f t * bSlope f t)) (Ici 0) :=
    continuousOn_const.mul (hf1.continuousOn.mul (cSl hf1))
  have hc_int : ContinuousOn (fun t ↦ f t * bSlope f t / √(1 + (1 / 32) ^ 2 * bSlope f t ^ 2))
      (Ici 0) := (hf1.continuousOn.mul (cSl hf1)).div (cSq hf1 (1 / 32)).sqrt
    fun _ _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hx₀
    ((hc_num.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hx₀)
    ((hc_int.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hx₀) fun t ht ↦ by
      have hfn : 0 ≤ f t * bSlope f t := mul_nonneg (errataConcaveProfile_nonneg ht.1)
        (by rw [bSlope_errataConcaveProfile ht.1]; positivity)
      have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
      have hsq : √(1 + (1 / 32) ^ 2 * bSlope f t ^ 2) ≤ 3 / 2 := by
        rw [bSlope_errataConcaveProfile ht.1, Real.sqrt_le_iff]
        exact ⟨by norm_num, by nlinarith [Real.exp_pos (-t)]⟩
      rw [show (2 / 3 : ℝ) * (f t * bSlope f t) = (f t * bSlope f t) / (3 / 2) by ring]
      exact div_le_div_of_nonneg_left hfn (Real.sqrt_pos.mpr (by positivity)) hsq
  rw [intervalIntegral.integral_const_mul, integral_errataConcaveProfile_mul_bSlope hx₀] at hmono
  have hfx₀ : errataConcaveProfile x₀ = 144 / 5 := by
    simp only [x₀, errataConcaveProfile, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 10)]
    norm_num
  rw [hfx₀, ← coneM_def] at hmono; linarith
/-- With $\gamma = 2$, $K = 1/4$, $\tau = 1/32$, $\rho_\infty = 1$, $u_\infty = 1$, the smooth
concave profile `errataConcaveProfile` satisfies all standing assumptions and the unparenthesized
printed inequality of Theorem 4.2 (`Main-v6.tex:1225`, `\label{existence condition problem A'}`) on
$[0, \infty)$, yet has strictly negative wall pressure `coneWallPressure < 0` at $x_0 = \log 10$. -/
theorem counterexample_cone_wp_sign :
    let f := errataConcaveProfile
    ContDiffOn ℝ 2 f (Ici 0) ∧ f 0 = 0 ∧ (∀ x ≥ 0, 0 < bSlope f x) ∧
    (∀ x ≥ 0, 0 ≤ f x * (1 + (1 / 32) ^ 2 * bSlope f x ^ 2) ^ ((3 : ℝ) / 2) +
      2 * (1 / 4) ^ 2 * bCurv f x * coneM (1 / 32) f x +
      √(1 + (1 / 32) ^ 2 * bSlope f x ^ 2) * f x * bSlope f x ^ 2) ∧
    0 < Real.log 10 ∧ coneWallPressure 2 (1 / 4) (1 / 32) 1 1 f (Real.log 10) < 0 := by
  intro f; have hf2 := contDiffOn_errataConcaveProfile
  have hf0 : f 0 = 0 := by simp [f, errataConcaveProfile]
  have hp : ∀ x ≥ 0, 0 < bSlope f x := fun _ hx ↦ by rw [bSlope_errataConcaveProfile hx]; positivity
  refine ⟨hf2, hf0, hp, fun x hx ↦ ?_, Real.log_pos (by norm_num), ?_⟩
  · set u := Real.exp (-x); have hu0 : 0 < u := Real.exp_pos (-x)
    have hu1 : u ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hf_eq : f x = 32 * (1 - u) := rfl; have hfn : 0 ≤ f x := by linarith
    have hbs : bSlope f x = 32 * u := bSlope_errataConcaveProfile hx
    have hbc : bCurv f x = -32 * u := bCurv_errataConcaveProfile hx
    have hrp : 1 ≤ (1 + (1 / 32) ^ 2 * bSlope f x ^ 2) ^ ((3 : ℝ) / 2) :=
      Real.one_le_rpow (by norm_num; positivity) (by norm_num)
    have hsq : 1 ≤ √(1 + (1 / 32) ^ 2 * bSlope f x ^ 2) :=
      Real.one_le_sqrt.mpr (by norm_num; positivity)
    have hM_le := coneM_errataConcaveProfile_le hx
    have h1 : f x ≤ f x * (1 + (1 / 32) ^ 2 * bSlope f x ^ 2) ^ ((3 : ℝ) / 2) :=
      le_mul_of_one_le_right hfn hrp
    have h2 : f x * bSlope f x ^ 2 ≤
        √(1 + (1 / 32) ^ 2 * bSlope f x ^ 2) * f x * bSlope f x ^ 2 := by
      have hfs : 0 ≤ f x * bSlope f x ^ 2 := by positivity
      calc f x * bSlope f x ^ 2 = 1 * (f x * bSlope f x ^ 2) := (one_mul _).symm
        _ ≤ √(1 + (1 / 32) ^ 2 * bSlope f x ^ 2) * (f x * bSlope f x ^ 2) :=
          mul_le_mul_of_nonneg_right hsq hfs
        _ = √(1 + (1 / 32) ^ 2 * bSlope f x ^ 2) * f x * bSlope f x ^ 2 := by ring
    have h3 : -4 * u * (f x ^ 2 / 2) ≤ 2 * (1 / 4) ^ 2 * bCurv f x * coneM (1 / 32) f x := by
      rw [hbc]; nlinarith
    have hpoly : 0 ≤ f x + (-4 * u * (f x ^ 2 / 2)) + f x * bSlope f x ^ 2 := by
      rw [hf_eq, hbs]; nlinarith [sq_nonneg (34 * u - 1)]
    linarith
  · set x₀ := Real.log 10; have hx₀ : 0 < x₀ := Real.log_pos (by norm_num)
    have hu₀ : Real.exp (-x₀) = 1 / 10 := by
      simp only [x₀, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 10)]; norm_num
    have hfx₀ : f x₀ = 144 / 5 := by simp only [f, errataConcaveProfile, hu₀]; norm_num
    have hbs₀ : bSlope f x₀ = 16 / 5 := by rw [bSlope_errataConcaveProfile hx₀.le, hu₀]; norm_num
    have hbc₀ : bCurv f x₀ = -16 / 5 := by rw [bCurv_errataConcaveProfile hx₀.le, hu₀]; norm_num
    have hq₀ : 1 + (1 / 32 : ℝ) ^ 2 * bSlope f x₀ ^ 2 = 101 / 100 := by rw [hbs₀]; norm_num
    have hsq_le : √(101 / 100 : ℝ) ≤ 11 / 10 := by rw [Real.sqrt_le_iff]; norm_num
    have hrp_eq : (101 / 100 : ℝ) ^ ((3 : ℝ) / 2) = (101 / 100) * √(101 / 100) :=
      rpow_three_halves (by norm_num)
    have hrp_pos : 0 < (101 / 100 : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
    have hM_ge := coneM_errataConcaveProfile_log10_ge
    rw [coneWallPressure_def]; split_ifs with h; · exact (hx₀.not_ge h).elim
    rw [oncomingPressure_def, hfx₀, hbs₀, hbc₀]
    rw [show (1 : ℝ) + (1 / 32 : ℝ) ^ 2 * (16 / 5) ^ 2 = 101 / 100 by norm_num]
    have hden_pos : 0 < (144 / 5 : ℝ) * (101 / 100 : ℝ) ^ ((3 : ℝ) / 2) := by positivity
    rw [show (1 : ℝ) * 1 ^ 2 * (1 / 32) ^ 2 / (2 * (1 / 4) ^ 2) +
        1 * 1 ^ 2 * (1 / 32) ^ 2 * (-16 / 5 * coneM (1 / 32) f x₀ +
          √(101 / 100) * (144 / 5) * (16 / 5) ^ 2) / ((144 / 5) * (101 / 100) ^ ((3 : ℝ) / 2)) =
        ((1 / 32) ^ 2 * (8 * (144 / 5) * ((101 / 100) ^ ((3 : ℝ) / 2)) +
          (-16 / 5 * coneM (1 / 32) f x₀ + √(101 / 100) * (144 / 5) * (16 / 5) ^ 2))) /
        ((144 / 5) * (101 / 100) ^ ((3 : ℝ) / 2)) by field_simp [hden_pos.ne']; ring]
    refine div_neg_of_neg_of_pos ?_ hden_pos; rw [hrp_eq]; nlinarith
/-! ### 4. Printed hoop-stress Radon–Nikodym density witnesses (Euler and HSD) -/
private lemma no_printed_hoop_measure {r₀ p₀ : ℝ} (hp₀ : 0 < p₀)
    {wρ : ℝ → ℝ} (wp_prime : Measure (ℝ × ℝ)) [IsFiniteMeasureOnCompacts wp_prime]
    (hac : wp_prime ≪ ENNReal.ofReal r₀ • circularLebesgue.restrict (epigraphDomain id) +
      nonnegCircularGraphDirac id wρ)
    (hint : ∀ (φ : ℝ × ℝ → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ →
      (ofMeasure wp_prime).integral φ =
        have _ := IsFiniteMeasureOnCompacts.smul (volume.restrict (epigraphDomain id))
          (c := ENNReal.ofReal p₀) ENNReal.ofReal_ne_top
        (ofMeasure (ENNReal.ofReal p₀ • volume.restrict (epigraphDomain id))).integral φ)
    (hrn : ∀ (A : Set (ℝ × ℝ)), MeasurableSet A → A ⊆ epigraphDomain id →
      (ENNReal.ofReal r₀ • circularLebesgue.restrict (epigraphDomain id) +
        nonnegCircularGraphDirac id wρ).restrict A ≪ circularLebesgue.restrict A →
      (ENNReal.ofReal p₀ • circularLebesgue.restrict (epigraphDomain id)).restrict A ≪
        circularLebesgue.restrict A →
      wp_prime.restrict A ≪ circularLebesgue.restrict A →
      ∀ᵐ p ∂circularLebesgue.restrict A, (wp_prime.rnDeriv circularLebesgue p).toReal = p₀) :
    False := by
  let Ω := epigraphDomain (id : ℝ → ℝ)
  let varrho := ENNReal.ofReal r₀ • circularLebesgue.restrict Ω + nonnegCircularGraphDirac id wρ
  let c : ℝ × ℝ := (1, 3); let A : Set (ℝ × ℝ) := Metric.closedBall c (1 / 2)
  have hAm : MeasurableSet A := Metric.isClosed_closedBall.measurableSet
  have hAr : ∀ p ∈ A, (5 / 2 : ℝ) ≤ p.2 ∧ (1 / 2 : ℝ) ≤ p.1 ∧ p.1 ≤ 3 / 2 := fun p hp ↦ by
    have h1 : |p.1 - 1| ≤ 1 / 2 := Real.dist_eq p.1 1 ▸
      (le_max_left (dist p.1 1) (dist p.2 3)).trans (Metric.mem_closedBall.mp hp)
    have h2 : |p.2 - 3| ≤ 1 / 2 := Real.dist_eq p.2 3 ▸
      (le_max_right (dist p.1 1) (dist p.2 3)).trans (Metric.mem_closedBall.mp hp)
    obtain ⟨h1l, h1u⟩ := abs_le.mp h1; obtain ⟨h2l, _⟩ := abs_le.mp h2
    exact ⟨by linarith, by linarith, by linarith⟩
  have hAΩ : A ⊆ Ω := fun p hp ↦ by
    obtain ⟨hr, hx0, hxu⟩ := hAr p hp; exact ⟨by linarith, by dsimp only [id]; linarith⟩
  have hac_smul (c_val : ℝ) :
      (ENNReal.ofReal c_val • circularLebesgue.restrict Ω).restrict A ≪
        circularLebesgue.restrict A :=
    Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ by
      rw [Measure.restrict_apply hs] at hs0 ⊢
      simp only [smul_apply, Measure.restrict_apply (hs.inter hAm),
        inter_eq_left.mpr (inter_subset_right.trans hAΩ), hs0, smul_zero]
  have hac_ρ : varrho.restrict A ≪ circularLebesgue.restrict A :=
    Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ by
      have h1 := hac_smul r₀ hs0; rw [Measure.restrict_apply hs] at h1 ⊢
      have hdisj : s ∩ A ⊆ (epigraphBoundary id)ᶜ := fun p hp ↦
        disjoint_left.mp (disjoint_epigraphDomain_epigraphBoundary id) (hAΩ hp.2)
      have h2 : nonnegCircularGraphDirac id wρ (s ∩ A) = 0 :=
        measure_mono_null hdisj <| withDensity_absolutelyContinuous _ _
          (circularGraphArcMeasure_compl_epigraphBoundary continuousOn_id)
      simp [varrho, h1, h2]
  have hac_p' : wp_prime.restrict A ≪ circularLebesgue.restrict A :=
    Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ by
      have h0 := hac_ρ hs0; rw [Measure.restrict_apply hs] at h0 ⊢; exact hac h0
  have hac_c : wp_prime.restrict A ≪ circularLebesgue :=
    Measure.AbsolutelyContinuous.mk fun _ _ hs0 ↦
      hac_p' (Measure.restrict_le_self.absolutelyContinuous hs0)
  have hae := hrn A hAm hAΩ hac_ρ (hac_smul p₀) hac_p'
  have hae_res : ∀ᵐ p ∂circularLebesgue.restrict A,
      ((wp_prime.restrict A).rnDeriv circularLebesgue p).toReal = p₀ := by
    filter_upwards [ae_restrict_of_ae (Measure.rnDeriv_restrict wp_prime circularLebesgue hAm),
      hae, ae_restrict_mem hAm] with p hr hp hm
    rw [hr, indicator_of_mem hm, hp]
  obtain ⟨φ, htsupp, hcomp, hcd, hrng, hφc⟩ :=
    exists_contDiff_tsupport_subset (s := Metric.ball c (1 / 2)) (x := c) (n := 1)
      (Metric.ball_mem_nhds c (by norm_num))
  have hsuppA : Function.support φ ⊆ A :=
    (subset_tsupport φ).trans (htsupp.trans Metric.ball_subset_closedBall)
  have hzeroA : ∀ p ∉ A, φ p = 0 := fun p hp ↦ Function.notMem_support.mp (hp ∘ fun h ↦ hsuppA h)
  have hzeroΩ : ∀ p ∉ Ω, φ p = 0 := fun p hp ↦ hzeroA p (hp ∘ fun h ↦ hAΩ h)
  have hnn : ∀ p, 0 ≤ φ p := fun p ↦ (hrng ⟨p, rfl⟩).1
  have hlhs : (ofMeasure wp_prime).integral φ = p₀ * ∫ p, p.2 * φ p := by
    have _ : IsFiniteMeasure (wp_prime.restrict A) :=
      isFiniteMeasure_restrict.mpr (isCompact_closedBall c (1 / 2)).measure_lt_top.ne
    have _ : SigmaFinite (wp_prime.restrict A) := inferInstance
    have hl_eq : ∫ p, φ p ∂wp_prime = ∫ p in A, φ p ∂(wp_prime.restrict A) := by
      rw [Measure.restrict_restrict hAm, inter_self,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero hzeroA]
    have hae_mul : ∀ᵐ p ∂circularLebesgue.restrict A,
        ((wp_prime.restrict A).rnDeriv circularLebesgue p).toReal * φ p = p₀ * φ p :=
      hae_res.mono fun _ hp ↦ by rw [hp]
    have hrn_eq : ∫ p in A, ((wp_prime.restrict A).rnDeriv circularLebesgue p).toReal * φ p
          ∂circularLebesgue =
        ∫ p in A, p₀ * φ p ∂circularLebesgue :=
      setIntegral_congr_ae hAm ((ae_restrict_iff' hAm).mp hae_mul)
    rw [LocallyFiniteSignedMeasure.integral_ofMeasure, hl_eq,
      ← MeasureTheory.setIntegral_toReal_rnDeriv_mul hac_c hAm, hrn_eq,
      MeasureTheory.integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero hzeroA,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hzeroΩ,
      integral_circularLebesgue_epigraph continuousOn_id (fun _ hx ↦ hx) φ,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ by simp [hzeroΩ p hp]]
  have hrhs :
      have _ := IsFiniteMeasureOnCompacts.smul (volume.restrict Ω) (c := ENNReal.ofReal p₀)
        ENNReal.ofReal_ne_top
      (ofMeasure (ENNReal.ofReal p₀ • volume.restrict Ω)).integral φ = p₀ * ∫ p, φ p := by
    let μp := ENNReal.ofReal p₀ • volume.restrict Ω
    have _ : IsFiniteMeasureOnCompacts μp := IsFiniteMeasureOnCompacts.smul _ ENNReal.ofReal_ne_top
    change (ofMeasure μp).integral φ = p₀ * ∫ p, φ p
    rw [ofMeasure_smul_eq hp₀.le, LocallyFiniteSignedMeasure.integral_smul_measure,
      LocallyFiniteSignedMeasure.integral_ofMeasure,
      setIntegral_eq_integral_of_forall_compl_eq_zero hzeroΩ]
  have heq_int : ∫ p, p.2 * φ p = ∫ p, φ p :=
    mul_left_cancel₀ hp₀.ne' (hlhs.symm.trans ((hint φ hcd hcomp).trans hrhs))
  have hint_φ : Integrable φ volume := hcd.continuous.integrable_of_hasCompactSupport hcomp
  have hint_rφ : Integrable (fun p : ℝ × ℝ ↦ p.2 * φ p) volume :=
    (continuous_snd.mul hcd.continuous).integrable_of_hasCompactSupport hcomp.mul_left
  have hle : (5 / 2 : ℝ) * ∫ p, φ p ≤ ∫ p, p.2 * φ p := by
    rw [← MeasureTheory.integral_const_mul]
    refine integral_mono (hint_φ.const_mul _) hint_rφ fun p ↦ ?_
    by_cases hp : p ∈ A
    · exact mul_le_mul_of_nonneg_right (hAr p hp).1 (hnn p)
    · simp [hzeroA p hp]
  have hpos : 0 < ∫ p, φ p :=
    hcd.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hcomp hnn
      (by rw [hφc]; exact one_ne_zero)
  linarith
/-- On the straight cone $f(x) = x$ with $\gamma = 2$, $K = 1$, $\tau = 1$, $\rho_\infty = 1$,
$u_\infty = 1$, the Theorem 4.2 Euler configuration satisfies `IsConeEulerAxisymRadonSolutionWith`
with $\wp' = \text{coneEulerWpPrime}$, whereas NO Radon measure `wp_prime` satisfies the printed
hoop-stress formulation `IsConeEulerAxisymRadonSolutionPrintedWith` (`Main-v6.tex:1214, 1248`). -/
theorem counterexample_cone_euler_printed_hoop :
    let hf1 : ContDiffOn ℝ 1 (id : ℝ → ℝ) (Ici 0) := contDiffOn_id.of_le one_le_two
    let hp : ∀ x ≥ 0, 0 < bSlope id x := fun _ hx ↦ by rw [bSlope_id_Ici hx]; exact one_pos
    let hw_p := cLi (continuousOn_coneWallPressure contDiffOn_id rfl hp 2 1 1 1 1)
    IsConeEulerAxisymRadonSolutionWith 2 1 1 1 1 id hf1 (coneEulerVarrho 1 1 id)
      (coneEulerWp 2 1 1 1 1 id) (coneEulerWpPrime 2 1 1 1 1 id)
      (coneEulerMa0 1 1 1 hf1) (coneEulerMa1 1 1 1 hf1 rfl hp)
      (coneEulerMa2 1 1 1 hf1 rfl hp) (coneEulerMa3 2 1 1 1 1 hf1)
      (coneEulerMb0 1 1 1 hf1) (coneEulerMb1 1 1 1 hf1 rfl hp)
      (coneEulerMb2 1 1 1 hf1 rfl hp) (coneEulerMb3 2 1 1 1 1 hf1)
      (coneWallPressure 2 1 1 1 1 id) hw_p
      (coneEulerU 1 1 id) (coneEulerV 1 1 id) (coneEulerE 2 1 1 1 id) ∧
    ∀ (wp_prime : Measure (ℝ × ℝ)) [IsFiniteMeasureOnCompacts wp_prime],
      ¬ IsConeEulerAxisymRadonSolutionPrintedWith 2 1 1 1 1 id hf1 (coneEulerVarrho 1 1 id)
        (coneEulerWp 2 1 1 1 1 id) wp_prime
        (coneEulerMa0 1 1 1 hf1) (coneEulerMa1 1 1 1 hf1 rfl hp)
        (coneEulerMa2 1 1 1 hf1 rfl hp) (coneEulerMa3 2 1 1 1 1 hf1)
        (coneEulerMb0 1 1 1 hf1) (coneEulerMb1 1 1 1 hf1 rfl hp)
        (coneEulerMb2 1 1 1 hf1 rfl hp) (coneEulerMb3 2 1 1 1 1 hf1)
        (coneWallPressure 2 1 1 1 1 id) hw_p
        (coneEulerU 1 1 id) (coneEulerV 1 1 id) (coneEulerE 2 1 1 1 id) := by
  intro hf1 hp hw_p
  have hex : ∀ x ≥ 0, 0 ≤ id x * (1 + 1 ^ 2 * bSlope id x ^ 2) ^ ((3 : ℝ) / 2) +
      2 * 1 ^ 2 * (bCurv id x * coneM 1 id x +
        √(1 + 1 ^ 2 * bSlope id x ^ 2) * id x * bSlope id x ^ 2) := fun x hx ↦ by
    rw [bSlope_id_Ici hx, bCurv_id_Ici hx]; simp only [id_eq, zero_mul, zero_add]; positivity
  have hgood := thm_cone_euler_solutionWith (u := 1) one_lt_two one_pos one_pos one_pos
    contDiffOn_id rfl hp hex
  refine ⟨hgood, fun wp_prime _ hbad ↦ ?_⟩
  have h1id : (fun x : ℝ ↦ 1 * id x) = id := funext fun x ↦ one_mul x
  have hp_inf : oncomingPressure 2 1 1 1 1 = 1 / 2 := by rw [oncomingPressure_def]; norm_num
  have hc_dom : coneDomainCyl 1 id = epigraphDomain id := by rw [coneDomainCyl_def, h1id]
  have hc_var : coneEulerVarrho 1 1 id =
      ENNReal.ofReal 1 • circularLebesgue.restrict (epigraphDomain id) +
        nonnegCircularGraphDirac id (coneWrho 1 1 id) := by
    simp only [coneEulerVarrho_def, hc_dom, h1id]
  have hc_wp : coneEulerWp 2 1 1 1 1 id =
      ENNReal.ofReal (1 / 2) • circularLebesgue.restrict (epigraphDomain id) := by
    simp only [coneEulerWp_def, hc_dom, hp_inf]
  have hc_wpp : coneEulerWpPrime 2 1 1 1 1 id =
      ENNReal.ofReal (1 / 2) • volume.restrict (epigraphDomain id) := by
    simp only [coneEulerWpPrime_def, hc_dom, hp_inf]
  refine no_printed_hoop_measure (r₀ := 1) (by norm_num : (0 : ℝ) < 1 / 2) wp_prime
    (hc_var ▸ hbad.1.2.2.2.2.2.2.2.2.1) (fun φ hcd hcomp ↦ ?_)
    (fun A hAm hAΩ hac1 hac2 hac3 ↦ ?_)
  · have w_bad := (hbad.1.2.2.2.2.2.2.1 φ hcd hcomp).2.2.1
    have w_good := (hgood.1.2.2.2.2.2.2.1 φ hcd hcomp).2.2.1
    have heq : (ofMeasure wp_prime).integral φ =
        (ofMeasure (coneEulerWpPrime 2 1 1 1 1 id)).integral φ := by linarith
    simpa [hc_wpp] using heq
  · have hae_bad := (hbad.2 A hAm (hc_dom ▸ hAΩ) (hc_var ▸ hac1) (hc_wp ▸ hac2) hac3).1
    have hae_wp := (Measure.restrict_le_self (μ := circularLebesgue)
      (s := A)).absolutelyContinuous.ae_le (circular_rnDeriv_ae hf1
        (cLi (continuousOn_coneWrho hf1 rfl hp 1 1)) zero_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2))
    filter_upwards [hae_bad, hae_wp, ae_restrict_mem hAm] with p hp_bad hp_wp hm
    have hwp_val : ((coneEulerWp 2 1 1 1 1 id).rnDeriv circularLebesgue p).toReal = 1 / 2 := by
      rw [hc_wp]; simpa [indicator_of_mem (hAΩ hm)] using hp_wp.2.2.1
    exact hp_bad.2.trans hwp_val
/-- On the straight cone $f(\bar{x}) = \bar{x}$ with $\gamma = 2$, $K = 1$, the Theorem 4.3 HSD
configuration satisfies `IsConeHSDAxisymRadonSolutionWith` with
$\bar{\wp}' = \text{coneHSDWpPrime}$, whereas NO Radon measure `wp_prime` satisfies the printed
hoop-stress formulation `IsConeHSDAxisymRadonSolutionPrintedWith` (`Main-v6.tex:1462, 1485`). -/
theorem counterexample_cone_hsd_printed_hoop :
    let hf1 : ContDiffOn ℝ 1 (id : ℝ → ℝ) (Ici 0) := contDiffOn_id.of_le one_le_two
    let _ := isFiniteMeasureOnCompacts_coneHSDVarrho hf1
    let hp : ∀ x ≥ 0, 0 < bSlope id x := fun _ hx ↦ by rw [bSlope_id_Ici hx]; exact one_pos
    let hw_p := cLi (continuousOn_coneHSDWallPressure contDiffOn_id 2 1)
    IsConeHSDAxisymRadonSolutionWith 2 1 id hf1 (coneHSDVarrho id) (coneHSDWp 2 1 id)
      (coneHSDWpPrime 2 1 id) (coneHSDMa0 hf1) (coneHSDMa1 contDiffOn_id rfl hp) (coneHSDMa2 hf1)
      (coneHSDMa3 2 1 hf1) (coneHSDMb0 hf1) (coneHSDMb1 contDiffOn_id rfl hp) (coneHSDMb2 hf1)
      (coneHSDMb3 2 1 hf1) (coneHSDWallPressure 2 1 id) hw_p
      (coneHSDU id) (coneHSDV id) (coneHSDE 2 1 id) ∧
    ∀ (wp_prime : Measure (ℝ × ℝ)) [IsFiniteMeasureOnCompacts wp_prime],
      ¬ IsConeHSDAxisymRadonSolutionPrintedWith 2 1 id hf1 (coneHSDVarrho id)
        (coneHSDWp 2 1 id) wp_prime (coneHSDMa0 hf1) (coneHSDMa1 contDiffOn_id rfl hp)
        (coneHSDMa2 hf1) (coneHSDMa3 2 1 hf1) (coneHSDMb0 hf1) (coneHSDMb1 contDiffOn_id rfl hp)
        (coneHSDMb2 hf1) (coneHSDMb3 2 1 hf1) (coneHSDWallPressure 2 1 id) hw_p
        (coneHSDU id) (coneHSDV id) (coneHSDE 2 1 id) := by
  intro hf1 _ hp hw_p
  have hex : ∀ x > 0, 0 < 2 * id x + 2 * 1 ^ 2 *
      (2 * id x * bSlope id x ^ 2 + id x ^ 2 * bCurv id x) := fun x hx ↦ by
    rw [bSlope_id_Ici hx.le, bCurv_id_Ici hx.le]; simp only [id_eq]; linarith
  have hgood := thm_cone_hsd_solutionWith one_lt_two one_pos contDiffOn_id rfl hp hex
  refine ⟨hgood, fun wp_prime _ hbad ↦ ?_⟩
  have hp_bar : scaledOncomingPressure 2 1 = 1 / 2 := by
    rw [scaledOncomingPressure_def]; norm_num
  refine no_printed_hoop_measure (r₀ := 1) (by norm_num : (0 : ℝ) < 1 / 2) wp_prime
    (by simpa [coneHSDVarrho_def, coneScaledDomainCyl_def] using hbad.1.2.2.2.2.2.2.2.2.1)
    (fun φ hcd hcomp ↦ ?_) (fun A hAm hAΩ hac1 hac2 hac3 ↦ ?_)
  · have w_bad := (hbad.1.2.2.2.2.2.2.1 φ hcd hcomp).2.2.1
    have w_good := (hgood.1.2.2.2.2.2.2.1 φ hcd hcomp).2.2.1
    have heq : (ofMeasure wp_prime).integral φ =
        (ofMeasure (coneHSDWpPrime 2 1 id)).integral φ := by linarith
    simpa [coneHSDWpPrime_def, coneScaledDomainCyl_def, hp_bar] using heq
  · have hae_bad := (hbad.2 A hAm hAΩ
      (by simpa [coneHSDVarrho_def, coneScaledDomainCyl_def] using hac1)
      (by simpa [coneHSDWp_def, coneScaledDomainCyl_def, hp_bar] using hac2) hac3).1
    have hae_wp := (Measure.restrict_le_self (μ := circularLebesgue)
      (s := A)).absolutelyContinuous.ae_le (circular_rnDeriv_ae hf1
        (cLi (continuousOn_coneHSDWa0 hf1)) zero_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2))
    filter_upwards [hae_bad, hae_wp, ae_restrict_mem hAm] with p hp_bad hp_wp hm
    have hwp_val : ((coneHSDWp 2 1 id).rnDeriv circularLebesgue p).toReal = 1 / 2 := by
      simpa [coneHSDWp_def, coneScaledDomainCyl_def, hp_bar, indicator_of_mem (hAΩ hm)]
        using hp_wp.2.2.1
    exact hp_bad.2.trans hwp_val
end Papers.arxiv_2508_16909
end
