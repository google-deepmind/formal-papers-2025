module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. J. E. M. Janssen, "Analysis of
   quantities determining the critical inverse temperature in the annealed Potts model with
   Pareto vertex weights", arXiv:2508.21409 (v3), https://arxiv.org/abs/2508.21409. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21409.Homogeneous
public import Papers.arxiv_2508_21409.LargeQAsymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Homogeneous Uniqueness, Section 9 Lemmas, and Section 5/6/Appendix B Corollaries

Formalization of the Section 8 root-uniqueness statements (`\ref{sec8}`), the explicit Section 9
Lemmas 9.1–9.3 and auxiliary functions $V(x, \alpha)$, $p(y)$, and $x(\alpha)$
(`\ref{e145}`–`\ref{e170}`), the Section 5 failure of the first Newton iterand upper bound
(`\ref{e28}`), the Section 6 $\gamma_c$ asymptotic bound (`\ref{e90}`–`\ref{e91}`), and the
Appendix B criteria (`\ref{b16}`–`\ref{b19}`) from A. J. E. M. Janssen, *Analysis of quantities
determining the critical inverse temperature in the annealed Potts model with Pareto vertex
weights* (`arXiv:2508.21409v3`).
-/

public section

open scoped ENNReal NNReal Topology Asymptotics
open MeasureTheory ProbabilityTheory Real Set Filter

namespace Papers.arxiv_2508_21409

/-! ### Private Calculus Helpers -/

private lemma strictAntiOn_Icc_of_hd {a b : ℝ} {f f' : ℝ → ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hneg : ∀ x ∈ Ioo a b, f' x < 0) :
    StrictAntiOn f (Icc a b) :=
  strictAntiOn_of_deriv_neg (convex_Icc a b)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    fun x hx ↦ by
      rw [interior_Icc] at hx; rw [(hd x (Ioo_subset_Icc_self hx)).deriv]; exact hneg x hx

private lemma strictMonoOn_convex_of_hd {s : Set ℝ} (hs : Convex ℝ s) {f f' : ℝ → ℝ}
    (hd : ∀ x ∈ s, HasDerivAt f (f' x) x) (hpos : ∀ x ∈ interior s, 0 < f' x) :
    StrictMonoOn f s :=
  strictMonoOn_of_deriv_pos hs (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    fun x hx ↦ by rw [(hd x (interior_subset hx)).deriv]; exact hpos x hx

/-! ### Part A: Section 8 Uniqueness (`\ref{sec8}`) -/

/-- Uniqueness of the positive zero $t_{H,c} = 2 \ln(q - 1)$ of $\mathcal{K}_H$ (`\ref{sec8}`). -/
theorem homogK_unique_pos_zero {q : ℝ} (hq : 2 < q) :
    ∀ t : ℝ, 0 < t → homogK q t = 0 → t = 2 * Real.log (q - 1) := by
  obtain ⟨hT_pos, _, _, hT_lt, _⟩ := homogCriticalTempPrime_spec hq
  have hlog_pos : 0 < Real.log (q - 1) := Real.log_pos (by linarith)
  have hfac : ∀ s : ℝ, 0 < 2 * (Real.exp s + q - 1) ^ 2 / (q - 1) := fun s ↦ by
    have : 0 < Real.exp s + q - 1 := by linarith [Real.exp_pos s]
    have : 0 < q - 1 := by linarith
    positivity
  have hanti : StrictAntiOn (homogK q) (Icc 0 (homogCriticalTempPrime q)) :=
    strictAntiOn_Icc_of_hd (fun s _ ↦ hasDerivAt_homogK hq s) fun s hs ↦ by
      rw [← (hasDerivAt_homogK hq s).deriv]
      have hQ := (homogQPoly_neg_iff hq hs.1).mpr hs.2
      rw [homogQPoly_eq_mul_deriv hq s] at hQ
      exact neg_of_mul_neg_right hQ (hfac s).le
  have hmono : StrictMonoOn (homogK q) (Ici (homogCriticalTempPrime q)) :=
    strictMonoOn_convex_of_hd (convex_Ici _) (fun s _ ↦ hasDerivAt_homogK hq s) fun s hs ↦ by
      rw [interior_Ici] at hs; rw [← (hasDerivAt_homogK hq s).deriv]
      have hQ := (homogQPoly_pos_iff hq (lt_trans hT_pos hs)).mpr hs
      rw [homogQPoly_eq_mul_deriv hq s] at hQ
      exact pos_of_mul_pos_right hQ (hfac s).le
  intro t ht ht0
  by_cases hle : t ≤ homogCriticalTempPrime q
  · have hlt := hanti ⟨le_rfl, hT_pos.le⟩ ⟨ht.le, hle⟩ ht
    rw [homogK_zero, ht0] at hlt; exact absurd hlt (lt_irrefl 0)
  · push Not at hle
    exact hmono.injOn (mem_Ici.mpr hle.le) (mem_Ici.mpr (by linarith))
      (ht0.trans (homogK_two_mul_log hq).symm)

/-- Uniqueness of the positive inflection point $t_{H,c}'' = \ln(q - 1)$ of $\mathcal{K}_H$
(`\ref{sec8}`). -/
theorem deriv_deriv_homogK_unique_pos_zero {q : ℝ} (hq : 2 < q) :
    ∀ t : ℝ, 0 < t → deriv (deriv (homogK q)) t = 0 → t = Real.log (q - 1) := by
  intro t ht hd0
  rw [(hasDerivAt_deriv_homogK hq t).deriv] at hd0
  have hfac : -(1 / 2) * (q - 1) * t ≠ 0 := by nlinarith
  have hphi : phiIntegrand q t = 0 := (mul_eq_zero.mp hd0).resolve_left hfac
  rcases lt_trichotomy t (Real.log (q - 1)) with hlt | rfl | hgt
  · linarith [phiIntegrand_pos hq hlt]
  · rfl
  · linarith [phiIntegrand_neg hq hgt]

/-! ### Part B: Section 9 Explicit Named Lemmas 9.1–9.3 (`\ref{e145}`–`\ref{e170}`) -/

/-- Auxiliary function $V(x, \alpha) = \frac{(x^\alpha - 1)^2}{x + 1} -
(\alpha \ln x - 1) x^\alpha - 1$ (`\ref{e145}`). -/
noncomputable def homogV (x α : ℝ) : ℝ :=
  (x ^ α - 1) ^ 2 / (x + 1) - (α * Real.log x - 1) * x ^ α - 1

/-- Unfolding lemma for `homogV` (`\ref{e145}`). -/
theorem homogV_def (x α : ℝ) :
    homogV x α = (x ^ α - 1) ^ 2 / (x + 1) - (α * Real.log x - 1) * x ^ α - 1 := by rfl

/-- Auxiliary function $p(y) = y^{2 - \beta} - y^{1 - \beta} - (y + y^{1 - \beta}) \ln y + y - 1$
(`\ref{e159}`). -/
noncomputable def homogP (β y : ℝ) : ℝ :=
  y ^ (2 - β) - y ^ (1 - β) - (y + y ^ (1 - β)) * Real.log y + y - 1

/-- Unfolding lemma for `homogP` (`\ref{e159}`). -/
theorem homogP_def (β y : ℝ) :
    homogP β y = y ^ (2 - β) - y ^ (1 - β) - (y + y ^ (1 - β)) * Real.log y + y - 1 := by rfl

private noncomputable def homogP' (β y : ℝ) : ℝ :=
  (2 - β) * y ^ (1 - β) - (2 - β) * y ^ (-β) - (1 + (1 - β) * y ^ (-β)) * Real.log y

private noncomputable def homogR (β y : ℝ) : ℝ :=
  (2 - β) * (1 - β) * y - (β ^ 2 - 3 * β + 1) + (1 - β) * β * Real.log y - y ^ β

private lemma homogV_y_eq_homogP {β y : ℝ} (hy : 0 < y) :
    (y - 1) ^ 2 / (y ^ β + 1) - y * (Real.log y - 1) - 1 =
      (y ^ β / (y ^ β + 1)) * homogP β y := by
  rw [homogP_def]
  have hden : y ^ β + 1 ≠ 0 := by linarith [Real.rpow_pos_of_pos hy β]
  have hpow2 : y ^ β * y ^ (2 - β) = y ^ 2 := by
    rw [← Real.rpow_add hy, show β + (2 - β) = (2 : ℝ) by ring, Real.rpow_two]
  have hpow1 : y ^ β * y ^ (1 - β) = y := by
    rw [← Real.rpow_add hy, show β + (1 - β) = (1 : ℝ) by ring, Real.rpow_one]
  field_simp; linear_combination -(hpow2) + (1 + Real.log y) * hpow1

/-- Equivalent $y$-representations of $V(x, \alpha)$ with $\beta = 1 / \alpha$ and $y = x^\alpha$
(`\ref{e149}`, `\ref{e158}`). -/
theorem homogV_eq_y_form {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    let β : ℝ := 1 / α
    let y : ℝ := x ^ α
    homogV x α = (y - 1) ^ 2 / (y ^ β + 1) - y * (Real.log y - 1) - 1 ∧
      homogV x α = (y ^ β / (y ^ β + 1)) * homogP β y := by
  intro β y
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hx α
  have hyβ : y ^ β = x := by
    dsimp [y, β]; rw [← Real.rpow_mul hx.le, mul_one_div_cancel hα.ne', Real.rpow_one]
  have h1 : homogV x α = (y - 1) ^ 2 / (y ^ β + 1) - y * (Real.log y - 1) - 1 := by
    rw [homogV_def, hyβ, Real.log_rpow hx α]; dsimp [y]; ring
  exact ⟨h1, h1.trans (homogV_y_eq_homogP hy_pos)⟩

private lemma homogV_eq_neg_homogPsi {q y : ℝ} (hq : q ≠ 0) :
    (y - 1) ^ 2 / q - y * (Real.log y - 1) - 1 = -homogPsi q y := by
  rw [homogPsi_def]; field_simp; ring

/-- Zero-freeness outside $\beta \in (2/3, 1)$ (`\ref{e151}`): for all $y > 1$,
$$\frac{(y - 1)^2}{y + 1} - y(\ln y - 1) - 1 < 0 < \frac{(y - 1)^2}{y^{2/3} + 1} -
y(\ln y - 1) - 1.$$ -/
theorem homogV_zero_free_outside {y : ℝ} (hy : 1 < y) :
    (y - 1) ^ 2 / (y + 1) - y * (Real.log y - 1) - 1 < 0 ∧
      0 < (y - 1) ^ 2 / (y ^ ((2 : ℝ) / 3) + 1) - y * (Real.log y - 1) - 1 := by
  have hy0 : 0 < y := by linarith
  constructor
  · rw [homogV_eq_neg_homogPsi (by linarith)]
    have hpos := homogPsi_sub_one_pos (by linarith : 2 < y + 1)
    rw [add_sub_cancel_right] at hpos; linarith
  · have hy23 : 1 < y ^ ((2 : ℝ) / 3) := Real.one_lt_rpow hy (by norm_num)
    rw [homogV_eq_neg_homogPsi (by linarith)]
    have hneg := homogPsi_rpow_three_halves_neg (by linarith : 2 < y ^ ((2 : ℝ) / 3) + 1)
    rw [add_sub_cancel_right, ← Real.rpow_mul hy0.le,
      show ((2 : ℝ) / 3) * (3 / 2) = 1 by norm_num, Real.rpow_one] at hneg
    linarith

private lemma homogP_deriv_data {β : ℝ} (hβ1 : 2 / 3 < β) (hβ2 : β < 1) :
    (∀ y, 1 ≤ y → HasDerivAt (homogP β) (homogP' β y) y) ∧
    (∀ y, 1 ≤ y → HasDerivAt (homogP' β) (y ^ (-β - 1) * homogR β y) y) ∧
    (∃ yHat : ℝ, 1 < yHat ∧ homogR β yHat = 0 ∧
      (∀ y ∈ Ioo 1 yHat, homogR β y < 0) ∧ (∀ y ∈ Ioi yHat, 0 < homogR β y)) := by
  let r' : ℝ → ℝ := fun y ↦ (2 - β) * (1 - β) + (1 - β) * β * y⁻¹ - β * y ^ (β - 1)
  have hrp (q z : ℝ) (hz : 0 < z) : HasDerivAt (fun w : ℝ ↦ w ^ q) (q * z ^ (q - 1)) z :=
    Real.hasDerivAt_rpow_const (Or.inl hz.ne')
  have hpd (z : ℝ) (hz : 1 ≤ z) : HasDerivAt (homogP β) (homogP' β z) z := by
    have hz0 : 0 < z := by linarith
    have h1 := ((((hrp (2 - β) z hz0).sub (hrp (1 - β) z hz0)).sub
      (((hasDerivAt_id z).add (hrp (1 - β) z hz0)).mul (Real.hasDerivAt_log hz0.ne'))).add
      (hasDerivAt_id z) |>.sub_const 1).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ (homogP_def β _).symm)
    refine h1.congr_deriv ?_
    have h1m : z ^ (1 - β) = z ^ (-β) * z := by
      rw [show (1 - β : ℝ) = -β + 1 by ring, Real.rpow_add_one hz0.ne' (-β)]
    dsimp [homogP']
    rw [show 2 - β - 1 = 1 - β by ring, show 1 - β - 1 = -β by ring, h1m]; field_simp; ring
  have hp'd (z : ℝ) (hz : 1 ≤ z) : HasDerivAt (homogP' β) (z ^ (-β - 1) * homogR β z) z := by
    have hz0 : 0 < z := by linarith
    refine ((((hrp (1 - β) z hz0).const_mul (2 - β)).sub
      ((hrp (-β) z hz0).const_mul (2 - β))).sub
      (((hasDerivAt_const z 1).add ((hrp (-β) z hz0).const_mul (1 - β))).mul
        (Real.hasDerivAt_log hz0.ne'))).congr_deriv ?_
    have h1 : z ^ (1 - β - 1) = z ^ (-β - 1) * z := by
      rw [show (1 - β - 1 : ℝ) = (-β - 1) + 1 by ring, Real.rpow_add_one hz0.ne' (-β - 1)]
    have h2 : z ^ (-β) * z⁻¹ = z ^ (-β - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hz0]; congr 1
    have h3 : z⁻¹ = z ^ (-β - 1) * z ^ β := by
      rw [← Real.rpow_add hz0, show (-β - 1 + β : ℝ) = -1 by ring, Real.rpow_neg_one]
    simp only [Pi.add_apply, add_mul, one_mul, mul_assoc]; dsimp [homogR]; rw [h1, h2, h3]; ring
  refine ⟨hpd, hp'd, ?_⟩
  have hrd (z : ℝ) (hz : 1 ≤ z) : HasDerivAt (homogR β) (r' z) z := by
    have hz0 : 0 < z := by linarith
    refine ((((hasDerivAt_id z).const_mul ((2 - β) * (1 - β))).sub_const
      (β ^ 2 - 3 * β + 1)).add ((Real.hasDerivAt_log hz0.ne').const_mul ((1 - β) * β)) |>.sub
      (hrp β z hz0)).congr_deriv (by dsimp [r']; ring)
  have hr'_mono : StrictMonoOn r' (Ici 1) :=
    strictMonoOn_convex_of_hd (convex_Ici 1) (fun y hy ↦ by
      have hy0 : 0 < y := by linarith [mem_Ici.mp hy]
      refine (((hasDerivAt_const y ((2 - β) * (1 - β))).add
        (((hasDerivAt_id y).inv hy0.ne').const_mul ((1 - β) * β))).sub
        ((hrp (β - 1) y hy0).const_mul β)).congr_deriv (by dsimp [r'])) fun y hy ↦ by
      rw [interior_Ici] at hy
      have ⟨hy1, hy0⟩ : 1 < y ∧ 0 < y := ⟨mem_Ioi.mp hy, by linarith [mem_Ioi.mp hy]⟩
      have ⟨hy_ne, hy2_ne⟩ : y ≠ 0 ∧ y ^ 2 ≠ 0 := ⟨hy0.ne', pow_ne_zero 2 hy0.ne'⟩
      have hpow_lt : (y ^ 2)⁻¹ < y ^ (β - 1 - 1) := by
        have := Real.rpow_lt_rpow_of_exponent_lt hy1 (by linarith : (-2 : ℝ) < β - 1 - 1)
        rwa [Real.rpow_neg hy0.le 2, Real.rpow_two] at this
      rw [show 0 + (1 - β) * β * (-1 / y ^ 2) - β * ((β - 1) * y ^ (β - 1 - 1)) =
          (1 - β) * β * (y ^ (β - 1 - 1) - (y ^ 2)⁻¹) by field_simp; ring]
      exact mul_pos (by nlinarith) (sub_pos.mpr hpow_lt)
  have hr1 : homogR β 1 = 0 := by dsimp [homogR]; simp; ring
  have hr'1 : r' 1 < 0 := by dsimp [r']; simp; ring_nf; linarith
  have hsmall : ∃ y0 : ℝ, 1 < y0 ∧ homogR β y0 < 0 := by
    have hcont : ContinuousAt r' 1 :=
      ((((hasDerivAt_const (1 : ℝ) ((2 - β) * (1 - β))).add
        (((hasDerivAt_id (1 : ℝ)).inv one_ne_zero).const_mul ((1 - β) * β))).sub
        ((hrp (β - 1) 1 zero_lt_one).const_mul β))).continuousAt
    obtain ⟨δ, hδ, hδ_neg⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually (gt_mem_nhds hr'1))
    refine ⟨1 + δ / 2, by linarith, ?_⟩
    have hanti := strictAntiOn_Icc_of_hd (a := 1) (b := 1 + δ / 2)
      (fun z hz ↦ hrd z hz.1) fun z hz ↦ hδ_neg (by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1, hz.2])
    simpa [hr1] using
      hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : 1 < 1 + δ / 2)
  have hbig : ∃ y1 : ℝ, 1 < y1 ∧ 0 < homogR β y1 := by
    have hc : 0 < (2 - β) * (1 - β) := by nlinarith
    have hpow_lim : Tendsto (fun y : ℝ ↦ y ^ (β - 1)) atTop (𝓝 0) := by
      rw [show β - 1 = -(1 - β) by ring]; exact tendsto_rpow_neg_atTop (sub_pos.mpr hβ2)
    have hev : ∀ᶠ y in atTop, (1 : ℝ) < y ∧ y ^ (β - 1) < (2 - β) * (1 - β) / 2 ∧
        (β ^ 2 - 3 * β + 1) + 1 < ((2 - β) * (1 - β) / 2) * y :=
      (eventually_gt_atTop (1 : ℝ)).and
        ((hpow_lim.eventually (gt_mem_nhds (half_pos hc))).and
          ((tendsto_id.const_mul_atTop (half_pos hc)).eventually_gt_atTop _))
    obtain ⟨y1, hy1, hpow, hlin⟩ := hev.exists
    refine ⟨y1, hy1, ?_⟩
    have hy0 : 0 < y1 := by linarith
    have hlog_nn : 0 ≤ (1 - β) * β * Real.log y1 :=
      mul_nonneg (by nlinarith) (Real.log_nonneg hy1.le)
    have hyβ : y1 ^ β = y1 * y1 ^ (β - 1) := by
      calc y1 ^ β = y1 ^ (1 + (β - 1)) := by congr 1; ring
        _ = y1 * y1 ^ (β - 1) := by rw [Real.rpow_add hy0, Real.rpow_one]
    dsimp [homogR]; rw [hyβ]; nlinarith
  obtain ⟨y0, hy0, hry0⟩ := hsmall
  obtain ⟨y1, hy1, hry1⟩ := hbig
  have hy0_lt_y1 : y0 < y1 := by
    by_contra hle; push Not at hle
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope (homogR β) r' hy1
      (fun z hz ↦ (hrd z hz.1).continuousAt.continuousWithinAt) (fun z hz ↦ hrd z hz.1.le)
    have hc_pos : 0 < r' c := by rw [hc_eq, hr1, sub_zero]; exact div_pos hry1 (sub_pos.mpr hy1)
    have hmono := strictMonoOn_convex_of_hd (convex_Ici y1)
      (fun z hz ↦ hrd z (by linarith [mem_Ici.mp hz])) fun z hz ↦ by
        rw [interior_Ici] at hz
        exact lt_trans hc_pos (hr'_mono hc.1.le
          (mem_Ici.mpr (by linarith [hy1, mem_Ioi.mp hz])) (lt_trans hc.2 hz))
    rcases eq_or_lt_of_le hle with rfl | hgt
    · linarith
    · linarith [hmono le_rfl hgt.le hgt]
  obtain ⟨yHat, hyHat_mem, hyHat_zero⟩ := intermediate_value_Icc hy0_lt_y1.le
    (fun z hz ↦ (hrd z (by linarith [hz.1])).continuousAt.continuousWithinAt) ⟨hry0.le, hry1.le⟩
  have hyHat_gt1 : 1 < yHat := lt_of_lt_of_le hy0 hyHat_mem.1
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope (homogR β) r' hyHat_gt1
    (fun z hz ↦ (hrd z hz.1).continuousAt.continuousWithinAt) (fun z hz ↦ hrd z hz.1.le)
  have hc_zero : r' c = 0 := by rw [hc_eq, hyHat_zero, hr1, sub_self, zero_div]
  have hr_anti : StrictAntiOn (homogR β) (Icc 1 c) :=
    strictAntiOn_Icc_of_hd (fun z hz ↦ hrd z hz.1) fun z hz ↦ by
      rw [← hc_zero]; exact hr'_mono hz.1.le hc.1.le hz.2
  have hr_mono : StrictMonoOn (homogR β) (Ici c) :=
    strictMonoOn_convex_of_hd (convex_Ici c)
      (fun z hz ↦ hrd z (by linarith [hc.1, mem_Ici.mp hz])) fun z hz ↦ by
        rw [interior_Ici] at hz; rw [← hc_zero]
        exact hr'_mono hc.1.le (mem_Ici.mpr (by linarith [hc.1, mem_Ioi.mp hz])) hz
  refine ⟨yHat, hyHat_gt1, hyHat_zero, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · by_cases hyc : y ≤ c
    · simpa [hr1] using hr_anti ⟨le_rfl, hc.1.le⟩ ⟨hy.1.le, hyc⟩ hy.1
    · push Not at hyc; simpa [hyHat_zero] using hr_mono hyc.le hc.2.le hy.2
  · simpa [hyHat_zero] using hr_mono hc.2.le (le_trans hc.2.le (mem_Ioi.mp hy).le) hy

private lemma homogV_y_pos_atTop {β : ℝ} (hβ1 : 2 / 3 < β) (hβ2 : β < 1) :
    ∀ᶠ y in atTop, 0 < (y - 1) ^ 2 / (y ^ β + 1) - y * (Real.log y - 1) - 1 := by
  have hlog_lim : Tendsto (fun y : ℝ ↦ Real.log y / y ^ (1 - β)) atTop (𝓝 0) := by
    simpa [Real.rpow_neg_eq_inv_rpow, div_eq_mul_inv] using
      (isLittleO_log_rpow_atTop (sub_pos.mpr hβ2)).tendsto_div_nhds_zero
  filter_upwards [eventually_gt_atTop (2 : ℝ),
    hlog_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))] with y hy2 hsmall
  have ⟨hy1, hy0⟩ : 1 < y ∧ 0 < y := ⟨by linarith, by linarith⟩
  have hyβ_gt1 : 1 < y ^ β := Real.one_lt_rpow hy1 (by linarith)
  have hyβ_pos : 0 < y ^ β := by linarith
  have h1 : (1 / 8) * (y * y ^ (1 - β)) ≤ (y - 1) ^ 2 / (y ^ β + 1) := by
    have hpow : y * y ^ (1 - β) = y ^ 2 / y ^ β := by
      rw [eq_div_iff hyβ_pos.ne', mul_assoc, ← Real.rpow_add hy0,
        show 1 - β + β = (1 : ℝ) by ring, Real.rpow_one, sq]
    rw [hpow, show (1 / 8) * (y ^ 2 / y ^ β) = (y / 2) ^ 2 / (2 * y ^ β) by ring]
    exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2)
      (by positivity) (by linarith)
  have h3 := (div_lt_iff₀ (Real.rpow_pos_of_pos hy0 (1 - β))).mp hsmall
  nlinarith

/-- Lemma 9.1 (`\ref{lem9.1}`, `\ref{e152}`, `\ref{e153}`): for $\beta \in (2/3, 1)$,
$\frac{(y - 1)^2}{y^\beta + 1} - y(\ln y - 1) - 1$ is negative for $y \downarrow 1$ and positive
for $y \to \infty$. -/
theorem lemma_9_1 {β : ℝ} (hβ1 : 2 / 3 < β) (hβ2 : β < 1) :
    (∀ᶠ y in 𝓝[>] (1 : ℝ), (y - 1) ^ 2 / (y ^ β + 1) - y * (Real.log y - 1) - 1 < 0) ∧
      (∀ᶠ y in atTop, 0 < (y - 1) ^ 2 / (y ^ β + 1) - y * (Real.log y - 1) - 1) := by
  refine ⟨?_, homogV_y_pos_atTop hβ1 hβ2⟩
  obtain ⟨hpd, hp'd, yHat, hyHat, _, hr_neg, _⟩ := homogP_deriv_data hβ1 hβ2
  have hp1 : homogP β 1 = 0 := by rw [homogP_def]; simp
  have hp'1 : homogP' β 1 = 0 := by dsimp [homogP']; simp
  have hp'_anti := strictAntiOn_Icc_of_hd (a := 1) (b := yHat) (fun y hy ↦ hp'd y hy.1)
    fun y hy ↦ mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (by linarith [hy.1]) _) (hr_neg y hy)
  have hp_anti := strictAntiOn_Icc_of_hd (a := 1) (b := yHat) (fun y hy ↦ hpd y hy.1)
    fun y hy ↦ by simpa [hp'1] using hp'_anti ⟨le_rfl, hyHat.le⟩ ⟨hy.1.le, hy.2.le⟩ hy.1
  filter_upwards [Ioo_mem_nhdsGT hyHat] with y hy
  have hy0 : 0 < y := by linarith [hy.1]
  rw [homogV_y_eq_homogP hy0]
  have hp_neg : homogP β y < 0 := by
    simpa [hp1] using hp_anti ⟨le_rfl, hyHat.le⟩ ⟨hy.1.le, hy.2.le⟩ hy.1
  exact mul_neg_of_pos_of_neg (by positivity) hp_neg

/-- Lemma 9.2 (`\ref{lem9.2}`, `\ref{e159}`–`\ref{e164}`): for $\beta \in (2/3, 1)$, $p(1) = 0$,
$p(y) < 0$ for $y \downarrow 1$, $p(y) > 0$ for $y \to \infty$, and $p$ has a unique inflection
point $\hat{y} > 1$ separating strict concavity on $(1, \hat{y})$ from strict convexity on
$(\hat{y}, \infty)$. -/
theorem lemma_9_2 {β : ℝ} (hβ1 : 2 / 3 < β) (hβ2 : β < 1) :
    homogP β 1 = 0 ∧
      (∀ᶠ y in 𝓝[>] (1 : ℝ), homogP β y < 0) ∧
      (∀ᶠ y in atTop, 0 < homogP β y) ∧
      ∃! yHat : ℝ, 1 < yHat ∧
        StrictConcaveOn ℝ (Ioo 1 yHat) (homogP β) ∧
        StrictConvexOn ℝ (Ioi yHat) (homogP β) := by
  have hp1 : homogP β 1 = 0 := by rw [homogP_def]; simp
  obtain ⟨hsmall, hlarge⟩ := lemma_9_1 hβ1 hβ2
  have hp_small : ∀ᶠ y in 𝓝[>] (1 : ℝ), homogP β y < 0 := by
    filter_upwards [self_mem_nhdsWithin, hsmall] with y hy hneg
    have hy0 : 0 < y := by linarith [mem_Ioi.mp hy]
    rw [homogV_y_eq_homogP hy0] at hneg
    exact neg_of_mul_neg_right hneg (by positivity)
  have hp_large : ∀ᶠ y in atTop, 0 < homogP β y := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hlarge] with y hy0 hpos
    rw [homogV_y_eq_homogP hy0] at hpos
    exact pos_of_mul_pos_right hpos (by positivity)
  obtain ⟨hpd, hp'd, yHat, hyHat, _, hr_neg, hr_pos⟩ := homogP_deriv_data hβ1 hβ2
  have hp_deriv2 : ∀ y, 1 < y → deriv^[2] (homogP β) y = y ^ (-β - 1) * homogR β y := fun y hy ↦ by
    change deriv (deriv (homogP β)) y = _
    have hev : deriv (homogP β) =ᶠ[𝓝 y] homogP' β := by
      filter_upwards [Ioi_mem_nhds hy] with z hz; exact (hpd z hz.le).deriv
    rw [hev.deriv_eq, (hp'd y hy.le).deriv]
  have hconc : StrictConcaveOn ℝ (Ioo 1 yHat) (homogP β) :=
    strictConcaveOn_of_deriv2_neg (convex_Ioo 1 yHat)
      (fun y hy ↦ (hpd y hy.1.le).continuousAt.continuousWithinAt) fun y hy ↦ by
        rw [interior_Ioo] at hy; rw [hp_deriv2 y hy.1]
        exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (by linarith [hy.1]) _) (hr_neg y hy)
  have hconv : StrictConvexOn ℝ (Ioi yHat) (homogP β) :=
    strictConvexOn_of_deriv2_pos (convex_Ioi yHat)
      (fun y hy ↦ (hpd y (le_trans hyHat.le (mem_Ioi.mp hy).le)).continuousAt.continuousWithinAt)
      fun y hy ↦ by
        rw [interior_Ioi] at hy; rw [hp_deriv2 y (lt_trans hyHat hy)]
        exact mul_pos (Real.rpow_pos_of_pos (by linarith [hyHat, mem_Ioi.mp hy]) _) (hr_pos y hy)
  refine ⟨hp1, hp_small, hp_large, yHat, ⟨hyHat, hconc, hconv⟩, ?_⟩
  rintro y' ⟨hy'1, hconc', hconv'⟩
  have h_no_lt : ∀ u v : ℝ, 1 < u → u < v →
      StrictConvexOn ℝ (Ioi u) (homogP β) → StrictConcaveOn ℝ (Ioo 1 v) (homogP β) → False := by
    intro u v hu1 huv hcv hcc
    set a : ℝ := (2 * u + v) / 3
    set b : ℝ := (u + 2 * v) / 3
    have hab : a ≠ b := by dsimp [a, b]; linarith
    have ha_cv : a ∈ Ioi u := mem_Ioi.mpr (by dsimp [a]; linarith)
    have hb_cv : b ∈ Ioi u := mem_Ioi.mpr (by dsimp [b]; linarith)
    have ha_cc : a ∈ Ioo 1 v := ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
    have hb_cc : b ∈ Ioo 1 v := ⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩
    have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
    exact lt_asymm
      (hcv.2 ha_cv hb_cv hab hhalf hhalf (by norm_num))
      (hcc.2 ha_cc hb_cc hab hhalf hhalf (by norm_num))
  rcases lt_trichotomy y' yHat with hlt | rfl | hgt
  · exact absurd (h_no_lt y' yHat hy'1 hlt hconv' hconc) id
  · rfl
  · exact absurd (h_no_lt yHat y' hyHat hgt hconv hconc') id

/-- Unique zero $x(\alpha) > 1$ of $V(x, \alpha)$ for $\alpha \in (1, 3/2)$ (`\ref{e147}`). -/
noncomputable def homogVZero (α : ℝ) : ℝ :=
  Classical.epsilon (fun x ↦ 1 < x ∧ homogV x α = 0)

private lemma homogP_unique_zero {β : ℝ} (hβ1 : 2 / 3 < β) (hβ2 : β < 1) :
    ∃ y0 : ℝ, 1 < y0 ∧ homogP β y0 = 0 ∧
      (∀ y : ℝ, 1 < y → y < y0 → homogP β y < 0) ∧
      (∀ y : ℝ, y0 < y → 0 < homogP β y) := by
  obtain ⟨hpd, hp'd, yHat, hyHat, _, hr_neg, hr_pos⟩ := homogP_deriv_data hβ1 hβ2
  have hp1 : homogP β 1 = 0 := by rw [homogP_def]; simp
  have hp'1 : homogP' β 1 = 0 := by dsimp [homogP']; simp
  have hp'_anti := strictAntiOn_Icc_of_hd (a := 1) (b := yHat) (fun y hy ↦ hp'd y hy.1)
    fun y hy ↦ mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (by linarith [hy.1]) _) (hr_neg y hy)
  have hp_anti := strictAntiOn_Icc_of_hd (a := 1) (b := yHat) (fun y hy ↦ hpd y hy.1)
    fun y hy ↦ by simpa [hp'1] using hp'_anti ⟨le_rfl, hyHat.le⟩ ⟨hy.1.le, hy.2.le⟩ hy.1
  have hp_yHat_neg : homogP β yHat < 0 := by
    simpa [hp1] using hp_anti ⟨le_rfl, hyHat.le⟩ ⟨hyHat.le, le_rfl⟩ hyHat
  have hp'_yHat_neg : homogP' β yHat < 0 := by
    simpa [hp'1] using hp'_anti ⟨le_rfl, hyHat.le⟩ ⟨hyHat.le, le_rfl⟩ hyHat
  have hp'_mono := strictMonoOn_convex_of_hd (convex_Ici yHat)
    (fun y hy ↦ hp'd y (le_trans hyHat.le (mem_Ici.mp hy))) fun y hy ↦ by
      rw [interior_Ici] at hy
      exact mul_pos (Real.rpow_pos_of_pos (by linarith [hyHat, mem_Ioi.mp hy]) _) (hr_pos y hy)
  obtain ⟨_, _, hp_large, _⟩ := lemma_9_2 hβ1 hβ2
  obtain ⟨y1, hy1_gt, hp_y1_pos⟩ := ((eventually_gt_atTop yHat).and hp_large).exists
  obtain ⟨y0, hy0_mem, hp_y0⟩ := intermediate_value_Icc hy1_gt.le
    (fun y hy ↦ (hpd y (le_trans hyHat.le hy.1)).continuousAt.continuousWithinAt)
    ⟨hp_yHat_neg.le, hp_y1_pos.le⟩
  have hyHat_lt_y0 : yHat < y0 :=
    lt_of_le_of_ne hy0_mem.1 fun h ↦ by rw [h, hp_y0] at hp_yHat_neg; exact lt_irrefl 0 hp_yHat_neg
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope (homogP β) (homogP' β) hyHat_lt_y0
    (fun y hy ↦ (hpd y (le_trans hyHat.le hy.1)).continuousAt.continuousWithinAt)
    (fun y hy ↦ hpd y (le_trans hyHat.le hy.1.le))
  have hp'_c_pos : 0 < homogP' β c := by
    rw [hc_eq, hp_y0]; exact div_pos (by linarith) (sub_pos.mpr hyHat_lt_y0)
  obtain ⟨ym, hym_mem, hp'_ym⟩ := intermediate_value_Icc hc.1.le
    (fun y hy ↦ (hp'd y (le_trans hyHat.le hy.1)).continuousAt.continuousWithinAt)
    ⟨hp'_yHat_neg.le, hp'_c_pos.le⟩
  have hyHat_lt_ym : yHat < ym :=
    lt_of_le_of_ne hym_mem.1 fun h ↦ by rw [h, hp'_ym] at hp'_yHat_neg; linarith
  have hym_lt_y0 : ym < y0 := lt_of_le_of_lt hym_mem.2 hc.2
  have hp_anti2 := strictAntiOn_Icc_of_hd (a := yHat) (b := ym)
    (fun y hy ↦ hpd y (le_trans hyHat.le hy.1)) fun y hy ↦ by
      rw [← hp'_ym]; exact hp'_mono hy.1.le hym_mem.1 hy.2
  have hp_mono := strictMonoOn_convex_of_hd (convex_Ici ym)
    (fun y hy ↦ hpd y (le_trans (le_trans hyHat.le hym_mem.1) (mem_Ici.mp hy))) fun y hy ↦ by
      rw [interior_Ici] at hy; rw [← hp'_ym]
      exact hp'_mono hym_mem.1 (le_trans hym_mem.1 (mem_Ioi.mp hy).le) hy
  refine ⟨y0, lt_trans hyHat hyHat_lt_y0, hp_y0, fun y hy1 hy_lt ↦ ?_, fun y hy_gt ↦ ?_⟩
  · by_cases h1 : y ≤ yHat
    · simpa [hp1] using hp_anti ⟨le_rfl, hyHat.le⟩ ⟨hy1.le, h1⟩ hy1
    · push Not at h1
      by_cases h2 : y ≤ ym
      · exact lt_of_lt_of_le (hp_anti2 ⟨le_rfl, hyHat_lt_ym.le⟩ ⟨h1.le, h2⟩ h1) hp_yHat_neg.le
      · push Not at h2; simpa [hp_y0] using hp_mono h2.le hym_lt_y0.le hy_lt
  · simpa [hp_y0] using hp_mono hym_lt_y0.le (le_trans hym_lt_y0.le hy_gt.le) hy_gt

/-- Existence, uniqueness, sign change, and critical-temperature relation for $x(\alpha)$
(`\ref{e147}`, Section 9). -/
theorem homogVZero_spec {α : ℝ} (hα1 : 1 < α) (hα2 : α < 3 / 2) :
    1 < homogVZero α ∧
      homogV (homogVZero α) α = 0 ∧
      (∀ x : ℝ, 1 < x → homogV x α = 0 → x = homogVZero α) ∧
      (∀ x : ℝ, 1 < x → x < homogVZero α → homogV x α < 0) ∧
      (∀ x : ℝ, homogVZero α < x → 0 < homogV x α) ∧
      homogCriticalTempPrime (homogVZero α + 1) = α * Real.log (homogVZero α) := by
  have hα_pos : 0 < α := by linarith
  set β : ℝ := 1 / α
  have hβ1 : 2 / 3 < β := by dsimp [β]; rw [lt_div_iff₀ hα_pos]; linarith
  have hβ2 : β < 1 := (div_lt_one hα_pos).mpr hα1
  obtain ⟨y0, hy0, hp0, hp_neg, hp_pos⟩ := homogP_unique_zero hβ1 hβ2
  have hy0_pos : 0 < y0 := by linarith
  set x0 : ℝ := y0 ^ β
  have hx0_gt1 : 1 < x0 := Real.one_lt_rpow hy0 (by linarith)
  have hx0_pos : 0 < x0 := by linarith
  have hx0_pow : x0 ^ α = y0 := by
    dsimp [x0, β]; rw [← Real.rpow_mul hy0_pos.le, one_div_mul_cancel hα_pos.ne', Real.rpow_one]
  have hV_sign : ∀ x : ℝ, 1 < x →
      (x < x0 → homogV x α < 0) ∧ (x = x0 → homogV x α = 0) ∧ (x0 < x → 0 < homogV x α) := by
    intro x hx1
    have hx0 : 0 < x := by linarith
    have hrel := (homogV_eq_y_form hx0 hα_pos).2
    have hfac : 0 < (x ^ α) ^ β / ((x ^ α) ^ β + 1) := by
      have : 0 < (x ^ α) ^ β := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hx0 α) β
      positivity
    refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_, fun hgt ↦ ?_⟩
    · rw [hrel]
      have hy_lt : x ^ α < y0 := by rw [← hx0_pow]; exact Real.rpow_lt_rpow hx0.le hlt hα_pos
      exact mul_neg_of_pos_of_neg hfac (hp_neg _ (Real.one_lt_rpow hx1 hα_pos) hy_lt)
    · rw [hrel, heq, hx0_pow, hp0, mul_zero]
    · rw [hrel]
      have hy_gt : y0 < x ^ α := by rw [← hx0_pow]; exact Real.rpow_lt_rpow hx0_pos.le hgt hα_pos
      exact mul_pos hfac (hp_pos _ hy_gt)
  have hV0 : homogV x0 α = 0 := (hV_sign x0 hx0_gt1).2.1 rfl
  have huniq : ∀ x : ℝ, 1 < x → homogV x α = 0 → x = x0 := fun x hx1 hVx ↦ by
    rcases lt_trichotomy x x0 with hlt | rfl | hgt
    · linarith [(hV_sign x hx1).1 hlt]
    · rfl
    · linarith [(hV_sign x hx1).2.2 hgt]
  have hε := Classical.epsilon_spec (p := fun x ↦ 1 < x ∧ homogV x α = 0) ⟨x0, hx0_gt1, hV0⟩
  have hε_gt1 : 1 < homogVZero α := hε.1
  have hε_V : homogV (homogVZero α) α = 0 := hε.2
  have hε_eq : homogVZero α = x0 := huniq _ hε_gt1 hε_V
  refine ⟨hε_gt1, hε_V, fun x hx1 hVx ↦ (huniq x hx1 hVx).trans hε_eq.symm,
    fun x hx1 hlt ↦ (hV_sign x hx1).1 (hε_eq ▸ hlt),
    fun x hgt ↦ (hV_sign x (lt_trans hε_gt1 hgt)).2.2 (hε_eq ▸ hgt), ?_⟩
  have hq : 2 < homogVZero α + 1 := by linarith
  have hx_pos : 0 < homogVZero α := by linarith
  have ht_pos : 0 < α * Real.log (homogVZero α) := mul_pos hα_pos (Real.log_pos hε_gt1)
  have hQ0 : homogQPoly (homogVZero α + 1) (α * Real.log (homogVZero α)) = 0 := by
    rw [homogQPoly_def, show Real.exp (α * Real.log (homogVZero α)) = homogVZero α ^ α by
      rw [mul_comm, Real.exp_mul, Real.exp_log hx_pos]]
    rw [homogV_def] at hε_V
    linarith [show (1 / (homogVZero α + 1)) * (homogVZero α ^ α - 1) ^ 2 =
      (homogVZero α ^ α - 1) ^ 2 / (homogVZero α + 1) by ring]
  rw [homogQPoly_eq_mul_deriv hq] at hQ0
  have hfac_pos : 0 < 2 * (Real.exp (α * Real.log (homogVZero α)) + (homogVZero α + 1) - 1) ^ 2 /
      ((homogVZero α + 1) - 1) := by
    have : 0 < Real.exp (α * Real.log (homogVZero α)) + (homogVZero α + 1) - 1 := by
      linarith [Real.exp_pos (α * Real.log (homogVZero α))]
    have : 0 < homogVZero α + 1 - 1 := by linarith
    positivity
  have hd0 : deriv (homogK (homogVZero α + 1)) (α * Real.log (homogVZero α)) = 0 :=
    (mul_eq_zero.mp hQ0).resolve_left hfac_pos.ne'
  exact ((homogCriticalTempPrime_spec hq).2.2.2.2 _ ht_pos hd0).symm

/-- Partial derivative $\frac{\partial V}{\partial \alpha}(x, \alpha)$ (`\ref{e166}`). -/
theorem hasDerivAt_homogV_alpha {x : ℝ} (hx : 1 < x) (α : ℝ) :
    HasDerivAt (fun a ↦ homogV x a)
      (x ^ α * Real.log x * (2 * ((x ^ α - 1) / (x + 1)) - α * Real.log x)) α := by
  have hx0 : 0 < x := by linarith
  have hpow : HasDerivAt (fun a : ℝ ↦ x ^ a) (x ^ α * Real.log x) α := by
    have h0 : HasDerivAt (fun a : ℝ ↦ Real.exp (Real.log x * a))
        (Real.exp (Real.log x * α) * (Real.log x * 1)) α :=
      ((hasDerivAt_id α).const_mul (Real.log x)).exp
    exact (h0.congr_of_eventuallyEq
      (Eventually.of_forall fun a ↦ Real.rpow_def_of_pos hx0 a)).congr_deriv
      (by rw [← Real.rpow_def_of_pos hx0 α]; ring)
  have h1 := ((((hpow.sub_const 1).pow 2).div_const (x + 1)).sub
    ((((hasDerivAt_id α).mul_const (Real.log x)).sub_const 1).mul hpow) |>.sub_const
      1).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ (homogV_def x _).symm)
  refine h1.congr_deriv ?_
  have hx1 : x + 1 ≠ 0 := by linarith
  simp only [id_eq, Nat.cast_ofNat]; field_simp; ring

/-- Lemma 9.3 (`\ref{lem9.3}`, `\ref{e165}`–`\ref{e170}`): for $\alpha \in (1, 3/2)$ and
$x \ge x(\alpha)$, $\frac{\partial V}{\partial \alpha}(x, \alpha) > 0$. -/
theorem lemma_9_3 {α x : ℝ} (hα1 : 1 < α) (hα2 : α < 3 / 2) (hx : homogVZero α ≤ x) :
    0 < deriv (fun a ↦ homogV x a) α := by
  obtain ⟨hx0_gt1, hV0, _, _, hV_pos, _⟩ := homogVZero_spec hα1 hα2
  have ⟨hx1, hx0⟩ : 1 < x ∧ 0 < x := ⟨lt_of_lt_of_le hx0_gt1 hx, by linarith⟩
  have hV_nn : 0 ≤ homogV x α := by
    rcases eq_or_lt_of_le hx with rfl | hgt
    · exact hV0.ge
    · exact (hV_pos x hgt).le
  rw [(hasDerivAt_homogV_alpha hx1 α).deriv]
  set y : ℝ := x ^ α
  have hy1 : 1 < y := Real.one_lt_rpow hx1 (by linarith)
  have ⟨hy0, hy1_pos, hlogx⟩ : 0 < y ∧ 0 < y - 1 ∧ 0 < Real.log x :=
    ⟨by linarith, by linarith, Real.log_pos hx1⟩
  have hlogy : Real.log y = α * Real.log x := Real.log_rpow hx0 α
  have hge : (y / (y - 1)) * Real.log y - 1 ≤ (y - 1) / (x + 1) := by
    rw [homogV_def] at hV_nn
    have hV' : (Real.log y - 1) * y + 1 ≤ (y - 1) ^ 2 / (x + 1) := by
      dsimp [y] at hlogy ⊢; rw [hlogy]; linarith
    have hx1_pos : 0 < x + 1 := by linarith
    have hdiv : ((Real.log y - 1) * y + 1) / (y - 1) ≤ (y - 1) / (x + 1) := by
      rw [div_le_div_iff₀ hy1_pos hx1_pos]; nlinarith [(le_div_iff₀ hx1_pos).mp hV']
    have hid : ((Real.log y - 1) * y + 1) / (y - 1) = (y / (y - 1)) * Real.log y - 1 := by
      have : y - 1 ≠ 0 := hy1_pos.ne'
      field_simp; ring
    rwa [hid] at hdiv
  have hlog_ineq : 2 * (y - 1) < (y + 1) * Real.log y := by
    have hpsi := homogPsi_sub_one_pos (by linarith : 2 < y + 1)
    rw [add_sub_cancel_right] at hpsi
    have hid : homogPsi (y + 1) y = (y / (y + 1)) * ((y + 1) * Real.log y - 2 * (y - 1)) := by
      rw [homogPsi_def]
      have : y + 1 ≠ 0 := by linarith
      field_simp; ring
    rw [hid] at hpsi
    linarith [pos_of_mul_pos_right hpsi (by positivity : 0 < y / (y + 1)).le]
  have hbr_pos : 0 < 2 * ((y - 1) / (x + 1)) - α * Real.log x := by
    rw [← hlogy]
    have hstep : 0 < 2 * ((y / (y - 1)) * Real.log y - 1) - Real.log y := by
      have hid : 2 * ((y / (y - 1)) * Real.log y - 1) - Real.log y =
          ((y + 1) * Real.log y - 2 * (y - 1)) / (y - 1) := by
        have : y - 1 ≠ 0 := hy1_pos.ne'
        field_simp; ring
      rw [hid]; exact div_pos (by linarith) hy1_pos
    linarith
  exact mul_pos (mul_pos hy0 hlogx) hbr_pos

/-- Strict anti-monotonicity of $x(\alpha)$ on $(1, 3/2)$ (Section 9). -/
theorem homogVZero_strictAntiOn : StrictAntiOn homogVZero (Ioo 1 (3 / 2)) := by
  intro α1 hα1 α2 hα2 hlt
  obtain ⟨hx1_gt1, _, _, _, _, hT1⟩ := homogVZero_spec hα1.1 hα1.2
  obtain ⟨hx2_gt1, _, _, _, _, hT2⟩ := homogVZero_spec hα2.1 hα2.2
  have h1 : homogCriticalTempPrime (homogVZero α1 + 1) / Real.log (homogVZero α1 + 1 - 1) = α1 := by
    rw [add_sub_cancel_right, hT1, mul_div_cancel_right₀ _ (Real.log_pos hx1_gt1).ne']
  have h2 : homogCriticalTempPrime (homogVZero α2 + 1) / Real.log (homogVZero α2 + 1 - 1) = α2 := by
    rw [add_sub_cancel_right, hT2, mul_div_cancel_right₀ _ (Real.log_pos hx2_gt1).ne']
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with heq | hgt
  · rw [heq] at h1; linarith
  · have hq1 : homogVZero α1 + 1 ∈ Ioi (2 : ℝ) := mem_Ioi.mpr (by linarith)
    have hq2 : homogVZero α2 + 1 ∈ Ioi (2 : ℝ) := mem_Ioi.mpr (by linarith)
    have hanti := homogCriticalTempPrime_div_log_strictAntiOn hq1 hq2 (by linarith)
    linarith

/-! ### Part C: Section 5, Section 6, and Appendix B Corollaries -/

/-- Failure of the first Newton iterand $\frac{\tau - 3}{\tau - 2} T$ to be a universal upper
bound for $t_c'(\tau, q)$ (`\ref{e28}`): for every $\tau \ge 4$, eventually as $q \to \infty$,
$\frac{\tau - 3}{\tau - 2} T(q) < t_c'(\tau, q)$. -/
theorem newton_iterand_paretoTcPrime_not_upper_bound {τ : ℝ} (hτ : 4 ≤ τ) :
    ∀ᶠ q in atTop, ((τ - 3) / (τ - 2)) * homogTcPrime q < paretoTcPrime τ q := by
  have hdiff_lim : Tendsto (fun q : ℝ ↦
      paretoTcPrime τ q / Real.log (q - 1) -
        ((τ - 3) / (τ - 2)) * (homogCriticalTempPrime q / Real.log (q - 1)))
      atTop (𝓝 (1 - ((τ - 3) / (τ - 2)) * 1)) :=
    (tendsto_paretoTcPrime_div_log hτ).sub
      (tendsto_homogCriticalTempPrime_div_log_atTop.const_mul ((τ - 3) / (τ - 2)))
  have hpos_lim : 0 < 1 - ((τ - 3) / (τ - 2)) * 1 := by
    linarith [(div_lt_one (by linarith : 0 < τ - 2)).mpr (by linarith : τ - 3 < τ - 2)]
  filter_upwards [eventually_gt_atTop (2 : ℝ),
    hdiff_lim.eventually (lt_mem_nhds hpos_lim)] with q hq hdiff
  have hlog : 0 < Real.log (q - 1) := Real.log_pos (by linarith)
  rw [homogCriticalTempPrime_eq_homogTcPrime hq] at hdiff
  have hdiv : ((τ - 3) / (τ - 2)) * homogTcPrime q / Real.log (q - 1) <
      paretoTcPrime τ q / Real.log (q - 1) := by rw [mul_div_assoc]; linarith
  exact (div_lt_div_iff_of_pos_right hlog).mp hdiv

/-- Asymptotic sandwich and $\gamma_c$ upper bound for $\alpha \in (1, 2(\tau - 2)/(\tau - 1))$
(`\ref{e90}`, `\ref{e91}`). -/
theorem paretoGammac_eventually_lt_alpha {τ α : ℝ} (hτ : 4 ≤ τ) (hα1 : 1 < α)
    (hα2 : α < 2 * (τ - 2) / (τ - 1)) :
    ∀ᶠ q in atTop,
      α * Real.log (q - 1) < paretoTc τ q ∧
        paretoTc τ q < 2 * ((τ - 2) / (τ - 1)) * Real.log (q - 1) ∧
        paretoGammac τ q < paretoTc τ q * (1 + q / ((q - 1) ^ α - 1)) := by
  filter_upwards [eventually_gt_atTop (2 : ℝ),
    (tendsto_paretoTc_div_log hτ).eventually (lt_mem_nhds hα2)] with q hq hdiv
  have ⟨hq1, hq1_pos, hq0⟩ : 1 < q - 1 ∧ 0 < q - 1 ∧ 0 < q :=
    ⟨by linarith, by linarith, by linarith⟩
  have hlow : α * Real.log (q - 1) < paretoTc τ q := (lt_div_iff₀ (Real.log_pos hq1)).mp hdiv
  refine ⟨hlow, paretoTc_lt_two_mul_log hτ hq, ?_⟩
  have htc_pos : 0 < paretoTc τ q := (paretoTc_spec hτ hq).1
  have hgam := (paretoGammac_bounds hτ hq).2
  have hexp_gt : (q - 1) ^ α < Real.exp (paretoTc τ q) := by
    rw [Real.rpow_def_of_pos hq1_pos, mul_comm]; exact Real.exp_lt_exp.mpr hlow
  have hden_pos : 0 < (q - 1) ^ α - 1 := by
    linarith [Real.one_lt_rpow hq1 (by linarith : 0 < α)]
  have hfrac : q / (Real.exp (paretoTc τ q) - 1) < q / ((q - 1) ^ α - 1) := by gcongr
  nlinarith

/-- Explicit Appendix B sufficient criterion for $\mathcal{K}(x \ln p) < 0$ and
$x < t_c(\tau, p + 1) / \ln p$ (`\ref{b16}`, `\ref{b17}`, `\ref{b18}`). -/
theorem paretoK_neg_of_appB_criterion {τ ε p : ℝ} (hτ : 4 ≤ τ) (hε0 : 0 < ε)
    (hε1 : ε < (τ - 3) / (τ - 1)) (hp : 1 < p) :
    let x : ℝ := 2 * ((τ - 2) / (τ - 1)) - ε
    2 / Real.log p + (τ - 3) * x / (τ - 2 + x * Real.log p) <
        ((τ - 1) / (τ - 2)) * ε * p ^ (x - 1) →
      annealedK (paretoWeightMeasure τ) (p + 1) (x * Real.log p) < 0 ∧
        x < paretoTc τ (p + 1) / Real.log p := by
  intro x hcrit
  have ⟨hτ1, hτ2, hτ3, hp0, hlogp⟩ :
      0 < τ - 1 ∧ 0 < τ - 2 ∧ 0 < τ - 3 ∧ 0 < p ∧ 0 < Real.log p :=
    ⟨by linarith, by linarith, by linarith, by linarith, Real.log_pos hp⟩
  have hx_gt : 1 < x := by
    have : 2 * ((τ - 2) / (τ - 1)) - (τ - 3) / (τ - 1) = 1 := by
      have : τ - 1 ≠ 0 := hτ1.ne'; field_simp; ring
    dsimp [x]; linarith
  have hx_lt : x < 2 := by
    have : (τ - 2) / (τ - 1) < 1 := (div_lt_one hτ1).mpr (by linarith)
    dsimp [x]; linarith
  have hx_pos : 0 < x := by linarith
  have hr := (paretoR_bounds hp hx_gt hx_lt).2
  have hD := (paretoD_mul_bounds hτ hp hx_pos.le).2
  have hK_neg : annealedK (paretoWeightMeasure τ) (p + 1) (x * Real.log p) < 0 := by
    rw [paretoK_at_mul_log hτ hp hx_pos.le]
    have hpx_pos : 0 < p ^ (x - 1) := Real.rpow_pos_of_pos hp0 (x - 1)
    have h1 : 2 * ((τ - 2) / (τ - 1)) * (paretoR p x / Real.log p) <
        ((τ - 2) / (τ - 1)) * (2 / Real.log p) * (1 / p ^ (x - 1)) :=
      lt_of_lt_of_eq (show 2 * ((τ - 2) / (τ - 1)) * (paretoR p x / Real.log p) <
        2 * ((τ - 2) / (τ - 1)) * ((1 / p ^ (x - 1)) / Real.log p) by gcongr) (by ring)
    have h2 : ((τ - 2) * (τ - 3) / (τ - 1)) * x * (p * paretoD τ (p + 1) (x * Real.log p)) <
        ((τ - 2) / (τ - 1)) * ((τ - 3) * x / (τ - 2 + x * Real.log p)) * (1 / p ^ (x - 1)) :=
      lt_of_lt_of_eq (show ((τ - 2) * (τ - 3) / (τ - 1)) * x *
          (p * paretoD τ (p + 1) (x * Real.log p)) <
        ((τ - 2) * (τ - 3) / (τ - 1)) * x *
          ((1 / p ^ (x - 1)) * (1 / (τ - 2 + x * Real.log p))) by gcongr) (by ring)
    have h3 : 0 < x / (p + 1) := by positivity
    have hmul : (2 / Real.log p + (τ - 3) * x / (τ - 2 + x * Real.log p)) * (1 / p ^ (x - 1)) <
        ((τ - 1) / (τ - 2)) * ε := by rw [mul_one_div, div_lt_iff₀ hpx_pos]; exact hcrit
    have h4 : ((τ - 2) / (τ - 1)) *
        (2 / Real.log p + (τ - 3) * x / (τ - 2 + x * Real.log p)) * (1 / p ^ (x - 1)) < ε := by
      have hfac : 0 < (τ - 2) / (τ - 1) := by positivity
      have h5 : ((τ - 2) / (τ - 1)) *
          ((2 / Real.log p + (τ - 3) * x / (τ - 2 + x * Real.log p)) * (1 / p ^ (x - 1))) <
          ((τ - 2) / (τ - 1)) * (((τ - 1) / (τ - 2)) * ε) := by gcongr
      have hid : ((τ - 2) / (τ - 1)) * (((τ - 1) / (τ - 2)) * ε) = ε := by
        have : τ - 1 ≠ 0 := hτ1.ne'; have : τ - 2 ≠ 0 := hτ2.ne'; field_simp
      linarith
    have hx_sub : x - 2 * ((τ - 2) / (τ - 1)) = -ε := by dsimp [x]; ring
    exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
  exact ⟨hK_neg, (lt_div_iff₀ hlogp).mpr
    ((paretoK_neg_iff hτ (by linarith) (mul_pos hx_pos hlogp)).mp hK_neg)⟩

/-- Conditional lower bound on $t_c(\tau, p + 1) / \ln p$ from the conjectured lower bound
(`\ref{b19}`). -/
theorem paretoTc_div_log_of_conjectured_lower {τ ε p : ℝ} (hτ : 5 ≤ τ) (hε : 0 < ε)
    (hp : 1 < p)
    (hconj : 2 * ((τ - 5) / (τ - 4)) * Real.log p < paretoTc τ (p + 1))
    (hcond : 6 / ε < (τ - 1) * (τ - 4)) :
    2 * ((τ - 2) / (τ - 1)) - ε < paretoTc τ (p + 1) / Real.log p := by
  have ⟨hτ1, hτ4, hlogp⟩ : 0 < τ - 1 ∧ 0 < τ - 4 ∧ 0 < Real.log p :=
    ⟨by linarith, by linarith, Real.log_pos hp⟩
  have hgap : 6 / ((τ - 1) * (τ - 4)) < ε := by
    rw [div_lt_iff₀ (mul_pos hτ1 hτ4)]; linarith [(div_lt_iff₀ hε).mp hcond]
  have hid : 2 * ((τ - 2) / (τ - 1)) - 2 * ((τ - 5) / (τ - 4)) = 6 / ((τ - 1) * (τ - 4)) := by
    have : τ - 1 ≠ 0 := hτ1.ne'; have : τ - 4 ≠ 0 := hτ4.ne'; field_simp; ring
  linarith [(lt_div_iff₀ hlogp).mpr hconj]

end Papers.arxiv_2508_21409
