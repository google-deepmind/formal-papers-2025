module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanan Zhao, Qiaoli Dong, Yufei Zhao,
   Chunlin Wu, "A fast iterative thresholding and support-and-scale shrinking algorithm (fits3)
   for non-lipschitz group sparse optimization (i): the case of least-squares fidelity",
   arXiv:2501.04491v1, https://arxiv.org/abs/2501.04491. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Papers.arxiv_2501_04491.GroupModel

/-!
# Concave Non-Lipschitz Regularizers, Objective, and Inertial Lyapunov Potential

This module formalizes the standing regularizer predicate `IsRegularizer`, its concrete `t ^ q`
and `log (t ^ q + 1)` instances, generalized inverses of `ψ`, `ψ'`, and `ψ''`, and the
least-squares group-sparse objective and inertial Lyapunov functionals for `FITS³`.

## Main declarations

* `Papers.arxiv_2501_04491.IsRegularizer`,
  `Papers.arxiv_2501_04491.IsRegularizer.deriv_pos`,
  `Papers.arxiv_2501_04491.IsRegularizer.le_add_deriv_mul`,
  `Papers.arxiv_2501_04491.IsRegularizer.lipschitzOn_deriv`,
  `Papers.arxiv_2501_04491.isRegularizer_rpow`,
  `Papers.arxiv_2501_04491.isRegularizer_log_rpow`,
  `Papers.arxiv_2501_04491.exists_lsc_assumption21_not_continuousOn`.
* `Papers.arxiv_2501_04491.regInv`, `Papers.arxiv_2501_04491.regDerivInv`,
  `Papers.arxiv_2501_04491.regDeriv2Inv`,
  `Papers.arxiv_2501_04491.apply_regInv`, `Papers.arxiv_2501_04491.regDerivInv_pos`,
  `Papers.arxiv_2501_04491.regDeriv2Inv_pos`, `Papers.arxiv_2501_04491.apply_regDeriv2Inv`.
* `Papers.arxiv_2501_04491.objective`, `Papers.arxiv_2501_04491.objective_rpow_eq`,
  `Papers.arxiv_2501_04491.isBounded_sublevel_objective`,
  `Papers.arxiv_2501_04491.exists_isMinOn_objective`,
  `Papers.arxiv_2501_04491.objective_pos_of_b_ne_zero`,
  `Papers.arxiv_2501_04491.objective_zero_lt_of_b_eq_zero`.
* `Papers.arxiv_2501_04491.lyapunovH`, `Papers.arxiv_2501_04491.lyapunovHWithLp`.

## Source correspondence

Anchored to `FITS3-group.tex` (`arXiv:2501.04491v1`, submitted
2025-01-08):

* Eq. (1) (`FITS3-group.tex`, lines 144–146): `objective`, `objective_pos_of_b_ne_zero`,
  `isBounded_sublevel_objective`, `exists_isMinOn_objective`, `objective_zero_lt_of_b_eq_zero`.
* Eq. (2) (`FITS3-group.tex`, lines 163–165): `objective_rpow_eq`.
* Assumption 2.1 (`FITS3-group.tex`, lines 306–312): `IsRegularizer`, `isRegularizer_rpow`,
  `isRegularizer_log_rpow`, `regInv`, `regDerivInv`, `regDeriv2Inv`,
  `exists_lsc_assumption21_not_continuousOn`.
* Remark 2.1(i) (`FITS3-group.tex`, lines 321–323): `IsRegularizer.lipschitzOn_deriv`.
* Eq. (17) (`FITS3-group.tex`, lines 968–970): `lyapunovH`, `lyapunovHWithLp`.

## Formalization Notes

* `IsRegularizer` makes `ContinuousOn ψ (Set.Ici 0)` explicit alongside the clauses written in
  Assumption 2.1 (`FITS3-group.tex`, lines 306–312): the paper's convergence proofs explicitly rely
  on the continuity of `objective` and `lyapunovH` (`FITS3-group.tex`, lines 1215, 1217, 1659,
  1673), whereas continuity at `0` does not follow from concavity, lower semicontinuity,
  coercivity, `ψ(0) = 0`, `C²` smoothness on `(0, +∞)`, `ψ'(0+) = +∞`, and monotonicity of `ψ''`
  on `(0, +∞)` alone (witnessed by `exists_lsc_assumption21_not_continuousOn`).
-/

public section

noncomputable section

open Filter Set Topology
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2501_04491

/-! ### Concave Non-Lipschitz Regularizers and Generalized Inverses -/

section Regularizers

/-- Standing regularizer assumptions on `ψ : ℝ → ℝ`: `ψ(0) = 0`, nonnegative, continuous, concave,
and coercive on `[0, +∞)`, `C²` on `(0, +∞)`, `ψ'(0+) = +∞`, and `ψ''` nondecreasing on
`(0, +∞)`. -/
structure IsRegularizer (ψ : ℝ → ℝ) : Prop where
  /-- Normalization at the origin: `ψ 0 = 0`. -/
  map_zero : ψ 0 = 0
  /-- Nonnegativity on `[0, +∞)`. -/
  nonneg : ∀ t ≥ 0, 0 ≤ ψ t
  /-- Continuity on `[0, +∞)`. -/
  continuousOn : ContinuousOn ψ (Set.Ici 0)
  /-- Concavity on `[0, +∞)`. -/
  concaveOn : ConcaveOn ℝ (Set.Ici 0) ψ
  /-- Coercivity `lim_{t → +∞} ψ(t) = +∞`. -/
  coercive : Filter.Tendsto ψ Filter.atTop Filter.atTop
  /-- `C²` smoothness on `(0, +∞)`. -/
  contDiffOn : ContDiffOn ℝ 2 ψ (Set.Ioi 0)
  /-- Non-Lipschitz singularity at the origin: `lim_{t → 0+} ψ'(t) = +∞`. -/
  deriv_tendsto_atTop : Filter.Tendsto (deriv ψ) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop
  /-- Monotonicity (nondecreasing) of `ψ''` on `(0, +∞)`. -/
  monotoneOn_deriv2 : MonotoneOn (deriv (deriv ψ)) (Set.Ioi 0)

namespace IsRegularizer

variable {ψ : ℝ → ℝ}

/-- Differentiability of a regularizer `ψ` at every `t > 0`. -/
theorem differentiableAt (hψ : IsRegularizer ψ) {t : ℝ} (ht : 0 < t) : DifferentiableAt ℝ ψ t :=
  ((hψ.contDiffOn.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableOn
    one_ne_zero t ht).differentiableAt (Ioi_mem_nhds ht)

/-- Differentiability of `deriv ψ` at every `t > 0`. -/
theorem differentiableAt_deriv (hψ : IsRegularizer ψ) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ (deriv ψ) t :=
  ((hψ.contDiffOn.deriv_of_isOpen isOpen_Ioi (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
    |>.differentiableOn one_ne_zero t ht).differentiableAt (Ioi_mem_nhds ht)

/-- Continuity of `deriv ψ` on `(0, +∞)`. -/
theorem continuousOn_deriv (hψ : IsRegularizer ψ) : ContinuousOn (deriv ψ) (Set.Ioi 0) :=
  hψ.contDiffOn.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)

/-- Continuity of `deriv (deriv ψ)` on `(0, +∞)`. -/
theorem continuousOn_deriv2 (hψ : IsRegularizer ψ) : ContinuousOn (deriv (deriv ψ)) (Set.Ioi 0) :=
  (hψ.contDiffOn.deriv_of_isOpen isOpen_Ioi (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
    |>.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl

/-- Antitonicity (nonincreasing property) of `deriv ψ` on `(0, +∞)`. -/
theorem deriv_antitoneOn (hψ : IsRegularizer ψ) : AntitoneOn (deriv ψ) (Set.Ioi 0) :=
  (hψ.concaveOn.subset Ioi_subset_Ici_self (convex_Ioi 0)).antitoneOn_deriv
    fun _ ht ↦ hψ.differentiableAt ht

/-- Strict positivity `0 < deriv ψ t` for every `t > 0`. -/
theorem deriv_pos (hψ : IsRegularizer ψ) {t : ℝ} (ht : 0 < t) : 0 < deriv ψ t := by
  by_contra hle; push Not at hle
  obtain ⟨M, hM⟩ := eventually_atTop.mp (tendsto_atTop.mp hψ.coercive (ψ t + 1))
  let u := max M (t + 1)
  have htu : t < u := lt_of_lt_of_le (by linarith) (le_max_right M (t + 1))
  have hu_val : ψ t + 1 ≤ ψ u := hM u (le_max_left M (t + 1))
  have hslope := hψ.concaveOn.slope_le_deriv ht.le (ht.trans htu).le htu (hψ.differentiableAt ht)
  rw [slope_def_field] at hslope
  have hpos_slope : 0 < (ψ u - ψ t) / (u - t) := div_pos (by linarith) (sub_pos.mpr htu)
  linarith

/-- Strict monotonicity of `ψ` on `[0, +∞)`. -/
theorem strictMonoOn (hψ : IsRegularizer ψ) : StrictMonoOn ψ (Set.Ici 0) := by
  intro a ha b hb hab
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope ψ hab
    (hψ.continuousOn.mono fun _ hx ↦ le_trans ha hx.1)
    (fun _ hx ↦ (hψ.differentiableAt (lt_of_le_of_lt ha hx.1)).differentiableWithinAt)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hsub : 0 < ψ b - ψ a := by
    have := mul_pos (hψ.deriv_pos (lt_of_le_of_lt ha hc.1)) hba
    rwa [hslope, div_mul_cancel₀ _ hba.ne'] at this
  linarith

/-- Strict positivity `0 < ψ t` for every `t > 0`. -/
theorem pos_of_pos (hψ : IsRegularizer ψ) {t : ℝ} (ht : 0 < t) : 0 < ψ t := by
  simpa [hψ.map_zero] using hψ.strictMonoOn (le_refl 0) ht.le ht

/-- Nonpositivity `deriv (deriv ψ) t ≤ 0` of the second derivative on `(0, +∞)`. -/
theorem deriv2_nonpos (hψ : IsRegularizer ψ) {t : ℝ} (ht : 0 < t) : deriv (deriv ψ) t ≤ 0 := by
  rw [← derivWithin_of_isOpen isOpen_Ioi ht]; exact hψ.deriv_antitoneOn.derivWithin_nonpos

/-- Concave tangent-line upper bound `ψ s ≤ ψ t + deriv ψ t * (s - t)` for `t > 0` and `s ≥ 0`. -/
theorem le_add_deriv_mul (hψ : IsRegularizer ψ) {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) :
    ψ s ≤ ψ t + deriv ψ t * (s - t) := by
  rcases lt_trichotomy s t with hst | rfl | hts
  · have hslope := hψ.concaveOn.deriv_le_slope hs ht.le hst (hψ.differentiableAt ht)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hst)] at hslope; linarith
  · simp
  · have hslope := hψ.concaveOn.slope_le_deriv ht.le hs hts (hψ.differentiableAt ht)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hts)] at hslope; linarith

/-- Local Lipschitz continuity of `deriv ψ` on `[c, +∞)` for any `c > 0`. -/
theorem lipschitzOn_deriv (hψ : IsRegularizer ψ) {c : ℝ} (hc : 0 < c) :
    ∃ L > 0, ∀ t ≥ c, ∀ s ≥ c, |deriv ψ t - deriv ψ s| ≤ L * |t - s| := by
  let L : ℝ := |deriv (deriv ψ) c| + 1
  refine ⟨L, by positivity, fun t ht s hs ↦ ?_⟩
  have hdiff : ∀ x ∈ Set.Ici c, DifferentiableAt ℝ (deriv ψ) x := fun x hx ↦
    hψ.differentiableAt_deriv (lt_of_lt_of_le hc hx)
  have hbound : ∀ x ∈ Set.Ici c, ‖deriv (deriv ψ) x‖ ≤ L := fun x hx ↦ by
    have hxpos : 0 < x := lt_of_lt_of_le hc hx
    have h1 : deriv (deriv ψ) c ≤ deriv (deriv ψ) x := hψ.monotoneOn_deriv2 hc hxpos hx
    rw [Real.norm_eq_abs, abs_of_nonpos (hψ.deriv2_nonpos hxpos)]
    linarith [neg_le_abs (deriv (deriv ψ) c)]
  simpa [Real.norm_eq_abs] using
    (convex_Ici c).norm_image_sub_le_of_norm_deriv_le hdiff hbound hs ht

end IsRegularizer

/-- Concrete regularizer instance `ψ₁(t) = t ^ q` for `0 < q < 1`. -/
theorem isRegularizer_rpow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    IsRegularizer (fun t : ℝ ↦ t ^ q) where
  map_zero := Real.zero_rpow hq0.ne'
  nonneg _ ht := Real.rpow_nonneg ht q
  continuousOn := (continuous_id.rpow_const fun _ ↦ Or.inr hq0.le).continuousOn
  concaveOn := Real.concaveOn_rpow hq0.le hq1.le
  coercive := tendsto_rpow_atTop hq0
  contDiffOn _ hx := (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hx)).contDiffWithinAt
  deriv_tendsto_atTop := by
    rw [Real.deriv_rpow_const' q]
    exact (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hq1)).const_mul_atTop hq0
  monotoneOn_deriv2 := by
    intro a ha b hb hab
    have hd : deriv (deriv fun t : ℝ ↦ t ^ q) = fun t ↦ q * ((q - 1) * t ^ (q - 1 - 1)) := by
      rw [Real.deriv_rpow_const' q]
      ext t
      rw [deriv_const_mul_field, Real.deriv_rpow_const' (q - 1)]
    rw [hd]
    have hneg : q * (q - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq0.le (by linarith)
    have hrpow : b ^ (q - 1 - 1) ≤ a ^ (q - 1 - 1) :=
      Real.rpow_le_rpow_of_nonpos ha hab (by linarith)
    simpa only [mul_assoc] using mul_le_mul_of_nonpos_left hrpow hneg

/-- Concrete regularizer instance `ψ₂(t) = log(t ^ q + 1)` for `0 < q < 1`. -/
theorem isRegularizer_log_rpow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    IsRegularizer (fun t : ℝ ↦ Real.log (t ^ q + 1)) := by
  let f : ℝ → ℝ := fun t ↦ t ^ q + 1
  have hf_pos : ∀ t ≥ 0, 0 < f t := fun _ ht ↦
    add_pos_of_nonneg_of_pos (Real.rpow_nonneg ht q) zero_lt_one
  have hd1 : ∀ t > 0, deriv (fun s : ℝ ↦ Real.log (s ^ q + 1)) t =
      q * t ^ (q - 1) / (t ^ q + 1) := fun t ht ↦ by
    have h1 : HasDerivAt f (q * t ^ (q - 1)) t := by
      simpa [f] using (Real.hasDerivAt_rpow_const (p := q) (Or.inl ht.ne')).add_const 1
    simpa [f, div_eq_inv_mul, mul_comm] using (h1.log (hf_pos t ht.le).ne').deriv
  have hd2 : ∀ t > 0, deriv (deriv fun s : ℝ ↦ Real.log (s ^ q + 1)) t =
      -(q * (1 - q) * t ^ (q - 2) + q * t ^ (2 * q - 2)) / (t ^ q + 1) ^ 2 := fun t ht ↦ by
    have heq : (deriv fun s : ℝ ↦ Real.log (s ^ q + 1)) =ᶠ[𝓝 t]
        fun s ↦ q * s ^ (q - 1) / (s ^ q + 1) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs using hd1 s hs
    rw [heq.deriv_eq]
    have hnum : HasDerivAt (fun s : ℝ ↦ q * s ^ (q - 1)) (q * ((q - 1) * t ^ (q - 1 - 1))) t :=
      (Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl ht.ne')).const_mul q
    have hden : HasDerivAt (fun s : ℝ ↦ s ^ q + 1) (q * t ^ (q - 1)) t := by
      simpa using (Real.hasDerivAt_rpow_const (p := q) (Or.inl ht.ne')).add_const 1
    have hquot := (hnum.div hden (hf_pos t ht.le).ne').deriv
    change deriv (fun s : ℝ ↦ q * s ^ (q - 1) / (s ^ q + 1)) t = _ at hquot
    rw [hquot]
    congr 1
    have hp1 : t ^ (q - 1 - 1) * t ^ q = t ^ (2 * q - 2) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    have hp2 : t ^ (q - 1) * t ^ (q - 1) = t ^ (2 * q - 2) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    have hp3 : t ^ (q - 1 - 1) = t ^ (q - 2) := by congr 1; ring
    calc
      q * ((q - 1) * t ^ (q - 1 - 1)) * (t ^ q + 1) - q * t ^ (q - 1) * (q * t ^ (q - 1))
        = q * (q - 1) * (t ^ (q - 1 - 1) * t ^ q) + q * (q - 1) * t ^ (q - 1 - 1) -
            q ^ 2 * (t ^ (q - 1) * t ^ (q - 1)) := by ring
      _ = -(q * (1 - q) * t ^ (q - 2) + q * t ^ (2 * q - 2)) := by rw [hp1, hp2, hp3]; ring
  refine
    { map_zero := by simp [Real.zero_rpow hq0.ne']
      nonneg := fun t ht ↦ Real.log_nonneg (by linarith [Real.rpow_nonneg ht q])
      continuousOn := ContinuousOn.log
        (((continuous_id.rpow_const fun _ ↦ Or.inr hq0.le).add continuous_const).continuousOn)
        (fun t ht ↦ (hf_pos t ht).ne')
      concaveOn := by
        have hf_conc : ConcaveOn ℝ (Set.Ici 0) f :=
          (Real.concaveOn_rpow hq0.le hq1.le).add (concaveOn_const 1 (convex_Ici 0))
        refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
        have hlin : a • f x + b • f y ≤ f (a • x + b • y) := hf_conc.2 hx hy ha hb hab
        have hpos_comb : 0 < a • f x + b • f y := by
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · simp only [zero_smul, zero_add] at hab ⊢
            subst hab; simpa using hf_pos y hy
          · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hf_pos x hx))
              (mul_nonneg hb (hf_pos y hy).le)
        calc
          a • Real.log (f x) + b • Real.log (f y)
            ≤ Real.log (a • f x + b • f y) :=
              strictConcaveOn_log_Ioi.concaveOn.2 (hf_pos x hx) (hf_pos y hy) ha hb hab
          _ ≤ Real.log (f (a • x + b • y)) := Real.log_le_log hpos_comb hlin
      coercive :=
        Real.tendsto_log_atTop.comp ((tendsto_rpow_atTop hq0).atTop_add tendsto_const_nhds)
      contDiffOn := fun t ht ↦
        (((Real.contDiffAt_rpow_const_of_ne (ne_of_gt ht)).add contDiffAt_const).log
          (hf_pos t ht.le).ne').contDiffWithinAt
      deriv_tendsto_atTop := by
        have heq : (deriv fun s : ℝ ↦ Real.log (s ^ q + 1)) =ᶠ[𝓝[>] 0]
            fun t ↦ (t ^ q + 1)⁻¹ * (q * t ^ (q - 1)) := by
          filter_upwards [eventually_mem_nhdsWithin] with t ht
          rw [hd1 t ht, div_eq_inv_mul]
        rw [tendsto_congr' heq]
        have h1 : Tendsto (fun t : ℝ ↦ (t ^ q + 1)⁻¹) (𝓝[>] 0) (𝓝 1) := by
          have hc : ContinuousAt (fun t : ℝ ↦ (t ^ q + 1)⁻¹) 0 :=
            ContinuousAt.inv₀ (((continuous_id.rpow_const fun _ ↦ Or.inr hq0.le).add
              continuous_const).continuousAt) (by simp [Real.zero_rpow hq0.ne'])
          simpa [Real.zero_rpow hq0.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
        exact Tendsto.pos_mul_atTop zero_lt_one h1
          ((tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hq1)).const_mul_atTop hq0)
      monotoneOn_deriv2 := fun a ha b hb hab ↦ by
        rw [hd2 a ha, hd2 b hb, neg_div, neg_div, neg_le_neg_iff]
        have hq1_pos : 0 ≤ q * (1 - q) := mul_nonneg hq0.le (by linarith)
        have hnum_le : q * (1 - q) * b ^ (q - 2) + q * b ^ (2 * q - 2) ≤
            q * (1 - q) * a ^ (q - 2) + q * a ^ (2 * q - 2) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha hab (by linarith)) hq1_pos)
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha hab (by linarith)) hq0.le)
        have hden_le : (a ^ q + 1) ^ 2 ≤ (b ^ q + 1) ^ 2 :=
          pow_le_pow_left₀ (hf_pos a ha.le).le
            (by linarith [Real.rpow_le_rpow ha.le hab hq0.le]) 2
        have hden_a : 0 < (a ^ q + 1) ^ 2 := pow_pos (hf_pos a ha.le) 2
        have hnum_b : 0 ≤ q * (1 - q) * b ^ (q - 2) + q * b ^ (2 * q - 2) :=
          add_nonneg (mul_nonneg hq1_pos (Real.rpow_nonneg hb.le _))
            (mul_nonneg hq0.le (Real.rpow_nonneg hb.le _))
        exact le_trans (div_le_div_of_nonneg_left hnum_b hden_a hden_le)
          (div_le_div_of_nonneg_right hnum_le hden_a.le) }

/-- Inverse `ψ⁻¹(y)` of a regularizer `ψ` on `[0, +∞)`, defined as `sSup {t ≥ 0 | ψ t ≤ y}`. -/
def regInv (ψ : ℝ → ℝ) (y : ℝ) : ℝ := sSup {t : ℝ | 0 ≤ t ∧ ψ t ≤ y}

/-- Generalized inverse `(ψ')⁻¹(y)` of `deriv ψ` on `(0, +∞)`, defined as
`sInf {t > 0 | deriv ψ t ≤ y}`. -/
def regDerivInv (ψ : ℝ → ℝ) (y : ℝ) : ℝ := sInf {t : ℝ | 0 < t ∧ deriv ψ t ≤ y}

/-- Generalized inverse `(ψ'')⁻¹(y)` of `deriv (deriv ψ)` on `(0, +∞)` for `y < 0`, defined as
`sInf {t > 0 | y ≤ deriv (deriv ψ) t}`. -/
def regDeriv2Inv (ψ : ℝ → ℝ) (y : ℝ) : ℝ := sInf {t : ℝ | 0 < t ∧ y ≤ deriv (deriv ψ) t}

/-- Definitional unfolding of `regInv`. -/
theorem regInv_def (ψ : ℝ → ℝ) (y : ℝ) : regInv ψ y = sSup {t : ℝ | 0 ≤ t ∧ ψ t ≤ y} := by rfl

/-- Definitional unfolding of `regDerivInv`. -/
theorem regDerivInv_def (ψ : ℝ → ℝ) (y : ℝ) :
    regDerivInv ψ y = sInf {t : ℝ | 0 < t ∧ deriv ψ t ≤ y} := by rfl

/-- Definitional unfolding of `regDeriv2Inv`. -/
theorem regDeriv2Inv_def (ψ : ℝ → ℝ) (y : ℝ) :
    regDeriv2Inv ψ y = sInf {t : ℝ | 0 < t ∧ y ≤ deriv (deriv ψ) t} := by rfl

private lemma bddAbove_regInv_set {ψ : ℝ → ℝ} (hψ : IsRegularizer ψ) (y : ℝ) :
    BddAbove {t : ℝ | 0 ≤ t ∧ ψ t ≤ y} := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp (tendsto_atTop.mp hψ.coercive (y + 1))
  refine ⟨max M 0, fun t ht ↦ ?_⟩
  by_contra hgt; push Not at hgt
  linarith [ht.2, hM t (le_trans (le_max_left M 0) hgt.le)]

/-- Nonnegativity `0 ≤ regInv ψ y` for `y ≥ 0` under `IsRegularizer ψ`. -/
theorem regInv_nonneg {ψ : ℝ → ℝ} (hψ : IsRegularizer ψ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ regInv ψ y :=
  le_csSup (bddAbove_regInv_set hψ y) ⟨le_refl 0, by simpa [hψ.map_zero] using hy⟩

/-- If `0 ≤ t` and `ψ t ≤ y`, then `t ≤ regInv ψ y`. -/
theorem le_regInv_of_le {ψ : ℝ → ℝ} (hψ : IsRegularizer ψ) {t y : ℝ} (ht : 0 ≤ t)
    (hle : ψ t ≤ y) : t ≤ regInv ψ y := le_csSup (bddAbove_regInv_set hψ y) ⟨ht, hle⟩

/-- Exact inverse evaluation `ψ (regInv ψ y) = y` for every `y ≥ 0`. -/
theorem apply_regInv {ψ : ℝ → ℝ} (hψ : IsRegularizer ψ) {y : ℝ} (hy : 0 ≤ y) :
    ψ (regInv ψ y) = y := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp (tendsto_atTop.mp hψ.coercive (y + 1))
  let B := max M 1
  have hyB : y ≤ ψ B := by linarith [hM B (le_max_left M 1)]
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc (by positivity : 0 ≤ B)
    (hψ.continuousOn.mono Icc_subset_Ici_self) ⟨by simpa [hψ.map_zero] using hy, hyB⟩
  have hsup : regInv ψ y = t₀ := by
    refine le_antisymm ?_ (le_regInv_of_le hψ ht₀_mem.1 ht₀_eq.le)
    refine csSup_le ⟨0, le_refl 0, by simpa [hψ.map_zero] using hy⟩ fun t ht ↦ ?_
    by_contra hlt; push Not at hlt
    linarith [ht.2, ht₀_eq, hψ.strictMonoOn ht₀_mem.1 ht.1 hlt]
  rw [hsup, ht₀_eq]

/-- Equivalence `t ≤ regInv ψ y ↔ ψ t ≤ y` for `t ≥ 0` and `y ≥ 0`. -/
theorem le_regInv_iff {ψ : ℝ → ℝ} (hψ : IsRegularizer ψ) {t y : ℝ} (ht : 0 ≤ t) (hy : 0 ≤ y) :
    t ≤ regInv ψ y ↔ ψ t ≤ y := by
  refine ⟨fun h ↦ ?_, le_regInv_of_le hψ ht⟩
  rw [← apply_regInv hψ hy]
  exact hψ.strictMonoOn.monotoneOn ht (regInv_nonneg hψ hy) h

/-- Strict positivity `0 < regDerivInv ψ y` whenever `∃ t > 0, deriv ψ t ≤ y`. -/
theorem regDerivInv_pos {ψ : ℝ → ℝ} (hψ : IsRegularizer ψ) {y : ℝ}
    (hne : ∃ t > 0, deriv ψ t ≤ y) : 0 < regDerivInv ψ y := by
  have hev : ∀ᶠ t in 𝓝 0, t ∈ Set.Ioi 0 → y + 1 ≤ deriv ψ t :=
    eventually_nhdsWithin_iff.mp (tendsto_atTop.mp hψ.deriv_tendsto_atTop (y + 1))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine lt_of_lt_of_le (half_pos hδ) (le_csInf ?_ ?_)
  · obtain ⟨t, ht, hty⟩ := hne; exact ⟨t, ht, hty⟩
  · rintro t ⟨ht, hty⟩
    by_contra hlt; push Not at hlt
    have hdist : dist t 0 < δ := by rw [Real.dist_0_eq_abs, abs_of_pos ht]; linarith
    linarith [hball hdist ht]

/-- Lower bound `regDerivInv ψ y ≤ t` whenever `0 < t` and `deriv ψ t ≤ y`. -/
theorem regDerivInv_le_of_deriv_le {ψ : ℝ → ℝ} {t y : ℝ} (ht : 0 < t) (hle : deriv ψ t ≤ y) :
    regDerivInv ψ y ≤ t :=
  csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨ht, hle⟩

/-- Exact inverse identity `regDerivInv ψ (deriv ψ t) = t` when `deriv ψ` is strictly decreasing
on `(0, +∞)`. -/
theorem regDerivInv_apply_eq {ψ : ℝ → ℝ} (hanti : StrictAntiOn (deriv ψ) (Set.Ioi 0))
    {t : ℝ} (ht : 0 < t) : regDerivInv ψ (deriv ψ t) = t := by
  refine le_antisymm (regDerivInv_le_of_deriv_le ht le_rfl) ?_
  refine le_csInf ⟨t, ht, le_rfl⟩ fun s ⟨hs, hle⟩ ↦ ?_
  by_contra hlt; push Not at hlt
  exact not_lt_of_ge hle (hanti hs ht hlt)

/-- Strict positivity `0 < regDeriv2Inv ψ y` for every `y < 0` under `IsRegularizer ψ`. -/
theorem regDeriv2Inv_pos {ψ : ℝ → ℝ} (hψ : IsRegularizer ψ) {y : ℝ} (hy : y < 0) :
    0 < regDeriv2Inv ψ y := by
  have hne : ({t : ℝ | 0 < t ∧ y ≤ deriv (deriv ψ) t}).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ t > 0, deriv (deriv ψ) t < y := fun t ht ↦ by
      by_contra hge; push Not at hge
      have hmem : t ∈ {s : ℝ | 0 < s ∧ y ≤ deriv (deriv ψ) s} := ⟨ht, hge⟩
      rwa [hemp] at hmem
    let d : ℝ := (deriv ψ 1 + 1) / (-y)
    have hd_pos : 0 < d := div_pos (by linarith [hψ.deriv_pos zero_lt_one]) (neg_pos.mpr hy)
    let T : ℝ := 1 + d
    have hT : 1 < T := lt_add_of_pos_right 1 hd_pos
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (deriv ψ) hT
      (hψ.continuousOn_deriv.mono fun _ hs ↦ lt_of_lt_of_le zero_lt_one hs.1)
      (fun _ hs ↦ (hψ.differentiableAt_deriv (lt_trans zero_lt_one hs.1)).differentiableWithinAt)
    have hT1 : 0 < T - 1 := sub_pos.mpr hT
    have hdiff_val : deriv ψ T - deriv ψ 1 < y * (T - 1) := by
      have := mul_lt_mul_of_pos_right (hall c (lt_trans zero_lt_one hc.1)) hT1
      rwa [hslope, div_mul_cancel₀ _ hT1.ne'] at this
    have hprod : y * (T - 1) = -(deriv ψ 1 + 1) := by
      have hsub : T - 1 = (deriv ψ 1 + 1) / (-y) := by dsimp [T, d]; ring
      rw [hsub]; field_simp [hy.ne]
    linarith [hψ.deriv_pos (lt_trans zero_lt_one hT)]
  have hlow : ∃ δ > 0, ∀ t, 0 < t → t < δ → deriv (deriv ψ) t < y := by
    by_contra hno; push Not at hno
    have hall : ∀ t > 0, y ≤ deriv (deriv ψ) t := fun t ht ↦ by
      obtain ⟨s, hs0, hst, hsy⟩ := hno t ht
      exact le_trans hsy (hψ.monotoneOn_deriv2 hs0 ht hst.le)
    have hev1 : ∀ᶠ t in 𝓝[>] 0, deriv ψ 1 - y + 1 ≤ deriv ψ t :=
      tendsto_atTop.mp hψ.deriv_tendsto_atTop (deriv ψ 1 - y + 1)
    have hev2 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
      eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds zero_lt_one)
    obtain ⟨t, ⟨ht_big, ht1⟩, ht_pos⟩ := ((hev1.and hev2).and eventually_mem_nhdsWithin).exists
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (deriv ψ) ht1
      (hψ.continuousOn_deriv.mono fun _ hs ↦ lt_of_lt_of_le ht_pos hs.1)
      (fun _ hs ↦ (hψ.differentiableAt_deriv (lt_trans ht_pos hs.1)).differentiableWithinAt)
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    have hdiff_val : y * (1 - t) ≤ deriv ψ 1 - deriv ψ t := by
      have := mul_le_mul_of_nonneg_right (hall c (lt_trans ht_pos hc.1)) h1t.le
      rwa [hslope, div_mul_cancel₀ _ h1t.ne'] at this
    have ht0 : 0 < t := ht_pos
    have hy1t : y ≤ y * (1 - t) := by nlinarith
    linarith
  obtain ⟨δ, hδ, hδ_lt⟩ := hlow
  refine lt_of_lt_of_le (half_pos hδ) (le_csInf hne fun t ⟨ht, hyt⟩ ↦ ?_)
  by_contra hlt; push Not at hlt
  exact not_lt_of_ge hyt (hδ_lt t ht (by linarith))

/-- Lower bound `regDeriv2Inv ψ y ≤ t` whenever `0 < t` and `y ≤ deriv (deriv ψ) t`. -/
theorem regDeriv2Inv_le_of_le_deriv2 {ψ : ℝ → ℝ} {t y : ℝ} (ht : 0 < t)
    (hle : y ≤ deriv (deriv ψ) t) : regDeriv2Inv ψ y ≤ t :=
  csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨ht, hle⟩

/-- Exact evaluation `deriv (deriv ψ) (regDeriv2Inv ψ y) = y` whenever `y < 0`. -/
theorem apply_regDeriv2Inv {ψ : ℝ → ℝ} (hψ : IsRegularizer ψ) {y : ℝ} (hy : y < 0) :
    deriv (deriv ψ) (regDeriv2Inv ψ y) = y := by
  let c := regDeriv2Inv ψ y
  have hc_pos : 0 < c := regDeriv2Inv_pos hψ hy
  have hcont_c : ContinuousAt (deriv (deriv ψ)) c :=
    hψ.continuousOn_deriv2.continuousAt (Ioi_mem_nhds hc_pos)
  refine le_antisymm ?_ ?_
  · by_contra hgt; push Not at hgt
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      (hcont_c.eventually (Ioi_mem_nhds hgt))
    let s := max (c / 2) (c - δ / 2)
    have hs_pos : 0 < s := lt_of_lt_of_le (half_pos hc_pos) (le_max_left _ _)
    have hs_lt : s < c := max_lt (half_lt_self hc_pos) (by linarith)
    have hdist : dist s c < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
      linarith [le_max_right (c / 2) (c - δ / 2)]
    have hs_gt : y < deriv (deriv ψ) s := hball hdist
    exact not_le_of_gt hs_lt (regDeriv2Inv_le_of_le_deriv2 hs_pos hs_gt.le)
  · by_contra hlt; push Not at hlt
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      (hcont_c.eventually (Iio_mem_nhds hlt))
    have hne : ({t : ℝ | 0 < t ∧ y ≤ deriv (deriv ψ) t}).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hc0 : c = 0 := by dsimp [c]; rw [regDeriv2Inv_def, hemp, Real.sInf_empty]
      linarith
    obtain ⟨t, ⟨ht_pos, hyt⟩, ht_lt⟩ :=
      (csInf_lt_iff ⟨0, fun _ (h : _ ∈ {t : ℝ | 0 < t ∧ y ≤ deriv (deriv ψ) t}) ↦ h.1.le⟩ hne).mp
        (show c < c + δ / 2 by linarith)
    have hc_le_t : c ≤ t := regDeriv2Inv_le_of_le_deriv2 ht_pos hyt
    have hdist : dist t c < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hc_le_t)]; linarith
    exact not_lt_of_ge hyt (hball hdist)

/-- Exact inverse identity `regDeriv2Inv ψ (deriv (deriv ψ) t) = t` when `deriv (deriv ψ)` is
strictly increasing on `(0, +∞)`. -/
theorem regDeriv2Inv_apply_eq {ψ : ℝ → ℝ} (hmono : StrictMonoOn (deriv (deriv ψ)) (Set.Ioi 0))
    {t : ℝ} (ht : 0 < t) : regDeriv2Inv ψ (deriv (deriv ψ) t) = t := by
  refine le_antisymm (regDeriv2Inv_le_of_le_deriv2 ht le_rfl) ?_
  refine le_csInf ⟨t, ht, le_rfl⟩ fun s ⟨hs, hle⟩ ↦ ?_
  by_contra hlt; push Not at hlt
  exact not_lt_of_ge hle (hmono hs ht hlt)

end Regularizers

/-! ### Least-Squares Group-Sparse Objective and Lyapunov Functional -/

section Objective

variable {m n r : ℕ}

/-- Non-convex non-Lipschitz least-squares group-sparse objective
`ℰ(x) = (1 / 2) * ‖A x - b‖₂² + α * ∑_{i=1}^r ψ(‖x_{g_i}‖_p)`. -/
def objective (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α p : ℝ) (ψ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖A.toEuclideanLin x - b‖ ^ 2 + α * ∑ i : Fin r, ψ (groupLpNorm G p x i)

/-- Definitional unfolding of `objective`. -/
theorem objective_def (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α p : ℝ) (ψ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    objective G A b α p ψ x = (1 / 2 : ℝ) * ‖A.toEuclideanLin x - b‖ ^ 2 +
      α * ∑ i : Fin r, ψ (groupLpNorm G p x i) := by rfl

/-- Nonnegativity of `objective G A b α p ψ x` for `α ≥ 0` and `IsRegularizer ψ`. -/
theorem objective_nonneg (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα : 0 ≤ α) (p : ℝ) (ψ : ℝ → ℝ)
    (hψ : IsRegularizer ψ) (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ objective G A b α p ψ x := by
  rw [objective_def]
  exact add_nonneg (by positivity)
    (mul_nonneg hα (Finset.sum_nonneg fun i _ ↦ hψ.nonneg _ (groupLpNorm_nonneg G p x i)))

/-- Continuity of `x ↦ objective G A b α p ψ x` for `p > 0` and `IsRegularizer ψ`. -/
theorem continuous_objective (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) {p : ℝ} (hp : 0 < p) (ψ : ℝ → ℝ)
    (hψ : IsRegularizer ψ) : Continuous (objective G A b α p ψ) := by
  unfold objective
  refine (contDiff_leastSquares (k := 1) A b).continuous.add (continuous_const.mul ?_)
  have hsum : ∀ s : Finset (Fin r),
      Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i ∈ s, ψ (groupLpNorm G p x i)) := fun s ↦ by
    classical
    refine Finset.induction_on s continuous_const fun i s hi ih ↦ ?_
    simp_rw [Finset.sum_insert hi]
    exact (hψ.continuousOn.comp_continuous (continuous_groupLpNorm G hp i)
      fun x ↦ groupLpNorm_nonneg G p x i).add ih
  exact hsum Finset.univ

/-- Coercivity (sublevel boundedness) of `objective G A b α p ψ` for `0 < α`, `0 < p`, and
`IsRegularizer ψ`. -/
theorem isBounded_sublevel_objective (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {α p : ℝ} (hα : 0 < α) (hp : 0 < p)
    (ψ : ℝ → ℝ) (hψ : IsRegularizer ψ) (M : ℝ) :
    Bornology.IsBounded {x : EuclideanSpace ℝ (Fin n) | objective G A b α p ψ x ≤ M} := by
  rw [isBounded_iff_forall_norm_le]
  let y := max (M / α) 0
  have hy : 0 ≤ y := le_max_right _ _
  let C : ℝ := (n : ℝ) ^ max (1 / 2 - 1 / p) 0 * regInv ψ y
  refine ⟨√((r : ℝ) * C ^ 2), fun x hx ↦ ?_⟩
  have hx_le : objective G A b α p ψ x ≤ M := hx
  have hgroup : ∀ i : Fin r, ‖G.restrictGroup i x‖ ≤ C := fun i ↦ by
    have hψ_le : ψ (groupLpNorm G p x i) ≤ y := by
      have hfid : 0 ≤ (1 / 2 : ℝ) * ‖A.toEuclideanLin x - b‖ ^ 2 := by positivity
      have hsum_le : α * ∑ k : Fin r, ψ (groupLpNorm G p x k) ≤ M := by
        linarith [hx_le, objective_def G A b α p ψ x]
      have hsingle : ψ (groupLpNorm G p x i) ≤ ∑ k : Fin r, ψ (groupLpNorm G p x k) :=
        Finset.single_le_sum (fun k _ ↦ hψ.nonneg _ (groupLpNorm_nonneg G p x k))
          (Finset.mem_univ i)
      have hdiv : ψ (groupLpNorm G p x i) ≤ M / α := by
        rw [le_div_iff₀ hα]; linarith [mul_le_mul_of_nonneg_left hsingle hα.le]
      exact le_trans hdiv (le_max_left _ _)
    have hlp_le : groupLpNorm G p x i ≤ regInv ψ y :=
      le_regInv_of_le hψ (groupLpNorm_nonneg G p x i) hψ_le
    rw [← groupLpNorm_two_eq]
    rcases le_or_gt p 2 with hp2 | hp2
    · have h1 : groupLpNorm G 2 x i ≤ groupLpNorm G p x i := by
        rw [groupLpNorm_def, groupLpNorm_def]; exact lpNorm_le_of_le hp hp2 _
      have h2 : (1 : ℝ) ≤ (n : ℝ) ^ max (1 / 2 - 1 / p) 0 := by
        rw [max_eq_right (sub_nonpos.mpr (one_div_le_one_div_of_le hp hp2)), Real.rpow_zero]
      calc
        groupLpNorm G 2 x i ≤ regInv ψ y := le_trans h1 hlp_le
        _ = 1 * regInv ψ y := (one_mul _).symm
        _ ≤ C := mul_le_mul_of_nonneg_right h2 (regInv_nonneg hψ hy)
    · have hhold : groupLpNorm G 2 x i ≤
          (Fintype.card (G.group i) : ℝ) ^ (1 / 2 - 1 / p) * groupLpNorm G p x i := by
        rw [groupLpNorm_def, groupLpNorm_def]
        exact lpNorm_le_card_rpow_mul (γ₁ := 2) (γ₂ := p) (by norm_num) hp2.le
          (fun j : G.group i ↦ x j.1)
      have hcard_le : ((G.group i).card : ℝ) ≤ n := by exact_mod_cast G.card_le i
      have hexp_nonneg : 0 ≤ (1 : ℝ) / 2 - 1 / p :=
        sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hp2.le)
      have hfactor : (Fintype.card (G.group i) : ℝ) ^ (1 / 2 - 1 / p) ≤
          (n : ℝ) ^ max (1 / 2 - 1 / p) 0 := by
        rw [Fintype.card_coe, max_eq_left hexp_nonneg]
        exact Real.rpow_le_rpow (by positivity) hcard_le hexp_nonneg
      exact le_trans hhold (mul_le_mul hfactor hlp_le (groupLpNorm_nonneg G p x i)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  refine Real.le_sqrt_of_sq_le ?_
  rw [G.norm_sq_eq_sum_group]
  calc
    ∑ i : Fin r, ‖G.restrictGroup i x‖ ^ 2
      ≤ ∑ _ : Fin r, C ^ 2 := Finset.sum_le_sum fun i _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (hgroup i) 2
    _ = (r : ℝ) * C ^ 2 := by simp

/-- Global existence of a minimizer of `objective G A b α p ψ` for `0 < α`, `0 < p`, and
`IsRegularizer ψ`. -/
theorem exists_isMinOn_objective (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {α p : ℝ} (hα : 0 < α) (hp : 0 < p)
    (ψ : ℝ → ℝ) (hψ : IsRegularizer ψ) :
    ∃ xstar : EuclideanSpace ℝ (Fin n), IsMinOn (objective G A b α p ψ) Set.univ xstar := by
  obtain ⟨xstar, hxstar⟩ := (continuous_objective G A b α hp ψ hψ).exists_forall_le_of_isBounded 0
    (isBounded_sublevel_objective G A b hα hp ψ hψ (objective G A b α p ψ 0))
  exact ⟨xstar, fun y _ ↦ hxstar y⟩

/-- Specialization of `objective` to `ψ(t) = t ^ q`, giving the `ℓ₂`–`ℓ_{p, q}` objective. -/
theorem objective_rpow_eq (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α p q : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    objective G A b α p (fun t ↦ t ^ q) x =
      (1 / 2 : ℝ) * ‖A.toEuclideanLin x - b‖ ^ 2 + α * lpqQuasiNormRpow G p q x := by
  rw [objective_def G, lpqQuasiNormRpow_def G]

private lemma sum_reg_pos_of_ne_zero (G : GroupPartition n r) {p : ℝ} (hp : 0 < p)
    (ψ : ℝ → ℝ) (hψ : IsRegularizer ψ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    0 < ∑ i : Fin r, ψ (groupLpNorm G p x i) := by
  have hex : ∃ i : Fin r, G.restrictGroup i x ≠ 0 := by
    by_contra hall; push Not at hall; apply hx
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [G.norm_sq_eq_sum_group]; simp [hall]))
  obtain ⟨i₀, hi₀⟩ := hex
  exact lt_of_lt_of_le (hψ.pos_of_pos ((groupLpNorm_pos_iff G hp).mpr hi₀))
    (Finset.single_le_sum (fun i _ ↦ hψ.nonneg _ (groupLpNorm_nonneg G p x i))
      (Finset.mem_univ i₀))

/-- Strict positivity `0 < objective G A b α p ψ x` for `b ≠ 0`, `0 < α`, `0 < p`, and
`IsRegularizer ψ`. -/
theorem objective_pos_of_b_ne_zero (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} (hb : b ≠ 0) {α p : ℝ} (hα : 0 < α) (hp : 0 < p)
    (ψ : ℝ → ℝ) (hψ : IsRegularizer ψ) (x : EuclideanSpace ℝ (Fin n)) :
    0 < objective G A b α p ψ x := by
  by_cases hx : x = 0
  · subst hx; rw [objective_def, map_zero, zero_sub, norm_neg]
    exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (pow_pos (norm_pos_iff.mpr hb) 2))
      (mul_nonneg hα.le (Finset.sum_nonneg fun i _ ↦ hψ.nonneg _ (groupLpNorm_nonneg G p 0 i)))
  · rw [objective_def]
    exact add_pos_of_nonneg_of_pos (by positivity)
      (mul_pos hα (sum_reg_pos_of_ne_zero G hp ψ hψ hx))

/-- When `b = 0`, `x = 0` is the strict unique global minimizer of `objective G A 0 α p ψ`. -/
theorem objective_zero_lt_of_b_eq_zero (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    {α p : ℝ} (hα : 0 < α) (hp : 0 < p) (ψ : ℝ → ℝ) (hψ : IsRegularizer ψ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    objective G A 0 α p ψ 0 < objective G A 0 α p ψ x := by
  have h0 : objective G A 0 α p ψ 0 = 0 := by
    simp [objective_def, groupLpNorm_zero G hp, hψ.map_zero]
  rw [h0, objective_def]
  exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos hα (sum_reg_pos_of_ne_zero G hp ψ hψ hx))

/-- Lyapunov value function `ℋ(x, u) = ℰ(x) + (β (1 - ε) / 2) * ‖x - u‖₂²` on `ℝⁿ × ℝⁿ`. -/
def lyapunovH (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α p : ℝ) (ψ : ℝ → ℝ) (β ε : ℝ)
    (p_xu : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  objective G A b α p ψ p_xu.1 + (β * (1 - ε) / 2) * ‖p_xu.1 - p_xu.2‖ ^ 2

/-- Definitional unfolding of `lyapunovH`. -/
theorem lyapunovH_def (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α p : ℝ) (ψ : ℝ → ℝ) (β ε : ℝ)
    (p_xu : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    lyapunovH G A b α p ψ β ε p_xu =
      objective G A b α p ψ p_xu.1 + (β * (1 - ε) / 2) * ‖p_xu.1 - p_xu.2‖ ^ 2 := by rfl

/-- `L²`-product wrapper `ℋ(x, u)` on `WithLp 2 (ℝⁿ × ℝⁿ)` for Hilbert-space KL analysis. -/
def lyapunovHWithLp (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α p : ℝ) (ψ : ℝ → ℝ) (β ε : ℝ)
    (p_xu : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) : ℝ :=
  lyapunovH G A b α p ψ β ε (WithLp.ofLp p_xu)

/-- Definitional unfolding of `lyapunovHWithLp`. -/
theorem lyapunovHWithLp_def (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α p : ℝ) (ψ : ℝ → ℝ) (β ε : ℝ)
    (p_xu : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    lyapunovHWithLp G A b α p ψ β ε p_xu = lyapunovH G A b α p ψ β ε (WithLp.ofLp p_xu) := by rfl

@[simp, grind =]
theorem lyapunovHWithLp_toLp (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α p : ℝ) (ψ : ℝ → ℝ) (β ε : ℝ)
    (p_xu : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    lyapunovHWithLp G A b α p ψ β ε (WithLp.toLp 2 p_xu) = lyapunovH G A b α p ψ β ε p_xu := by rfl

/-- Nonnegativity of `lyapunovH` for `0 ≤ α`, `0 ≤ β`, `ε ≤ 1`, and `IsRegularizer ψ`. -/
theorem lyapunovH_nonneg (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα : 0 ≤ α) (p : ℝ) (ψ : ℝ → ℝ)
    (hψ : IsRegularizer ψ) {β ε : ℝ} (hβ : 0 ≤ β) (hε : ε ≤ 1)
    (p_xu : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    0 ≤ lyapunovH G A b α p ψ β ε p_xu := by
  rw [lyapunovH_def]
  exact add_nonneg (objective_nonneg G A b hα p ψ hψ p_xu.1)
    (mul_nonneg (div_nonneg (mul_nonneg hβ (sub_nonneg.mpr hε)) (by norm_num)) (sq_nonneg _))

/-- Nonnegativity of `lyapunovHWithLp` for `0 ≤ α`, `0 ≤ β`, `ε ≤ 1`, and `IsRegularizer ψ`. -/
theorem lyapunovHWithLp_nonneg (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα : 0 ≤ α) (p : ℝ) (ψ : ℝ → ℝ)
    (hψ : IsRegularizer ψ) {β ε : ℝ} (hβ : 0 ≤ β) (hε : ε ≤ 1)
    (p_xu : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    0 ≤ lyapunovHWithLp G A b α p ψ β ε p_xu :=
  lyapunovH_nonneg G A b hα p ψ hψ hβ hε (WithLp.ofLp p_xu)

/-- Continuity of `lyapunovH` when `0 < p` and `IsRegularizer ψ`. -/
theorem continuous_lyapunovH (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) {p : ℝ} (hp : 0 < p) (ψ : ℝ → ℝ)
    (hψ : IsRegularizer ψ) (β ε : ℝ) : Continuous (lyapunovH G A b α p ψ β ε) :=
  ((continuous_objective G A b α hp ψ hψ).comp continuous_fst).add
    (continuous_const.mul (((continuous_fst.sub continuous_snd).norm).pow 2))

/-- Continuity of `lyapunovHWithLp` when `0 < p` and `IsRegularizer ψ`. -/
theorem continuous_lyapunovHWithLp (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) {p : ℝ} (hp : 0 < p) (ψ : ℝ → ℝ)
    (hψ : IsRegularizer ψ) (β ε : ℝ) : Continuous (lyapunovHWithLp G A b α p ψ β ε) :=
  (continuous_lyapunovH G A b α hp ψ hψ β ε).comp (WithLp.prod_continuous_ofLp _ _ _)

end Objective

section Assumption21Independence

/-- Counterexample showing that Assumption 2.1 (`FITS3-group.tex`, lines 306–312) without
explicit continuity at `0` does not imply `ContinuousOn ψ (Set.Ici 0)`—even when `ψ` is lower
semicontinuous on `[0, +∞)`: the jump-shifted root `ψ₀(t) = 0` (`t ≤ 0`), `1 + √t` (`t > 0`)
satisfies `ψ₀(0) = 0`, nonnegativity, lower semicontinuity, concavity, coercivity, `C²` smoothness
on `(0, +∞)`, `ψ₀'(0+) = +∞`, and monotonicity of `ψ₀''` on `(0, +∞)`, yet is discontinuous at `0`
(making `objective` discontinuous at `0`). -/
theorem exists_lsc_assumption21_not_continuousOn :
    ∃ ψ : ℝ → ℝ,
      ψ 0 = 0 ∧
      (∀ t ≥ 0, 0 ≤ ψ t) ∧
      LowerSemicontinuousOn ψ (Set.Ici 0) ∧
      ConcaveOn ℝ (Set.Ici 0) ψ ∧
      Filter.Tendsto ψ Filter.atTop Filter.atTop ∧
      ContDiffOn ℝ 2 ψ (Set.Ioi 0) ∧
      Filter.Tendsto (deriv ψ) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop ∧
      MonotoneOn (deriv (deriv ψ)) (Set.Ioi 0) ∧
      ¬ ContinuousOn ψ (Set.Ici 0) ∧
      ¬ Continuous (objective (GroupPartition.singleton 1)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 2 ψ) := by
  let ψ : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else 1 + t ^ (1 / 2 : ℝ)
  let base : ℝ → ℝ := fun t ↦ t ^ (1 / 2 : ℝ)
  have hbase : IsRegularizer base := isRegularizer_rpow (by norm_num) (by norm_num)
  have hψ_pos : ∀ {t : ℝ}, 0 < t → ψ t = 1 + base t := fun {t} ht ↦ by
    dsimp [ψ, base]; split_ifs <;> linarith
  have hψ_ev : ∀ {t : ℝ}, 0 < t → ψ =ᶠ[𝓝 t] fun s ↦ 1 + base s := fun {t} ht ↦
    Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ hψ_pos hs
  have hψ_nonneg : ∀ t ≥ 0, 0 ≤ ψ t := fun t _ ↦ by
    dsimp [ψ]
    split_ifs with h
    · exact le_rfl
    · exact add_nonneg zero_le_one (Real.rpow_nonneg (lt_of_not_ge h).le _)
  have hψ_map_zero : ψ 0 = 0 := by simp [ψ]
  have hψ_lsc : LowerSemicontinuousOn ψ (Set.Ici 0) := by
    intro x hx y hy
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · rw [hψ_map_zero] at hy
      exact Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ hy.trans_le (hψ_nonneg s hs)
    · have hcont : ContinuousAt (fun s : ℝ ↦ 1 + base s) x :=
        continuousAt_const.add (hbase.continuousOn.continuousAt (Ici_mem_nhds hx_pos))
      have hcont_ψ : ContinuousAt ψ x := hcont.congr (hψ_ev hx_pos).symm
      exact (hcont_ψ.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hy)
  have hψ_conc : ConcaveOn ℝ (Set.Ici 0) ψ := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simp
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        subst ha1; simp
      · have hbase_conc := hbase.concaveOn.2 hx hy ha hb hab
        rcases eq_or_lt_of_le hx with rfl | hx_pos <;> rcases eq_or_lt_of_le hy with rfl | hy_pos
        · simp [ψ]
        · have hby : 0 < a • (0 : ℝ) + b • y := by simpa [smul_eq_mul] using mul_pos hb_pos hy_pos
          have hb_le : b ≤ 1 := by linarith
          have hb_rpow : b ≤ b ^ (1 / 2 : ℝ) := by
            simpa using
              Real.rpow_le_rpow_of_exponent_ge hb_pos hb_le (by norm_num : (1 / 2 : ℝ) ≤ 1)
          rw [hψ_map_zero, hψ_pos hy_pos, hψ_pos hby]
          simp only [smul_eq_mul, mul_zero, zero_add]
          have hmul : b * base y ≤ base (b * y) := by
            dsimp [base]
            rw [Real.mul_rpow hb_pos.le hy_pos.le]
            exact mul_le_mul_of_nonneg_right hb_rpow (Real.rpow_nonneg hy_pos.le _)
          linarith
        · have hax : 0 < a • x + b • (0 : ℝ) := by simpa [smul_eq_mul] using mul_pos ha_pos hx_pos
          have ha_le : a ≤ 1 := by linarith
          have ha_rpow : a ≤ a ^ (1 / 2 : ℝ) := by
            simpa using
              Real.rpow_le_rpow_of_exponent_ge ha_pos ha_le (by norm_num : (1 / 2 : ℝ) ≤ 1)
          rw [hψ_map_zero, hψ_pos hx_pos, hψ_pos hax]
          simp only [smul_eq_mul, mul_zero, add_zero]
          have hmul : a * base x ≤ base (a * x) := by
            dsimp [base]
            rw [Real.mul_rpow ha_pos.le hx_pos.le]
            exact mul_le_mul_of_nonneg_right ha_rpow (Real.rpow_nonneg hx_pos.le _)
          linarith
        · have hcomb : 0 < a • x + b • y :=
            add_pos (mul_pos ha_pos hx_pos) (mul_pos hb_pos hy_pos)
          rw [hψ_pos hx_pos, hψ_pos hy_pos, hψ_pos hcomb]
          simp only [smul_eq_mul] at hbase_conc ⊢
          linarith
  have hψ_coercive : Filter.Tendsto ψ Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.mpr fun M ↦ ?_
    filter_upwards [Filter.tendsto_atTop.mp hbase.coercive M, eventually_gt_atTop (0 : ℝ)] with
      t hM ht
    rw [hψ_pos ht]
    linarith
  have hψ_contDiff : ContDiffOn ℝ 2 ψ (Set.Ioi 0) :=
    (contDiffOn_const.add hbase.contDiffOn).congr fun t ht ↦ hψ_pos ht
  have hψ_deriv_eq : ∀ {t : ℝ}, 0 < t → deriv ψ t = deriv base t := fun {t} ht ↦ by
    rw [(hψ_ev ht).deriv_eq, deriv_const_add]
  have hψ_deriv_top : Filter.Tendsto (deriv ψ) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    have hev : deriv base =ᶠ[nhdsWithin 0 (Set.Ioi 0)] deriv ψ :=
      eventually_mem_nhdsWithin.mono fun t ht ↦ (hψ_deriv_eq ht).symm
    exact hbase.deriv_tendsto_atTop.congr' hev
  have hψ_deriv2_eq : ∀ {t : ℝ}, 0 < t → deriv (deriv ψ) t = deriv (deriv base) t :=
    fun {t} ht ↦ by
      have hev : deriv ψ =ᶠ[𝓝 t] deriv base :=
        Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ hψ_deriv_eq hs
      exact hev.deriv_eq
  have hψ_mono2 : MonotoneOn (deriv (deriv ψ)) (Set.Ioi 0) := fun a ha b hb hab ↦ by
    rw [hψ_deriv2_eq ha, hψ_deriv2_eq hb]
    exact hbase.monotoneOn_deriv2 ha hb hab
  have hψ_not_cont : ¬ ContinuousOn ψ (Set.Ici 0) := fun hcont ↦ by
    have hlim : Filter.Tendsto ψ (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      simpa [hψ_map_zero] using
        (hcont 0 (le_refl 0)).tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hge : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), (1 : ℝ) ≤ ψ t :=
      eventually_mem_nhdsWithin.mono fun t ht ↦ by
        rw [hψ_pos ht]
        exact le_add_of_nonneg_right (Real.rpow_nonneg ht.le _)
    have h10 : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim hge
    norm_num at h10
  have hobj_not_cont : ¬ Continuous (objective (GroupPartition.singleton 1)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 2 ψ) :=
    fun hcont ↦ by
      let γ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ ↦ t)
      have hγ : Continuous γ :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id)
      have h0 : objective (GroupPartition.singleton 1)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 2 ψ (γ 0) = 0 := by
        have hγ0 : γ 0 = 0 := by ext j; rfl
        rw [hγ0, objective_def]
        simp [hψ_map_zero]
      have ht0 : Filter.Tendsto
          (fun t ↦ objective (GroupPartition.singleton 1) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 2 ψ
            (γ t))
          (𝓝 0) (𝓝 0) := by
        have hcomp := ((hcont.comp hγ).continuousAt (x := (0 : ℝ))).tendsto
        rwa [Function.comp_apply, h0] at hcomp
      have hlim : Filter.Tendsto
          (fun t ↦ objective (GroupPartition.singleton 1) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 2 ψ
            (γ t))
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
        ht0.mono_left nhdsWithin_le_nhds
      have hge : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), (1 : ℝ) ≤
          objective (GroupPartition.singleton 1) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 2 ψ (γ t) :=
        eventually_mem_nhdsWithin.mono fun t ht ↦ by
          rw [objective_def, Fin.sum_univ_one]
          have hnorm : groupLpNorm (GroupPartition.singleton 1) 2 (γ t) 0 = t := by
            have hsq_eq :
                ‖(GroupPartition.singleton 1).restrictGroup 0 (γ t)‖ ^ 2 = ‖γ t‖ ^ 2 := by
              rw [← Fin.sum_univ_one
                (fun i ↦ ‖(GroupPartition.singleton 1).restrictGroup i (γ t)‖ ^ 2),
                ← (GroupPartition.singleton 1).norm_sq_eq_sum_group]
            have hnorm_eq : ‖(GroupPartition.singleton 1).restrictGroup 0 (γ t)‖ = ‖γ t‖ :=
              (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_eq
            rw [groupLpNorm_two_eq, hnorm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_one]
            simp only [γ, Real.norm_eq_abs, sq_abs]
            exact Real.sqrt_sq ht.le
          rw [hnorm, hψ_pos ht, one_mul]
          have hsq : 0 ≤ (1 / 2 : ℝ) *
              ‖(1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (γ t) - 0‖ ^ 2 := by positivity
          have hrpow : 0 ≤ base t := Real.rpow_nonneg ht.le _
          linarith
      have h10 : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim hge
      norm_num at h10
  exact ⟨ψ, hψ_map_zero, hψ_nonneg, hψ_lsc, hψ_conc, hψ_coercive, hψ_contDiff, hψ_deriv_top,
    hψ_mono2, hψ_not_cont, hobj_not_cont⟩

end Assumption21Independence

end Papers.arxiv_2501_04491
