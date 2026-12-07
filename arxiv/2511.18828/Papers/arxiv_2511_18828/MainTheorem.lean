module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edgar Dobriban, "Solving a Research Problem
   in Mathematical Statistics with AI Assistance", arXiv:2511.18828v3,
   https://arxiv.org/abs/2511.18828v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18828.Defs
public import Papers.arxiv_2511_18828.UpperBound
public import Papers.arxiv_2511_18828.LowerBound
import Papers.arxiv_2511_18828.DynamicWasserstein

/-!
# Main Theorems: Optimal Density Estimation under Wasserstein Contamination

Assembles the dynamic Benamou–Brenier local Wasserstein perturbation bound (`DynamicWasserstein`),
the multivariate kernel density estimator upper bounds (`UpperBound`), and the two-hypothesis
minimax lower bounds (`LowerBound`) into the main minimax theorems of `arXiv:2511.18828v3`
(`GPT.tex:234-260`, Theorem 2.1, and `GPT.tex:309-311`).

## Main theorems

* `Papers.arxiv_2511_18828.contam_wassersteinEDist_le` and
  `Papers.arxiv_2511_18828.genContam_wassersteinEDist_le`: discharge the `W_{q,r} ≤ ε`
  constraint for the localized divergence perturbations `contamAltDensity` and
  `genContamAltDensity` (for any spatial dilation `h₀ ≥ 1`) on `x₀ + [-1, 1]^p` via
  `local_wassersteinEDist_rpow_le_box_lpDensityMeasure` (`GPT.tex:509-542`, Lemma 3.2).
* `Papers.arxiv_2511_18828.eminimaxRisk_lower_bound` and
  `Papers.arxiv_2511_18828.minimaxRisk_lower_bound`: unconditional `ℝ≥0∞` and real-valued
  minimax squared-risk lower bounds `c * max(n ^ (-2s / (2s + p)), ε ^ (2s / (s + 1 + p/r)))`
  over all measurable estimators `{g // Measurable g}` for all `p ≥ 1`, `n ≥ 1`, `s > 0`, `L > 0`,
  `M > 0`, `q ∈ [1, ∞]`, `r ∈ [1, ∞)`, and `ε ∈ (0, 1]` under standard Lean axioms.
* `Papers.arxiv_2511_18828.pointwise_density_estimation_euclidean_quadratic`: unconditional
  two-sided minimax rate theorem for `(q, r) = (2, 2)` and every `M > 0`, achieved by kernel
  density estimation at bandwidth `h⋆ = max(n ^ (-1 / (2s + p)), ε ^ (1 / (s + 1 + p/2)))` under
  standard Lean axioms.
* `Papers.arxiv_2511_18828.pointwise_density_estimation_wassersteinOne`: unconditional two-sided
  minimax rate theorem for `r = 1`, all `q ∈ [1, ∞]`, and every `M > 0` under standard Lean axioms.
* `Papers.arxiv_2511_18828.pointwise_density_estimation_classical`: unconditional two-sided
  classical (`ε = 0`) minimax rate theorem for all `q ∈ [1, ∞]`, `r ∈ [1, ∞)`, and `M > 0` under
  standard Lean axioms.
* `Papers.arxiv_2511_18828.pointwise_density_estimation_general_lp`: general `ℓ_q^r` Theorem 2.1
  (`GPT.tex:234-247`) for all `p ≥ 1`, `s > 0`, `L > 0`, `M > 0`, `q ∈ [1, ∞]`, and `r ∈ [1, ∞)`
  (using `PaperLib.MeasureTheory.gangboMcCann_powerCost_displacement_density_le` for `r > 1`,
  proved under standard Lean axioms).
* `Papers.arxiv_2511_18828.pointwise_density_estimation_classical_regime` and
  `Papers.arxiv_2511_18828.pointwise_density_estimation_contamination_regime`: regime corollaries
  for `0 ≤ ε ≤ n ^ (-((s + 1 + p / r) / (2 * s + p)))` and
  `n ^ (-((s + 1 + p / r) / (2 * s + p))) ≤ ε ≤ 1` (`GPT.tex:255-260`).
* `Papers.arxiv_2511_18828.v1_suboptimal_bounds_p_one`: initial `p = 1`, `(q, r) = (2, 2)`
  suboptimal lower/upper rate bounds `n ^ (-2s/(2s+1)) ∨ ε ^ (4s/(2s+1)) ≲ M ≲
  n ^ (-2s/(2s+1)) ∨ ε ^ (2s/(s+2))` (`GPT.tex:309-311`), proved under standard Lean axioms.
* `Papers.arxiv_2511_18828.joint_nonvacuity_witness` and
  `Papers.arxiv_2511_18828.joint_minimax_nonvacuity_witness`: explicit non-degenerate
  intended-domain witnesses for every `M > 0` establishing joint satisfiability, `f x₀ ≠ f̃ x₀`,
  order-kernel existence, and strictly positive minimax risk.
* `Papers.arxiv_2511_18828.holderMinimaxRisk_lower_bound`,
  `Papers.arxiv_2511_18828.pointwise_density_estimation_holder_general_lp`,
  `Papers.arxiv_2511_18828.pointwise_density_estimation_holder_euclidean_quadratic`,
  `Papers.arxiv_2511_18828.pointwise_density_estimation_holder_wassersteinOne`,
  `Papers.arxiv_2511_18828.pointwise_density_estimation_holder_classical`, and
  `Papers.arxiv_2511_18828.joint_holder_nonvacuity_witness`: minimax lower bound, two-sided
  minimax rate theorems, and joint non-vacuity witness for the `(s', L')`-Hölder contamination
  class (`0 < s' ≤ s`, `0 < L'`).

## Source correspondence

* Section 2.2 (`GPT.tex:234-260`, Theorem 2.1): optimal minimax rate
  `max(n ^ (-2s / (2s + p)), ε ^ (2s / (s + 1 + p/r)))`, optimal KDE bandwidth scaling, and
  classical vs. contamination-dominated regimes.
* Section 3.1 (`GPT.tex:309-311`): initial `p = 1`, `(q, r) = (2, 2)` suboptimal rate bounds.
* Section 3.3 (`GPT.tex:371-542`): synthesis of upper-bound interpolation and lower-bound dynamic
  Benamou–Brenier lemmas.

## Formalization Notes

See `README.md` for axiom scope and notes on the 1D dynamic `W_2` prefactor (`GPT.tex:472, 474,
493`) and contaminated density regularity (`GPT.tex:211`, Footnote 4).
-/

public section

namespace Papers.arxiv_2511_18828

open MeasureTheory Set Filter
open scoped ENNReal NNReal

private lemma dilated_wassersteinEDist_le {p : ℕ} (hp : 1 ≤ p) {s c₀ τ h : ℝ} (hs : 0 < s)
    (hc₀ : 0 < c₀) (hτ0 : 0 < τ) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] {r ε : ℝ} (hr : 1 ≤ r) (hε0 : 0 < ε)
    (x₀ : EuclideanSpace ℝ (Fin p)) (f₀ : EuclideanSpace ℝ (Fin p) → ℝ)
    (hf₀_dens : IsProbDensity f₀)
    (hf₁_dens : IsProbDensity (fun x ↦ f₀ x + localizedPerturbation p s τ h x₀ x))
    (hamp : τ * perturbationSupBound p ≤ c₀ / 2)
    (hGI : ∀ x : EuclideanSpace ℝ (Fin p),
      (∀ j : Fin p, x j ∈ Set.Icc (x₀ j - 1) (x₀ j + 1)) → c₀ ≤ f₀ x)
    (hcost : (2 : ℝ) ^ (r - 1) / c₀ ^ (r - 1) *
      ∫ y : EuclideanSpace ℝ (Fin p),
        ‖toLpVec q (localizedPerturbationField p s τ h x₀ y)‖ ^ r ≤ ε ^ r) :
    TauCeti.wassersteinEDist (ENNReal.ofReal r)
        (lpDensityMeasure q f₀)
        (lpDensityMeasure q (fun x ↦ f₀ x + localizedPerturbation p s τ h x₀ x)) ≤
      ENNReal.ofReal ε := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  set a : Fin p → ℝ := fun j ↦ x₀ j - 1
  set b : Fin p → ℝ := fun j ↦ x₀ j + 1
  set I_euc : Set (EuclideanSpace ℝ (Fin p)) := {x | ∀ j : Fin p, x j ∈ Set.Icc (a j) (b j)}
  set I_lp : Set (LpVec q p) := {x | ∀ j : Fin p, x j ∈ Set.Icc (a j) (b j)}
  set g := localizedPerturbation p s τ h x₀
  set U_euc := localizedPerturbationField p s τ h x₀
  let U : LpVec q p → LpVec q p := fun x ↦ toLpVec q (U_euc (ofLpVec x))
  have hfg_eq : f₀ + (1 : ℝ) • g = fun x ↦ f₀ x + g x := by
    ext x; change f₀ x + (1 : ℝ) * g x = f₀ x + g x; ring
  have hg_int : Integrable g volume := by
    have hsub : g = (fun x ↦ f₀ x + g x) - f₀ := by ext x; simp
    rw [hsub]
    exact hf₁_dens.2.1.sub hf₀_dens.2.1
  have hg_zero : ∫ x, g x = 0 := by
    have hsub : g = fun x ↦ (f₀ x + g x) - f₀ x := by ext x; ring
    rw [hsub, integral_sub hf₁_dens.2.1 hf₀_dens.2.1, hf₁_dens.2.2, hf₀_dens.2.2, sub_self]
  have hg_supp : ∀ x ∉ I_euc, g x = 0 := by
    intro x hx
    simp only [I_euc, Set.mem_ofPred_eq, Set.mem_Icc, not_forall, not_and_or, not_le, a, b] at hx
    obtain ⟨j, hj⟩ := hx
    have hge1 : 1 ≤ |x j - x₀ j| := by
      rw [le_abs]
      rcases hj with hlt | hgt
      · right; linarith
      · left; linarith
    have hgeh : h ≤ |x j - x₀ j| := hh1.trans hge1
    change τ * h ^ s * perturbationBump p (h⁻¹ • (x - x₀)) = 0
    rw [perturbationBump_eq_zero_of_exists_le_abs ⟨j, ?_⟩, mul_zero]
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hh0)]
    rwa [one_le_inv_mul₀ hh0]
  have hg_bound : ∀ x, |g x| ≤ c₀ / 2 := by
    intro x
    change |τ * h ^ s * perturbationBump p (h⁻¹ • (x - x₀))| ≤ c₀ / 2
    rw [abs_mul, abs_mul, abs_of_nonneg hτ0.le, abs_of_pos (Real.rpow_pos_of_pos hh0 s)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_one hh0.le hh1 hs.le) hτ0.le)
      (abs_perturbationBump_le p _) (abs_nonneg _) (by positivity)).trans (by linarith)
  have hU_euc_diff : ContDiff ℝ 1 U_euc := by
    have haff : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin p) ↦ h⁻¹ • (y - x₀)) :=
      (contDiff_id.sub contDiff_const).const_smul (h⁻¹ : ℝ)
    change ContDiff ℝ 1 (fun y ↦ (τ * h ^ (s + 1)) • perturbationField p (h⁻¹ • (y - x₀)))
    exact (((contDiff_perturbationField p).of_le (by simp)).comp haff).const_smul _
  have hU_diff : ContDiff ℝ 1 U := by
    let e_of : LpVec q p →L[ℝ] EuclideanSpace ℝ (Fin p) :=
      (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (WithLp.linearEquiv q ℝ (Fin p → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
    let e_to : EuclideanSpace ℝ (Fin p) →L[ℝ] LpVec q p :=
      (WithLp.linearEquiv q ℝ (Fin p → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
    have hcomp : U = e_to ∘ U_euc ∘ e_of := rfl
    rw [hcomp]
    exact e_to.contDiff.comp (hU_euc_diff.comp e_of.contDiff)
  have hU_supp : ∀ x ∉ I_lp, U x = 0 := by
    intro x hx
    simp only [I_lp, Set.mem_ofPred_eq, Set.mem_Icc, not_forall, not_and_or, not_le, a, b] at hx
    obtain ⟨j, hj⟩ := hx
    have hge1 : 1 ≤ |ofLpVec x j - x₀ j| := by
      rw [le_abs]
      rcases hj with hlt | hgt
      · right; change x₀ j - 1 > x j at hlt; linarith [show (ofLpVec x) j = x j from rfl]
      · left; change x j > x₀ j + 1 at hgt; linarith [show (ofLpVec x) j = x j from rfl]
    have h0 : U_euc (ofLpVec x) = 0 := by
      change (τ * h ^ (s + 1)) • perturbationField p (h⁻¹ • (ofLpVec x - x₀)) = 0
      rw [perturbationField_eq_zero_of_exists_le_abs ⟨j, ?_⟩, smul_zero]
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, abs_mul,
        abs_of_pos (inv_pos.mpr hh0)]
      exact (one_le_inv_mul₀ hh0).mpr (hh1.trans hge1)
    change toLpVec q (U_euc (ofLpVec x)) = 0
    rw [h0]
    rfl
  have hU_div : ∀ x : LpVec q p,
      ∑ j : Fin p, fderiv ℝ (fun y ↦ U y j) x (PiLp.single (p := q) j 1) = g (ofLpVec x) := by
    intro x
    have hterm : ∀ j : Fin p,
        fderiv ℝ (fun y ↦ U y j) x (PiLp.single (p := q) j 1) =
          fderiv ℝ (fun y ↦ U_euc y j) (ofLpVec x) (EuclideanSpace.single j 1) := by
      intro j
      let L_of : LpVec q p →L[ℝ] EuclideanSpace ℝ (Fin p) :=
        (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (WithLp.linearEquiv q ℝ (Fin p → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
      have hL_apply : ∀ z : LpVec q p, L_of z = ofLpVec z := fun _ ↦ rfl
      have hdiff_j : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin p) ↦ U_euc y j)
          (L_of x) := by
        have hproj : DifferentiableAt ℝ
            (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin p) j) (U_euc (L_of x)) :=
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin p) j).differentiableAt
        exact hproj.comp (L_of x) (hU_euc_diff.differentiable one_ne_zero _)
      change (fderiv ℝ ((fun y : EuclideanSpace ℝ (Fin p) ↦ U_euc y j) ∘ ⇑L_of) x)
          (PiLp.single q j 1) =
        (fderiv ℝ (fun y ↦ U_euc y j) (ofLpVec x)) (EuclideanSpace.single j 1)
      rw [(hdiff_j.hasFDerivAt.comp x L_of.hasFDerivAt).fderiv,
        ContinuousLinearMap.comp_apply, hL_apply]
      congr 1
    simp_rw [hterm]
    exact div_localizedPerturbationField_eq hp s τ hh0 x₀ (ofLpVec x)
  have hbox := local_wassersteinEDist_rpow_le_box_lpDensityMeasure (q := q)
    hc₀ hf₀_dens hGI hg_int hg_supp hg_zero hg_bound (Or.inl rfl) hr hU_diff hU_supp hU_div
  rw [hfg_eq] at hbox
  have hint_eq : ∫ x : LpVec q p, ‖U x‖ ^ r ∂(lebLp q p) =
      ∫ y : EuclideanSpace ℝ (Fin p), ‖toLpVec q (U_euc y)‖ ^ r := by
    rw [lebLp_def, integral_map (measurable_toLpVec q p).aemeasurable]
    · rfl
    · exact (hU_diff.continuous.norm.rpow_const fun _ ↦ Or.inr hr_pos.le).aestronglyMeasurable
  have hcost_le :
      (2 / c₀) ^ (r - 1) * ∫ x : LpVec q p, ‖U x‖ ^ r ∂(lebLp q p) ≤ ε ^ r := by
    rw [hint_eq, Real.div_rpow zero_le_two hc₀.le]
    exact hcost
  have hW_rpow :
      TauCeti.wassersteinEDist (ENNReal.ofReal r)
          (lpDensityMeasure q f₀) (lpDensityMeasure q (fun x ↦ f₀ x + g x)) ^ r ≤
        ENNReal.ofReal (ε ^ r) := by
    rw [TauCeti.wassersteinEDist_comm measurable_edist]
    exact hbox.2.trans (ENNReal.ofReal_le_ofReal hcost_le)
  have hr_inv : 0 < r⁻¹ := inv_pos.mpr hr_pos
  calc TauCeti.wassersteinEDist (ENNReal.ofReal r)
          (lpDensityMeasure q f₀) (lpDensityMeasure q (fun x ↦ f₀ x + g x))
      = (TauCeti.wassersteinEDist (ENNReal.ofReal r)
          (lpDensityMeasure q f₀) (lpDensityMeasure q (fun x ↦ f₀ x + g x)) ^ r) ^ r⁻¹ := by
        rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hr_pos.ne', ENNReal.rpow_one]
    _ ≤ (ENNReal.ofReal (ε ^ r)) ^ r⁻¹ := ENNReal.rpow_le_rpow hW_rpow hr_inv.le
    _ = ENNReal.ofReal ((ε ^ r) ^ r⁻¹) :=
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hε0.le r) hr_inv.le
    _ = ENNReal.ofReal ε := by
        rw [← Real.rpow_mul hε0.le, mul_inv_cancel₀ hr_pos.ne', Real.rpow_one]

/-- **Unconditional `W_{q,r} ≤ ε` transport bound for the lower-bound perturbation.**
Applies `local_wassersteinEDist_rpow_le_box_lpDensityMeasure` (`GPT.tex:509-542`, Lemma 3.2) and
`contam_box_transport_cost_le` on the unit cube `x₀ + [-1, 1]^p` to verify that
`W_{q,r}(lowerBaseDensity, contamAltDensity) ≤ ε`. -/
theorem contam_wassersteinEDist_le {p : ℕ} (hp : 1 ≤ p) {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] {r ε : ℝ} (hr : 1 ≤ r) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (x₀ : EuclideanSpace ℝ (Fin p)) :
    TauCeti.wassersteinEDist (ENNReal.ofReal r)
        (lpDensityMeasure q (lowerBaseDensity p s L x₀))
        (lpDensityMeasure q (contamAltDensity p s L q r ε x₀)) ≤
      ENNReal.ofReal ε := by
  have hamp : contamPertAmp p s L * perturbationSupBound p ≤ lowerBaseMin p s L / 2 :=
    (le_div_iff₀ (perturbationSupBound_pos p)).mp (min_le_right _ _)
  have hhol : contamPertAmp p s L * perturbationHolderConst p s ≤ L / 2 :=
    (le_div_iff₀ (perturbationHolderConst_pos p s)).mp (min_le_left _ _)
  obtain ⟨hf₀_dens, _, hf₁_dens, _⟩ := lowerBase_and_perturbed_regular hs hL (contamPertAmp_pos hL)
    (contamBandwidth_pos hL q r hε0) (contamBandwidth_le_one hs L q hr hε0 hε1) hamp hhol x₀
  exact dilated_wassersteinEDist_le hp hs (lowerBaseMin_pos p s L) (contamPertAmp_pos hL)
    (contamBandwidth_pos hL q r hε0) (contamBandwidth_le_one hs L q hr hε0 hε1) q hr hε0 x₀
    (lowerBaseDensity p s L x₀) hf₀_dens hf₁_dens hamp
    (fun x hx ↦ lowerBaseMin_le_lowerBaseDensity (s := s) (L := L) fun j ↦
      abs_le.mpr ⟨by linarith [(hx j).1], by linarith [(hx j).2]⟩)
    (contam_box_transport_cost_le hs hL q hr hε0 x₀)

/-- **General-dilation `W_{q,r} ≤ ε` transport bound for the lower-bound perturbation.**
Applies `local_wassersteinEDist_rpow_le_box_lpDensityMeasure` and `genContam_box_transport_cost_le`
on `x₀ + [-1, 1]^p` for any spatial dilation `1 ≤ h₀` to establish
`W_{q,r}(dilatedBaseDensity p h₀ x₀, genContamAltDensity p s L h₀ q r ε x₀) ≤ ε`. -/
theorem genContam_wassersteinEDist_le {p : ℕ} (hp : 1 ≤ p) {s L h₀ : ℝ} (hs : 0 < s) (hL : 0 < L)
    (hh₀ : 1 ≤ h₀) (q : ℝ≥0∞) [Fact (1 ≤ q)] {r ε : ℝ} (hr : 1 ≤ r) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (x₀ : EuclideanSpace ℝ (Fin p)) :
    TauCeti.wassersteinEDist (ENNReal.ofReal r)
        (lpDensityMeasure q (dilatedBaseDensity p h₀ x₀))
        (lpDensityMeasure q (genContamAltDensity p s L h₀ q r ε x₀)) ≤
      ENNReal.ofReal ε := by
  have hh₀_pos : 0 < h₀ := lt_of_lt_of_le zero_lt_one hh₀
  have hτ0 : 0 < genContamPertAmp p s L h₀ := genContamPertAmp_pos hL hh₀_pos
  have hh0 : 0 < genContamBandwidth p s L h₀ q r ε := genContamBandwidth_pos hL hh₀_pos q r hε0
  have hh1 : genContamBandwidth p s L h₀ q r ε ≤ 1 := genContamBandwidth_le_one hs L h₀ q hr hε0 hε1
  have hamp : genContamPertAmp p s L h₀ * perturbationSupBound p ≤ dilatedBaseMin p h₀ / 2 :=
    (le_div_iff₀ (perturbationSupBound_pos p)).mp (min_le_right _ _)
  exact dilated_wassersteinEDist_le hp hs (dilatedBaseMin_pos p hh₀_pos) hτ0 hh0 hh1 q hr hε0 x₀
    (dilatedBaseDensity p h₀ x₀) (isProbDensity_dilatedBaseDensity p hh₀_pos x₀)
    (isProbDensity_dilatedBaseDensity_add_localizedPerturbation hs hτ0.le hh₀ hh0 hh1 hamp x₀) hamp
    (fun x hx ↦ dilatedBaseMin_le_dilatedBaseDensity hh₀ fun j ↦
      abs_le.mpr ⟨by linarith [(hx j).1], by linarith [(hx j).2]⟩)
    (genContam_box_transport_cost_le hs hL hh₀_pos q hr hε0 x₀)

private lemma genContamAltDensity_ne_dilatedBaseDensity {p : ℕ} (hp : 1 ≤ p) (s : ℝ) {L h₀ : ℝ}
    (r : ℝ) {ε : ℝ} (hL : 0 < L) (hh₀ : 0 < h₀) (hε0 : 0 < ε) (q : ℝ≥0∞)
    (x₀ : EuclideanSpace ℝ (Fin p)) :
    genContamAltDensity p s L h₀ q r ε x₀ x₀ ≠ dilatedBaseDensity p h₀ x₀ x₀ := by
  intro heq
  have hpert : localizedPerturbation p s (genContamPertAmp p s L h₀)
      (genContamBandwidth p s L h₀ q r ε) x₀ x₀ = 0 := by
    have : genContamAltDensity p s L h₀ q r ε x₀ x₀ - dilatedBaseDensity p h₀ x₀ x₀ =
        localizedPerturbation p s (genContamPertAmp p s L h₀)
          (genContamBandwidth p s L h₀ q r ε) x₀ x₀ :=
      add_sub_cancel_left _ _
    linarith
  rw [localizedPerturbation_self hp] at hpert
  exact (mul_pos (genContamPertAmp_pos hL hh₀)
    (Real.rpow_pos_of_pos (genContamBandwidth_pos hL hh₀ q r hε0) s)).ne' hpert

private lemma ofReal_min_mul_minimaxRate_le {p n : ℕ} {s r ε c₁ c₂ : ℝ} (hε0 : 0 < ε)
    {R : ℝ≥0∞}
    (hstat : ENNReal.ofReal (c₁ * (n : ℝ) ^ (-(2 * s / (2 * s + (p : ℝ))))) ≤ R)
    (hcontam : ENNReal.ofReal (c₂ * ε ^ (2 * s / (s + 1 + (p : ℝ) / r))) ≤ R) :
    ENNReal.ofReal (min c₁ c₂ * minimaxRate p n s r ε) ≤ R := by
  rcases le_total ((n : ℝ) ^ (-(2 * s / (2 * s + (p : ℝ)))))
      (ε ^ (2 * s / (s + 1 + (p : ℝ) / r))) with hle | hle
  · rw [minimaxRate_def, max_eq_right hle]
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (Real.rpow_nonneg hε0.le _))).trans hcontam
  · rw [minimaxRate_def, max_eq_left hle]
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (Real.rpow_nonneg (Nat.cast_nonneg n) _))).trans hstat

private lemma minimaxRate_eq_contamination_of_ge {p n : ℕ} (hn : 1 ≤ n) {s r ε : ℝ}
    (hs : 0 < s) (hr : 0 < r)
    (hε_ge : (n : ℝ) ^ (-((s + 1 + (p : ℝ) / r) / (2 * s + (p : ℝ)))) ≤ ε) :
    optimalBandwidth p n s r ε = ε ^ (1 / (s + 1 + (p : ℝ) / r)) ∧
      minimaxRate p n s r ε = ε ^ (2 * s / (s + 1 + (p : ℝ) / r)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hA : 0 < s + 1 + (p : ℝ) / r := by positivity
  have hB : 0 < 2 * s + (p : ℝ) := by positivity
  have hpow_pos : 0 < (n : ℝ) ^ (-((s + 1 + (p : ℝ) / r) / (2 * s + (p : ℝ)))) :=
    Real.rpow_pos_of_pos hn' _
  have hε0 : 0 < ε := hpow_pos.trans_le hε_ge
  have hstat_le : (n : ℝ) ^ (-(1 / (2 * s + (p : ℝ)))) ≤ ε ^ (1 / (s + 1 + (p : ℝ) / r)) := by
    calc (n : ℝ) ^ (-(1 / (2 * s + (p : ℝ))))
        = (n : ℝ) ^ (-((s + 1 + (p : ℝ) / r) / (2 * s + (p : ℝ))) *
            (1 / (s + 1 + (p : ℝ) / r))) := by congr 1; field_simp [hA.ne', hB.ne']
      _ = ((n : ℝ) ^ (-((s + 1 + (p : ℝ) / r) / (2 * s + (p : ℝ))))) ^
            (1 / (s + 1 + (p : ℝ) / r)) := Real.rpow_mul hn'.le _ _
      _ ≤ ε ^ (1 / (s + 1 + (p : ℝ) / r)) :=
            Real.rpow_le_rpow hpow_pos.le hε_ge (by positivity)
  have hh : optimalBandwidth p n s r ε = ε ^ (1 / (s + 1 + (p : ℝ) / r)) := by
    rw [optimalBandwidth_def, max_eq_right hstat_le]
  refine ⟨hh, ?_⟩
  calc minimaxRate p n s r ε
      = optimalBandwidth p n s r ε ^ (2 * s) :=
          (optimalBandwidth_rpow_two_mul_eq_minimaxRate hn hs hr hε0.le).symm
    _ = (ε ^ (1 / (s + 1 + (p : ℝ) / r))) ^ (2 * s) := by rw [hh]
    _ = ε ^ (1 / (s + 1 + (p : ℝ) / r) * (2 * s)) := (Real.rpow_mul hε0.le _ _).symm
    _ = ε ^ (2 * s / (s + 1 + (p : ℝ) / r)) := by congr 1; ring

/-- **Unconditional `ℝ≥0∞` minimax lower bound (`arXiv:2511.18828v3`, Theorem 2.1 lower bound).**
For all `p ≥ 1`, `s > 0`, `L > 0`, `q ∈ [1, ∞]`, `r ∈ [1, ∞)`, and `M > 0`, there exists an
`(n, ε)`-independent constant `c > 0` such that for every `n ≥ 1` and `ε ∈ (0, 1]`, the `ℝ≥0∞`
minimax pointwise squared risk over all measurable estimators `{g // Measurable g}` at `x₀` is
bounded below by `ENNReal.ofReal (c * max(n ^ (-2s / (2s + p)), ε ^ (2s / (s + 1 + p/r))))`. -/
theorem eminimaxRisk_lower_bound {p : ℕ} (hp : 1 ≤ p)
    {s L M r : ℝ} (hs : 0 < s) (hL : 0 < L) (hr : 1 ≤ r) (hM : 0 < M)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (x₀ : EuclideanSpace ℝ (Fin p)) :
    ∃ c > 0, ∀ (n : ℕ), 1 ≤ n → ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
      ENNReal.ofReal (c * minimaxRate p n s r ε) ≤ eminimaxRisk p n s L M q r ε x₀ := by
  set h₀ := genScale p s L M
  have hh₀1 : 1 ≤ h₀ := one_le_genScale p s L M
  have hh₀_pos : 0 < h₀ := genScale_pos p s L M
  set c := min (genStatRiskConst p s L M) (genContamRiskConst p s L h₀ q r)
  have hc_pos : 0 < c :=
    lt_min (genStatRiskConst_pos hL) (genContamRiskConst_pos hL hh₀_pos q r)
  refine ⟨c, hc_pos, fun n hn ε hε0 hε1 ↦ ?_⟩
  have hstat := stat_eminimaxRisk_lower_bound_of_pos (q := q) hp hn hs hL hr hε0.le hM x₀
  have hW := genContam_wassersteinEDist_le hp hs hL hh₀1 q hr hε0 hε1 x₀
  have hcontam :=
    genContam_eminimaxRisk_lower_bound_of_pos (q := q) hp hn hs hL hr hε0 hε1 hM x₀ hW
  exact ofReal_min_mul_minimaxRate_le hε0 hstat hcontam

/-- **Unconditional minimax lower bound (`arXiv:2511.18828v3`, Theorem 2.1 lower bound).**
For all `p ≥ 1`, `s > 0`, `L > 0`, `q ∈ [1, ∞]`, `r ∈ [1, ∞)`, and `M > 0`, there exists an
`(n, ε)`-independent constant `c > 0` such that for every `n ≥ 1` and `ε ∈ (0, 1]`, `minimaxRisk`
at `x₀` is bounded below by `c * max(n ^ (-2s / (2s + p)), ε ^ (2s / (s + 1 + p/r)))`. -/
theorem minimaxRisk_lower_bound {p : ℕ} (hp : 1 ≤ p)
    {s L M r : ℝ} (hs : 0 < s) (hL : 0 < L) (hr : 1 ≤ r) (hM : 0 < M)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (x₀ : EuclideanSpace ℝ (Fin p)) :
    ∃ c > 0, ∀ (n : ℕ), 1 ≤ n → ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
      c * minimaxRate p n s r ε ≤ minimaxRisk p n s L M q r ε x₀ := by
  obtain ⟨c, hc, hlow⟩ := eminimaxRisk_lower_bound (q := q) (M := M) hp hs hL hr hM x₀
  refine ⟨c, hc, fun n hn ε hε0 hε1 ↦ ?_⟩
  have hnn : 0 ≤ c * minimaxRate p n s r ε :=
    mul_nonneg hc.le (minimaxRate_pos hn s r ε).le
  rw [minimaxRisk_def, ← ENNReal.toReal_ofReal hnn]
  exact ENNReal.toReal_mono (eminimaxRisk_ne_top hs hL q r ε x₀) (hlow n hn ε hε0 hε1)

/-- **Theorem 2.1 (`GPT.tex:234-247`, Euclidean quadratic `(q, r) = (2, 2)`).**
For every `p ≥ 1`, `s > 0`, `L > 0`, `M > 0`, and `x₀ ∈ ℝ^p`, there exist `(n, ε)`-independent
constants `c > 0`, `C > 0`, and an order-`⌈s⌉ - 1` kernel `K` such that for all `n ≥ 1` and
`ε ∈ (0, 1]`, the minimax pointwise squared risk lies between `c * minimaxRate p n s 2 ε` and
`C * minimaxRate p n s 2 ε`, with the upper bound achieved by KDE at bandwidth
`optimalBandwidth p n s 2 ε`, under standard Lean axioms only. -/
theorem pointwise_density_estimation_euclidean_quadratic {p : ℕ} (hp : 1 ≤ p)
    {s L M : ℝ} (hs : 0 < s) (hL : 0 < L) (hM : 0 < M)
    (x₀ : EuclideanSpace ℝ (Fin p)) :
    ∃ c > 0, ∃ C > 0, ∃ K : EuclideanSpace ℝ (Fin p) → ℝ, IsOrderKernel (holderOrder s) K ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
        c * minimaxRate p n s 2 ε ≤ minimaxRisk p n s L M 2 2 ε x₀ ∧
        minimaxRisk p n s L M 2 2 ε x₀ ≤ C * minimaxRate p n s 2 ε ∧
        ∀ f fTilde : EuclideanSpace ℝ (Fin p) → ℝ,
          IsWassersteinContaminated s L M 2 2 ε f fTilde →
          pointwiseSquaredRisk
              (fun X ↦ kdeEstimator p n K (optimalBandwidth p n s 2 ε) X x₀)
              f fTilde x₀ ≤
            C * minimaxRate p n s 2 ε := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  obtain ⟨c, hc, hlow⟩ := minimaxRisk_lower_bound (q := 2) (M := M) hp hs hL one_le_two hM x₀
  obtain ⟨C, hC, K, hK, hup⟩ := minimaxRisk_le_euclidean_quadratic p (M := M) hs hL x₀
  exact ⟨c, hc, C, hC, K, hK, fun n hn ε hε0 hε1 ↦
    ⟨hlow n hn ε hε0 hε1, (hup n hn ε hε0.le).1, (hup n hn ε hε0.le).2⟩⟩

/-- **Theorem 2.1 (`GPT.tex:234-247`, `r = 1`, all `q ∈ [1, ∞]`).**
Unconditional two-sided minimax rate theorem for `1`-Wasserstein contaminations under `ℓ_q`
ground metrics (`q ∈ [1, ∞]`) and every `M > 0`, proved strictly under standard Lean axioms. -/
theorem pointwise_density_estimation_wassersteinOne {p : ℕ} (hp : 1 ≤ p)
    {s L M : ℝ} (hs : 0 < s) (hL : 0 < L) (hM : 0 < M)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (x₀ : EuclideanSpace ℝ (Fin p)) :
    ∃ c > 0, ∃ C > 0, ∃ K : EuclideanSpace ℝ (Fin p) → ℝ, IsOrderKernel (holderOrder s) K ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
        c * minimaxRate p n s 1 ε ≤ minimaxRisk p n s L M q 1 ε x₀ ∧
        minimaxRisk p n s L M q 1 ε x₀ ≤ C * minimaxRate p n s 1 ε ∧
        ∀ f fTilde : EuclideanSpace ℝ (Fin p) → ℝ,
          IsWassersteinContaminated s L M q 1 ε f fTilde →
          pointwiseSquaredRisk
              (fun X ↦ kdeEstimator p n K (optimalBandwidth p n s 1 ε) X x₀)
              f fTilde x₀ ≤
            C * minimaxRate p n s 1 ε := by
  obtain ⟨c, hc, hlow⟩ := minimaxRisk_lower_bound (q := q) (M := M) hp hs hL le_rfl hM x₀
  obtain ⟨C, hC, K, hK, hup⟩ := minimaxRisk_le_wassersteinOne p (M := M) (q := q) hs hL x₀
  exact ⟨c, hc, C, hC, K, hK, fun n hn ε hε0 hε1 ↦
    ⟨hlow n hn ε hε0 hε1, (hup n hn ε hε0.le).1, (hup n hn ε hε0.le).2⟩⟩

/-- **Unconditional classical (`ε = 0`) two-sided minimax rate theorem (`arXiv:2511.18828v3`).**
For all `p ≥ 1`, `s > 0`, `L > 0`, `q ∈ [1, ∞]`, `r ∈ [1, ∞)`, and `M > 0`, establishes
`minimaxRisk ≍ n ^ (-2s / (2s + p))` at `ε = 0` with KDE achievability at bandwidth
`n ^ (-1 / (2s + p))` under standard Lean axioms. -/
theorem pointwise_density_estimation_classical {p : ℕ} (hp : 1 ≤ p)
    {s L M r : ℝ} (hs : 0 < s) (hL : 0 < L) (hr : 1 ≤ r) (hM : 0 < M)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (x₀ : EuclideanSpace ℝ (Fin p)) :
    ∃ c > 0, ∃ C > 0, ∃ K : EuclideanSpace ℝ (Fin p) → ℝ, IsOrderKernel (holderOrder s) K ∧
      ∀ (n : ℕ), 1 ≤ n →
        c * (n : ℝ) ^ (-(2 * s / (2 * s + (p : ℝ)))) ≤ minimaxRisk p n s L M q r 0 x₀ ∧
        minimaxRisk p n s L M q r 0 x₀ ≤ C * (n : ℝ) ^ (-(2 * s / (2 * s + (p : ℝ)))) ∧
        ∀ f fTilde : EuclideanSpace ℝ (Fin p) → ℝ,
          IsWassersteinContaminated s L M q r 0 f fTilde →
          pointwiseSquaredRisk
              (fun X ↦ kdeEstimator p n K ((n : ℝ) ^ (-(1 / (2 * s + (p : ℝ))))) X x₀)
              f fTilde x₀ ≤
            C * (n : ℝ) ^ (-(2 * s / (2 * s + (p : ℝ)))) := by
  obtain ⟨C, hC, K, hK, hup⟩ := minimaxRisk_le_classical p (M := M) (q := q) hs hL hr x₀
  refine ⟨genStatRiskConst p s L M, genStatRiskConst_pos hL, C, hC, K, hK, fun n hn ↦ ?_⟩
  have hlow := stat_minimaxRisk_lower_bound_of_pos_of_ne_top (q := q) hp hn hs hL hr le_rfl hM x₀
    (eminimaxRisk_ne_top hs hL q r 0 x₀)
  exact ⟨hlow, (hup n hn).1, (hup n hn).2⟩

/-- **Theorem 2.1 (`GPT.tex:234-247`, general `q ∈ [1, ∞]`, `r ∈ [1, ∞)`).**
For all `p ≥ 1`, `s > 0`, `L > 0`, `r ≥ 1`, `M > 0`, `q ∈ [1, ∞]`, and `x₀ ∈ ℝ^p`, establishes the
unconditional two-sided minimax rate
`minimaxRate p n s r ε = max(n ^ (-2s / (2s + p)), ε ^ (2s / (s + 1 + p/r)))` achieved by
kernel density estimation at bandwidth `optimalBandwidth p n s r ε`, proved strictly under
standard Lean axioms. -/
theorem pointwise_density_estimation_general_lp {p : ℕ} (hp : 1 ≤ p)
    {s L M r : ℝ} (hs : 0 < s) (hL : 0 < L) (hr : 1 ≤ r) (hM : 0 < M)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (x₀ : EuclideanSpace ℝ (Fin p)) :
    ∃ c > 0, ∃ C > 0, ∃ K : EuclideanSpace ℝ (Fin p) → ℝ, IsOrderKernel (holderOrder s) K ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
        c * minimaxRate p n s r ε ≤ minimaxRisk p n s L M q r ε x₀ ∧
        minimaxRisk p n s L M q r ε x₀ ≤ C * minimaxRate p n s r ε ∧
        ∀ f fTilde : EuclideanSpace ℝ (Fin p) → ℝ,
          IsWassersteinContaminated s L M q r ε f fTilde →
          pointwiseSquaredRisk
              (fun X ↦ kdeEstimator p n K (optimalBandwidth p n s r ε) X x₀) f fTilde x₀ ≤
            C * minimaxRate p n s r ε := by
  obtain ⟨c, hc, hlow⟩ := minimaxRisk_lower_bound (q := q) (M := M) hp hs hL hr hM x₀
  obtain ⟨C, hC, K, hK, hup⟩ := minimaxRisk_le_general_lp (M := M) (q := q) hp hs hL hr x₀
  exact ⟨c, hc, C, hC, K, hK, fun n hn ε hε0 hε1 ↦
    ⟨hlow n hn ε hε0 hε1, (hup n hn ε hε0.le).1, (hup n hn ε hε0.le).2⟩⟩

/-- **Small-contamination classical regime (`GPT.tex:255-260`).**
When `0 ≤ ε` and `ε ≤ n ^ (-((s + 1 + p / r) / (2 * s + p)))`, `minimaxRate_eq_classical_of_le`
shows both the minimax risk and the optimal KDE bandwidth equal their unperturbed classical
values `n ^ (-2s / (2s + p))` and `n ^ (-1 / (2s + p))`. -/
theorem pointwise_density_estimation_classical_regime {p : ℕ} (hp : 1 ≤ p)
    {s L M r : ℝ} (hs : 0 < s) (hL : 0 < L) (hr : 1 ≤ r) (hM : 0 < M)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (x₀ : EuclideanSpace ℝ (Fin p)) :
    ∃ c > 0, ∃ C > 0, ∃ K : EuclideanSpace ℝ (Fin p) → ℝ, IsOrderKernel (holderOrder s) K ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (ε : ℝ), 0 ≤ ε →
        ε ≤ (n : ℝ) ^ (-((s + 1 + (p : ℝ) / r) / (2 * s + (p : ℝ)))) →
        c * (n : ℝ) ^ (-(2 * s / (2 * s + (p : ℝ)))) ≤ minimaxRisk p n s L M q r ε x₀ ∧
        minimaxRisk p n s L M q r ε x₀ ≤ C * (n : ℝ) ^ (-(2 * s / (2 * s + (p : ℝ)))) ∧
        ∀ f fTilde : EuclideanSpace ℝ (Fin p) → ℝ,
          IsWassersteinContaminated s L M q r ε f fTilde →
          pointwiseSquaredRisk
              (fun X ↦ kdeEstimator p n K ((n : ℝ) ^ (-(1 / (2 * s + (p : ℝ))))) X x₀)
              f fTilde x₀ ≤
            C * (n : ℝ) ^ (-(2 * s / (2 * s + (p : ℝ)))) := by
  obtain ⟨c, hc, hlow⟩ := minimaxRisk_lower_bound (q := q) (M := M) hp hs hL hr hM x₀
  obtain ⟨C, hC, K, hK, hup⟩ := minimaxRisk_le_general_lp (M := M) (q := q) hp hs hL hr x₀
  refine ⟨min c (genStatRiskConst p s L M), lt_min hc (genStatRiskConst_pos hL),
    C, hC, K, hK, fun n hn ε hε0 hε_le ↦ ?_⟩
  obtain ⟨hh, hr_eq⟩ :=
    minimaxRate_eq_classical_of_le hn hs (zero_lt_one.trans_le hr) hε0 hε_le
  obtain ⟨hup_n, hkde_n⟩ := hup n hn ε hε0
  rw [hr_eq] at hup_n hkde_n
  rw [hh] at hkde_n
  refine ⟨?_, hup_n, hkde_n⟩
  rcases eq_or_lt_of_le hε0 with rfl | hε_pos
  · have hstat := stat_minimaxRisk_lower_bound_of_pos_of_ne_top (q := q) hp hn hs hL hr le_rfl hM x₀
      (eminimaxRisk_ne_top hs hL q r 0 x₀)
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans hstat
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hB : 0 < 2 * s + (p : ℝ) := by positivity
    have hA : 0 < s + 1 + (p : ℝ) / r := by positivity
    have hpow1 : (n : ℝ) ^ (-((s + 1 + (p : ℝ) / r) / (2 * s + (p : ℝ)))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn1 (neg_nonpos.mpr (div_nonneg hA.le hB.le))
    have hlow_pos := hlow n hn ε hε_pos (hε_le.trans hpow1)
    rw [hr_eq] at hlow_pos
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans hlow_pos

/-- **Contamination-dominated regime (`GPT.tex:259-260`).**
When `n ^ (-((s + 1 + p / r) / (2 * s + p))) ≤ ε ≤ 1`, both the minimax pointwise squared risk
and the optimal KDE bandwidth are determined by the contamination magnitude `ε`, attaining rate
`ε ^ (2s / (s + 1 + p / r))` at bandwidth `ε ^ (1 / (s + 1 + p / r))`. -/
theorem pointwise_density_estimation_contamination_regime {p : ℕ} (hp : 1 ≤ p)
    {s L M r : ℝ} (hs : 0 < s) (hL : 0 < L) (hr : 1 ≤ r) (hM : 0 < M)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (x₀ : EuclideanSpace ℝ (Fin p)) :
    ∃ c > 0, ∃ C > 0, ∃ K : EuclideanSpace ℝ (Fin p) → ℝ, IsOrderKernel (holderOrder s) K ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (ε : ℝ),
        (n : ℝ) ^ (-((s + 1 + (p : ℝ) / r) / (2 * s + (p : ℝ)))) ≤ ε → ε ≤ 1 →
        c * ε ^ (2 * s / (s + 1 + (p : ℝ) / r)) ≤ minimaxRisk p n s L M q r ε x₀ ∧
        minimaxRisk p n s L M q r ε x₀ ≤ C * ε ^ (2 * s / (s + 1 + (p : ℝ) / r)) ∧
        ∀ f fTilde : EuclideanSpace ℝ (Fin p) → ℝ,
          IsWassersteinContaminated s L M q r ε f fTilde →
          pointwiseSquaredRisk
              (fun X ↦ kdeEstimator p n K (ε ^ (1 / (s + 1 + (p : ℝ) / r))) X x₀)
              f fTilde x₀ ≤
            C * ε ^ (2 * s / (s + 1 + (p : ℝ) / r)) := by
  obtain ⟨c, hc, C, hC, K, hK, hgen⟩ :=
    pointwise_density_estimation_general_lp (q := q) (M := M) hp hs hL hr hM x₀
  refine ⟨c, hc, C, hC, K, hK, fun n hn ε hε_ge hε1 ↦ ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hε0 : 0 < ε := (Real.rpow_pos_of_pos hn' _).trans_le hε_ge
  obtain ⟨hlow, hup, hkde⟩ := hgen n hn ε hε0 hε1
  obtain ⟨hh, hr_eq⟩ :=
    minimaxRate_eq_contamination_of_ge hn hs (zero_lt_one.trans_le hr) hε_ge
  rw [hr_eq] at hlow hup hkde
  rw [hh] at hkde
  exact ⟨hlow, hup, hkde⟩

/-- **Initial `p = 1`, `(q, r) = (2, 2)` suboptimal rate bounds (`GPT.tex:309-311`).**
For all `s > 0`, `L > 0`, `M > 0`, and `x₀ ∈ ℝ^1`, establishes the earlier two-sided bounds
`n ^ (-2s / (2s + 1)) ∨ ε ^ (4s / (2s + 1)) ≲ minimaxRisk 1 n s L M 2 2 ε x₀ ≲
n ^ (-2s / (2s + 1)) ∨ ε ^ (2s / (s + 2))` for all `n ≥ 1` and `ε ∈ (0, 1]`, deduced from the
sharp Euclidean quadratic rate under standard Lean axioms. -/
theorem v1_suboptimal_bounds_p_one {s L M : ℝ} (hs : 0 < s) (hL : 0 < L) (hM : 0 < M)
    (x₀ : EuclideanSpace ℝ (Fin 1)) :
    ∃ c > 0, ∃ C > 0, ∀ (n : ℕ), 1 ≤ n → ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
      c * max ((n : ℝ) ^ (-(2 * s / (2 * s + 1)))) (ε ^ (4 * s / (2 * s + 1))) ≤
        minimaxRisk 1 n s L M 2 2 ε x₀ ∧
      minimaxRisk 1 n s L M 2 2 ε x₀ ≤
        C * max ((n : ℝ) ^ (-(2 * s / (2 * s + 1)))) (ε ^ (2 * s / (s + 2))) := by
  obtain ⟨c, hc, C, hC, _, _, hsharp⟩ :=
    pointwise_density_estimation_euclidean_quadratic (p := 1) le_rfl hs hL hM x₀
  refine ⟨c, hc, C, hC, fun n hn ε hε0 hε1 ↦ ?_⟩
  obtain ⟨hlow, hup, _⟩ := hsharp n hn ε hε0 hε1
  have hexp_lo : 2 * s / (s + 1 + (1 : ℝ) / 2) ≤ 4 * s / (2 * s + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hexp_hi : 2 * s / (s + 2) ≤ 2 * s / (s + 1 + (1 : ℝ) / 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hrate_lo :
      max ((n : ℝ) ^ (-(2 * s / (2 * s + 1)))) (ε ^ (4 * s / (2 * s + 1))) ≤
        minimaxRate 1 n s 2 ε := by
    rw [minimaxRate_def, Nat.cast_one]
    exact max_le_max_left _ (Real.rpow_le_rpow_of_exponent_ge hε0 hε1 hexp_lo)
  have hrate_hi :
      minimaxRate 1 n s 2 ε ≤
        max ((n : ℝ) ^ (-(2 * s / (2 * s + 1)))) (ε ^ (2 * s / (s + 2))) := by
    rw [minimaxRate_def, Nat.cast_one]
    exact max_le_max_left _ (Real.rpow_le_rpow_of_exponent_ge hε0 hε1 hexp_hi)
  exact ⟨(mul_le_mul_of_nonneg_left hrate_lo hc.le).trans hlow,
    hup.trans (mul_le_mul_of_nonneg_left hrate_hi hC.le)⟩

/-- **Joint intended-domain non-vacuity check.**
For every `p ≥ 1`, `s > 0`, `L > 0`, `q ∈ [1, ∞]`, `r ∈ [1, ∞)`, `ε ∈ (0, 1]`, `M > 0`, and
`x₀ ∈ ℝ^p`, the pair `(genContamAltDensity p s L (genScale p s L M) q r ε x₀,
dilatedBaseDensity p (genScale p s L M) x₀)` consists of two distinct, smooth, compactly
supported probability densities satisfying `IsWassersteinContaminated s L M q r ε`. -/
theorem joint_nonvacuity_witness {p : ℕ} (hp : 1 ≤ p) {s L M r ε : ℝ}
    (hs : 0 < s) (hL : 0 < L) (hr : 1 ≤ r) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hM : 0 < M)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (x₀ : EuclideanSpace ℝ (Fin p)) :
    IsWassersteinContaminated s L M q r ε
        (genContamAltDensity p s L (genScale p s L M) q r ε x₀)
        (dilatedBaseDensity p (genScale p s L M) x₀) ∧
      genContamAltDensity p s L (genScale p s L M) q r ε x₀ x₀ ≠
        dilatedBaseDensity p (genScale p s L M) x₀ x₀ := by
  have hW := genContam_wassersteinEDist_le hp hs hL (one_le_genScale p s L M) q hr hε0 hε1 x₀
  exact ⟨(isWassersteinContaminated_genContam_hypotheses (q := q) hp hs hL hr hε0 hε1 hM
      (lowerBaseScale_le_genScale p s L M) (bound_le_genScale p s L M) x₀ hW).2,
    genContamAltDensity_ne_dilatedBaseDensity hp s r hL (genScale_pos p s L M) hε0 q x₀⟩

/-- **Joint minimax non-vacuity witness.**
For all `p ≥ 1`, `n ≥ 1`, `s > 0`, `L > 0`, `r ≥ 1`, `ε ∈ (0, 1]`, `M > 0`, `q ∈ [1, ∞]`, and
`x₀ ∈ ℝ^p`, the minimax risk `minimaxRisk p n s L M q r ε x₀` is strictly positive, the
contamination class is inhabited by a pair `(f, f̃)` with `f x₀ ≠ f̃ x₀`, and an order-`⌈s⌉ - 1`
kernel `K` exists. -/
theorem joint_minimax_nonvacuity_witness {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    {s L M r ε : ℝ} (hs : 0 < s) (hL : 0 < L) (hr : 1 ≤ r) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hM : 0 < M)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (x₀ : EuclideanSpace ℝ (Fin p)) :
    0 < minimaxRisk p n s L M q r ε x₀ ∧
      (∃ f fTilde : EuclideanSpace ℝ (Fin p) → ℝ,
        IsWassersteinContaminated s L M q r ε f fTilde ∧ f x₀ ≠ fTilde x₀) ∧
      (∃ K : EuclideanSpace ℝ (Fin p) → ℝ, IsOrderKernel (holderOrder s) K) := by
  obtain ⟨c, hc, hlow⟩ := minimaxRisk_lower_bound (q := q) (M := M) hp hs hL hr hM x₀
  have hpos : 0 < minimaxRisk p n s L M q r ε x₀ :=
    lt_of_lt_of_le (mul_pos hc (minimaxRate_pos hn s r ε)) (hlow n hn ε hε0 hε1)
  obtain ⟨hcontam, hne⟩ := joint_nonvacuity_witness (q := q) hp hs hL hr hε0 hε1 hM x₀
  exact ⟨hpos, ⟨_, _, hcontam, hne⟩, exists_isOrderKernel p (holderOrder s)⟩

/-! ### `(s', L')`-Hölder contamination class minimax theorems -/

/-- **Unconditional minimax lower bound for the `(s', L')`-Hölder contamination class.**
For all `p ≥ 1`, `0 < s' ≤ s`, `L > 0`, `L' > 0`, `r ≥ 1`, `q ∈ [1, ∞]`, and `x₀ ∈ ℝ^p`, there
exists an `(n, ε)`-independent constant `c > 0` such that
`c * minimaxRate p n s r ε ≤ holderMinimaxRisk p n s L s' L' q r ε x₀` for all `n ≥ 1` and
`ε ∈ (0, 1]`, under standard Lean axioms only. -/
theorem holderMinimaxRisk_lower_bound {p : ℕ} (hp : 1 ≤ p)
    {s L s' L' r : ℝ} (hs : 0 < s) (hL : 0 < L) (hs'0 : 0 < s') (hs' : s' ≤ s)
    (hL' : 0 < L') (hr : 1 ≤ r) {q : ℝ≥0∞} [Fact (1 ≤ q)] (x₀ : EuclideanSpace ℝ (Fin p)) :
    ∃ c > 0, ∀ (n : ℕ), 1 ≤ n → ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
      c * minimaxRate p n s r ε ≤ holderMinimaxRisk p n s L s' L' q r ε x₀ := by
  set h₀ := holderScale p s L s' L'
  have hh₀1 : 1 ≤ h₀ := one_le_holderScale p s L s' L'
  have hh₀_pos : 0 < h₀ := holderScale_pos p s L s' L'
  set c := min (holderStatRiskConst p s L s' L') (genContamRiskConst p s L h₀ q r)
  have hc_pos : 0 < c :=
    lt_min (holderStatRiskConst_pos hL hL') (genContamRiskConst_pos hL hh₀_pos q r)
  refine ⟨c, hc_pos, fun n hn ε hε0 hε1 ↦ ?_⟩
  have hstat :=
    holder_stat_eminimaxRisk_lower_bound (q := q) hp hn hs hL hs'0 hs' hL' hr hε0.le x₀
  have hW := genContam_wassersteinEDist_le hp hs hL hh₀1 q hr hε0 hε1 x₀
  have hcontam :=
    holder_contam_eminimaxRisk_lower_bound (q := q) hp hn hs hL hs'0 hL' hr hε0 hε1 x₀ hW
  have helo := ofReal_min_mul_minimaxRate_le hε0 hstat hcontam
  have hnn : 0 ≤ c * minimaxRate p n s r ε := mul_nonneg hc_pos.le (minimaxRate_pos hn s r ε).le
  rw [holderMinimaxRisk_def, ← ENNReal.toReal_ofReal hnn]
  exact ENNReal.toReal_mono (holderEminimaxRisk_ne_top hs hL hs'0 hL' q r ε x₀) helo

/-- **Two-sided general `ℓ_q^r` minimax rate theorem for the `(s', L')`-Hölder class.**
For all `p ≥ 1`, `0 < s' ≤ s`, `L > 0`, `L' > 0`, `r ≥ 1`, `q ∈ [1, ∞]`, and `x₀ ∈ ℝ^p`,
establishes the two-sided minimax rate `minimaxRate p n s r ε` achieved by kernel density
estimation at bandwidth `optimalBandwidth p n s r ε`. -/
theorem pointwise_density_estimation_holder_general_lp {p : ℕ} (hp : 1 ≤ p)
    {s L s' L' r : ℝ} (hs : 0 < s) (hL : 0 < L) (hs'0 : 0 < s') (hs' : s' ≤ s)
    (hL' : 0 < L') (hr : 1 ≤ r) {q : ℝ≥0∞} [Fact (1 ≤ q)] (x₀ : EuclideanSpace ℝ (Fin p)) :
    ∃ c > 0, ∃ C > 0, ∃ K : EuclideanSpace ℝ (Fin p) → ℝ, IsOrderKernel (holderOrder s) K ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
        c * minimaxRate p n s r ε ≤ holderMinimaxRisk p n s L s' L' q r ε x₀ ∧
        holderMinimaxRisk p n s L s' L' q r ε x₀ ≤ C * minimaxRate p n s r ε ∧
        ∀ f fTilde : EuclideanSpace ℝ (Fin p) → ℝ,
          IsHolderWassersteinContaminated s L s' L' q r ε f fTilde →
          pointwiseSquaredRisk
              (fun X ↦ kdeEstimator p n K (optimalBandwidth p n s r ε) X x₀) f fTilde x₀ ≤
            C * minimaxRate p n s r ε := by
  obtain ⟨c, hc, hlow⟩ :=
    holderMinimaxRisk_lower_bound (q := q) hp hs hL hs'0 hs' hL' hr x₀
  obtain ⟨C, hC, K, hK, hup⟩ :=
    holderMinimaxRisk_le_general_lp (q := q) hp hs hL hs'0 hL' hr x₀
  exact ⟨c, hc, C, hC, K, hK, fun n hn ε hε0 hε1 ↦
    ⟨hlow n hn ε hε0 hε1, (hup n hn ε hε0.le).1, (hup n hn ε hε0.le).2⟩⟩

/-- **Two-sided Euclidean quadratic `(q, r) = (2, 2)` minimax rate theorem for the
`(s', L')`-Hölder contamination class.** Proved strictly under standard Lean axioms. -/
theorem pointwise_density_estimation_holder_euclidean_quadratic {p : ℕ} (hp : 1 ≤ p)
    {s L s' L' : ℝ} (hs : 0 < s) (hL : 0 < L) (hs'0 : 0 < s') (hs' : s' ≤ s) (hL' : 0 < L')
    (x₀ : EuclideanSpace ℝ (Fin p)) :
    ∃ c > 0, ∃ C > 0, ∃ K : EuclideanSpace ℝ (Fin p) → ℝ, IsOrderKernel (holderOrder s) K ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
        c * minimaxRate p n s 2 ε ≤ holderMinimaxRisk p n s L s' L' 2 2 ε x₀ ∧
        holderMinimaxRisk p n s L s' L' 2 2 ε x₀ ≤ C * minimaxRate p n s 2 ε ∧
        ∀ f fTilde : EuclideanSpace ℝ (Fin p) → ℝ,
          IsHolderWassersteinContaminated s L s' L' 2 2 ε f fTilde →
          pointwiseSquaredRisk
              (fun X ↦ kdeEstimator p n K (optimalBandwidth p n s 2 ε) X x₀)
              f fTilde x₀ ≤
            C * minimaxRate p n s 2 ε := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  obtain ⟨c, hc, hlow⟩ :=
    holderMinimaxRisk_lower_bound (q := 2) hp hs hL hs'0 hs' hL' one_le_two x₀
  obtain ⟨C, hC, K, hK, hup⟩ :=
    holderMinimaxRisk_le_euclidean_quadratic p hs hL hs'0 hL' x₀
  exact ⟨c, hc, C, hC, K, hK, fun n hn ε hε0 hε1 ↦
    ⟨hlow n hn ε hε0 hε1, (hup n hn ε hε0.le).1, (hup n hn ε hε0.le).2⟩⟩

/-- **Two-sided `r = 1` minimax rate theorem for the `(s', L')`-Hölder contamination class.**
Holds for all `q ∈ [1, ∞]` strictly under standard Lean axioms. -/
theorem pointwise_density_estimation_holder_wassersteinOne {p : ℕ} (hp : 1 ≤ p)
    {s L s' L' : ℝ} (hs : 0 < s) (hL : 0 < L) (hs'0 : 0 < s') (hs' : s' ≤ s) (hL' : 0 < L')
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (x₀ : EuclideanSpace ℝ (Fin p)) :
    ∃ c > 0, ∃ C > 0, ∃ K : EuclideanSpace ℝ (Fin p) → ℝ, IsOrderKernel (holderOrder s) K ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
        c * minimaxRate p n s 1 ε ≤ holderMinimaxRisk p n s L s' L' q 1 ε x₀ ∧
        holderMinimaxRisk p n s L s' L' q 1 ε x₀ ≤ C * minimaxRate p n s 1 ε ∧
        ∀ f fTilde : EuclideanSpace ℝ (Fin p) → ℝ,
          IsHolderWassersteinContaminated s L s' L' q 1 ε f fTilde →
          pointwiseSquaredRisk
              (fun X ↦ kdeEstimator p n K (optimalBandwidth p n s 1 ε) X x₀)
              f fTilde x₀ ≤
            C * minimaxRate p n s 1 ε := by
  obtain ⟨c, hc, hlow⟩ :=
    holderMinimaxRisk_lower_bound (q := q) hp hs hL hs'0 hs' hL' le_rfl x₀
  obtain ⟨C, hC, K, hK, hup⟩ :=
    holderMinimaxRisk_le_wassersteinOne p (q := q) hs hL hs'0 hL' x₀
  exact ⟨c, hc, C, hC, K, hK, fun n hn ε hε0 hε1 ↦
    ⟨hlow n hn ε hε0 hε1, (hup n hn ε hε0.le).1, (hup n hn ε hε0.le).2⟩⟩

/-- **Two-sided classical (`ε = 0`) minimax rate theorem for the `(s', L')`-Hölder contamination
class.** Proved strictly under standard Lean axioms. -/
theorem pointwise_density_estimation_holder_classical {p : ℕ} (hp : 1 ≤ p)
    {s L s' L' r : ℝ} (hs : 0 < s) (hL : 0 < L) (hs'0 : 0 < s') (hs' : s' ≤ s)
    (hL' : 0 < L') (hr : 1 ≤ r) {q : ℝ≥0∞} [Fact (1 ≤ q)] (x₀ : EuclideanSpace ℝ (Fin p)) :
    ∃ c > 0, ∃ C > 0, ∃ K : EuclideanSpace ℝ (Fin p) → ℝ, IsOrderKernel (holderOrder s) K ∧
      ∀ (n : ℕ), 1 ≤ n →
        c * (n : ℝ) ^ (-(2 * s / (2 * s + (p : ℝ)))) ≤
          holderMinimaxRisk p n s L s' L' q r 0 x₀ ∧
        holderMinimaxRisk p n s L s' L' q r 0 x₀ ≤
          C * (n : ℝ) ^ (-(2 * s / (2 * s + (p : ℝ)))) ∧
        ∀ f fTilde : EuclideanSpace ℝ (Fin p) → ℝ,
          IsHolderWassersteinContaminated s L s' L' q r 0 f fTilde →
          pointwiseSquaredRisk
              (fun X ↦ kdeEstimator p n K ((n : ℝ) ^ (-(1 / (2 * s + (p : ℝ))))) X x₀)
              f fTilde x₀ ≤
            C * (n : ℝ) ^ (-(2 * s / (2 * s + (p : ℝ)))) := by
  obtain ⟨C, hC, K, hK, hup⟩ :=
    holderMinimaxRisk_le_classical p (q := q) hs hL hs'0 hL' hr x₀
  refine ⟨holderStatRiskConst p s L s' L', holderStatRiskConst_pos hL hL', C, hC, K, hK,
    fun n hn ↦ ?_⟩
  have hlow := holder_stat_minimaxRisk_lower_bound_of_ne_top (q := q) hp hn hs hL hs'0 hs' hL'
    hr le_rfl x₀ (holderEminimaxRisk_ne_top hs hL hs'0 hL' q r 0 x₀)
  exact ⟨hlow, (hup n hn).1, (hup n hn).2⟩

/-- **Joint intended-domain non-vacuity witness for the `(s', L')`-Hölder contamination class.**
For all `p ≥ 1`, `n ≥ 1`, `0 < s' ≤ s`, `L > 0`, `L' > 0`, `r ≥ 1`, `ε ∈ (0, 1]`, `q ∈ [1, ∞]`,
and `x₀ ∈ ℝ^p`, `holderMinimaxRisk` is strictly positive, the contamination class contains a pair
`(f, f̃)` with `f x₀ ≠ f̃ x₀`, and an order-`⌈s⌉ - 1` kernel `K` exists. -/
theorem joint_holder_nonvacuity_witness {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    {s L s' L' r ε : ℝ} (hs : 0 < s) (hL : 0 < L) (hs'0 : 0 < s') (hs' : s' ≤ s)
    (hL' : 0 < L') (hr : 1 ≤ r) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (x₀ : EuclideanSpace ℝ (Fin p)) :
    0 < holderMinimaxRisk p n s L s' L' q r ε x₀ ∧
      (∃ f fTilde : EuclideanSpace ℝ (Fin p) → ℝ,
        IsHolderWassersteinContaminated s L s' L' q r ε f fTilde ∧ f x₀ ≠ fTilde x₀) ∧
      (∃ K : EuclideanSpace ℝ (Fin p) → ℝ, IsOrderKernel (holderOrder s) K) := by
  obtain ⟨c, hc, hlow⟩ := holderMinimaxRisk_lower_bound (q := q) hp hs hL hs'0 hs' hL' hr x₀
  have hpos : 0 < holderMinimaxRisk p n s L s' L' q r ε x₀ :=
    lt_of_lt_of_le (mul_pos hc (minimaxRate_pos hn s r ε)) (hlow n hn ε hε0 hε1)
  have hW := genContam_wassersteinEDist_le hp hs hL (one_le_holderScale p s L s' L') q hr
    hε0 hε1 x₀
  have hcontam := (isHolderWassersteinContaminated_genContam_hypotheses (q := q) hs hL hs'0 hL' hr
    hε0 hε1 (lowerBaseScale_le_holderScale_left p s L s' L')
    (lowerBaseScale_le_holderScale_right p s L s' L') x₀ hW).2
  have hne := genContamAltDensity_ne_dilatedBaseDensity hp s r hL (holderScale_pos p s L s' L')
    hε0 q x₀
  exact ⟨hpos, ⟨_, _, hcontam, hne⟩, exists_isOrderKernel p (holderOrder s)⟩

end Papers.arxiv_2511_18828
