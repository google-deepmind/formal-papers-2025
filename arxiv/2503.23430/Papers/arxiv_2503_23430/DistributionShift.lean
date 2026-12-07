module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youngjun Song, Youngsik Hwang, Jonghun Lee,
   Heechang Lee, Dong-Young Lim, "DGSAM: Domain Generalization via Individual Sharpness-Aware
   Minimization", arXiv:2503.23430 (v2), https://arxiv.org/abs/2503.23430. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23430.Defs
public import TauCeti.InformationTheory.KullbackLeibler.Pinsker
public import PaperLib.Probability.MonteCarlo.Ergodicity
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.Distributions.Uniform
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.InformationTheory.KullbackLeibler.Convex
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Distribution Shift Bounds, Individual Sharpness, and Global Sharpness Failure

Section 3.2 and Appendix B.2 of Song, Hwang, Lee, Lee, and Lim, *DGSAM: Domain Generalization via
Individual Sharpness-Aware Minimization*, `arXiv:2503.23430v2`: KL/TV/`W₁` shift bounds,
`indivSharpness` bound, unconditional/repaired worst-case risk bounds, and `Bool`/`tanh` witnesses.

## Main declarations
* `dataLipschitz_iff_dist_le`: equivalence between `DataLipschitz` and real `dist` Lipschitzness.
* `abs_expectedLoss_sub_le_kl`, `abs_expectedLoss_sub_le_kl_of_nonneg`,
  `abs_expectedLoss_sub_le_etv`, `abs_expectedLoss_sub_le_w1`: KL, TV, and `W₁` shift bounds.
* `domainWorstRisk_kl_le`, `domainWorstRisk_etv_le`, `domainWorstRisk_w1_le`,
  `worstCaseRisk_kl_le`, `worstCaseRisk_etv_le`, `worstCaseRisk_w1_le`: unconditional risk bounds.
* `lemma_shift_perturb_repaired`, `theorem_worst_case_upper_repaired`, and `*_repaired` KL/TV/`W₁`
  specializations under per-domain sharpness coverage.
* `theorem_worst_case_global_fails`, `exists_worstCase_both_parts_tv`: global sharpness failure
  and non-degenerate two-domain simultaneous witness for both parts of the worst-case risk theorem.

## Source correspondence
Section 3.2 (`\label{subsec:worst-case}`, Theorem `\ref{thm:worst-case}`) and Appendix B.2
(`\label{app:proof_worst_case}`, Assumption `\ref{ass:ell}`, Lemma `\ref{lem:shift-perturb}`,
Eq. `\eqref{eq:rho-delta}`) of `arXiv:2503.23430v2`, under standard Lean axioms.

## Formalization Notes
1. Signed `|ℓ| ≤ M` under `KL ≤ δ` gives `klShiftBound` (`M * √(2 * δ)`); `klNonnegShiftBound`
   (`M * √(δ / 2)`) requires one-sided bounds such as `0 ≤ ℓ ≤ M`.
2. Both `\eqref{lem:eq1}` and `\eqref{lem:eq2}` (`main_neurips.tex:820-839`) are upper bounds, so
   `domainWorstRisk ≤ expectedLoss + indivSharpness` requires sharpness coverage.
-/

public section
noncomputable section

open MeasureTheory InformationTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2503_23430

section ExpectationShiftBounds

/-- Characterization of `DataLipschitz` via real `dist` on any `PseudoMetricSpace`. -/
@[simp] theorem dataLipschitz_iff_dist_le {E X : Type*} [PseudoMetricSpace X] {Lx : ℝ}
    {ℓ : E → X → ℝ} : DataLipschitz Lx ℓ ↔
      0 ≤ Lx ∧ ∀ θ : E, ∀ x x' : X, |ℓ θ x - ℓ θ x'| ≤ Lx * dist x x' := by
  refine ⟨fun h ↦ ⟨h.nonneg_dataLip, fun θ x x' ↦ ?_⟩, fun ⟨hLx, h⟩ ↦ ⟨hLx, fun θ x x' ↦ ?_⟩⟩
  · have h1 := h.edist_le θ x x'
    rw [edist_dist, ← ENNReal.ofReal_mul h.nonneg_dataLip] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg h.nonneg_dataLip dist_nonneg)).mp h1
  · rw [edist_dist, ← ENNReal.ofReal_mul hLx]; exact ENNReal.ofReal_le_ofReal (h θ x x')
variable {E X : Type*} [SeminormedAddCommGroup E] [MeasurableSpace X] {M G : ℝ} {ℓ : E → X → ℝ}
private lemma tvDist_le_sqrt_two_mul_kl {D D₀ : ProbabilityMeasure X} {δ : ℝ} (hδ : 0 ≤ δ)
    (hkl : klDiv (D : Measure X) (D₀ : Measure X) ≤ ENNReal.ofReal δ) :
    tvDist (D : Measure X) (D₀ : Measure X) ≤ Real.sqrt (2 * δ) := by
  have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top <|
    (TauCeti.etvDist_sq_le_two_mul_klDiv.trans (mul_le_mul_right hkl 2)).trans_eq
      (by rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)])
  rw [ENNReal.toReal_pow, ← tvDist, ENNReal.toReal_ofReal (mul_nonneg zero_le_two hδ)] at hm
  exact Real.le_sqrt_of_sq_le hm
private lemma abs_expectedLoss_sub_le_half_mul_tvDist_of_nonneg (hℓ : LossBounds M G ℓ)
    (D D₀ : ProbabilityMeasure X) (θ : E) (hnn : ∀ x : X, 0 ≤ ℓ θ x) :
    |expectedLoss ℓ D θ - expectedLoss ℓ D₀ θ| ≤
      (M / 2) * tvDist (D : Measure X) (D₀ : Measure X) := by
  have hi (μ : ProbabilityMeasure X) :
      ∫ x, (ℓ θ x - M / 2) ∂(μ : Measure X) = expectedLoss ℓ μ θ - M / 2 := by
    rw [expectedLoss_apply, integral_sub (hℓ.integrable μ θ) (integrable_const _),
      integral_const, probReal_univ, one_smul]
  rw [show expectedLoss ℓ D θ - expectedLoss ℓ D₀ θ = (∫ x, (ℓ θ x - M / 2) ∂(D : Measure X)) -
    ∫ x, (ℓ θ x - M / 2) ∂(D₀ : Measure X) by rw [hi D, hi D₀]; ring]
  exact ProbabilityTheory.abs_integral_sub_integral_le_mul_tvDist
    ((hℓ.measurable_loss θ).sub measurable_const) fun x ↦ by
      rw [Pi.sub_apply]
      exact abs_le.mpr ⟨by linarith [hnn x], by linarith [(abs_le.mp (hℓ.abs_le θ x)).2]⟩
/-- Under `|ℓ| ≤ M`, `KL(D ‖ D₀) ≤ δ` bounds `|L_D(θ) - L_{D₀}(θ)|` by `klShiftBound M δ`. -/
theorem abs_expectedLoss_sub_le_kl (hℓ : LossBounds M G ℓ) {D D₀ : ProbabilityMeasure X}
    {δ : ℝ} (hδ : 0 ≤ δ) (hkl : klDiv (D : Measure X) (D₀ : Measure X) ≤ ENNReal.ofReal δ)
    (θ : E) : |expectedLoss ℓ D θ - expectedLoss ℓ D₀ θ| ≤ klShiftBound M δ := by
  rw [expectedLoss_apply, expectedLoss_apply, klShiftBound_def]
  exact (ProbabilityTheory.abs_integral_sub_integral_le_mul_tvDist (hℓ.measurable_loss θ)
    (hℓ.abs_le θ)).trans (mul_le_mul_of_nonneg_left (tvDist_le_sqrt_two_mul_kl hδ hkl)
    hℓ.nonneg_bound)
/-- Under `0 ≤ ℓ ≤ M`, `KL(D ‖ D₀) ≤ δ` gives shift `≤ klNonnegShiftBound M δ`. -/
theorem abs_expectedLoss_sub_le_kl_of_nonneg (hℓ : LossBounds M G ℓ) {D D₀ : ProbabilityMeasure X}
    {δ : ℝ} (hδ : 0 ≤ δ) (hkl : klDiv (D : Measure X) (D₀ : Measure X) ≤ ENNReal.ofReal δ)
    (θ : E) (hnn : ∀ x : X, 0 ≤ ℓ θ x) :
    |expectedLoss ℓ D θ - expectedLoss ℓ D₀ θ| ≤ klNonnegShiftBound M δ := by
  have hc : (M / 2) * Real.sqrt (2 * δ) = klNonnegShiftBound M δ := by
    rw [klNonnegShiftBound_def, show (2 : ℝ) * δ = 2 ^ 2 * (δ / 2) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring
  exact (abs_expectedLoss_sub_le_half_mul_tvDist_of_nonneg hℓ D D₀ θ hnn).trans
    ((mul_le_mul_of_nonneg_left (tvDist_le_sqrt_two_mul_kl hδ hkl)
      (div_nonneg hℓ.nonneg_bound zero_le_two)).trans_eq hc)
/-- Identity relating `klNonnegShiftBound M δ` to `G * rhoKL M G δ` when `G ≠ 0`. -/
theorem klNonnegShiftBound_eq_mul_rhoKL {M G δ : ℝ} (hG : G ≠ 0) :
    klNonnegShiftBound M δ = G * rhoKL M G δ := by
  rw [klNonnegShiftBound_def, rhoKL_def]; field_simp
/-- Under `0 < G` and `0 ≤ ℓ ≤ M`, `KL ≤ δ` gives `|L_D(θ) - L_{D₀}(θ)| ≤ G * rhoKL M G δ`. -/
theorem abs_expectedLoss_sub_le_mul_rhoKL_of_nonneg (hℓ : LossBounds M G ℓ) (hG : 0 < G)
    {D D₀ : ProbabilityMeasure X} {δ : ℝ} (hδ : 0 ≤ δ)
    (hkl : klDiv (D : Measure X) (D₀ : Measure X) ≤ ENNReal.ofReal δ) (θ : E)
    (hnn : ∀ x : X, 0 ≤ ℓ θ x) : |expectedLoss ℓ D θ - expectedLoss ℓ D₀ θ| ≤ G * rhoKL M G δ :=
  (abs_expectedLoss_sub_le_kl_of_nonneg hℓ hδ hkl θ hnn).trans_eq
    (klNonnegShiftBound_eq_mul_rhoKL hG.ne')
/-- Under `|ℓ| ≤ M`, `etvDist D D₀ ≤ ENNReal.ofReal δ` bounds shift by `M * δ`. -/
theorem abs_expectedLoss_sub_le_etv (hℓ : LossBounds M G ℓ) {D D₀ : ProbabilityMeasure X}
    {δ : ℝ} (hδ : 0 ≤ δ) (hetv : etvDist (D : Measure X) (D₀ : Measure X) ≤ ENNReal.ofReal δ)
    (θ : E) : |expectedLoss ℓ D θ - expectedLoss ℓ D₀ θ| ≤ M * δ := by
  have htv : tvDist (D : Measure X) (D₀ : Measure X) ≤ δ := by
    rw [tvDist]
    simpa [ENNReal.toReal_ofReal hδ] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hetv
  rw [expectedLoss_apply, expectedLoss_apply]
  exact (ProbabilityTheory.abs_integral_sub_integral_le_mul_tvDist
    (hℓ.measurable_loss θ) (hℓ.abs_le θ)).trans (mul_le_mul_of_nonneg_left htv hℓ.nonneg_bound)
/-- Under `|ℓ| ≤ M`, `ENNReal.ofReal (tvDist D D₀) ≤ ENNReal.ofReal δ` gives shift `≤ M * δ`. -/
theorem abs_expectedLoss_sub_le_tv (hℓ : LossBounds M G ℓ) {D D₀ : ProbabilityMeasure X}
    {δ : ℝ} (hδ : 0 ≤ δ)
    (htv : ENNReal.ofReal (tvDist (D : Measure X) (D₀ : Measure X)) ≤ ENNReal.ofReal δ)
    (θ : E) : |expectedLoss ℓ D θ - expectedLoss ℓ D₀ θ| ≤ M * δ :=
  abs_expectedLoss_sub_le_etv hℓ hδ (ofReal_tvDist (D : Measure X) (D₀ : Measure X) ▸ htv) θ
/-- Under half-TV `tvDist D D₀ / 2 ≤ δ`, signed `|ℓ| ≤ M` gives shift bound `2 * M * δ`. -/
theorem abs_expectedLoss_sub_le_half_tv (hℓ : LossBounds M G ℓ) {D D₀ : ProbabilityMeasure X}
    {δ : ℝ} (htv : tvDist (D : Measure X) (D₀ : Measure X) / 2 ≤ δ) (θ : E) :
    |expectedLoss ℓ D θ - expectedLoss ℓ D₀ θ| ≤ 2 * M * δ := by
  rw [expectedLoss_apply, expectedLoss_apply]
  exact (ProbabilityTheory.abs_integral_sub_integral_le_mul_tvDist (hℓ.measurable_loss θ)
    (hℓ.abs_le θ)).trans ((mul_le_mul_of_nonneg_left (show tvDist (D : Measure X)
    (D₀ : Measure X) ≤ 2 * δ by linarith) hℓ.nonneg_bound).trans_eq (by ring))
/-- Under half-TV `tvDist D D₀ / 2 ≤ δ` and `0 ≤ ℓ ≤ M`, the shift is at most `M * δ`. -/
theorem abs_expectedLoss_sub_le_half_tv_of_nonneg (hℓ : LossBounds M G ℓ)
    {D D₀ : ProbabilityMeasure X} {δ : ℝ} (htv : tvDist (D : Measure X) (D₀ : Measure X) / 2 ≤ δ)
    (θ : E) (hnn : ∀ x : X, 0 ≤ ℓ θ x) : |expectedLoss ℓ D θ - expectedLoss ℓ D₀ θ| ≤ M * δ :=
  (abs_expectedLoss_sub_le_half_mul_tvDist_of_nonneg hℓ D D₀ θ hnn).trans
    ((mul_le_mul_of_nonneg_left (show tvDist (D : Measure X) (D₀ : Measure X) ≤ 2 * δ by linarith)
      (div_nonneg hℓ.nonneg_bound zero_le_two)).trans_eq (by ring))
/-- Identity relating `M * δ` to `G * rhoTV M G δ` when `G ≠ 0`. -/
theorem mul_eq_mul_rhoTV {M G δ : ℝ} (hG : G ≠ 0) : M * δ = G * rhoTV M G δ := by
  rw [rhoTV_def]; field_simp
/-- Under `LossBounds M G ℓ` and `DataLipschitz Lx ℓ`, `W₁ ≤ δ` gives shift `≤ Lx * δ`. -/
theorem abs_expectedLoss_sub_le_w1 [PseudoEMetricSpace X] {Lx : ℝ} (hℓ : LossBounds M G ℓ)
    (hLip : DataLipschitz Lx ℓ) {D D₀ : ProbabilityMeasure X} {δ : ℝ} (hδ : 0 ≤ δ)
    (hw : TauCeti.wassersteinEDist 1 (D : Measure X) (D₀ : Measure X) ≤ ENNReal.ofReal δ)
    (θ : E) : |expectedLoss ℓ D θ - expectedLoss ℓ D₀ θ| ≤ Lx * δ := by
  rcases hLip.nonneg_dataLip.eq_or_lt with h0 | hpos
  · obtain ⟨x₀⟩ := (D : Measure X).nonempty_of_neZero
    have hc : ∀ x, ℓ θ x = ℓ θ x₀ := fun x ↦ by
      have h := hLip.edist_le θ x x₀
      rw [← h0, ENNReal.ofReal_zero, zero_mul, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h
      exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
    have hi (μ : ProbabilityMeasure X) : expectedLoss ℓ μ θ = ℓ θ x₀ := by
      simp [expectedLoss_apply, integral_congr_ae (ae_of_all _ hc)]
    rw [hi D, hi D₀, sub_self, abs_zero, ← h0, zero_mul]
  · let c := Lx⁻¹; have hc : 0 < c := inv_pos.mpr hpos
    have hfl : LipschitzWith 1 (fun x ↦ c * ℓ θ x) := fun x x' ↦ by
      rw [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq, ← mul_sub, abs_mul,
        abs_of_pos hc, ENNReal.ofReal_mul hc.le]
      exact (mul_le_mul_right (hLip.edist_le θ x x') (ENNReal.ofReal c)).trans_eq
        (by rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le, inv_mul_cancel₀ hpos.ne',
          ENNReal.ofReal_one, one_mul])
    have hkr {g : X → ℝ} (hg : LipschitzWith 1 g) (hi₁ : Integrable g (D : Measure X))
        (hi₂ : Integrable g (D₀ : Measure X)) :
        ∫ x, g x ∂(D : Measure X) - ∫ x, g x ∂(D₀ : Measure X) ≤ δ :=
      (ENNReal.ofReal_le_ofReal_iff hδ).mp
        ((TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hg hi₁ hi₂).trans hw)
    have h₁ := hkr hfl ((hℓ.integrable D θ).const_mul c) ((hℓ.integrable D₀ θ).const_mul c)
    have h₂ := hkr hfl.neg ((hℓ.integrable D θ).const_mul c).neg
      ((hℓ.integrable D₀ θ).const_mul c).neg
    simp only [Pi.neg_apply, integral_neg, integral_const_mul, ← expectedLoss_apply] at h₁ h₂
    have habs : c * |expectedLoss ℓ D θ - expectedLoss ℓ D₀ θ| ≤ δ := by
      rw [← abs_of_pos hc, ← abs_mul]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact (le_of_eq (by dsimp only [c]; field_simp)).trans (mul_le_mul_of_nonneg_left habs hpos.le)
/-- Identity relating `Lx * δ` to `G * rhoW1 Lx G δ` when `G ≠ 0`. -/
theorem mul_eq_mul_rhoW1 {Lx G δ : ℝ} (hG : G ≠ 0) : Lx * δ = G * rhoW1 Lx G δ := by
  rw [rhoW1_def]; field_simp

end ExpectationShiftBounds

section WorstCaseBounds
variable {E X : Type*} [MeasurableSpace X] {M G : ℝ} {ℓ : E → X → ℝ}
/-- Generic worst-case domain risk bound from a uniform shift bound on a nonempty ball. -/
theorem domainWorstRisk_le_expectedLoss_add {div : Measure X → Measure X → ℝ≥0∞}
    {D₀ : ProbabilityMeasure X} {δ shiftRadius : ℝ} {θ : E}
    (hself : D₀ ∈ uncertaintyBall div D₀ δ) (hshift : ∀ D ∈ uncertaintyBall div D₀ δ,
      expectedLoss ℓ D θ - expectedLoss ℓ D₀ θ ≤ shiftRadius) :
    domainWorstRisk div ℓ D₀ δ θ ≤ expectedLoss ℓ D₀ θ + shiftRadius := by
  rw [domainWorstRisk_apply]; refine csSup_le ⟨expectedLoss ℓ D₀ θ, D₀, hself, rfl⟩ ?_
  rintro r ⟨D, hD, rfl⟩; linarith [hshift D hD]
private lemma worstCaseRisk_le_add_avg_of_domain {S : ℕ} {div : Measure X → Measure X → ℝ≥0∞}
    (src : Fin S → ProbabilityMeasure X) {δ : ℝ} {θ : E} (b : Fin S → ℝ)
    (hdom : ∀ i : Fin S, domainWorstRisk div ℓ (src i) δ θ ≤ expectedLoss ℓ (src i) θ + b i) :
    worstCaseRisk div ℓ src δ θ ≤
      totalLoss (fun i θ ↦ expectedLoss ℓ (src i) θ) θ + (S : ℝ)⁻¹ * ∑ i : Fin S, b i := by
  rw [worstCaseRisk_apply, totalLoss_apply, ← mul_add, ← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hdom i)
    (inv_nonneg.mpr (Nat.cast_nonneg S))
private lemma worstCaseRisk_le_add_of_domain {S : ℕ} {div : Measure X → Measure X → ℝ≥0∞}
    (src : Fin S → ProbabilityMeasure X) {δ r : ℝ} {θ : E} (hr : 0 ≤ r)
    (hdom : ∀ i : Fin S, domainWorstRisk div ℓ (src i) δ θ ≤ expectedLoss ℓ (src i) θ + r) :
    worstCaseRisk div ℓ src δ θ ≤ totalLoss (fun i θ ↦ expectedLoss ℓ (src i) θ) θ + r := by
  have h := worstCaseRisk_le_add_avg_of_domain (ℓ := ℓ) src (fun _ ↦ r) hdom
  rcases Nat.eq_zero_or_pos S with rfl | hS
  · simp [hr]
  · rwa [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_pos.mpr hS).ne', one_mul] at h
/-- Generic average worst-case domain risk bound from uniform per-domain shift bounds. -/
theorem worstCaseRisk_le_totalLoss_add {S : ℕ} {div : Measure X → Measure X → ℝ≥0∞}
    {src : Fin S → ProbabilityMeasure X} {δ shiftRadius : ℝ} {θ : E} (hnonneg : 0 ≤ shiftRadius)
    (hself : ∀ i : Fin S, src i ∈ uncertaintyBall div (src i) δ)
    (hshift : ∀ i : Fin S, ∀ D ∈ uncertaintyBall div (src i) δ,
      expectedLoss ℓ D θ - expectedLoss ℓ (src i) θ ≤ shiftRadius) :
    worstCaseRisk div ℓ src δ θ ≤
      totalLoss (fun i θ ↦ expectedLoss ℓ (src i) θ) θ + shiftRadius :=
  worstCaseRisk_le_add_of_domain src hnonneg fun i ↦
    domainWorstRisk_le_expectedLoss_add (hself i) (hshift i)
private lemma uncertaintyBall_tv_eq_etv (D₀ : ProbabilityMeasure X) (δ : ℝ) :
    uncertaintyBall (fun μ ν ↦ ENNReal.ofReal (tvDist μ ν)) D₀ δ =
      uncertaintyBall etvDist D₀ δ := by ext D; simp [mem_uncertaintyBall_iff, ofReal_tvDist]
variable [SeminormedAddCommGroup E]
/-- Under `LossBounds M G ℓ` and `0 ≤ ρ`, individual sharpness of expected loss is `≤ G * ρ`. -/
theorem indivSharpness_expectedLoss_le (hℓ : LossBounds M G ℓ) (D₀ : ProbabilityMeasure X)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : E) : indivSharpness (expectedLoss ℓ D₀) ρ θ ≤ G * ρ := by
  refine indivSharpness_le_mul_of_lipschitz hρ hℓ.nonneg_paramLip θ fun ε hε ↦ ?_
  rw [expectedLoss_apply, expectedLoss_apply,
    ← integral_sub (hℓ.integrable D₀ (θ + ε)) (hℓ.integrable D₀ θ)]
  exact abs_integral_le_integral_abs.trans ((integral_mono ((hℓ.integrable D₀ (θ + ε)).sub
    (hℓ.integrable D₀ θ)).abs (integrable_const (G * ‖ε‖)) fun x ↦ by
    simpa using hℓ.param_lipschitz (θ + ε) θ x).trans_eq (by simp))
/-- Unconditional worst-case domain risk bound under KL divergence for signed bounded loss. -/
theorem domainWorstRisk_kl_le (hℓ : LossBounds M G ℓ) (D₀ : ProbabilityMeasure X) {δ : ℝ}
    (hδ : 0 ≤ δ) (θ : E) :
    domainWorstRisk klDiv ℓ D₀ δ θ ≤ expectedLoss ℓ D₀ θ + klShiftBound M δ :=
  domainWorstRisk_le_expectedLoss_add (self_mem_uncertaintyBall D₀ δ (klDiv_self _)) fun _ hD ↦
    (le_abs_self _).trans (abs_expectedLoss_sub_le_kl hℓ hδ (mem_uncertaintyBall_iff.mp hD) θ)
/-- Unconditional worst-case domain risk bound under KL divergence for nonnegative loss. -/
theorem domainWorstRisk_kl_le_of_nonneg (hℓ : LossBounds M G ℓ) (D₀ : ProbabilityMeasure X)
    {δ : ℝ} (hδ : 0 ≤ δ) (θ : E) (hnn : ∀ x : X, 0 ≤ ℓ θ x) :
    domainWorstRisk klDiv ℓ D₀ δ θ ≤ expectedLoss ℓ D₀ θ + klNonnegShiftBound M δ :=
  domainWorstRisk_le_expectedLoss_add (self_mem_uncertaintyBall D₀ δ (klDiv_self _)) fun _ hD ↦
    (le_abs_self _).trans
      (abs_expectedLoss_sub_le_kl_of_nonneg hℓ hδ (mem_uncertaintyBall_iff.mp hD) θ hnn)
/-- Unconditional worst-case domain risk bound under total variation (`etvDist`). -/
theorem domainWorstRisk_etv_le (hℓ : LossBounds M G ℓ) (D₀ : ProbabilityMeasure X) {δ : ℝ}
    (hδ : 0 ≤ δ) (θ : E) : domainWorstRisk etvDist ℓ D₀ δ θ ≤ expectedLoss ℓ D₀ θ + M * δ :=
  domainWorstRisk_le_expectedLoss_add (self_mem_uncertaintyBall D₀ δ (etvDist_self _)) fun _ hD ↦
    (le_abs_self _).trans (abs_expectedLoss_sub_le_etv hℓ hδ (mem_uncertaintyBall_iff.mp hD) θ)
/-- Unconditional worst-case domain risk bound under `tvDist` (`ENNReal.ofReal (tvDist · ·)`). -/
theorem domainWorstRisk_tv_le (hℓ : LossBounds M G ℓ) (D₀ : ProbabilityMeasure X) {δ : ℝ}
    (hδ : 0 ≤ δ) (θ : E) : domainWorstRisk (fun μ ν ↦ ENNReal.ofReal (tvDist μ ν)) ℓ D₀ δ θ ≤
      expectedLoss ℓ D₀ θ + M * δ := by
  simpa only [domainWorstRisk_apply, uncertaintyBall_tv_eq_etv] using
    domainWorstRisk_etv_le hℓ D₀ hδ θ
/-- Unconditional worst-case domain risk bound under `1`-Wasserstein distance. -/
theorem domainWorstRisk_w1_le [PseudoEMetricSpace X] [MeasurableEq X] {Lx : ℝ}
    (hℓ : LossBounds M G ℓ) (hLip : DataLipschitz Lx ℓ) (D₀ : ProbabilityMeasure X) {δ : ℝ}
    (hδ : 0 ≤ δ) (θ : E) :
    domainWorstRisk (TauCeti.wassersteinEDist 1) ℓ D₀ δ θ ≤ expectedLoss ℓ D₀ θ + Lx * δ :=
  domainWorstRisk_le_expectedLoss_add
    (self_mem_uncertaintyBall D₀ δ (TauCeti.wassersteinEDist_self 1 _)) fun _ hD ↦
    (le_abs_self _).trans (abs_expectedLoss_sub_le_w1 hℓ hLip hδ (mem_uncertaintyBall_iff.mp hD) θ)
/-- Unconditional average worst-case risk bound under KL divergence for signed bounded loss. -/
theorem worstCaseRisk_kl_le {S : ℕ} (hℓ : LossBounds M G ℓ) (src : Fin S → ProbabilityMeasure X)
    {δ : ℝ} (hδ : 0 ≤ δ) (θ : E) : worstCaseRisk klDiv ℓ src δ θ ≤
      totalLoss (fun i θ ↦ expectedLoss ℓ (src i) θ) θ + klShiftBound M δ :=
  worstCaseRisk_le_add_of_domain src
    (klShiftBound_def M δ ▸ mul_nonneg hℓ.nonneg_bound (Real.sqrt_nonneg _)) fun i ↦
    domainWorstRisk_kl_le hℓ (src i) hδ θ
/-- Unconditional average worst-case risk bound under KL divergence for nonnegative loss. -/
theorem worstCaseRisk_kl_le_of_nonneg {S : ℕ} (hℓ : LossBounds M G ℓ)
    (src : Fin S → ProbabilityMeasure X) {δ : ℝ} (hδ : 0 ≤ δ) (θ : E) (hnn : ∀ x : X, 0 ≤ ℓ θ x) :
    worstCaseRisk klDiv ℓ src δ θ ≤
      totalLoss (fun i θ ↦ expectedLoss ℓ (src i) θ) θ + klNonnegShiftBound M δ :=
  worstCaseRisk_le_add_of_domain src
    (klNonnegShiftBound_def M δ ▸ mul_nonneg hℓ.nonneg_bound (Real.sqrt_nonneg _)) fun i ↦
    domainWorstRisk_kl_le_of_nonneg hℓ (src i) hδ θ hnn
/-- Unconditional average worst-case risk bound under total variation (`etvDist`). -/
theorem worstCaseRisk_etv_le {S : ℕ} (hℓ : LossBounds M G ℓ) (src : Fin S → ProbabilityMeasure X)
    {δ : ℝ} (hδ : 0 ≤ δ) (θ : E) :
    worstCaseRisk etvDist ℓ src δ θ ≤ totalLoss (fun i θ ↦ expectedLoss ℓ (src i) θ) θ + M * δ :=
  worstCaseRisk_le_add_of_domain src (mul_nonneg hℓ.nonneg_bound hδ) fun i ↦
    domainWorstRisk_etv_le hℓ (src i) hδ θ
/-- Unconditional average worst-case risk bound under `tvDist` (`ENNReal.ofReal (tvDist · ·)`). -/
theorem worstCaseRisk_tv_le {S : ℕ} (hℓ : LossBounds M G ℓ) (src : Fin S → ProbabilityMeasure X)
    {δ : ℝ} (hδ : 0 ≤ δ) (θ : E) :
    worstCaseRisk (fun μ ν ↦ ENNReal.ofReal (tvDist μ ν)) ℓ src δ θ ≤
      totalLoss (fun i θ ↦ expectedLoss ℓ (src i) θ) θ + M * δ := by
  simpa only [worstCaseRisk_apply, domainWorstRisk_apply, uncertaintyBall_tv_eq_etv] using
    worstCaseRisk_etv_le hℓ src hδ θ
/-- Unconditional average worst-case risk bound under `1`-Wasserstein distance. -/
theorem worstCaseRisk_w1_le [PseudoEMetricSpace X] [MeasurableEq X] {S : ℕ} {Lx : ℝ}
    (hℓ : LossBounds M G ℓ) (hLip : DataLipschitz Lx ℓ) (src : Fin S → ProbabilityMeasure X)
    {δ : ℝ} (hδ : 0 ≤ δ) (θ : E) : worstCaseRisk (TauCeti.wassersteinEDist 1) ℓ src δ θ ≤
      totalLoss (fun i θ ↦ expectedLoss ℓ (src i) θ) θ + Lx * δ :=
  worstCaseRisk_le_add_of_domain src (mul_nonneg hLip.nonneg_dataLip hδ) fun i ↦
    domainWorstRisk_w1_le hℓ hLip (src i) hδ θ
private lemma worstCaseRisk_repaired_of_domain {S : ℕ} {div : Measure X → Measure X → ℝ≥0∞}
    (src : Fin S → ProbabilityMeasure X) {δ ρ : ℝ} {θ : E}
    (hdom : ∀ i : Fin S, domainWorstRisk div ℓ (src i) δ θ ≤
      expectedLoss ℓ (src i) θ + indivSharpness (expectedLoss ℓ (src i)) ρ θ) :
    worstCaseRisk div ℓ src δ θ ≤ totalLoss (fun i θ ↦ expectedLoss ℓ (src i) θ) θ +
      avgIndivSharpness (fun i θ ↦ expectedLoss ℓ (src i) θ) ρ θ := by
  rw [avgIndivSharpness_apply]; exact worstCaseRisk_le_add_avg_of_domain (ℓ := ℓ) src _ hdom
/-- Repaired local shift-perturbation bound under sharpness coverage `shiftRadius ≤ S_i`. -/
theorem lemma_shift_perturb_repaired {div : Measure X → Measure X → ℝ≥0∞}
    (D₀ : ProbabilityMeasure X) {δ ρ shiftRadius : ℝ} {θ : E}
    (hself : D₀ ∈ uncertaintyBall div D₀ δ) (hshift : ∀ D ∈ uncertaintyBall div D₀ δ,
      expectedLoss ℓ D θ - expectedLoss ℓ D₀ θ ≤ shiftRadius)
    (hcov : shiftRadius ≤ indivSharpness (expectedLoss ℓ D₀) ρ θ) : domainWorstRisk div ℓ D₀ δ θ ≤
      expectedLoss ℓ D₀ θ + indivSharpness (expectedLoss ℓ D₀) ρ θ :=
  (domainWorstRisk_le_expectedLoss_add hself hshift).trans (add_le_add_right hcov _)
/-- Repaired average worst-case risk bound under per-domain sharpness coverage. -/
theorem theorem_worst_case_upper_repaired {S : ℕ} {div : Measure X → Measure X → ℝ≥0∞}
    (src : Fin S → ProbabilityMeasure X) {δ ρ shiftRadius : ℝ} {θ : E}
    (hself : ∀ i : Fin S, src i ∈ uncertaintyBall div (src i) δ)
    (hshift : ∀ i : Fin S, ∀ D ∈ uncertaintyBall div (src i) δ,
      expectedLoss ℓ D θ - expectedLoss ℓ (src i) θ ≤ shiftRadius)
    (hcov : ∀ i : Fin S, shiftRadius ≤ indivSharpness (expectedLoss ℓ (src i)) ρ θ) :
    worstCaseRisk div ℓ src δ θ ≤ totalLoss (fun i θ ↦ expectedLoss ℓ (src i) θ) θ +
      avgIndivSharpness (fun i θ ↦ expectedLoss ℓ (src i) θ) ρ θ :=
  worstCaseRisk_repaired_of_domain src fun i ↦
    lemma_shift_perturb_repaired (src i) (hself i) (hshift i) (hcov i)
/-- Repaired KL shift-perturbation theorem for signed bounded losses under coverage. -/
theorem lemma_shift_perturb_kl_repaired (hℓ : LossBounds M G ℓ) (D₀ : ProbabilityMeasure X)
    {δ ρ : ℝ} (hδ : 0 ≤ δ) (θ : E)
    (hcov : klShiftBound M δ ≤ indivSharpness (expectedLoss ℓ D₀) ρ θ) :
    domainWorstRisk klDiv ℓ D₀ δ θ ≤
      expectedLoss ℓ D₀ θ + indivSharpness (expectedLoss ℓ D₀) ρ θ :=
  (domainWorstRisk_kl_le hℓ D₀ hδ θ).trans (add_le_add_right hcov _)
/-- Repaired KL shift-perturbation theorem for nonnegative bounded losses under coverage. -/
theorem lemma_shift_perturb_kl_nonneg_repaired (hℓ : LossBounds M G ℓ) (D₀ : ProbabilityMeasure X)
    {δ ρ : ℝ} (hδ : 0 ≤ δ) (θ : E) (hnn : ∀ x : X, 0 ≤ ℓ θ x)
    (hcov : klNonnegShiftBound M δ ≤ indivSharpness (expectedLoss ℓ D₀) ρ θ) :
    domainWorstRisk klDiv ℓ D₀ δ θ ≤
      expectedLoss ℓ D₀ θ + indivSharpness (expectedLoss ℓ D₀) ρ θ :=
  (domainWorstRisk_kl_le_of_nonneg hℓ D₀ hδ θ hnn).trans (add_le_add_right hcov _)
/-- Repaired total-variation shift-perturbation theorem under sharpness coverage. -/
theorem lemma_shift_perturb_tv_repaired (hℓ : LossBounds M G ℓ) (D₀ : ProbabilityMeasure X)
    {δ ρ : ℝ} (hδ : 0 ≤ δ) (θ : E) (hcov : M * δ ≤ indivSharpness (expectedLoss ℓ D₀) ρ θ) :
    domainWorstRisk etvDist ℓ D₀ δ θ ≤
      expectedLoss ℓ D₀ θ + indivSharpness (expectedLoss ℓ D₀) ρ θ :=
  (domainWorstRisk_etv_le hℓ D₀ hδ θ).trans (add_le_add_right hcov _)
/-- Repaired `1`-Wasserstein shift-perturbation theorem under sharpness coverage. -/
theorem lemma_shift_perturb_w1_repaired [PseudoEMetricSpace X] [MeasurableEq X] {Lx : ℝ}
    (hℓ : LossBounds M G ℓ) (hLip : DataLipschitz Lx ℓ) (D₀ : ProbabilityMeasure X) {δ ρ : ℝ}
    (hδ : 0 ≤ δ) (θ : E) (hcov : Lx * δ ≤ indivSharpness (expectedLoss ℓ D₀) ρ θ) :
    domainWorstRisk (TauCeti.wassersteinEDist 1) ℓ D₀ δ θ ≤
      expectedLoss ℓ D₀ θ + indivSharpness (expectedLoss ℓ D₀) ρ θ :=
  (domainWorstRisk_w1_le hℓ hLip D₀ hδ θ).trans (add_le_add_right hcov _)
/-- Repaired worst-case KL risk bound under per-domain sharpness coverage. -/
theorem theorem_worst_case_upper_kl_repaired {S : ℕ} (hℓ : LossBounds M G ℓ)
    (src : Fin S → ProbabilityMeasure X) {δ ρ : ℝ} (hδ : 0 ≤ δ) (θ : E)
    (hcov : ∀ i : Fin S, klShiftBound M δ ≤ indivSharpness (expectedLoss ℓ (src i)) ρ θ) :
    worstCaseRisk klDiv ℓ src δ θ ≤ totalLoss (fun i θ ↦ expectedLoss ℓ (src i) θ) θ +
      avgIndivSharpness (fun i θ ↦ expectedLoss ℓ (src i) θ) ρ θ :=
  worstCaseRisk_repaired_of_domain src fun i ↦
    lemma_shift_perturb_kl_repaired hℓ (src i) hδ θ (hcov i)
/-- Repaired worst-case KL risk bound for nonnegative losses under per-domain coverage. -/
theorem theorem_worst_case_upper_kl_nonneg_repaired {S : ℕ} (hℓ : LossBounds M G ℓ)
    (src : Fin S → ProbabilityMeasure X) {δ ρ : ℝ} (hδ : 0 ≤ δ) (θ : E) (hnn : ∀ x : X, 0 ≤ ℓ θ x)
    (hcov : ∀ i : Fin S, klNonnegShiftBound M δ ≤ indivSharpness (expectedLoss ℓ (src i)) ρ θ) :
    worstCaseRisk klDiv ℓ src δ θ ≤ totalLoss (fun i θ ↦ expectedLoss ℓ (src i) θ) θ +
      avgIndivSharpness (fun i θ ↦ expectedLoss ℓ (src i) θ) ρ θ :=
  worstCaseRisk_repaired_of_domain src fun i ↦
    lemma_shift_perturb_kl_nonneg_repaired hℓ (src i) hδ θ hnn (hcov i)
/-- Repaired worst-case total-variation risk bound under per-domain sharpness coverage. -/
theorem theorem_worst_case_upper_tv_repaired {S : ℕ} (hℓ : LossBounds M G ℓ)
    (src : Fin S → ProbabilityMeasure X) {δ ρ : ℝ} (hδ : 0 ≤ δ) (θ : E)
    (hcov : ∀ i : Fin S, M * δ ≤ indivSharpness (expectedLoss ℓ (src i)) ρ θ) :
    worstCaseRisk etvDist ℓ src δ θ ≤ totalLoss (fun i θ ↦ expectedLoss ℓ (src i) θ) θ +
      avgIndivSharpness (fun i θ ↦ expectedLoss ℓ (src i) θ) ρ θ :=
  worstCaseRisk_repaired_of_domain src fun i ↦
    lemma_shift_perturb_tv_repaired hℓ (src i) hδ θ (hcov i)
/-- Repaired worst-case `1`-Wasserstein risk bound under per-domain sharpness coverage. -/
theorem theorem_worst_case_upper_w1_repaired [PseudoEMetricSpace X] [MeasurableEq X] {S : ℕ}
    {Lx : ℝ} (hℓ : LossBounds M G ℓ) (hLip : DataLipschitz Lx ℓ)
    (src : Fin S → ProbabilityMeasure X) {δ ρ : ℝ} (hδ : 0 ≤ δ) (θ : E)
    (hcov : ∀ i : Fin S, Lx * δ ≤ indivSharpness (expectedLoss ℓ (src i)) ρ θ) :
    worstCaseRisk (TauCeti.wassersteinEDist 1) ℓ src δ θ ≤
      totalLoss (fun i θ ↦ expectedLoss ℓ (src i) θ) θ +
        avgIndivSharpness (fun i θ ↦ expectedLoss ℓ (src i) θ) ρ θ :=
  worstCaseRisk_repaired_of_domain src fun i ↦
    lemma_shift_perturb_w1_repaired hℓ hLip (src i) hδ θ (hcov i)
/-- When `0 < G`, sharpness coverage of `klNonnegShiftBound M δ` forces `rhoKL M G δ ≤ ρ`. -/
theorem rhoKL_le_of_klNonnegShiftBound_le_indivSharpness (hℓ : LossBounds M G ℓ) (hG : 0 < G)
    (D₀ : ProbabilityMeasure X) {δ ρ : ℝ} (hρ : 0 ≤ ρ) (θ : E)
    (hcov : klNonnegShiftBound M δ ≤ indivSharpness (expectedLoss ℓ D₀) ρ θ) : rhoKL M G δ ≤ ρ := by
  have h1 := hcov.trans (indivSharpness_expectedLoss_le hℓ D₀ hρ θ)
  rw [klNonnegShiftBound_eq_mul_rhoKL hG.ne'] at h1; exact (mul_le_mul_iff_right₀ hG).mp h1

end WorstCaseBounds

section GlobalSharpnessFailure
/-- Uniform probability measure on `Bool` (`{true, false}` each with mass `1 / 2`). -/
def uniformBool : ProbabilityMeasure Bool :=
  ⟨Measure.uniformOfFinset Finset.univ, ⟨by
    rw [Measure.uniformOfFinset_apply]; simpa using ENNReal.div_self (by norm_num) (by norm_num)⟩⟩
/-- Singleton mass of `uniformBool` equals `2⁻¹`. -/
@[simp] theorem uniformBool_apply_singleton (b : Bool) :
    (uniformBool : Measure Bool) {b} = (2 : ℝ≥0∞)⁻¹ := by
  change Measure.uniformOfFinset Finset.univ {b} = (2 : ℝ≥0∞)⁻¹
  simp [Measure.uniformOfFinset_apply_singleton]
/-- Real-valued singleton mass of `uniformBool` equals `1 / 2`. -/
theorem uniformBool_real_singleton (b : Bool) :
    (uniformBool : Measure Bool).real {b} = 1 / 2 := by
  rw [measureReal_def, uniformBool_apply_singleton]; norm_num
/-- Integration against `uniformBool` averages the values at `true` and `false`. -/
theorem integral_uniformBool (f : Bool → ℝ) :
    ∫ x, f x ∂(uniformBool : Measure Bool) = (f true + f false) / 2 := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp only [uniformBool_real_singleton, smul_eq_mul]; ring
/-- Two-domain counterexample source collection `D₁ = D₂ = uniformBool`. -/
@[expose] def counterexampleSrc : Fin 2 → ProbabilityMeasure Bool := fun _ ↦ uniformBool
/-- Evaluation formula for `counterexampleSrc`. -/
@[simp] theorem counterexampleSrc_apply (i : Fin 2) : counterexampleSrc i = uniformBool := rfl
/-- Counterexample loss `ℓ(θ, x) = tanh θ * (if x then 1 else -1)` on `ℝ × Bool`. -/
@[expose] def counterexampleLoss (θ : ℝ) (x : Bool) : ℝ := Real.tanh θ * (if x then 1 else -1)
/-- Evaluation formula for `counterexampleLoss`. -/
@[simp] theorem counterexampleLoss_apply (θ : ℝ) (x : Bool) :
    counterexampleLoss θ x = Real.tanh θ * (if x then 1 else -1) := rfl
/-- Standard discrete metric on `Bool` (`dist true false = 1`), without a global instance. -/
@[expose, instance_reducible] def discreteBoolMetric : MetricSpace Bool :=
  MetricSpace.induced (fun b : Bool ↦ if b then (1 : ℝ) else 0)
    (fun a b h ↦ by cases a <;> cases b <;> simp_all) inferInstance
/-- `counterexampleLoss` satisfies `LossBounds 1 1` globally on `ℝ × Bool`. -/
theorem counterexampleLoss_lossBounds : LossBounds 1 1 counterexampleLoss where
  nonneg_bound := zero_le_one; nonneg_paramLip := zero_le_one
  measurable_loss _ := Measurable.of_discrete
  abs_le θ x := by cases x <;> simp [counterexampleLoss, (Real.abs_tanh_lt_one θ).le]
  param_lipschitz θ θ' x := by
    have hbd : ∀ t : ℝ, ‖deriv Real.tanh t‖₊ ≤ (1 : ℝ≥0) := fun t ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.deriv_tanh, ← Real.one_sub_tanh_sq t,
        Real.norm_eq_abs, abs_of_nonneg (by rw [Real.one_sub_tanh_sq]; positivity)]
      exact sub_le_self _ (sq_nonneg _)
    have hl := (lipschitzWith_of_nnNorm_deriv_le
      (fun t ↦ (Real.hasDerivAt_tanh t).differentiableAt) hbd).dist_le_mul θ θ'
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at hl
    cases x <;> simpa [counterexampleLoss, ← mul_sub, Real.norm_eq_abs, neg_add_eq_sub,
      abs_sub_comm] using hl
/-- Individual sharpness of any constant function vanishes for all `ρ` and `θ`. -/
theorem indivSharpness_const {E : Type*} [SeminormedAddCommGroup E] (c ρ : ℝ) (θ : E) :
    indivSharpness (fun _ : E ↦ c) ρ θ = 0 := by
  rw [indivSharpness_apply]
  have hsub : {r : ℝ | ∃ ε : E, ‖ε‖ ≤ ρ ∧ r = c - c} ⊆ {0} := fun r ⟨_, _, h⟩ ↦ by
    simpa [sub_self] using h
  rcases Set.subset_singleton_iff_eq.mp hsub with h | h <;>
    simp only [h, Real.sSup_empty, csSup_singleton]
/-- `counterexampleLoss` is `2`-Lipschitz in `x` under `discreteBoolMetric`. -/
theorem counterexampleLoss_dataLipschitz :
    @DataLipschitz ℝ Bool discreteBoolMetric.toPseudoMetricSpace.toPseudoEMetricSpace 2
      counterexampleLoss := by
  let _ : MetricSpace Bool := discreteBoolMetric
  rw [dataLipschitz_iff_dist_le]; refine ⟨by norm_num, fun θ x x' ↦ ?_⟩
  have hbd : |2 * Real.tanh θ| ≤ 2 := by
    rw [abs_mul, Nat.abs_ofNat]; linarith [(Real.abs_tanh_lt_one θ).le]
  have h1 : dist true false = 1 := by change dist (1 : ℝ) 0 = 1; norm_num
  cases x <;> cases x'
  · simp
  · rw [dist_comm, h1, mul_one]
    simpa [counterexampleLoss, ← two_mul, neg_sub_left, abs_neg] using hbd
  · rw [h1, mul_one]; simpa [counterexampleLoss, ← two_mul] using hbd
  · simp
/-- Expected loss of `counterexampleLoss` under `uniformBool` vanishes for every `θ : ℝ`. -/
theorem expectedLoss_counterexampleLoss_uniformBool (θ : ℝ) :
    expectedLoss counterexampleLoss uniformBool θ = 0 := by
  rw [expectedLoss_apply, integral_uniformBool]; simp [counterexampleLoss]
/-- Total source loss of `counterexampleSrc` and `counterexampleLoss` vanishes identically. -/
theorem totalLoss_counterexample (θ : ℝ) :
    totalLoss (fun i θ' ↦ expectedLoss counterexampleLoss (counterexampleSrc i) θ') θ = 0 := by
  simp only [totalLoss_apply, Fin.sum_univ_two, counterexampleSrc_apply,
    expectedLoss_counterexampleLoss_uniformBool, add_zero, mul_zero]
/-- Global sharpness of `counterexampleSrc` and `counterexampleLoss` vanishes identically. -/
theorem globalSharpness_counterexample (ρ θ : ℝ) :
    globalSharpness (fun i θ' ↦ expectedLoss counterexampleLoss (counterexampleSrc i) θ') ρ θ =
      0 := by
  rw [globalSharpness_apply, show totalLoss (fun i θ' ↦ expectedLoss counterexampleLoss
    (counterexampleSrc i) θ') = fun _ ↦ 0 from funext totalLoss_counterexample,
    indivSharpness_const]
/-- Expected loss of `counterexampleLoss` under `dirac true` equals `Real.tanh θ`. -/
theorem expectedLoss_counterexampleLoss_dirac_true (θ : ℝ) :
    expectedLoss counterexampleLoss (Measure.dirac true).toProbabilityMeasure θ = Real.tanh θ := by
  rw [expectedLoss_apply, Measure.coe_toProbabilityMeasure, integral_dirac]
  simp [counterexampleLoss]
/-- Relative entropy from `dirac true` to `uniformBool` is `ENNReal.ofReal (Real.log 2)`. -/
theorem klDiv_dirac_true_uniformBool :
    klDiv (Measure.dirac true) (uniformBool : Measure Bool) = ENNReal.ofReal (Real.log 2) := by
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton (fun x ↦ by simp), Fintype.sum_bool]
  simp only [Measure.real, Measure.dirac_apply' _ (measurableSet_singleton _),
    uniformBool_apply_singleton, measure_univ, ENNReal.toReal_one, add_sub_cancel_right]; norm_num
private lemma worstCaseRisk_counterexample_ge {D : ProbabilityMeasure Bool} {δ θ c : ℝ}
    (hmem : D ∈ uncertaintyBall klDiv uniformBool δ)
    (hval : c ≤ expectedLoss counterexampleLoss D θ) :
    c ≤ worstCaseRisk klDiv counterexampleLoss counterexampleSrc δ θ := by
  have hdom : c ≤ domainWorstRisk klDiv counterexampleLoss uniformBool δ θ := by
    rw [domainWorstRisk_apply]
    exact hval.trans (le_csSup
      (counterexampleLoss_lossBounds.bddAbove_domainWorstRiskSet _ _ _ _) ⟨D, hmem, rfl⟩)
  rw [worstCaseRisk_apply, Fin.sum_univ_two]
  calc c = (2 : ℝ)⁻¹ * (c + c) := by ring
    _ ≤ (2 : ℝ)⁻¹ * (domainWorstRisk klDiv counterexampleLoss (counterexampleSrc 0) δ θ +
        domainWorstRisk klDiv counterexampleLoss (counterexampleSrc 1) δ θ) := by
      gcongr <;> simpa only [counterexampleSrc_apply] using hdom
/-- At `δ = Real.log 2`, worst-case KL risk of `counterexampleLoss` is at least `Real.tanh θ`,
strictly exceeding `totalLoss + globalSharpness = 0` for `θ > 0`. -/
theorem worstCaseRisk_counterexample_at_log_two {θ ρ : ℝ} (hθ : 0 < θ) :
    Real.tanh θ ≤ worstCaseRisk klDiv counterexampleLoss counterexampleSrc (Real.log 2) θ ∧
    totalLoss (fun i θ' ↦ expectedLoss counterexampleLoss (counterexampleSrc i) θ') θ +
      globalSharpness (fun i θ' ↦ expectedLoss counterexampleLoss (counterexampleSrc i) θ') ρ θ <
      worstCaseRisk klDiv counterexampleLoss counterexampleSrc (Real.log 2) θ := by
  have hmem : (Measure.dirac true).toProbabilityMeasure ∈
      uncertaintyBall klDiv uniformBool (Real.log 2) := by
    rw [mem_uncertaintyBall_iff, Measure.coe_toProbabilityMeasure, klDiv_dirac_true_uniformBool]
  have hwc := worstCaseRisk_counterexample_ge hmem (expectedLoss_counterexampleLoss_dirac_true θ).ge
  have htanh : 0 < Real.tanh θ := by simpa [Real.tanh_zero] using Real.tanh_lt_tanh_iff.mpr hθ
  refine ⟨hwc, ?_⟩
  rw [totalLoss_counterexample, globalSharpness_counterexample, add_zero]; exact htanh.trans_le hwc
/-- For every `δ > 0`, `ρ : ℝ`, and `θ > 0`, the worst-case KL risk of `counterexampleLoss`
strictly exceeds `totalLoss + globalSharpness = 0`. -/
theorem worstCaseRisk_counterexample_pos {δ ρ θ : ℝ} (hδ : 0 < δ) (hθ : 0 < θ) :
    totalLoss (fun i θ' ↦ expectedLoss counterexampleLoss (counterexampleSrc i) θ') θ +
        globalSharpness (fun i θ' ↦ expectedLoss counterexampleLoss (counterexampleSrc i) θ')
          ρ θ < worstCaseRisk klDiv counterexampleLoss counterexampleSrc δ θ := by
  let t := min 1 (δ / 2); have ht : 0 < t := lt_min zero_lt_one (half_pos hδ)
  let a : ℝ≥0 := ⟨1 - t, sub_nonneg.mpr (min_le_left _ _)⟩; let b : ℝ≥0 := ⟨t, ht.le⟩
  have hab : a + b = 1 := by ext; change (1 - t) + t = 1; ring
  let μ := a • (uniformBool : Measure Bool) + b • Measure.dirac true
  let D : ProbabilityMeasure Bool := ⟨μ, ⟨by
    rw [add_apply, smul_apply, smul_apply, ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul,
      smul_eq_mul, measure_univ, measure_univ, mul_one, mul_one, ← ENNReal.coe_add, hab,
      ENNReal.coe_one]⟩⟩
  have hkl : klDiv (D : Measure Bool) (uniformBool : Measure Bool) ≤ ENNReal.ofReal δ := by
    have hc := TauCeti.klDiv_smul_add_smul_le (μ := (uniformBool : Measure Bool))
      (ν := Measure.dirac true) (ρ := (uniformBool : Measure Bool)) hab
    change klDiv μ (uniformBool : Measure Bool) ≤ _ at hc
    rw [klDiv_self, mul_zero, zero_add, klDiv_dirac_true_uniformBool,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul b.coe_nonneg] at hc
    have hlog : Real.log 2 ≤ 1 :=
      (Real.log_le_sub_one_of_pos (by norm_num)).trans_eq (by norm_num)
    have hmul : (b : ℝ) * Real.log 2 ≤ δ := by
      have : (b : ℝ) * Real.log 2 ≤ (δ / 2) * 1 :=
        mul_le_mul (min_le_right 1 _) hlog (Real.log_nonneg one_le_two) (half_pos hδ).le
      linarith
    exact hc.trans (ENNReal.ofReal_le_ofReal hmul)
  have hloss : expectedLoss counterexampleLoss D θ = t * Real.tanh θ := by
    rw [expectedLoss_apply]; change ∫ x, counterexampleLoss θ x ∂μ = _
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_smul_nnreal_measure, integral_smul_nnreal_measure, ← expectedLoss_apply,
      expectedLoss_counterexampleLoss_uniformBool, integral_dirac, NNReal.smul_def,
      NNReal.smul_def, smul_eq_mul, smul_eq_mul, mul_zero, zero_add]
    simp only [counterexampleLoss_apply, ↓reduceIte, mul_one]; rfl
  have hwc := worstCaseRisk_counterexample_ge (mem_uncertaintyBall_iff.mpr hkl) hloss.ge
  have htanh : 0 < Real.tanh θ := by simpa [Real.tanh_zero] using Real.tanh_lt_tanh_iff.mpr hθ
  rw [totalLoss_counterexample, globalSharpness_counterexample, add_zero]
  exact (mul_pos ht htanh).trans_le hwc
/-- Global sharpness fails to control worst-case KL risk uniformly: for any `δ > 0` and `ρ : ℝ`,
there exist two source distributions on `Bool`, a `LossBounds 1 1` loss, and `θ : ℝ` with
`worstCaseRisk > totalLoss + globalSharpness`. -/
theorem theorem_worst_case_global_fails {δ : ℝ} (hδ : 0 < δ) (ρ : ℝ) :
    ∃ (src : Fin 2 → ProbabilityMeasure Bool) (ℓ : ℝ → Bool → ℝ) (θ : ℝ),
      LossBounds 1 1 ℓ ∧ totalLoss (fun i θ' ↦ expectedLoss ℓ (src i) θ') θ +
          globalSharpness (fun i θ' ↦ expectedLoss ℓ (src i) θ') ρ θ <
        worstCaseRisk klDiv ℓ src δ θ :=
  ⟨counterexampleSrc, counterexampleLoss, 1, counterexampleLoss_lossBounds,
    worstCaseRisk_counterexample_pos hδ zero_lt_one⟩
/-- Nonnegative bounded Lipschitz loss `(1 + tanh θ * (if x then 1 else -1)) / 2` on `ℝ × Bool`. -/
def nonnegTanhLoss (θ : ℝ) (x : Bool) : ℝ := (1 + Real.tanh θ * (if x then 1 else -1)) / 2
/-- Defining equation for `nonnegTanhLoss`. -/
theorem nonnegTanhLoss_def :
    nonnegTanhLoss = fun θ x ↦ (1 + Real.tanh θ * (if x then 1 else -1)) / 2 := by rfl
/-- Evaluation formula for `nonnegTanhLoss`. -/
@[simp] theorem nonnegTanhLoss_apply (θ : ℝ) (x : Bool) :
    nonnegTanhLoss θ x = (1 + Real.tanh θ * (if x then 1 else -1)) / 2 := by rfl
/-- Pointwise bounds `0 ≤ nonnegTanhLoss θ x ≤ 1`. -/
theorem nonnegTanhLoss_bounds (θ : ℝ) (x : Bool) :
    0 ≤ nonnegTanhLoss θ x ∧ nonnegTanhLoss θ x ≤ 1 := by
  have ht := abs_le.mp (Real.abs_tanh_lt_one θ).le
  cases x <;> simp only [nonnegTanhLoss_apply, ↓reduceIte, Bool.false_eq_true, mul_one,
    mul_neg] <;> constructor <;> linarith
/-- `nonnegTanhLoss` satisfies `LossBounds 1 1` globally on `ℝ × Bool`. -/
theorem nonnegTanhLoss_lossBounds : LossBounds 1 1 nonnegTanhLoss where
  nonneg_bound := zero_le_one; nonneg_paramLip := zero_le_one
  measurable_loss _ := Measurable.of_discrete
  abs_le θ x := by
    rw [abs_of_nonneg (nonnegTanhLoss_bounds θ x).1]; exact (nonnegTanhLoss_bounds θ x).2
  param_lipschitz θ θ' x := by
    have h := counterexampleLoss_lossBounds.param_lipschitz θ θ' x
    rw [show nonnegTanhLoss θ x - nonnegTanhLoss θ' x =
        (counterexampleLoss θ x - counterexampleLoss θ' x) / 2 by simp [nonnegTanhLoss_apply]; ring,
      abs_div, Nat.abs_ofNat]
    linarith [norm_nonneg (θ - θ')]
/-- `nonnegTanhLoss` is `1`-Lipschitz in `x` under `discreteBoolMetric`. -/
theorem nonnegTanhLoss_dataLipschitz :
    @DataLipschitz ℝ Bool discreteBoolMetric.toPseudoMetricSpace.toPseudoEMetricSpace 1
      nonnegTanhLoss := by
  let _ : MetricSpace Bool := discreteBoolMetric
  rw [dataLipschitz_iff_dist_le]; refine ⟨zero_le_one, fun θ x x' ↦ ?_⟩
  have h1 : dist true false = 1 := by change dist (1 : ℝ) 0 = 1; norm_num
  have ht : |Real.tanh θ| ≤ 1 := (Real.abs_tanh_lt_one θ).le
  cases x <;> cases x'
  · simp
  · rw [dist_comm, h1, mul_one]; simp only [nonnegTanhLoss_apply, ↓reduceIte, Bool.false_eq_true]
    rwa [show (1 + Real.tanh θ * -1) / 2 - (1 + Real.tanh θ * 1) / 2 = -Real.tanh θ by ring,
      abs_neg]
  · rw [h1, mul_one]; simp only [nonnegTanhLoss_apply, ↓reduceIte, Bool.false_eq_true]
    rwa [show (1 + Real.tanh θ * 1) / 2 - (1 + Real.tanh θ * -1) / 2 = Real.tanh θ by ring]
  · simp
private def bernoulliBool (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ProbabilityMeasure Bool :=
  let a : ℝ≥0 := ⟨p, hp0⟩; let b : ℝ≥0 := ⟨1 - p, sub_nonneg.mpr hp1⟩
  ⟨a • Measure.dirac true + b • Measure.dirac false, ⟨by
    have hab : a + b = 1 := by ext; change p + (1 - p) = 1; ring
    rw [add_apply, smul_apply, smul_apply, ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul,
      smul_eq_mul, measure_univ, measure_univ, mul_one, mul_one, ← ENNReal.coe_add, hab,
      ENNReal.coe_one]⟩⟩
private lemma bernoulliBool_real_singleton (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Bool) :
    (bernoulliBool p hp0 hp1 : Measure Bool).real {x} = if x then p else 1 - p := by
  let a : ℝ≥0 := ⟨p, hp0⟩; let b : ℝ≥0 := ⟨1 - p, sub_nonneg.mpr hp1⟩
  change (a • Measure.dirac true + b • Measure.dirac false).real {x} = _
  rw [measureReal_add_apply, measureReal_nnreal_smul_apply, measureReal_nnreal_smul_apply]
  cases x <;> simp [a, b, Measure.real, Measure.dirac_apply' _ (measurableSet_singleton _)] <;> rfl
private lemma expectedLoss_bernoulliBool (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (θ : ℝ) :
    expectedLoss nonnegTanhLoss (bernoulliBool p hp0 hp1) θ =
      1 / 2 + (p - 1 / 2) * Real.tanh θ := by
  rw [expectedLoss_apply, integral_fintype Integrable.of_finite, Fintype.sum_bool,
    bernoulliBool_real_singleton, bernoulliBool_real_singleton]
  simp only [↓reduceIte, Bool.false_eq_true, smul_eq_mul, nonnegTanhLoss_apply, mul_one, mul_neg]
  ring
private lemma tvDist_bernoulliBool (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) : tvDist (bernoulliBool p hp0 hp1 : Measure Bool)
      (bernoulliBool q hq0 hq1 : Measure Bool) = 2 * |p - q| := by
  rw [MeasureTheory.tvDist_eq_tsum_abs_singleton, tsum_fintype, Fintype.sum_bool]
  simp only [bernoulliBool_real_singleton, ↓reduceIte, Bool.false_eq_true,
    show 1 - p - (1 - q) = -(p - q) by ring, abs_neg]; ring
private lemma tanh_mul_exp_two_add_one (x : ℝ) :
    Real.tanh x * (Real.exp (2 * x) + 1) = Real.exp (2 * x) - 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
    show (2 : ℝ) * x = x + x by ring, Real.exp_add]
  have hpos : (Real.exp x + Real.exp (-x)) / 2 ≠ 0 := by positivity
  have hprod : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [div_mul_eq_mul_div, div_eq_iff hpos]; linear_combination -Real.exp x * hprod
/-- Non-degenerate two-domain simultaneous witness (`src 0 ≠ src 1`) with a nonnegative
`LossBounds 1 1` loss satisfying per-domain sharpness coverage (so `worstCaseRisk ≤ totalLoss +
avgIndivSharpness`) while `totalLoss + globalSharpness < worstCaseRisk`. -/
theorem exists_worstCase_both_parts_tv :
    ∃ (src : Fin 2 → ProbabilityMeasure Bool) (ℓ : ℝ → Bool → ℝ) (θ ρ δ : ℝ),
      src 0 ≠ src 1 ∧ (∀ θ' x, 0 ≤ ℓ θ' x) ∧ LossBounds 1 1 ℓ ∧ 0 < ρ ∧ 0 < δ ∧
      (∀ i : Fin 2, 1 * δ ≤ indivSharpness (expectedLoss ℓ (src i)) ρ θ) ∧
      worstCaseRisk etvDist ℓ src δ θ ≤
        totalLoss (fun i θ' ↦ expectedLoss ℓ (src i) θ') θ +
          avgIndivSharpness (fun i θ' ↦ expectedLoss ℓ (src i) θ') ρ θ ∧
      totalLoss (fun i θ' ↦ expectedLoss ℓ (src i) θ') θ +
        globalSharpness (fun i θ' ↦ expectedLoss ℓ (src i) θ') ρ θ <
          worstCaseRisk etvDist ℓ src δ θ := by
  let D₀ := bernoulliBool (3 / 4) (by norm_num) (by norm_num)
  let D₁ := bernoulliBool (1 / 4) (by norm_num) (by norm_num)
  let src : Fin 2 → ProbabilityMeasure Bool := fun i ↦ if i = 0 then D₀ else D₁
  have hne : src 0 ≠ src 1 := fun h ↦ by
    have hr := congrArg (fun μ : ProbabilityMeasure Bool ↦ (μ : Measure Bool).real {true}) h
    change (D₀ : Measure Bool).real {true} = (D₁ : Measure Bool).real {true} at hr
    simp only [D₀, D₁, bernoulliBool_real_singleton, ↓reduceIte] at hr; norm_num at hr
  have he1_lo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he13 : (2 / 3 : ℝ) ≤ Real.exp (-1 / 3) := by linarith [Real.add_one_le_exp (-1 / 3 : ℝ)]
  have he13_inv : Real.exp (1 / 3) * Real.exp (-1 / 3) = 1 := by rw [← Real.exp_add]; norm_num
  have he13_hi : Real.exp (1 / 3) ≤ 3 / 2 := by nlinarith [Real.exp_pos (1 / 3 : ℝ)]
  have he1_hi : Real.exp 1 ≤ 27 / 8 := by
    rw [show (1 : ℝ) = (3 : ℕ) * (1 / 3 : ℝ) by norm_num, Real.exp_nat_mul]
    nlinarith [Real.exp_pos (1 / 3 : ℝ), sq_nonneg (Real.exp (1 / 3))]
  have he3_lo : (8 : ℝ) ≤ Real.exp 3 := by
    rw [show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    nlinarith [sq_nonneg (Real.exp 1 - 2)]
  have ht12_eq := tanh_mul_exp_two_add_one (1 / 2); norm_num at ht12_eq
  have ht32_eq := tanh_mul_exp_two_add_one (3 / 2); norm_num at ht32_eq
  have ht12_lo : (1 / 3 : ℝ) ≤ Real.tanh (1 / 2) := by nlinarith [Real.exp_pos (1 : ℝ)]
  have ht12_hi : Real.tanh (1 / 2) ≤ 19 / 35 := by nlinarith [Real.exp_pos (1 : ℝ)]
  have ht32_lo : (7 / 9 : ℝ) ≤ Real.tanh (3 / 2) := by nlinarith [Real.exp_pos (3 : ℝ)]
  have hbdd (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :=
    bddAbove_sharpnessSet_of_forall (f := expectedLoss nonnegTanhLoss (bernoulliBool p hp0 hp1))
      (ρ := 1) (B := 1) (1 / 2) fun ε _ ↦ by
        simp only [expectedLoss_bernoulliBool]; nlinarith [
          abs_le.mp (Real.abs_tanh_lt_one (1 / 2 + ε)).le,
          abs_le.mp (Real.abs_tanh_lt_one (1 / 2)).le]
  have hcov : ∀ i : Fin 2, (1 : ℝ) * (1 / 20) ≤
      indivSharpness (expectedLoss nonnegTanhLoss (src i)) 1 (1 / 2) := fun i ↦ by
    fin_cases i
    · change (1 : ℝ) * (1 / 20) ≤ indivSharpness (expectedLoss nonnegTanhLoss D₀) 1 (1 / 2)
      have hs := sub_le_indivSharpness (hbdd (3 / 4) (by norm_num) (by norm_num)) (ε := 1)
        (by norm_num)
      rw [expectedLoss_bernoulliBool, expectedLoss_bernoulliBool,
        show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at hs; linarith
    · change (1 : ℝ) * (1 / 20) ≤ indivSharpness (expectedLoss nonnegTanhLoss D₁) 1 (1 / 2)
      have hs := sub_le_indivSharpness (hbdd (1 / 4) (by norm_num) (by norm_num)) (ε := -1)
        (by norm_num)
      rw [expectedLoss_bernoulliBool, expectedLoss_bernoulliBool,
        show (1 / 2 : ℝ) + -1 = -(1 / 2) by norm_num, Real.tanh_neg] at hs; linarith
  have htot : totalLoss (fun i θ' ↦ expectedLoss nonnegTanhLoss (src i) θ') =
      fun _ ↦ (1 / 2 : ℝ) := by
    ext θ'; rw [totalLoss_apply, Fin.sum_univ_two]
    change (2 : ℝ)⁻¹ * (expectedLoss nonnegTanhLoss D₀ θ' + expectedLoss nonnegTanhLoss D₁ θ') = _
    simp only [D₀, D₁, expectedLoss_bernoulliBool]; ring
  let D' := bernoulliBool (31 / 40) (by norm_num) (by norm_num)
  have hmem0 : D' ∈ uncertaintyBall etvDist (src 0) (1 / 20) := by
    rw [mem_uncertaintyBall_iff, ← ofReal_tvDist]; apply ENNReal.ofReal_le_ofReal
    change tvDist (D' : Measure Bool) (D₀ : Measure Bool) ≤ 1 / 20
    simp only [D', D₀, tvDist_bernoulliBool]; norm_num
  have hdom0 : 1 / 2 + (11 / 40) * Real.tanh (1 / 2) ≤
      domainWorstRisk etvDist nonnegTanhLoss (src 0) (1 / 20) (1 / 2) := by
    rw [domainWorstRisk_apply]
    exact (by simp only [D', expectedLoss_bernoulliBool]; norm_num : _ =
      expectedLoss nonnegTanhLoss D' (1 / 2)).le.trans
      (le_csSup (nonnegTanhLoss_lossBounds.bddAbove_domainWorstRiskSet _ _ _ _) ⟨D', hmem0, rfl⟩)
  have hdom1 : 1 / 2 - (1 / 4) * Real.tanh (1 / 2) ≤
      domainWorstRisk etvDist nonnegTanhLoss (src 1) (1 / 20) (1 / 2) := by
    rw [domainWorstRisk_apply]
    exact (by change _ = expectedLoss nonnegTanhLoss D₁ (1 / 2); simp only [D₁,
      expectedLoss_bernoulliBool]; ring : _ = expectedLoss nonnegTanhLoss (src 1) (1 / 2)).le.trans
      (le_csSup (nonnegTanhLoss_lossBounds.bddAbove_domainWorstRiskSet _ _ _ _)
        ⟨src 1, self_mem_uncertaintyBall _ _ (etvDist_self _), rfl⟩)
  refine ⟨src, nonnegTanhLoss, 1 / 2, 1, 1 / 20, hne,
    fun θ' x ↦ (nonnegTanhLoss_bounds θ' x).1, nonnegTanhLoss_lossBounds, zero_lt_one,
    by norm_num, hcov, theorem_worst_case_upper_tv_repaired nonnegTanhLoss_lossBounds src
      (by norm_num) (1 / 2) hcov, ?_⟩
  rw [globalSharpness_apply, htot, indivSharpness_const, worstCaseRisk_apply, Fin.sum_univ_two]
  linarith

end GlobalSharpnessFailure
end Papers.arxiv_2503_23430
