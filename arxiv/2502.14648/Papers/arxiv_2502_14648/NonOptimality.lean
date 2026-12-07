module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Medyakov, Gleb Molodtsov, Savelii
   Chezhegov, Alexey Rebrikov, Aleksandr Beznosikov, "Variance Reduction Methods Do Not Need to
   Compute Full Gradients: Improved Efficiency through Shuffling", arXiv:2502.14648 (v2),
   https://arxiv.org/abs/2502.14648. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.AverageSmoothSpider
public import Papers.arxiv_2502_14648.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Effective Smoothness, SPIDER Transcript Bridge, and Non-Optimality

Formalization of the effective componentwise and average smoothness constants, their comparison
inequality chain, the embedding of epoch-wise mini-batch SPIDER into the canonical Krylov/span
first-order component-gradient oracle model, and the non-optimality theorem refuting any
$\Omega(n^p L \Delta / \varepsilon^2)$ first-order oracle lower bound with $p > 1/2$ for
finite-sum optimization under uniform componentwise $L$-smoothness (`arXiv:2502.14648v2`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2502_14648.effectiveSmoothConst`,
  `Papers.arxiv_2502_14648.effectiveMaxSmoothConst`,
  `Papers.arxiv_2502_14648.effectiveWeightedAvgSmoothConst`,
  `Papers.arxiv_2502_14648.effectiveUniformAvgSmoothConst`:
  attained infimal Lipschitz gradient constants for individual components, worst-case component
  families, weighted mean-squared smoothness, and uniform mean-squared smoothness, together with
  attainment (`hasLipschitzGrad_effectiveSmoothConst`, `hasLipschitzGrad_effectiveMaxSmoothConst`,
  `isWeightedAverageSmooth_effectiveWeightedAvgSmoothConst`,
  `isUniformAverageSmooth_effectiveUniformAvgSmoothConst`) and irreducibility
  (`not_hasLipschitzGrad_of_lt_effectiveSmoothConst`,
  `not_forall_hasLipschitzGrad_of_lt_effectiveMaxSmoothConst`,
  `not_isWeightedAverageSmooth_of_lt_effective`,
  `not_isUniformAverageSmooth_of_lt_effective`).
* `Papers.arxiv_2502_14648.lemma_ineq_L`,
  `Papers.arxiv_2502_14648.lemma_ineq_L_uniform`,
  `Papers.arxiv_2502_14648.exists_effectiveUniformAvgSmoothConst_lt`:
  weighted and uniform RMS smoothness comparison chains $\hat{L} \le L_{\mathrm{eff}} \le L$ and
  strict $O(1/\sqrt{n})$ separation witness.
* `Papers.arxiv_2502_14648.spiderQueries_validFirstOrderQueries`,
  `Papers.arxiv_2502_14648.spiderOutput_exists_isFirstOrderTranscriptFrom`,
  `Papers.arxiv_2502_14648.spider_firstOrder_upper_bound_of_averageSmooth`,
  `Papers.arxiv_2502_14648.spider_firstOrder_upper_bound`:
  realization of every SPIDER trajectory and output iterate as an `IsFirstOrderTranscriptFrom`
  transcript and resulting $9 n + 20 \sqrt{n} \hat{L} \Delta / \varepsilon^2$ oracle upper bound.
* `Papers.arxiv_2502_14648.exists_threshold_rpow_gt`,
  `Papers.arxiv_2502_14648.thm_non_optimality_subpass`,
  `Papers.arxiv_2502_14648.thm_non_optimality_subpass_randomized`,
  `Papers.arxiv_2502_14648.thm_non_optimality_asymptotic`,
  `Papers.arxiv_2502_14648.thm_non_optimality_asymptotic_randomized`,
  `Papers.arxiv_2502_14648.thm_non_optimality_subpass_eventually`,
  `Papers.arxiv_2502_14648.thm_non_optimality_asymptotic_eventually`:
  impossibility of $\Omega(n^p L \Delta / \varepsilon^2)$ first-order component-gradient oracle
  lower bounds for any $p > 1/2$ in both fixed-$n$ subpass and small-$\varepsilon$ regimes.

## Source correspondence

From `aistats2026.tex`:
* Section `\ref{sec:lower_bound_main}`, Theorem `\ref{thm: quest}`:
  `thm_non_optimality_subpass`, `thm_non_optimality_subpass_randomized`,
  `thm_non_optimality_asymptotic`, `thm_non_optimality_asymptotic_randomized`,
  `thm_non_optimality_subpass_eventually`, `thm_non_optimality_asymptotic_eventually`.
* Appendix Section `\ref{sec:lower_bound}`, Assumptions `\ref{asm: each}` and
  `\ref{asm: average}`: `effectiveSmoothConst`, `effectiveMaxSmoothConst`,
  `effectiveWeightedAvgSmoothConst`, `effectiveUniformAvgSmoothConst`,
  `hasLipschitzGrad_effectiveSmoothConst`,
  `isWeightedAverageSmooth_effectiveWeightedAvgSmoothConst`,
  `isUniformAverageSmooth_effectiveUniformAvgSmoothConst`.
* Appendix Section `\ref{sec:lower_bound}`, Lemma `\ref{lem: ineq-L}`:
  `lemma_ineq_L`, `lemma_ineq_L_uniform`, `exists_effectiveUniformAvgSmoothConst_lt`.
* Appendix Section `\ref{sec:lower_bound}`, Proof of Theorem `\ref{thm: quest}`:
  `spiderQueries_validFirstOrderQueries`, `spiderOutput_exists_isFirstOrderTranscriptFrom`,
  `spider_firstOrder_upper_bound_of_averageSmooth`, `spider_firstOrder_upper_bound`,
  `exists_threshold_rpow_gt`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2502_14648

/-! ### Effective componentwise and average smoothness constants -/

section NormedEffectiveSmoothness

variable {H : Type*} [NormedAddCommGroup H]

/-- Effective (infimal) global Lipschitz constant of a gradient map `g : H → H`. -/
def effectiveSmoothConst (g : H → H) : ℝ :=
  sInf {L : ℝ | 0 ≤ L ∧ ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖}

/-- Defining formula for `effectiveSmoothConst`. -/
theorem effectiveSmoothConst_def (g : H → H) :
    effectiveSmoothConst g =
      sInf {L : ℝ | 0 ≤ L ∧ ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖} := by rfl

/-- Nonnegativity of `effectiveSmoothConst g`. -/
theorem effectiveSmoothConst_nonneg (g : H → H) : 0 ≤ effectiveSmoothConst g :=
  Real.sInf_nonneg fun _ h ↦ h.1

/-- `effectiveSmoothConst g` is bounded above by any nonnegative Lipschitz constant of `g`. -/
theorem effectiveSmoothConst_le_of_lipschitz {g : H → H} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) :
    effectiveSmoothConst g ≤ L :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hL, hlip⟩

private lemma norm_sub_le_effectiveSmoothConst_mul {g : H → H} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) (x y : H) :
    ‖g x - g y‖ ≤ effectiveSmoothConst g * ‖x - y‖ := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · have hpos : 0 < ‖x - y‖ := norm_sub_pos_iff.2 hxy
    have hle : ‖g x - g y‖ / ‖x - y‖ ≤ effectiveSmoothConst g :=
      le_csInf ⟨L, hL, hlip⟩ fun M hM ↦ (div_le_iff₀ hpos).2 (hM.2 x y)
    exact (div_le_iff₀ hpos).1 hle

/-- Effective worst-case componentwise smoothness constant `max_i L_i` across `Fin n`
(`0 < n`). -/
def effectiveMaxSmoothConst {n : ℕ} (hn : 0 < n) (g : Fin n → H → H) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ effectiveSmoothConst (g i))

/-- Defining formula for `effectiveMaxSmoothConst`. -/
theorem effectiveMaxSmoothConst_def {n : ℕ} (hn : 0 < n) (g : Fin n → H → H) :
    effectiveMaxSmoothConst hn g =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ effectiveSmoothConst (g i)) := by rfl

/-- Each component's effective smoothness constant is at most `effectiveMaxSmoothConst hn g`. -/
theorem effectiveSmoothConst_le_effectiveMaxSmoothConst {n : ℕ} (hn : 0 < n)
    (g : Fin n → H → H) (i : Fin n) :
    effectiveSmoothConst (g i) ≤ effectiveMaxSmoothConst hn g :=
  Finset.le_sup' (fun j ↦ effectiveSmoothConst (g j)) (Finset.mem_univ i)

/-- Nonnegativity of `effectiveMaxSmoothConst hn g`. -/
theorem effectiveMaxSmoothConst_nonneg {n : ℕ} (hn : 0 < n) (g : Fin n → H → H) :
    0 ≤ effectiveMaxSmoothConst hn g :=
  (effectiveSmoothConst_nonneg (g ⟨0, hn⟩)).trans
    (effectiveSmoothConst_le_effectiveMaxSmoothConst hn g ⟨0, hn⟩)

/-- Least-upper-bound property of `effectiveMaxSmoothConst hn g`. -/
theorem effectiveMaxSmoothConst_le {n : ℕ} (hn : 0 < n) {g : Fin n → H → H} {L : ℝ}
    (hL : ∀ i : Fin n, effectiveSmoothConst (g i) ≤ L) :
    effectiveMaxSmoothConst hn g ≤ L :=
  Finset.sup'_le _ _ fun i _ ↦ hL i

/-- Effective (infimal) weighted mean-squared smoothness constant of `g : Fin n → H → H` with
respect to weights `w : Fin n → ℝ`. -/
def effectiveWeightedAvgSmoothConst {n : ℕ} (w : Fin n → ℝ) (g : Fin n → H → H) : ℝ :=
  sInf {Lhat : ℝ | 0 ≤ Lhat ∧
    ∀ x y : H, ∑ i : Fin n, w i * ‖g i x - g i y‖ ^ 2 ≤ Lhat ^ 2 * ‖x - y‖ ^ 2}

/-- Defining formula for `effectiveWeightedAvgSmoothConst`. -/
theorem effectiveWeightedAvgSmoothConst_def {n : ℕ} (w : Fin n → ℝ) (g : Fin n → H → H) :
    effectiveWeightedAvgSmoothConst w g =
      sInf {Lhat : ℝ | 0 ≤ Lhat ∧
        ∀ x y : H, ∑ i : Fin n, w i * ‖g i x - g i y‖ ^ 2 ≤ Lhat ^ 2 * ‖x - y‖ ^ 2} := by rfl

/-- Nonnegativity of `effectiveWeightedAvgSmoothConst w g`. -/
theorem effectiveWeightedAvgSmoothConst_nonneg {n : ℕ} (w : Fin n → ℝ) (g : Fin n → H → H) :
    0 ≤ effectiveWeightedAvgSmoothConst w g :=
  Real.sInf_nonneg fun _ h ↦ h.1

/-- Effective (infimal) uniform mean-squared smoothness constant of `g : Fin n → H → H`. -/
def effectiveUniformAvgSmoothConst {n : ℕ} (g : Fin n → H → H) : ℝ :=
  effectiveWeightedAvgSmoothConst (fun _ : Fin n ↦ (n : ℝ)⁻¹) g

/-- Defining formula for `effectiveUniformAvgSmoothConst`. -/
theorem effectiveUniformAvgSmoothConst_def {n : ℕ} (g : Fin n → H → H) :
    effectiveUniformAvgSmoothConst g =
      effectiveWeightedAvgSmoothConst (fun _ : Fin n ↦ (n : ℝ)⁻¹) g := by rfl

/-- Nonnegativity of `effectiveUniformAvgSmoothConst g`. -/
theorem effectiveUniformAvgSmoothConst_nonneg {n : ℕ} (g : Fin n → H → H) :
    0 ≤ effectiveUniformAvgSmoothConst g :=
  effectiveWeightedAvgSmoothConst_nonneg _ g

end NormedEffectiveSmoothness

section InnerProductEffectiveSmoothness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Attainment and minimality of `effectiveSmoothConst g` for any `L`-smooth pair `(f, g)`. -/
theorem hasLipschitzGrad_effectiveSmoothConst {L : ℝ} {f : H → ℝ} {g : H → H}
    (h : TauCeti.HasLipschitzGrad L f g) :
    TauCeti.HasLipschitzGrad (effectiveSmoothConst g) f g ∧ effectiveSmoothConst g ≤ L :=
  ⟨⟨effectiveSmoothConst_nonneg g, h.hasFDerivAt,
      norm_sub_le_effectiveSmoothConst_mul h.nonneg h.lipschitz⟩,
    effectiveSmoothConst_le_of_lipschitz h.nonneg h.lipschitz⟩

/-- Irreducibility of `effectiveSmoothConst g`: no `L' < effectiveSmoothConst g` can be a valid
Lipschitz gradient constant for `(f, g)`. -/
theorem not_hasLipschitzGrad_of_lt_effectiveSmoothConst {L' : ℝ} {f : H → ℝ} {g : H → H}
    (hL' : L' < effectiveSmoothConst g) : ¬ TauCeti.HasLipschitzGrad L' f g := fun h' ↦
  not_le_of_gt hL' (effectiveSmoothConst_le_of_lipschitz h'.nonneg h'.lipschitz)

/-- Attainment and minimality of `effectiveMaxSmoothConst hn g` under uniform `L`-smoothness. -/
theorem hasLipschitzGrad_effectiveMaxSmoothConst {n : ℕ} (hn : 0 < n) {L : ℝ}
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i)) :
    (∀ i : Fin n, TauCeti.HasLipschitzGrad (effectiveMaxSmoothConst hn g) (f i) (g i)) ∧
      effectiveMaxSmoothConst hn g ≤ L :=
  ⟨fun i ↦ (hasLipschitzGrad_effectiveSmoothConst (hsmooth i)).1.mono
      (effectiveSmoothConst_le_effectiveMaxSmoothConst hn g i),
    effectiveMaxSmoothConst_le hn fun i ↦ (hasLipschitzGrad_effectiveSmoothConst (hsmooth i)).2⟩

/-- Irreducibility of `effectiveMaxSmoothConst hn g` as a uniform componentwise smoothness
constant across `Fin n`. -/
theorem not_forall_hasLipschitzGrad_of_lt_effectiveMaxSmoothConst {n : ℕ} (hn : 0 < n)
    {L' : ℝ} {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hL' : L' < effectiveMaxSmoothConst hn g) :
    ¬ ∀ i : Fin n, TauCeti.HasLipschitzGrad L' (f i) (g i) := fun hall ↦
  not_le_of_gt hL' <| effectiveMaxSmoothConst_le hn fun i ↦
    effectiveSmoothConst_le_of_lipschitz (hall i).nonneg (hall i).lipschitz

/-- `effectiveWeightedAvgSmoothConst w g` is at most any valid weighted average smoothness
constant `Lhat`. -/
theorem effectiveWeightedAvgSmoothConst_le {n : ℕ} {w : Fin n → ℝ} {Lhat : ℝ}
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (h : Optimization.IsWeightedAverageSmooth w Lhat f g) :
    effectiveWeightedAvgSmoothConst w g ≤ Lhat :=
  csInf_le ⟨0, fun _ hM ↦ hM.1⟩ ⟨h.nonneg, h.sum_norm_sq_le⟩

/-- Attainment and minimality of `effectiveWeightedAvgSmoothConst w g` whenever `(f, g)` is
weighted average smooth. -/
theorem isWeightedAverageSmooth_effectiveWeightedAvgSmoothConst {n : ℕ} {w : Fin n → ℝ}
    {Lhat : ℝ} {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (h : Optimization.IsWeightedAverageSmooth w Lhat f g) :
    Optimization.IsWeightedAverageSmooth w (effectiveWeightedAvgSmoothConst w g) f g ∧
      effectiveWeightedAvgSmoothConst w g ≤ Lhat := by
  refine ⟨Optimization.isWeightedAverageSmooth_iff.2 ⟨effectiveWeightedAvgSmoothConst_nonneg w g,
    h.weight_nonneg, h.sum_weights, h.hasFDerivAt, fun x y ↦ ?_⟩,
    effectiveWeightedAvgSmoothConst_le h⟩
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · have hpos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.2 hxy)
    set A : ℝ := ∑ i : Fin n, w i * ‖g i x - g i y‖ ^ 2
    have hA_nn : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ mul_nonneg (h.weight_nonneg i) (sq_nonneg _)
    have hsqrt_le : Real.sqrt (A / ‖x - y‖ ^ 2) ≤ effectiveWeightedAvgSmoothConst w g :=
      le_csInf ⟨Lhat, h.nonneg, h.sum_norm_sq_le⟩ fun M hM ↦
        Real.sqrt_le_iff.2 ⟨hM.1, (div_le_iff₀ hpos).2 (hM.2 x y)⟩
    have hsq : A / ‖x - y‖ ^ 2 ≤ effectiveWeightedAvgSmoothConst w g ^ 2 := by
      have h1 : (Real.sqrt (A / ‖x - y‖ ^ 2)) ^ 2 ≤ effectiveWeightedAvgSmoothConst w g ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
      rwa [Real.sq_sqrt (div_nonneg hA_nn hpos.le)] at h1
    exact (div_le_iff₀ hpos).1 hsq

/-- Irreducibility of `effectiveWeightedAvgSmoothConst w g`. -/
theorem not_isWeightedAverageSmooth_of_lt_effective {n : ℕ} {w : Fin n → ℝ} {Lhat' : ℝ}
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hL' : Lhat' < effectiveWeightedAvgSmoothConst w g) :
    ¬ Optimization.IsWeightedAverageSmooth w Lhat' f g := fun h' ↦
  not_le_of_gt hL' (effectiveWeightedAvgSmoothConst_le h')

/-- `effectiveUniformAvgSmoothConst g` is at most any valid uniform average smoothness constant
when `0 < n`. -/
theorem effectiveUniformAvgSmoothConst_le {n : ℕ} (hn : 0 < n) {Lhat : ℝ}
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (h : Optimization.IsUniformAverageSmooth Lhat f g) :
    effectiveUniformAvgSmoothConst g ≤ Lhat :=
  effectiveWeightedAvgSmoothConst_le ((Optimization.isUniformAverageSmooth_iff_weighted hn).1 h)

/-- Attainment and minimality of `effectiveUniformAvgSmoothConst g` when `0 < n`. -/
theorem isUniformAverageSmooth_effectiveUniformAvgSmoothConst {n : ℕ} (hn : 0 < n) {Lhat : ℝ}
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (h : Optimization.IsUniformAverageSmooth Lhat f g) :
    Optimization.IsUniformAverageSmooth (effectiveUniformAvgSmoothConst g) f g ∧
      effectiveUniformAvgSmoothConst g ≤ Lhat := by
  have hw := (Optimization.isUniformAverageSmooth_iff_weighted hn).1 h
  obtain ⟨heff, hle⟩ := isWeightedAverageSmooth_effectiveWeightedAvgSmoothConst hw
  exact ⟨(Optimization.isUniformAverageSmooth_iff_weighted hn).2 heff, hle⟩

/-- Irreducibility of `effectiveUniformAvgSmoothConst g` when `0 < n`. -/
theorem not_isUniformAverageSmooth_of_lt_effective {n : ℕ} (hn : 0 < n) {Lhat' : ℝ}
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hL' : Lhat' < effectiveUniformAvgSmoothConst g) :
    ¬ Optimization.IsUniformAverageSmooth Lhat' f g := fun h' ↦
  not_le_of_gt hL' (effectiveUniformAvgSmoothConst_le hn h')

/-! ### Comparison inequality chain between effective smoothness constants -/

/-- Weighted effective smoothness comparison chain: if `0 < n`, every component `(f i, g i)` is
`L`-smooth, and `w` is a probability distribution on `Fin n`, then each component attains its
irreducible smoothness constant `L_i := effectiveSmoothConst (g i)`, `(f, g)` attains its
irreducible weighted average smoothness constant `L̂ := effectiveWeightedAvgSmoothConst w g`, and
`L̂² ≤ ∑ i, w i * L_i² ≤ L_eff² ≤ L²` as well as `L̂ ≤ L_eff ≤ L`. -/
theorem lemma_ineq_L {n : ℕ} (hn : 0 < n) {L : ℝ} {w : Fin n → ℝ}
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hw_nn : ∀ i : Fin n, 0 ≤ w i) (hw_sum : ∑ i : Fin n, w i = 1) :
    (∀ i : Fin n, TauCeti.HasLipschitzGrad (effectiveSmoothConst (g i)) (f i) (g i) ∧
        effectiveSmoothConst (g i) ≤ effectiveMaxSmoothConst hn g ∧
        ∀ L' < effectiveSmoothConst (g i), ¬ TauCeti.HasLipschitzGrad L' (f i) (g i)) ∧
      (Optimization.IsWeightedAverageSmooth w (effectiveWeightedAvgSmoothConst w g) f g ∧
        ∀ Lhat' < effectiveWeightedAvgSmoothConst w g,
          ¬ Optimization.IsWeightedAverageSmooth w Lhat' f g) ∧
      effectiveWeightedAvgSmoothConst w g ^ 2 ≤
        ∑ i : Fin n, w i * effectiveSmoothConst (g i) ^ 2 ∧
      ∑ i : Fin n, w i * effectiveSmoothConst (g i) ^ 2 ≤ effectiveMaxSmoothConst hn g ^ 2 ∧
      effectiveMaxSmoothConst hn g ^ 2 ≤ L ^ 2 ∧
      effectiveWeightedAvgSmoothConst w g ≤ effectiveMaxSmoothConst hn g ∧
      effectiveMaxSmoothConst hn g ≤ L := by
  have heff_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (effectiveSmoothConst (g i)) (f i) (g i) :=
    fun i ↦ (hasLipschitzGrad_effectiveSmoothConst (hsmooth i)).1
  have hmax := hasLipschitzGrad_effectiveMaxSmoothConst hn hsmooth
  have hcomp := Optimization.isWeightedAverageSmooth_of_componentwise hw_nn hw_sum heff_i
  obtain ⟨hw_eff, hw_le_sqrt⟩ := isWeightedAverageSmooth_effectiveWeightedAvgSmoothConst hcomp
  have hsum_nn : 0 ≤ ∑ i : Fin n, w i * effectiveSmoothConst (g i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_nn i) (sq_nonneg _)
  have hsq1 : effectiveWeightedAvgSmoothConst w g ^ 2 ≤
      ∑ i : Fin n, w i * effectiveSmoothConst (g i) ^ 2 := by
    have h1 := pow_le_pow_left₀ (effectiveWeightedAvgSmoothConst_nonneg w g) hw_le_sqrt 2
    rwa [Real.sq_sqrt hsum_nn] at h1
  have hsqrt_le_max : Real.sqrt (∑ i : Fin n, w i * effectiveSmoothConst (g i) ^ 2) ≤
      effectiveMaxSmoothConst hn g :=
    Optimization.sqrt_weighted_sq_le_of_nonneg_le (effectiveMaxSmoothConst_nonneg hn g)
      hw_nn hw_sum (fun i ↦ effectiveSmoothConst_nonneg (g i))
      (effectiveSmoothConst_le_effectiveMaxSmoothConst hn g)
  have hsq2 : ∑ i : Fin n, w i * effectiveSmoothConst (g i) ^ 2 ≤
      effectiveMaxSmoothConst hn g ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le_max 2
    rwa [Real.sq_sqrt hsum_nn] at h1
  have hsq3 : effectiveMaxSmoothConst hn g ^ 2 ≤ L ^ 2 :=
    pow_le_pow_left₀ (effectiveMaxSmoothConst_nonneg hn g) hmax.2 2
  refine ⟨fun i ↦ ⟨heff_i i, effectiveSmoothConst_le_effectiveMaxSmoothConst hn g i,
      fun _ hlt ↦ not_hasLipschitzGrad_of_lt_effectiveSmoothConst hlt⟩,
    ⟨hw_eff, fun _ hlt ↦ not_isWeightedAverageSmooth_of_lt_effective hlt⟩,
    hsq1, hsq2, hsq3, hw_le_sqrt.trans hsqrt_le_max, hmax.2⟩

/-- Uniform-weights specialization (`w i = n⁻¹`) of `lemma_ineq_L`. -/
theorem lemma_ineq_L_uniform {n : ℕ} (hn : 0 < n) {L : ℝ}
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i)) :
    Optimization.IsUniformAverageSmooth (effectiveUniformAvgSmoothConst g) f g ∧
      (∀ Lhat' < effectiveUniformAvgSmoothConst g,
        ¬ Optimization.IsUniformAverageSmooth Lhat' f g) ∧
      Optimization.IsUniformAverageSmooth L f g ∧
      effectiveUniformAvgSmoothConst g ^ 2 ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, effectiveSmoothConst (g i) ^ 2 ∧
      effectiveUniformAvgSmoothConst g ≤ effectiveMaxSmoothConst hn g ∧
      effectiveMaxSmoothConst hn g ≤ L := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hw_nn : ∀ _ : Fin n, (0 : ℝ) ≤ (n : ℝ)⁻¹ := fun _ ↦ inv_nonneg.2 hn_pos.le
  have hw_sum : ∑ _ : Fin n, (n : ℝ)⁻¹ = 1 := by simp [hn_pos.ne']
  obtain ⟨_, ⟨hw_eff, _⟩, hsq1, _, _, hle1, hle2⟩ := lemma_ineq_L hn hsmooth hw_nn hw_sum
  have hunif_eff : Optimization.IsUniformAverageSmooth (effectiveUniformAvgSmoothConst g) f g :=
    (Optimization.isUniformAverageSmooth_iff_weighted hn).2 hw_eff
  refine ⟨hunif_eff, fun _ hlt ↦ not_isUniformAverageSmooth_of_lt_effective hn hlt,
    Optimization.isUniformAverageSmooth_of_hasLipschitzGrad hn hsmooth, ?_, hle1, hle2⟩
  rw [Finset.mul_sum]
  exact hsq1

/-- Strict separation witness for `2 ≤ n` and `0 < L`: there exists an `n`-component finite-sum
instance on `ℝ` with `effectiveMaxSmoothConst _ g = L` while
`effectiveUniformAvgSmoothConst g ≤ L / √n < effectiveMaxSmoothConst _ g`. -/
theorem exists_effectiveUniformAvgSmoothConst_lt {n : ℕ} (hn : 2 ≤ n) {L : ℝ} (hL : 0 < L) :
    ∃ (f : Fin n → ℝ → ℝ) (g : Fin n → ℝ → ℝ),
      (∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i)) ∧
      effectiveMaxSmoothConst (by omega : 0 < n) g = L ∧
      effectiveUniformAvgSmoothConst g ≤ L / Real.sqrt (n : ℝ) ∧
      effectiveUniformAvgSmoothConst g < effectiveMaxSmoothConst (by omega : 0 < n) g := by
  have hn_pos : 0 < n := by omega
  obtain ⟨f, g, hsmooth, htight, havg, hlt⟩ :=
    Optimization.exists_uniformAverageSmooth_strictly_better hn hL
  obtain ⟨hmax_att, hmax_le⟩ := hasLipschitzGrad_effectiveMaxSmoothConst hn_pos hsmooth
  have hmax_eq : effectiveMaxSmoothConst hn_pos g = L := by
    by_contra hne
    exact htight _ (lt_of_le_of_ne hmax_le hne) hmax_att
  have heff_le : effectiveUniformAvgSmoothConst g ≤ L / Real.sqrt (n : ℝ) :=
    effectiveUniformAvgSmoothConst_le hn_pos havg
  exact ⟨f, g, hsmooth, hmax_eq, heff_le, by linarith⟩

end InnerProductEffectiveSmoothness

/-! ### Embedding epoch-wise mini-batch SPIDER into `IsFirstOrderTranscriptFrom` -/

section SpiderTranscriptBridge

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

private lemma spiderInnerQueries_subset {n b q : ℕ} (g : Fin n → H → H) (η : ℝ)
    (σ : Fin q → Fin b → Fin n) (xStart : H) {j k : ℕ} (hjk : j ≤ k) (hk : k < q) :
    ∀ p ∈ Optimization.spiderInnerQueries g η σ xStart j,
      p ∈ Optimization.spiderInnerQueries g η σ xStart k := by
  induction k with
  | zero =>
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hjk
    subst hj0
    exact fun _ hp ↦ hp
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with rfl | hjlt
    · exact fun _ hp ↦ hp
    · have hklt : k < q := Nat.lt_of_succ_lt hk
      intro p hp
      rw [Optimization.spiderInnerQueries_succ_of_lt g η σ xStart hklt]
      exact List.mem_append_left _ (List.mem_append_left _
        (ih (Nat.lt_succ_iff.1 hjlt) hklt p hp))

private lemma spiderInnerQueries_valid_and_mem {n b q : ℕ} (g : Fin n → H → H) (η : ℝ)
    (σ : Fin q → Fin b → Fin n) {xInit xStart : H} {qs : List (Fin n × H)}
    (hqs : ValidFirstOrderQueries g xInit qs) (hxStart : xStart - xInit ∈ queryListSpan g qs) :
    ∀ {k : ℕ}, k < q →
      ValidFirstOrderQueries g xInit (qs ++ Optimization.spiderInnerQueries g η σ xStart k) ∧
      (Optimization.spiderInner g η σ xStart k).1 - xInit ∈
        queryListSpan g (qs ++ Optimization.spiderInnerQueries g η σ xStart k) ∧
      (Optimization.spiderInner g η σ xStart k).2 ∈
        queryListSpan g (qs ++ Optimization.spiderInnerQueries g η σ xStart k)
  | 0, _ => by
    rw [Optimization.spiderInnerQueries_zero, Optimization.spiderInner_zero]
    refine ⟨validFirstOrderQueries_append_ofFn_const hqs hxStart id,
      queryListSpan_le_append_left g qs _ hxStart, ?_⟩
    rw [TauCeti.finiteSumGrad_def]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦ ?_)
    exact mem_queryListSpan_of_mem (List.mem_append_right qs (List.mem_ofFn.2 ⟨i, rfl⟩))
  | k + 1, hk1 => by
    have hk : k < q := Nat.lt_of_succ_lt hk1
    obtain ⟨hval_k, hx_k, hv_k⟩ := spiderInnerQueries_valid_and_mem g η σ hqs hxStart hk
    let prev := Optimization.spiderInner g η σ xStart k
    let xNext := prev.1 - η • prev.2
    let qs_k := qs ++ Optimization.spiderInnerQueries g η σ xStart k
    have hxNext : xNext - xInit ∈ queryListSpan g qs_k := by
      have heq : xNext - xInit = (prev.1 - xInit) - η • prev.2 := by
        dsimp only [xNext]; abel
      rw [heq]
      exact Submodule.sub_mem _ hx_k (Submodule.smul_mem _ η hv_k)
    let qs_mid := qs_k ++ List.ofFn (fun r : Fin b ↦ (σ ⟨k, hk⟩ r, xNext))
    let qs_next := qs_mid ++ List.ofFn (fun r : Fin b ↦ (σ ⟨k, hk⟩ r, prev.1))
    have hval_mid : ValidFirstOrderQueries g xInit qs_mid :=
      validFirstOrderQueries_append_ofFn_const hval_k hxNext (σ ⟨k, hk⟩)
    have hval_next : ValidFirstOrderQueries g xInit qs_next :=
      validFirstOrderQueries_append_ofFn_const hval_mid
        (queryListSpan_le_append_left g qs_k _ hx_k) (σ ⟨k, hk⟩)
    have hqs_eq : qs ++ Optimization.spiderInnerQueries g η σ xStart (k + 1) = qs_next := by
      rw [Optimization.spiderInnerQueries_succ_of_lt g η σ xStart hk]
      simp only [qs_next, qs_mid, qs_k, prev, xNext, List.append_assoc]
    rw [hqs_eq]
    have hk_le_next : queryListSpan g qs_k ≤ queryListSpan g qs_next :=
      (queryListSpan_le_append_left g qs_k _).trans (queryListSpan_le_append_left g qs_mid _)
    refine ⟨hval_next, ?_, ?_⟩
    · rw [Optimization.spiderInner_succ_fst]
      exact hk_le_next hxNext
    · rw [Optimization.spiderInner_succ_of_lt g η σ xStart hk]
      dsimp only
      rw [Optimization.spiderGradUpdate_def]
      refine Submodule.add_mem _ (hk_le_next hv_k)
        (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun r _ ↦ Submodule.sub_mem _ ?_ ?_))
      · exact mem_queryListSpan_of_mem
          (List.mem_append_left _ (List.mem_append_right qs_k (List.mem_ofFn.2 ⟨r, rfl⟩)))
      · exact mem_queryListSpan_of_mem
          (List.mem_append_right qs_mid (List.mem_ofFn.2 ⟨r, rfl⟩))

/-- Every `S`-epoch mini-batch SPIDER query list (`0 < q`) satisfies `ValidFirstOrderQueries`,
and both the final state `spiderState` and every inner iterate `spiderIterate` lie in
`xInit + queryListSpan g (spiderQueries g η xInit S ω)`. -/
theorem spiderQueries_validFirstOrderQueries {n b q : ℕ} (hq : 0 < q) (g : Fin n → H → H)
    (η : ℝ) (xInit : H) (S : ℕ) (ω : Fin S → Fin q → Fin b → Fin n) :
    ValidFirstOrderQueries g xInit (Optimization.spiderQueries g η xInit S ω) ∧
      Optimization.spiderState g η xInit S ω - xInit ∈
        queryListSpan g (Optimization.spiderQueries g η xInit S ω) ∧
      ∀ (s : Fin S) (k : Fin q),
        Optimization.spiderIterate g η xInit ω s k - xInit ∈
          queryListSpan g (Optimization.spiderQueries g η xInit S ω) := by
  induction S with
  | zero =>
    rw [Optimization.spiderQueries_zero, Optimization.spiderState_zero, sub_self]
    exact ⟨validFirstOrderQueries_nil g xInit, Submodule.zero_mem _, fun s ↦ Fin.elim0 s⟩
  | succ S ih =>
    let ωPrev : Fin S → Fin q → Fin b → Fin n := fun s ↦ ω s.castSucc
    obtain ⟨hval_prev, hst_prev, hit_prev⟩ := ih ωPrev
    let xStart := Optimization.spiderState g η xInit S ωPrev
    let qsPrev := Optimization.spiderQueries g η xInit S ωPrev
    let σ := ω (Fin.last S)
    have hm_lt : q - 1 < q := Nat.sub_lt hq zero_lt_one
    obtain ⟨hval_ep, hx_m, hv_m⟩ :=
      spiderInnerQueries_valid_and_mem g η σ hval_prev hst_prev hm_lt
    rw [Optimization.spiderQueries_succ, Optimization.spiderState_succ,
      Optimization.spiderEpochQueries_def]
    refine ⟨hval_ep, ?_, fun s k ↦ ?_⟩
    · rw [Optimization.spiderEpoch_def]
      have hfst : (Optimization.spiderInner g η σ xStart q).1 =
          (Optimization.spiderInner g η σ xStart (q - 1)).1 -
            η • (Optimization.spiderInner g η σ xStart (q - 1)).2 :=
        (congrArg (fun m ↦ (Optimization.spiderInner g η σ xStart m).1)
          (Nat.sub_add_cancel hq).symm).trans
          (Optimization.spiderInner_succ_fst g η σ xStart (q - 1))
      rw [hfst]
      have hsub : (Optimization.spiderInner g η σ xStart (q - 1)).1 -
            η • (Optimization.spiderInner g η σ xStart (q - 1)).2 - xInit =
          ((Optimization.spiderInner g η σ xStart (q - 1)).1 - xInit) -
            η • (Optimization.spiderInner g η σ xStart (q - 1)).2 := by abel
      rw [hsub]
      exact Submodule.sub_mem _ hx_m (Submodule.smul_mem _ η hv_m)
    · refine Fin.lastCases ?_ (fun s' ↦ ?_) s
      · rw [Optimization.spiderIterate_last]
        obtain ⟨_, hx_k, _⟩ := spiderInnerQueries_valid_and_mem g η σ hval_prev hst_prev k.2
        refine queryListSpan_mono (fun p hp ↦ ?_) hx_k
        rcases List.mem_append.1 hp with hp1 | hp2
        · exact List.mem_append_left _ hp1
        · exact List.mem_append_right _
            (spiderInnerQueries_subset g η σ xStart (Nat.le_sub_one_of_lt k.2) hm_lt p hp2)
      · rw [Optimization.spiderIterate_castSucc]
        exact queryListSpan_le_append_left g qsPrev _ (hit_prev s' k)

/-- Every sample-path output `spiderOutput g η xInit p` (`0 < n`) is realized by an exact
`spiderOracleCalls n b q S`-query `IsFirstOrderTranscriptFrom` transcript from `xInit`. -/
theorem spiderOutput_exists_isFirstOrderTranscriptFrom {n b q S : ℕ} (hn : 0 < n)
    (g : Fin n → H → H) (η : ℝ) (xInit : H)
    (p : (Fin S × Fin q) × (Fin S → Fin q → Fin b → Fin n)) :
    ∃ (idx : ℕ → Fin n) (x : ℕ → H),
      IsFirstOrderTranscriptFrom g xInit idx x
        (Optimization.spiderOutput g η xInit p) (Optimization.spiderOracleCalls n b q S) := by
  have hq : 0 < q := Nat.zero_lt_of_lt p.1.2.2
  rw [exists_isFirstOrderTranscriptFrom_iff_validFirstOrderQueries hn]
  obtain ⟨hval, _, hit⟩ := spiderQueries_validFirstOrderQueries hq g η xInit S p.2
  refine ⟨Optimization.spiderQueries g η xInit S p.2,
    Optimization.spiderQueries_length g η xInit S p.2, hval, ?_⟩
  rw [Optimization.spiderOutput_def]
  exact hit p.1.1 p.1.2

end SpiderTranscriptBridge

/-! ### SPIDER first-order oracle upper bound and non-optimality of `Ω(n^p L Δ / ε²)` -/

section NonOptimality

section HilbertSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- First-order transcript complexity upper bound for any uniform `Lhat`-average-smooth
finite-sum objective (`0 < Lhat`) bounded below: there exists a finite probability space of
`N_c`-query `IsFirstOrderTranscriptFrom` transcripts achieving `𝔼[‖∇F(xHat)‖²] ≤ ε²` (and
pointwise `‖∇F(xHat ω)‖ ≤ ε` for some realization `ω`) with
`N_c ≤ 9 * n + 20 * √n * Lhat * Δ / ε²`. -/
theorem spider_firstOrder_upper_bound_of_averageSmooth {n : ℕ} (hn : 0 < n)
    {Lhat ε : ℝ} (hLhat : 0 < Lhat) (hε : 0 < ε)
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hsmooth : Optimization.IsUniformAverageSmooth Lhat f g)
    (hbdd : BddBelow (Set.range (TauCeti.finiteSumObj f))) (xInit : H) :
    let Δ := TauCeti.finiteSumObj f xInit - sInf (Set.range (TauCeti.finiteSumObj f))
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : MeasurableSpace Ω) (μ : Measure Ω),
      IsProbabilityMeasure μ ∧
      ∃ (N_c : ℕ) (idx : Ω → ℕ → Fin n) (x : Ω → ℕ → H) (xHat : Ω → H),
        (∀ ω : Ω, IsFirstOrderTranscriptFrom g xInit (idx ω) (x ω) (xHat ω) N_c) ∧
        (∫ ω, ‖TauCeti.finiteSumGrad g (xHat ω)‖ ^ 2 ∂μ ≤ ε ^ 2) ∧
        (∃ ω : Ω, ‖TauCeti.finiteSumGrad g (xHat ω)‖ ≤ ε) ∧
        (N_c : ℝ) ≤ 9 * (n : ℝ) + 20 * Real.sqrt (n : ℝ) * Lhat * Δ / ε ^ 2 := by
  classical
  intro Δ
  set q := Optimization.spiderBatchSize n
  set S := Optimization.spiderEpochs n Lhat Δ ε
  set η := Optimization.spiderStepSize Lhat
  set Ω := (Fin S × Fin q) × (Fin S → Fin q → Fin q → Fin n)
  set μ : Measure Ω := Optimization.spiderOutputMeasure S q q n
  set N_c := Optimization.spiderOracleCalls n q q S
  set xHat : Ω → H := fun p ↦ Optimization.spiderOutput g η xInit p
  have hq : 0 < q := Optimization.spiderBatchSize_pos hn
  have hS : 0 < S := Optimization.spiderEpochs_pos n Lhat Δ ε
  have hprob : IsProbabilityMeasure μ :=
    Optimization.isProbabilityMeasure_spiderOutputMeasure hS hq q hn
  obtain ⟨hint, hcalls⟩ :=
    Optimization.spider_complexity_of_bddBelow hn hLhat hε hsmooth hbdd xInit
  obtain ⟨ω₀, s₀, k₀, hpt⟩ :=
    Optimization.spider_exists_iterate_grad_norm_le hn hq hS hε.le hint
  have hex : ∀ p : Ω, ∃ (idx_p : ℕ → Fin n) (x_p : ℕ → H),
      IsFirstOrderTranscriptFrom g xInit idx_p x_p (xHat p) N_c :=
    fun p ↦ spiderOutput_exists_isFirstOrderTranscriptFrom hn g η xInit p
  let idx : Ω → ℕ → Fin n := fun p ↦ (hex p).choose
  let x : Ω → ℕ → H := fun p ↦ (hex p).choose_spec.choose
  have htrans : ∀ p : Ω, IsFirstOrderTranscriptFrom g xInit (idx p) (x p) (xHat p) N_c :=
    fun p ↦ (hex p).choose_spec.choose_spec
  refine ⟨Ω, inferInstance, inferInstance, μ, hprob, N_c, idx, x, xHat, htrans, hint,
    ⟨((s₀, k₀), ω₀), ?_⟩, hcalls⟩
  simpa [xHat] using hpt

private lemma gap_eq_zero_of_effectiveUniformAvgSmoothConst_eq_zero {n : ℕ} (hn : 0 < n)
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hsmooth0 : Optimization.IsUniformAverageSmooth 0 f g)
    (hbdd : BddBelow (Set.range (TauCeti.finiteSumObj f))) (xInit : H) :
    TauCeti.finiteSumObj f xInit - sInf (Set.range (TauCeti.finiteSumObj f)) = 0 := by
  let F := TauCeti.finiteSumObj f
  let G := TauCeti.finiteSumGrad g
  have hF0 : TauCeti.HasLipschitzGrad 0 F G := hsmooth0.hasLipschitzGrad_finiteSumObj hn
  have hG0 : G xInit = 0 := by
    by_contra hne
    have hpos : 0 < ‖G xInit‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hne)
    let Δ := F xInit - sInf (Set.range F)
    let t : ℝ := (Δ + 1) / ‖G xInit‖ ^ 2
    have hdesc := hF0.apply_le_add_inner_add_div_norm_sq xInit (xInit - t • G xInit)
    rw [show (xInit - t • G xInit) - xInit = -(t • G xInit) by abel, inner_neg_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq] at hdesc
    have hlb : sInf (Set.range F) ≤ F (xInit - t • G xInit) :=
      csInf_le hbdd ⟨xInit - t • G xInit, rfl⟩
    have ht : t * ‖G xInit‖ ^ 2 = Δ + 1 := div_mul_cancel₀ (Δ + 1) hpos.ne'
    linarith
  have hconst : ∀ y : H, F y = F xInit := fun y ↦ by
    have habs := hF0.abs_sub_sub_inner_le xInit y
    rw [hG0, inner_zero_left, sub_zero, zero_div, zero_mul, abs_nonpos_iff, sub_eq_zero] at habs
    exact habs
  have hrange : Set.range F = {F xInit} := by
    ext v
    simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨y, hy⟩ ↦ hy.symm.trans (hconst y), fun hv ↦ ⟨xInit, hv.symm⟩⟩
  change F xInit - sInf (Set.range F) = 0
  rw [hrange, csInf_singleton, sub_self]

/-- First-order transcript complexity upper bound under uniform componentwise `L`-smoothness
(`0 < L`) and bounded-below objective: a single finite randomized `IsFirstOrderTranscriptFrom`
instance achieves `𝔼[‖∇F(xHat)‖²] ≤ ε²` and `∃ ω, ‖∇F(xHat ω)‖ ≤ ε` with oracle call count
simultaneously bounded by `9 * n + 20 * √n * effectiveUniformAvgSmoothConst g * Δ / ε²` and
`9 * n + 20 * √n * L * Δ / ε²`. -/
theorem spider_firstOrder_upper_bound {n : ℕ} (hn : 0 < n) {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hbdd : BddBelow (Set.range (TauCeti.finiteSumObj f))) (xInit : H) :
    let Δ := TauCeti.finiteSumObj f xInit - sInf (Set.range (TauCeti.finiteSumObj f))
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : MeasurableSpace Ω) (μ : Measure Ω),
      IsProbabilityMeasure μ ∧
      ∃ (N_c : ℕ) (idx : Ω → ℕ → Fin n) (x : Ω → ℕ → H) (xHat : Ω → H),
        (∀ ω : Ω, IsFirstOrderTranscriptFrom g xInit (idx ω) (x ω) (xHat ω) N_c) ∧
        (∫ ω, ‖TauCeti.finiteSumGrad g (xHat ω)‖ ^ 2 ∂μ ≤ ε ^ 2) ∧
        (∃ ω : Ω, ‖TauCeti.finiteSumGrad g (xHat ω)‖ ≤ ε) ∧
        (N_c : ℝ) ≤
          9 * (n : ℝ) + 20 * Real.sqrt (n : ℝ) * effectiveUniformAvgSmoothConst g * Δ / ε ^ 2 ∧
        (N_c : ℝ) ≤ 9 * (n : ℝ) + 20 * Real.sqrt (n : ℝ) * L * Δ / ε ^ 2 := by
  intro Δ
  obtain ⟨hunif_eff, _, hunif_L, _, heff_le_max, hmax_le_L⟩ := lemma_ineq_L_uniform hn hsmooth
  have heff_le_L : effectiveUniformAvgSmoothConst g ≤ L := heff_le_max.trans hmax_le_L
  have hΔ_nn : 0 ≤ Δ := sub_nonneg.2 (csInf_le hbdd ⟨xInit, rfl⟩)
  let Lhat : ℝ := if 0 < effectiveUniformAvgSmoothConst g then effectiveUniformAvgSmoothConst g
    else L
  have hLhat_pos : 0 < Lhat := by
    dsimp only [Lhat]; split_ifs with hpos
    · exact hpos
    · exact hL
  have hsmooth_Lhat : Optimization.IsUniformAverageSmooth Lhat f g := by
    dsimp only [Lhat]; split_ifs
    · exact hunif_eff
    · exact hunif_L
  obtain ⟨Ω, instFin, instMeas, μ, hprob, N_c, idx, x, xHat, htrans, hint, hpt, hcalls⟩ :=
    spider_firstOrder_upper_bound_of_averageSmooth hn hLhat_pos hε hsmooth_Lhat hbdd xInit
  have hcalls_eff : (N_c : ℝ) ≤
      9 * (n : ℝ) + 20 * Real.sqrt (n : ℝ) * effectiveUniformAvgSmoothConst g * Δ / ε ^ 2 := by
    by_cases hpos : 0 < effectiveUniformAvgSmoothConst g
    · have hEq : Lhat = effectiveUniformAvgSmoothConst g :=
        ite_eq_left_iff.mpr fun h ↦ absurd hpos h
      have hcalls' : (N_c : ℝ) ≤ 9 * (n : ℝ) + 20 * Real.sqrt (n : ℝ) * Lhat * Δ / ε ^ 2 :=
        hcalls
      rwa [hEq] at hcalls'
    · have heff0 : effectiveUniformAvgSmoothConst g = 0 :=
        le_antisymm (not_lt.1 hpos) (effectiveUniformAvgSmoothConst_nonneg g)
      have hsmooth0 : Optimization.IsUniformAverageSmooth 0 f g := by rwa [← heff0]
      have hΔ0 : Δ = 0 :=
        gap_eq_zero_of_effectiveUniformAvgSmoothConst_eq_zero hn hsmooth0 hbdd xInit
      have hcalls' : (N_c : ℝ) ≤ 9 * (n : ℝ) + 20 * Real.sqrt (n : ℝ) * Lhat * Δ / ε ^ 2 :=
        hcalls
      simp only [hΔ0, mul_zero, zero_div] at hcalls' ⊢
      exact hcalls'
  have hcalls_L : (N_c : ℝ) ≤ 9 * (n : ℝ) + 20 * Real.sqrt (n : ℝ) * L * Δ / ε ^ 2 := by
    refine hcalls_eff.trans (add_le_add_right ?_ _)
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg ε)
    refine mul_le_mul_of_nonneg_right ?_ hΔ_nn
    exact mul_le_mul_of_nonneg_left heff_le_L (by positivity)
  exact ⟨Ω, instFin, instMeas, μ, hprob, N_c, idx, x, xHat, htrans, hint, hpt,
    hcalls_eff, hcalls_L⟩

end HilbertSpace

/-- Divergence of `c * n ^ (p - 1 / 2)` for every `p > 1 / 2` and `c > 0`: for any threshold `B`,
there exists `N₀ : ℕ` (`1 ≤ N₀`) such that `B < c * (n : ℝ) ^ (p - 1 / 2)` for all `n ≥ N₀`. -/
theorem exists_threshold_rpow_gt {p c : ℝ} (hp : 1 / 2 < p) (hc : 0 < c) (B : ℝ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀, B < c * (n : ℝ) ^ (p - 1 / 2) := by
  have hδ : 0 < p - 1 / 2 := sub_pos.2 hp
  let M : ℝ := max 1 (B / c + 1)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  have hBc_lt : B / c < M := lt_of_lt_of_le (lt_add_one (B / c)) (le_max_right _ _)
  let N₀ : ℕ := max 1 (Nat.ceil (M ^ (1 / (p - 1 / 2))))
  refine ⟨N₀, le_max_left _ _, fun n hn ↦ ?_⟩
  have hceil_le : M ^ (1 / (p - 1 / 2)) ≤ (n : ℝ) := by
    have h1 : Nat.ceil (M ^ (1 / (p - 1 / 2))) ≤ n := (le_max_right _ _).trans hn
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hrpow_nn : 0 ≤ M ^ (1 / (p - 1 / 2)) := Real.rpow_nonneg hM_pos.le _
  have hM_le : M ≤ (n : ℝ) ^ (p - 1 / 2) := by
    have h1 := Real.rpow_le_rpow hrpow_nn hceil_le hδ.le
    rwa [← Real.rpow_mul hM_pos.le, one_div_mul_cancel hδ.ne', Real.rpow_one] at h1
  have hdiv : B / c < (n : ℝ) ^ (p - 1 / 2) := hBc_lt.trans_le hM_le
  exact (div_lt_iff₀' hc).1 hdiv

private lemma rpow_sub_half_mul_sqrt {n : ℕ} (hn : 0 < n) (p : ℝ) :
    (n : ℝ) ^ (p - 1 / 2) * Real.sqrt (n : ℝ) = (n : ℝ) ^ p := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos, sub_add_cancel]

private lemma subpass_upper_lt_lower {n : ℕ} (hn : 0 < n) {L p c Δ ε : ℝ} (hL : 0 < L)
    (hΔ : 0 < Δ) (hε : 0 < ε) (hthresh : 29 < c * (n : ℝ) ^ (p - 1 / 2))
    (hsubpass : ε ^ 2 ≤ L * Δ / Real.sqrt (n : ℝ)) :
    9 * (n : ℝ) + 20 * Real.sqrt (n : ℝ) * L * Δ / ε ^ 2 <
      c * (n : ℝ) ^ p * L * Δ / ε ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn_pos
  have h9n : 9 * (n : ℝ) ≤ 9 * Real.sqrt (n : ℝ) * L * Δ / ε ^ 2 := by
    have h1 : ε ^ 2 * Real.sqrt (n : ℝ) ≤ L * Δ := (le_div_iff₀ hsqrt_pos).1 hsubpass
    rw [le_div_iff₀ (sq_pos_of_pos hε)]
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 9 * Real.sqrt (n : ℝ))
    have hsq : 9 * Real.sqrt (n : ℝ) * (ε ^ 2 * Real.sqrt (n : ℝ)) = 9 * (n : ℝ) * ε ^ 2 := by
      calc 9 * Real.sqrt (n : ℝ) * (ε ^ 2 * Real.sqrt (n : ℝ))
            = 9 * (Real.sqrt (n : ℝ)) ^ 2 * ε ^ 2 := by ring
        _ = 9 * (n : ℝ) * ε ^ 2 := by rw [Real.sq_sqrt hn_pos.le]
    linarith
  have hstrict : 29 * Real.sqrt (n : ℝ) * L * Δ / ε ^ 2 <
      c * (n : ℝ) ^ p * L * Δ / ε ^ 2 := by
    have hfactor : 0 < Real.sqrt (n : ℝ) * L * Δ / ε ^ 2 := by positivity
    have hmul := mul_lt_mul_of_pos_right hthresh hfactor
    have hid : c * (n : ℝ) ^ (p - 1 / 2) * (Real.sqrt (n : ℝ) * L * Δ / ε ^ 2) =
        c * (n : ℝ) ^ p * L * Δ / ε ^ 2 := by
      calc c * (n : ℝ) ^ (p - 1 / 2) * (Real.sqrt (n : ℝ) * L * Δ / ε ^ 2)
            = c * ((n : ℝ) ^ (p - 1 / 2) * Real.sqrt (n : ℝ)) * L * Δ / ε ^ 2 := by ring
        _ = c * (n : ℝ) ^ p * L * Δ / ε ^ 2 := by rw [rpow_sub_half_mul_sqrt hn p]
    have hid29 : 29 * (Real.sqrt (n : ℝ) * L * Δ / ε ^ 2) =
        29 * Real.sqrt (n : ℝ) * L * Δ / ε ^ 2 := by ring
    linarith
  have hsum : 9 * Real.sqrt (n : ℝ) * L * Δ / ε ^ 2 +
      20 * Real.sqrt (n : ℝ) * L * Δ / ε ^ 2 =
      29 * Real.sqrt (n : ℝ) * L * Δ / ε ^ 2 := by ring
  linarith

private lemma exists_eps_upper_lt_lower {n : ℕ} (hn : 0 < n) {L p c Δ ε₀ : ℝ} (hL : 0 < L)
    (hΔ : 0 < Δ) (hε₀ : 0 < ε₀) (hthresh : 20 < c * (n : ℝ) ^ (p - 1 / 2)) :
    ∃ ε ∈ Set.Ioo 0 ε₀,
      9 * (n : ℝ) + 20 * Real.sqrt (n : ℝ) * L * Δ / ε ^ 2 <
        c * (n : ℝ) ^ p * L * Δ / ε ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn_pos
  have hgap_coeff : 0 < c * (n : ℝ) ^ (p - 1 / 2) - 20 := sub_pos.2 hthresh
  let δ : ℝ := (c * (n : ℝ) ^ (p - 1 / 2) - 20) * Real.sqrt (n : ℝ) * L * Δ
  have hδ_pos : 0 < δ := by positivity
  let ε : ℝ := min (ε₀ / 2) (Real.sqrt (δ / (18 * (n : ℝ))))
  have hε_pos : 0 < ε := lt_min (half_pos hε₀) (Real.sqrt_pos.2 (by positivity))
  have hε_lt : ε < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀)
  have hε_sq_le : ε ^ 2 ≤ δ / (18 * (n : ℝ)) := by
    have hle : ε ≤ Real.sqrt (δ / (18 * (n : ℝ))) := min_le_right _ _
    have hsq := pow_le_pow_left₀ hε_pos.le hle 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have h9n_lt : 9 * (n : ℝ) < δ / ε ^ 2 := by
    rw [lt_div_iff₀ (sq_pos_of_pos hε_pos)]
    have hmul := mul_le_mul_of_nonneg_left hε_sq_le (by positivity : 0 ≤ 9 * (n : ℝ))
    have hsimp : 9 * (n : ℝ) * (δ / (18 * (n : ℝ))) = δ / 2 := by field_simp [hn_pos.ne']; ring
    linarith
  have hδ_eq : δ = (c * (n : ℝ) ^ p - 20 * Real.sqrt (n : ℝ)) * L * Δ := by
    calc δ = (c * ((n : ℝ) ^ (p - 1 / 2) * Real.sqrt (n : ℝ)) -
              20 * Real.sqrt (n : ℝ)) * L * Δ := by ring
      _ = (c * (n : ℝ) ^ p - 20 * Real.sqrt (n : ℝ)) * L * Δ := by
          rw [rpow_sub_half_mul_sqrt hn p]
  have hsplit : δ / ε ^ 2 + 20 * Real.sqrt (n : ℝ) * L * Δ / ε ^ 2 =
      c * (n : ℝ) ^ p * L * Δ / ε ^ 2 := by
    rw [hδ_eq]; ring
  exact ⟨ε, ⟨hε_pos, hε_lt⟩, by linarith⟩

/-- **Non-optimality in the subpass accuracy regime (`ε² ≤ L Δ / √n`)**: for any `L > 0` and
`n > 0` with `29 < c * n ^ (p - 1 / 2)`, there does not exist a bounded-below uniform `L`-smooth
`n`-component finite-sum problem with positive initial suboptimality `Δ > 0` and `0 < ε`
(`ε² ≤ L Δ / √n`) on which every `IsFirstOrderTranscriptFrom` achieving `‖∇F(xHat)‖ ≤ ε` uses at
least `c * n ^ p * L * Δ / ε²` component-gradient evaluations. -/
theorem thm_non_optimality_subpass {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (hn : 0 < n) {L p c : ℝ} (hL : 0 < L)
    (hthresh : 29 < c * (n : ℝ) ^ (p - 1 / 2)) :
    ¬ ∃ (f : Fin n → H → ℝ) (g : Fin n → H → H) (xInit : H) (ε : ℝ),
      0 < ε ∧
      (∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i)) ∧
      BddBelow (Set.range (TauCeti.finiteSumObj f)) ∧
      0 < TauCeti.finiteSumObj f xInit - sInf (Set.range (TauCeti.finiteSumObj f)) ∧
      ε ^ 2 ≤ L * (TauCeti.finiteSumObj f xInit - sInf (Set.range (TauCeti.finiteSumObj f))) /
        Real.sqrt (n : ℝ) ∧
      ∀ (N_c : ℕ) (idx : ℕ → Fin n) (x : ℕ → H) (xHat : H),
        IsFirstOrderTranscriptFrom g xInit idx x xHat N_c →
        ‖TauCeti.finiteSumGrad g xHat‖ ≤ ε →
        c * (n : ℝ) ^ p * L *
          (TauCeti.finiteSumObj f xInit - sInf (Set.range (TauCeti.finiteSumObj f))) / ε ^ 2 ≤
          (N_c : ℝ) := by
  rintro ⟨f, g, xInit, ε, hε, hsmooth, hbdd, hΔ, hsubpass, hlower⟩
  obtain ⟨Ω, _, _, _, _, N_c, idx, x, xHat, htrans, _, ⟨ω₀, hgrad₀⟩, _, hupper⟩ :=
    spider_firstOrder_upper_bound hn hL hε hsmooth hbdd xInit
  have hlb := hlower N_c (idx ω₀) (x ω₀) (xHat ω₀) (htrans ω₀) hgrad₀
  linarith [subpass_upper_lt_lower hn hL hΔ hε hthresh hsubpass]

/-- Randomized-expectation counterpart of `thm_non_optimality_subpass`, refuting any lower bound
over finite randomized `IsFirstOrderTranscriptFrom` algorithms achieving
`𝔼[‖∇F(xHat)‖²] ≤ ε²`. -/
theorem thm_non_optimality_subpass_randomized {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} (hn : 0 < n) {L p c : ℝ} (hL : 0 < L)
    (hthresh : 29 < c * (n : ℝ) ^ (p - 1 / 2)) :
    ¬ ∃ (f : Fin n → H → ℝ) (g : Fin n → H → H) (xInit : H) (ε : ℝ),
      0 < ε ∧
      (∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i)) ∧
      BddBelow (Set.range (TauCeti.finiteSumObj f)) ∧
      0 < TauCeti.finiteSumObj f xInit - sInf (Set.range (TauCeti.finiteSumObj f)) ∧
      ε ^ 2 ≤ L * (TauCeti.finiteSumObj f xInit - sInf (Set.range (TauCeti.finiteSumObj f))) /
        Real.sqrt (n : ℝ) ∧
      ∀ (Ω : Type) [Fintype Ω] [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (N_c : ℕ) (idx : Ω → ℕ → Fin n) (x : Ω → ℕ → H) (xHat : Ω → H),
        (∀ ω : Ω, IsFirstOrderTranscriptFrom g xInit (idx ω) (x ω) (xHat ω) N_c) →
        (∫ ω, ‖TauCeti.finiteSumGrad g (xHat ω)‖ ^ 2 ∂μ ≤ ε ^ 2) →
        c * (n : ℝ) ^ p * L *
          (TauCeti.finiteSumObj f xInit - sInf (Set.range (TauCeti.finiteSumObj f))) / ε ^ 2 ≤
          (N_c : ℝ) := by
  rintro ⟨f, g, xInit, ε, hε, hsmooth, hbdd, hΔ, hsubpass, hlower⟩
  obtain ⟨Ω, instFin, instMeas, μ, hprob, N_c, idx, x, xHat, htrans, hint, _, _, hupper⟩ :=
    spider_firstOrder_upper_bound hn hL hε hsmooth hbdd xInit
  have hlb := @hlower Ω instFin instMeas μ hprob N_c idx x xHat htrans hint
  linarith [subpass_upper_lt_lower hn hL hΔ hε hthresh hsubpass]

/-- **Asymptotic small-`ε` non-optimality theorem**: for any `L > 0`, `ε₀ > 0`, and `n > 0` with
`20 < c * n ^ (p - 1 / 2)`, there does not exist a bounded-below uniform `L`-smooth `n`-component
finite-sum problem with `Δ > 0` on which every `IsFirstOrderTranscriptFrom` achieving
`‖∇F(xHat)‖ ≤ ε` requires at least `c * n ^ p * L * Δ / ε²` oracle calls for all `ε ∈ (0, ε₀)`. -/
theorem thm_non_optimality_asymptotic {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (hn : 0 < n) {L p c ε₀ : ℝ} (hL : 0 < L) (hε₀ : 0 < ε₀)
    (hthresh : 20 < c * (n : ℝ) ^ (p - 1 / 2)) :
    ¬ ∃ (f : Fin n → H → ℝ) (g : Fin n → H → H) (xInit : H),
      (∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i)) ∧
      BddBelow (Set.range (TauCeti.finiteSumObj f)) ∧
      0 < TauCeti.finiteSumObj f xInit - sInf (Set.range (TauCeti.finiteSumObj f)) ∧
      ∀ ε ∈ Set.Ioo 0 ε₀, ∀ (N_c : ℕ) (idx : ℕ → Fin n) (x : ℕ → H) (xHat : H),
        IsFirstOrderTranscriptFrom g xInit idx x xHat N_c →
        ‖TauCeti.finiteSumGrad g xHat‖ ≤ ε →
        c * (n : ℝ) ^ p * L *
          (TauCeti.finiteSumObj f xInit - sInf (Set.range (TauCeti.finiteSumObj f))) / ε ^ 2 ≤
          (N_c : ℝ) := by
  rintro ⟨f, g, xInit, hsmooth, hbdd, hΔ, hlower⟩
  obtain ⟨ε, ⟨hε_pos, hε_lt⟩, hgap⟩ := exists_eps_upper_lt_lower hn hL hΔ hε₀ hthresh
  obtain ⟨Ω, _, _, _, _, N_c, idx, x, xHat, htrans, _, ⟨ω₀, hgrad₀⟩, _, hupper⟩ :=
    spider_firstOrder_upper_bound hn hL hε_pos hsmooth hbdd xInit
  have hlb := hlower ε ⟨hε_pos, hε_lt⟩ N_c (idx ω₀) (x ω₀) (xHat ω₀) (htrans ω₀) hgrad₀
  linarith

/-- Randomized-expectation counterpart of `thm_non_optimality_asymptotic`. -/
theorem thm_non_optimality_asymptotic_randomized {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} (hn : 0 < n) {L p c ε₀ : ℝ} (hL : 0 < L) (hε₀ : 0 < ε₀)
    (hthresh : 20 < c * (n : ℝ) ^ (p - 1 / 2)) :
    ¬ ∃ (f : Fin n → H → ℝ) (g : Fin n → H → H) (xInit : H),
      (∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i)) ∧
      BddBelow (Set.range (TauCeti.finiteSumObj f)) ∧
      0 < TauCeti.finiteSumObj f xInit - sInf (Set.range (TauCeti.finiteSumObj f)) ∧
      ∀ ε ∈ Set.Ioo 0 ε₀,
        ∀ (Ω : Type) [Fintype Ω] [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
          (N_c : ℕ) (idx : Ω → ℕ → Fin n) (x : Ω → ℕ → H) (xHat : Ω → H),
          (∀ ω : Ω, IsFirstOrderTranscriptFrom g xInit (idx ω) (x ω) (xHat ω) N_c) →
          (∫ ω, ‖TauCeti.finiteSumGrad g (xHat ω)‖ ^ 2 ∂μ ≤ ε ^ 2) →
          c * (n : ℝ) ^ p * L *
            (TauCeti.finiteSumObj f xInit - sInf (Set.range (TauCeti.finiteSumObj f))) / ε ^ 2 ≤
            (N_c : ℝ) := by
  rintro ⟨f, g, xInit, hsmooth, hbdd, hΔ, hlower⟩
  obtain ⟨ε, ⟨hε_pos, hε_lt⟩, hgap⟩ := exists_eps_upper_lt_lower hn hL hΔ hε₀ hthresh
  obtain ⟨Ω, instFin, instMeas, μ, hprob, N_c, idx, x, xHat, htrans, hint, _, _, hupper⟩ :=
    spider_firstOrder_upper_bound hn hL hε_pos hsmooth hbdd xInit
  have hlb := @hlower ε ⟨hε_pos, hε_lt⟩ Ω instFin instMeas μ hprob N_c idx x xHat htrans hint
  linarith

/-- Eventual-`n` subpass non-optimality for every `p > 1 / 2` and `c > 0`: there exists a
problem-independent threshold `N₀ ≥ 1` above which no real Hilbert space `H` and no uniform
`L`-smooth `n`-component finite-sum problem can satisfy a `c * n ^ p * L * Δ / ε²` lower bound
in the subpass regime `ε² ≤ L Δ / √n`. -/
theorem thm_non_optimality_subpass_eventually {L p c : ℝ} (hL : 0 < L) (hp : 1 / 2 < p)
    (hc : 0 < c) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀, ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H],
      ¬ ∃ (f : Fin n → H → ℝ) (g : Fin n → H → H) (xInit : H) (ε : ℝ),
        0 < ε ∧
        (∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i)) ∧
        BddBelow (Set.range (TauCeti.finiteSumObj f)) ∧
        0 < TauCeti.finiteSumObj f xInit - sInf (Set.range (TauCeti.finiteSumObj f)) ∧
        ε ^ 2 ≤ L * (TauCeti.finiteSumObj f xInit - sInf (Set.range (TauCeti.finiteSumObj f))) /
          Real.sqrt (n : ℝ) ∧
        ∀ (N_c : ℕ) (idx : ℕ → Fin n) (x : ℕ → H) (xHat : H),
          IsFirstOrderTranscriptFrom g xInit idx x xHat N_c →
          ‖TauCeti.finiteSumGrad g xHat‖ ≤ ε →
          c * (n : ℝ) ^ p * L *
            (TauCeti.finiteSumObj f xInit - sInf (Set.range (TauCeti.finiteSumObj f))) / ε ^ 2 ≤
            (N_c : ℝ) := by
  obtain ⟨N₀, hN₀, hgt⟩ := exists_threshold_rpow_gt hp hc 29
  exact ⟨N₀, hN₀, fun n hn _ _ _ ↦
    thm_non_optimality_subpass (lt_of_lt_of_le zero_lt_one (hN₀.trans hn)) hL (hgt n hn)⟩

/-- Eventual-`n` small-`ε` non-optimality for every `p > 1 / 2` and `c > 0`: there exists a
problem-independent threshold `N₀ ≥ 1` above which no real Hilbert space `H` and no uniform
`L`-smooth `n`-component finite-sum problem can satisfy a `c * n ^ p * L * Δ / ε²` lower bound
for all `ε ∈ (0, ε₀)`. -/
theorem thm_non_optimality_asymptotic_eventually {L p c : ℝ} (hL : 0 < L) (hp : 1 / 2 < p)
    (hc : 0 < c) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀, ∀ {ε₀ : ℝ}, 0 < ε₀ →
      ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H],
      ¬ ∃ (f : Fin n → H → ℝ) (g : Fin n → H → H) (xInit : H),
        (∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i)) ∧
        BddBelow (Set.range (TauCeti.finiteSumObj f)) ∧
        0 < TauCeti.finiteSumObj f xInit - sInf (Set.range (TauCeti.finiteSumObj f)) ∧
        ∀ ε ∈ Set.Ioo 0 ε₀, ∀ (N_c : ℕ) (idx : ℕ → Fin n) (x : ℕ → H) (xHat : H),
          IsFirstOrderTranscriptFrom g xInit idx x xHat N_c →
          ‖TauCeti.finiteSumGrad g xHat‖ ≤ ε →
          c * (n : ℝ) ^ p * L *
            (TauCeti.finiteSumObj f xInit - sInf (Set.range (TauCeti.finiteSumObj f))) / ε ^ 2 ≤
            (N_c : ℝ) := by
  obtain ⟨N₀, hN₀, hgt⟩ := exists_threshold_rpow_gt hp hc 20
  exact ⟨N₀, hN₀, fun n hn _ hε₀ _ _ _ ↦
    thm_non_optimality_asymptotic (lt_of_lt_of_le zero_lt_one (hN₀.trans hn)) hL hε₀ (hgt n hn)⟩

end NonOptimality

end Papers.arxiv_2502_14648

end
