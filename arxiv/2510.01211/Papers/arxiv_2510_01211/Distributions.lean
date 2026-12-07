module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaetano Agazzotti, Jean-Philippe Aguilar,
   "Fast and explicit European option pricing under tempered stable processes", arXiv:2510.01211
   (v2), https://arxiv.org/abs/2510.01211. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01211.OneSidedDistributions

import PaperLib.Probability.Density.Convolution
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Double-Sided Tempered Stable Distributions, Continuity, and Particular Cases

Formalization of Sections 2.2.2, 2.3, and 2.4 (`sections/2_ts_distributions.tex`) of Agazzotti
and Aguilar (`arXiv:2510.01211v2`) under standard Lean axioms, building on the one-sided tempered
stable theory and cosine integral bounds in `Papers.arxiv_2510_01211.OneSidedDistributions`:

- **Double-sided tempered stable laws** (`tsMeasure`, `tsProcess`, `tsDensity`): convolution
  construction, sign-reflection parameter swap, closed-form characteristic function across all
  $t > 0$, difference-of-subordinators Lévy process realization on a product Poisson random
  measure space, and everywhere equality of `tsDensity` with both the half-line and full-line
  density convolution integrals.
- **Pointwise continuity of tempered stable densities** (`tendsto_tsDensity_of_tendsto_beta`):
  dominated Fourier-inversion convergence of double-sided tempered stable densities as
  $(\beta_n^+, \beta_n^-) \to (\beta_+, \beta_-) \in (0, 1)^2$.
- **Particular cases** (`kobolMeasure`, `cgmyMeasure`, `bgMeasure`, `vgMeasure`): KoBoL, CGMY,
  Bilateral Gamma, and Variance Gamma specializations with bridges to canonical `PaperLib`
  carriers.

## Main declarations

- `Papers.arxiv_2510_01211.tsMeasure`, `Papers.arxiv_2510_01211.tsProcess`,
  `Papers.arxiv_2510_01211.tsDensity`
- `Papers.arxiv_2510_01211.hasLaw_sub_tsMeasure`,
  `Papers.arxiv_2510_01211.tsMeasure_map_neg`,
  `Papers.arxiv_2510_01211.charFun_tsMeasure`,
  `Papers.arxiv_2510_01211.charFun_tsMeasure_time`,
  `Papers.arxiv_2510_01211.isLevyProcess_tsProcess`,
  `Papers.arxiv_2510_01211.hasLaw_tsProcess_sub`,
  `Papers.arxiv_2510_01211.tsMeasure_eq_withDensity`,
  `Papers.arxiv_2510_01211.tsDensity_eq_integral_Ioi`,
  `Papers.arxiv_2510_01211.tsDensity_neg`
- `Papers.arxiv_2510_01211.tendsto_tsDensity_of_tendsto_beta`
- `Papers.arxiv_2510_01211.kobolMeasure`, `Papers.arxiv_2510_01211.cgmyMeasure`,
  `Papers.arxiv_2510_01211.bgMeasure`, `Papers.arxiv_2510_01211.charFun_bgMeasure`,
  `Papers.arxiv_2510_01211.charFun_bgMeasure_ne_source_typo`,
  `Papers.arxiv_2510_01211.vgMeasure`

## Source correspondence

- `sections/2_ts_distributions.tex`: `\label{TS_def}`, `\label{eq:char_BG}`.

## Formalization Notes

- In `sections/2_ts_distributions.tex` (`\eqref{eq:char_BG}`, line 370, `arXiv:2510.01211v2`), the
  displayed bilateral gamma characteristic function prints $(\lambda_- / (\lambda_+ + \mathrm{i}
  u))^{\alpha_-}$ in the second factor rather than $(\lambda_- / (\lambda_- + \mathrm{i}
  u))^{\alpha_-}$. `charFun_bgMeasure` establishes the true formula, and
  `charFun_bgMeasure_ne_source_typo` exhibits a concrete counterexample at
  $(\alpha_+, \lambda_+, \alpha_-, \lambda_-, u) = (1, 2, 1, 1, 1)$.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_01211

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Real Topology

local instance instSigmaFiniteTsPlusLevyMeasureDist (α β lam : ℝ) :
    SigmaFinite (tsPlusLevyMeasure α β lam) :=
  sigmaFinite_tsPlusLevyMeasure α β lam

private lemma charFun_map_neg (μ : Measure ℝ) (u : ℝ) :
    charFun (μ.map Neg.neg) u = charFun μ (-u) := by
  rw [charFun_apply_real, charFun_apply_real,
    integral_map measurable_neg.aemeasurable (by fun_prop)]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ congrArg Complex.exp (by push_cast; ring))

/-! ### Part 5: Double-sided tempered stable distributions, processes, and convolution density -/

/-- Double-sided tempered stable probability distribution $\mathrm{TS}(\alpha_+, \beta_+,
\lambda_+, \alpha_-, \beta_-, \lambda_-) = \mathrm{TS}_+(\alpha_+, \beta_+, \lambda_+) \star
\mathrm{TS}_-(\alpha_-, \beta_-, \lambda_-)$. -/
def tsMeasure (αPos βPos lamPos αNeg βNeg lamNeg : ℝ) : Measure ℝ :=
  tsPlusMeasure αPos βPos lamPos ∗ tsMinusMeasure αNeg βNeg lamNeg

theorem tsMeasure_def (αPos βPos lamPos αNeg βNeg lamNeg : ℝ) :
    tsMeasure αPos βPos lamPos αNeg βNeg lamNeg =
      tsPlusMeasure αPos βPos lamPos ∗ tsMinusMeasure αNeg βNeg lamNeg := by rfl

private lemma isFiniteMeasure_tsPlusMeasure_all (α β lam : ℝ) :
    IsFiniteMeasure (tsPlusMeasure α β lam) := by
  by_cases hp : 0 < α ∧ 0 ≤ β ∧ β < 1 ∧ 0 < lam
  · have : IsProbabilityMeasure (tsPlusMeasure α β lam) :=
      isProbabilityMeasure_tsPlusMeasure hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
    infer_instance
  · rw [tsPlusMeasure_def, ite_eq_right_iff.mpr fun h ↦ absurd h hp]
    infer_instance

private lemma isFiniteMeasure_tsMeasure_all (αPos βPos lamPos αNeg βNeg lamNeg : ℝ) :
    IsFiniteMeasure (tsMeasure αPos βPos lamPos αNeg βNeg lamNeg) := by
  have : IsFiniteMeasure (tsPlusMeasure αPos βPos lamPos) :=
    isFiniteMeasure_tsPlusMeasure_all αPos βPos lamPos
  have : IsFiniteMeasure (tsPlusMeasure αNeg βNeg lamNeg) :=
    isFiniteMeasure_tsPlusMeasure_all αNeg βNeg lamNeg
  have : IsFiniteMeasure (tsMinusMeasure αNeg βNeg lamNeg) := by
    rw [tsMinusMeasure_def]; infer_instance
  rw [tsMeasure_def, Measure.conv]
  infer_instance

/-- For $\alpha_\pm > 0$, $0 \le \beta_\pm < 1$, and $\lambda_\pm > 0$,
`tsMeasure αPos βPos lamPos αNeg βNeg lamNeg` is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_tsMeasure {αPos βPos lamPos αNeg βNeg lamNeg : ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 ≤ βPos) (hβPos1 : βPos < 1) (hlamPos : 0 < lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 ≤ βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg) :
    IsProbabilityMeasure (tsMeasure αPos βPos lamPos αNeg βNeg lamNeg) := by
  have : IsProbabilityMeasure (tsPlusMeasure αPos βPos lamPos) :=
    isProbabilityMeasure_tsPlusMeasure hαPos hβPos0 hβPos1 hlamPos
  have : IsProbabilityMeasure (tsMinusMeasure αNeg βNeg lamNeg) :=
    isProbabilityMeasure_tsMinusMeasure hαNeg hβNeg0 hβNeg1 hlamNeg
  rw [tsMeasure_def, Measure.conv]
  exact (Measure.isProbabilityMeasure_map_iff measurable_add.aemeasurable).mpr inferInstance

/-- If $Y \sim \mathrm{TS}_+(\alpha_+, \beta_+, \lambda_+)$ and $Z \sim \mathrm{TS}_+(\alpha_-,
\beta_-, \lambda_-)$ are independent, then $Y - Z \sim \mathrm{TS}(\alpha_+, \beta_+, \lambda_+,
\alpha_-, \beta_-, \lambda_-)$. -/
theorem hasLaw_sub_tsMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y Z : Ω → ℝ}
    {αPos βPos lamPos αNeg βNeg lamNeg : ℝ} (hαPos : 0 < αPos) (hβPos0 : 0 ≤ βPos)
    (hβPos1 : βPos < 1) (hlamPos : 0 < lamPos) (hαNeg : 0 < αNeg) (hβNeg0 : 0 ≤ βNeg)
    (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg)
    (hY : HasLaw Y (tsPlusMeasure αPos βPos lamPos) P)
    (hZ : HasLaw Z (tsPlusMeasure αNeg βNeg lamNeg) P) (hYZ : IndepFun Y Z P) :
    HasLaw (fun ω ↦ Y ω - Z ω) (tsMeasure αPos βPos lamPos αNeg βNeg lamNeg) P := by
  have : IsProbabilityMeasure (tsPlusMeasure αPos βPos lamPos) :=
    isProbabilityMeasure_tsPlusMeasure hαPos hβPos0 hβPos1 hlamPos
  have : IsProbabilityMeasure (tsMinusMeasure αNeg βNeg lamNeg) :=
    isProbabilityMeasure_tsMinusMeasure hαNeg hβNeg0 hβNeg1 hlamNeg
  have hnegZ : HasLaw (fun ω ↦ -Z ω) (tsMinusMeasure αNeg βNeg lamNeg) P :=
    (hasLaw_tsMinusMeasure_iff_neg_hasLaw_tsPlusMeasure αNeg βNeg lamNeg).mpr
      (by simpa using hZ)
  have hind : IndepFun Y (fun ω ↦ -Z ω) P := hYZ.comp measurable_id measurable_neg
  simpa [sub_eq_add_neg, tsMeasure_def] using hind.hasLaw_fun_add hY hnegZ

/-- Pushforward of `tsMeasure` under negation swaps the positive and negative parameter triples
for all $\alpha_\pm > 0$, $0 \le \beta_\pm < 1$, and $\lambda_\pm > 0$. -/
theorem tsMeasure_map_neg {αPos βPos lamPos αNeg βNeg lamNeg : ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 ≤ βPos) (hβPos1 : βPos < 1) (hlamPos : 0 < lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 ≤ βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg) :
    (tsMeasure αPos βPos lamPos αNeg βNeg lamNeg).map Neg.neg =
      tsMeasure αNeg βNeg lamNeg αPos βPos lamPos := by
  have : IsProbabilityMeasure (tsPlusMeasure αPos βPos lamPos) :=
    isProbabilityMeasure_tsPlusMeasure hαPos hβPos0 hβPos1 hlamPos
  have : IsProbabilityMeasure (tsMinusMeasure αPos βPos lamPos) :=
    isProbabilityMeasure_tsMinusMeasure hαPos hβPos0 hβPos1 hlamPos
  have : IsProbabilityMeasure (tsPlusMeasure αNeg βNeg lamNeg) :=
    isProbabilityMeasure_tsPlusMeasure hαNeg hβNeg0 hβNeg1 hlamNeg
  have : IsProbabilityMeasure (tsMinusMeasure αNeg βNeg lamNeg) :=
    isProbabilityMeasure_tsMinusMeasure hαNeg hβNeg0 hβNeg1 hlamNeg
  have : IsProbabilityMeasure (tsMeasure αPos βPos lamPos αNeg βNeg lamNeg) :=
    isProbabilityMeasure_tsMeasure hαPos hβPos0 hβPos1 hlamPos hαNeg hβNeg0 hβNeg1 hlamNeg
  have : IsProbabilityMeasure
      ((tsMeasure αPos βPos lamPos αNeg βNeg lamNeg).map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (tsMeasure αNeg βNeg lamNeg αPos βPos lamPos) :=
    isProbabilityMeasure_tsMeasure hαNeg hβNeg0 hβNeg1 hlamNeg hαPos hβPos0 hβPos1 hlamPos
  refine Measure.ext_of_charFun <| funext fun u ↦ ?_
  rw [charFun_map_neg, tsMeasure_def, tsMeasure_def, charFun_conv, charFun_conv,
    tsMinusMeasure_def, tsMinusMeasure_def, charFun_map_neg, charFun_map_neg, neg_neg, mul_comm]

/-- Reflection identity for the characteristic function of `tsMeasure` across all
$0 \le \beta_\pm < 1$. -/
theorem charFun_tsMeasure_neg {αPos βPos lamPos αNeg βNeg lamNeg : ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 ≤ βPos) (hβPos1 : βPos < 1) (hlamPos : 0 < lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 ≤ βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg) (u : ℝ) :
    charFun (tsMeasure αPos βPos lamPos αNeg βNeg lamNeg) (-u) =
      charFun (tsMeasure αNeg βNeg lamNeg αPos βPos lamPos) u := by
  rw [← charFun_map_neg,
    tsMeasure_map_neg hαPos hβPos0 hβPos1 hlamPos hαNeg hβNeg0 hβNeg1 hlamNeg]

/-- Closed-form characteristic function of `tsMeasure` for $0 < \beta_\pm < 1$. -/
theorem charFun_tsMeasure {αPos βPos lamPos αNeg βNeg lamNeg : ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 < βPos) (hβPos1 : βPos < 1) (hlamPos : 0 < lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 < βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg) (u : ℝ) :
    charFun (tsMeasure αPos βPos lamPos αNeg βNeg lamNeg) u =
      Complex.exp ((αPos : ℂ) * Complex.Gamma (-(βPos : ℂ)) *
          (((lamPos : ℂ) - Complex.I * u) ^ (βPos : ℂ) - (lamPos : ℂ) ^ (βPos : ℂ)) +
        (αNeg : ℂ) * Complex.Gamma (-(βNeg : ℂ)) *
          (((lamNeg : ℂ) + Complex.I * u) ^ (βNeg : ℂ) - (lamNeg : ℂ) ^ (βNeg : ℂ))) := by
  have : IsProbabilityMeasure (tsPlusMeasure αPos βPos lamPos) :=
    isProbabilityMeasure_tsPlusMeasure hαPos hβPos0.le hβPos1 hlamPos
  have : IsProbabilityMeasure (tsMinusMeasure αNeg βNeg lamNeg) :=
    isProbabilityMeasure_tsMinusMeasure hαNeg hβNeg0.le hβNeg1 hlamNeg
  rw [tsMeasure_def, charFun_conv, charFun_tsPlusMeasure hαPos hβPos0 hβPos1 hlamPos u,
    charFun_tsMinusMeasure hαNeg hβNeg0 hβNeg1 hlamNeg u, ← Complex.exp_add]

/-- Closed-form characteristic function of the time-$t$ double-sided tempered stable law
`tsMeasure (αPos * t) βPos lamPos (αNeg * t) βNeg lamNeg` for $0 < \beta_\pm < 1$ and $t > 0$. -/
theorem charFun_tsMeasure_time {αPos βPos lamPos αNeg βNeg lamNeg t : ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 < βPos) (hβPos1 : βPos < 1) (hlamPos : 0 < lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 < βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg)
    (ht : 0 < t) (u : ℝ) :
    charFun (tsMeasure (αPos * t) βPos lamPos (αNeg * t) βNeg lamNeg) u =
      Complex.exp ((t : ℂ) * (αPos : ℂ) * Complex.Gamma (-(βPos : ℂ)) *
          (((lamPos : ℂ) - Complex.I * u) ^ (βPos : ℂ) - (lamPos : ℂ) ^ (βPos : ℂ)) +
        (t : ℂ) * (αNeg : ℂ) * Complex.Gamma (-(βNeg : ℂ)) *
          (((lamNeg : ℂ) + Complex.I * u) ^ (βNeg : ℂ) - (lamNeg : ℂ) ^ (βNeg : ℂ))) := by
  rw [charFun_tsMeasure (mul_pos hαPos ht) hβPos0 hβPos1 hlamPos (mul_pos hαNeg ht) hβNeg0 hβNeg1
    hlamNeg u]
  push_cast; ring_nf

/-- Canonical double-sided tempered stable Lévy process $X_t(p_1, p_2) = Y_t(p_1) - Z_t(p_2)$
realized as the difference of two independent tempered stable subordinators on the product of
their Poisson random measure spaces. -/
def tsProcess (αPos βPos lamPos αNeg βNeg lamNeg : ℝ) (t : ℝ)
    (p : Measure (ℝ × ℝ) × Measure (ℝ × ℝ)) : ℝ :=
  tsPlusProcess αPos βPos lamPos t p.1 - tsPlusProcess αNeg βNeg lamNeg t p.2

theorem tsProcess_def (αPos βPos lamPos αNeg βNeg lamNeg t : ℝ)
    (p : Measure (ℝ × ℝ) × Measure (ℝ × ℝ)) :
    tsProcess αPos βPos lamPos αNeg βNeg lamNeg t p =
      tsPlusProcess αPos βPos lamPos t p.1 - tsPlusProcess αNeg βNeg lamNeg t p.2 := by rfl

/-- `tsProcess` is a càdlàg Lévy process with independent stationary increments on the product
Poisson random measure space. -/
theorem isLevyProcess_tsProcess {αPos βPos lamPos αNeg βNeg lamNeg : ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 ≤ βPos) (hβPos1 : βPos < 1) (hlamPos : 0 < lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 ≤ βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg) :
    ProbabilityTheory.IsLevyProcess
      ((((volume.restrict (Set.Ioi (0 : ℝ))).prod
          (tsPlusLevyMeasure αPos βPos lamPos)).poissonLaw).prod
        (((volume.restrict (Set.Ioi (0 : ℝ))).prod
          (tsPlusLevyMeasure αNeg βNeg lamNeg)).poissonLaw))
      (tsProcess αPos βPos lamPos αNeg βNeg lamNeg) := by
  have h1 := (isSubordinator_tsPlusProcess hαPos hβPos0 hβPos1 hlamPos).isLevyProcess
  have h2 := ProbabilityTheory.isLevyProcess_neg
    (isSubordinator_tsPlusProcess hαNeg hβNeg0 hβNeg1 hlamNeg).isLevyProcess
  rw [show tsProcess αPos βPos lamPos αNeg βNeg lamNeg =
      fun t p ↦ tsPlusProcess αPos βPos lamPos t p.1 +
        (-tsPlusProcess αNeg βNeg lamNeg) t p.2 by
    ext t p; simp [tsProcess_def, sub_eq_add_neg]]
  exact ProbabilityTheory.isLevyProcess_prod_add h1 h2

/-- Increment law of `tsProcess`: for $0 \le s < t$, $X_t - X_s$ has law
`tsMeasure (αPos * (t - s)) βPos lamPos (αNeg * (t - s)) βNeg lamNeg`. -/
theorem hasLaw_tsProcess_sub {αPos βPos lamPos αNeg βNeg lamNeg s t : ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 ≤ βPos) (hβPos1 : βPos < 1) (hlamPos : 0 < lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 ≤ βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg)
    (hs : 0 ≤ s) (hst : s < t) :
    HasLaw (fun p ↦ tsProcess αPos βPos lamPos αNeg βNeg lamNeg t p -
        tsProcess αPos βPos lamPos αNeg βNeg lamNeg s p)
      (tsMeasure (αPos * (t - s)) βPos lamPos (αNeg * (t - s)) βNeg lamNeg)
      ((((volume.restrict (Set.Ioi (0 : ℝ))).prod
          (tsPlusLevyMeasure αPos βPos lamPos)).poissonLaw).prod
        (((volume.restrict (Set.Ioi (0 : ℝ))).prod
          (tsPlusLevyMeasure αNeg βNeg lamNeg)).poissonLaw)) := by
  let P₁ := ((volume.restrict (Set.Ioi (0 : ℝ))).prod
    (tsPlusLevyMeasure αPos βPos lamPos)).poissonLaw
  let P₂ := ((volume.restrict (Set.Ioi (0 : ℝ))).prod
    (tsPlusLevyMeasure αNeg βNeg lamNeg)).poissonLaw
  have hsub₁ := (isSubordinator_tsPlusProcess hαPos hβPos0 hβPos1 hlamPos).isLevyProcess
  have hsub₂ := (isSubordinator_tsPlusProcess hαNeg hβNeg0 hβNeg1 hlamNeg).isLevyProcess
  have hY : HasLaw (fun p : Measure (ℝ × ℝ) × Measure (ℝ × ℝ) ↦
      tsPlusProcess αPos βPos lamPos t p.1 - tsPlusProcess αPos βPos lamPos s p.1)
      (tsPlusMeasure (αPos * (t - s)) βPos lamPos) (P₁.prod P₂) :=
    (hasLaw_tsPlusProcess_sub hαPos hβPos0 hβPos1 hlamPos hs hst).comp
      (MeasureTheory.measurePreserving_fst (μ := P₁) (ν := P₂)).hasLaw
  have hZ : HasLaw (fun p : Measure (ℝ × ℝ) × Measure (ℝ × ℝ) ↦
      tsPlusProcess αNeg βNeg lamNeg t p.2 - tsPlusProcess αNeg βNeg lamNeg s p.2)
      (tsPlusMeasure (αNeg * (t - s)) βNeg lamNeg) (P₁.prod P₂) :=
    (hasLaw_tsPlusProcess_sub hαNeg hβNeg0 hβNeg1 hlamNeg hs hst).comp
      (MeasureTheory.measurePreserving_snd (μ := P₁) (ν := P₂)).hasLaw
  have hind : IndepFun (fun p : Measure (ℝ × ℝ) × Measure (ℝ × ℝ) ↦
        tsPlusProcess αPos βPos lamPos t p.1 - tsPlusProcess αPos βPos lamPos s p.1)
      (fun p ↦ tsPlusProcess αNeg βNeg lamNeg t p.2 - tsPlusProcess αNeg βNeg lamNeg s p.2)
      (P₁.prod P₂) :=
    indepFun_prod ((hsub₁.measurable_eval (hs.trans hst.le)).sub (hsub₁.measurable_eval hs))
      ((hsub₂.measurable_eval (hs.trans hst.le)).sub (hsub₂.measurable_eval hs))
  have hdiff := hasLaw_sub_tsMeasure (mul_pos hαPos (sub_pos.mpr hst)) hβPos0 hβPos1 hlamPos
    (mul_pos hαNeg (sub_pos.mpr hst)) hβNeg0 hβNeg1 hlamNeg hY hZ hind
  exact hdiff.congr (ae_of_all _ fun p ↦ by simp only [tsProcess_def]; ring)

/-- Pointwise stretched-exponential upper bound on the modulus of `charFun (tsMeasure ...)` for
$0 < \beta_\pm < 1$. -/
theorem norm_charFun_tsMeasure_le {αPos βPos lamPos αNeg βNeg lamNeg : ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 < βPos) (hβPos1 : βPos < 1) (hlamPos : 0 < lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 < βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg) (u : ℝ) :
    ‖charFun (tsMeasure αPos βPos lamPos αNeg βNeg lamNeg) u‖ ≤
      Real.exp (αPos * tsCosineBound βPos lamPos u + αNeg * tsCosineBound βNeg lamNeg u) := by
  have : IsProbabilityMeasure (tsPlusMeasure αPos βPos lamPos) :=
    isProbabilityMeasure_tsPlusMeasure hαPos hβPos0.le hβPos1 hlamPos
  have : IsProbabilityMeasure (tsMinusMeasure αNeg βNeg lamNeg) :=
    isProbabilityMeasure_tsMinusMeasure hαNeg hβNeg0.le hβNeg1 hlamNeg
  have hneg : tsCosineBound βNeg lamNeg (-u) = tsCosineBound βNeg lamNeg u := by
    simp [tsCosineBound_def, abs_neg]
  rw [tsMeasure_def, charFun_conv, norm_mul, tsMinusMeasure_def, charFun_map_neg, Real.exp_add]
  exact mul_le_mul (norm_charFun_tsPlusMeasure_le hαPos hβPos0 hβPos1 hlamPos u)
    (hneg ▸ norm_charFun_tsPlusMeasure_le hαNeg hβNeg0 hβNeg1 hlamNeg (-u))
    (norm_nonneg _) (Real.exp_nonneg _)

/-- Integrability of `charFun (tsMeasure αPos βPos lamPos αNeg βNeg lamNeg)` on $\mathbb{R}$ for
$0 < \beta_\pm < 1$. -/
theorem integrable_charFun_tsMeasure {αPos βPos lamPos αNeg βNeg lamNeg : ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 < βPos) (hβPos1 : βPos < 1) (hlamPos : 0 < lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 < βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg) :
    Integrable (charFun (tsMeasure αPos βPos lamPos αNeg βNeg lamNeg)) := by
  have : IsProbabilityMeasure (tsMeasure αPos βPos lamPos αNeg βNeg lamNeg) :=
    isProbabilityMeasure_tsMeasure hαPos hβPos0.le hβPos1 hlamPos hαNeg hβNeg0.le hβNeg1
      hlamNeg
  refine (integrable_exp_mul_tsCosineBound hαPos hβPos0 (by linarith) lamPos).mono'
    MeasureTheory.continuous_charFun.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
  exact (norm_charFun_tsMeasure_le hαPos hβPos0 hβPos1 hlamPos hαNeg hβNeg0 hβNeg1 hlamNeg u).trans
    (Real.exp_le_exp.mpr (by
      linarith [mul_nonpos_of_nonneg_of_nonpos hαNeg.le
        (tsCosineBound_nonpos (β := βNeg) (by linarith) lamNeg u)]))

/-- Probability density function $f_{\mathrm{TS}}(x; \alpha_+, \beta_+, \lambda_+, \alpha_-,
\beta_-, \lambda_-)$ of `tsMeasure`, given by the inverse-Fourier density `charFunDensity` when
$\beta_+ \ne 0$ and $\beta_- \ne 0$, and by the half-line density convolution integral when
$\beta_+ = 0$ or $\beta_- = 0$. -/
def tsDensity (αPos βPos lamPos αNeg βNeg lamNeg x : ℝ) : ℝ :=
  if βPos = 0 ∨ βNeg = 0 then
    ∫ y in Set.Ioi (0 : ℝ),
      tsPlusDensity αPos βPos lamPos (x + y) * tsPlusDensity αNeg βNeg lamNeg y
  else
    (tsMeasure αPos βPos lamPos αNeg βNeg lamNeg).charFunDensity x

theorem tsDensity_def (αPos βPos lamPos αNeg βNeg lamNeg x : ℝ) :
    tsDensity αPos βPos lamPos αNeg βNeg lamNeg x =
      if βPos = 0 ∨ βNeg = 0 then
        ∫ y in Set.Ioi (0 : ℝ),
          tsPlusDensity αPos βPos lamPos (x + y) * tsPlusDensity αNeg βNeg lamNeg y
      else
        (tsMeasure αPos βPos lamPos αNeg βNeg lamNeg).charFunDensity x := by rfl

theorem tsDensity_of_pos_beta {βPos βNeg : ℝ} (hβPos : 0 < βPos) (hβNeg : 0 < βNeg)
    (αPos lamPos αNeg lamNeg x : ℝ) :
    tsDensity αPos βPos lamPos αNeg βNeg lamNeg x =
      (tsMeasure αPos βPos lamPos αNeg βNeg lamNeg).charFunDensity x :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hβPos.ne', hβNeg.ne'⟩)

/-- Measurability of `tsDensity αPos βPos lamPos αNeg βNeg lamNeg`. -/
@[fun_prop] theorem measurable_tsDensity (αPos βPos lamPos αNeg βNeg lamNeg : ℝ) :
    Measurable (tsDensity αPos βPos lamPos αNeg βNeg lamNeg) := by
  by_cases h0 : βPos = 0 ∨ βNeg = 0
  · rw [show tsDensity αPos βPos lamPos αNeg βNeg lamNeg = fun x : ℝ ↦
        ∫ y in Set.Ioi (0 : ℝ),
          tsPlusDensity αPos βPos lamPos (x + y) * tsPlusDensity αNeg βNeg lamNeg y by
      ext x; rw [tsDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd h0 h]]
    have hm : Measurable (uncurry fun x y : ℝ ↦
        tsPlusDensity αPos βPos lamPos (x + y) * tsPlusDensity αNeg βNeg lamNeg y) :=
      ((measurable_tsPlusDensity αPos βPos lamPos).comp
        (measurable_fst.add measurable_snd)).mul
        ((measurable_tsPlusDensity αNeg βNeg lamNeg).comp measurable_snd)
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  · rw [show tsDensity αPos βPos lamPos αNeg βNeg lamNeg =
        (tsMeasure αPos βPos lamPos αNeg βNeg lamNeg).charFunDensity by
      ext x; rw [tsDensity_def, ite_eq_right_iff.mpr fun h ↦ absurd h h0]]
    have : IsFiniteMeasure (tsMeasure αPos βPos lamPos αNeg βNeg lamNeg) :=
      isFiniteMeasure_tsMeasure_all αPos βPos lamPos αNeg βNeg lamNeg
    exact Measure.continuous_charFunDensity.measurable

private lemma tsMeasure_eq_withDensity_conv_integral {αPos βPos lamPos αNeg βNeg lamNeg : ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 ≤ βPos) (hβPos1 : βPos < 1) (hlamPos : 0 < lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 ≤ βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg) :
    tsMeasure αPos βPos lamPos αNeg βNeg lamNeg =
      volume.withDensity fun x ↦ ENNReal.ofReal
        (∫ y in Set.Ioi (0 : ℝ),
          tsPlusDensity αPos βPos lamPos (x + y) * tsPlusDensity αNeg βNeg lamNeg y) := by
  let p := tsPlusDensity αPos βPos lamPos
  let q := tsPlusDensity αNeg βNeg lamNeg
  have hp_meas : Measurable p := measurable_tsPlusDensity αPos βPos lamPos
  have hq_meas : Measurable q := measurable_tsPlusDensity αNeg βNeg lamNeg
  have hp_nn : ∀ z, 0 ≤ p z := tsPlusDensity_nonneg hαPos hβPos0 hβPos1 hlamPos
  have hq_nn : ∀ z, 0 ≤ q z := tsPlusDensity_nonneg hαNeg hβNeg0 hβNeg1 hlamNeg
  have hp_int : Integrable p := integrable_tsPlusDensity hαPos hβPos0 hβPos1 hlamPos
  have hq_int : Integrable q := integrable_tsPlusDensity hαNeg hβNeg0 hβNeg1 hlamNeg
  rw [tsMeasure_def, tsPlusMeasure_eq_withDensity hαPos hβPos0 hβPos1 hlamPos,
    tsMinusMeasure_def, tsPlusMeasure_eq_withDensity hαNeg hβNeg0 hβNeg1 hlamNeg,
    ProbabilityTheory.conv_withDensity_measure_eq hp_meas.ennreal_ofReal.aemeasurable _]
  have hton : ∫⁻ x, ∫⁻ y, ‖p (x + y) * q y‖ₑ ∂volume ∂volume < ∞ := by
    have hm : Measurable (uncurry fun x y : ℝ ↦ ‖p (x + y) * q y‖ₑ) :=
      ((hp_meas.comp (measurable_fst.add measurable_snd)).mul (hq_meas.comp measurable_snd)).eNorm
    rw [lintegral_lintegral_swap hm.aemeasurable]
    simp_rw [eNorm_mul]
    rw [lintegral_congr fun y ↦ by
        rw [lintegral_mul_const _ (by fun_prop : Measurable fun x : ℝ ↦ ‖p (x + y)‖ₑ),
          lintegral_add_right_eq_self (fun z ↦ ‖p z‖ₑ)],
      lintegral_const_mul _ hq_meas.eNorm]
    exact ENNReal.mul_lt_top hp_int.2 hq_int.2
  have hae_fin : ∀ᵐ x ∂volume, ∫⁻ y, ‖p (x + y) * q y‖ₑ ∂volume < ∞ :=
    ae_lt_top (((hp_meas.comp (measurable_fst.add measurable_snd)).mul
      (hq_meas.comp measurable_snd)).eNorm.lintegral_prod_right) hton.ne
  refine withDensity_congr_ae (hae_fin.mono fun x hx ↦ ?_)
  have hx_int : IntegrableOn (fun y ↦ p (x + y) * q y) (Ioi 0) :=
    Integrable.integrableOn ⟨((hp_meas.comp (measurable_const.add measurable_id)).mul
      hq_meas).aestronglyMeasurable, hx⟩
  dsimp only
  rw [lintegral_map (by fun_prop) measurable_neg,
    lintegral_withDensity_eq_lintegral_mul volume hq_meas.ennreal_ofReal (by fun_prop),
    ofReal_integral_eq_lintegral_ofReal hx_int (ae_of_all _ fun y ↦ mul_nonneg (hp_nn _) (hq_nn _)),
    ← lintegral_add_compl _ (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ))), compl_Ioi]
  have hcompl : ∫⁻ y in Iic (0 : ℝ),
      ((fun y ↦ ENNReal.ofReal (q y)) * fun y ↦ ENNReal.ofReal (p (x - -y))) y = 0 := by
    rw [← Iio_union_right,
      lintegral_union (measurableSet_singleton 0)
        (disjoint_singleton_right.mpr (show (0 : ℝ) ∉ Iio 0 from not_lt.mpr le_rfl)),
      setLIntegral_measure_zero _ _ (measure_singleton 0), add_zero]
    exact (setLIntegral_congr_fun measurableSet_Iio fun y hy ↦ by
      simp [q, tsPlusDensity_eq_zero_of_neg hαNeg hβNeg0 hβNeg1 hlamNeg hy]).trans lintegral_zero
  rw [hcompl, add_zero]
  exact setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by
    simp only [Pi.mul_apply, sub_neg_eq_add, mul_comm (ENNReal.ofReal (q y)),
      ← ENNReal.ofReal_mul (hp_nn (x + y))]

/-- `tsMeasure` has Lebesgue density `tsDensity` for all $\alpha_\pm > 0$, $0 \le \beta_\pm < 1$,
and $\lambda_\pm > 0$. -/
theorem tsMeasure_eq_withDensity {αPos βPos lamPos αNeg βNeg lamNeg : ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 ≤ βPos) (hβPos1 : βPos < 1) (hlamPos : 0 < lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 ≤ βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg) :
    tsMeasure αPos βPos lamPos αNeg βNeg lamNeg =
      volume.withDensity fun x ↦
        ENNReal.ofReal (tsDensity αPos βPos lamPos αNeg βNeg lamNeg x) := by
  by_cases h0 : βPos = 0 ∨ βNeg = 0
  · simp_rw [tsDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd h0 h]
    exact tsMeasure_eq_withDensity_conv_integral hαPos hβPos0 hβPos1 hlamPos hαNeg hβNeg0 hβNeg1
      hlamNeg
  · push Not at h0
    have hβPos := lt_of_le_of_ne hβPos0 h0.1.symm
    have hβNeg := lt_of_le_of_ne hβNeg0 h0.2.symm
    have : IsProbabilityMeasure (tsMeasure αPos βPos lamPos αNeg βNeg lamNeg) :=
      isProbabilityMeasure_tsMeasure hαPos hβPos0 hβPos1 hlamPos hαNeg hβNeg0 hβNeg1 hlamNeg
    simp_rw [tsDensity_of_pos_beta hβPos hβNeg]
    exact Measure.eq_withDensity_charFunDensity
      (integrable_charFun_tsMeasure hαPos hβPos hβPos1 hlamPos hαNeg hβNeg hβNeg1 hlamNeg)

/-- Continuity of `tsDensity` on $\mathbb{R}$ when $0 < \beta_+ < 1$ and $0 < \beta_- < 1$. -/
theorem continuous_tsDensity {αPos βPos lamPos αNeg βNeg lamNeg : ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 < βPos) (hβPos1 : βPos < 1) (hlamPos : 0 < lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 < βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg) :
    Continuous (tsDensity αPos βPos lamPos αNeg βNeg lamNeg) := by
  have : IsProbabilityMeasure (tsMeasure αPos βPos lamPos αNeg βNeg lamNeg) :=
    isProbabilityMeasure_tsMeasure hαPos hβPos0.le hβPos1 hlamPos hαNeg hβNeg0.le hβNeg1
      hlamNeg
  rw [show tsDensity αPos βPos lamPos αNeg βNeg lamNeg =
      (tsMeasure αPos βPos lamPos αNeg βNeg lamNeg).charFunDensity by
    ext x; exact tsDensity_of_pos_beta hβPos0 hβNeg0 αPos lamPos αNeg lamNeg x]
  exact Measure.continuous_charFunDensity

/-- Pointwise nonnegativity of `tsDensity`. -/
theorem tsDensity_nonneg {αPos βPos lamPos αNeg βNeg lamNeg : ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 ≤ βPos) (hβPos1 : βPos < 1) (hlamPos : 0 < lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 ≤ βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg) (x : ℝ) :
    0 ≤ tsDensity αPos βPos lamPos αNeg βNeg lamNeg x := by
  rw [tsDensity_def]; split_ifs with h0
  · exact integral_nonneg fun y ↦ mul_nonneg (tsPlusDensity_nonneg hαPos hβPos0 hβPos1 hlamPos _)
      (tsPlusDensity_nonneg hαNeg hβNeg0 hβNeg1 hlamNeg _)
  · have : IsProbabilityMeasure (tsMeasure αPos βPos lamPos αNeg βNeg lamNeg) :=
      isProbabilityMeasure_tsMeasure hαPos hβPos0 hβPos1 hlamPos hαNeg hβNeg0 hβNeg1 hlamNeg
    exact Measure.charFunDensity_nonneg x

/-- Integrability of `tsDensity` on $\mathbb{R}$ for all $\alpha_\pm > 0$, $0 \le \beta_\pm < 1$,
and $\lambda_\pm > 0$. -/
theorem integrable_tsDensity {αPos βPos lamPos αNeg βNeg lamNeg : ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 ≤ βPos) (hβPos1 : βPos < 1) (hlamPos : 0 < lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 ≤ βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg) :
    Integrable (tsDensity αPos βPos lamPos αNeg βNeg lamNeg) := by
  have : IsProbabilityMeasure (tsMeasure αPos βPos lamPos αNeg βNeg lamNeg) :=
    isProbabilityMeasure_tsMeasure hαPos hβPos0 hβPos1 hlamPos hαNeg hβNeg0 hβNeg1 hlamNeg
  exact TauCeti.Probability.integrable_of_eq_withDensity
    (tsMeasure_eq_withDensity hαPos hβPos0 hβPos1 hlamPos hαNeg hβNeg0 hβNeg1 hlamNeg)
    (measurable_tsDensity αPos βPos lamPos αNeg βNeg lamNeg).aemeasurable
    (.of_forall (tsDensity_nonneg hαPos hβPos0 hβPos1 hlamPos hαNeg hβNeg0 hβNeg1 hlamNeg))

/-- Half-line density convolution identity $f_{\mathrm{TS}}(x) = \int_0^\infty
f_{\mathrm{TS}_+}(x + y; \alpha_+, \beta_+, \lambda_+)\,f_{\mathrm{TS}_+}(y; \alpha_-, \beta_-,
\lambda_-)\,dy$ holding at every $x \in \mathbb{R}$. -/
theorem tsDensity_eq_integral_Ioi {αPos βPos lamPos αNeg βNeg lamNeg : ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 ≤ βPos) (hβPos1 : βPos < 1) (hlamPos : 0 < lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 ≤ βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg) (x : ℝ) :
    tsDensity αPos βPos lamPos αNeg βNeg lamNeg x =
      ∫ y in Set.Ioi (0 : ℝ),
        tsPlusDensity αPos βPos lamPos (x + y) * tsPlusDensity αNeg βNeg lamNeg y := by
  by_cases h0 : βPos = 0 ∨ βNeg = 0
  · rw [tsDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd h0 h]
  · push Not at h0
    have hβPos := lt_of_le_of_ne hβPos0 h0.1.symm
    have hβNeg := lt_of_le_of_ne hβNeg0 h0.2.symm
    let M : ℝ := (2 * Real.pi)⁻¹ * ∫ t, ‖charFun (tsPlusMeasure αPos βPos lamPos) t‖
    have hp_cont := continuous_tsPlusDensity hαPos hβPos hβPos1 hlamPos
    have hq_cont := continuous_tsPlusDensity hαNeg hβNeg hβNeg1 hlamNeg
    have hp_le : ∀ z, tsPlusDensity αPos βPos lamPos z ≤ M := fun z ↦ by
      rw [tsPlusDensity_of_ne_zero hβPos.ne']; exact Measure.charFunDensity_le _ z
    have hconv_cont : Continuous (fun z : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ),
        tsPlusDensity αPos βPos lamPos (z + y) * tsPlusDensity αNeg βNeg lamNeg y) :=
      MeasureTheory.continuous_of_dominated
        (bound := fun y ↦ M * tsPlusDensity αNeg βNeg lamNeg y)
        (fun z ↦ ((hp_cont.comp (continuous_const.add continuous_id)).mul hq_cont)
          |>.aestronglyMeasurable)
        (fun z ↦ ae_of_all _ fun y ↦ by
          have hp0 := tsPlusDensity_nonneg hαPos hβPos0 hβPos1 hlamPos (z + y)
          have hq0 := tsPlusDensity_nonneg hαNeg hβNeg0 hβNeg1 hlamNeg y
          rw [Real.norm_of_nonneg (mul_nonneg hp0 hq0)]
          exact mul_le_mul_of_nonneg_right (hp_le (z + y)) hq0)
        (((integrable_tsPlusDensity hαNeg hβNeg0 hβNeg1 hlamNeg).const_mul M).integrableOn)
        (ae_of_all _ fun y ↦ (hp_cont.comp (continuous_id.add continuous_const)).mul
          continuous_const)
    exact congrFun (MeasureTheory.continuous_eq_of_withDensity_ofReal_eq
      (continuous_tsDensity hαPos hβPos hβPos1 hlamPos hαNeg hβNeg hβNeg1 hlamNeg) hconv_cont
      (tsDensity_nonneg hαPos hβPos0 hβPos1 hlamPos hαNeg hβNeg0 hβNeg1 hlamNeg)
      (fun z ↦ integral_nonneg fun y ↦ mul_nonneg
        (tsPlusDensity_nonneg hαPos hβPos0 hβPos1 hlamPos _)
        (tsPlusDensity_nonneg hαNeg hβNeg0 hβNeg1 hlamNeg _))
      ((tsMeasure_eq_withDensity hαPos hβPos0 hβPos1 hlamPos hαNeg hβNeg0 hβNeg1 hlamNeg).symm
        |>.trans (tsMeasure_eq_withDensity_conv_integral hαPos hβPos0 hβPos1 hlamPos hαNeg hβNeg0
          hβNeg1 hlamNeg))) x

/-- Full-line convolution representation $f_{\mathrm{TS}}(x) = \int_{\mathbb{R}}
f_{\mathrm{TS}_+}(x + y; \alpha_+, \beta_+, \lambda_+)\,f_{\mathrm{TS}_+}(y; \alpha_-, \beta_-,
\lambda_-)\,dy$. -/
theorem tsDensity_eq_integral {αPos βPos lamPos αNeg βNeg lamNeg : ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 ≤ βPos) (hβPos1 : βPos < 1) (hlamPos : 0 < lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 ≤ βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg) (x : ℝ) :
    tsDensity αPos βPos lamPos αNeg βNeg lamNeg x =
      ∫ y : ℝ,
        tsPlusDensity αPos βPos lamPos (x + y) * tsPlusDensity αNeg βNeg lamNeg y := by
  rw [tsDensity_eq_integral_Ioi hαPos hβPos0 hβPos1 hlamPos hαNeg hβNeg0 hβNeg1 hlamNeg x,
    ← integral_indicator measurableSet_Ioi]
  have hne : ∀ᵐ y : ℝ, y ≠ 0 := ae_iff.mpr (by simp)
  refine integral_congr_ae (hne.mono fun y hy ↦ ?_)
  rcases lt_or_gt_of_ne hy with hlt | hgt
  · simp [not_lt.mpr hlt.le, tsPlusDensity_eq_zero_of_neg hαNeg hβNeg0 hβNeg1 hlamNeg hlt]
  · simp [hgt]

/-- Sign-reflection parameter swap for `tsDensity` across all $0 \le \beta_\pm < 1$ and
$x \in \mathbb{R}$: $f_{\mathrm{TS}}(-x; \alpha_+, \beta_+, \lambda_+, \alpha_-, \beta_-,
\lambda_-) = f_{\mathrm{TS}}(x; \alpha_-, \beta_-, \lambda_-, \alpha_+, \beta_+, \lambda_+)$. -/
theorem tsDensity_neg {αPos βPos lamPos αNeg βNeg lamNeg : ℝ}
    (hαPos : 0 < αPos) (hβPos0 : 0 ≤ βPos) (hβPos1 : βPos < 1) (hlamPos : 0 < lamPos)
    (hαNeg : 0 < αNeg) (hβNeg0 : 0 ≤ βNeg) (hβNeg1 : βNeg < 1) (hlamNeg : 0 < lamNeg) (x : ℝ) :
    tsDensity αPos βPos lamPos αNeg βNeg lamNeg (-x) =
      tsDensity αNeg βNeg lamNeg αPos βPos lamPos x := by
  rw [tsDensity_eq_integral hαPos hβPos0 hβPos1 hlamPos hαNeg hβNeg0 hβNeg1 hlamNeg (-x),
    tsDensity_eq_integral hαNeg hβNeg0 hβNeg1 hlamNeg hαPos hβPos0 hβPos1 hlamPos x,
    ← integral_add_left_eq_self
      (fun y ↦ tsPlusDensity αPos βPos lamPos (-x + y) * tsPlusDensity αNeg βNeg lamNeg y) x]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [mul_comm])

/-! ### Part 6: Pointwise continuity of tempered stable densities in $(\beta_+, \beta_-)$ -/

private lemma tsCosineBound_mono_beta {b₁ b₂ : ℝ} (hb₁₂ : b₁ ≤ b₂) (hb₂ : b₂ < 2)
    (lam u : ℝ) : tsCosineBound b₂ lam u ≤ tsCosineBound b₁ lam u := by
  by_cases hu : |u| ≤ 1
  · simp [tsCosineBound_of_abs_le_one hu]
  · replace hu := not_le.mp hu
    rw [tsCosineBound_of_one_lt_abs hu, tsCosineBound_of_one_lt_abs hu]
    have hdiv : 11 / (24 * (2 - b₁)) ≤ 11 / (24 * (2 - b₂)) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    have hpow : |u| ^ b₁ ≤ |u| ^ b₂ := Real.rpow_le_rpow_of_exponent_le hu.le hb₁₂
    have hmul : (11 / (24 * (2 - b₁))) * Real.exp (-lam) * |u| ^ b₁ ≤
        (11 / (24 * (2 - b₂))) * Real.exp (-lam) * |u| ^ b₂ :=
      mul_le_mul (mul_le_mul_of_nonneg_right hdiv (Real.exp_nonneg _)) hpow
        (Real.rpow_nonneg (abs_nonneg u) _) (by positivity)
    linarith [hmul]

/-- Pointwise convergence $\lim_{n \to \infty} f_{\mathrm{TS}}(x; \alpha_+, \beta_n^+, \lambda_+,
\alpha_-, \beta_n^-, \lambda_-) = f_{\mathrm{TS}}(x; \alpha_+, \beta_+, \lambda_+, \alpha_-,
\beta_-, \lambda_-)$ for all $x \in \mathbb{R}$ whenever $(\beta_n^+, \beta_n^-) \in (0, 1)^2$
converges to $(\beta_+, \beta_-) \in (0, 1)^2$. -/
theorem tendsto_tsDensity_of_tendsto_beta {αPos lamPos αNeg lamNeg βPos βNeg : ℝ}
    {βPosSeq βNegSeq : ℕ → ℝ} (hαPos : 0 < αPos) (hlamPos : 0 < lamPos)
    (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg) (hβPos0 : 0 < βPos) (hβPos1 : βPos < 1)
    (hβNeg0 : 0 < βNeg) (hβNeg1 : βNeg < 1)
    (hβPosSeq : ∀ n, βPosSeq n ∈ Set.Ioo 0 1) (hβNegSeq : ∀ n, βNegSeq n ∈ Set.Ioo 0 1)
    (hLimPos : Filter.Tendsto βPosSeq Filter.atTop (𝓝 βPos))
    (hLimNeg : Filter.Tendsto βNegSeq Filter.atTop (𝓝 βNeg)) (x : ℝ) :
    Filter.Tendsto (fun n ↦ tsDensity αPos (βPosSeq n) lamPos αNeg (βNegSeq n) lamNeg x)
      Filter.atTop (𝓝 (tsDensity αPos βPos lamPos αNeg βNeg lamNeg x)) := by
  let μn (n : ℕ) := tsMeasure αPos (βPosSeq n) lamPos αNeg (βNegSeq n) lamNeg
  let μ := tsMeasure αPos βPos lamPos αNeg βNeg lamNeg
  have hPn (n : ℕ) : IsProbabilityMeasure (μn n) :=
    isProbabilityMeasure_tsMeasure hαPos (hβPosSeq n).1.le (hβPosSeq n).2 hlamPos hαNeg
      (hβNegSeq n).1.le (hβNegSeq n).2 hlamNeg
  rw [tsDensity_of_pos_beta hβPos0 hβNeg0, Measure.charFunDensity_def]
  simp_rw [fun n ↦ tsDensity_of_pos_beta (hβPosSeq n).1 (hβNegSeq n).1 αPos lamPos αNeg lamNeg x,
    Measure.charFunDensity_def]
  let bound (u : ℝ) : ℝ :=
    Real.exp (αPos * tsCosineBound (βPos / 2) lamPos u + αNeg * tsCosineBound (βNeg / 2) lamNeg u)
  have hbound_int : Integrable bound := by
    refine (integrable_exp_mul_tsCosineBound hαPos (half_pos hβPos0) (by linarith) lamPos).mono'
      (by fun_prop : Measurable bound).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (by
      linarith [mul_nonpos_of_nonneg_of_nonpos hαNeg.le
        (tsCosineBound_nonpos (β := βNeg / 2) (by linarith) lamNeg u)])
  have hev_dom : ∀ᶠ n in atTop, ∀ᵐ u : ℝ,
      ‖Complex.exp (-(u * x * Complex.I)) * charFun (μn n) u‖ ≤ bound u := by
    filter_upwards [hLimPos.eventually (eventually_ge_nhds (half_lt_self hβPos0)),
      hLimNeg.eventually (eventually_ge_nhds (half_lt_self hβNeg0))] with n hnPos hnNeg
    exact ae_of_all _ fun u ↦ by
      rw [Measure.norm_cexp_mul_charFun]
      exact (norm_charFun_tsMeasure_le hαPos (hβPosSeq n).1 (hβPosSeq n).2 hlamPos hαNeg
        (hβNegSeq n).1 (hβNegSeq n).2 hlamNeg u).trans (Real.exp_le_exp.mpr (add_le_add
          (mul_le_mul_of_nonneg_left (tsCosineBound_mono_beta hnPos
            (by linarith [(hβPosSeq n).2]) lamPos u) hαPos.le)
          (mul_le_mul_of_nonneg_left (tsCosineBound_mono_beta hnNeg
            (by linarith [(hβNegSeq n).2]) lamNeg u) hαNeg.le)))
  have hcf_branch {α' lam' b₀ : ℝ} {bSeq : ℕ → ℝ} (hlam' : 0 < lam') (hb₀0 : 0 < b₀)
      (hb₀1 : b₀ < 1) (hb : Tendsto bSeq atTop (𝓝 b₀)) (w : ℝ) :
      Tendsto (fun n ↦ (α' : ℂ) * Complex.Gamma (-(bSeq n : ℂ)) *
          (((lam' : ℂ) - Complex.I * w) ^ (bSeq n : ℂ) - (lam' : ℂ) ^ (bSeq n : ℂ)))
        atTop (𝓝 ((α' : ℂ) * Complex.Gamma (-(b₀ : ℂ)) *
          (((lam' : ℂ) - Complex.I * w) ^ (b₀ : ℂ) - (lam' : ℂ) ^ (b₀ : ℂ)))) := by
    have hΓ : ContinuousAt (fun b : ℝ ↦ Complex.Gamma (-(b : ℂ))) b₀ := by
      refine (Complex.differentiableAt_Gamma _ fun m ↦ ?_).continuousAt.comp
        (Complex.continuous_ofReal.neg.continuousAt)
      intro hm
      have hre : -b₀ = -(m : ℝ) := by simpa using congrArg Complex.re hm
      rcases eq_zero_or_pos m with rfl | hm_pos
      · simp at hre; linarith
      · have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm_pos
        linarith
    have hz₁ : (lam' : ℂ) - Complex.I * w ≠ 0 := Complex.ne_zero_of_re_pos (by simp [hlam'])
    have hz₂ : (lam' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam'.ne'
    have hcpow {z : ℂ} (hz : z ≠ 0) : ContinuousAt (fun b : ℝ ↦ z ^ (b : ℂ)) b₀ := by
      simp_rw [Complex.cpow_def_of_ne_zero hz]; fun_prop
    exact ((continuousAt_const.mul hΓ).mul ((hcpow hz₁).sub (hcpow hz₂))).tendsto.comp hb
  have hpt : ∀ u : ℝ, Tendsto (fun n ↦ Complex.exp (-(u * x * Complex.I)) * charFun (μn n) u)
      atTop (𝓝 (Complex.exp (-(u * x * Complex.I)) * charFun μ u)) := fun u ↦ by
    refine tendsto_const_nhds.mul ?_
    simp_rw [μn, μ, charFun_tsMeasure hαPos hβPos0 hβPos1 hlamPos hαNeg hβNeg0 hβNeg1 hlamNeg u,
      fun n ↦ charFun_tsMeasure hαPos (hβPosSeq n).1 (hβPosSeq n).2 hlamPos hαNeg
        (hβNegSeq n).1 (hβNegSeq n).2 hlamNeg u]
    have hneg_eq (b : ℝ) : ((lamNeg : ℂ) + Complex.I * u) ^ (b : ℂ) =
        ((lamNeg : ℂ) - Complex.I * ((-u : ℝ) : ℂ)) ^ (b : ℂ) := by push_cast; ring_nf
    simp_rw [hneg_eq]
    exact Complex.continuous_exp.continuousAt.tendsto.comp
      ((hcf_branch hlamPos hβPos0 hβPos1 hLimPos u).add
        (hcf_branch hlamNeg hβNeg0 hβNeg1 hLimNeg (-u)))
  have hint_lim := tendsto_integral_filter_of_dominated_convergence bound
    (.of_forall fun n ↦ ((by fun_prop : Continuous fun u : ℝ ↦
      Complex.exp (-(u * x * Complex.I))).mul MeasureTheory.continuous_charFun)
        |>.aestronglyMeasurable) hev_dom hbound_int (ae_of_all _ hpt)
  exact (Complex.continuous_re.continuousAt.tendsto.comp hint_lim).const_mul (2 * Real.pi)⁻¹

/-! ### Part 7: Particular cases (KoBoL, CGMY, Bilateral Gamma, and Variance Gamma) -/

/-- KoBoL (Boyarchenko–Koponen–Levendorskii) distribution (`βPos = βNeg = β`). -/
def kobolMeasure (αPos αNeg β lamPos lamNeg : ℝ) : Measure ℝ :=
  tsMeasure αPos β lamPos αNeg β lamNeg

theorem kobolMeasure_def (αPos αNeg β lamPos lamNeg : ℝ) :
    kobolMeasure αPos αNeg β lamPos lamNeg = tsMeasure αPos β lamPos αNeg β lamNeg := by rfl

/-- Closed-form characteristic function of `kobolMeasure` for $0 < \beta < 1$. -/
theorem charFun_kobolMeasure {αPos αNeg β lamPos lamNeg : ℝ} (hαPos : 0 < αPos) (hαNeg : 0 < αNeg)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) (u : ℝ) :
    charFun (kobolMeasure αPos αNeg β lamPos lamNeg) u =
      Complex.exp (Complex.Gamma (-(β : ℂ)) *
        ((αPos : ℂ) * (((lamPos : ℂ) - Complex.I * u) ^ (β : ℂ) - (lamPos : ℂ) ^ (β : ℂ)) +
          (αNeg : ℂ) * (((lamNeg : ℂ) + Complex.I * u) ^ (β : ℂ) - (lamNeg : ℂ) ^ (β : ℂ)))) := by
  rw [kobolMeasure_def, charFun_tsMeasure hαPos hβ0 hβ1 hlamPos hαNeg hβ0 hβ1 hlamNeg u]; ring_nf

/-- CGMY (Carr–Geman–Madan–Yor) probability distribution with $C = \alpha_\pm$, $G = \lambda_-$,
$M = \lambda_+$, and $Y = \beta_\pm$. -/
def cgmyMeasure (C G M Y : ℝ) : Measure ℝ := tsMeasure C Y M C Y G

theorem cgmyMeasure_def (C G M Y : ℝ) : cgmyMeasure C G M Y = tsMeasure C Y M C Y G := by rfl

/-- Bridge from the sum of one-sided tempered stable Lévy measures to the canonical
`ProbabilityTheory.cgmyLevyMeasure` for $C, G, M > 0$ and $0 \le Y < 1$. -/
theorem tsLevyMeasure_cgmy_eq {C G M Y : ℝ} (hC : 0 < C) (hG : 0 < G) (hM : 0 < M)
    (hY0 : 0 ≤ Y) (hY1 : Y < 1) :
    tsPlusLevyMeasure C Y M + tsMinusLevyMeasure C Y G =
      ProbabilityTheory.cgmyLevyMeasure C G M Y := by
  rw [tsPlusLevyMeasure_def, tsMinusLevyMeasure_def, ProbabilityTheory.cgmyLevyMeasure_def,
    ← withDensity_add_left (measurable_tsPlusLevyDensity C Y M).ennreal_ofReal]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.add_apply, ← ENNReal.ofReal_add (tsPlusLevyDensity_nonneg C Y M x)
    (tsMinusLevyDensity_nonneg C Y G x)]
  congr 1; rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [tsPlusLevyDensity_of_nonpos hx.le, tsMinusLevyDensity_of_neg hC hY0 hY1 hG hx, zero_add,
      ProbabilityTheory.cgmyLevyDensity_of_neg hC hG hM (by linarith) hx]
  · simp
  · rw [tsPlusLevyDensity_of_pos hC hY0 hY1 hM hx, tsMinusLevyDensity_of_nonneg hx.le, add_zero,
      ProbabilityTheory.cgmyLevyDensity_of_pos hC hG hM (by linarith) hx]

/-- Characteristic function of `cgmyMeasure C G M Y` for $C, G, M > 0$ and $0 < Y < 1$ via
`ProbabilityTheory.cgmyCharExp`. -/
theorem charFun_cgmyMeasure {C G M Y : ℝ} (hC : 0 < C) (hG : 0 < G) (hM : 0 < M) (hY0 : 0 < Y)
    (hY1 : Y < 1) (u : ℝ) :
    charFun (cgmyMeasure C G M Y) u = Complex.exp (ProbabilityTheory.cgmyCharExp C G M Y u) := by
  rw [cgmyMeasure_def, charFun_tsMeasure hC hY0 hY1 hM hC hY0 hY1 hG u,
    ProbabilityTheory.cgmyCharExp_def]; ring_nf

/-- Bilateral Gamma (BG) probability distribution (`βPos = βNeg = 0`). -/
def bgMeasure (αPos lamPos αNeg lamNeg : ℝ) : Measure ℝ :=
  tsMeasure αPos 0 lamPos αNeg 0 lamNeg

theorem bgMeasure_def (αPos lamPos αNeg lamNeg : ℝ) :
    bgMeasure αPos lamPos αNeg lamNeg = tsMeasure αPos 0 lamPos αNeg 0 lamNeg := by rfl

/-- Convolution decomposition of `bgMeasure` in terms of `ProbabilityTheory.gammaMeasure`. -/
theorem bgMeasure_eq_gamma_conv {αPos lamPos αNeg lamNeg : ℝ} (hαPos : 0 < αPos)
    (hlamPos : 0 < lamPos) (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg) :
    bgMeasure αPos lamPos αNeg lamNeg =
      ProbabilityTheory.gammaMeasure αPos lamPos ∗
        (ProbabilityTheory.gammaMeasure αNeg lamNeg).map Neg.neg := by
  rw [bgMeasure_def, tsMeasure_def, tsPlusMeasure_zero_beta hαPos hlamPos, tsMinusMeasure_def,
    tsPlusMeasure_zero_beta hαNeg hlamNeg]

/-- Characteristic function of the bilateral gamma distribution `bgMeasure`:
$\varphi_{\mathrm{BG}}(u) = (\lambda_+ / (\lambda_+ - \mathrm{i} u))^{\alpha_+}
(\lambda_- / (\lambda_- + \mathrm{i} u))^{\alpha_-}$. -/
theorem charFun_bgMeasure {αPos lamPos αNeg lamNeg : ℝ} (hαPos : 0 < αPos) (hlamPos : 0 < lamPos)
    (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg) (u : ℝ) :
    charFun (bgMeasure αPos lamPos αNeg lamNeg) u =
      ((lamPos : ℂ) / ((lamPos : ℂ) - Complex.I * u)) ^ (αPos : ℂ) *
        ((lamNeg : ℂ) / ((lamNeg : ℂ) + Complex.I * u)) ^ (αNeg : ℂ) := by
  have : IsProbabilityMeasure (tsPlusMeasure αPos 0 lamPos) :=
    isProbabilityMeasure_tsPlusMeasure hαPos le_rfl zero_lt_one hlamPos
  have : IsProbabilityMeasure (tsMinusMeasure αNeg 0 lamNeg) :=
    isProbabilityMeasure_tsMinusMeasure hαNeg le_rfl zero_lt_one hlamNeg
  rw [bgMeasure_def, tsMeasure_def, charFun_conv, charFun_tsPlusMeasure_zero_beta hαPos hlamPos u,
    charFun_tsMinusMeasure_zero_beta hαNeg hlamNeg u]

/-- Concrete counterexample refuting the denominator typo $\lambda_+ + \mathrm{i} u$ in place of
$\lambda_- + \mathrm{i} u$ at $(\alpha_+, \lambda_+, \alpha_-, \lambda_-, u) = (1, 2, 1, 1, 1)$. -/
theorem charFun_bgMeasure_ne_source_typo :
    charFun (bgMeasure 1 2 1 1) 1 ≠
      (((2 : ℂ) / ((2 : ℂ) - Complex.I * (1 : ℝ))) ^ (1 : ℂ)) *
        (((1 : ℂ) / ((2 : ℂ) + Complex.I * (1 : ℝ))) ^ (1 : ℂ)) := by
  rw [charFun_bgMeasure one_pos two_pos one_pos one_pos 1]
  push_cast; simp only [Complex.cpow_one, mul_one]
  intro heq
  have h2mI : (2 : ℂ) - Complex.I ≠ 0 := Complex.ne_zero_of_re_pos (by simp)
  have h1pI : (1 : ℂ) + Complex.I ≠ 0 := Complex.ne_zero_of_re_pos (by simp)
  have h2pI : (2 : ℂ) + Complex.I ≠ 0 := Complex.ne_zero_of_re_pos (by simp)
  field_simp [h2mI, h1pI, h2pI] at heq
  have hre := congrArg Complex.re heq; simp at hre

/-- Variance Gamma (VG) probability distribution (`αPos = αNeg = α`, `βPos = βNeg = 0`). -/
def vgMeasure (α lamPos lamNeg : ℝ) : Measure ℝ := bgMeasure α lamPos α lamNeg

theorem vgMeasure_def (α lamPos lamNeg : ℝ) :
    vgMeasure α lamPos lamNeg = bgMeasure α lamPos α lamNeg := by rfl

/-- Bridge from the Variance Gamma Lévy measure sum to `ProbabilityTheory.vgLevyMeasure`. -/
theorem tsLevyMeasure_vg_eq {α lamPos lamNeg : ℝ} (hα : 0 < α) (hlamPos : 0 < lamPos)
    (hlamNeg : 0 < lamNeg) :
    tsPlusLevyMeasure α 0 lamPos + tsMinusLevyMeasure α 0 lamNeg =
      ProbabilityTheory.vgLevyMeasure α lamNeg lamPos :=
  tsLevyMeasure_cgmy_eq hα hlamNeg hlamPos le_rfl zero_lt_one

/-- Characteristic function of `vgMeasure` bridged to `ProbabilityTheory.pureJumpCharFun` of
`ProbabilityTheory.vgLevyMeasure`. -/
theorem charFun_vgMeasure {α lamPos lamNeg : ℝ} (hα : 0 < α) (hlamPos : 0 < lamPos)
    (hlamNeg : 0 < lamNeg) (u : ℝ) :
    charFun (vgMeasure α lamPos lamNeg) u =
      ProbabilityTheory.pureJumpCharFun (ProbabilityTheory.vgLevyMeasure α lamNeg lamPos)
        0 1 u := by
  rw [vgMeasure_def, bgMeasure_eq_gamma_conv hα hlamPos hα hlamNeg,
    ProbabilityTheory.pureJumpCharFun_vgLevyMeasure_eq_charFun_gamma_conv hα hlamNeg hlamPos
      one_pos u, mul_one]

/-- When $\lambda_+ = \lambda_-$, the Variance Gamma distribution `vgMeasure α lam lam` is
symmetric under negation. -/
theorem vgMeasure_map_neg_eq_self {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    (vgMeasure α lam lam).map Neg.neg = vgMeasure α lam lam := by
  rw [vgMeasure_def, bgMeasure_def]
  exact tsMeasure_map_neg hα le_rfl zero_lt_one hlam hα le_rfl zero_lt_one hlam

end Papers.arxiv_2510_01211
