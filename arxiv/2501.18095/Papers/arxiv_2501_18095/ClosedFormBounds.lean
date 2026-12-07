module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barron Han, Danil Akhtiamov, Reza Ghane,
   Babak Hassibi, "Robust Mean Estimation With Auxiliary Samples", arXiv:2501.18095 (v2),
   https://arxiv.org/abs/2501.18095v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.Basic

import PaperLib.MeasureTheory.OptimalTransport.GaussianBures
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Closed-Form Optimal Weights, Bures Trace Bounds, and Auxiliary Shift Envelope

Closed-form optimal estimator weights, minimax normalized mean-square error values, unboundedness of
the common-mean bias for `A + B ≠ 1`, Euclidean-ball operator-norm attainment, the Bures–trace
Cauchy–Schwarz inequality, and the exact 1D auxiliary covariance-shift envelope `exactAuxPenalty`
under standard Lean axioms.

## Main declarations

- **Closed-form weights, penalties & risk values**:
  `optWeightFrobenius`, `optRiskFrobenius`, `paperReportedRiskFrobenius`, `optWeightTrace`,
  `optRiskTrace`, `optWeightOp`, `optRiskOp`, `homAuxPenalty`, `exactAuxPenalty`,
  `exactOptWeightGen`, `exactOptRiskGen`, `exactOptWeightFrobenius`, `exactOptRiskFrobenius`,
  `exactOptWeightTrace`, `exactOptRiskTrace`, `exactOptWeightOp`, `exactOptRiskOp`,
  `homAuxPenalty_lt_exactAuxPenalty`, `optRiskFrobenius_lt_exactOptRiskFrobenius`,
  `optRiskTrace_lt_exactOptRiskTrace`, `optRiskOp_lt_exactOptRiskOp`,
  `paperReportedRiskFrobenius_eq_optRiskFrobenius_iff`.
- **Unbounded bias & Euclidean ball maximization**:
  `exists_norm_bias_sq_gt_of_add_ne_one`, `exists_unit_norm_mulVec_eq_opNorm`,
  `isGreatest_norm_mulVec_sq_ball`.
- **Bures trace bound & exact auxiliary covariance shift maximization**:
  `trace_sqrt_mul_le_sqrt_trace_mul`, `sq_sub_sqrt_trace_le_gaussianWassersteinSq_zero`,
  `gaussianWassersteinSq_zero_smul_sq`, `gaussianWassersteinSq_eq_norm_sub_sq_add_zero`,
  `auxShiftQuad`, `isGreatest_auxShiftQuad_Icc`.

## Source correspondence

- `template_isit25.tex` (`arXiv:2501.18095v2`):
  - `\label{thm: main}`, `\label{cor: op}`: closed-form weights, penalties, and risks.
  - `\label{sec:proof}`, `\label{obj_tSigz}`:
    unbounded bias (`A + B ≠ 1`), Euclidean ball maximization, and Bures–trace envelope.

## Formalization Notes

- Display equation (7) in `\label{thm: main}` (`paperReportedRiskFrobenius`) contains an extra
  `\epsilon^2` factor multiplying `n N` in the denominator when clearing `\epsilon^2 / \delta^2`
  from `\label{eq: second_obj}` (`optRiskFrobenius`); the two coincide if and only if
  `ε ^ 2 = 1` (`paperReportedRiskFrobenius_eq_optRiskFrobenius_iff`).
- In `\label{sec:proof}` between `\label{obj_tSigz}` and `\label{eq: before_holder}`, replacing
  the auxiliary covariance by the target covariance reflects the asymptotic homoscedastic
  approximation `N → ∞`; for every finite `N ≥ 1`, unrestricted maximization over `(S₁, S₂)` in
  the Bures ball yields `exactAuxPenalty` and `exactOptRisk*`, strictly exceeding `homAuxPenalty`
  and `optRisk*`.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped InnerProductSpace MatrixOrder

namespace Papers.arxiv_2501_18095

/-! ### 1. Closed-Form Optimal Weights, Penalties, and Risk Values -/

/-- Optimal target-sample scalar weight under Frobenius covariance normalization in the
homoscedastic regime (`(√d / N + ε² / δ²) / (√d / N + √d / n + ε² / δ²)`). -/
def optWeightFrobenius (d n N : ℕ) (ε δ : ℝ) : ℝ :=
  (Real.sqrt d / N + ε ^ 2 / δ ^ 2) / (Real.sqrt d / N + Real.sqrt d / n + ε ^ 2 / δ ^ 2)

/-- Definitional expansion of `optWeightFrobenius`. -/
theorem optWeightFrobenius_def (d n N : ℕ) (ε δ : ℝ) :
    optWeightFrobenius d n N ε δ =
      (Real.sqrt d / N + ε ^ 2 / δ ^ 2) /
        (Real.sqrt d / N + Real.sqrt d / n + ε ^ 2 / δ ^ 2) := rfl

/-- Minimax normalized MSE under Frobenius covariance normalization in the homoscedastic regime. -/
def optRiskFrobenius (d n N : ℕ) (ε δ : ℝ) : ℝ :=
  Real.sqrt d * (δ ^ 2 / ε ^ 2 * Real.sqrt d + N) /
    (δ ^ 2 / ε ^ 2 * Real.sqrt d * (n + N) + n * N)

/-- Definitional expansion of `optRiskFrobenius`. -/
theorem optRiskFrobenius_def (d n N : ℕ) (ε δ : ℝ) :
    optRiskFrobenius d n N ε δ = Real.sqrt d * (δ ^ 2 / ε ^ 2 * Real.sqrt d + N) /
      (δ ^ 2 / ε ^ 2 * Real.sqrt d * (n + N) + n * N) := rfl

/-- Unamended Frobenius risk formula containing the extra `ε²` factor in `ε² * n * N`. -/
def paperReportedRiskFrobenius (d n N : ℕ) (ε δ : ℝ) : ℝ :=
  Real.sqrt d * (δ ^ 2 / ε ^ 2 * Real.sqrt d + N) /
    (δ ^ 2 / ε ^ 2 * Real.sqrt d * (n + N) + ε ^ 2 * n * N)

/-- Definitional expansion of `paperReportedRiskFrobenius`. -/
theorem paperReportedRiskFrobenius_def (d n N : ℕ) (ε δ : ℝ) :
    paperReportedRiskFrobenius d n N ε δ = Real.sqrt d * (δ ^ 2 / ε ^ 2 * Real.sqrt d + N) /
      (δ ^ 2 / ε ^ 2 * Real.sqrt d * (n + N) + ε ^ 2 * n * N) := rfl

/-- Optimal target-sample scalar weight under trace covariance normalization in the homoscedastic
regime (`(ε² / δ² + 1 / N) / (ε² / δ² + 1 / n + 1 / N)`). -/
def optWeightTrace (n N : ℕ) (ε δ : ℝ) : ℝ :=
  (ε ^ 2 / δ ^ 2 + 1 / N) / (ε ^ 2 / δ ^ 2 + 1 / n + 1 / N)

/-- Definitional expansion of `optWeightTrace`. -/
theorem optWeightTrace_def (n N : ℕ) (ε δ : ℝ) :
    optWeightTrace n N ε δ = (ε ^ 2 / δ ^ 2 + 1 / N) / (ε ^ 2 / δ ^ 2 + 1 / n + 1 / N) := rfl

/-- Minimax normalized MSE under trace covariance normalization in the homoscedastic regime. -/
def optRiskTrace (n N : ℕ) (ε δ : ℝ) : ℝ :=
  (δ ^ 2 / ε ^ 2 + N) / (δ ^ 2 / ε ^ 2 * (n + N) + n * N)

/-- Definitional expansion of `optRiskTrace`. -/
theorem optRiskTrace_def (n N : ℕ) (ε δ : ℝ) :
    optRiskTrace n N ε δ = (δ ^ 2 / ε ^ 2 + N) / (δ ^ 2 / ε ^ 2 * (n + N) + n * N) := rfl

/-- Optimal target-sample scalar weight under Euclidean operator-norm covariance normalization in
the homoscedastic regime (`(ε² / δ² + d / N) / (ε² / δ² + d / n + d / N)`). -/
def optWeightOp (d n N : ℕ) (ε δ : ℝ) : ℝ :=
  (ε ^ 2 / δ ^ 2 + (d : ℝ) / N) / (ε ^ 2 / δ ^ 2 + (d : ℝ) / n + (d : ℝ) / N)

/-- Definitional expansion of `optWeightOp`. -/
theorem optWeightOp_def (d n N : ℕ) (ε δ : ℝ) :
    optWeightOp d n N ε δ =
      (ε ^ 2 / δ ^ 2 + (d : ℝ) / N) / (ε ^ 2 / δ ^ 2 + (d : ℝ) / n + (d : ℝ) / N) := rfl

/-- Minimax normalized MSE under Euclidean operator-norm covariance normalization in the
homoscedastic regime. -/
def optRiskOp (d n N : ℕ) (ε δ : ℝ) : ℝ :=
  (d : ℝ) * (δ ^ 2 / ε ^ 2 * d + N) / (δ ^ 2 / ε ^ 2 * d * (n + N) + n * N)

/-- Definitional expansion of `optRiskOp`. -/
theorem optRiskOp_def (d n N : ℕ) (ε δ : ℝ) :
    optRiskOp d n N ε δ =
      (d : ℝ) * (δ ^ 2 / ε ^ 2 * d + N) / (δ ^ 2 / ε ^ 2 * d * (n + N) + n * N) := rfl

/-- Unified homoscedastic auxiliary error coefficient `ε² / δ² + c / N`. -/
def homAuxPenalty (N : ℕ) (c ε δ : ℝ) : ℝ :=
  ε ^ 2 / δ ^ 2 + c / N

/-- Definitional expansion of `homAuxPenalty`. -/
theorem homAuxPenalty_def (N : ℕ) (c ε δ : ℝ) :
    homAuxPenalty N c ε δ = ε ^ 2 / δ ^ 2 + c / N := rfl

/-- Exact finite-`N` unrestricted auxiliary error coefficient over the Bures ball, equal to
`ε² / δ² + c / (N - 1)` when `2 ≤ N` and `√c * δ ≤ (N - 1) * ε` and `N⁻¹ * (√c + ε / δ)²`
otherwise. -/
def exactAuxPenalty (N : ℕ) (c ε δ : ℝ) : ℝ :=
  if 2 ≤ N ∧ Real.sqrt c * δ ≤ ((N : ℝ) - 1) * ε then
    ε ^ 2 / δ ^ 2 + c / ((N : ℝ) - 1)
  else
    (N : ℝ)⁻¹ * (Real.sqrt c + ε / δ) ^ 2

/-- Definitional expansion of `exactAuxPenalty`. -/
theorem exactAuxPenalty_def (N : ℕ) (c ε δ : ℝ) :
    exactAuxPenalty N c ε δ =
      if 2 ≤ N ∧ Real.sqrt c * δ ≤ ((N : ℝ) - 1) * ε then ε ^ 2 / δ ^ 2 + c / ((N : ℝ) - 1)
      else (N : ℝ)⁻¹ * (Real.sqrt c + ε / δ) ^ 2 := rfl

/-- Unified exact finite-`N` optimal target weight `P / (P + c / n)` for `P = exactAuxPenalty`. -/
def exactOptWeightGen (n N : ℕ) (c ε δ : ℝ) : ℝ :=
  exactAuxPenalty N c ε δ / (exactAuxPenalty N c ε δ + c / n)

/-- Definitional expansion of `exactOptWeightGen`. -/
theorem exactOptWeightGen_def (n N : ℕ) (c ε δ : ℝ) :
    exactOptWeightGen n N c ε δ =
      exactAuxPenalty N c ε δ / (exactAuxPenalty N c ε δ + c / n) := rfl

/-- Unified exact finite-`N` minimax risk `P * (c / n) / (P + c / n)` for `P = exactAuxPenalty`. -/
def exactOptRiskGen (n N : ℕ) (c ε δ : ℝ) : ℝ :=
  exactAuxPenalty N c ε δ * (c / n) / (exactAuxPenalty N c ε δ + c / n)

/-- Definitional expansion of `exactOptRiskGen`. -/
theorem exactOptRiskGen_def (n N : ℕ) (c ε δ : ℝ) :
    exactOptRiskGen n N c ε δ =
      exactAuxPenalty N c ε δ * (c / n) / (exactAuxPenalty N c ε δ + c / n) := rfl

/-- Exact finite-`N` unrestricted optimal target weight under Frobenius normalization. -/
def exactOptWeightFrobenius (d n N : ℕ) (ε δ : ℝ) : ℝ :=
  exactOptWeightGen n N (Real.sqrt d) ε δ

/-- Definitional expansion of `exactOptWeightFrobenius`. -/
theorem exactOptWeightFrobenius_def (d n N : ℕ) (ε δ : ℝ) :
    exactOptWeightFrobenius d n N ε δ = exactOptWeightGen n N (Real.sqrt d) ε δ := rfl

/-- Exact finite-`N` unrestricted minimax risk under Frobenius normalization. -/
def exactOptRiskFrobenius (d n N : ℕ) (ε δ : ℝ) : ℝ :=
  exactOptRiskGen n N (Real.sqrt d) ε δ

/-- Definitional expansion of `exactOptRiskFrobenius`. -/
theorem exactOptRiskFrobenius_def (d n N : ℕ) (ε δ : ℝ) :
    exactOptRiskFrobenius d n N ε δ = exactOptRiskGen n N (Real.sqrt d) ε δ := rfl

/-- Exact finite-`N` unrestricted optimal target weight under trace normalization. -/
def exactOptWeightTrace (n N : ℕ) (ε δ : ℝ) : ℝ :=
  exactOptWeightGen n N 1 ε δ

/-- Definitional expansion of `exactOptWeightTrace`. -/
theorem exactOptWeightTrace_def (n N : ℕ) (ε δ : ℝ) :
    exactOptWeightTrace n N ε δ = exactOptWeightGen n N 1 ε δ := rfl

/-- Exact finite-`N` unrestricted minimax risk under trace normalization. -/
def exactOptRiskTrace (n N : ℕ) (ε δ : ℝ) : ℝ :=
  exactOptRiskGen n N 1 ε δ

/-- Definitional expansion of `exactOptRiskTrace`. -/
theorem exactOptRiskTrace_def (n N : ℕ) (ε δ : ℝ) :
    exactOptRiskTrace n N ε δ = exactOptRiskGen n N 1 ε δ := rfl

/-- Exact finite-`N` unrestricted optimal target weight under operator-norm normalization. -/
def exactOptWeightOp (d n N : ℕ) (ε δ : ℝ) : ℝ :=
  exactOptWeightGen n N d ε δ

/-- Definitional expansion of `exactOptWeightOp`. -/
theorem exactOptWeightOp_def (d n N : ℕ) (ε δ : ℝ) :
    exactOptWeightOp d n N ε δ = exactOptWeightGen n N d ε δ := rfl

/-- Exact finite-`N` unrestricted minimax risk under operator-norm normalization. -/
def exactOptRiskOp (d n N : ℕ) (ε δ : ℝ) : ℝ :=
  exactOptRiskGen n N d ε δ

/-- Definitional expansion of `exactOptRiskOp`. -/
theorem exactOptRiskOp_def (d n N : ℕ) (ε δ : ℝ) :
    exactOptRiskOp d n N ε δ = exactOptRiskGen n N d ε δ := rfl

section WeightAndRiskBridges

private lemma ratio_mem_Ioo {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    p / (p + q) ∈ Set.Ioo 0 1 :=
  ⟨div_pos hp (add_pos hp hq), (div_lt_one (add_pos hp hq)).mpr (lt_add_of_pos_right p hq)⟩

private lemma harmonic_prod_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 < p * q / (p + q) :=
  div_pos (mul_pos hp hq) (add_pos hp hq)

private lemma harmonic_prod_strictMono {p₁ p₂ q : ℝ} (hp₁ : 0 < p₁) (hq : 0 < q)
    (hlt : p₁ < p₂) : p₁ * q / (p₁ + q) < p₂ * q / (p₂ + q) := by
  rw [div_lt_div_iff₀ (add_pos hp₁ hq) (add_pos (hp₁.trans hlt) hq)]
  nlinarith [mul_pos (sub_pos.mpr hlt) (sq_pos_of_pos hq)]

private lemma hom_harmonic_eq {n N : ℕ} {c ε δ : ℝ} (hn : 0 < n) (hN : 0 < N)
    (hc : 0 < c) (hε : 0 < ε) (hδ : 0 < δ) :
    homAuxPenalty N c ε δ * (c / n) / (homAuxPenalty N c ε δ + c / n) =
      c * (δ ^ 2 / ε ^ 2 * c + N) / (δ ^ 2 / ε ^ 2 * c * (n + N) + n * N) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hden₁ : homAuxPenalty N c ε δ + c / n ≠ 0 := by rw [homAuxPenalty_def]; positivity
  have hden₂ : δ ^ 2 / ε ^ 2 * c * ((n : ℝ) + N) + n * N ≠ 0 := by positivity
  rw [homAuxPenalty_def]; field_simp; ring

/-- `homAuxPenalty N c ε δ` is strictly positive for `0 < N`, `0 ≤ c`, `0 < ε`, and `0 < δ`. -/
theorem homAuxPenalty_pos {N : ℕ} {c ε δ : ℝ} (hN : 0 < N) (hc : 0 ≤ c) (hε : 0 < ε)
    (hδ : 0 < δ) : 0 < homAuxPenalty N c ε δ := by
  rw [homAuxPenalty_def]
  exact add_pos_of_pos_of_nonneg (by positivity) (div_nonneg hc (Nat.cast_pos.mpr hN).le)

/-- `exactAuxPenalty N c ε δ` strictly exceeds `homAuxPenalty N c ε δ` for all finite `N ≥ 1` and
positive parameters `c, ε, δ`. -/
theorem homAuxPenalty_lt_exactAuxPenalty {N : ℕ} {c ε δ : ℝ} (hN : 0 < N) (hc : 0 < c)
    (hε : 0 < ε) (hδ : 0 < δ) : homAuxPenalty N c ε δ < exactAuxPenalty N c ε δ := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [homAuxPenalty_def, exactAuxPenalty_def]
  split_ifs with hcond
  · have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ N := Nat.cast_le.mpr hcond.1; linarith
    linarith [div_lt_div_of_pos_left hc hN1 (by linarith : (N : ℝ) - 1 < N)]
  · set s := Real.sqrt c
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hc
    have hrc : s ^ 2 = c := Real.sq_sqrt hc.le
    have hdiff : (N : ℝ) * ((N : ℝ)⁻¹ * (s + ε / δ) ^ 2 - (ε ^ 2 / δ ^ 2 + c / N)) =
        (ε / δ) * (2 * s - ((N : ℝ) - 1) * (ε / δ)) := by
      rw [← hrc]; field_simp [hN'.ne']; ring
    have hfactor : 0 < 2 * s - ((N : ℝ) - 1) * (ε / δ) := by
      by_cases hN2 : 2 ≤ N
      · have hlt : ((N : ℝ) - 1) * ε < s * δ := lt_of_not_ge fun hge ↦ hcond ⟨hN2, hge⟩
        have hlt' : ((N : ℝ) - 1) * (ε / δ) < s := by
          rw [← mul_div_assoc]; exact (div_lt_iff₀ hδ).mpr hlt
        linarith
      · have hN1 : N = 1 := by omega
        subst hN1; norm_num; linarith
    have hsub_pos : 0 < (N : ℝ)⁻¹ * (s + ε / δ) ^ 2 - (ε ^ 2 / δ ^ 2 + c / N) :=
      (mul_pos_iff_of_pos_left hN').mp (hdiff ▸ mul_pos (div_pos hε hδ) hfactor)
    linarith

/-- `exactAuxPenalty N c ε δ` is strictly positive for `0 < N`, `0 < c`, `0 < ε`, and `0 < δ`. -/
theorem exactAuxPenalty_pos {N : ℕ} {c ε δ : ℝ} (hN : 0 < N) (hc : 0 < c) (hε : 0 < ε)
    (hδ : 0 < δ) : 0 < exactAuxPenalty N c ε δ :=
  (homAuxPenalty_pos hN hc.le hε hδ).trans (homAuxPenalty_lt_exactAuxPenalty hN hc hε hδ)

/-- Parametric representation of `optWeightFrobenius` via `homAuxPenalty` with `c = √d`. -/
theorem optWeightFrobenius_eq_homAuxPenalty (d n N : ℕ) (ε δ : ℝ) :
    optWeightFrobenius d n N ε δ = homAuxPenalty N (Real.sqrt d) ε δ /
      (homAuxPenalty N (Real.sqrt d) ε δ + Real.sqrt d / n) := by
  rw [optWeightFrobenius_def, homAuxPenalty_def]; ring

/-- Parametric representation of `optWeightTrace` via `homAuxPenalty` with `c = 1`. -/
theorem optWeightTrace_eq_homAuxPenalty (n N : ℕ) (ε δ : ℝ) :
    optWeightTrace n N ε δ = homAuxPenalty N 1 ε δ / (homAuxPenalty N 1 ε δ + 1 / n) := by
  rw [optWeightTrace_def, homAuxPenalty_def]; ring

/-- Parametric representation of `optWeightOp` via `homAuxPenalty` with `c = d`. -/
theorem optWeightOp_eq_homAuxPenalty (d n N : ℕ) (ε δ : ℝ) :
    optWeightOp d n N ε δ =
      homAuxPenalty N d ε δ / (homAuxPenalty N d ε δ + (d : ℝ) / n) := by
  rw [optWeightOp_def, homAuxPenalty_def]; ring

/-- Parametric representation of `optRiskFrobenius` via `homAuxPenalty` with `c = √d`. -/
theorem optRiskFrobenius_eq_homAuxPenalty {d n N : ℕ} {ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ) :
    optRiskFrobenius d n N ε δ =
      homAuxPenalty N (Real.sqrt d) ε δ * (Real.sqrt d / n) /
        (homAuxPenalty N (Real.sqrt d) ε δ + Real.sqrt d / n) := by
  rw [optRiskFrobenius_def]
  exact (hom_harmonic_eq hn hN (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)) hε hδ).symm

/-- Parametric representation of `optRiskTrace` via `homAuxPenalty` with `c = 1`. -/
theorem optRiskTrace_eq_homAuxPenalty {n N : ℕ} {ε δ : ℝ}
    (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ) :
    optRiskTrace n N ε δ = homAuxPenalty N 1 ε δ * (1 / n) / (homAuxPenalty N 1 ε δ + 1 / n) := by
  simpa only [optRiskTrace_def, one_mul, mul_one] using
    (hom_harmonic_eq (c := 1) hn hN one_pos hε hδ).symm

/-- Parametric representation of `optRiskOp` via `homAuxPenalty` with `c = d`. -/
theorem optRiskOp_eq_homAuxPenalty {d n N : ℕ} {ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ) :
    optRiskOp d n N ε δ =
      homAuxPenalty N d ε δ * ((d : ℝ) / n) / (homAuxPenalty N d ε δ + (d : ℝ) / n) := by
  rw [optRiskOp_def]; exact (hom_harmonic_eq hn hN (Nat.cast_pos.mpr hd) hε hδ).symm

/-- `optWeightFrobenius d n N ε δ` lies strictly in `(0, 1)` for positive parameters. -/
theorem optWeightFrobenius_mem_Ioo {d n N : ℕ} {ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ) :
    optWeightFrobenius d n N ε δ ∈ Set.Ioo 0 1 := by
  have hc : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  rw [optWeightFrobenius_eq_homAuxPenalty]
  exact ratio_mem_Ioo (homAuxPenalty_pos hN hc.le hε hδ) (div_pos hc (Nat.cast_pos.mpr hn))

/-- `optWeightTrace n N ε δ` lies strictly in `(0, 1)` for positive parameters. -/
theorem optWeightTrace_mem_Ioo {n N : ℕ} {ε δ : ℝ}
    (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ) :
    optWeightTrace n N ε δ ∈ Set.Ioo 0 1 := by
  rw [optWeightTrace_eq_homAuxPenalty]
  exact ratio_mem_Ioo (homAuxPenalty_pos hN zero_le_one hε hδ)
    (div_pos one_pos (Nat.cast_pos.mpr hn))

/-- `optWeightOp d n N ε δ` lies strictly in `(0, 1)` for positive parameters. -/
theorem optWeightOp_mem_Ioo {d n N : ℕ} {ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ) :
    optWeightOp d n N ε δ ∈ Set.Ioo 0 1 := by
  have hc : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [optWeightOp_eq_homAuxPenalty]
  exact ratio_mem_Ioo (homAuxPenalty_pos hN hc.le hε hδ) (div_pos hc (Nat.cast_pos.mpr hn))

/-- `exactOptWeightGen n N c ε δ` lies strictly in `(0, 1)` for positive parameters. -/
theorem exactOptWeightGen_mem_Ioo {n N : ℕ} {c ε δ : ℝ}
    (hn : 0 < n) (hN : 0 < N) (hc : 0 < c) (hε : 0 < ε) (hδ : 0 < δ) :
    exactOptWeightGen n N c ε δ ∈ Set.Ioo 0 1 :=
  ratio_mem_Ioo (exactAuxPenalty_pos hN hc hε hδ) (div_pos hc (Nat.cast_pos.mpr hn))

/-- `exactOptWeightFrobenius d n N ε δ` lies strictly in `(0, 1)` for positive parameters. -/
theorem exactOptWeightFrobenius_mem_Ioo {d n N : ℕ} {ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ) :
    exactOptWeightFrobenius d n N ε δ ∈ Set.Ioo 0 1 :=
  exactOptWeightGen_mem_Ioo hn hN (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)) hε hδ

/-- `exactOptWeightTrace n N ε δ` lies strictly in `(0, 1)` for positive parameters. -/
theorem exactOptWeightTrace_mem_Ioo {n N : ℕ} {ε δ : ℝ}
    (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ) :
    exactOptWeightTrace n N ε δ ∈ Set.Ioo 0 1 :=
  exactOptWeightGen_mem_Ioo hn hN one_pos hε hδ

/-- `exactOptWeightOp d n N ε δ` lies strictly in `(0, 1)` for positive parameters. -/
theorem exactOptWeightOp_mem_Ioo {d n N : ℕ} {ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ) :
    exactOptWeightOp d n N ε δ ∈ Set.Ioo 0 1 :=
  exactOptWeightGen_mem_Ioo hn hN (Nat.cast_pos.mpr hd) hε hδ

/-- `optRiskFrobenius d n N ε δ` is strictly positive for positive parameters. -/
theorem optRiskFrobenius_pos {d n N : ℕ} {ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ) :
    0 < optRiskFrobenius d n N ε δ := by
  have hc : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  rw [optRiskFrobenius_eq_homAuxPenalty hd hn hN hε hδ]
  exact harmonic_prod_pos (homAuxPenalty_pos hN hc.le hε hδ) (div_pos hc (Nat.cast_pos.mpr hn))

/-- `optRiskTrace n N ε δ` is strictly positive for positive parameters. -/
theorem optRiskTrace_pos {n N : ℕ} {ε δ : ℝ}
    (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ) :
    0 < optRiskTrace n N ε δ := by
  rw [optRiskTrace_eq_homAuxPenalty hn hN hε hδ]
  exact harmonic_prod_pos (homAuxPenalty_pos hN zero_le_one hε hδ)
    (div_pos one_pos (Nat.cast_pos.mpr hn))

/-- `optRiskOp d n N ε δ` is strictly positive for positive parameters. -/
theorem optRiskOp_pos {d n N : ℕ} {ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ) :
    0 < optRiskOp d n N ε δ := by
  have hc : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [optRiskOp_eq_homAuxPenalty hd hn hN hε hδ]
  exact harmonic_prod_pos (homAuxPenalty_pos hN hc.le hε hδ) (div_pos hc (Nat.cast_pos.mpr hn))

/-- `exactOptRiskGen n N c ε δ` is strictly positive for positive parameters. -/
theorem exactOptRiskGen_pos {n N : ℕ} {c ε δ : ℝ}
    (hn : 0 < n) (hN : 0 < N) (hc : 0 < c) (hε : 0 < ε) (hδ : 0 < δ) :
    0 < exactOptRiskGen n N c ε δ :=
  harmonic_prod_pos (exactAuxPenalty_pos hN hc hε hδ) (div_pos hc (Nat.cast_pos.mpr hn))

/-- `exactOptRiskFrobenius d n N ε δ` is strictly positive for positive parameters. -/
theorem exactOptRiskFrobenius_pos {d n N : ℕ} {ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ) :
    0 < exactOptRiskFrobenius d n N ε δ :=
  exactOptRiskGen_pos hn hN (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)) hε hδ

/-- `exactOptRiskTrace n N ε δ` is strictly positive for positive parameters. -/
theorem exactOptRiskTrace_pos {n N : ℕ} {ε δ : ℝ}
    (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ) :
    0 < exactOptRiskTrace n N ε δ :=
  exactOptRiskGen_pos hn hN one_pos hε hδ

/-- `exactOptRiskOp d n N ε δ` is strictly positive for positive parameters. -/
theorem exactOptRiskOp_pos {d n N : ℕ} {ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ) :
    0 < exactOptRiskOp d n N ε δ :=
  exactOptRiskGen_pos hn hN (Nat.cast_pos.mpr hd) hε hδ

/-- In the interior Bures regime (`2 ≤ N` and `√c * δ ≤ (N - 1) * ε`), `exactAuxPenalty` equals
`homAuxPenalty` with `N - 1` auxiliary samples in place of `N`. -/
theorem exactAuxPenalty_eq_homAuxPenalty_sub_one {N : ℕ} {c ε δ : ℝ}
    (hN : 2 ≤ N) (hreg : Real.sqrt c * δ ≤ ((N : ℝ) - 1) * ε) :
    exactAuxPenalty N c ε δ = homAuxPenalty (N - 1) c ε δ := by
  have h1 : 1 ≤ N := by omega
  rw [exactAuxPenalty_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hN, hreg⟩ h,
    homAuxPenalty_def, Nat.cast_sub h1, Nat.cast_one]

/-- Interior-regime reduction of `exactOptWeightFrobenius` to `N - 1`. -/
theorem exactOptWeightFrobenius_eq_optWeightFrobenius_sub_one {d n N : ℕ} {ε δ : ℝ}
    (hN : 2 ≤ N) (hreg : Real.sqrt (Real.sqrt d) * δ ≤ ((N : ℝ) - 1) * ε) :
    exactOptWeightFrobenius d n N ε δ = optWeightFrobenius d n (N - 1) ε δ := by
  rw [exactOptWeightFrobenius_def, exactOptWeightGen_def,
    exactAuxPenalty_eq_homAuxPenalty_sub_one hN hreg, ← optWeightFrobenius_eq_homAuxPenalty]

/-- Interior-regime reduction of `exactOptRiskFrobenius` to `N - 1`. -/
theorem exactOptRiskFrobenius_eq_optRiskFrobenius_sub_one {d n N : ℕ} {ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 2 ≤ N) (hε : 0 < ε) (hδ : 0 < δ)
    (hreg : Real.sqrt (Real.sqrt d) * δ ≤ ((N : ℝ) - 1) * ε) :
    exactOptRiskFrobenius d n N ε δ = optRiskFrobenius d n (N - 1) ε δ := by
  rw [exactOptRiskFrobenius_def, exactOptRiskGen_def,
    exactAuxPenalty_eq_homAuxPenalty_sub_one hN hreg,
    ← optRiskFrobenius_eq_homAuxPenalty hd hn (by omega) hε hδ]

/-- Interior-regime reduction of `exactOptWeightTrace` to `N - 1`. -/
theorem exactOptWeightTrace_eq_optWeightTrace_sub_one {n N : ℕ} {ε δ : ℝ}
    (hN : 2 ≤ N) (hreg : δ ≤ ((N : ℝ) - 1) * ε) :
    exactOptWeightTrace n N ε δ = optWeightTrace n (N - 1) ε δ := by
  rw [exactOptWeightTrace_def, exactOptWeightGen_def,
    exactAuxPenalty_eq_homAuxPenalty_sub_one hN (by simpa using hreg),
    ← optWeightTrace_eq_homAuxPenalty]

/-- Interior-regime reduction of `exactOptRiskTrace` to `N - 1`. -/
theorem exactOptRiskTrace_eq_optRiskTrace_sub_one {n N : ℕ} {ε δ : ℝ}
    (hn : 0 < n) (hN : 2 ≤ N) (hε : 0 < ε) (hδ : 0 < δ) (hreg : δ ≤ ((N : ℝ) - 1) * ε) :
    exactOptRiskTrace n N ε δ = optRiskTrace n (N - 1) ε δ := by
  rw [exactOptRiskTrace_def, exactOptRiskGen_def,
    exactAuxPenalty_eq_homAuxPenalty_sub_one hN (by simpa using hreg),
    ← optRiskTrace_eq_homAuxPenalty hn (by omega) hε hδ]

/-- Interior-regime reduction of `exactOptWeightOp` to `N - 1`. -/
theorem exactOptWeightOp_eq_optWeightOp_sub_one {d n N : ℕ} {ε δ : ℝ}
    (hN : 2 ≤ N) (hreg : Real.sqrt d * δ ≤ ((N : ℝ) - 1) * ε) :
    exactOptWeightOp d n N ε δ = optWeightOp d n (N - 1) ε δ := by
  rw [exactOptWeightOp_def, exactOptWeightGen_def,
    exactAuxPenalty_eq_homAuxPenalty_sub_one hN hreg, ← optWeightOp_eq_homAuxPenalty]

/-- Interior-regime reduction of `exactOptRiskOp` to `N - 1`. -/
theorem exactOptRiskOp_eq_optRiskOp_sub_one {d n N : ℕ} {ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 2 ≤ N) (hε : 0 < ε) (hδ : 0 < δ)
    (hreg : Real.sqrt d * δ ≤ ((N : ℝ) - 1) * ε) :
    exactOptRiskOp d n N ε δ = optRiskOp d n (N - 1) ε δ := by
  rw [exactOptRiskOp_def, exactOptRiskGen_def,
    exactAuxPenalty_eq_homAuxPenalty_sub_one hN hreg,
    ← optRiskOp_eq_homAuxPenalty hd hn (by omega) hε hδ]

/-- Strict finite-`N` gap between homoscedastic and unrestricted minimax Frobenius risk. -/
theorem optRiskFrobenius_lt_exactOptRiskFrobenius {d n N : ℕ} {ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ) :
    optRiskFrobenius d n N ε δ < exactOptRiskFrobenius d n N ε δ := by
  have hc : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  rw [optRiskFrobenius_eq_homAuxPenalty hd hn hN hε hδ, exactOptRiskFrobenius_def,
    exactOptRiskGen_def]
  exact harmonic_prod_strictMono (homAuxPenalty_pos hN hc.le hε hδ)
    (div_pos hc (Nat.cast_pos.mpr hn)) (homAuxPenalty_lt_exactAuxPenalty hN hc hε hδ)

/-- Strict finite-`N` gap between homoscedastic and unrestricted minimax trace risk. -/
theorem optRiskTrace_lt_exactOptRiskTrace {n N : ℕ} {ε δ : ℝ}
    (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ) :
    optRiskTrace n N ε δ < exactOptRiskTrace n N ε δ := by
  rw [optRiskTrace_eq_homAuxPenalty hn hN hε hδ, exactOptRiskTrace_def, exactOptRiskGen_def]
  exact harmonic_prod_strictMono (homAuxPenalty_pos hN zero_le_one hε hδ)
    (div_pos one_pos (Nat.cast_pos.mpr hn)) (homAuxPenalty_lt_exactAuxPenalty hN one_pos hε hδ)

/-- Strict finite-`N` gap between homoscedastic and unrestricted minimax operator-norm risk. -/
theorem optRiskOp_lt_exactOptRiskOp {d n N : ℕ} {ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ) :
    optRiskOp d n N ε δ < exactOptRiskOp d n N ε δ := by
  have hc : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [optRiskOp_eq_homAuxPenalty hd hn hN hε hδ, exactOptRiskOp_def, exactOptRiskGen_def]
  exact harmonic_prod_strictMono (homAuxPenalty_pos hN hc.le hε hδ)
    (div_pos hc (Nat.cast_pos.mpr hn)) (homAuxPenalty_lt_exactAuxPenalty hN hc hε hδ)

/-- For positive parameters, `paperReportedRiskFrobenius` agrees with `optRiskFrobenius` if and
only if `ε ^ 2 = 1`. -/
theorem paperReportedRiskFrobenius_eq_optRiskFrobenius_iff {d n N : ℕ} {ε δ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) (hδ : 0 < δ) :
    paperReportedRiskFrobenius d n N ε δ = optRiskFrobenius d n N ε δ ↔ ε ^ 2 = 1 := by
  have hd' : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hnum : 0 < Real.sqrt d * (δ ^ 2 / ε ^ 2 * Real.sqrt d + N) := by positivity
  have hden₁ : 0 < δ ^ 2 / ε ^ 2 * Real.sqrt d * (n + N) + ε ^ 2 * n * N := by positivity
  have hden₂ : 0 < δ ^ 2 / ε ^ 2 * Real.sqrt d * (n + N) + n * N := by positivity
  rw [paperReportedRiskFrobenius_def, optRiskFrobenius_def, div_eq_div_iff hden₁.ne' hden₂.ne']
  refine ⟨fun h ↦ ?_, fun h1 ↦ by rw [h1, one_mul]⟩
  have h' := mul_left_cancel₀ hnum.ne' (by linarith :
    Real.sqrt d * (δ ^ 2 / ε ^ 2 * Real.sqrt d + N) *
      (δ ^ 2 / ε ^ 2 * Real.sqrt d * (n + N) + n * N) =
    Real.sqrt d * (δ ^ 2 / ε ^ 2 * Real.sqrt d + N) *
      (δ ^ 2 / ε ^ 2 * Real.sqrt d * (n + N) + ε ^ 2 * n * N))
  have hmul : (n : ℝ) * N * (ε ^ 2 - 1) = 0 := by linarith
  linarith [(mul_eq_zero.mp hmul).resolve_left (mul_pos hn' hN').ne']

end WeightAndRiskBridges

/-! ### 2. Unbounded Bias (`A + B ≠ 1`) and Euclidean Ball Maximization -/

private abbrev specNorm {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  @Norm.norm (Matrix (Fin d) (Fin d) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm S

private lemma norm_single_zero {d : ℕ} (hd : 0 < d) :
    ‖(EuclideanSpace.single ⟨0, hd⟩ 1 : EuclideanSpace ℝ (Fin d))‖ = 1 :=
  (PiLp.norm_single (p := 2) (β := fun _ : Fin d ↦ ℝ) ⟨0, hd⟩ (1 : ℝ)).trans norm_one

section BiasAndBall

open scoped Matrix.Norms.L2Operator in
private lemma norm_toEuclideanLin_le_specNorm {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖K.toEuclideanLin x‖ ≤ specNorm K * ‖x‖ := by
  exact K.toEuclideanLin.toContinuousLinearMap.le_opNorm x |>.trans_eq
    (by rw [specNorm, Matrix.l2_opNorm_def]; rfl)

/-- If `A + B ≠ 1`, then the squared common-mean bias `‖A μ + B μ - μ‖²` takes arbitrarily large
values as `μ` ranges over `EuclideanSpace ℝ (Fin d)`. -/
theorem exists_norm_bias_sq_gt_of_add_ne_one {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hAB : A + B ≠ 1) (M : ℝ) :
    ∃ μ : EuclideanSpace ℝ (Fin d),
      M < ‖A.toEuclideanLin μ + B.toEuclideanLin μ - μ‖ ^ 2 := by
  have hne : (A + B - 1).toEuclideanLin ≠ 0 := fun h0 ↦
    hAB (sub_eq_zero.mp
      ((Matrix.toEuclideanLin (n := Fin d) (m := Fin d) (𝕜 := ℝ)).map_eq_zero_iff.mp h0))
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin d), (A + B - 1).toEuclideanLin v ≠ 0 := by
    by_contra! hall; exact hne (LinearMap.ext hall)
  have hnv : 0 < ‖(A + B - 1).toEuclideanLin v‖ := norm_pos_iff.mpr hv
  let t : ℝ := Real.sqrt (max M 0 + 1) / ‖(A + B - 1).toEuclideanLin v‖
  refine ⟨t • v, ?_⟩
  have hlin : A.toEuclideanLin (t • v) + B.toEuclideanLin (t • v) - t • v =
      t • (A + B - 1).toEuclideanLin v := by
    rw [← map_smul (A + B - 1).toEuclideanLin]
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, Matrix.toLpLin_one,
      LinearMap.id_apply]
  rw [hlin, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow,
    Real.sq_sqrt (by positivity : 0 ≤ max M 0 + 1), div_mul_cancel₀ _ (pow_ne_zero 2 hnv.ne')]
  linarith [le_max_left M 0]

/-- In positive dimension `0 < d`, every `d × d` real matrix `K` admits a unit vector `u` on which
`‖K.toEuclideanLin u‖` attains the Euclidean operator norm of `K`. -/
theorem exists_unit_norm_mulVec_eq_opNorm {d : ℕ} (hd : 0 < d) (K : Matrix (Fin d) (Fin d) ℝ) :
    ∃ u : EuclideanSpace ℝ (Fin d),
      ‖u‖ = 1 ∧
        ‖K.toEuclideanLin u‖ =
          @Norm.norm (Matrix (Fin d) (Fin d) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm K := by
  open scoped Matrix.Norms.L2Operator in
  let S : Set (EuclideanSpace ℝ (Fin d)) := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : e₀ ∈ S := mem_sphere_zero_iff_norm.mpr (norm_single_zero hd)
  have hcomp : IsCompact S := isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1
  let T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    K.toEuclideanLin.toContinuousLinearMap
  have hcont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖T x‖) S :=
    T.continuous.norm.continuousOn
  obtain ⟨u, huS, humax⟩ := hcomp.exists_isMaxOn ⟨e₀, he₀⟩ hcont
  have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp huS
  refine ⟨u, hu1, le_antisymm ?_ ?_⟩
  · have hle := T.le_opNorm u
    rw [hu1, mul_one] at hle
    exact hle.trans_eq (Matrix.l2_opNorm_def K).symm
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound T (norm_nonneg _) fun x ↦ ?_
    by_cases hx : x = 0
    · subst hx; simp
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hxS : (‖x‖⁻¹ • x) ∈ S := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hnx), inv_mul_cancel₀ hnx.ne']
      have hle : ‖T (‖x‖⁻¹ • x)‖ ≤ ‖T u‖ := humax hxS
      rwa [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnx),
        inv_mul_le_iff₀ hnx, mul_comm] at hle

/-- Over the closed Euclidean ball `{w | ‖w‖² ≤ r²}` (`0 < d`, `0 ≤ r`), the maximum of
`‖K.toEuclideanLin w‖²` is `‖K‖_op² * r²`. -/
theorem isGreatest_norm_mulVec_sq_ball {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 ≤ r)
    (K : Matrix (Fin d) (Fin d) ℝ) :
    IsGreatest
      { y : ℝ | ∃ w : EuclideanSpace ℝ (Fin d), ‖w‖ ^ 2 ≤ r ^ 2 ∧ y = ‖K.toEuclideanLin w‖ ^ 2 }
      ((@Norm.norm (Matrix (Fin d) (Fin d) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm K) ^ 2 *
        r ^ 2) := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨u, hu1, huK⟩ := exists_unit_norm_mulVec_eq_opNorm hd K
  refine ⟨⟨r • u, ?_, ?_⟩, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, hu1, mul_one]
  · rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, huK, mul_pow, mul_comm]
  · rintro _ ⟨w, hw, rfl⟩
    have hnw : ‖w‖ ≤ r := (sq_le_sq₀ (norm_nonneg w) hr).mp hw
    have hKw : ‖K.toEuclideanLin w‖ ≤ specNorm K * r :=
      (norm_toEuclideanLin_le_specNorm K w).trans (mul_le_mul_of_nonneg_left hnw (norm_nonneg K))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hKw 2

end BiasAndBall

/-! ### 3. Bures Trace Inequality and Exact Auxiliary Covariance Maximization -/

section BuresAndAuxShift

open scoped Matrix.Norms.Frobenius in
private lemma nuclearNorm_transpose_mul_le_frob_mul {d : ℕ}
    (L M : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.nuclearNorm (Lᵀ * M) ≤ ‖L‖ * ‖M‖ := by
  by_cases hL : L = 0
  · subst hL; simp
  · by_cases hM : M = 0
    · subst hM; simp
    · have hLp : 0 < ‖L‖ := norm_pos_iff.mpr hL
      have hMp : 0 < ‖M‖ := norm_pos_iff.mpr hM
      have hamgm := Matrix.two_mul_nuclearNorm_transpose_mul_le_sq_add_sq (‖L‖⁻¹ • L) (‖M‖⁻¹ • M)
      have hnL : ‖‖L‖⁻¹ • L‖ ^ 2 = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hLp), inv_mul_cancel₀ hLp.ne',
          one_pow]
      have hnM : ‖‖M‖⁻¹ • M‖ ^ 2 = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hMp), inv_mul_cancel₀ hMp.ne',
          one_pow]
      have hsmul : (‖L‖⁻¹ • L)ᵀ * (‖M‖⁻¹ • M) = (‖L‖ * ‖M‖)⁻¹ • (Lᵀ * M) := by
        rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, _root_.mul_inv_rev,
          mul_comm ‖M‖⁻¹]
      rw [hnL, hnM, hsmul, Matrix.nuclearNorm_smul,
        abs_of_pos (inv_pos.mpr (mul_pos hLp hMp))] at hamgm
      have hle : (‖L‖ * ‖M‖)⁻¹ * Matrix.nuclearNorm (Lᵀ * M) ≤ 1 := by linarith
      rwa [inv_mul_le_iff₀ (mul_pos hLp hMp), mul_one] at hle

/-- **Bures trace Cauchy–Schwarz inequality**: for positive-semidefinite matrices `S₁, S₂`,
`tr((S₁^(1/2) S₂ S₁^(1/2))^(1/2)) ≤ √(tr S₁) * √(tr S₂)`. -/
theorem trace_sqrt_mul_le_sqrt_trace_mul {d : ℕ} {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hX : S₁.PosSemidef) (hZ : S₂.PosSemidef) :
    (CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁)).trace ≤
      Real.sqrt S₁.trace * Real.sqrt S₂.trace := by
  open scoped Matrix.Norms.Frobenius in
  have hLX : CFC.sqrt S₁ * (CFC.sqrt S₁)ᵀ = S₁ := hX.sqrt_mul_transpose_sqrt
  have hLZ : CFC.sqrt S₂ * (CFC.sqrt S₂)ᵀ = S₂ := hZ.sqrt_mul_transpose_sqrt
  have hnX : Real.sqrt S₁.trace = ‖CFC.sqrt S₁‖ := by
    have hsq : S₁.trace = ‖CFC.sqrt S₁‖ ^ 2 := by
      rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, Matrix.trace_mul_comm, hLX]
    rw [hsq, Real.sqrt_sq (norm_nonneg _)]
  have hnZ : Real.sqrt S₂.trace = ‖CFC.sqrt S₂‖ := by
    have hsq : S₂.trace = ‖CFC.sqrt S₂‖ ^ 2 := by
      rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, Matrix.trace_mul_comm, hLZ]
    rw [hsq, Real.sqrt_sq (norm_nonneg _)]
  have htr : (CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁)).trace =
      Matrix.nuclearNorm ((CFC.sqrt S₁)ᵀ * CFC.sqrt S₂) := by
    have h1 := Matrix.trace_sqrt_sqrt_mul_transpose_mul_self_eq_nuclearNorm
      (CFC.sqrt S₁) (CFC.sqrt S₂)
    rwa [hLX, hLZ] at h1
  rw [htr, hnX, hnZ]
  exact nuclearNorm_transpose_mul_le_frob_mul (CFC.sqrt S₁) (CFC.sqrt S₂)

/-- **Trace square-root lower bound on centered Bures squared distance**: for positive-semidefinite
`S₁, S₂`, `(√(tr S₂) - √(tr S₁))² ≤ TauCeti.gaussianWassersteinSq 0 0 S₁ S₂`. -/
theorem sq_sub_sqrt_trace_le_gaussianWassersteinSq_zero {d : ℕ}
    {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ} (hX : S₁.PosSemidef) (hZ : S₂.PosSemidef) :
    (Real.sqrt S₂.trace - Real.sqrt S₁.trace) ^ 2 ≤ TauCeti.gaussianWassersteinSq 0 0 S₁ S₂ := by
  have hsqX : Real.sqrt S₁.trace ^ 2 = S₁.trace := Real.sq_sqrt hX.trace_nonneg
  have hsqZ : Real.sqrt S₂.trace ^ 2 = S₂.trace := Real.sq_sqrt hZ.trace_nonneg
  have hcs := trace_sqrt_mul_le_sqrt_trace_mul hX hZ
  rw [TauCeti.gaussianWassersteinSq_def, sub_self, norm_zero, zero_pow two_ne_zero, zero_add]
  nlinarith

/-- **Exact Bures scaling identity**: for positive-semidefinite `S₁` and `0 ≤ a`, scaling the
second covariance by `a ^ 2` gives `TauCeti.gaussianWassersteinSq 0 0 S₁ (a ^ 2 • S₁) =
(a - 1) ^ 2 * S₁.trace`. -/
theorem gaussianWassersteinSq_zero_smul_sq {d : ℕ} {S₁ : Matrix (Fin d) (Fin d) ℝ}
    (hX : S₁.PosSemidef) {a : ℝ} (ha : 0 ≤ a) :
    TauCeti.gaussianWassersteinSq 0 0 S₁ (a ^ 2 • S₁) = (a - 1) ^ 2 * S₁.trace := by
  open scoped Matrix.Norms.Frobenius in
  let L : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt S₁
  have hL : L * Lᵀ = S₁ := hX.sqrt_mul_transpose_sqrt
  have haL : (a • L) * (a • L)ᵀ = a ^ 2 • S₁ := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, hL]
  have hnL : ‖L‖ ^ 2 = S₁.trace := by
    rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, Matrix.trace_mul_comm, hL]
  have hpsd : (Lᵀ * L).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self L
  have hgw := Matrix.gaussianWassersteinSq_zero_eq_frobenius_sub_nuclearNorm L (a • L)
  rw [hL, haL] at hgw
  rw [hgw, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, mul_pow, Matrix.mul_smul,
    Matrix.nuclearNorm_smul, abs_of_nonneg ha, Matrix.nuclearNorm_of_posSemidef hpsd,
    Matrix.trace_mul_comm Lᵀ L, hL, hnL]
  ring

/-- Mean-covariance decomposition of `TauCeti.gaussianWassersteinSq`. -/
theorem gaussianWassersteinSq_eq_norm_sub_sq_add_zero {d : ℕ}
    (μX μZ : EuclideanSpace ℝ (Fin d)) (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) :
    TauCeti.gaussianWassersteinSq μX μZ S₁ S₂ =
      ‖μX - μZ‖ ^ 2 + TauCeti.gaussianWassersteinSq 0 0 S₁ S₂ := by
  rw [TauCeti.gaussianWassersteinSq_def, TauCeti.gaussianWassersteinSq_def, sub_self, norm_zero,
    zero_pow two_ne_zero]; ring

/-- Scalar quadratic trade-off `(ε² - u²) / δ² + N⁻¹ * (√c + u / δ)²` between mean shift and
covariance trace inflation at Bures covariance radius `u ∈ [0, ε]`. -/
def auxShiftQuad (N : ℕ) (c ε δ u : ℝ) : ℝ :=
  (ε ^ 2 - u ^ 2) / δ ^ 2 + (N : ℝ)⁻¹ * (Real.sqrt c + u / δ) ^ 2

/-- Definitional expansion of `auxShiftQuad`. -/
theorem auxShiftQuad_def (N : ℕ) (c ε δ u : ℝ) :
    auxShiftQuad N c ε δ u = (ε ^ 2 - u ^ 2) / δ ^ 2 + (N : ℝ)⁻¹ * (Real.sqrt c + u / δ) ^ 2 := rfl

/-- At zero covariance shift `u = 0` (`0 ≤ c`), `auxShiftQuad N c ε δ 0` reduces to
`homAuxPenalty N c ε δ`. -/
theorem auxShiftQuad_zero_of_nonneg (N : ℕ) {c : ℝ} (hc : 0 ≤ c) (ε δ : ℝ) :
    auxShiftQuad N c ε δ 0 = homAuxPenalty N c ε δ := by
  rw [auxShiftQuad_def, homAuxPenalty_def, zero_pow two_ne_zero, sub_zero, zero_div, add_zero,
    Real.sq_sqrt hc]
  ring

/-- Over `u ∈ Set.Icc 0 ε` (`0 < N, c, ε, δ`), `auxShiftQuad N c ε δ` attains its exact maximum
`exactAuxPenalty N c ε δ`. -/
theorem isGreatest_auxShiftQuad_Icc {N : ℕ} {c ε δ : ℝ}
    (hN : 0 < N) (hc : 0 < c) (hε : 0 < ε) (hδ : 0 < δ) :
    IsGreatest (auxShiftQuad N c ε δ '' Set.Icc 0 ε) (exactAuxPenalty N c ε δ) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [exactAuxPenalty_def]
  set s := Real.sqrt c
  have hrc : s ^ 2 = c := Real.sq_sqrt hc.le
  split_ifs with hcond
  · obtain ⟨hN2, hreg⟩ := hcond
    have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN2; linarith
    let u₀ : ℝ := s * δ / ((N : ℝ) - 1)
    have hu₀_mem : u₀ ∈ Set.Icc 0 ε :=
      ⟨div_nonneg (mul_nonneg (Real.sqrt_nonneg c) hδ.le) hN1.le,
        (div_le_iff₀ hN1).mpr (by linarith)⟩
    have hident : ∀ u : ℝ,
        ε ^ 2 / δ ^ 2 + c / ((N : ℝ) - 1) - auxShiftQuad N c ε δ u =
          ((N : ℝ) - 1) / ((N : ℝ) * δ ^ 2) * (u - u₀) ^ 2 := fun u ↦ by
      rw [auxShiftQuad_def]; change ε ^ 2 / δ ^ 2 + c / ((N : ℝ) - 1) -
        ((ε ^ 2 - u ^ 2) / δ ^ 2 + (N : ℝ)⁻¹ * (s + u / δ) ^ 2) = _
      rw [← hrc]; dsimp only [u₀]; field_simp [hN'.ne', hN1.ne', hδ.ne']; ring
    refine ⟨⟨u₀, hu₀_mem, ?_⟩, ?_⟩
    · linarith [hident u₀, show ((N : ℝ) - 1) / ((N : ℝ) * δ ^ 2) * (u₀ - u₀) ^ 2 = 0 by ring]
    · rintro _ ⟨u, -, rfl⟩
      have hnn : 0 ≤ ((N : ℝ) - 1) / ((N : ℝ) * δ ^ 2) * (u - u₀) ^ 2 := by positivity
      linarith [hident u]
  · refine ⟨⟨ε, ⟨hε.le, le_rfl⟩, ?_⟩, ?_⟩
    · rw [auxShiftQuad_def, sub_self, zero_div, zero_add]
    · rintro _ ⟨u, ⟨hu0, huε⟩, rfl⟩
      have hident :
          (N : ℝ) * ((N : ℝ)⁻¹ * (s + ε / δ) ^ 2 - auxShiftQuad N c ε δ u) =
            ((ε - u) / δ) * (2 * s - ((N : ℝ) - 1) * ((ε + u) / δ)) := by
        rw [auxShiftQuad_def]; field_simp [hN'.ne', hδ.ne']; ring
      have hfac₂ : 0 ≤ 2 * s - ((N : ℝ) - 1) * ((ε + u) / δ) := by
        have hs_nn : 0 ≤ s := Real.sqrt_nonneg c
        by_cases hN2 : 2 ≤ N
        · have hN1_nn : 0 ≤ (N : ℝ) - 1 := by
            have : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN2; linarith
          have hlt : ((N : ℝ) - 1) * ε < s * δ := lt_of_not_ge fun hge ↦ hcond ⟨hN2, hge⟩
          have hle1 : ((N : ℝ) - 1) * (ε / δ) ≤ s := by
            rw [← mul_div_assoc]; exact ((div_lt_iff₀ hδ).mpr hlt).le
          have hle2 : ((N : ℝ) - 1) * ((ε + u) / δ) ≤ ((N : ℝ) - 1) * (2 * (ε / δ)) :=
            mul_le_mul_of_nonneg_left
              (by rw [show 2 * (ε / δ) = (ε + ε) / δ by ring]
                  exact div_le_div_of_nonneg_right (by linarith) hδ.le) hN1_nn
          linarith
        · have hN1 : N = 1 := by omega
          subst hN1; norm_num; linarith
      have hmul_nn :
          0 ≤ (N : ℝ) * ((N : ℝ)⁻¹ * (s + ε / δ) ^ 2 - auxShiftQuad N c ε δ u) :=
        hident ▸ mul_nonneg (div_nonneg (sub_nonneg.mpr huε) hδ.le) hfac₂
      linarith [nonneg_of_mul_nonneg_right hmul_nn hN']

end BuresAndAuxShift

end Papers.arxiv_2501_18095
