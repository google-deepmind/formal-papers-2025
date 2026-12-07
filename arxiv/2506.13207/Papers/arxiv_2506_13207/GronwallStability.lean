module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyu Li, Chen Fei, Weiyin Fei, "Research on
   Optimal Control Problem Based on Reinforcement Learning under Knightian Uncertainty",
   arXiv:2506.13207v2, https://arxiv.org/abs/2506.13207v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_13207.ClosedLoopStability

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary

/-!
# Appendix A Grönwall Analysis and Fixed-`x` Lemma 1 Counterexample

This module formalizes Appendix A (`\label{eq:A.1}`–`\label{eq:A.4}`) of `arXiv:2506.13207v2` and
its sharp fixed-`x` refutation under standard Lean axioms:

1. **Appendix A Grönwall rate (`appendixAAlpha`, `appendixA_alpha_sufficient`)**:
   Proves the sufficient half `appendixAAlpha < ρ` implying global-in-`x` transversality, `L²`
   integrability, and closed-loop admissibility for both `θ*(x)` and `u*(x)`.
2. **Non-necessity refutation (`not_appendixA_alpha_necessary`)**:
   Exhibits admissible positive-definite LQ parameters where global admissibility, transversality,
   and `L²` integrability hold for all `x : ℝ` despite `¬ (appendixAAlpha ... < ρ)`
   (`ρ ≤ appendixAAlpha`).
3. **Fixed-`x` Lemma 1 and Proposition 2 `(b) → (a)` refutation (`lemma1_fixed_x_counterexample`)**:
   Exhibits an admissible parameter configuration at `x = 0` satisfying all standing hypotheses and
   concave HJB equations `(17)`/`(22)` where `x*` vanishes almost surely (`u* ∈ 𝒜^{ne}(0)`,
   `V^{ne}(0) = 0`, non-exploratory `(i)` and `(ii)` hold) while `X*` fails `(i)`, `(ii)`, and
   `θ* ∈ 𝒜(0)`.

## Source correspondence

Formalizes Section V-B (`document.tex`, lines 735–767) and Appendix A (`document.tex`, lines
892–1064) of `document.tex` (`arXiv:2506.13207v2`).

## Formalization Notes

1. **Fixed-`x` Lemma 1 (`document.tex`, lines 763–766) and fixed-`x` Proposition 2 `(b) → (a)`**:
   At `(x, A, F, C, D, M, I, K, P, Q, σLow, σHigh, ρ, lam) = (0, 1, 0, 0, 1, 1, 2, 1, 0, 0,
   1 / 2, 1, 1, 1)` with `(α₂, α₁, α₀) = (-1, 0, 0)`, `x* ≡ 0` while `C₁ = 1 / 2 > 0` drives `X*`
   above the discount threshold (`lemma1_fixed_x_counterexample`).
2. **Non-necessity of Appendix A `(A.1)`/`(A.3)` (`document.tex`, lines 949, 1008, 1057–1061)**:
   The conservative Young slack in `appendixAAlpha` can exceed `ρ` even when closed-loop
   stability holds globally (`not_appendixA_alpha_necessary`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2506_13207

/-! ### 1. Appendix A Grönwall rate and counterexamples -/

section AppendixAGronwall

private lemma sigmaFinite_nnvolume_gw : SigmaFinite nnvolume :=
  ⟨⟨⟨fun n : ℕ ↦ Set.Iic (n : ℝ≥0), fun _ ↦ trivial, fun n ↦ by
    have heq : Set.Iic (n : ℝ≥0) = Set.Icc 0 (n : ℝ≥0) := by ext s; simp
    rw [heq]; exact isCompact_Icc.measure_lt_top,
    by ext s; simp [exists_nat_ge]⟩⟩⟩

/-- Appendix A `(A.1)`/`(A.3)` conservative exponential Grönwall growth rate
`2 * A₁ + σHigh ^ 2 * B₁ ^ 2 + |2 * A₂ + 2 * σHigh ^ 2 * B₁ * B₂| / 2`. -/
def appendixAAlpha (A F C D I Q K σHigh α₂ α₁ : ℝ) : ℝ :=
  2 * closedLoopA1 A F C D I K σHigh α₂ + σHigh ^ 2 * (closedLoopB1 F C D I K σHigh α₂) ^ 2 +
    |2 * closedLoopA2 F D Q K σHigh α₂ α₁ +
      2 * σHigh ^ 2 * closedLoopB1 F C D I K σHigh α₂ * closedLoopB2 F D Q K σHigh α₂ α₁| / 2

/-- Definitional unfolding of `appendixAAlpha`. -/
theorem appendixAAlpha_def (A F C D I Q K σHigh α₂ α₁ : ℝ) :
    appendixAAlpha A F C D I Q K σHigh α₂ α₁ =
      2 * closedLoopA1 A F C D I K σHigh α₂ + σHigh ^ 2 * (closedLoopB1 F C D I K σHigh α₂) ^ 2 +
        |2 * closedLoopA2 F D Q K σHigh α₂ α₁ +
          2 * σHigh ^ 2 * closedLoopB1 F C D I K σHigh α₂ *
            closedLoopB2 F D Q K σHigh α₂ α₁| / 2 := by rfl

/-- Sound sufficient half of Appendix A: `appendixAAlpha ... < ρ` dominates
`2 * A₁ + σHigh ^ 2 * B₁ ^ 2` and therefore implies global-in-`x` Lemma 1 `(i)`, `(ii)`, and
admissibility of `θ*(x)` and `u*(x)`. -/
theorem appendixA_alpha_sufficient {σLow σHigh ρ K lam α₂ : ℝ}
    (h₀ : 0 ≤ σLow) (hσ : σLow ≤ σHigh) (hρ : 0 < ρ) (hK : 0 < K) (hlam : 0 < lam)
    (hα₂ : α₂ ≤ 0) {A F C D M I P Q α₁ : ℝ}
    (hα : appendixAAlpha A F C D I Q K σHigh α₂ α₁ < ρ) :
    (∀ x : ℝ, TransversalityCondition σLow σHigh ρ
      (exploratoryState A F C D x
        (optimalExploratoryControl A F C D I Q K σHigh lam α₂ α₁ x))) ∧
    (∀ x : ℝ, TransversalityCondition σLow σHigh ρ
      (nonExploratoryState A F C D x
        (optimalNonExploratoryControl A F C D I Q K σHigh α₂ α₁ x))) ∧
    (∀ x : ℝ, IsAdmissibleExploratoryLQControl A F C D M I K P Q σLow σHigh ρ lam x
      (optimalExploratoryControl A F C D I Q K σHigh lam α₂ α₁ x)) ∧
    (∀ x : ℝ, IsAdmissibleNonExploratoryLQControl A F C D M I K P Q σLow σHigh ρ x
      (optimalNonExploratoryControl A F C D I Q K σHigh α₂ α₁ x)) := by
  have hdom : 2 * closedLoopA1 A F C D I K σHigh α₂ +
      σHigh ^ 2 * (closedLoopB1 F C D I K σHigh α₂) ^ 2 < ρ := by
    rw [appendixAAlpha_def] at hα
    linarith [div_nonneg (abs_nonneg (2 * closedLoopA2 F D Q K σHigh α₂ α₁ +
      2 * σHigh ^ 2 * closedLoopB1 F C D I K σHigh α₂ *
        closedLoopB2 F D Q K σHigh α₂ α₁)) zero_le_two]
  have hl1 := lemma1_global_iff h₀ hσ hρ hK hlam hα₂ A F C D I Q α₁
  have hl2 := lemma1_global_admissible_iff h₀ hσ hρ hK hlam hα₂ A F C D M I P Q α₁
  exact ⟨hl1.1.mp hdom, hl1.2.1.mp hdom, hl2.1.mp hdom, hl2.2.mp hdom⟩

/-- Concrete positive-definite counterexample refuting the necessity claim `ρ > α` of Appendix A
`(A.1)`–`(A.4)` (`document.tex`, lines 1057–1061): on admissible positive-definite LQ parameters
`(A, F, C, D, M, I, K, P, Q, σLow, σHigh, ρ, lam) = (-2, 1, 0, 0, 6, 0, 1, 40, 0, 1 / 2, 1, 1, 1)`
with unique concave HJB root `(α₂, α₁, α₀) = (-1, -10, 50)`, closed-loop admissibility,
transversality `(i)`, and integrability `(ii)` all hold for every `x : ℝ`, yet
`¬ (appendixAAlpha ... < ρ)` (`ρ = 1 ≤ 4 = appendixAAlpha`). -/
theorem not_appendixA_alpha_necessary :
    let A : ℝ := -2; let F : ℝ := 1; let C : ℝ := 0; let D : ℝ := 0
    let M : ℝ := 6; let I : ℝ := 0; let K : ℝ := 1; let P : ℝ := 40; let Q : ℝ := 0
    let σLow : ℝ := 1 / 2; let σHigh : ℝ := 1; let ρ : ℝ := 1; let lam : ℝ := 1
    let α₂ : ℝ := -1; let α₁ : ℝ := -10; let α₀ : ℝ := 50
    let k₀Expl : ℝ := α₀ + (lam / (2 * ρ)) *
      (Real.log (2 * Real.pi * Real.exp 1 * lam / lqConcaveCurv K D σHigh α₂) - 1)
    0 < σLow ∧ σLow ≤ σHigh ∧ 0 < ρ ∧ 0 ≤ M ∧ 0 < K ∧ 0 < lam ∧ I ^ 2 / K < M ∧
      IsNonExploratoryLQHJBRoot A F C D M I K P Q σHigh ρ α₂ α₁ α₀ ∧
      IsExploratoryLQHJBRoot A F C D M I K P Q σHigh ρ lam α₂ α₁ k₀Expl ∧
      (∀ x : ℝ, IsAdmissibleExploratoryLQControl A F C D M I K P Q σLow σHigh ρ lam x
        (optimalExploratoryControl A F C D I Q K σHigh lam α₂ α₁ x)) ∧
      (∀ x : ℝ, IsAdmissibleNonExploratoryLQControl A F C D M I K P Q σLow σHigh ρ x
        (optimalNonExploratoryControl A F C D I Q K σHigh α₂ α₁ x)) ∧
      (∀ x : ℝ, TransversalityCondition σLow σHigh ρ
        (exploratoryState A F C D x
          (optimalExploratoryControl A F C D I Q K σHigh lam α₂ α₁ x))) ∧
      (∀ x : ℝ, TransversalityCondition σLow σHigh ρ
        (nonExploratoryState A F C D x
          (optimalNonExploratoryControl A F C D I Q K σHigh α₂ α₁ x))) ∧
      (∀ x : ℝ,
        (∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
          Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦ Real.exp (-ρ * (p.1 : ℝ)) *
              (exploratoryState A F C D x
                (optimalExploratoryControl A F C D I Q K σHigh lam α₂ α₁ x) ϑ p.1 p.2) ^ 2)
            (nnvolume.prod stdWienerInfinitePi)) ∧
        IsScenarioIntegrable σLow σHigh (fun ϑ ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) *
          (exploratoryState A F C D x
            (optimalExploratoryControl A F C D I Q K σHigh lam α₂ α₁ x) ϑ s ω) ^ 2
            ∂nnvolume)) ∧
      (∀ x : ℝ,
        (∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
          Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦ Real.exp (-ρ * (p.1 : ℝ)) *
              (nonExploratoryState A F C D x
                (optimalNonExploratoryControl A F C D I Q K σHigh α₂ α₁ x) ϑ p.1 p.2) ^ 2)
            (nnvolume.prod stdWienerInfinitePi)) ∧
        IsScenarioIntegrable σLow σHigh (fun ϑ ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) *
          (nonExploratoryState A F C D x
            (optimalNonExploratoryControl A F C D I Q K σHigh α₂ α₁ x) ϑ s ω) ^ 2
            ∂nnvolume)) ∧
      ¬ (appendixAAlpha A F C D I Q K σHigh α₂ α₁ < ρ) ∧
      ρ ≤ appendixAAlpha A F C D I Q K σHigh α₂ α₁ := by
  dsimp only
  have hroot : IsNonExploratoryLQHJBRoot (-2) 1 0 0 6 0 1 40 0 1 1 (-1) (-10) 50 := by
    rw [isNonExploratoryLQHJBRoot_iff, lqConcaveCurv_def]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hroot_expl : IsExploratoryLQHJBRoot (-2) 1 0 0 6 0 1 40 0 1 1 1 (-1) (-10)
      (50 + (1 / (2 * 1)) *
        (Real.log (2 * Real.pi * Real.exp 1 * 1 / lqConcaveCurv 1 0 1 (-1)) - 1)) :=
    (isExploratoryLQHJBRoot_iff_isNonExploratoryLQHJBRoot (-2) 1 0 0 6 0 1 40 0 1 one_pos 1
      (-1) (-10) 50).mpr hroot
  have hdom : 2 * closedLoopA1 (-2) 1 0 0 0 1 1 (-1) +
      1 ^ 2 * (closedLoopB1 1 0 0 0 1 1 (-1)) ^ 2 < 1 := by
    rw [closedLoopA1_def, closedLoopB1_def, lqFeedbackGain_def, lqConcaveCurv_def]
    norm_num
  have hl1 := lemma1_global_iff (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    one_pos one_pos one_pos (by norm_num : (-1 : ℝ) ≤ 0) (-2) 1 0 0 0 0 (-10)
  have hl2 := lemma1_global_admissible_iff (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) one_pos one_pos one_pos (by norm_num : (-1 : ℝ) ≤ 0)
    (-2) 1 0 0 6 0 40 0 (-10)
  have halpha : (1 : ℝ) ≤ appendixAAlpha (-2) 1 0 0 0 0 1 1 (-1) (-10) := by
    rw [appendixAAlpha_def, closedLoopA1_def, closedLoopA2_def, closedLoopB1_def,
      closedLoopB2_def, lqFeedbackGain_def, lqFeedbackIntercept_def, lqConcaveCurv_def]
    norm_num
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hroot, hroot_expl, hl2.1.mp hdom, hl2.2.mp hdom, hl1.1.mp hdom, hl1.2.1.mp hdom,
    hl1.2.2.1.mp hdom, hl1.2.2.2.mp hdom, not_lt_of_ge halpha, halpha⟩

/-- Concrete counterexample refuting the fixed-`x` version of Lemma 1 `(i)` and `(ii)`
(`document.tex`, lines 763–766) as well as fixed-`x` Proposition 2 `(b) → (a)` (`document.tex`,
lines 735–753) under ALL standing LQ hypotheses (`0 < σLow ≤ σHigh`, `0 < ρ`, `M ≥ 0`, `K > 0`,
`lam > 0`, `α₂ < 0`, and concave HJB equations `(17)`/`(22)`): at `x = 0` with `(A, F, C, D, M, I,
K, P, Q, σLow, σHigh, ρ, lam) = (1, 0, 0, 1, 1, 2, 1, 0, 0, 1 / 2, 1, 1, 1)` and `(α₂, α₁, α₀) =
(-1, 0, 0)`, the non-exploratory optimal state `x*` vanishes almost surely so `u* ∈ 𝒜^{ne}(0)`,
`V^{ne}(0) = 0`, and non-exploratory transversality & `L²` integrability hold, while the
exploratory optimal state `X*` fails `(i)`, `(ii)`, and `θ* ∈ 𝒜(0)`. -/
theorem lemma1_fixed_x_counterexample :
    let A : ℝ := 1; let F : ℝ := 0; let C : ℝ := 0; let D : ℝ := 1
    let M : ℝ := 1; let I : ℝ := 2; let K : ℝ := 1; let P : ℝ := 0; let Q : ℝ := 0
    let σLow : ℝ := 1 / 2; let σHigh : ℝ := 1; let ρ : ℝ := 1; let lam : ℝ := 1
    let α₂ : ℝ := -1; let α₁ : ℝ := 0; let α₀ : ℝ := 0
    let k₀Expl : ℝ := α₀ + (lam / (2 * ρ)) *
      (Real.log (2 * Real.pi * Real.exp 1 * lam / lqConcaveCurv K D σHigh α₂) - 1)
    let x : ℝ := 0
    let θopt := optimalExploratoryControl A F C D I Q K σHigh lam α₂ α₁ x
    let uopt := optimalNonExploratoryControl A F C D I Q K σHigh α₂ α₁ x
    let X := exploratoryState A F C D x θopt
    let xSt := nonExploratoryState A F C D x uopt
    0 < σLow ∧ σLow ≤ σHigh ∧ 0 < ρ ∧ 0 ≤ M ∧ 0 < K ∧ 0 < lam ∧
      IsNonExploratoryLQHJBRoot A F C D M I K P Q σHigh ρ α₂ α₁ α₀ ∧
      IsExploratoryLQHJBRoot A F C D M I K P Q σHigh ρ lam α₂ α₁ k₀Expl ∧
      IsAdmissibleNonExploratoryLQControl A F C D M I K P Q σLow σHigh ρ x uopt ∧
      nonExploratoryLQObjective A F C D M I K P Q σLow σHigh ρ x uopt =
        quadValue α₂ α₁ α₀ x ∧
      nonExploratoryLQValue A F C D M I K P Q σLow σHigh ρ x = quadValue α₂ α₁ α₀ x ∧
      TransversalityCondition σLow σHigh ρ xSt ∧
      (∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
        Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦
            Real.exp (-ρ * (p.1 : ℝ)) * (xSt ϑ p.1 p.2) ^ 2)
          (nnvolume.prod stdWienerInfinitePi)) ∧
      IsScenarioIntegrable σLow σHigh (fun ϑ ω ↦
        ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) * (xSt ϑ s ω) ^ 2 ∂nnvolume) ∧
      ¬ TransversalityCondition σLow σHigh ρ X ∧
      ¬ Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦
          Real.exp (-ρ * (p.1 : ℝ)) * (X (constVolatility σHigh) p.1 p.2) ^ 2)
        (nnvolume.prod stdWienerInfinitePi) ∧
      ¬ IsAdmissibleExploratoryLQControl A F C D M I K P Q σLow σHigh ρ lam x θopt := by
  dsimp only
  have := sigmaFinite_nnvolume_gw
  let A : ℝ := 1; let F : ℝ := 0; let C : ℝ := 0; let D : ℝ := 1
  let M : ℝ := 1; let I : ℝ := 2; let K : ℝ := 1; let P : ℝ := 0; let Q : ℝ := 0
  let σLow : ℝ := 1 / 2; let σHigh : ℝ := 1; let ρ : ℝ := 1; let lam : ℝ := 1
  let α₂ : ℝ := -1; let α₁ : ℝ := 0; let α₀ : ℝ := 0
  let k₀Expl : ℝ := α₀ + (lam / (2 * ρ)) *
    (Real.log (2 * Real.pi * Real.exp 1 * lam / lqConcaveCurv K D σHigh α₂) - 1)
  have hσ : σLow ≤ σHigh := by norm_num [σLow, σHigh]
  have hρ : 0 < ρ := by norm_num [ρ]
  have hK : 0 < K := by norm_num [K]
  have hroot_ne : IsNonExploratoryLQHJBRoot A F C D M I K P Q σHigh ρ α₂ α₁ α₀ := by
    rw [isNonExploratoryLQHJBRoot_iff, lqConcaveCurv_def]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hroot_expl : IsExploratoryLQHJBRoot A F C D M I K P Q σHigh ρ lam α₂ α₁ k₀Expl :=
    (isExploratoryLQHJBRoot_iff_isNonExploratoryLQHJBRoot A F C D M I K P Q σHigh hρ lam
      α₂ α₁ α₀).mpr hroot_ne
  let uopt := optimalNonExploratoryControl A F C D I Q K σHigh α₂ α₁ 0
  let xopt := optimalNonExploratoryState A F C D I Q K σHigh α₂ α₁ 0
  let xSt := nonExploratoryState A F C D 0 uopt
  have hA1 : closedLoopA1 A F C D I K σHigh α₂ = 1 := by
    rw [closedLoopA1_def, lqFeedbackGain_def, lqConcaveCurv_def]; norm_num
  have hA2 : closedLoopA2 F D Q K σHigh α₂ α₁ = 0 := by
    rw [closedLoopA2_def, lqFeedbackIntercept_def, lqConcaveCurv_def]; norm_num
  have hB1 : closedLoopB1 F C D I K σHigh α₂ = -1 := by
    rw [closedLoopB1_def, lqFeedbackGain_def, lqConcaveCurv_def]; norm_num
  have hB2 : closedLoopB2 F D Q K σHigh α₂ α₁ = 0 := by
    rw [closedLoopB2_def, lqFeedbackIntercept_def, lqConcaveCurv_def]; norm_num
  have hxopt_sol (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :=
    isStrongGSDESolution_optimalNonExploratoryState hϑ A F C D I Q K α₂ α₁ 0
  have hxopt_sq0 (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) (T : ℝ≥0) :
      ∫ ω, (xopt ϑ T ω) ^ 2 ∂stdWienerInfinitePi = 0 := by
    have hgen : ∀ (s : ℝ≥0) (y : ℝ) (_ : SingleWienerSpace),
        2 * y * (closedLoopA1 A F C D I K σHigh α₂ * y + closedLoopA2 F D Q K σHigh α₂ α₁) +
          (closedLoopB1 F C D I K σHigh α₂ * y + closedLoopB2 F D Q K σHigh α₂ α₁) ^ 2 *
            σHigh ^ 2 ≤ 3 * y ^ 2 + 0 := fun s y _ ↦ by
      rw [hA1, hA2, hB1, hB2]; nlinarith
    have hle := (hxopt_sol ϑ hϑ).integral_sq_le_exp_div_gronwall (by norm_num : (0 : ℝ) ≤ 1 / 2)
      hϑ (by norm_num : (3 : ℝ) ≠ 0) hgen T
    have h0 : Real.exp (3 * (T : ℝ)) * (0 : ℝ) ^ 2 +
        ((0 : ℝ) / 3) * (Real.exp (3 * (T : ℝ)) - 1) = 0 := by ring
    exact le_antisymm (h0 ▸ hle) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hxopt_ae0 (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) (T : ℝ≥0) :
      xopt ϑ T =ᵐ[stdWienerInfinitePi] 0 := by
    have hae_sq : (fun ω ↦ (xopt ϑ T ω) ^ 2) =ᵐ[stdWienerInfinitePi] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
        ((hxopt_sol ϑ hϑ).memLp T).integrable_sq).mp (hxopt_sq0 ϑ hϑ T)
    exact hae_sq.mono fun ω hω ↦ sq_eq_zero_iff.mp hω
  have hind_x (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :
      xSt ϑ ≡ᵐ[stdWienerInfinitePi] xopt ϑ :=
    nonExploratoryState_optimal_indist A F C D I Q K hϑ α₂ 0 0
  have hxSt_sq0 (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) (T : ℝ≥0) :
      ∫ ω, (xSt ϑ T ω) ^ 2 ∂stdWienerInfinitePi = 0 := by
    have heq : (fun ω ↦ (xSt ϑ T ω) ^ 2) =ᵐ[stdWienerInfinitePi] fun ω ↦ (xopt ϑ T ω) ^ 2 :=
      (hind_x ϑ hϑ).mono fun ω hω ↦ by dsimp only; rw [hω T]
    simpa only [integral_congr_ae heq] using hxopt_sq0 ϑ hϑ T
  have hxSt_ae0 (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) (T : ℝ≥0) :
      xSt ϑ T =ᵐ[stdWienerInfinitePi] 0 := by
    filter_upwards [hind_x ϑ hϑ, hxopt_ae0 ϑ hϑ T] with ω h1 h2
    exact (h1 T).trans h2
  have hxSt_siT (T : ℝ≥0) : IsScenarioIntegrable σLow σHigh (fun ϑ ω ↦ (xSt ϑ T ω) ^ 2) := by
    refine isScenarioIntegrable_iff.mpr ⟨fun ϑ hϑ ↦ ?_, ⟨0, ?_⟩, ⟨0, ?_⟩⟩
    · have hae : (fun ω ↦ (xSt ϑ T ω) ^ 2) =ᵐ[stdWienerInfinitePi] 0 :=
        (hxSt_ae0 ϑ hϑ T).mono fun ω hω ↦ by simp [hω]
      exact (integrable_zero _ _ _).congr hae.symm
    · rintro _ ⟨ϑ, hϑ, rfl⟩; exact (hxSt_sq0 ϑ hϑ T).ge
    · rintro _ ⟨ϑ, hϑ, rfl⟩; exact (hxSt_sq0 ϑ hϑ T).le
  have htrans_x : TransversalityCondition σLow σHigh ρ xSt := by
    refine TransversalityCondition.of_tendsto_zero hxSt_siT ?_
    have hg0 (T : ℝ≥0) : gUpperExp σLow σHigh (fun ϑ ω ↦ (xSt ϑ T ω) ^ 2) = 0 := by
      have h0 : gUpperExp σLow σHigh (fun ϑ ω ↦ (xSt ϑ T ω) ^ 2) =
          gUpperExp σLow σHigh (fun _ _ ↦ (0 : ℝ)) := by
        rw [gUpperExp_def, gUpperExp_def]
        congr 1; ext y; constructor <;> rintro ⟨ϑ, hϑ, rfl⟩
        · exact ⟨ϑ, hϑ, by simpa using (hxSt_sq0 ϑ hϑ T).symm⟩
        · exact ⟨ϑ, hϑ, by simpa using hxSt_sq0 ϑ hϑ T⟩
      rw [h0, gUpperExp_const hσ 0]
    simp_rw [hg0, mul_zero]; exact tendsto_const_nhds
  have hxopt_prod_zero (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :
      Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦
          Real.exp (-ρ * (p.1 : ℝ)) * (xopt ϑ p.1 p.2) ^ 2)
        (nnvolume.prod stdWienerInfinitePi) ∧
      ∫ ω, (∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) * (xopt ϑ s ω) ^ 2 ∂nnvolume)
        ∂stdWienerInfinitePi = 0 := by
    have hm : AEStronglyMeasurable (fun p : ℝ≥0 × SingleWienerSpace ↦
        Real.exp (-ρ * (p.1 : ℝ)) * (xopt ϑ p.1 p.2) ^ 2)
        (nnvolume.prod stdWienerInfinitePi) := by
      have hXm : Measurable (Function.uncurry (xopt ϑ)) :=
        ((hxopt_sol ϑ hϑ).isMultiItoProcess.isStronglyPredictable_X.mono
          singleWienerFiltration.predictable_le_prod).measurable
      exact ((Real.continuous_exp.measurable.comp (measurable_const.mul
        (NNReal.continuous_coe.measurable.comp measurable_fst))).mul
        (hXm.pow_const 2)).aestronglyMeasurable
    have hlin : ∫⁻ p : ℝ≥0 × SingleWienerSpace,
        ‖Real.exp (-ρ * (p.1 : ℝ)) * (xopt ϑ p.1 p.2) ^ 2‖ₑ
        ∂(nnvolume.prod stdWienerInfinitePi) = 0 := by
      rw [lintegral_prod _ hm.eNorm]
      have hslice (s : ℝ≥0) : ∫⁻ ω, ‖Real.exp (-ρ * (s : ℝ)) * (xopt ϑ s ω) ^ 2‖ₑ
          ∂stdWienerInfinitePi = 0 := by
        refine lintegral_eq_zero_iff' ?_ |>.mpr ?_
        · exact (((hxopt_sol ϑ hϑ).memLp s).integrable_sq.const_mul
            (Real.exp (-ρ * (s : ℝ)))).aestronglyMeasurable.eNorm
        · filter_upwards [hxopt_ae0 ϑ hϑ s] with ω hω
          simp [hω]
      simp_rw [hslice, lintegral_zero]
    have hint : Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦
        Real.exp (-ρ * (p.1 : ℝ)) * (xopt ϑ p.1 p.2) ^ 2)
        (nnvolume.prod stdWienerInfinitePi) :=
      ⟨hm, show HasFiniteIntegral (fun p : ℝ≥0 × SingleWienerSpace ↦
          Real.exp (-ρ * (p.1 : ℝ)) * (xopt ϑ p.1 p.2) ^ 2)
          (nnvolume.prod stdWienerInfinitePi) from by
        rw [HasFiniteIntegral, hlin]; exact ENNReal.zero_lt_top⟩
    have hint0 : ∫ p : ℝ≥0 × SingleWienerSpace, Real.exp (-ρ * (p.1 : ℝ)) * (xopt ϑ p.1 p.2) ^ 2
        ∂(nnvolume.prod stdWienerInfinitePi) = 0 := by
      rw [integral_prod _ hint]
      have hs0 (s : ℝ≥0) : ∫ ω, Real.exp (-ρ * (s : ℝ)) * (xopt ϑ s ω) ^ 2
          ∂stdWienerInfinitePi = 0 := by
        rw [integral_const_mul, hxopt_sq0 ϑ hϑ s, mul_zero]
      simp_rw [hs0, integral_zero]
    rw [integral_prod_symm _ hint] at hint0
    exact ⟨hint, hint0⟩
  have hxSt_prod_int (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :
      Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦
          Real.exp (-ρ * (p.1 : ℝ)) * (xSt ϑ p.1 p.2) ^ 2)
        (nnvolume.prod stdWienerInfinitePi) := by
    refine (hxopt_prod_zero ϑ hϑ).1.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually (hind_x ϑ hϑ)]
      with p hp
    rw [hp p.1]
  have hxSt_prod_eval (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :
      ∫ ω, (∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) * (xSt ϑ s ω) ^ 2 ∂nnvolume)
        ∂stdWienerInfinitePi = 0 := by
    have heq : (fun ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) * (xSt ϑ s ω) ^ 2 ∂nnvolume)
        =ᵐ[stdWienerInfinitePi]
        fun ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) * (xopt ϑ s ω) ^ 2 ∂nnvolume := by
      filter_upwards [hind_x ϑ hϑ] with ω hω
      congr 1 with s; rw [hω s]
    rw [integral_congr_ae heq, (hxopt_prod_zero ϑ hϑ).2]
  have hxSt_prod_si : IsScenarioIntegrable σLow σHigh (fun ϑ ω ↦
      ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) * (xSt ϑ s ω) ^ 2 ∂nnvolume) := by
    refine isScenarioIntegrable_iff.mpr ⟨fun ϑ hϑ ↦ (hxSt_prod_int ϑ hϑ).integral_prod_right,
      ⟨0, ?_⟩, ⟨0, ?_⟩⟩
    · rintro _ ⟨ϑ, hϑ, rfl⟩; exact (hxSt_prod_eval ϑ hϑ).ge
    · rintro _ ⟨ϑ, hϑ, rfl⟩; exact (hxSt_prod_eval ϑ hϑ).le
  have huopt_eq (ϑ) (s : ℝ≥0) (ω : SingleWienerSpace) :
      uopt ϑ s ω = -xopt ϑ s ω := by
    dsimp only [uopt]
    rw [optimalNonExploratoryControl_apply, lqOptimalPolicyMean_def, lqConcaveCurv_def]
    ring
  have huopt_pred (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :
      IsStronglyPredictable singleWienerFiltration (uopt ϑ) ∧
      BrownianIntegrable singleWienerFiltration stdWienerInfinitePi (uopt ϑ) := by
    have hu_rew : uopt ϑ = fun s ω ↦ (-1 : ℝ) * xopt ϑ s ω := by
      ext s ω; rw [huopt_eq ϑ s ω]; ring
    rw [hu_rew]
    exact ⟨(hxopt_sol ϑ hϑ).isMultiItoProcess.isStronglyPredictable_X.const_mul _,
      (hxopt_sol ϑ hϑ).brownianIntegrable.const_mul _⟩
  have hxSt_sol (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :=
    isStrongGSDESolution_strongGSDESolution hϑ 0
      (isLipschitzGSDECoeff_of_affine_control A F C D (huopt_pred ϑ hϑ).2)
  let X_bd : VolatilityProcess → ℝ≥0 → SingleWienerSpace → ℝ := fun ϑ s ω ↦
    Real.sqrt ((xSt ϑ s ω) ^ 2 + (xopt ϑ s ω) ^ 2)
  have hX_bd_sq (ϑ) (s : ℝ≥0) (ω : SingleWienerSpace) :
      (X_bd ϑ s ω) ^ 2 = (xSt ϑ s ω) ^ 2 + (xopt ϑ s ω) ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hX_bd_prod (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :
      Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦
          Real.exp (-ρ * (p.1 : ℝ)) * (X_bd ϑ p.1 p.2) ^ 2)
        (nnvolume.prod stdWienerInfinitePi) := by
    have heq : (fun p : ℝ≥0 × SingleWienerSpace ↦
          Real.exp (-ρ * (p.1 : ℝ)) * (X_bd ϑ p.1 p.2) ^ 2) =
        fun p ↦ Real.exp (-ρ * (p.1 : ℝ)) * (xSt ϑ p.1 p.2) ^ 2 +
          Real.exp (-ρ * (p.1 : ℝ)) * (xopt ϑ p.1 p.2) ^ 2 := by
      ext p; rw [hX_bd_sq]; ring
    rw [heq]; exact (hxSt_prod_int ϑ hϑ).add (hxopt_prod_zero ϑ hϑ).1
  have hX_bd_tot (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :
      ∫ ω, (∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) * (X_bd ϑ s ω) ^ 2 ∂nnvolume)
        ∂stdWienerInfinitePi ≤ 0 := by
    have hprod0 : ∫ p : ℝ≥0 × SingleWienerSpace,
        Real.exp (-ρ * (p.1 : ℝ)) * (X_bd ϑ p.1 p.2) ^ 2
        ∂(nnvolume.prod stdWienerInfinitePi) = 0 := by
      have heq : (fun p : ℝ≥0 × SingleWienerSpace ↦
            Real.exp (-ρ * (p.1 : ℝ)) * (X_bd ϑ p.1 p.2) ^ 2) =
          fun p ↦ Real.exp (-ρ * (p.1 : ℝ)) * (xSt ϑ p.1 p.2) ^ 2 +
            Real.exp (-ρ * (p.1 : ℝ)) * (xopt ϑ p.1 p.2) ^ 2 := by
        ext p; rw [hX_bd_sq]; ring
      rw [heq, integral_add (hxSt_prod_int ϑ hϑ) (hxopt_prod_zero ϑ hϑ).1,
        integral_prod_symm _ (hxSt_prod_int ϑ hϑ),
        integral_prod_symm _ (hxopt_prod_zero ϑ hϑ).1,
        hxSt_prod_eval ϑ hϑ, (hxopt_prod_zero ϑ hϑ).2, add_zero]
    rw [← integral_prod_symm _ (hX_bd_prod ϑ hϑ), hprod0]
  have hf_meas (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :
      IsStronglyPredictable singleWienerFiltration
        (fun s ω ↦ lqReward M I K P Q (xSt ϑ s ω) (uopt ϑ s ω)) := by
    have h1 := (hxSt_sol ϑ hϑ).isMultiItoProcess.isStronglyPredictable_X
    have h2 := (huopt_pred ϑ hϑ).1
    let phi : ℝ × ℝ → ℝ := fun z ↦
      -((M / 2) * z.1 ^ 2 + I * z.1 * z.2 + (K / 2) * z.2 ^ 2 + P * z.1 + Q * z.2)
    have hphi : Continuous phi := by fun_prop
    have hrew : (fun s ω ↦ lqReward M I K P Q (xSt ϑ s ω) (uopt ϑ s ω)) =
        fun s ω ↦ phi (strongGSDESolution ϑ 0 (nonExploratoryDriftCoeff A F (uopt ϑ))
          (nonExploratoryVolCoeff C D (uopt ϑ)) s ω, uopt ϑ s ω) := by
      ext s ω; rw [lqReward_def]; dsimp only [xSt]; rw [nonExploratoryState_def]
    rw [hrew]
    exact hphi.comp_stronglyMeasurable (h1.prodMk h2)
  have hrew_bd (ϑ) (_ : IsAdmissibleVolatility σLow σHigh ϑ) (s : ℝ≥0) (ω : SingleWienerSpace) :
      |lqReward M I K P Q (xSt ϑ s ω) (uopt ϑ s ω)| ≤ (3 / 2 : ℝ) * (X_bd ϑ s ω) ^ 2 + 0 := by
    rw [lqReward_def, huopt_eq ϑ s ω, hX_bd_sq ϑ s ω]
    dsimp only [M, I, K, P, Q]
    have heq : -((1 / 2 : ℝ) * (xSt ϑ s ω) ^ 2 + 2 * xSt ϑ s ω * (-xopt ϑ s ω) +
        (1 / 2 : ℝ) * (-xopt ϑ s ω) ^ 2 + 0 * xSt ϑ s ω + 0 * (-xopt ϑ s ω)) =
        2 * xSt ϑ s ω * xopt ϑ s ω - (1 / 2 : ℝ) * ((xSt ϑ s ω) ^ 2 + (xopt ϑ s ω) ^ 2) := by
      ring
    rw [heq]
    have hcs : |2 * xSt ϑ s ω * xopt ϑ s ω| ≤ (xSt ϑ s ω) ^ 2 + (xopt ϑ s ω) ^ 2 := by
      have h0 : 0 ≤ (|xSt ϑ s ω| - |xopt ϑ s ω|) ^ 2 := sq_nonneg _
      have ha : |2 * xSt ϑ s ω * xopt ϑ s ω| = 2 * |xSt ϑ s ω| * |xopt ϑ s ω| := by
        rw [abs_mul, abs_mul]; norm_num
      nlinarith [sq_abs (xSt ϑ s ω), sq_abs (xopt ϑ s ω)]
    have habs : |(1 / 2 : ℝ) * ((xSt ϑ s ω) ^ 2 + (xopt ϑ s ω) ^ 2)| =
        (1 / 2 : ℝ) * ((xSt ϑ s ω) ^ 2 + (xopt ϑ s ω) ^ 2) := abs_of_nonneg (by positivity)
    calc |2 * xSt ϑ s ω * xopt ϑ s ω - (1 / 2 : ℝ) * ((xSt ϑ s ω) ^ 2 + (xopt ϑ s ω) ^ 2)|
        ≤ |2 * xSt ϑ s ω * xopt ϑ s ω| +
            |(1 / 2 : ℝ) * ((xSt ϑ s ω) ^ 2 + (xopt ϑ s ω) ^ 2)| := abs_sub _ _
      _ = |2 * xSt ϑ s ω * xopt ϑ s ω| +
            (1 / 2 : ℝ) * ((xSt ϑ s ω) ^ 2 + (xopt ϑ s ω) ^ 2) := by rw [habs]
      _ ≤ ((xSt ϑ s ω) ^ 2 + (xopt ϑ s ω) ^ 2) +
            (1 / 2 : ℝ) * ((xSt ϑ s ω) ^ 2 + (xopt ϑ s ω) ^ 2) := by linarith
      _ = (3 / 2 : ℝ) * ((xSt ϑ s ω) ^ 2 + (xopt ϑ s ω) ^ 2) + 0 := by ring
  obtain ⟨hrew_prod, hrew_si⟩ := quadratic_reward_integrable_of_sq hρ hX_bd_prod
    ⟨0, le_rfl, hX_bd_tot⟩ hf_meas (by norm_num) hrew_bd
  have hu_adm : IsAdmissibleNonExploratoryLQControl A F C D M I K P Q σLow σHigh ρ 0 uopt :=
    isAdmissibleNonExploratoryLQControl_iff.mpr ⟨huopt_pred, htrans_x, hrew_prod, hrew_si⟩
  have hquad0 : quadValue α₂ α₁ α₀ 0 = 0 := by simp [α₀]
  have hobj_ne : nonExploratoryLQObjective A F C D M I K P Q σLow σHigh ρ 0 uopt =
      quadValue α₂ α₁ α₀ 0 := by
    have hsi_rew := hu_adm.isScenarioIntegrable_reward
    have hϑ_zero (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :
        ∫ ω, (∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) *
          lqReward M I K P Q (xSt ϑ s ω) (uopt ϑ s ω) ∂nnvolume) ∂stdWienerInfinitePi = 0 := by
      have habs_le : ∫ p : ℝ≥0 × SingleWienerSpace,
          |Real.exp (-ρ * (p.1 : ℝ)) * lqReward M I K P Q (xSt ϑ p.1 p.2) (uopt ϑ p.1 p.2)|
          ∂(nnvolume.prod stdWienerInfinitePi) ≤
          (3 / 2 : ℝ) * ∫ p : ℝ≥0 × SingleWienerSpace,
            Real.exp (-ρ * (p.1 : ℝ)) * (X_bd ϑ p.1 p.2) ^ 2
            ∂(nnvolume.prod stdWienerInfinitePi) := by
        rw [← integral_const_mul]
        refine integral_mono (hsi_rew.1 ϑ hϑ).abs ((hX_bd_prod ϑ hϑ).const_mul _) fun p ↦ ?_
        rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
        have hbd := hrew_bd ϑ hϑ p.1 p.2
        have hep : 0 ≤ Real.exp (-ρ * (p.1 : ℝ)) := (Real.exp_pos _).le
        nlinarith
      have hbd0 : ∫ ω, (∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) * (X_bd ϑ s ω) ^ 2 ∂nnvolume)
          ∂stdWienerInfinitePi = 0 :=
        le_antisymm (hX_bd_tot ϑ hϑ) (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
          mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      have hprod_abs0 : ∫ p : ℝ≥0 × SingleWienerSpace,
          |Real.exp (-ρ * (p.1 : ℝ)) * lqReward M I K P Q (xSt ϑ p.1 p.2) (uopt ϑ p.1 p.2)|
          ∂(nnvolume.prod stdWienerInfinitePi) = 0 := by
        rw [integral_prod_symm _ (hX_bd_prod ϑ hϑ), hbd0, mul_zero] at habs_le
        exact le_antisymm habs_le (integral_nonneg fun _ ↦ abs_nonneg _)
      have habs_val : |∫ ω, (∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) *
          lqReward M I K P Q (xSt ϑ s ω) (uopt ϑ s ω) ∂nnvolume) ∂stdWienerInfinitePi| = 0 := by
        rw [← integral_prod_symm _ (hsi_rew.1 ϑ hϑ)]
        exact le_antisymm (abs_integral_le_integral_abs.trans hprod_abs0.le) (abs_nonneg _)
      exact abs_eq_zero.mp habs_val
    have hg0 : nonExploratoryLQObjective A F C D M I K P Q σLow σHigh ρ 0 uopt = 0 := by
      rw [nonExploratoryLQObjective_def]
      refine le_antisymm ?_ ?_
      · have hϑ₀ := isAdmissibleVolatility_const ⟨hσ, le_rfl⟩
        exact (gLowerExp_le_of_isAdmissibleVolatility hϑ₀
          (isScenarioIntegrable_iff.mp hsi_rew.2).2.1).trans (hϑ_zero _ hϑ₀).le
      · exact le_gLowerExp_of_forall_le hσ fun ϑ hϑ ↦ (hϑ_zero ϑ hϑ).ge
    exact hg0.trans hquad0.symm
  have hval_ne : nonExploratoryLQValue A F C D M I K P Q σLow σHigh ρ 0 =
      quadValue α₂ α₁ α₀ 0 := by
    rw [nonExploratoryLQValue_def]
    refine le_antisymm ?_ (le_csSup ⟨quadValue α₂ α₁ α₀ 0, ?_⟩ ⟨uopt, hu_adm, hobj_ne⟩)
    · refine csSup_le ⟨_, ⟨uopt, hu_adm, rfl⟩⟩ ?_
      rintro _ ⟨u, hu, rfl⟩
      exact nonExploratoryLQObjective_le_quadValue hσ hρ hK hroot_ne hu
    · rintro _ ⟨u, hu, rfl⟩
      exact nonExploratoryLQObjective_le_quadValue hσ hρ hK hroot_ne hu
  let θopt := optimalExploratoryControl A F C D I Q K σHigh lam α₂ α₁ 0
  let Xopt := optimalExploratoryState A F C D I Q K σHigh lam α₂ α₁ 0
  let X := exploratoryState A F C D 0 θopt
  let ϑ₀ := constVolatility σHigh
  have hϑ₀ : IsAdmissibleVolatility σLow σHigh ϑ₀ := isAdmissibleVolatility_const ⟨hσ, le_rfl⟩
  have hXopt_sol := isStrongGSDESolution_optimalExploratoryState hϑ₀ A F C D I Q K lam α₂ α₁ 0
  have hind_X : X ϑ₀ ≡ᵐ[stdWienerInfinitePi] Xopt ϑ₀ :=
    exploratoryState_optimal_indist A F C D I Q hK one_pos hϑ₀ (by norm_num : (-1 : ℝ) ≤ 0) 0 0
  let c : ℝ := (1 / 2 : ℝ) * Real.exp (-1)
  have hc : 0 < c := by dsimp only [c]; positivity
  have hX_low (T : ℝ≥0) (hT : (1 : ℝ≥0) < T) :
      c ≤ Real.exp (-ρ * (T : ℝ)) * ∫ ω, (X ϑ₀ T ω) ^ 2 ∂stdWienerInfinitePi := by
    have heq_int : ∫ ω, (X ϑ₀ T ω) ^ 2 ∂stdWienerInfinitePi =
        ∫ ω, (Xopt ϑ₀ T ω) ^ 2 ∂stdWienerInfinitePi :=
      integral_congr_ae (hind_X.mono fun ω hω ↦ by dsimp only; rw [hω T])
    rw [heq_int]
    have hid := hXopt_sol.integral_exp_neg_mul_quad_eq ρ 2 0 0 T
    dsimp only at hid
    have hlhs : ∫ ω, Real.exp (-ρ * (T : ℝ)) * ((1 / 2 : ℝ) * 2 * (Xopt ϑ₀ T ω) ^ 2 +
        0 * Xopt ϑ₀ T ω + 0) ∂stdWienerInfinitePi =
        Real.exp (-ρ * (T : ℝ)) * ∫ ω, (Xopt ϑ₀ T ω) ^ 2 ∂stdWienerInfinitePi := by
      have heq : (fun ω ↦ Real.exp (-ρ * (T : ℝ)) * ((1 / 2 : ℝ) * 2 * (Xopt ϑ₀ T ω) ^ 2 +
          0 * Xopt ϑ₀ T ω + 0)) = fun ω ↦ Real.exp (-ρ * (T : ℝ)) * (Xopt ϑ₀ T ω) ^ 2 := by
        ext ω; ring
      rw [heq, integral_const_mul]
    have hx0 : (1 / 2 : ℝ) * 2 * (0 : ℝ) ^ 2 + 0 * 0 + 0 = 0 := by ring
    rw [hlhs, hx0, zero_add] at hid
    have hA1' : closedLoopA1 A F C D I K σHigh α₂ = 1 := hA1
    have hA2' : closedLoopA2 F D Q K σHigh α₂ α₁ = 0 := hA2
    have hB1' : closedLoopB1 F C D I K σHigh α₂ = -1 := hB1
    have hB2' : closedLoopB2 F D Q K σHigh α₂ α₁ = 0 := hB2
    have hC1' : closedLoopC1 lam K D σHigh α₂ = 1 / 2 := by
      rw [closedLoopC1_def, lqConcaveCurv_def]; norm_num
    have hXopt_tm := hXopt_sol.brownianIntegrable.memLp_timeMeasure T
    have hbb := (hXopt_sol.isMultiItoProcess.brownianIntegrable_diff ()).memLp_timeMeasure T
    have hG_int : Integrable (fun s : ℝ≥0 ↦ Real.exp (-ρ * (s : ℝ)) *
        ∫ ω, (-ρ * ((1 / 2 : ℝ) * 2 * (Xopt ϑ₀ s ω) ^ 2 + 0 * Xopt ϑ₀ s ω + 0) +
          (2 * Xopt ϑ₀ s ω + 0) * (closedLoopA1 A F C D I K σHigh α₂ * Xopt ϑ₀ s ω +
            closedLoopA2 F D Q K σHigh α₂ α₁) +
          (1 / 2 : ℝ) * 2 * (Real.sqrt ((closedLoopB1 F C D I K σHigh α₂ * Xopt ϑ₀ s ω +
            closedLoopB2 F D Q K σHigh α₂ α₁) ^ 2 + max 0 (closedLoopC1 lam K D σHigh α₂)) *
            ϑ₀ s ω) ^ 2) ∂stdWienerInfinitePi) (timeMeasure T) := by
      have hm : AEStronglyMeasurable (fun p : ℝ≥0 × SingleWienerSpace ↦
          Real.exp (-ρ * (p.1 : ℝ))) ((timeMeasure T).prod stdWienerInfinitePi) :=
        (Real.continuous_exp.measurable.comp (measurable_const.mul
          (NNReal.continuous_coe.measurable.comp measurable_fst))).aestronglyMeasurable
      have hbd : ∀ᵐ p : ℝ≥0 × SingleWienerSpace ∂((timeMeasure T).prod stdWienerInfinitePi),
          ‖Real.exp (-ρ * (p.1 : ℝ))‖ ≤ 1 := .of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ.le) p.1.2
      have hbase : Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦
          (-ρ + 2 * 1) * (Xopt ϑ₀ p.1 p.2) ^ 2 +
            (Real.sqrt ((closedLoopB1 F C D I K σHigh α₂ * Xopt ϑ₀ p.1 p.2 +
              closedLoopB2 F D Q K σHigh α₂ α₁) ^ 2 + max 0 (closedLoopC1 lam K D σHigh α₂)) *
              ϑ₀ p.1 p.2) ^ 2) ((timeMeasure T).prod stdWienerInfinitePi) :=
        (hXopt_tm.integrable_sq.const_mul (-ρ + 2 * 1)).add hbb.integrable_sq
      refine (hbase.bdd_mul hm hbd).integral_prod_left.congr (.of_forall fun s ↦ ?_)
      dsimp only; rw [integral_const_mul]; congr 1; congr 1 with ω; rw [hA1', hA2']; ring
    have hlow_int : ∫ s in Set.Ioc 0 T, Real.exp (-ρ * (s : ℝ)) * (1 / 2 : ℝ) ∂nnvolume ≤
        ∫ s in Set.Ioc 0 T, Real.exp (-ρ * (s : ℝ)) *
          ∫ ω, (-ρ * ((1 / 2 : ℝ) * 2 * (Xopt ϑ₀ s ω) ^ 2 + 0 * Xopt ϑ₀ s ω + 0) +
            (2 * Xopt ϑ₀ s ω + 0) * (closedLoopA1 A F C D I K σHigh α₂ * Xopt ϑ₀ s ω +
              closedLoopA2 F D Q K σHigh α₂ α₁) +
            (1 / 2 : ℝ) * 2 * (Real.sqrt ((closedLoopB1 F C D I K σHigh α₂ * Xopt ϑ₀ s ω +
              closedLoopB2 F D Q K σHigh α₂ α₁) ^ 2 + max 0 (closedLoopC1 lam K D σHigh α₂)) *
              ϑ₀ s ω) ^ 2) ∂stdWienerInfinitePi ∂nnvolume := by
      have hconst_int : Integrable (fun s : ℝ≥0 ↦ Real.exp (-ρ * (s : ℝ)) * (1 / 2 : ℝ))
          (timeMeasure T) := by
        rw [timeMeasure_eq_nnvolume_restrict]
        exact ((integrable_exp_neg_mul_nnvolume hρ).mul_const (1 / 2)).integrableOn
      rw [← timeMeasure_eq_nnvolume_restrict]
      refine integral_mono_ae hconst_int hG_int ?_
      have hX_tm_sq := hXopt_tm.integrable_sq.prod_right_ae
      have hbb_tm := hbb.integrable_sq.prod_right_ae
      filter_upwards [hX_tm_sq, hbb_tm] with s hs2 hsb
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      calc (1 / 2 : ℝ)
          = ∫ _ : SingleWienerSpace, (1 / 2 : ℝ) ∂stdWienerInfinitePi := by simp [Measure.real]
        _ ≤ ∫ ω, (-ρ * ((1 / 2 : ℝ) * 2 * (Xopt ϑ₀ s ω) ^ 2 + 0 * Xopt ϑ₀ s ω + 0) +
              (2 * Xopt ϑ₀ s ω + 0) * (closedLoopA1 A F C D I K σHigh α₂ * Xopt ϑ₀ s ω +
                closedLoopA2 F D Q K σHigh α₂ α₁) +
              (1 / 2 : ℝ) * 2 * (Real.sqrt ((closedLoopB1 F C D I K σHigh α₂ * Xopt ϑ₀ s ω +
                closedLoopB2 F D Q K σHigh α₂ α₁) ^ 2 +
                max 0 (closedLoopC1 lam K D σHigh α₂)) * ϑ₀ s ω) ^ 2)
              ∂stdWienerInfinitePi := by
            refine integral_mono (integrable_const _) ?_ fun ω ↦ ?_
            · have hrew : (fun ω ↦
                  -ρ * ((1 / 2 : ℝ) * 2 * (Xopt ϑ₀ s ω) ^ 2 + 0 * Xopt ϑ₀ s ω + 0) +
                    (2 * Xopt ϑ₀ s ω + 0) * (closedLoopA1 A F C D I K σHigh α₂ * Xopt ϑ₀ s ω +
                      closedLoopA2 F D Q K σHigh α₂ α₁) +
                    (1 / 2 : ℝ) * 2 * (Real.sqrt ((closedLoopB1 F C D I K σHigh α₂ * Xopt ϑ₀ s ω +
                      closedLoopB2 F D Q K σHigh α₂ α₁) ^ 2 +
                      max 0 (closedLoopC1 lam K D σHigh α₂)) * ϑ₀ s ω) ^ 2) =
                  fun ω ↦ (-ρ + 2 * 1) * (Xopt ϑ₀ s ω) ^ 2 +
                    (Real.sqrt ((closedLoopB1 F C D I K σHigh α₂ * Xopt ϑ₀ s ω +
                      closedLoopB2 F D Q K σHigh α₂ α₁) ^ 2 +
                      max 0 (closedLoopC1 lam K D σHigh α₂)) * ϑ₀ s ω) ^ 2 := by
                ext ω; rw [hA1', hA2']; ring
              rw [hrew]; exact (hs2.const_mul _).add hsb
            · have hϑ_eq : ϑ₀ s ω = 1 := constVolatility_apply 1 s ω
              rw [hA1', hA2', hB1', hB2', hC1', hϑ_eq, max_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 2),
                mul_one, Real.sq_sqrt (by positivity)]
              dsimp only [ρ]
              nlinarith [sq_nonneg (Xopt ϑ₀ s ω)]
    have hIoc_sub : Set.Ioc (0 : ℝ≥0) 1 ⊆ Set.Ioc 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans hT.le⟩
    have hc_le_Ioc : c ≤ ∫ s in Set.Ioc 0 T, Real.exp (-ρ * (s : ℝ)) * (1 / 2 : ℝ) ∂nnvolume := by
      have h1 : c ≤ ∫ s in Set.Ioc (0 : ℝ≥0) 1,
          Real.exp (-ρ * (s : ℝ)) * (1 / 2 : ℝ) ∂nnvolume := by
        have hconst1 : ∫ _ in Set.Ioc (0 : ℝ≥0) 1, c ∂nnvolume = c := by
          rw [setIntegral_const, Measure.real, ← Measure.restrict_apply_univ (Set.Ioc 0 1),
            ← timeMeasure_eq_nnvolume_restrict, timeMeasure_univ, ENNReal.coe_toReal,
            NNReal.coe_one, smul_eq_mul, one_mul]
        calc c = ∫ _ in Set.Ioc (0 : ℝ≥0) 1, c ∂nnvolume := hconst1.symm
          _ ≤ ∫ s in Set.Ioc (0 : ℝ≥0) 1, Real.exp (-ρ * (s : ℝ)) * (1 / 2 : ℝ) ∂nnvolume := by
              refine setIntegral_mono_on (integrableOn_const (hs := by
                have hsub : Set.Ioc (0 : ℝ≥0) 1 ⊆ Set.Icc 0 1 := Set.Ioc_subset_Icc_self
                exact (isCompact_Icc.measure_lt_top.trans_le' (measure_mono hsub)).ne))
                ((integrable_exp_neg_mul_nnvolume hρ).mul_const _).integrableOn
                measurableSet_Ioc fun s hs ↦ ?_
              dsimp only [c, ρ]
              have hs1 : (s : ℝ) ≤ 1 := hs.2
              have hexp : Real.exp (-1 : ℝ) ≤ Real.exp (-1 * (s : ℝ)) :=
                Real.exp_le_exp.mpr (by nlinarith)
              linarith
      exact h1.trans (setIntegral_mono_set
        ((integrable_exp_neg_mul_nnvolume hρ).mul_const _).integrableOn
        (.of_forall fun s ↦ by positivity) hIoc_sub.eventuallySubset)
    linarith
  have hnot_trans : ¬ TransversalityCondition σLow σHigh ρ X :=
    not_transversality_of_const_le_on_Ici hσ hc 1 hX_low
  have hnot_int : ¬ Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦
      Real.exp (-ρ * (p.1 : ℝ)) * (X ϑ₀ p.1 p.2) ^ 2) (nnvolume.prod stdWienerInfinitePi) :=
    not_integrable_of_const_le_exp_neg_mul_sq_Ici hc 1 (fun T hT ↦ hX_low T (by simpa using hT))
  have hnot_adm : ¬ IsAdmissibleExploratoryLQControl A F C D M I K P Q σLow σHigh ρ lam 0 θopt :=
    fun hadm ↦ hnot_trans (isAdmissibleExploratoryLQControl_iff.mp hadm).2.2.2.1
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hroot_ne, hroot_expl, hu_adm, hobj_ne, hval_ne, htrans_x, hxSt_prod_int, hxSt_prod_si,
    hnot_trans, hnot_int, hnot_adm⟩

end AppendixAGronwall

end Papers.arxiv_2506_13207

end
end
