module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ezequiel Smucler, Ludovico Lanni, David
   Masip, "A note on the properties of the confidence set for the local average treatment effect
   obtained by inverting the score test", arXiv:2506.10449v1, https://arxiv.org/abs/2506.10449v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import Papers.arxiv_2506_10449.ScoreConfidenceSet

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import TauCeti.MeasureTheory.Function.TendstoInDistribution

/-!
# Weak Instrument Asymptotics for the DRML Estimator

This module formalizes Section 5 (lines 239–288) and its supporting appendix proofs
(lines 500–640) of Ezequiel Smucler, Ludovico Lanni, and David Masip, *"A note on the properties
of the confidence set for the local average treatment effect obtained by inverting the score test"*
(`arXiv:2506.10449`):

* Joint unnormalized influence vector `influenceVec` $= (\psi_{a,\eta}(O), \psi_{b,\eta}(O))$ in
  `EuclideanSpace ℝ (Fin 2)` and its covariance matrix `influenceCovMatrix` $= \Sigma_{P,ab}$.
* Weak-instrument triangular-array regime `WeakIVCondition` (**Condition 1**) and nuisance
  estimation rate condition `WeakIVNuisanceCondition`
  (**Condition 2**).
* **Lemma 1** (`tendstoInDistribution_sqrt_empDiff_multivariateGaussian`): bivariate
  Lindeberg–Feller central limit theorem for
  $\sqrt{n}(\mathbb{P}_n\psi_{a,\eta_{P_n}} - E_{P_n}\psi_{a,\eta_{P_n}},\,
  \mathbb{P}_n\psi_{b,\eta_{P_n}} - E_{P_n}\psi_{b,\eta_{P_n}}) \xrightarrow{d} \mathcal{N}(0,
  \Sigma_{ab})$.
* **Lemma 2** (`tendstoInDistribution_oracle_ratio_sub_weakIV`):
  non-normal asymptotic distribution $\frac{N_b + c_b}{c_a + N_a} - \frac{c_b}{c_a}$ of the
  oracle ratio difference $\frac{\mathbb{P}_n\psi_{b,\eta_{P_n}}}{\mathbb{P}_n\psi_{a,\eta_{P_n}}}
  - \frac{E_{P_n}\psi_{b,\eta_{P_n}}}{E_{P_n}\psi_{a,\eta_{P_n}}}$.
* **Theorem 2** (Equation (7), `tendstoInDistribution_drmlEst_sub_weakIV` and
  `tendstoInDistribution_drmlEst_sub_lateFunctional_weakIV`): non-normal asymptotic distribution
  $\frac{c_a N_b - c_b N_a}{c_a^2 + c_a N_a}$ of $\widehat{\varphi} - \varphi(P_n)$ under
  Conditions 1 and 2.

## Main declarations

* `Papers.arxiv_2506_10449.influenceVec`, `Papers.arxiv_2506_10449.influenceCovMatrix`.
* `Papers.arxiv_2506_10449.WeakIVCondition`, `Papers.arxiv_2506_10449.WeakIVNuisanceCondition`.
* `Papers.arxiv_2506_10449.tendstoInDistribution_sqrt_empDiff_multivariateGaussian` (Lemma 1).
* `Papers.arxiv_2506_10449.tendstoInDistribution_oracle_ratio_sub_weakIV` (Lemma 2).
* `Papers.arxiv_2506_10449.tendstoInDistribution_drmlEst_sub_weakIV` (Theorem 2),
  `Papers.arxiv_2506_10449.tendstoInDistribution_drmlEst_sub_lateFunctional_weakIV`.

## Source correspondence

* `scoreconfidence.tex` (`arXiv:2506.10449`, Section 5 and Appendix):
  * Line 241 ($\Sigma_{P,ab}$): `influenceVec`, `influenceCovMatrix`.
  * Condition 1 (lines 243–251): `WeakIVCondition`.
  * Condition 2 (lines 259–264): `WeakIVNuisanceCondition`.
  * Lemma 1 (lines 503–531): `tendstoInDistribution_sqrt_empDiff_multivariateGaussian`.
  * Lemma 2 (lines 532–575): `tendstoInDistribution_oracle_ratio_sub_weakIV`.
  * Theorem 2 (Equation (7), lines 278–286 & 579–640):
    `tendstoInDistribution_drmlEst_sub_weakIV`,
    `tendstoInDistribution_drmlEst_sub_lateFunctional_weakIV`.

## Formalization notes

* **Sign discrepancy in Lemma 2 (line 539) and Theorem 2 (Equation (7), line 282)**:
  With $(N_a, N_b) \sim \mathcal{N}(0, \Sigma_{ab})$ representing the distributional limit of
  $\sqrt{n}(\mathbb{P}_n\psi_{a,\eta_{P_n}} - E_{P_n}\psi_{a,\eta_{P_n}},\,
  \mathbb{P}_n\psi_{b,\eta_{P_n}} - E_{P_n}\psi_{b,\eta_{P_n}})$ from Lemma 1, Condition 1 gives
  $\sqrt{n}\,\mathbb{P}_n\psi_{a,\eta_{P_n}} = c_a + Z_{n,a}$ and
  $\sqrt{n}\,\mathbb{P}_n\psi_{b,\eta_{P_n}} = c_b + Z_{n,b}$. Hence
  $\frac{\mathbb{P}_n\psi_{b,\eta_{P_n}}}{\mathbb{P}_n\psi_{a,\eta_{P_n}}} -
  \frac{E_{P_n}\psi_{b,\eta_{P_n}}}{E_{P_n}\psi_{a,\eta_{P_n}}} =
  \frac{Z_{n,b} + c_b}{c_a + Z_{n,a}} - \frac{c_b}{c_a} =
  \frac{c_a Z_{n,b} - c_b Z_{n,a}}{c_a^2 + c_a Z_{n,a}}$, converging in distribution to
  $\frac{N_b + c_b}{c_a + N_a} - \frac{c_b}{c_a} = \frac{c_a N_b - c_b N_a}{c_a^2 + c_a N_a}$.
  In the appendix derivation (lines 548–563), the sign of
  $\sqrt{n}(E_{P_n}\psi_{a,\eta_{P_n}} - \mathbb{P}_n\psi_{a,\eta_{P_n}}) = -Z_{n,a}$ was
  inadvertently flipped when rearranging to line 555, leading to $c_a - N_a$ and
  $\frac{c_a N_b + c_b N_a}{c_a^2 - c_a N_a}$ in the printed formulas. Formalized statements
  here use the repaired signs, and full disproofs under all standing hypotheses appear in
  `Papers/arxiv_2506_10449/WeakIVCounterexample.lean`; see
  `Papers/arxiv_2506_10449/README.md` (`## Formalization Notes`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2506_10449

/-! ### Influence Vector, Covariance Matrix, and Weak-IV Conditions -/

section WeakIVDefs

/-- Joint unnormalized influence vector $(\psi_{a,\eta}(O), \psi_{b,\eta}(O)) \in \mathbb{R}^2$
(line 241). -/
noncomputable def influenceVec {𝒳 : Type*} (m r g : Bool → 𝒳 → ℝ) (o : Obs 𝒳) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![psiA m r o, psiB m g o]

/-- Definitional equality for `influenceVec`. -/
theorem influenceVec_def {𝒳 : Type*} (m r g : Bool → 𝒳 → ℝ) (o : Obs 𝒳) :
    influenceVec m r g o = WithLp.toLp 2 ![psiA m r o, psiB m g o] := by rfl

/-- First coordinate of `influenceVec` is `psiA`. -/
@[simp, grind =]
theorem influenceVec_apply_zero {𝒳 : Type*} (m r g : Bool → 𝒳 → ℝ) (o : Obs 𝒳) :
    influenceVec m r g o 0 = psiA m r o := by rfl

/-- Second coordinate of `influenceVec` is `psiB`. -/
@[simp, grind =]
theorem influenceVec_apply_one {𝒳 : Type*} (m r g : Bool → 𝒳 → ℝ) (o : Obs 𝒳) :
    influenceVec m r g o 1 = psiB m g o := by rfl

/-- Covariance matrix $\Sigma_{P,ab}$ of $(\psi_{a,\eta}(O), \psi_{b,\eta}(O))$ under `P`
(line 241). -/
noncomputable def influenceCovMatrix {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Measure (Obs 𝒳)) (m r g : Bool → 𝒳 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  TauCeti.covMatrix (P.map (influenceVec m r g))

/-- Definitional equality for `influenceCovMatrix`. -/
theorem influenceCovMatrix_def {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Measure (Obs 𝒳)) (m r g : Bool → 𝒳 → ℝ) :
    influenceCovMatrix P m r g = TauCeti.covMatrix (P.map (influenceVec m r g)) := by rfl

/-- Entrywise characterization of `influenceCovMatrix`. -/
@[simp, grind =]
theorem influenceCovMatrix_apply {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Measure (Obs 𝒳)) (m r g : Bool → 𝒳 → ℝ) (i j : Fin 2) :
    influenceCovMatrix P m r g i j =
      cov[fun z : EuclideanSpace ℝ (Fin 2) ↦ z i,
        fun z : EuclideanSpace ℝ (Fin 2) ↦ z j; P.map (influenceVec m r g)] :=
  TauCeti.covMatrix_apply (P.map (influenceVec m r g)) i j

/-- Weak-instrument triangular-array asymptotic regime (**Condition 1**,
lines 243–251): there exist fixed constants $c_a \neq 0$, $c_b \neq 0$, and $c > 0$ such that
for all $n \ge 1$,
1. $E_{P_n}\{\psi_{a,\eta_{P_n}}\} = c_a / \sqrt{n}$ and
   $E_{P_n}\{\psi_{b,\eta_{P_n}}\} = c_b / \sqrt{n}$,
2. $\Sigma_{P_n,ab} \to \Sigma_{ab}$ entrywise as $n \to \infty$ for a symmetric positive definite
   matrix $\Sigma_{ab}$,
3. $|\psi_{a,\eta_{P_n}}(o)| \le c$ and $|\psi_{b,\eta_{P_n}}(o)| \le c$ for $P_n$-a.e. $o$. -/
def WeakIVCondition {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : ℕ → Measure (Obs 𝒳)) (m r g : ℕ → Bool → 𝒳 → ℝ)
    (c_a c_b c : ℝ) (SigmaAb : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  c_a ≠ 0 ∧ c_b ≠ 0 ∧ 0 < c ∧ SigmaAb.PosDef ∧
  (∀ n : ℕ, 1 ≤ n → ∀ z, Measurable (m n z) ∧ Measurable (r n z) ∧ Measurable (g n z)) ∧
  (∀ n : ℕ, 1 ≤ n → ∫ o, psiA (m n) (r n) o ∂P n = c_a / Real.sqrt n) ∧
  (∀ n : ℕ, 1 ≤ n → ∫ o, psiB (m n) (g n) o ∂P n = c_b / Real.sqrt n) ∧
  (∀ i j : Fin 2, Tendsto (fun n ↦ influenceCovMatrix (P n) (m n) (r n) (g n) i j)
    atTop (𝓝 (SigmaAb i j))) ∧
  (∀ n : ℕ, 1 ≤ n → ∀ᵐ o ∂P n, |psiA (m n) (r n) o| ≤ c ∧ |psiB (m n) (g n) o| ≤ c)

/-- Definitional equality for `WeakIVCondition`. -/
theorem weakIVCondition_def {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : ℕ → Measure (Obs 𝒳)) (m r g : ℕ → Bool → 𝒳 → ℝ)
    (c_a c_b c : ℝ) (SigmaAb : Matrix (Fin 2) (Fin 2) ℝ) :
    WeakIVCondition P m r g c_a c_b c SigmaAb =
      (c_a ≠ 0 ∧ c_b ≠ 0 ∧ 0 < c ∧ SigmaAb.PosDef ∧
      (∀ n : ℕ, 1 ≤ n → ∀ z, Measurable (m n z) ∧ Measurable (r n z) ∧ Measurable (g n z)) ∧
      (∀ n : ℕ, 1 ≤ n → ∫ o, psiA (m n) (r n) o ∂P n = c_a / Real.sqrt n) ∧
      (∀ n : ℕ, 1 ≤ n → ∫ o, psiB (m n) (g n) o ∂P n = c_b / Real.sqrt n) ∧
      (∀ i j : Fin 2, Tendsto (fun n ↦ influenceCovMatrix (P n) (m n) (r n) (g n) i j)
        atTop (𝓝 (SigmaAb i j))) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ᵐ o ∂P n, |psiA (m n) (r n) o| ≤ c ∧ |psiB (m n) (g n) o| ≤ c)) := by rfl

/-- Characterization of `WeakIVCondition`. -/
@[grind =]
theorem weakIVCondition_iff {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : ℕ → Measure (Obs 𝒳)} {m r g : ℕ → Bool → 𝒳 → ℝ}
    {c_a c_b c : ℝ} {SigmaAb : Matrix (Fin 2) (Fin 2) ℝ} :
    WeakIVCondition P m r g c_a c_b c SigmaAb ↔
      c_a ≠ 0 ∧ c_b ≠ 0 ∧ 0 < c ∧ SigmaAb.PosDef ∧
      (∀ n : ℕ, 1 ≤ n → ∀ z, Measurable (m n z) ∧ Measurable (r n z) ∧ Measurable (g n z)) ∧
      (∀ n : ℕ, 1 ≤ n → ∫ o, psiA (m n) (r n) o ∂P n = c_a / Real.sqrt n) ∧
      (∀ n : ℕ, 1 ≤ n → ∫ o, psiB (m n) (g n) o ∂P n = c_b / Real.sqrt n) ∧
      (∀ i j : Fin 2, Tendsto (fun n ↦ influenceCovMatrix (P n) (m n) (r n) (g n) i j)
        atTop (𝓝 (SigmaAb i j))) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ᵐ o ∂P n, |psiA (m n) (r n) o| ≤ c ∧ |psiB (m n) (g n) o| ≤ c) :=
  by exact Iff.rfl

/-- Nuisance estimation rate condition (**Condition 2**, lines 259–264):
the estimated nuisance empirical means are $(\mu_n)$-a.e. measurable and
$\sqrt{n}\,\mathbb{P}_n(\psi_{a,\widehat{\eta}} - \psi_{a,\eta_{P_n}}) = o_{P_n}(1)$ and
$\sqrt{n}\,\mathbb{P}_n(\psi_{b,\widehat{\eta}} - \psi_{b,\eta_{P_n}}) = o_{P_n}(1)$. -/
def WeakIVNuisanceCondition {𝒳 : Type*} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : (n : ℕ) → Measure (Ω n))
    (O : (n : ℕ) → Ω n → Fin n → Obs 𝒳)
    (m r g : ℕ → Bool → 𝒳 → ℝ)
    (m_hat r_hat g_hat : (n : ℕ) → Ω n → Bool → 𝒳 → ℝ) : Prop :=
  (∀ n, AEMeasurable (fun ω ↦ empiricalMean n (O n ω) (psiA (m_hat n ω) (r_hat n ω))) (μ n)) ∧
  (∀ n, AEMeasurable (fun ω ↦ empiricalMean n (O n ω) (psiB (m_hat n ω) (g_hat n ω))) (μ n)) ∧
  (∀ ε : ℝ, 0 < ε →
    Tendsto (fun n ↦ (μ n).real {ω | ε ≤ |Real.sqrt n *
      (empiricalMean n (O n ω) (psiA (m_hat n ω) (r_hat n ω)) -
        empiricalMean n (O n ω) (psiA (m n) (r n)))|}) atTop (𝓝 0)) ∧
  (∀ ε : ℝ, 0 < ε →
    Tendsto (fun n ↦ (μ n).real {ω | ε ≤ |Real.sqrt n *
      (empiricalMean n (O n ω) (psiB (m_hat n ω) (g_hat n ω)) -
        empiricalMean n (O n ω) (psiB (m n) (g n)))|}) atTop (𝓝 0))

/-- Definitional equality for `WeakIVNuisanceCondition`. -/
theorem weakIVNuisanceCondition_def {𝒳 : Type*} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : (n : ℕ) → Measure (Ω n))
    (O : (n : ℕ) → Ω n → Fin n → Obs 𝒳)
    (m r g : ℕ → Bool → 𝒳 → ℝ)
    (m_hat r_hat g_hat : (n : ℕ) → Ω n → Bool → 𝒳 → ℝ) :
    WeakIVNuisanceCondition μ O m r g m_hat r_hat g_hat =
      ((∀ n, AEMeasurable
        (fun ω ↦ empiricalMean n (O n ω) (psiA (m_hat n ω) (r_hat n ω))) (μ n)) ∧
      (∀ n, AEMeasurable
        (fun ω ↦ empiricalMean n (O n ω) (psiB (m_hat n ω) (g_hat n ω))) (μ n)) ∧
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun n ↦ (μ n).real {ω | ε ≤ |Real.sqrt n *
          (empiricalMean n (O n ω) (psiA (m_hat n ω) (r_hat n ω)) -
            empiricalMean n (O n ω) (psiA (m n) (r n)))|}) atTop (𝓝 0)) ∧
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun n ↦ (μ n).real {ω | ε ≤ |Real.sqrt n *
          (empiricalMean n (O n ω) (psiB (m_hat n ω) (g_hat n ω)) -
            empiricalMean n (O n ω) (psiB (m n) (g n)))|}) atTop (𝓝 0))) := by rfl

/-- Characterization of `WeakIVNuisanceCondition`. -/
@[grind =]
theorem weakIVNuisanceCondition_iff {𝒳 : Type*} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {μ : (n : ℕ) → Measure (Ω n)}
    {O : (n : ℕ) → Ω n → Fin n → Obs 𝒳}
    {m r g : ℕ → Bool → 𝒳 → ℝ}
    {m_hat r_hat g_hat : (n : ℕ) → Ω n → Bool → 𝒳 → ℝ} :
    WeakIVNuisanceCondition μ O m r g m_hat r_hat g_hat ↔
      (∀ n, AEMeasurable
        (fun ω ↦ empiricalMean n (O n ω) (psiA (m_hat n ω) (r_hat n ω))) (μ n)) ∧
      (∀ n, AEMeasurable
        (fun ω ↦ empiricalMean n (O n ω) (psiB (m_hat n ω) (g_hat n ω))) (μ n)) ∧
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun n ↦ (μ n).real {ω | ε ≤ |Real.sqrt n *
          (empiricalMean n (O n ω) (psiA (m_hat n ω) (r_hat n ω)) -
            empiricalMean n (O n ω) (psiA (m n) (r n)))|}) atTop (𝓝 0)) ∧
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun n ↦ (μ n).real {ω | ε ≤ |Real.sqrt n *
          (empiricalMean n (O n ω) (psiB (m_hat n ω) (g_hat n ω)) -
            empiricalMean n (O n ω) (psiB (m n) (g n)))|}) atTop (𝓝 0)) :=
  by exact Iff.rfl

/-- Under **Condition 1** and true conditional-expectation nuisances, the target LATE functional
is constant across `n ≥ 1` and equals $\varphi(P_n) = c_b / c_a$ (line 252). -/
theorem lateFunctional_eq_div_of_weakIVCondition {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : ℕ → Measure (Obs 𝒳)} [∀ n, IsProbabilityMeasure (P n)]
    {m r g : ℕ → Bool → 𝒳 → ℝ} {c_a c_b c : ℝ} {SigmaAb : Matrix (Fin 2) (Fin 2) ℝ}
    (hweak : WeakIVCondition P m r g c_a c_b c SigmaAb) {n : ℕ} (hn : 1 ≤ n)
    (hnuis : IsTrueNuisance (P n) (m n) (r n) (g n))
    {c_m : ℝ} (hc_pos : 0 < c_m) (hm_pos : ∀ z, ∀ᵐ o ∂P n, c_m ≤ m n z (covariate o))
    (hY : Integrable outcome (P n))
    (hg_int : ∀ z, Integrable (fun o : Obs 𝒳 ↦ g n z (covariate o)) (P n))
    (hr_int : ∀ z, Integrable (fun o : Obs 𝒳 ↦ r n z (covariate o)) (P n)) :
    lateFunctional (P n) (r n) (g n) = c_b / c_a := by
  rcases hweak with ⟨_, _, _, _, _, hEA, hEB, _, _⟩
  have hsqrt : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn))
  rw [lateFunctional_eq_div_integral_psi hnuis hc_pos hm_pos hY hg_int hr_int,
    hEB n hn, hEA n hn, div_div_div_cancel_right₀ hsqrt]

end WeakIVDefs

/-! ### Helper Lemmas for Measurability, Boundedness, and Gaussian Anti-Concentration -/

section WeakIVHelpers

private theorem measurable_covar {𝒳 : Type*} [MeasurableSpace 𝒳] :
    Measurable (covariate (𝒳 := 𝒳)) := by
  rw [show (covariate (𝒳 := 𝒳)) = fun o ↦ o.2.2.2 from funext covariate_def]
  exact measurable_snd.comp (measurable_snd.comp measurable_snd)

private theorem measurable_instSign {𝒳 : Type*} [MeasurableSpace 𝒳] :
    Measurable (instrumentSign (𝒳 := 𝒳)) := by
  rw [show (instrumentSign (𝒳 := 𝒳)) = fun o ↦ if o.2.2.1 then 1 else -1 from
    funext instrumentSign_def]
  exact Measurable.ite ((measurable_fst.comp (measurable_snd.comp measurable_snd))
    (MeasurableSet.singleton true)) measurable_const measurable_const

private theorem measurable_treat {𝒳 : Type*} [MeasurableSpace 𝒳] :
    Measurable (treatment (𝒳 := 𝒳)) := by
  rw [show (treatment (𝒳 := 𝒳)) = fun o ↦ if o.2.1 then 1 else 0 from funext treatment_def]
  exact Measurable.ite ((measurable_fst.comp measurable_snd) (MeasurableSet.singleton true))
    measurable_const measurable_const

private theorem measurable_nuis_eval {𝒳 : Type*} [MeasurableSpace 𝒳]
    {f : Bool → 𝒳 → ℝ} (hf : ∀ z, Measurable (f z)) :
    Measurable (fun o : Obs 𝒳 ↦ f o.2.2.1 (covariate o)) := by
  have heq : (fun o : Obs 𝒳 ↦ f o.2.2.1 (covariate o)) =
      fun o ↦ if o.2.2.1 then f true (covariate o) else f false (covariate o) := by
    ext ⟨y, a, z, x⟩; cases z <;> rfl
  rw [heq]
  exact Measurable.ite ((measurable_fst.comp (measurable_snd.comp measurable_snd))
    (MeasurableSet.singleton true)) ((hf true).comp measurable_covar)
    ((hf false).comp measurable_covar)

private theorem measurable_psiA {𝒳 : Type*} [MeasurableSpace 𝒳]
    {m r : Bool → 𝒳 → ℝ} (hm : ∀ z, Measurable (m z)) (hr : ∀ z, Measurable (r z)) :
    Measurable (psiA m r) := by
  rw [funext (psiA_def m r)]
  exact ((measurable_instSign.div (measurable_nuis_eval hm)).mul
    (measurable_treat.sub (measurable_nuis_eval hr))).add
    ((hr true).comp measurable_covar) |>.sub ((hr false).comp measurable_covar)

private theorem measurable_psiB {𝒳 : Type*} [MeasurableSpace 𝒳]
    {m g : Bool → 𝒳 → ℝ} (hm : ∀ z, Measurable (m z)) (hg : ∀ z, Measurable (g z)) :
    Measurable (psiB m g) := by
  rw [funext (psiB_def m g), funext outcome_def]
  exact ((measurable_instSign.div (measurable_nuis_eval hm)).mul
    (measurable_fst.sub (measurable_nuis_eval hg))).add
    ((hg true).comp measurable_covar) |>.sub ((hg false).comp measurable_covar)

private theorem continuous_toLp_two_pair :
    Continuous (fun p : ℝ × ℝ ↦ (WithLp.toLp 2 ![p.1, p.2] : EuclideanSpace ℝ (Fin 2))) :=
  (LinearMap.continuous_of_finiteDimensional
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap).comp
    (continuous_pi fun i : Fin 2 ↦ by
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd)

private theorem measurable_influenceVec {𝒳 : Type*} [MeasurableSpace 𝒳]
    {m r g : Bool → 𝒳 → ℝ}
    (hm : ∀ z, Measurable (m z)) (hr : ∀ z, Measurable (r z)) (hg : ∀ z, Measurable (g z)) :
    Measurable (influenceVec m r g) :=
  continuous_toLp_two_pair.measurable.comp ((measurable_psiA hm hr).prodMk (measurable_psiB hm hg))

private theorem norm_toLp_two_le {a b c : ℝ} (hc : 0 ≤ c) (ha : |a| ≤ c) (hb : |b| ≤ c) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ≤ Real.sqrt 2 * c := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  have hsq : a ^ 2 + b ^ 2 ≤ (Real.sqrt 2 * c) ^ 2 := by
    have ha2 : a ^ 2 ≤ c ^ 2 := sq_le_sq.mpr (by simpa [abs_of_nonneg hc] using ha)
    have hb2 : b ^ 2 ≤ c ^ 2 := sq_le_sq.mpr (by simpa [abs_of_nonneg hc] using hb)
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

private theorem memLp_influenceVec_of_ae_bound {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : Measure (Obs 𝒳)} [IsProbabilityMeasure P] {m r g : Bool → 𝒳 → ℝ} {c : ℝ}
    (hc : 0 < c) (hm : ∀ z, Measurable (m z)) (hr : ∀ z, Measurable (r z))
    (hg : ∀ z, Measurable (g z))
    (hbd : ∀ᵐ o ∂P, |psiA m r o| ≤ c ∧ |psiB m g o| ≤ c) :
    MemLp (influenceVec m r g) 2 P :=
  memLp_top_of_bound (measurable_influenceVec hm hr hg).aestronglyMeasurable (Real.sqrt 2 * c)
    (hbd.mono fun _ ho ↦ norm_toLp_two_le hc.le ho.1 ho.2) |>.mono_exponent (by norm_num)

private theorem aemeasurable_empDiff_vec {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : ℕ → Measure (Obs 𝒳)} {m r g : ℕ → Bool → 𝒳 → ℝ}
    {c_a c_b c : ℝ} {SigmaAb : Matrix (Fin 2) (Fin 2) ℝ}
    (hweak : WeakIVCondition P m r g c_a c_b c SigmaAb)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : (n : ℕ) → Measure (Ω n)}
    {O : (n : ℕ) → Ω n → Fin n → Obs 𝒳}
    (hO : ∀ n : ℕ, 1 ≤ n → ∀ k : Fin n, AEMeasurable (fun ω ↦ O n ω k) (μ n)) (n : ℕ) :
    AEMeasurable (fun ω : Ω n ↦
      (WithLp.toLp 2 ![
        Real.sqrt n * (empiricalMean n (O n ω) (psiA (m n) (r n)) - ∫ o, psiA (m n) (r n) o ∂P n),
        Real.sqrt n * (empiricalMean n (O n ω) (psiB (m n) (g n)) - ∫ o, psiB (m n) (g n) o ∂P n)] :
        EuclideanSpace ℝ (Fin 2))) (μ n) := by
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
  · simp
  · rcases hweak with ⟨_, _, _, _, hmeas, _, _, _, _⟩
    have hmA := measurable_psiA (fun z ↦ (hmeas n hn z).1) (fun z ↦ (hmeas n hn z).2.1)
    have hmB := measurable_psiB (fun z ↦ (hmeas n hn z).1) (fun z ↦ (hmeas n hn z).2.2)
    have hA : AEMeasurable (fun ω : Ω n ↦
        Real.sqrt n * (empiricalMean n (O n ω) (psiA (m n) (r n)) -
          ∫ o, psiA (m n) (r n) o ∂P n)) (μ n) := by
      refine AEMeasurable.const_mul (AEMeasurable.sub_const ?_ _) _
      conv_lhs => ext ω; rw [empiricalMean_def]
      exact AEMeasurable.const_mul
        (Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦ hmA.comp_aemeasurable (hO n hn k)) _
    have hB : AEMeasurable (fun ω : Ω n ↦
        Real.sqrt n * (empiricalMean n (O n ω) (psiB (m n) (g n)) -
          ∫ o, psiB (m n) (g n) o ∂P n)) (μ n) := by
      refine AEMeasurable.const_mul (AEMeasurable.sub_const ?_ _) _
      conv_lhs => ext ω; rw [empiricalMean_def]
      exact AEMeasurable.const_mul
        (Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦ hmB.comp_aemeasurable (hO n hn k)) _
    exact continuous_toLp_two_pair.measurable.comp_aemeasurable (hA.prodMk hB)

private theorem posDef_entry_zero_pos {SigmaAb : Matrix (Fin 2) (Fin 2) ℝ}
    (hSigma : SigmaAb.PosDef) :
    0 < SigmaAb 0 0 := by
  let e0 : Fin 2 →₀ ℝ := Finsupp.single 0 1
  have he0 : e0 ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  have hpos := @hSigma.2 e0 he0
  simpa [e0] using hpos

private theorem hasLaw_coord_zero_gaussianReal {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    {SigmaAb : Matrix (Fin 2) (Fin 2) ℝ} (hSigma : SigmaAb.PosDef)
    (hZ : HasLaw Z (multivariateGaussian 0 SigmaAb) P') :
    HasLaw (fun ω' ↦ Z ω' 0)
      (gaussianReal 0 ⟨SigmaAb 0 0, (posDef_entry_zero_pos hSigma).le⟩) P' := by
  let u0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hinner : (fun ω' ↦ ⟪Z ω', u0⟫) = fun ω' ↦ Z ω' 0 := by
    ext ω'; simp [u0, PiLp.inner_apply, Fin.sum_univ_two]
  have hu0_quad : u0.ofLp ⬝ᵥ SigmaAb.mulVec u0.ofLp = SigmaAb 0 0 := by
    simp [u0, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have h := hasLaw_inner_right_multivariateGaussian hSigma.posSemidef hZ u0
  rw [hinner, inner_zero_left] at h
  have hv_eq : (⟨u0.ofLp ⬝ᵥ SigmaAb.mulVec u0.ofLp,
      hSigma.posSemidef.dotProduct_mulVec_nonneg u0.ofLp⟩ : ℝ≥0) =
      ⟨SigmaAb 0 0, (posDef_entry_zero_pos hSigma).le⟩ := by
    ext; exact hu0_quad
  rwa [hv_eq] at h

private theorem clampInv_continuous {δ : ℝ} (hδ : 0 < δ) :
    Continuous (fun u : ℝ ↦ u / max (u ^ 2) (δ ^ 2)) :=
  continuous_id.div ((continuous_id.pow 2).max continuous_const) fun u ↦
    (lt_of_lt_of_le (sq_pos_of_pos hδ) (le_max_right (u ^ 2) (δ ^ 2))).ne'

private theorem clampInv_eq_inv {δ u : ℝ} (hδ : 0 < δ) (hu : δ ≤ |u|) :
    u / max (u ^ 2) (δ ^ 2) = u⁻¹ := by
  have hsq : δ ^ 2 ≤ u ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hδ])
  rw [max_eq_left hsq, sq, div_mul_eq_div_div, div_self (abs_pos.mp (hδ.trans_le hu)), one_div]

private theorem measureReal_add_abs_lt_lt_of_tendsto {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (n : ℕ) → Ω n → ℝ} {Z0 : Ω' → ℝ} {v0 : ℝ≥0} (hv0 : v0 ≠ 0)
    (hXZ : TendstoInDistribution X atTop Z0 μ P')
    (hZ0 : HasLaw Z0 (gaussianReal 0 v0) P') (c_a : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧
      P'.real {ω' | |c_a + Z0 ω'| ≤ δ} < η ∧
      ∀ᶠ n in atTop, (μ n).real {ω | |c_a + X n ω| ≤ δ} < η := by
  have hnull : NullSingletonClass (P'.map Z0) :=
    hZ0.map_eq.symm ▸ nullSingletonClass_gaussianReal hv0
  let μs : ℕ → ProbabilityMeasure ℝ := fun n ↦ ⟨(μ n).map (X n), inferInstance⟩
  let ν : ProbabilityMeasure ℝ := ⟨P'.map Z0, inferInstance⟩
  have hnull_ν : NullSingletonClass (ν : Measure ℝ) := hnull
  obtain ⟨δ, hδ_pos, hev⟩ :=
    ProbabilityMeasure.eventually_forall_measureReal_Icc_lt_of_tendsto (μs := μs) (μ := ν)
      hXZ.tendsto hη
  have hZ_cont : Continuous (cdf (P'.map Z0)) := Measure.continuous_cdf_of_noAtoms (P'.map Z0)
  let g_lim : ℝ → ℝ := fun t ↦ cdf (P'.map Z0) (-c_a + t) - cdf (P'.map Z0) (-c_a - 2 * t)
  have hg_cont : Continuous g_lim :=
    (hZ_cont.comp (continuous_const.add continuous_id)).sub
      (hZ_cont.comp (continuous_const.sub (continuous_const.mul continuous_id)))
  have hg_zero : g_lim 0 = 0 := by simp [g_lim]
  have hg_tendsto : Tendsto g_lim (𝓝 0) (𝓝 0) := by
    simpa [hg_zero] using hg_cont.tendsto 0
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ :=
    Metric.eventually_nhds_iff.mp (hg_tendsto.eventually (gt_mem_nhds hη))
  let δ' : ℝ := min δ (δ₀ / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ_pos (half_pos hδ₀_pos)
  refine ⟨δ', hδ'_pos, ?_, ?_⟩
  · have hsub : {ω' | |c_a + Z0 ω'| ≤ δ'} ⊆ Z0 ⁻¹' Set.Ioc (-c_a - 2 * δ') (-c_a + δ') := by
      intro ω' (hω' : |c_a + Z0 ω'| ≤ δ')
      rcases abs_le.mp hω' with ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    have hmeas_Ioc : P'.real (Z0 ⁻¹' Set.Ioc (-c_a - 2 * δ') (-c_a + δ')) = g_lim δ' := by
      have hmap : (P'.map Z0).real (Set.Ioc (-c_a - 2 * δ') (-c_a + δ')) =
          P'.real (Z0 ⁻¹' Set.Ioc (-c_a - 2 * δ') (-c_a + δ')) := by
        simp only [Measure.real,
          Measure.map_apply_of_aemeasurable hZ0.aemeasurable measurableSet_Ioc]
      rw [← hmap, (P'.map Z0).measureReal_Ioc_eq_cdf_sub (by linarith)]
    have hlt_δ₀ : dist δ' 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ'_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ₀_pos)
    exact (measureReal_mono hsub (measure_ne_top P' _)).trans_lt (hmeas_Ioc ▸ hδ₀ hlt_δ₀)
  · filter_upwards [hev] with n hn
    have hle : (μ n).real {ω | |c_a + X n ω| ≤ δ'} ≤
        (μs n : Measure ℝ).real (Set.Icc (-c_a - δ) (-c_a + δ)) := by
      have hmap : (μs n : Measure ℝ).real (Set.Icc (-c_a - δ) (-c_a + δ)) =
          (μ n).real (X n ⁻¹' Set.Icc (-c_a - δ) (-c_a + δ)) := by
        simp only [μs, ProbabilityMeasure.coe_mk, Measure.real,
          Measure.map_apply_of_aemeasurable (hXZ.forall_aemeasurable n) measurableSet_Icc]
      rw [hmap]
      refine measureReal_mono (fun ω (hω : |c_a + X n ω| ≤ δ') ↦ ?_) (measure_ne_top (μ n) _)
      rcases abs_le.mp hω with ⟨h1, h2⟩
      have hδ'_le : δ' ≤ δ := min_le_left _ _
      exact ⟨by linarith, by linarith⟩
    exact hle.trans_lt (hn (-c_a))

end WeakIVHelpers

/-! ### Lemma 1: Bivariate Lindeberg–Feller CLT under Weak Instruments -/

section Lemma1

/-- **Lemma 1** (lines 503–531): under **Condition 1**
(`WeakIVCondition`), for row-wise i.i.d. observations $O_{n,0}, \dots, O_{n,n-1} \sim P_n$
($n \ge 1$), the scaled empirical influence vector
$\sqrt{n}\bigl(\mathbb{P}_n\psi_{a,\eta_{P_n}} - E_{P_n}\psi_{a,\eta_{P_n}},\,
\mathbb{P}_n\psi_{b,\eta_{P_n}} - E_{P_n}\psi_{b,\eta_{P_n}}\bigr)$
converges in distribution as $n \to \infty$ to `multivariateGaussian 0 Σ_ab`. -/
theorem tendstoInDistribution_sqrt_empDiff_multivariateGaussian {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : ℕ → Measure (Obs 𝒳)} [∀ n, IsProbabilityMeasure (P n)]
    {m r g : ℕ → Bool → 𝒳 → ℝ} {c_a c_b c : ℝ} {SigmaAb : Matrix (Fin 2) (Fin 2) ℝ}
    (hweak : WeakIVCondition P m r g c_a c_b c SigmaAb)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {O : (n : ℕ) → Ω n → Fin n → Obs 𝒳}
    (hindep : ∀ n : ℕ, 1 ≤ n → iIndepFun (fun k : Fin n ↦ fun ω ↦ O n ω k) (μ n))
    (hident : ∀ n : ℕ, 1 ≤ n → ∀ k : Fin n, IdentDistrib (fun ω ↦ O n ω k) id (μ n) (P n))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)} (hZ : HasLaw Z (multivariateGaussian 0 SigmaAb) P') :
    TendstoInDistribution
      (fun (n : ℕ) (ω : Ω n) ↦
        (WithLp.toLp 2 ![
          Real.sqrt n * (empiricalMean n (O n ω) (psiA (m n) (r n)) -
            ∫ o, psiA (m n) (r n) o ∂P n),
          Real.sqrt n * (empiricalMean n (O n ω) (psiB (m n) (g n)) -
            ∫ o, psiB (m n) (g n) o ∂P n)] : EuclideanSpace ℝ (Fin 2)))
      atTop Z μ P' := by
  rcases hweak with ⟨hc_a, hc_b, hc_pos, hSigma_pd, hmeas, hEA, hEB, hcov_lim, hbd⟩
  have hweak' : WeakIVCondition P m r g c_a c_b c SigmaAb :=
    ⟨hc_a, hc_b, hc_pos, hSigma_pd, hmeas, hEA, hEB, hcov_lim, hbd⟩
  let V : ℕ → Obs 𝒳 → EuclideanSpace ℝ (Fin 2) := fun n ↦ influenceVec (m n) (r n) (g n)
  let meanV : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ ∫ o, V n o ∂P n
  have hV_Lp {n : ℕ} (hn : 1 ≤ n) : MemLp (V n) 2 (P n) :=
    memLp_influenceVec_of_ae_bound hc_pos (fun z ↦ (hmeas n hn z).1)
      (fun z ↦ (hmeas n hn z).2.1) (fun z ↦ (hmeas n hn z).2.2) (hbd n hn)
  have hV_mean_bd {n : ℕ} (hn : 1 ≤ n) : ‖meanV n‖ ≤ Real.sqrt 2 * c := by
    calc
      ‖meanV n‖ ≤ ∫ o, ‖V n o‖ ∂P n := norm_integral_le_integral_norm _
      _ ≤ ∫ _, Real.sqrt 2 * c ∂P n :=
        integral_mono_ae ((hV_Lp hn).norm.integrable one_le_two) (integrable_const _)
          ((hbd n hn).mono fun _ ho ↦ norm_toLp_two_le hc_pos.le ho.1 ho.2)
      _ = Real.sqrt 2 * c := by simp
  let X : (n : ℕ) → ℕ → Ω n → EuclideanSpace ℝ (Fin 2) := fun n j ω ↦
    if hj : j < n then
      (Real.sqrt n)⁻¹ • (V n (O n ω ⟨j, hj⟩) - meanV n)
    else 0
  have hX_eq_of_lt {n j : ℕ} (hj : j < n) :
      X n j = fun ω ↦ (Real.sqrt n)⁻¹ • (V n (O n ω ⟨j, hj⟩) - meanV n) := by
    ext ω; simp [X, hj]
  have hX_Lp : ∀ n, ∀ j < n, MemLp (X n j) 2 (μ n) := by
    intro n j hj
    have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.zero_lt_of_lt hj)
    rw [hX_eq_of_lt hj]
    have hVO_id : IdentDistrib (fun ω ↦ V n (O n ω ⟨j, hj⟩)) (V n) (μ n) (P n) :=
      (hident n hn ⟨j, hj⟩).comp
        (measurable_influenceVec (fun z ↦ (hmeas n hn z).1)
          (fun z ↦ (hmeas n hn z).2.1) (fun z ↦ (hmeas n hn z).2.2))
    have hVO : MemLp (fun ω ↦ V n (O n ω ⟨j, hj⟩)) 2 (μ n) :=
      hVO_id.memLp_iff.mpr (hV_Lp hn)
    exact (hVO.sub (memLp_const (meanV n))).const_smul (Real.sqrt n)⁻¹
  have hX_indep : ∀ n, iIndepFun ((Finset.range n).restrict (X n)) (μ n) := by
    intro n
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
    · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
      intro s _ _
      have hs : s = ∅ :=
        Finset.eq_empty_of_forall_notMem fun x _ ↦ Nat.not_lt_zero _ (Finset.mem_range.mp x.2)
      subst hs; rw [Finset.prod_empty]; simp
    · let e : Finset.range n ≃ Fin n :=
        { toFun := fun i ↦ ⟨i.1, Finset.mem_range.mp i.2⟩
          invFun := fun k ↦ ⟨k.1, Finset.mem_range.mpr k.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hind_e := (hindep n hn).precomp e.injective
      let φ : Finset.range n → Obs 𝒳 → EuclideanSpace ℝ (Fin 2) := fun _ o ↦
        (Real.sqrt n)⁻¹ • (V n o - meanV n)
      have hφ_meas (i : Finset.range n) : Measurable (φ i) :=
        (measurable_const_smul _).comp
          ((measurable_influenceVec (fun z ↦ (hmeas n hn z).1)
            (fun z ↦ (hmeas n hn z).2.1) (fun z ↦ (hmeas n hn z).2.2)).sub measurable_const)
      have heq : (Finset.range n).restrict (X n) = fun i ω ↦ φ i (O n ω (e i)) := by
        ext i ω
        have hi : i.1 < n := Finset.mem_range.mp i.2
        simp [X, hi, φ, e]
      rw [heq]
      exact hind_e.comp φ hφ_meas
  have hX_mean : ∀ n, ∀ j < n, ∫ ω, X n j ω ∂μ n = 0 := by
    intro n j hj
    have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.zero_lt_of_lt hj)
    rw [hX_eq_of_lt hj]
    have hO_id := hident n hn ⟨j, hj⟩
    have hV_int : Integrable (V n) (P n) := (hV_Lp hn).integrable one_le_two
    have hVO_id : IdentDistrib (fun ω ↦ V n (O n ω ⟨j, hj⟩)) (V n) (μ n) (P n) :=
      hO_id.comp
        (measurable_influenceVec (fun z ↦ (hmeas n hn z).1)
          (fun z ↦ (hmeas n hn z).2.1) (fun z ↦ (hmeas n hn z).2.2))
    have hVO_int : Integrable (fun ω ↦ V n (O n ω ⟨j, hj⟩)) (μ n) :=
      (hVO_id.memLp_iff.mpr (hV_Lp hn)).integrable one_le_two
    rw [integral_smul, integral_sub hVO_int (integrable_const (meanV n)),
      integral_const, probReal_univ, one_smul]
    have hmap_int : ∫ ω, V n (O n ω ⟨j, hj⟩) ∂μ n = meanV n := by
      have hmV : AEStronglyMeasurable (V n) ((μ n).map (fun ω ↦ O n ω ⟨j, hj⟩)) := by
        rw [hO_id.map_eq, Measure.map_id]; exact hV_int.aestronglyMeasurable
      rw [← integral_map hO_id.aemeasurable_fst hmV, hO_id.map_eq, Measure.map_id]
    rw [hmap_int, sub_self, smul_zero]
  have hX_lind : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ ∑ j ∈ Finset.range n,
        ∫ ω in {ω | ε < ‖X n j ω‖}, ‖X n j ω‖ ^ 2 ∂μ n) atTop (𝓝 0) := by
    intro ε hε
    let B : ℝ := 2 * Real.sqrt 2 * c
    have hB_pos : 0 < B := by positivity
    have hlim_B : Tendsto (fun n : ℕ ↦ B / Real.sqrt n) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N, hN⟩ := exists_nat_gt ((B / δ) ^ 2)
      refine ⟨max N 1, fun n hn ↦ ?_⟩
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one
        ((le_max_right N 1).trans hn))
      have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
      have hN_lt : (B / δ) ^ 2 < n := hN.trans_le (Nat.cast_le.mpr ((le_max_left N 1).trans hn))
      have hB_lt_sqrt : B / δ < Real.sqrt n := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ B / δ)]
        exact Real.sqrt_lt_sqrt (by positivity) hN_lt
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
      rw [div_lt_iff₀ hsqrt_pos]
      rw [div_lt_iff₀ hδ] at hB_lt_sqrt
      linarith [mul_comm δ (Real.sqrt n)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hlim_B.eventually (gt_mem_nhds hε)] with n hn hBn
    symm
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j < n := Finset.mem_range.mp hj
    have hae_le : ∀ᵐ ω ∂μ n, ‖X n j ω‖ ≤ B / Real.sqrt n := by
      have hO_id := hident n hn ⟨j, hjk⟩
      have hae_V : ∀ᵐ o ∂P n, ‖(Real.sqrt n)⁻¹ • (V n o - meanV n)‖ ≤ B / Real.sqrt n := by
        filter_upwards [hbd n hn] with o ho
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_mul_eq_div]
        refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        calc
          ‖V n o - meanV n‖ ≤ ‖V n o‖ + ‖meanV n‖ := norm_sub_le _ _
          _ ≤ Real.sqrt 2 * c + Real.sqrt 2 * c :=
            add_le_add (norm_toLp_two_le hc_pos.le ho.1 ho.2) (hV_mean_bd hn)
          _ = B := by dsimp [B]; ring
      have hae_map : ∀ᵐ o ∂((μ n).map (fun ω ↦ O n ω ⟨j, hjk⟩)),
          ‖(Real.sqrt n)⁻¹ • (V n o - meanV n)‖ ≤ B / Real.sqrt n := by
        rw [hO_id.map_eq, Measure.map_id]; exact hae_V
      have hae_comp := ae_of_ae_map hO_id.aemeasurable_fst hae_map
      filter_upwards [hae_comp] with ω hω
      rw [hX_eq_of_lt hjk]
      exact hω
    have hind_zero : {ω | ε < ‖X n j ω‖}.indicator (fun ω ↦ ‖X n j ω‖ ^ 2) =ᵐ[μ n] 0 := by
      filter_upwards [hae_le] with ω hω
      have hnot : ¬ ε < ‖X n j ω‖ := not_lt_of_ge (hω.trans hBn.le)
      simp [hnot]
    have hmeas_set : NullMeasurableSet {ω | ε < ‖X n j ω‖} (μ n) :=
      (aestronglyMeasurable_const :
        AEStronglyMeasurable (fun _ : Ω n ↦ ε) (μ n)).nullMeasurableSet_lt
        (hX_Lp n j hjk).aestronglyMeasurable.norm
    rw [← integral_indicator₀ hmeas_set]
    exact integral_eq_zero_of_ae hind_zero
  have hX_cov : ∀ a b : Fin 2, Tendsto (fun n ↦ ∑ j ∈ Finset.range n,
      ∫ ω, X n j ω a * X n j ω b ∂μ n) atTop (𝓝 (SigmaAb a b)) := by
    intro a b
    refine (hcov_lim a b).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
    have hV_coord_Lp (d : Fin 2) : MemLp (fun o ↦ V n o d) 2 (P n) :=
      (EuclideanSpace.proj (𝕜 := ℝ) d).comp_memLp' (hV_Lp hn)
    have hmean_coord (d : Fin 2) : meanV n d = ∫ o, V n o d ∂P n := by
      have h1 : (fun o ↦ V n o d) = fun o ↦ EuclideanSpace.proj (𝕜 := ℝ) d (V n o) := rfl
      rw [h1, (EuclideanSpace.proj (𝕜 := ℝ) d).integral_comp_comm
        ((hV_Lp hn).integrable one_le_two)]
      rfl
    have hj_term {j : ℕ} (hj : j < n) :
        ∫ ω, X n j ω a * X n j ω b ∂μ n =
          (n : ℝ)⁻¹ * influenceCovMatrix (P n) (m n) (r n) (g n) a b := by
      have hO_id := hident n hn ⟨j, hj⟩
      have hpt (ω : Ω n) : X n j ω a * X n j ω b =
          (n : ℝ)⁻¹ * ((V n (O n ω ⟨j, hj⟩) a - ∫ o, V n o a ∂P n) *
            (V n (O n ω ⟨j, hj⟩) b - ∫ o, V n o b ∂P n)) := by
        rw [hX_eq_of_lt hj]
        simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hmean_coord]
        have hsq : (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ = (n : ℝ)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt hn_pos.le]
        calc
          (Real.sqrt n)⁻¹ * (V n (O n ω ⟨j, hj⟩) a - ∫ o, V n o a ∂P n) *
              ((Real.sqrt n)⁻¹ * (V n (O n ω ⟨j, hj⟩) b - ∫ o, V n o b ∂P n))
              = ((Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹) *
                  ((V n (O n ω ⟨j, hj⟩) a - ∫ o, V n o a ∂P n) *
                    (V n (O n ω ⟨j, hj⟩) b - ∫ o, V n o b ∂P n)) := by ring
          _ = (n : ℝ)⁻¹ * ((V n (O n ω ⟨j, hj⟩) a - ∫ o, V n o a ∂P n) *
                (V n (O n ω ⟨j, hj⟩) b - ∫ o, V n o b ∂P n)) := by rw [hsq]
      simp_rw [hpt]
      rw [integral_const_mul]
      congr 1
      let g_ab : Obs 𝒳 → ℝ := fun o ↦
        (V n o a - ∫ o', V n o' a ∂P n) * (V n o b - ∫ o', V n o' b ∂P n)
      have hg_int : Integrable g_ab (P n) :=
        ((hV_coord_Lp a).sub (memLp_const _)).integrable_mul ((hV_coord_Lp b).sub (memLp_const _))
      have hm_g : AEStronglyMeasurable g_ab ((μ n).map (fun ω ↦ O n ω ⟨j, hj⟩)) := by
        rw [hO_id.map_eq, Measure.map_id]; exact hg_int.aestronglyMeasurable
      change ∫ ω, g_ab (O n ω ⟨j, hj⟩) ∂μ n = influenceCovMatrix (P n) (m n) (r n) (g n) a b
      rw [← integral_map hO_id.aemeasurable_fst hm_g, hO_id.map_eq, Measure.map_id,
        influenceCovMatrix_def, covMatrix_map_apply (hV_Lp hn) a b]
      rfl
    calc
      influenceCovMatrix (P n) (m n) (r n) (g n) a b
          = (n : ℝ) * ((n : ℝ)⁻¹ * influenceCovMatrix (P n) (m n) (r n) (g n) a b) := by
        rw [mul_inv_cancel_left₀ hn_pos.ne']
      _ = ∑ j ∈ Finset.range n,
            (n : ℝ)⁻¹ * influenceCovMatrix (P n) (m n) (r n) (g n) a b := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ j ∈ Finset.range n, ∫ ω, X n j ω a * X n j ω b ∂μ n :=
        Finset.sum_congr rfl fun j hj ↦ (hj_term (Finset.mem_range.mp hj)).symm
  have hclt := tendstoInDistribution_sum_multivariateGaussian_of_lindeberg
    hSigma_pd.posSemidef hX_Lp hX_indep hX_mean hX_lind hX_cov hZ
  refine hclt.congr' (aemeasurable_empDiff_vec hweak' fun n hn k ↦
    (hident n hn k).aemeasurable_fst) ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hV_coord_Lp (d : Fin 2) : MemLp (fun o ↦ V n o d) 2 (P n) :=
    (EuclideanSpace.proj (𝕜 := ℝ) d).comp_memLp' (hV_Lp hn)
  have hmean_coord (d : Fin 2) : meanV n d = ∫ o, V n o d ∂P n := by
    have h1 : (fun o ↦ V n o d) = fun o ↦ EuclideanSpace.proj (𝕜 := ℝ) d (V n o) := rfl
    rw [h1, (EuclideanSpace.proj (𝕜 := ℝ) d).integral_comp_comm
      ((hV_Lp hn).integrable one_le_two)]
    rfl
  have hsum_range_fin (f : ℕ → ℝ) : ∑ j ∈ Finset.range n, f j = ∑ k : Fin n, f k := by
    refine (Finset.sum_bij (fun (k : Fin n) _ ↦ (k : ℕ))
      (fun k _ ↦ Finset.mem_range.mpr k.2)
      (fun a _ b _ h ↦ Fin.ext h)
      (fun j hj ↦ ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)).symm
  ext i
  fin_cases i
  · simp only [WithLp.ofLp_sum, Finset.sum_apply, Fin.zero_eta, Matrix.cons_val_zero,
      empiricalMean_def]
    rw [hsum_range_fin]
    have hsum : ∑ k : Fin n, (X n (k : ℕ) ω).ofLp 0 =
        ∑ k : Fin n,
          (Real.sqrt n)⁻¹ * (psiA (m n) (r n) (O n ω k) - ∫ o, psiA (m n) (r n) o ∂P n) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hX_eq_of_lt k.2]
      simp [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hmean_coord, V, influenceVec_apply_zero]
    rw [hsum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hsqrt_eq : Real.sqrt n = (Real.sqrt n)⁻¹ * (n : ℝ) := by
      calc
        Real.sqrt n = (Real.sqrt n)⁻¹ * (Real.sqrt n * Real.sqrt n) := by
          rw [inv_mul_cancel_left₀ hsqrt_pos.ne']
        _ = (Real.sqrt n)⁻¹ * (n : ℝ) := by rw [Real.mul_self_sqrt hn_pos.le]
    calc
      (Real.sqrt n)⁻¹ *
          ((∑ k : Fin n, psiA (m n) (r n) (O n ω k)) - (n : ℝ) * ∫ o, psiA (m n) (r n) o ∂P n)
          = ((Real.sqrt n)⁻¹ * (n : ℝ)) *
              ((n : ℝ)⁻¹ * (∑ k : Fin n, psiA (m n) (r n) (O n ω k)) -
                ∫ o, psiA (m n) (r n) o ∂P n) := by
        field_simp [hn_pos.ne']
      _ = Real.sqrt n *
            ((n : ℝ)⁻¹ * (∑ k : Fin n, psiA (m n) (r n) (O n ω k)) -
              ∫ o, psiA (m n) (r n) o ∂P n) := by rw [← hsqrt_eq]
  · simp only [WithLp.ofLp_sum, Finset.sum_apply, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_zero, empiricalMean_def]
    rw [hsum_range_fin]
    have hsum : ∑ k : Fin n, (X n (k : ℕ) ω).ofLp 1 =
        ∑ k : Fin n,
          (Real.sqrt n)⁻¹ * (psiB (m n) (g n) (O n ω k) - ∫ o, psiB (m n) (g n) o ∂P n) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hX_eq_of_lt k.2]
      simp [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hmean_coord, V, influenceVec_apply_one]
    rw [hsum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hsqrt_eq : Real.sqrt n = (Real.sqrt n)⁻¹ * (n : ℝ) := by
      calc
        Real.sqrt n = (Real.sqrt n)⁻¹ * (Real.sqrt n * Real.sqrt n) := by
          rw [inv_mul_cancel_left₀ hsqrt_pos.ne']
        _ = (Real.sqrt n)⁻¹ * (n : ℝ) := by rw [Real.mul_self_sqrt hn_pos.le]
    calc
      (Real.sqrt n)⁻¹ *
          ((∑ k : Fin n, psiB (m n) (g n) (O n ω k)) - (n : ℝ) * ∫ o, psiB (m n) (g n) o ∂P n)
          = ((Real.sqrt n)⁻¹ * (n : ℝ)) *
              ((n : ℝ)⁻¹ * (∑ k : Fin n, psiB (m n) (g n) (O n ω k)) -
                ∫ o, psiB (m n) (g n) o ∂P n) := by
        field_simp [hn_pos.ne']
      _ = Real.sqrt n *
            ((n : ℝ)⁻¹ * (∑ k : Fin n, psiB (m n) (g n) (O n ω k)) -
              ∫ o, psiB (m n) (g n) o ∂P n) := by rw [← hsqrt_eq]

end Lemma1

/-! ### Lemma 2: Weak-IV Oracle Ratio Convergence -/

section Lemma2

/-- **Lemma 2** (lines 532–575, with corrected denominator sign):
under **Condition 1** (`WeakIVCondition`), for row-wise i.i.d. observations
$O_{n,0}, \dots, O_{n,n-1} \sim P_n$ ($n \ge 1$),
$$
\frac{\mathbb{P}_n\psi_{b,\eta_{P_n}}}{\mathbb{P}_n\psi_{a,\eta_{P_n}}} -
\frac{E_{P_n}\psi_{b,\eta_{P_n}}}{E_{P_n}\psi_{a,\eta_{P_n}}}
\xrightarrow{d}
\frac{N_b + c_b}{c_a + N_a} - \frac{c_b}{c_a},
$$
where $(N_a, N_b)$ has law `multivariateGaussian 0 Σ_ab`. -/
theorem tendstoInDistribution_oracle_ratio_sub_weakIV {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : ℕ → Measure (Obs 𝒳)} [∀ n, IsProbabilityMeasure (P n)]
    {m r g : ℕ → Bool → 𝒳 → ℝ} {c_a c_b c : ℝ} {SigmaAb : Matrix (Fin 2) (Fin 2) ℝ}
    (hweak : WeakIVCondition P m r g c_a c_b c SigmaAb)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {O : (n : ℕ) → Ω n → Fin n → Obs 𝒳}
    (hindep : ∀ n : ℕ, 1 ≤ n → iIndepFun (fun k : Fin n ↦ fun ω ↦ O n ω k) (μ n))
    (hident : ∀ n : ℕ, 1 ≤ n → ∀ k : Fin n, IdentDistrib (fun ω ↦ O n ω k) id (μ n) (P n))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)} (hZ : HasLaw Z (multivariateGaussian 0 SigmaAb) P') :
    TendstoInDistribution
      (fun (n : ℕ) (ω : Ω n) ↦
        empiricalMean n (O n ω) (psiB (m n) (g n)) /
          empiricalMean n (O n ω) (psiA (m n) (r n)) -
        (∫ o, psiB (m n) (g n) o ∂P n) / (∫ o, psiA (m n) (r n) o ∂P n))
      atTop
      (fun ω' : Ω' ↦ (Z ω' 1 + c_b) / (c_a + Z ω' 0) - c_b / c_a)
      μ P' := by
  have hweak' := hweak
  rcases hweak with ⟨hc_a, _, _, hSigma_pd, hmeas, hEA, hEB, _, _⟩
  let Vn : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin 2) := fun n ω ↦
    WithLp.toLp 2 ![
      Real.sqrt n * (empiricalMean n (O n ω) (psiA (m n) (r n)) - ∫ o, psiA (m n) (r n) o ∂P n),
      Real.sqrt n * (empiricalMean n (O n ω) (psiB (m n) (g n)) - ∫ o, psiB (m n) (g n) o ∂P n)]
  have hclt : TendstoInDistribution Vn atTop Z μ P' :=
    tendstoInDistribution_sqrt_empDiff_multivariateGaussian hweak' hindep hident hZ
  let Y : (n : ℕ) → Ω n → ℝ := fun n ω ↦
    empiricalMean n (O n ω) (psiB (m n) (g n)) /
      empiricalMean n (O n ω) (psiA (m n) (r n)) -
    (∫ o, psiB (m n) (g n) o ∂P n) / (∫ o, psiA (m n) (r n) o ∂P n)
  let W : Ω' → ℝ := fun ω' ↦ (Z ω' 1 + c_b) / (c_a + Z ω' 0) - c_b / c_a
  have hY_aem : ∀ n, AEMeasurable (Y n) (μ n) := by
    intro n
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
    · have h0 : Y 0 = fun _ ↦
          0 - (∫ o, psiB (m 0) (g 0) o ∂P 0) / (∫ o, psiA (m 0) (r 0) o ∂P 0) := by
        ext ω; simp [Y, empiricalMean_def]
      rw [h0]; exact aemeasurable_const
    · have hmA := measurable_psiA (fun z ↦ (hmeas n hn z).1) (fun z ↦ (hmeas n hn z).2.1)
      have hmB := measurable_psiB (fun z ↦ (hmeas n hn z).1) (fun z ↦ (hmeas n hn z).2.2)
      have hA : AEMeasurable (fun ω ↦ empiricalMean n (O n ω) (psiA (m n) (r n))) (μ n) := by
        simp_rw [empiricalMean_def]
        exact AEMeasurable.const_mul
          (Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦
            hmA.comp_aemeasurable (hident n hn k).aemeasurable_fst) _
      have hB : AEMeasurable (fun ω ↦ empiricalMean n (O n ω) (psiB (m n) (g n))) (μ n) := by
        simp_rw [empiricalMean_def]
        exact AEMeasurable.const_mul
          (Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦
            hmB.comp_aemeasurable (hident n hn k).aemeasurable_fst) _
      exact (hB.div hA).sub_const _
  have hW_aem : AEMeasurable W P' := by
    have hZ0 : AEMeasurable (fun ω' ↦ Z ω' 0) P' :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).measurable.comp_aemeasurable hZ.aemeasurable
    have hZ1 : AEMeasurable (fun ω' ↦ Z ω' 1) P' :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).measurable.comp_aemeasurable hZ.aemeasurable
    exact ((hZ1.add_const c_b).div (hZ0.const_add c_a)).sub_const _
  have hY_eq {n : ℕ} (hn : 1 ≤ n) (ω : Ω n) :
      Y n ω = (Vn n ω 1 + c_b) / (c_a + Vn n ω 0) - c_b / c_a := by
    have hsqrt : Real.sqrt n ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn))
    have hVn0 : c_a + Vn n ω 0 = Real.sqrt n * empiricalMean n (O n ω) (psiA (m n) (r n)) := by
      simp only [Vn, Matrix.cons_val_zero, hEA n hn]
      field_simp [hsqrt]
      ring
    have hVn1 : Vn n ω 1 + c_b = Real.sqrt n * empiricalMean n (O n ω) (psiB (m n) (g n)) := by
      simp only [Vn, Matrix.cons_val_one, Matrix.cons_val_zero, hEB n hn]
      field_simp [hsqrt]
      ring
    have h1 : (Vn n ω 1 + c_b) / (c_a + Vn n ω 0) =
        empiricalMean n (O n ω) (psiB (m n) (g n)) /
          empiricalMean n (O n ω) (psiA (m n) (r n)) := by
      rw [hVn1, hVn0, mul_div_mul_left _ _ hsqrt]
    have h2 : (∫ o, psiB (m n) (g n) o ∂P n) / (∫ o, psiA (m n) (r n) o ∂P n) = c_b / c_a := by
      rw [hEB n hn, hEA n hn, div_div_div_cancel_right₀ hsqrt]
    dsimp only [Y]
    rw [h1, h2]
  refine ⟨hY_aem, hW_aem, tendsto_iff_forall_lipschitz_integral_tendsto.mpr ?_⟩
  rintro F ⟨M, hF_bdd⟩ ⟨L, hF_lip⟩
  have hF_cont : Continuous F := hF_lip.continuous
  by_cases hE : IsEmpty Ω'
  · exact absurd (by rw [← measure_univ (μ := P'),
      Set.eq_empty_of_forall_notMem (s := (Set.univ : Set Ω')) fun ω' _ ↦ hE.false ω',
      measure_empty] : (1 : ℝ≥0∞) = 0) one_ne_zero
  · obtain ⟨ω'₀⟩ := not_isEmpty_iff.mp hE
    let B_F : ℝ := ‖F (W ω'₀)‖ + M + 1
    have hM_nn : 0 ≤ M := dist_nonneg.trans (hF_bdd (W ω'₀) (W ω'₀))
    have hB_F_pos : 0 < B_F := by positivity
    have hF_bound (x : ℝ) : |F x| ≤ B_F := by
      dsimp [B_F]
      linarith [Real.dist_eq (F x) (F (W ω'₀)) ▸ hF_bdd x (W ω'₀),
        abs_sub_abs_le_abs_sub (F x) (F (W ω'₀))]
    have hZ0_clt : TendstoInDistribution (fun n ω ↦ Vn n ω 0) atTop (fun ω' ↦ Z ω' 0) μ P' :=
      hclt.continuous_comp (g := fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have hZ0_law := hasLaw_coord_zero_gaussianReal hSigma_pd hZ
    have hv0_ne : (⟨SigmaAb 0 0, (posDef_entry_zero_pos hSigma_pd).le⟩ : ℝ≥0) ≠ 0 :=
      NNReal.coe_ne_zero.mp (posDef_entry_zero_pos hSigma_pd).ne'
    rw [Metric.tendsto_nhds]; intro ε hε
    let η : ℝ := ε / (6 * B_F)
    have hη_pos : 0 < η := by positivity
    obtain ⟨δ, hδ_pos, hZ0_anti, hVn0_anti⟩ :=
      measureReal_add_abs_lt_lt_of_tendsto hv0_ne hZ0_clt hZ0_law c_a hη_pos
    let G : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦
      (v 1 + c_b) * ((c_a + v 0) / max ((c_a + v 0) ^ 2) (δ ^ 2)) - c_b / c_a
    have hG_cont : Continuous G := by
      have hp0 : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ c_a + v 0) :=
        continuous_const.add (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
      have hp1 : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1 + c_b) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.add continuous_const
      exact (hp1.mul ((clampInv_continuous hδ_pos).comp hp0)).sub continuous_const
    have hG_clt : Tendsto (fun n ↦ ∫ x, F x ∂((μ n).map (G ∘ Vn n))) atTop
        (𝓝 (∫ x, F x ∂(P'.map (G ∘ Z)))) := by
      simpa only [ProbabilityMeasure.coe_mk] using
        (tendsto_iff_forall_lipschitz_integral_tendsto.mp (hclt.continuous_comp hG_cont).tendsto)
          F ⟨M, hF_bdd⟩ ⟨L, hF_lip⟩
    have hW_diff : |∫ x, F x ∂(P'.map W) - ∫ x, F x ∂(P'.map (G ∘ Z))| ≤
        2 * B_F * P'.real {ω' | |c_a + Z ω' 0| ≤ δ} := by
      have hG_aem : AEMeasurable (G ∘ Z) P' := hG_cont.measurable.comp_aemeasurable hZ.aemeasurable
      have hFW_int : Integrable (fun ω' ↦ F (W ω')) P' :=
        Integrable.of_bound (hF_cont.measurable.comp_aemeasurable hW_aem).aestronglyMeasurable
          B_F (ae_of_all _ fun ω' ↦ by simpa only [Real.norm_eq_abs] using hF_bound _)
      have hFG_int : Integrable (fun ω' ↦ F (G (Z ω'))) P' :=
        Integrable.of_bound (hF_cont.measurable.comp_aemeasurable hG_aem).aestronglyMeasurable
          B_F (ae_of_all _ fun ω' ↦ by simpa only [Real.norm_eq_abs] using hF_bound _)
      rw [integral_map hW_aem hF_cont.aestronglyMeasurable,
        integral_map hG_aem hF_cont.aestronglyMeasurable]
      simp only [Function.comp_apply]
      rw [← integral_sub hFW_int hFG_int, ← Real.norm_eq_abs]
      let S : Set Ω' := {ω' | |c_a + Z ω' 0| ≤ δ}
      have hS_meas : NullMeasurableSet S P' :=
        nullMeasurableSet_le
          (continuous_abs.measurable.comp_aemeasurable
            ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).measurable.comp_aemeasurable
              hZ.aemeasurable |>.const_add c_a))
          aemeasurable_const
      have hdiff_int : Integrable (fun ω' ↦ |F (W ω') - F (G (Z ω'))|) P' :=
        (hFW_int.sub hFG_int).norm
      calc
        ‖∫ ω', F (W ω') - F (G (Z ω')) ∂P'‖
            ≤ ∫ ω', |F (W ω') - F (G (Z ω'))| ∂P' :=
          norm_integral_le_integral_norm _
        _ = (∫ ω' in S, |F (W ω') - F (G (Z ω'))| ∂P') +
              ∫ ω' in Sᶜ, |F (W ω') - F (G (Z ω'))| ∂P' :=
          (integral_add_compl₀ hS_meas hdiff_int).symm
        _ ≤ (∫ _ in S, (2 * B_F) ∂P') + ∫ _ in Sᶜ, (0 : ℝ) ∂P' := by
          refine add_le_add
            (setIntegral_mono hdiff_int.integrableOn integrableOn_const fun ω' ↦ by
              linarith [abs_sub (F (W ω')) (F (G (Z ω'))), hF_bound (W ω'), hF_bound (G (Z ω'))])
            (setIntegral_mono_on₀ hdiff_int.integrableOn integrableOn_const hS_meas.compl
              fun ω' hω' ↦ ?_)
          simp only [S, mem_compl_iff, mem_ofPred_eq, not_le] at hω'
          have hGW : G (Z ω') = W ω' := by
            dsimp [G, W]
            rw [clampInv_eq_inv hδ_pos hω'.le]
            ring
          rw [hGW, sub_self, abs_zero]
        _ = 2 * B_F * P'.real S := by
          simp [integral_const, measureReal_restrict_apply]; ring
    filter_upwards [eventually_ge_atTop 1, hVn0_anti,
      (tendsto_iff_norm_sub_tendsto_zero.mp hG_clt).eventually
        (gt_mem_nhds (by positivity : 0 < ε / 3))] with n hn hVn0_lt hG_lt
    have hY_diff : |∫ x, F x ∂((μ n).map (Y n)) - ∫ x, F x ∂((μ n).map (G ∘ Vn n))| ≤
        2 * B_F * (μ n).real {ω | |c_a + Vn n ω 0| ≤ δ} := by
      have hG_aem : AEMeasurable (G ∘ Vn n) (μ n) :=
        hG_cont.measurable.comp_aemeasurable (hclt.forall_aemeasurable n)
      have hFY_int : Integrable (fun ω ↦ F (Y n ω)) (μ n) :=
        Integrable.of_bound (hF_cont.measurable.comp_aemeasurable (hY_aem n)).aestronglyMeasurable
          B_F (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hF_bound _)
      have hFG_int : Integrable (fun ω ↦ F (G (Vn n ω))) (μ n) :=
        Integrable.of_bound (hF_cont.measurable.comp_aemeasurable hG_aem).aestronglyMeasurable
          B_F (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hF_bound _)
      rw [integral_map (hY_aem n) hF_cont.aestronglyMeasurable,
        integral_map hG_aem hF_cont.aestronglyMeasurable]
      simp only [Function.comp_apply]
      rw [← integral_sub hFY_int hFG_int, ← Real.norm_eq_abs]
      let S : Set (Ω n) := {ω | |c_a + Vn n ω 0| ≤ δ}
      have hS_meas : NullMeasurableSet S (μ n) :=
        nullMeasurableSet_le
          (continuous_abs.measurable.comp_aemeasurable
            ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).measurable.comp_aemeasurable
              (hclt.forall_aemeasurable n) |>.const_add c_a))
          aemeasurable_const
      have hdiff_int : Integrable (fun ω ↦ |F (Y n ω) - F (G (Vn n ω))|) (μ n) :=
        (hFY_int.sub hFG_int).norm
      calc
        ‖∫ ω, F (Y n ω) - F (G (Vn n ω)) ∂μ n‖
            ≤ ∫ ω, |F (Y n ω) - F (G (Vn n ω))| ∂μ n :=
          norm_integral_le_integral_norm _
        _ = (∫ ω in S, |F (Y n ω) - F (G (Vn n ω))| ∂μ n) +
              ∫ ω in Sᶜ, |F (Y n ω) - F (G (Vn n ω))| ∂μ n :=
          (integral_add_compl₀ hS_meas hdiff_int).symm
        _ ≤ (∫ _ in S, (2 * B_F) ∂μ n) + ∫ _ in Sᶜ, (0 : ℝ) ∂μ n := by
          refine add_le_add
            (setIntegral_mono hdiff_int.integrableOn integrableOn_const fun ω ↦ by
              linarith [abs_sub (F (Y n ω)) (F (G (Vn n ω))),
                hF_bound (Y n ω), hF_bound (G (Vn n ω))])
            (setIntegral_mono_on₀ hdiff_int.integrableOn integrableOn_const hS_meas.compl
              fun ω hω ↦ ?_)
          simp only [S, mem_compl_iff, mem_ofPred_eq, not_le] at hω
          have hGY : G (Vn n ω) = Y n ω := by
            rw [hY_eq hn ω]
            dsimp [G]
            rw [clampInv_eq_inv hδ_pos hω.le]
            ring
          rw [hGY, sub_self, abs_zero]
        _ = 2 * B_F * (μ n).real S := by
          simp [integral_const, measureReal_restrict_apply]; ring
    simp only [ProbabilityMeasure.coe_mk, Real.dist_eq] at hG_lt ⊢
    rw [Real.norm_eq_abs] at hG_lt
    change |∫ x, F x ∂((μ n).map (Y n)) - ∫ x, F x ∂(P'.map W)| < ε
    have h1 : 2 * B_F * (μ n).real {ω | |c_a + Vn n ω 0| ≤ δ} < ε / 3 := by
      have : 2 * B_F * (μ n).real {ω | |c_a + Vn n ω 0| ≤ δ} < 2 * B_F * η :=
        mul_lt_mul_of_pos_left hVn0_lt (by positivity)
      have h2B : 2 * B_F * η = ε / 3 := by dsimp [η]; field_simp [hB_F_pos.ne']; ring
      linarith
    have h2 : 2 * B_F * P'.real {ω' | |c_a + Z ω' 0| ≤ δ} < ε / 3 := by
      have : 2 * B_F * P'.real {ω' | |c_a + Z ω' 0| ≤ δ} < 2 * B_F * η :=
        mul_lt_mul_of_pos_left hZ0_anti (by positivity)
      have h2B : 2 * B_F * η = ε / 3 := by dsimp [η]; field_simp [hB_F_pos.ne']; ring
      linarith
    have h1' : |∫ x, F x ∂((μ n).map (Y n)) - ∫ x, F x ∂((μ n).map (G ∘ Vn n))| < ε / 3 :=
      hY_diff.trans_lt h1
    have h2' : |∫ x, F x ∂(P'.map W) - ∫ x, F x ∂(P'.map (G ∘ Z))| < ε / 3 :=
      hW_diff.trans_lt h2
    calc
      |∫ x, F x ∂((μ n).map (Y n)) - ∫ x, F x ∂(P'.map W)|
          ≤ |∫ x, F x ∂((μ n).map (Y n)) - ∫ x, F x ∂((μ n).map (G ∘ Vn n))| +
              |∫ x, F x ∂((μ n).map (G ∘ Vn n)) - ∫ x, F x ∂(P'.map (G ∘ Z))| +
              |∫ x, F x ∂(P'.map (G ∘ Z)) - ∫ x, F x ∂(P'.map W)| := by
        linarith [abs_sub_le (∫ x, F x ∂((μ n).map (Y n))) (∫ x, F x ∂((μ n).map (G ∘ Vn n)))
          (∫ x, F x ∂(P'.map W)),
          abs_sub_le (∫ x, F x ∂((μ n).map (G ∘ Vn n))) (∫ x, F x ∂(P'.map (G ∘ Z)))
            (∫ x, F x ∂(P'.map W))]
      _ < ε / 3 + ε / 3 + ε / 3 := by
        rw [abs_sub_comm (∫ x, F x ∂(P'.map (G ∘ Z))) (∫ x, F x ∂(P'.map W))]
        linarith [h1', hG_lt, h2']
      _ = ε := by ring

end Lemma2

/-! ### Theorem 2: Weak-IV Asymptotic Distribution of the DRML Estimator -/

section Theorem2

private theorem exists_eventually_measureReal_norm_ge_lt_vec {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin 2)} {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hXZ : TendstoInDistribution X atTop Z μ P') {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ n in atTop, (μ n).real {ω | R ≤ ‖X n ω‖} < η := by
  have hZ : AEMeasurable Z P' := hXZ.aemeasurable_limit
  let μZ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) := ⟨P'.map Z, inferInstance⟩
  let C : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun M ↦ {x | ((M : ℝ) + 1) ≤ ‖x‖}
  have hC_closed (M : ℕ) : IsClosed (C M) := isClosed_le continuous_const continuous_norm
  have hC_anti : Antitone C := fun a b hab x hx ↦ by
    change ((a : ℝ) + 1) ≤ ‖x‖
    have hbx : ((b : ℝ) + 1) ≤ ‖x‖ := hx
    have hab' : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    linarith
  have hC_inter : (⋂ M : ℕ, C M) = ∅ := by
    ext x; simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall, C,
      mem_ofPred_eq, not_le]
    obtain ⟨M, hM⟩ := exists_nat_gt ‖x‖
    exact ⟨M, by linarith⟩
  have htend : Tendsto (fun M : ℕ ↦ (μZ : Measure (EuclideanSpace ℝ (Fin 2))) (C M))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, hC_inter, measure_empty] using
      tendsto_measure_iInter_atTop (fun M ↦ (hC_closed M).nullMeasurableSet) hC_anti
        ⟨0, measure_ne_top (μZ : Measure (EuclideanSpace ℝ (Fin 2))) _⟩
  have hη2 : (0 : ℝ≥0∞) < ENNReal.ofReal (η / 2) := ENNReal.ofReal_pos.mpr (half_pos hη)
  obtain ⟨M, hM⟩ := (htend.eventually (gt_mem_nhds hη2)).exists
  let R : ℝ := (M : ℝ) + 1
  have hR1 : 1 ≤ R := le_add_of_nonneg_left (Nat.cast_nonneg M)
  have hlimsup :
      (atTop.limsup fun n ↦ ((⟨(μ n).map (X n), inferInstance⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) :
          Measure (EuclideanSpace ℝ (Fin 2))) (C M)) ≤
        (μZ : Measure (EuclideanSpace ℝ (Fin 2))) (C M) :=
    ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hXZ.tendsto (hC_closed M)
  have hlt : (atTop.limsup fun n ↦ ((μ n).map (X n)) (C M)) < ENNReal.ofReal η :=
    hlimsup.trans_lt (hM.trans ((ENNReal.ofReal_lt_ofReal_iff hη).mpr (half_lt_self hη)))
  refine ⟨R, hR1, ?_⟩
  filter_upwards [eventually_lt_of_limsup_lt hlt] with n hn
  have hmap : ((μ n).map (X n)) (C M) = (μ n) {ω | R ≤ ‖X n ω‖} :=
    Measure.map_apply_of_aemeasurable (hXZ.forall_aemeasurable n) (hC_closed M).measurableSet
  rw [hmap] at hn
  exact ENNReal.toReal_lt_of_lt_ofReal hn

/-- **Theorem 2** (Equation (7), lines 278–286 &
579–640, with corrected denominator sign): under **Condition 1** (`WeakIVCondition`) and
**Condition 2** (`WeakIVNuisanceCondition`), for row-wise i.i.d. observations
$O_{n,0}, \dots, O_{n,n-1} \sim P_n$ ($n \ge 1$), the DRML estimator difference
$\widehat{\varphi} - \varphi(P_n)$ converges in distribution as $n \to \infty$ to
$$
\frac{c_a N_b - c_b N_a}{c_a^2 + c_a N_a},
$$
where $(N_a, N_b)$ has law `multivariateGaussian 0 Σ_ab`. -/
theorem tendstoInDistribution_drmlEst_sub_weakIV {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : ℕ → Measure (Obs 𝒳)} [∀ n, IsProbabilityMeasure (P n)]
    {m r g : ℕ → Bool → 𝒳 → ℝ} {c_a c_b c : ℝ} {SigmaAb : Matrix (Fin 2) (Fin 2) ℝ}
    (hweak : WeakIVCondition P m r g c_a c_b c SigmaAb)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {O : (n : ℕ) → Ω n → Fin n → Obs 𝒳}
    {m_hat r_hat g_hat : (n : ℕ) → Ω n → Bool → 𝒳 → ℝ}
    (hnuis : WeakIVNuisanceCondition μ O m r g m_hat r_hat g_hat)
    (hindep : ∀ n : ℕ, 1 ≤ n → iIndepFun (fun k : Fin n ↦ fun ω ↦ O n ω k) (μ n))
    (hident : ∀ n : ℕ, 1 ≤ n → ∀ k : Fin n, IdentDistrib (fun ω ↦ O n ω k) id (μ n) (P n))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)} (hZ : HasLaw Z (multivariateGaussian 0 SigmaAb) P') :
    TendstoInDistribution
      (fun (n : ℕ) (ω : Ω n) ↦
        empiricalMean n (O n ω) (psiB (m_hat n ω) (g_hat n ω)) /
          empiricalMean n (O n ω) (psiA (m_hat n ω) (r_hat n ω)) -
        (∫ o, psiB (m n) (g n) o ∂P n) / (∫ o, psiA (m n) (r n) o ∂P n))
      atTop
      (fun ω' : Ω' ↦ (c_a * Z ω' 1 - c_b * Z ω' 0) / (c_a ^ 2 + c_a * Z ω' 0))
      μ P' := by
  have hweak' := hweak
  rcases hweak with ⟨hc_a, _, _, hSigma_pd, _, hEA, hEB, _, _⟩
  rcases hnuis with ⟨hA_hat_aem, hB_hat_aem, hDeltaA_op, hDeltaB_op⟩
  let Vn : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin 2) := fun n ω ↦
    WithLp.toLp 2 ![
      Real.sqrt n * (empiricalMean n (O n ω) (psiA (m n) (r n)) - ∫ o, psiA (m n) (r n) o ∂P n),
      Real.sqrt n * (empiricalMean n (O n ω) (psiB (m n) (g n)) - ∫ o, psiB (m n) (g n) o ∂P n)]
  have hclt : TendstoInDistribution Vn atTop Z μ P' :=
    tendstoInDistribution_sqrt_empDiff_multivariateGaussian hweak' hindep hident hZ
  let Y_oracle : (n : ℕ) → Ω n → ℝ := fun n ω ↦
    empiricalMean n (O n ω) (psiB (m n) (g n)) /
      empiricalMean n (O n ω) (psiA (m n) (r n)) -
    (∫ o, psiB (m n) (g n) o ∂P n) / (∫ o, psiA (m n) (r n) o ∂P n)
  let Y_drml : (n : ℕ) → Ω n → ℝ := fun n ω ↦
    empiricalMean n (O n ω) (psiB (m_hat n ω) (g_hat n ω)) /
      empiricalMean n (O n ω) (psiA (m_hat n ω) (r_hat n ω)) -
    (∫ o, psiB (m n) (g n) o ∂P n) / (∫ o, psiA (m n) (r n) o ∂P n)
  let W_ratio : Ω' → ℝ := fun ω' ↦ (Z ω' 1 + c_b) / (c_a + Z ω' 0) - c_b / c_a
  let W_final : Ω' → ℝ := fun ω' ↦ (c_a * Z ω' 1 - c_b * Z ω' 0) / (c_a ^ 2 + c_a * Z ω' 0)
  have horacle : TendstoInDistribution Y_oracle atTop W_ratio μ P' :=
    tendstoInDistribution_oracle_ratio_sub_weakIV hweak' hindep hident hZ
  have hZ0_clt : TendstoInDistribution (fun n ω ↦ Vn n ω 0) atTop (fun ω' ↦ Z ω' 0) μ P' :=
    hclt.continuous_comp (g := fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hZ0_law := hasLaw_coord_zero_gaussianReal hSigma_pd hZ
  have hv0_ne : (⟨SigmaAb 0 0, (posDef_entry_zero_pos hSigma_pd).le⟩ : ℝ≥0) ≠ 0 :=
    NNReal.coe_ne_zero.mp (posDef_entry_zero_pos hSigma_pd).ne'
  have hdrml_ratio : TendstoInDistribution Y_drml atTop W_ratio μ P' := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge horacle
      (fun n ↦ ((hB_hat_aem n).div (hA_hat_aem n)).sub_const _) fun ε hε ↦ ?_
    rw [Metric.tendsto_nhds]; intro τ hτ
    obtain ⟨δ, hδ_pos, _, hVn0_anti⟩ :=
      measureReal_add_abs_lt_lt_of_tendsto hv0_ne hZ0_clt hZ0_law c_a (by positivity : 0 < τ / 4)
    obtain ⟨R, hR1, hR_tight⟩ :=
      exists_eventually_measureReal_norm_ge_lt_vec hclt (by positivity : 0 < τ / 4)
    have hR_pos : 0 < R := zero_lt_one.trans_le hR1
    let η_a : ℝ := min (δ / 2) ((ε * δ ^ 2) / (8 * (|c_b| + R + 1)))
    let η_b : ℝ := (ε * δ ^ 2) / (8 * (|c_a| + R + 1))
    have hη_a_pos : 0 < η_a := lt_min (half_pos hδ_pos) (by positivity)
    have hη_b_pos : 0 < η_b := by positivity
    let da : (n : ℕ) → Ω n → ℝ := fun n ω ↦
      Real.sqrt n *
        (empiricalMean n (O n ω) (psiA (m_hat n ω) (r_hat n ω)) -
          empiricalMean n (O n ω) (psiA (m n) (r n)))
    let db : (n : ℕ) → Ω n → ℝ := fun n ω ↦
      Real.sqrt n *
        (empiricalMean n (O n ω) (psiB (m_hat n ω) (g_hat n ω)) -
          empiricalMean n (O n ω) (psiB (m n) (g n)))
    filter_upwards [eventually_ge_atTop 1, hVn0_anti, hR_tight,
      (hDeltaA_op η_a hη_a_pos).eventually (gt_mem_nhds (by positivity : 0 < τ / 4)),
      (hDeltaB_op η_b hη_b_pos).eventually (gt_mem_nhds (by positivity : 0 < τ / 4))]
      with n hn hS1 hS2 hS3 hS4
    have hsqrt : Real.sqrt n ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn))
    have hsub : {ω : Ω n | ε ≤ dist (Y_drml n ω) (Y_oracle n ω)} ⊆
        {ω | |c_a + Vn n ω 0| ≤ δ} ∪
          ({ω | R ≤ ‖Vn n ω‖} ∪ ({ω | η_a ≤ |da n ω|} ∪ {ω | η_b ≤ |db n ω|})) := by
      intro ω hω
      simp only [mem_union, mem_ofPred_eq] at hω ⊢
      by_contra! hgood
      rcases hgood with ⟨hD_gt, hR_lt, hda_lt, hdb_lt⟩
      let D : ℝ := c_a + Vn n ω 0
      let U : ℝ := Vn n ω 1 + c_b
      have hV0_le : |Vn n ω 0| ≤ R := (PiLp.norm_apply_le (Vn n ω) 0).trans hR_lt.le
      have hV1_le : |Vn n ω 1| ≤ R := (PiLp.norm_apply_le (Vn n ω) 1).trans hR_lt.le
      have hD_le : |D| ≤ |c_a| + R := by
        dsimp [D]; linarith [abs_add_le c_a (Vn n ω 0)]
      have hU_le : |U| ≤ |c_b| + R := by
        dsimp [U]; linarith [abs_add_le (Vn n ω 1) c_b]
      have hda_half : |da n ω| ≤ δ / 2 := hda_lt.le.trans (min_le_left _ _)
      have hDda_ge : δ / 2 ≤ |D + da n ω| := by
        have htri : |D| ≤ |D + da n ω| + |da n ω| := by
          simpa using abs_sub_le D (-da n ω) 0
        linarith
      have hD_ne : D ≠ 0 := abs_pos.mp (hδ_pos.trans hD_gt)
      have hDda_ne : D + da n ω ≠ 0 := abs_pos.mp ((half_pos hδ_pos).trans_le hDda_ge)
      have hA_eq : empiricalMean n (O n ω) (psiA (m n) (r n)) = D / Real.sqrt n := by
        dsimp [D, Vn]
        simp only [hEA n hn]
        field_simp [hsqrt]
        ring
      have hB_eq : empiricalMean n (O n ω) (psiB (m n) (g n)) = U / Real.sqrt n := by
        dsimp [U, Vn]
        simp only [hEB n hn]
        field_simp [hsqrt]
        ring
      have hAhat_eq : empiricalMean n (O n ω) (psiA (m_hat n ω) (r_hat n ω)) =
          (D + da n ω) / Real.sqrt n := by
        have hdiff : empiricalMean n (O n ω) (psiA (m_hat n ω) (r_hat n ω)) -
            empiricalMean n (O n ω) (psiA (m n) (r n)) = da n ω / Real.sqrt n := by
          dsimp [da]; field_simp [hsqrt]
        linarith [hA_eq, show (D + da n ω) / Real.sqrt n = D / Real.sqrt n + da n ω / Real.sqrt n by
          ring]
      have hBhat_eq : empiricalMean n (O n ω) (psiB (m_hat n ω) (g_hat n ω)) =
          (U + db n ω) / Real.sqrt n := by
        have hdiff : empiricalMean n (O n ω) (psiB (m_hat n ω) (g_hat n ω)) -
            empiricalMean n (O n ω) (psiB (m n) (g n)) = db n ω / Real.sqrt n := by
          dsimp [db]; field_simp [hsqrt]
        linarith [hB_eq, show (U + db n ω) / Real.sqrt n = U / Real.sqrt n + db n ω / Real.sqrt n by
          ring]
      have hdiff_eq : Y_drml n ω - Y_oracle n ω =
          (D * db n ω - U * da n ω) / ((D + da n ω) * D) := by
        dsimp [Y_drml, Y_oracle]
        rw [hBhat_eq, hAhat_eq, hB_eq, hA_eq, div_div_div_cancel_right₀ hsqrt,
          div_div_div_cancel_right₀ hsqrt]
        have hsub1 : ((U + db n ω) / (D + da n ω) -
            (∫ o, psiB (m n) (g n) o ∂P n) / (∫ o, psiA (m n) (r n) o ∂P n)) -
            (U / D - (∫ o, psiB (m n) (g n) o ∂P n) / (∫ o, psiA (m n) (r n) o ∂P n)) =
            (U + db n ω) / (D + da n ω) - U / D := by ring
        rw [hsub1]
        field_simp [hDda_ne, hD_ne]
        ring
      have hden_ge : δ ^ 2 / 2 ≤ |(D + da n ω) * D| := by
        rw [abs_mul]
        calc
          δ ^ 2 / 2 = (δ / 2) * δ := by ring
          _ ≤ |D + da n ω| * |D| :=
            mul_le_mul hDda_ge hD_gt.le (by positivity) (abs_nonneg _)
      have hnum_lt : |D * db n ω - U * da n ω| < ε * (δ ^ 2 / 2) := by
        have ht1 : |D| * |db n ω| < (|c_a| + R + 1) * η_b := by
          have h1 : |D| < |c_a| + R + 1 := by linarith
          exact mul_lt_mul'' h1 hdb_lt (abs_nonneg _) (abs_nonneg _)
        have ht2 : |U| * |da n ω| < (|c_b| + R + 1) * η_a := by
          have h1 : |U| < |c_b| + R + 1 := by linarith
          exact mul_lt_mul'' h1 hda_lt (abs_nonneg _) (abs_nonneg _)
        have hp1 : (|c_a| + R + 1) * η_b = ε * δ ^ 2 / 8 := by
          dsimp [η_b]; field_simp [(by positivity : |c_a| + R + 1 ≠ 0)]
        have hp2 : (|c_b| + R + 1) * η_a ≤ ε * δ ^ 2 / 8 := by
          have hle : η_a ≤ (ε * δ ^ 2) / (8 * (|c_b| + R + 1)) := min_le_right _ _
          calc
            (|c_b| + R + 1) * η_a ≤ (|c_b| + R + 1) * ((ε * δ ^ 2) / (8 * (|c_b| + R + 1))) :=
              mul_le_mul_of_nonneg_left hle (by positivity)
            _ = ε * δ ^ 2 / 8 := by
              field_simp [(by positivity : |c_b| + R + 1 ≠ 0)]
        have htri : |D * db n ω - U * da n ω| ≤ |D| * |db n ω| + |U| * |da n ω| := by
          simpa [abs_mul] using abs_sub_le (D * db n ω) 0 (U * da n ω)
        have hquarter : ε * δ ^ 2 / 8 + ε * δ ^ 2 / 8 < ε * (δ ^ 2 / 2) := by
          nlinarith [sq_pos_of_pos hδ_pos]
        linarith
      have hdist_lt : dist (Y_drml n ω) (Y_oracle n ω) < ε := by
        rw [Real.dist_eq, hdiff_eq, abs_div, div_lt_iff₀ (by positivity : 0 < |(D + da n ω) * D|)]
        exact hnum_lt.trans_le (mul_le_mul_of_nonneg_left hden_ge hε.le)
      exact not_le_of_gt hdist_lt hω
    simp only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hS3 hS4 ⊢
    have hunion_le : (μ n).real {ω | ε ≤ dist (Y_drml n ω) (Y_oracle n ω)} ≤
        (μ n).real {ω | |c_a + Vn n ω 0| ≤ δ} +
          ((μ n).real {ω | R ≤ ‖Vn n ω‖} +
            ((μ n).real {ω | η_a ≤ |da n ω|} + (μ n).real {ω | η_b ≤ |db n ω|})) :=
      (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
        (add_le_add le_rfl ((measureReal_union_le _ _).trans
          (add_le_add le_rfl (measureReal_union_le _ _)))))
    simp only [Real.dist_eq] at hunion_le
    dsimp only [da, db] at hunion_le
    linarith
  have hW_ae : W_ratio =ᵐ[P'] W_final := by
    have hnull_Z0 : NullSingletonClass (P'.map (fun ω' ↦ Z ω' 0)) :=
      hZ0_law.map_eq.symm ▸ nullSingletonClass_gaussianReal hv0_ne
    have hnull : P' {ω' | c_a + Z ω' 0 = 0} = 0 := by
      have hset : {ω' | c_a + Z ω' 0 = 0} = (fun ω' ↦ Z ω' 0) ⁻¹' {-c_a} := by
        ext ω'; simp [eq_neg_iff_add_eq_zero, add_comm]
      rw [hset, ← Measure.map_apply_of_aemeasurable hZ0_law.aemeasurable
        (measurableSet_singleton _), measure_singleton]
    have hae_ne : ∀ᵐ ω' ∂P', c_a + Z ω' 0 ≠ 0 :=
      ae_iff.mpr (by simpa [Classical.not_not] using hnull)
    filter_upwards [hae_ne] with ω' hne
    dsimp [W_ratio, W_final]
    field_simp [hne, hc_a]
    ring
  exact hdrml_ratio.congr' (fun n ↦ hdrml_ratio.forall_aemeasurable n)
    (Filter.Eventually.of_forall fun _ ↦ EventuallyEq.rfl) hW_ae

/-- Corollary of **Theorem 2** (line 252 &
Equation (7)): when $(m_n, r_n, g_n)$ are true conditional-expectation
nuisances under $P_n$ (`IsTrueNuisance`),
$\varphi(P_n) = E_{P_n}\{\psi_{b,\eta_{P_n}}\} / E_{P_n}\{\psi_{a,\eta_{P_n}}\}$ and
$\widehat{\varphi} - \varphi(P_n) \xrightarrow{d} \frac{c_a N_b - c_b N_a}{c_a^2 + c_a N_a}$. -/
theorem tendstoInDistribution_drmlEst_sub_lateFunctional_weakIV {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : ℕ → Measure (Obs 𝒳)} [∀ n, IsProbabilityMeasure (P n)]
    {m r g : ℕ → Bool → 𝒳 → ℝ} {c_a c_b c : ℝ} {SigmaAb : Matrix (Fin 2) (Fin 2) ℝ}
    (hweak : WeakIVCondition P m r g c_a c_b c SigmaAb)
    (htrue : ∀ n : ℕ, 1 ≤ n → IsTrueNuisance (P n) (m n) (r n) (g n))
    {c_m : ℕ → ℝ} (hc_pos : ∀ n : ℕ, 1 ≤ n → 0 < c_m n)
    (hm_pos : ∀ n : ℕ, 1 ≤ n → ∀ z, ∀ᵐ o ∂P n, c_m n ≤ m n z (covariate o))
    (hY : ∀ n : ℕ, 1 ≤ n → Integrable outcome (P n))
    (hg_int : ∀ n : ℕ, 1 ≤ n → ∀ z, Integrable (fun o : Obs 𝒳 ↦ g n z (covariate o)) (P n))
    (hr_int : ∀ n : ℕ, 1 ≤ n → ∀ z, Integrable (fun o : Obs 𝒳 ↦ r n z (covariate o)) (P n))
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {O : (n : ℕ) → Ω n → Fin n → Obs 𝒳}
    {m_hat r_hat g_hat : (n : ℕ) → Ω n → Bool → 𝒳 → ℝ}
    (hnuis : WeakIVNuisanceCondition μ O m r g m_hat r_hat g_hat)
    (hindep : ∀ n : ℕ, 1 ≤ n → iIndepFun (fun k : Fin n ↦ fun ω ↦ O n ω k) (μ n))
    (hident : ∀ n : ℕ, 1 ≤ n → ∀ k : Fin n, IdentDistrib (fun ω ↦ O n ω k) id (μ n) (P n))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)} (hZ : HasLaw Z (multivariateGaussian 0 SigmaAb) P') :
    TendstoInDistribution
      (fun (n : ℕ) (ω : Ω n) ↦
        empiricalMean n (O n ω) (psiB (m_hat n ω) (g_hat n ω)) /
          empiricalMean n (O n ω) (psiA (m_hat n ω) (r_hat n ω)) -
        lateFunctional (P n) (r n) (g n))
      atTop
      (fun ω' : Ω' ↦ (c_a * Z ω' 1 - c_b * Z ω' 0) / (c_a ^ 2 + c_a * Z ω' 0))
      μ P' := by
  rcases hnuis with ⟨hA_hat_aem, hB_hat_aem, hDeltaA_op, hDeltaB_op⟩
  have hthm := tendstoInDistribution_drmlEst_sub_weakIV hweak
    ⟨hA_hat_aem, hB_hat_aem, hDeltaA_op, hDeltaB_op⟩ hindep hident hZ
  refine hthm.congr' (fun n ↦ ((hB_hat_aem n).div (hA_hat_aem n)).sub_const _) ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  rw [lateFunctional_eq_div_integral_psi (htrue n hn) (hc_pos n hn) (hm_pos n hn)
    (hY n hn) (hg_int n hn) (hr_int n hn)]

end Theorem2

end Papers.arxiv_2506_10449

end
