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

public import PaperLib.Statistics.Asymptotic.HajekConvolution.Efficiency
public import Papers.arxiv_2506_10449.StochasticOrder

import Papers.arxiv_2506_10449.SampleSplitting

/-!
# Fixed-Law Asymptotics and Diameter Optimality of the Score Confidence Set

This module formalizes **Theorem 1** (lines 212–221) and **Corollary 1** (lines 230–237), together
with their complete Appendix proofs (lines 373–498), from Ezequiel Smucler, Ludovico Lanni, and
David Masip, *"A note on the properties of the confidence set for the local average treatment
effect obtained by inverting the score test"* (`arXiv:2506.10449`):

* **Theorem 1**:
  * Eventual positivity `tendsto_measureReal_quadA_pos_and_quadDisc_pos`:
    $P_n\{a_n > 0 \wedge \Delta_n > 0\} \to 1$ as $n \to \infty$, so $C_n = [r_{1,n}, r_{2,n}]$
    with probability tending to one.
  * $O_{P_n}(1/n)$ center and half-width approximations `isBigOProb_quadCenter_sub_drmlEst`
    ($n(-b_n/(2a_n) - \widehat{\varphi}_n) = O_{P_n}(1)$, Equation (10), line 436) and
    `isBigOProb_quadRadius_sub_waldRadius`
    ($n(\sqrt{\Delta_n}/(2a_n) - z\widehat{\sigma}_n/\sqrt{n}) = O_{P_n}(1)$, Equation (12),
    line 467).
  * Full asymptotic interval equivalence `scoreConfSet_asymptotic_wald_equiv`:
    $P_n\{C_n = [\widehat{\varphi}_n - z(\widehat{\sigma}_n/\sqrt{n}) + E_{1,n},\;
    \widehat{\varphi}_n + z(\widehat{\sigma}_n/\sqrt{n}) + E_{2,n}]\} \to 1$ with
    $n E_{1,n} = O_{P_n}(1)$ and $n E_{2,n} = O_{P_n}(1)$.
* **Corollary 1**:
  * Strict asymptotic variance domination `asympVar_lt_of_hajek_inefficient`: via the Hájek–Le
    Cam convolution theorem (`ProbabilityTheory.hajek_covMatrix_lower_bound`), any locally regular
    estimator at $P_0$ with asymptotic variance $s^2_{P_0} \ne \sigma^2_{P_0}$ satisfies
    $\sigma^2_{P_0} < s^2_{P_0}$ and $\sigma_{P_0} < s_{P_0}$.
  * Strict asymptotic diameter dominance `tendsto_measureReal_diam_scoreConfSet_lt_wald`:
    $P_n\{\mathrm{Metric.ediam}(C_n) < \mathrm{Metric.ediam}(I_n)\} \to 1$ as $n \to \infty$
    (with complement $\to 0$).

## Main declarations

* `Papers.arxiv_2506_10449.tendsto_measureReal_quadA_pos_and_quadDisc_pos`.
* `Papers.arxiv_2506_10449.isBigOProb_quadCenter_sub_drmlEst`.
* `Papers.arxiv_2506_10449.isBigOProb_quadRadius_sub_waldRadius`.
* `Papers.arxiv_2506_10449.scoreConfSet_asymptotic_wald_equiv` (**Theorem 1**).
* `Papers.arxiv_2506_10449.asympVar_lt_of_hajek_inefficient`,
  `Papers.arxiv_2506_10449.tendsto_measureReal_diam_scoreConfSet_lt_wald` (**Corollary 1**).

## Source correspondence

* `scoreconfidence.tex` (`arXiv:2506.10449`):
  * Theorem 1 (lines 212–221) and Appendix lines 373–470:
    `tendsto_measureReal_quadA_pos_and_quadDisc_pos` (Equation (8), line 411),
    `isBigOProb_quadCenter_sub_drmlEst` (Equation (10), line 436),
    `isBigOProb_quadRadius_sub_waldRadius` (Equation (12), line 467),
    `scoreConfSet_asymptotic_wald_equiv`.
  * Corollary 1 (lines 230–237) and Appendix lines 473–498:
    `asympVar_lt_of_hajek_inefficient`, `tendsto_measureReal_diam_scoreConfSet_lt_wald`.

## Formalization notes

Two minor intermediate display typos in the Appendix proof of Theorem 1 (`scoreconfidence.tex`)
are corrected in the formal proof while leaving all theorem statements unchanged (see
`Papers/arxiv_2506_10449/README.md`, `## Formalization Notes`):

* Line 410 (Equation (8)): the intermediate display prints
  `E_P\{\psi_{b,\eta_P} + \varphi(P)\psi_{a,\eta_P}\}^2` with a `+` sign, whereas line 407 and
  Equation (11) (line 446) have `- \varphi(P)\psi_{a,\eta_P}` since
  $E_P \psi_{b,\eta_P} - \varphi(P) E_P \psi_{a,\eta_P} = 0$.
* Line 453: the $4 z^4_{1-\alpha/2}$ numerator term is written
  `[\mathbb{P}_n \psi_{a,\widehat{\eta}}\psi_{b,\widehat{\eta}}]^2 - `
  `[\mathbb{P}_n \psi_{a,\widehat{\eta}}]^2[\mathbb{P}_n \psi_{b,\widehat{\eta}}]^2` instead of
  `[\mathbb{P}_n \psi_{a,\widehat{\eta}}\psi_{b,\widehat{\eta}}]^2 - `
  `\mathbb{P}_n[\psi_{a,\widehat{\eta}}]^2 \mathbb{P}_n[\psi_{b,\widehat{\eta}}]^2`
  (cf. lines 398–404); both converge in probability to finite constants and do not affect Equation
  (12) (line 467).
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2506_10449

/-! ### Theorem 1: Asymptotic Equivalence of Score Confidence Set and Wald Interval -/

section TheoremOne

private lemma tendstoInProb_congr {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} {V W : (n : ℕ) → Ω n → ℝ}
    (hV : TendstoInProb P V) (heq : ∀ n ω, V n ω = W n ω) :
    TendstoInProb P W := by
  rw [tendstoInProb_iff] at hV ⊢
  intro ε hε
  refine (hV ε hε).congr fun n ↦ ?_
  have hset : {ω | ε < |V n ω|} = {ω | ε < |W n ω|} := by
    ext ω; simp only [mem_ofPred_eq, heq n ω]
  rw [hset]

private lemma isBigOProb_congr {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} {V W : (n : ℕ) → Ω n → ℝ}
    (hV : IsBigOProb P V) (heq : ∀ n ω, V n ω = W n ω) :
    IsBigOProb P W := by
  rw [isBigOProb_iff] at hV ⊢
  intro ε hε
  obtain ⟨M, hM, N, hN⟩ := hV ε hε
  refine ⟨M, hM, N, fun n hn ↦ ?_⟩
  have hset : {ω | M < |V n ω|} = {ω | M < |W n ω|} := by
    ext ω; simp only [mem_ofPred_eq, heq n ω]
  rw [← hset]; exact hN n hn

private lemma tendstoInProb_add_const_limit {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {V W : (n : ℕ) → Ω n → ℝ} {a b : ℝ}
    (hV : TendstoInProb P (fun n ω ↦ V n ω - a))
    (hW : TendstoInProb P (fun n ω ↦ W n ω - b)) :
    TendstoInProb P (fun n ω ↦ (V n ω + W n ω) - (a + b)) :=
  tendstoInProb_congr (hV.add hW) fun n ω ↦ by ring

private lemma tendstoInProb_sub_const_limit {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {V W : (n : ℕ) → Ω n → ℝ} {a b : ℝ}
    (hV : TendstoInProb P (fun n ω ↦ V n ω - a))
    (hW : TendstoInProb P (fun n ω ↦ W n ω - b)) :
    TendstoInProb P (fun n ω ↦ (V n ω - W n ω) - (a - b)) :=
  tendstoInProb_congr (hV.sub hW) fun n ω ↦ by ring

private lemma tendstoInProb_const_mul_limit {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {V : (n : ℕ) → Ω n → ℝ} (c : ℝ) {a : ℝ}
    (hV : TendstoInProb P (fun n ω ↦ V n ω - a)) :
    TendstoInProb P (fun n ω ↦ c * V n ω - c * a) :=
  tendstoInProb_congr (hV.const_mul c) fun n ω ↦ by ring

private lemma quadDisc_eq_gamma {𝒳 : Type*} (n : ℕ) (O : Fin n → Obs 𝒳)
    (m r g : Bool → 𝒳 → ℝ) (z : ℝ) :
    let A₁ := empiricalMean n O (psiA m r)
    let A₂ := empiricalMean n O (fun o ↦ (psiA m r o) ^ 2)
    let B₁ := empiricalMean n O (psiB m g)
    let B₂ := empiricalMean n O (fun o ↦ (psiB m g o) ^ 2)
    let M := empiricalMean n O (fun o ↦ psiA m r o * psiB m g o)
    quadDisc (quadA n O m r z) (quadB n O m r g z) (quadC n O m g z) =
      4 * z ^ 4 * (M ^ 2 - A₂ * B₂) +
        4 * (n : ℝ) * z ^ 2 * (A₁ ^ 2 * B₂ + B₁ ^ 2 * A₂ - 2 * M * A₁ * B₁) := by
  rw [quadDisc_def, quadA_def, quadB_def, quadC_def]
  ring

private lemma pop_gamma_eq_asympVar_mul_pow_four {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P₀ : Measure (Obs 𝒳)} [IsProbabilityMeasure P₀] {m₀ r₀ g₀ : Bool → 𝒳 → ℝ} {c_m : ℝ}
    (hnuis : IsTrueNuisance P₀ m₀ r₀ g₀) (hc_m : 0 < c_m)
    (hm₀_pos : ∀ z, ∀ᵐ o ∂P₀, c_m ≤ m₀ z (covariate o))
    (hY_int : Integrable outcome P₀)
    (hg_int : ∀ z, Integrable (fun o : Obs 𝒳 ↦ g₀ z (covariate o)) P₀)
    (hr_int : ∀ z, Integrable (fun o : Obs 𝒳 ↦ r₀ z (covariate o)) P₀)
    (hpsiA2_int : Integrable (fun o ↦ (psiA m₀ r₀ o) ^ 2) P₀)
    (hpsiB2_int : Integrable (fun o ↦ (psiB m₀ g₀ o) ^ 2) P₀)
    (hpsiAB_int : Integrable (fun o ↦ psiA m₀ r₀ o * psiB m₀ g₀ o) P₀)
    (hμ_a_ne : ∫ o, psiA m₀ r₀ o ∂P₀ ≠ 0) :
    (∫ o, psiA m₀ r₀ o ∂P₀) ^ 2 * (∫ o, (psiB m₀ g₀ o) ^ 2 ∂P₀) +
      (∫ o, psiB m₀ g₀ o ∂P₀) ^ 2 * (∫ o, (psiA m₀ r₀ o) ^ 2 ∂P₀) -
      2 * (∫ o, psiA m₀ r₀ o ∂P₀) * (∫ o, psiB m₀ g₀ o ∂P₀) *
        (∫ o, psiA m₀ r₀ o * psiB m₀ g₀ o ∂P₀) =
      (∫ o, psiA m₀ r₀ o ∂P₀) ^ 4 * asympVar P₀ m₀ r₀ g₀ := by
  let μa := ∫ o, psiA m₀ r₀ o ∂P₀
  let φ₀ := lateFunctional P₀ r₀ g₀
  have hμb : ∫ o, psiB m₀ g₀ o ∂P₀ = φ₀ * μa := by
    dsimp only [φ₀]
    rw [lateFunctional_eq_div_integral_psi hnuis hc_m hm₀_pos hY_int hg_int hr_int]
    exact (div_mul_cancel₀ _ hμ_a_ne).symm
  have hexp :
      ∫ o, (psiB m₀ g₀ o - φ₀ * psiA m₀ r₀ o) ^ 2 ∂P₀ =
      ∫ o, (psiB m₀ g₀ o) ^ 2 ∂P₀ -
        2 * φ₀ * ∫ o, psiA m₀ r₀ o * psiB m₀ g₀ o ∂P₀ +
        φ₀ ^ 2 * ∫ o, (psiA m₀ r₀ o) ^ 2 ∂P₀ := by
    have hpt : (fun o ↦ (psiB m₀ g₀ o - φ₀ * psiA m₀ r₀ o) ^ 2) =
        fun o ↦ (psiB m₀ g₀ o) ^ 2 - 2 * φ₀ * (psiA m₀ r₀ o * psiB m₀ g₀ o) +
          φ₀ ^ 2 * (psiA m₀ r₀ o) ^ 2 := by
      ext o; ring
    rw [hpt,
      integral_add (f := fun o ↦ (psiB m₀ g₀ o) ^ 2 - 2 * φ₀ * (psiA m₀ r₀ o * psiB m₀ g₀ o))
        (g := fun o ↦ φ₀ ^ 2 * (psiA m₀ r₀ o) ^ 2)
        (hpsiB2_int.sub (hpsiAB_int.const_mul _)) (hpsiA2_int.const_mul _),
      integral_sub (f := fun o ↦ (psiB m₀ g₀ o) ^ 2)
        (g := fun o ↦ 2 * φ₀ * (psiA m₀ r₀ o * psiB m₀ g₀ o))
        hpsiB2_int (hpsiAB_int.const_mul _),
      integral_const_mul (2 * φ₀) (fun o ↦ psiA m₀ r₀ o * psiB m₀ g₀ o),
      integral_const_mul (φ₀ ^ 2) (fun o ↦ (psiA m₀ r₀ o) ^ 2)]
  rw [asympVar_eq_div hnuis hc_m hm₀_pos hr_int]
  change _ = μa ^ 4 * ((∫ o, (psiB m₀ g₀ o - φ₀ * psiA m₀ r₀ o) ^ 2 ∂P₀) / μa ^ 2)
  rw [hexp, hμb]
  field_simp [hμ_a_ne]
  ring

private lemma abstract_gamma_tendstoInProb {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {A₁ A₂ B₁ B₂ M : (n : ℕ) → Ω n → ℝ} {μa μa2 μb μb2 μab : ℝ}
    (hA₁ : TendstoInProb P (fun n ω ↦ A₁ n ω - μa))
    (hA₂ : TendstoInProb P (fun n ω ↦ A₂ n ω - μa2))
    (hB₁ : TendstoInProb P (fun n ω ↦ B₁ n ω - μb))
    (hB₂ : TendstoInProb P (fun n ω ↦ B₂ n ω - μb2))
    (hM : TendstoInProb P (fun n ω ↦ M n ω - μab)) :
    TendstoInProb P (fun n ω ↦
      ((A₁ n ω) ^ 2 * B₂ n ω + (B₁ n ω) ^ 2 * A₂ n ω - 2 * M n ω * A₁ n ω * B₁ n ω) -
        (μa ^ 2 * μb2 + μb ^ 2 * μa2 - 2 * μa * μb * μab)) := by
  have ht1 : TendstoInProb P (fun n ω ↦ (A₁ n ω) ^ 2 * B₂ n ω - μa ^ 2 * μb2) :=
    hA₁.sq_const_limit.mul_const_limit hB₂
  have ht2 : TendstoInProb P (fun n ω ↦ (B₁ n ω) ^ 2 * A₂ n ω - μb ^ 2 * μa2) :=
    hB₁.sq_const_limit.mul_const_limit hA₂
  have ht3 : TendstoInProb P (fun n ω ↦ 2 * M n ω * A₁ n ω * B₁ n ω - 2 * μa * μb * μab) := by
    have hma : TendstoInProb P (fun n ω ↦ (2 * M n ω) * A₁ n ω - (2 * μab) * μa) :=
      (tendstoInProb_const_mul_limit 2 hM).mul_const_limit hA₁
    have hmab := hma.mul_const_limit hB₁
    exact tendstoInProb_congr hmab fun n ω ↦ by ring
  exact tendstoInProb_sub_const_limit (tendstoInProb_add_const_limit ht1 ht2) ht3

private lemma abstract_quadA_div_tendstoInProb {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {A₁ A₂ : (n : ℕ) → Ω n → ℝ} {μa μa2 z : ℝ}
    (hA₁ : TendstoInProb P (fun n ω ↦ A₁ n ω - μa))
    (hA₂ : TendstoInProb P (fun n ω ↦ A₂ n ω - μa2)) :
    TendstoInProb P (fun n ω ↦ (A₁ n ω) ^ 2 - (z ^ 2 / (n : ℝ)) * A₂ n ω - μa ^ 2) := by
  have hrem : TendstoInProb P (fun n ω ↦ (z ^ 2 / (n : ℝ)) * A₂ n ω - 0) := by
    simpa only [sub_zero, div_eq_mul_inv, mul_assoc, mul_left_comm] using
      (hA₂.isBigOProb_of_sub_const μa2).inv_nat_mul_tendstoInProb.const_mul (z ^ 2)
  have hsub := tendstoInProb_sub_const_limit hA₁.sq_const_limit hrem
  exact tendstoInProb_congr hsub fun n ω ↦ by ring

private lemma abstract_quadDisc_div_tendstoInProb {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {A₁ A₂ B₁ B₂ M : (n : ℕ) → Ω n → ℝ} {μa μa2 μb μb2 μab z : ℝ}
    (hA₁ : TendstoInProb P (fun n ω ↦ A₁ n ω - μa))
    (hA₂ : TendstoInProb P (fun n ω ↦ A₂ n ω - μa2))
    (hB₁ : TendstoInProb P (fun n ω ↦ B₁ n ω - μb))
    (hB₂ : TendstoInProb P (fun n ω ↦ B₂ n ω - μb2))
    (hM : TendstoInProb P (fun n ω ↦ M n ω - μab)) :
    TendstoInProb P (fun n ω ↦
      (n : ℝ)⁻¹ * (4 * z ^ 4 * ((M n ω) ^ 2 - A₂ n ω * B₂ n ω)) +
        4 * z ^ 2 *
          ((A₁ n ω) ^ 2 * B₂ n ω + (B₁ n ω) ^ 2 * A₂ n ω - 2 * M n ω * A₁ n ω * B₁ n ω) -
      4 * z ^ 2 * (μa ^ 2 * μb2 + μb ^ 2 * μa2 - 2 * μa * μb * μab)) := by
  have hprod : TendstoInProb P (fun n ω ↦ (M n ω) ^ 2 - A₂ n ω * B₂ n ω - (μab ^ 2 - μa2 * μb2)) :=
    tendstoInProb_sub_const_limit hM.sq_const_limit (hA₂.mul_const_limit hB₂)
  have hrem0 : IsBigOProb P (fun n ω ↦ 4 * z ^ 4 * ((M n ω) ^ 2 - A₂ n ω * B₂ n ω)) :=
    (tendstoInProb_const_mul_limit (4 * z ^ 4) hprod).isBigOProb_of_sub_const
      (4 * z ^ 4 * (μab ^ 2 - μa2 * μb2))
  have hrem : TendstoInProb P (fun n ω ↦
      (n : ℝ)⁻¹ * (4 * z ^ 4 * ((M n ω) ^ 2 - A₂ n ω * B₂ n ω)) - 0) := by
    simpa only [sub_zero] using hrem0.inv_nat_mul_tendstoInProb
  have hmain := tendstoInProb_const_mul_limit (4 * z ^ 2)
    (abstract_gamma_tendstoInProb hA₁ hA₂ hB₁ hB₂ hM)
  have hsum := tendstoInProb_add_const_limit hrem hmain
  exact tendstoInProb_congr hsum fun n ω ↦ by ring

private lemma abstract_quadCenter_ratio_isBigOProb {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {A₁ A₂ B₁ M : (n : ℕ) → Ω n → ℝ} {μa μa2 μb μab z : ℝ}
    (hμ_a_ne : μa ≠ 0)
    (hA₁ : TendstoInProb P (fun n ω ↦ A₁ n ω - μa))
    (hA₂ : TendstoInProb P (fun n ω ↦ A₂ n ω - μa2))
    (hB₁ : TendstoInProb P (fun n ω ↦ B₁ n ω - μb))
    (hM : TendstoInProb P (fun n ω ↦ M n ω - μab)) :
    IsBigOProb P (fun n ω ↦
      (-z ^ 2 * M n ω * A₁ n ω + z ^ 2 * B₁ n ω * A₂ n ω) /
        (((A₁ n ω) ^ 2 - (z ^ 2 / (n : ℝ)) * A₂ n ω) * A₁ n ω)) := by
  have hnum : TendstoInProb P (fun n ω ↦
      (-z ^ 2 * M n ω * A₁ n ω + z ^ 2 * B₁ n ω * A₂ n ω) -
        (-z ^ 2 * μab * μa + z ^ 2 * μb * μa2)) := by
    have ht1 : TendstoInProb P (fun n ω ↦ (-z ^ 2 * M n ω) * A₁ n ω - (-z ^ 2 * μab) * μa) :=
      (tendstoInProb_const_mul_limit (-z ^ 2) hM).mul_const_limit hA₁
    have ht2 : TendstoInProb P (fun n ω ↦ (z ^ 2 * B₁ n ω) * A₂ n ω - (z ^ 2 * μb) * μa2) :=
      (tendstoInProb_const_mul_limit (z ^ 2) hB₁).mul_const_limit hA₂
    exact tendstoInProb_congr (tendstoInProb_add_const_limit ht1 ht2) fun n ω ↦ by ring
  have hden : TendstoInProb P (fun n ω ↦
      (((A₁ n ω) ^ 2 - (z ^ 2 / (n : ℝ)) * A₂ n ω) * A₁ n ω) - μa ^ 3) := by
    have ht := (abstract_quadA_div_tendstoInProb (z := z) hA₁ hA₂).mul_const_limit hA₁
    exact tendstoInProb_congr ht fun n ω ↦ by ring
  have hq : TendstoInProb P (fun n ω ↦
      (-z ^ 2 * M n ω * A₁ n ω + z ^ 2 * B₁ n ω * A₂ n ω) /
        (((A₁ n ω) ^ 2 - (z ^ 2 / (n : ℝ)) * A₂ n ω) * A₁ n ω) -
      (-z ^ 2 * μab * μa + z ^ 2 * μb * μa2) / μa ^ 3) :=
    hnum.div_const_limit (pow_ne_zero 3 hμ_a_ne) hden
  exact hq.isBigOProb_of_sub_const ((-z ^ 2 * μab * μa + z ^ 2 * μb * μa2) / μa ^ 3)

private lemma abstract_quadRadius_den_tendstoInProb {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {A₁ A₂ B₁ B₂ M σ2 : (n : ℕ) → Ω n → ℝ} {μa μa2 μb μb2 μab σ₀_sq z : ℝ}
    (hA₁ : TendstoInProb P (fun n ω ↦ A₁ n ω - μa))
    (hA₂ : TendstoInProb P (fun n ω ↦ A₂ n ω - μa2))
    (hB₁ : TendstoInProb P (fun n ω ↦ B₁ n ω - μb))
    (hB₂ : TendstoInProb P (fun n ω ↦ B₂ n ω - μb2))
    (hM : TendstoInProb P (fun n ω ↦ M n ω - μab))
    (hσ : TendstoInProb P (fun n ω ↦ σ2 n ω - σ₀_sq)) :
    TendstoInProb P (fun n ω ↦
      (((A₁ n ω) ^ 2 * B₂ n ω + (B₁ n ω) ^ 2 * A₂ n ω - 2 * M n ω * A₁ n ω * B₁ n ω) +
        σ2 n ω * (z ^ 4 / (n : ℝ) ^ 2) * (A₂ n ω) ^ 2 -
        (2 / (n : ℝ)) * σ2 n ω * z ^ 2 * (A₁ n ω) ^ 2 * A₂ n ω) -
      (μa ^ 2 * μb2 + μb ^ 2 * μa2 - 2 * μa * μb * μab)) := by
  have hγ := abstract_gamma_tendstoInProb hA₁ hA₂ hB₁ hB₂ hM
  have hprod2 : TendstoInProb P (fun n ω ↦ σ2 n ω * (A₂ n ω) ^ 2 - σ₀_sq * μa2 ^ 2) :=
    hσ.mul_const_limit hA₂.sq_const_limit
  have ht2_1 : TendstoInProb P (fun n ω ↦ (n : ℝ)⁻¹ * (σ2 n ω * (A₂ n ω) ^ 2)) :=
    (hprod2.isBigOProb_of_sub_const (σ₀_sq * μa2 ^ 2)).inv_nat_mul_tendstoInProb
  have ht2_2 : IsBigOProb P (fun n ω ↦ (n : ℝ)⁻¹ * (σ2 n ω * (A₂ n ω) ^ 2)) :=
    (by simpa only [sub_zero] using ht2_1 :
      TendstoInProb P (fun n ω ↦ _ - 0)).isBigOProb_of_sub_const 0
  have ht2 : TendstoInProb P (fun n ω ↦
      σ2 n ω * (z ^ 4 / (n : ℝ) ^ 2) * (A₂ n ω) ^ 2 - 0) :=
    tendstoInProb_congr (ht2_2.inv_nat_mul_tendstoInProb.const_mul (z ^ 4)) fun n ω ↦ by
      field_simp; ring
  have hprod3a : TendstoInProb P (fun n ω ↦
      (2 * z ^ 2 * σ2 n ω) * (A₁ n ω) ^ 2 - (2 * z ^ 2 * σ₀_sq) * μa ^ 2) :=
    (tendstoInProb_const_mul_limit (2 * z ^ 2) hσ).mul_const_limit hA₁.sq_const_limit
  have hprod3 : TendstoInProb P (fun n ω ↦
      (2 * z ^ 2 * σ2 n ω * (A₁ n ω) ^ 2) * A₂ n ω - (2 * z ^ 2 * σ₀_sq * μa ^ 2) * μa2) :=
    hprod3a.mul_const_limit hA₂
  have ht3_0 : TendstoInProb P (fun n ω ↦
      (n : ℝ)⁻¹ * (2 * z ^ 2 * σ2 n ω * (A₁ n ω) ^ 2 * A₂ n ω)) :=
    (hprod3.isBigOProb_of_sub_const
      (2 * z ^ 2 * σ₀_sq * μa ^ 2 * μa2)).inv_nat_mul_tendstoInProb
  have ht3 : TendstoInProb P (fun n ω ↦
      (2 / (n : ℝ)) * σ2 n ω * z ^ 2 * (A₁ n ω) ^ 2 * A₂ n ω - 0) :=
    tendstoInProb_congr ht3_0 fun n ω ↦ by ring
  have hcomb := tendstoInProb_sub_const_limit (tendstoInProb_add_const_limit hγ ht2) ht3
  exact tendstoInProb_congr hcomb fun n ω ↦ by ring

private lemma abstract_quadRadius_ratio_isBigOProb {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {A₁ A₂ B₁ B₂ M σ2 : (n : ℕ) → Ω n → ℝ} {μa μa2 μb μb2 μab σ₀_sq z : ℝ}
    (hz : 0 < z) (hμ_a_ne : μa ≠ 0) (hσ₀_nn : 0 ≤ σ₀_sq) (hσ₀_pos : 0 < σ₀_sq)
    (hγ_pos : 0 < μa ^ 2 * μb2 + μb ^ 2 * μa2 - 2 * μa * μb * μab)
    (hA₁ : TendstoInProb P (fun n ω ↦ A₁ n ω - μa))
    (hA₂ : TendstoInProb P (fun n ω ↦ A₂ n ω - μa2))
    (hB₁ : TendstoInProb P (fun n ω ↦ B₁ n ω - μb))
    (hB₂ : TendstoInProb P (fun n ω ↦ B₂ n ω - μb2))
    (hM : TendstoInProb P (fun n ω ↦ M n ω - μab))
    (hσ : TendstoInProb P (fun n ω ↦ σ2 n ω - σ₀_sq)) :
    IsBigOProb P (fun n ω ↦
      ((z ^ 2 * σ2 n ω) /
        (Real.sqrt ((n : ℝ)⁻¹ * (4 * z ^ 4 * ((M n ω) ^ 2 - A₂ n ω * B₂ n ω)) +
          4 * z ^ 2 * ((A₁ n ω) ^ 2 * B₂ n ω + (B₁ n ω) ^ 2 * A₂ n ω -
            2 * M n ω * A₁ n ω * B₁ n ω)) /
          (2 * ((A₁ n ω) ^ 2 - (z ^ 2 / (n : ℝ)) * A₂ n ω)) +
          z * Real.sqrt (σ2 n ω))) *
      ((z ^ 2 * ((M n ω) ^ 2 - A₂ n ω * B₂ n ω) -
        σ2 n ω * (z ^ 4 / (n : ℝ)) * (A₂ n ω) ^ 2 +
        2 * σ2 n ω * z ^ 2 * (A₁ n ω) ^ 2 * A₂ n ω) /
       (((A₁ n ω) ^ 2 * B₂ n ω + (B₁ n ω) ^ 2 * A₂ n ω - 2 * M n ω * A₁ n ω * B₁ n ω) +
        σ2 n ω * (z ^ 4 / (n : ℝ) ^ 2) * (A₂ n ω) ^ 2 -
        (2 / (n : ℝ)) * σ2 n ω * z ^ 2 * (A₁ n ω) ^ 2 * A₂ n ω))) := by
  let γ_pop := μa ^ 2 * μb2 + μb ^ 2 * μa2 - 2 * μa * μb * μab
  let c_num := z ^ 2 * (μab ^ 2 - μa2 * μb2) + 2 * σ₀_sq * z ^ 2 * μa ^ 2 * μa2
  let c_S := Real.sqrt (4 * z ^ 2 * γ_pop) / (2 * μa ^ 2) + z * Real.sqrt σ₀_sq
  have hnum_conv : TendstoInProb P (fun n ω ↦
      (z ^ 2 * ((M n ω) ^ 2 - A₂ n ω * B₂ n ω) -
        σ2 n ω * (z ^ 4 / (n : ℝ)) * (A₂ n ω) ^ 2 +
        2 * σ2 n ω * z ^ 2 * (A₁ n ω) ^ 2 * A₂ n ω) - c_num) := by
    have ht1 := tendstoInProb_const_mul_limit (z ^ 2)
      (tendstoInProb_sub_const_limit hM.sq_const_limit (hA₂.mul_const_limit hB₂))
    have hprod2 : TendstoInProb P (fun n ω ↦ σ2 n ω * (A₂ n ω) ^ 2 - σ₀_sq * μa2 ^ 2) :=
      hσ.mul_const_limit hA₂.sq_const_limit
    have ht2_0 := (hprod2.isBigOProb_of_sub_const
      (σ₀_sq * μa2 ^ 2)).inv_nat_mul_tendstoInProb.const_mul (z ^ 4)
    have ht2 : TendstoInProb P (fun n ω ↦
        σ2 n ω * (z ^ 4 / (n : ℝ)) * (A₂ n ω) ^ 2 - 0) :=
      tendstoInProb_congr ht2_0 fun n ω ↦ by ring
    have h3a : TendstoInProb P (fun n ω ↦
        (2 * z ^ 2 * σ2 n ω) * (A₁ n ω) ^ 2 - (2 * z ^ 2 * σ₀_sq) * μa ^ 2) :=
      (tendstoInProb_const_mul_limit (2 * z ^ 2) hσ).mul_const_limit hA₁.sq_const_limit
    have ht3 : TendstoInProb P (fun n ω ↦
        2 * σ2 n ω * z ^ 2 * (A₁ n ω) ^ 2 * A₂ n ω - 2 * σ₀_sq * z ^ 2 * μa ^ 2 * μa2) :=
      tendstoInProb_congr (h3a.mul_const_limit hA₂) fun n ω ↦ by ring
    have hcomb := tendstoInProb_add_const_limit (tendstoInProb_sub_const_limit ht1 ht2) ht3
    exact tendstoInProb_congr hcomb fun n ω ↦ by dsimp [c_num]; ring
  have hden_conv : TendstoInProb P (fun n ω ↦
      (((A₁ n ω) ^ 2 * B₂ n ω + (B₁ n ω) ^ 2 * A₂ n ω - 2 * M n ω * A₁ n ω * B₁ n ω) +
        σ2 n ω * (z ^ 4 / (n : ℝ) ^ 2) * (A₂ n ω) ^ 2 -
        (2 / (n : ℝ)) * σ2 n ω * z ^ 2 * (A₁ n ω) ^ 2 * A₂ n ω) - γ_pop) :=
    abstract_quadRadius_den_tendstoInProb hA₁ hA₂ hB₁ hB₂ hM hσ
  have hS_num := (abstract_quadDisc_div_tendstoInProb (z := z) hA₁ hA₂ hB₁ hB₂ hM).sqrt_const_limit
    (by positivity)
  have hS_den := tendstoInProb_const_mul_limit 2 (abstract_quadA_div_tendstoInProb (z := z) hA₁ hA₂)
  have hS_1 := hS_num.div_const_limit (mul_ne_zero two_ne_zero (pow_ne_zero 2 hμ_a_ne)) hS_den
  have hS_2 := tendstoInProb_const_mul_limit z (hσ.sqrt_const_limit hσ₀_nn)
  have hS_conv := tendstoInProb_add_const_limit hS_1 hS_2
  have hc_S_ne : c_S ≠ 0 :=
    (add_pos_of_nonneg_of_pos (div_nonneg (Real.sqrt_nonneg _) (by positivity))
      (mul_pos hz (Real.sqrt_pos.mpr hσ₀_pos))).ne'
  have hleft := (tendstoInProb_const_mul_limit (z ^ 2) hσ).div_const_limit hc_S_ne hS_conv
  have hright := hnum_conv.div_const_limit hγ_pos.ne' hden_conv
  have hprod := hleft.mul_const_limit hright
  exact hprod.isBigOProb_of_sub_const (((z ^ 2 * σ₀_sq) / c_S) * (c_num / γ_pop))

private lemma isBigOProb_congr_of_tendsto_measureReal_compl {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {U V : (n : ℕ) → Ω n → ℝ} (hU : IsBigOProb P U)
    (heq : Tendsto (fun n ↦ (P n).real {ω | V n ω = U n ω}ᶜ) atTop (𝓝 0)) :
    IsBigOProb P V := by
  rw [isBigOProb_iff] at hU ⊢
  intro ε hε
  obtain ⟨M, hM, N₁, hN₁⟩ := hU (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp heq (ε / 2) (half_pos hε)
  refine ⟨M, hM, max N₁ N₂, fun n hn ↦ ?_⟩
  set S := {ω | V n ω = U n ω}
  have hsub : {ω | M < |V n ω|} ⊆ {ω | M < |U n ω|} ∪ Sᶜ := by
    intro ω hω
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff] at hω ⊢
    by_cases h : ω ∈ S
    · exact Or.inl ((show V n ω = U n ω from h) ▸ hω)
    · exact Or.inr h
  have hcomp : (P n).real Sᶜ < ε / 2 := by
    have hd := hN₂ n (le_of_max_le_right hn)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hd
  have hunion := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨measure_ne_top (P n) _, measure_ne_top (P n) Sᶜ⟩)
    (measure_union_le {ω | M < |U n ω|} Sᶜ)
  rw [ENNReal.toReal_add (measure_ne_top (P n) _) (measure_ne_top (P n) Sᶜ)] at hunion
  change (P n).real ({ω | M < |U n ω|} ∪ Sᶜ) ≤
    (P n).real {ω | M < |U n ω|} + (P n).real Sᶜ at hunion
  calc (P n).real {ω | M < |V n ω|}
    _ ≤ (P n).real ({ω | M < |U n ω|} ∪ Sᶜ) := measureReal_mono hsub
    _ ≤ (P n).real {ω | M < |U n ω|} + (P n).real Sᶜ := hunion
    _ < ε / 2 + ε / 2 := add_lt_add (hN₁ n (le_of_max_le_left hn)) hcomp
    _ = ε := add_halves ε

private lemma quadCenter_sub_drmlEst_algebra {n : ℕ} (hn : 1 ≤ n)
    {A₁ A₂ B₁ M z : ℝ} (hA₁ : A₁ ≠ 0)
    (ha : (n : ℝ) * A₁ ^ 2 - z ^ 2 * A₂ ≠ 0) :
    (n : ℝ) * (-(-2 * (n : ℝ) * A₁ * B₁ + 2 * z ^ 2 * M) /
      (2 * ((n : ℝ) * A₁ ^ 2 - z ^ 2 * A₂)) - B₁ / A₁) =
    (-z ^ 2 * M * A₁ + z ^ 2 * B₁ * A₂) /
      ((A₁ ^ 2 - (z ^ 2 / (n : ℝ)) * A₂) * A₁) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  have hden2 : A₁ ^ 2 - (z ^ 2 / (n : ℝ)) * A₂ ≠ 0 := by
    intro h0
    apply ha
    calc (n : ℝ) * A₁ ^ 2 - z ^ 2 * A₂
      _ = (n : ℝ) * (A₁ ^ 2 - (z ^ 2 / (n : ℝ)) * A₂) := by field_simp [hn_pos.ne']
      _ = 0 := by rw [h0, mul_zero]
  field_simp [hn_pos.ne', hA₁, ha, hden2]
  ring

private lemma quadRadius_sub_waldRadius_algebra {n : ℕ} (hn : 1 ≤ n)
    {A₁ A₂ B₁ B₂ M σ2 z : ℝ} (hz : 0 < z) (hA₁ : A₁ ≠ 0) (ha : 0 < (n : ℝ) * A₁ ^ 2 - z ^ 2 * A₂)
    (hΔ : 0 ≤ 4 * z ^ 4 * (M ^ 2 - A₂ * B₂) +
      4 * (n : ℝ) * z ^ 2 * (A₁ ^ 2 * B₂ + B₁ ^ 2 * A₂ - 2 * M * A₁ * B₁))
    (hσ2_pos : 0 < σ2)
    (hσ2_eq : σ2 = (A₁ ^ 2 * B₂ + B₁ ^ 2 * A₂ - 2 * M * A₁ * B₁) / A₁ ^ 4) :
    (n : ℝ) * (Real.sqrt (4 * z ^ 4 * (M ^ 2 - A₂ * B₂) +
        4 * (n : ℝ) * z ^ 2 * (A₁ ^ 2 * B₂ + B₁ ^ 2 * A₂ - 2 * M * A₁ * B₁)) /
      (2 * ((n : ℝ) * A₁ ^ 2 - z ^ 2 * A₂)) - z * (Real.sqrt σ2 / Real.sqrt n)) =
    (Real.sqrt n)⁻¹ *
      (((z ^ 2 * σ2) /
        (Real.sqrt ((n : ℝ)⁻¹ * (4 * z ^ 4 * (M ^ 2 - A₂ * B₂)) +
          4 * z ^ 2 * (A₁ ^ 2 * B₂ + B₁ ^ 2 * A₂ - 2 * M * A₁ * B₁)) /
          (2 * (A₁ ^ 2 - (z ^ 2 / (n : ℝ)) * A₂)) + z * Real.sqrt σ2)) *
      ((z ^ 2 * (M ^ 2 - A₂ * B₂) - σ2 * (z ^ 4 / (n : ℝ)) * A₂ ^ 2 +
        2 * σ2 * z ^ 2 * A₁ ^ 2 * A₂) /
       ((A₁ ^ 2 * B₂ + B₁ ^ 2 * A₂ - 2 * M * A₁ * B₁) +
        σ2 * (z ^ 4 / (n : ℝ) ^ 2) * A₂ ^ 2 -
        (2 / (n : ℝ)) * σ2 * z ^ 2 * A₁ ^ 2 * A₂))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  have hsqrt_n : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqrt_σ : 0 < Real.sqrt σ2 := Real.sqrt_pos.mpr hσ2_pos
  set Δ := 4 * z ^ 4 * (M ^ 2 - A₂ * B₂) +
    4 * (n : ℝ) * z ^ 2 * (A₁ ^ 2 * B₂ + B₁ ^ 2 * A₂ - 2 * M * A₁ * B₁)
  set γ := A₁ ^ 2 * B₂ + B₁ ^ 2 * A₂ - 2 * M * A₁ * B₁
  have hγ_eq : γ = σ2 * A₁ ^ 4 := by
    rw [hσ2_eq]; exact (div_mul_cancel₀ _ (pow_ne_zero 4 hA₁)).symm
  have hΔ_div : Δ / (n : ℝ) =
      (n : ℝ)⁻¹ * (4 * z ^ 4 * (M ^ 2 - A₂ * B₂)) + 4 * z ^ 2 * γ := by
    dsimp [Δ, γ]; field_simp [hn_pos.ne']
  have ha_div : (n : ℝ) * A₁ ^ 2 - z ^ 2 * A₂ = (n : ℝ) * (A₁ ^ 2 - (z ^ 2 / (n : ℝ)) * A₂) := by
    field_simp [hn_pos.ne']
  have ha_div_pos : 0 < A₁ ^ 2 - (z ^ 2 / (n : ℝ)) * A₂ := by
    nlinarith [ha, ha_div]
  have hS_scale :
      Real.sqrt (Δ / (n : ℝ)) / (2 * (A₁ ^ 2 - (z ^ 2 / (n : ℝ)) * A₂)) + z * Real.sqrt σ2 =
      Real.sqrt n * (Real.sqrt Δ / (2 * ((n : ℝ) * A₁ ^ 2 - z ^ 2 * A₂)) +
        z * (Real.sqrt σ2 / Real.sqrt n)) := by
    rw [Real.sqrt_div hΔ]
    have h1 : Real.sqrt Δ / Real.sqrt n / (2 * (A₁ ^ 2 - (z ^ 2 / (n : ℝ)) * A₂)) =
        Real.sqrt n * (Real.sqrt Δ / (2 * ((n : ℝ) * A₁ ^ 2 - z ^ 2 * A₂))) := by
      field_simp [hsqrt_n.ne', hn_pos.ne', ha.ne', ha_div_pos.ne']
      rw [Real.sq_sqrt hn_pos.le]
    rw [h1]
    field_simp [hsqrt_n.ne']
  have hS_pos : 0 < Real.sqrt (Δ / (n : ℝ)) / (2 * (A₁ ^ 2 - (z ^ 2 / (n : ℝ)) * A₂)) +
      z * Real.sqrt σ2 := by
    exact add_pos_of_nonneg_of_pos (div_nonneg (Real.sqrt_nonneg _) (by positivity))
      (mul_pos hz hsqrt_σ)
  rw [← hΔ_div, hS_scale]
  have hdiff_sq :
      (Real.sqrt Δ / (2 * ((n : ℝ) * A₁ ^ 2 - z ^ 2 * A₂))) ^ 2 -
        (z * (Real.sqrt σ2 / Real.sqrt n)) ^ 2 =
      Δ / (4 * ((n : ℝ) * A₁ ^ 2 - z ^ 2 * A₂) ^ 2) - z ^ 2 * σ2 / (n : ℝ) := by
    have hsq1 : (Real.sqrt Δ / (2 * ((n : ℝ) * A₁ ^ 2 - z ^ 2 * A₂))) ^ 2 =
        Δ / (4 * ((n : ℝ) * A₁ ^ 2 - z ^ 2 * A₂) ^ 2) := by
      rw [div_pow, Real.sq_sqrt hΔ]; ring
    have hsq2 : (z * (Real.sqrt σ2 / Real.sqrt n)) ^ 2 = z ^ 2 * σ2 / (n : ℝ) := by
      rw [mul_pow, div_pow, Real.sq_sqrt hσ2_pos.le, Real.sq_sqrt hn_pos.le]; ring
    rw [hsq1, hsq2]
  have hrat_eq :
      (n : ℝ) * ((n : ℝ) / (z ^ 2 * σ2) * (Δ / (4 * ((n : ℝ) * A₁ ^ 2 - z ^ 2 * A₂) ^ 2)) - 1) =
      (z ^ 2 * (M ^ 2 - A₂ * B₂) - σ2 * (z ^ 4 / (n : ℝ)) * A₂ ^ 2 +
        2 * σ2 * z ^ 2 * A₁ ^ 2 * A₂) /
      (γ + σ2 * (z ^ 4 / (n : ℝ) ^ 2) * A₂ ^ 2 - (2 / (n : ℝ)) * σ2 * z ^ 2 * A₁ ^ 2 * A₂) := by
    have hden_eq : σ2 * A₁ ^ 4 + σ2 * (z ^ 4 / (n : ℝ) ^ 2) * A₂ ^ 2 -
        (2 / (n : ℝ)) * σ2 * z ^ 2 * A₁ ^ 2 * A₂ =
      σ2 * ((n : ℝ) * A₁ ^ 2 - z ^ 2 * A₂) ^ 2 / (n : ℝ) ^ 2 := by
      field_simp [hn_pos.ne']; ring
    dsimp [Δ]
    change (n : ℝ) * ((n : ℝ) / (z ^ 2 * σ2) *
      ((4 * z ^ 4 * (M ^ 2 - A₂ * B₂) + 4 * (n : ℝ) * z ^ 2 * γ) /
        (4 * ((n : ℝ) * A₁ ^ 2 - z ^ 2 * A₂) ^ 2)) - 1) = _
    rw [hγ_eq, hden_eq]
    field_simp [hn_pos.ne', hz.ne', hσ2_pos.ne', ha.ne']
    ring
  have hR_sum_pos : 0 < Real.sqrt Δ / (2 * ((n : ℝ) * A₁ ^ 2 - z ^ 2 * A₂)) +
      z * (Real.sqrt σ2 / Real.sqrt n) := by
    exact add_pos_of_nonneg_of_pos (div_nonneg (Real.sqrt_nonneg _) (by positivity))
      (mul_pos hz (div_pos hsqrt_σ hsqrt_n))
  calc (n : ℝ) * (Real.sqrt Δ / (2 * ((n : ℝ) * A₁ ^ 2 - z ^ 2 * A₂)) -
        z * (Real.sqrt σ2 / Real.sqrt n))
    _ = (n : ℝ) * (((Real.sqrt Δ / (2 * ((n : ℝ) * A₁ ^ 2 - z ^ 2 * A₂))) ^ 2 -
          (z * (Real.sqrt σ2 / Real.sqrt n)) ^ 2) /
        (Real.sqrt Δ / (2 * ((n : ℝ) * A₁ ^ 2 - z ^ 2 * A₂)) +
          z * (Real.sqrt σ2 / Real.sqrt n))) := by
      congr 1; field_simp [hR_sum_pos.ne']; ring
    _ = (Real.sqrt n)⁻¹ *
        (((z ^ 2 * σ2) / (Real.sqrt n *
          (Real.sqrt Δ / (2 * ((n : ℝ) * A₁ ^ 2 - z ^ 2 * A₂)) +
            z * (Real.sqrt σ2 / Real.sqrt n)))) *
        ((n : ℝ) * ((n : ℝ) / (z ^ 2 * σ2) *
          (Δ / (4 * ((n : ℝ) * A₁ ^ 2 - z ^ 2 * A₂) ^ 2)) - 1))) := by
      rw [hdiff_sq]
      field_simp [hn_pos.ne', hsqrt_n.ne', hz.ne', hσ2_pos.ne', hR_sum_pos.ne']
      rw [Real.sq_sqrt hn_pos.le]; ring
    _ = (Real.sqrt n)⁻¹ *
        (((z ^ 2 * σ2) / (Real.sqrt n *
          (Real.sqrt Δ / (2 * ((n : ℝ) * A₁ ^ 2 - z ^ 2 * A₂)) +
            z * (Real.sqrt σ2 / Real.sqrt n)))) *
        ((z ^ 2 * (M ^ 2 - A₂ * B₂) - σ2 * (z ^ 4 / (n : ℝ)) * A₂ ^ 2 +
          2 * σ2 * z ^ 2 * A₁ ^ 2 * A₂) /
         (γ + σ2 * (z ^ 4 / (n : ℝ) ^ 2) * A₂ ^ 2 -
          (2 / (n : ℝ)) * σ2 * z ^ 2 * A₁ ^ 2 * A₂))) := by
      rw [hrat_eq]

/-- **Eventual positivity of leading coefficient and discriminant**
(Theorem 1 proof, lines 384–413 and Equation (8), line 411):
when $E_{P_0}\psi_{a,\eta_0} \ne 0$, $\sigma^2_{P_0} > 0$, $z > 0$, and the five empirical
moments of $\psi_{a,\widehat{\eta}}$ and $\psi_{b,\widehat{\eta}}$ converge in probability to
their population counterparts under $P_0$, we have
$P_n\{a_n > 0 \wedge \Delta_n > 0\}^c \to 0$ and $P_n\{a_n > 0 \wedge \Delta_n > 0\} \to 1$ as
$n \to \infty$. -/
theorem tendsto_measureReal_quadA_pos_and_quadDisc_pos
    {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P₀ : Measure (Obs 𝒳)} [IsProbabilityMeasure P₀]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {O : (n : ℕ) → Ω n → Fin n → Obs 𝒳}
    {mHat rHat gHat : (n : ℕ) → Ω n → Bool → 𝒳 → ℝ}
    {m₀ r₀ g₀ : Bool → 𝒳 → ℝ} {c_m z : ℝ}
    (hnuis : IsTrueNuisance P₀ m₀ r₀ g₀) (hc_m : 0 < c_m)
    (hm₀_pos : ∀ z, ∀ᵐ o ∂P₀, c_m ≤ m₀ z (covariate o))
    (hY_int : Integrable outcome P₀)
    (hg_int : ∀ z, Integrable (fun o : Obs 𝒳 ↦ g₀ z (covariate o)) P₀)
    (hr_int : ∀ z, Integrable (fun o : Obs 𝒳 ↦ r₀ z (covariate o)) P₀)
    (hpsiA2_int : Integrable (fun o ↦ (psiA m₀ r₀ o) ^ 2) P₀)
    (hpsiB2_int : Integrable (fun o ↦ (psiB m₀ g₀ o) ^ 2) P₀)
    (hpsiAB_int : Integrable (fun o ↦ psiA m₀ r₀ o * psiB m₀ g₀ o) P₀)
    (hμ_a_ne : ∫ o, psiA m₀ r₀ o ∂P₀ ≠ 0)
    (hσ₀_pos : 0 < asympVar P₀ m₀ r₀ g₀)
    (hz : 0 < z)
    (hA_conv : TendstoInProb P (fun n ω ↦
      empiricalMean n (O n ω) (psiA (mHat n ω) (rHat n ω)) - ∫ o, psiA m₀ r₀ o ∂P₀))
    (hA2_conv : TendstoInProb P (fun n ω ↦
      empiricalMean n (O n ω) (fun o ↦ (psiA (mHat n ω) (rHat n ω) o) ^ 2) -
        ∫ o, (psiA m₀ r₀ o) ^ 2 ∂P₀))
    (hB_conv : TendstoInProb P (fun n ω ↦
      empiricalMean n (O n ω) (psiB (mHat n ω) (gHat n ω)) - ∫ o, psiB m₀ g₀ o ∂P₀))
    (hB2_conv : TendstoInProb P (fun n ω ↦
      empiricalMean n (O n ω) (fun o ↦ (psiB (mHat n ω) (gHat n ω) o) ^ 2) -
        ∫ o, (psiB m₀ g₀ o) ^ 2 ∂P₀))
    (hAB_conv : TendstoInProb P (fun n ω ↦
      empiricalMean n (O n ω)
          (fun o ↦ psiA (mHat n ω) (rHat n ω) o * psiB (mHat n ω) (gHat n ω) o) -
        ∫ o, psiA m₀ r₀ o * psiB m₀ g₀ o ∂P₀)) :
    Tendsto (fun n ↦ (P n).real {ω |
      0 < quadA n (O n ω) (mHat n ω) (rHat n ω) z ∧
      0 < quadDisc
        (quadA n (O n ω) (mHat n ω) (rHat n ω) z)
        (quadB n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω) z)
        (quadC n (O n ω) (mHat n ω) (gHat n ω) z)}ᶜ) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ (P n).real {ω |
      0 < quadA n (O n ω) (mHat n ω) (rHat n ω) z ∧
      0 < quadDisc
        (quadA n (O n ω) (mHat n ω) (rHat n ω) z)
        (quadB n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω) z)
        (quadC n (O n ω) (mHat n ω) (gHat n ω) z)}) atTop (𝓝 1) := by
  let μa := ∫ o, psiA m₀ r₀ o ∂P₀
  let μa2 := ∫ o, (psiA m₀ r₀ o) ^ 2 ∂P₀
  let μb := ∫ o, psiB m₀ g₀ o ∂P₀
  let μb2 := ∫ o, (psiB m₀ g₀ o) ^ 2 ∂P₀
  let μab := ∫ o, psiA m₀ r₀ o * psiB m₀ g₀ o ∂P₀
  have ha_div_conv := abstract_quadA_div_tendstoInProb (z := z) hA_conv hA2_conv
  have hΔ_div_conv := abstract_quadDisc_div_tendstoInProb (z := z)
    hA_conv hA2_conv hB_conv hB2_conv hAB_conv
  have ha_pos : Tendsto (fun n ↦ (P n).real {ω |
      0 < quadA n (O n ω) (mHat n ω) (rHat n ω) z}ᶜ) atTop (𝓝 0) := by
    obtain ⟨hgt, _⟩ := tendsto_measureReal_gt_of_pos _ (sq_pos_of_ne_zero hμ_a_ne) ha_div_conv
    refine hgt.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
    congr 2; ext ω; simp only [mem_ofPred_eq]
    rw [quadA_def]
    constructor
    · intro h
      have hmul : 0 < (n : ℝ) * ((empiricalMean n (O n ω) (psiA (mHat n ω) (rHat n ω))) ^ 2 -
          (z ^ 2 / (n : ℝ)) *
            empiricalMean n (O n ω) (fun o ↦ (psiA (mHat n ω) (rHat n ω) o) ^ 2)) :=
        mul_pos hn_pos h
      have heq : (n : ℝ) * ((empiricalMean n (O n ω) (psiA (mHat n ω) (rHat n ω))) ^ 2 -
          (z ^ 2 / (n : ℝ)) *
            empiricalMean n (O n ω) (fun o ↦ (psiA (mHat n ω) (rHat n ω) o) ^ 2)) =
          (n : ℝ) * (empiricalMean n (O n ω) (psiA (mHat n ω) (rHat n ω))) ^ 2 -
            z ^ 2 * empiricalMean n (O n ω) (fun o ↦ (psiA (mHat n ω) (rHat n ω) o) ^ 2) := by
        field_simp [hn_pos.ne']
      linarith
    · intro h
      have hdiv : 0 < ((n : ℝ) * (empiricalMean n (O n ω) (psiA (mHat n ω) (rHat n ω))) ^ 2 -
          z ^ 2 * empiricalMean n (O n ω) (fun o ↦ (psiA (mHat n ω) (rHat n ω) o) ^ 2)) /
          (n : ℝ) := div_pos h hn_pos
      have heq : ((n : ℝ) * (empiricalMean n (O n ω) (psiA (mHat n ω) (rHat n ω))) ^ 2 -
          z ^ 2 * empiricalMean n (O n ω) (fun o ↦ (psiA (mHat n ω) (rHat n ω) o) ^ 2)) /
          (n : ℝ) =
          (empiricalMean n (O n ω) (psiA (mHat n ω) (rHat n ω))) ^ 2 -
            (z ^ 2 / (n : ℝ)) *
              empiricalMean n (O n ω) (fun o ↦ (psiA (mHat n ω) (rHat n ω) o) ^ 2) := by
        field_simp [hn_pos.ne']
      linarith
  have hμ4 : 0 < μa ^ 4 := by
    have h2 := sq_pos_of_ne_zero hμ_a_ne
    calc 0 < (μa ^ 2) ^ 2 := sq_pos_of_ne_zero h2.ne'
      _ = μa ^ 4 := by ring
  have hlim_Δ : 0 < 4 * z ^ 2 * (μa ^ 2 * μb2 + μb ^ 2 * μa2 - 2 * μa * μb * μab) := by
    rw [pop_gamma_eq_asympVar_mul_pow_four hnuis hc_m hm₀_pos hY_int hg_int hr_int
      hpsiA2_int hpsiB2_int hpsiAB_int hμ_a_ne]
    exact mul_pos (by positivity) (mul_pos hμ4 hσ₀_pos)
  have hΔ_pos : Tendsto (fun n ↦ (P n).real {ω |
      0 < quadDisc
        (quadA n (O n ω) (mHat n ω) (rHat n ω) z)
        (quadB n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω) z)
        (quadC n (O n ω) (mHat n ω) (gHat n ω) z)}ᶜ) atTop (𝓝 0) := by
    obtain ⟨hgt, _⟩ := tendsto_measureReal_gt_of_pos _ hlim_Δ hΔ_div_conv
    refine hgt.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
    congr 2; ext ω; simp only [mem_ofPred_eq]
    rw [quadDisc_eq_gamma]
    constructor
    · intro h
      have hmul := mul_pos hn_pos h
      have heq : (n : ℝ) * ((n : ℝ)⁻¹ * (4 * z ^ 4 *
          ((empiricalMean n (O n ω) (fun o ↦ psiA (mHat n ω) (rHat n ω) o *
            psiB (mHat n ω) (gHat n ω) o)) ^ 2 -
          empiricalMean n (O n ω) (fun o ↦ (psiA (mHat n ω) (rHat n ω) o) ^ 2) *
            empiricalMean n (O n ω) (fun o ↦ (psiB (mHat n ω) (gHat n ω) o) ^ 2))) +
        4 * z ^ 2 * ((empiricalMean n (O n ω) (psiA (mHat n ω) (rHat n ω))) ^ 2 *
          empiricalMean n (O n ω) (fun o ↦ (psiB (mHat n ω) (gHat n ω) o) ^ 2) +
          (empiricalMean n (O n ω) (psiB (mHat n ω) (gHat n ω))) ^ 2 *
            empiricalMean n (O n ω) (fun o ↦ (psiA (mHat n ω) (rHat n ω) o) ^ 2) -
          2 * empiricalMean n (O n ω) (fun o ↦ psiA (mHat n ω) (rHat n ω) o *
            psiB (mHat n ω) (gHat n ω) o) *
            empiricalMean n (O n ω) (psiA (mHat n ω) (rHat n ω)) *
            empiricalMean n (O n ω) (psiB (mHat n ω) (gHat n ω)))) =
          4 * z ^ 4 * ((empiricalMean n (O n ω) (fun o ↦ psiA (mHat n ω) (rHat n ω) o *
            psiB (mHat n ω) (gHat n ω) o)) ^ 2 -
          empiricalMean n (O n ω) (fun o ↦ (psiA (mHat n ω) (rHat n ω) o) ^ 2) *
            empiricalMean n (O n ω) (fun o ↦ (psiB (mHat n ω) (gHat n ω) o) ^ 2)) +
          4 * (n : ℝ) * z ^ 2 * ((empiricalMean n (O n ω) (psiA (mHat n ω) (rHat n ω))) ^ 2 *
            empiricalMean n (O n ω) (fun o ↦ (psiB (mHat n ω) (gHat n ω) o) ^ 2) +
            (empiricalMean n (O n ω) (psiB (mHat n ω) (gHat n ω))) ^ 2 *
              empiricalMean n (O n ω) (fun o ↦ (psiA (mHat n ω) (rHat n ω) o) ^ 2) -
            2 * empiricalMean n (O n ω) (fun o ↦ psiA (mHat n ω) (rHat n ω) o *
              psiB (mHat n ω) (gHat n ω) o) *
              empiricalMean n (O n ω) (psiA (mHat n ω) (rHat n ω)) *
              empiricalMean n (O n ω) (psiB (mHat n ω) (gHat n ω))) := by
        field_simp [hn_pos.ne']
      linarith
    · intro h
      have hdiv := div_pos h hn_pos
      have heq : (4 * z ^ 4 * ((empiricalMean n (O n ω) (fun o ↦ psiA (mHat n ω) (rHat n ω) o *
            psiB (mHat n ω) (gHat n ω) o)) ^ 2 -
          empiricalMean n (O n ω) (fun o ↦ (psiA (mHat n ω) (rHat n ω) o) ^ 2) *
            empiricalMean n (O n ω) (fun o ↦ (psiB (mHat n ω) (gHat n ω) o) ^ 2)) +
          4 * (n : ℝ) * z ^ 2 * ((empiricalMean n (O n ω) (psiA (mHat n ω) (rHat n ω))) ^ 2 *
            empiricalMean n (O n ω) (fun o ↦ (psiB (mHat n ω) (gHat n ω) o) ^ 2) +
            (empiricalMean n (O n ω) (psiB (mHat n ω) (gHat n ω))) ^ 2 *
              empiricalMean n (O n ω) (fun o ↦ (psiA (mHat n ω) (rHat n ω) o) ^ 2) -
            2 * empiricalMean n (O n ω) (fun o ↦ psiA (mHat n ω) (rHat n ω) o *
              psiB (mHat n ω) (gHat n ω) o) *
              empiricalMean n (O n ω) (psiA (mHat n ω) (rHat n ω)) *
              empiricalMean n (O n ω) (psiB (mHat n ω) (gHat n ω)))) / (n : ℝ) =
          (n : ℝ)⁻¹ * (4 * z ^ 4 *
          ((empiricalMean n (O n ω) (fun o ↦ psiA (mHat n ω) (rHat n ω) o *
            psiB (mHat n ω) (gHat n ω) o)) ^ 2 -
          empiricalMean n (O n ω) (fun o ↦ (psiA (mHat n ω) (rHat n ω) o) ^ 2) *
            empiricalMean n (O n ω) (fun o ↦ (psiB (mHat n ω) (gHat n ω) o) ^ 2))) +
        4 * z ^ 2 * ((empiricalMean n (O n ω) (psiA (mHat n ω) (rHat n ω))) ^ 2 *
          empiricalMean n (O n ω) (fun o ↦ (psiB (mHat n ω) (gHat n ω) o) ^ 2) +
          (empiricalMean n (O n ω) (psiB (mHat n ω) (gHat n ω))) ^ 2 *
            empiricalMean n (O n ω) (fun o ↦ (psiA (mHat n ω) (rHat n ω) o) ^ 2) -
          2 * empiricalMean n (O n ω) (fun o ↦ psiA (mHat n ω) (rHat n ω) o *
            psiB (mHat n ω) (gHat n ω) o) *
            empiricalMean n (O n ω) (psiA (mHat n ω) (rHat n ω)) *
            empiricalMean n (O n ω) (psiB (mHat n ω) (gHat n ω))) := by
        field_simp [hn_pos.ne']
      linarith
  exact tendsto_measureReal_and_eq_one _ _ ha_pos hΔ_pos

/-- **$O_{P_n}(1/n)$ quadratic center approximation**
(Theorem 1 proof, Equation (10), lines 418–437):
$n(-b_n / (2 a_n) - \widehat{\varphi}_n) = O_{P_n}(1)$. -/
theorem isBigOProb_quadCenter_sub_drmlEst
    {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P₀ : Measure (Obs 𝒳)} [IsProbabilityMeasure P₀]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {O : (n : ℕ) → Ω n → Fin n → Obs 𝒳}
    {mHat rHat gHat : (n : ℕ) → Ω n → Bool → 𝒳 → ℝ}
    {m₀ r₀ g₀ : Bool → 𝒳 → ℝ} {c_m z : ℝ}
    (hnuis : IsTrueNuisance P₀ m₀ r₀ g₀) (hc_m : 0 < c_m)
    (hm₀_pos : ∀ z, ∀ᵐ o ∂P₀, c_m ≤ m₀ z (covariate o))
    (hY_int : Integrable outcome P₀)
    (hg_int : ∀ z, Integrable (fun o : Obs 𝒳 ↦ g₀ z (covariate o)) P₀)
    (hr_int : ∀ z, Integrable (fun o : Obs 𝒳 ↦ r₀ z (covariate o)) P₀)
    (hpsiA2_int : Integrable (fun o ↦ (psiA m₀ r₀ o) ^ 2) P₀)
    (hpsiB2_int : Integrable (fun o ↦ (psiB m₀ g₀ o) ^ 2) P₀)
    (hpsiAB_int : Integrable (fun o ↦ psiA m₀ r₀ o * psiB m₀ g₀ o) P₀)
    (hμ_a_ne : ∫ o, psiA m₀ r₀ o ∂P₀ ≠ 0)
    (hσ₀_pos : 0 < asympVar P₀ m₀ r₀ g₀)
    (hz : 0 < z)
    (hA_conv : TendstoInProb P (fun n ω ↦
      empiricalMean n (O n ω) (psiA (mHat n ω) (rHat n ω)) - ∫ o, psiA m₀ r₀ o ∂P₀))
    (hA2_conv : TendstoInProb P (fun n ω ↦
      empiricalMean n (O n ω) (fun o ↦ (psiA (mHat n ω) (rHat n ω) o) ^ 2) -
        ∫ o, (psiA m₀ r₀ o) ^ 2 ∂P₀))
    (hB_conv : TendstoInProb P (fun n ω ↦
      empiricalMean n (O n ω) (psiB (mHat n ω) (gHat n ω)) - ∫ o, psiB m₀ g₀ o ∂P₀))
    (hB2_conv : TendstoInProb P (fun n ω ↦
      empiricalMean n (O n ω) (fun o ↦ (psiB (mHat n ω) (gHat n ω) o) ^ 2) -
        ∫ o, (psiB m₀ g₀ o) ^ 2 ∂P₀))
    (hAB_conv : TendstoInProb P (fun n ω ↦
      empiricalMean n (O n ω)
          (fun o ↦ psiA (mHat n ω) (rHat n ω) o * psiB (mHat n ω) (gHat n ω) o) -
        ∫ o, psiA m₀ r₀ o * psiB m₀ g₀ o ∂P₀)) :
    IsBigOProb P (fun n ω ↦
      (n : ℝ) * (-quadB n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω) z /
        (2 * quadA n (O n ω) (mHat n ω) (rHat n ω) z) -
        drmlEst n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω))) := by
  have hrat := abstract_quadCenter_ratio_isBigOProb (z := z) hμ_a_ne
    hA_conv hA2_conv hB_conv hAB_conv
  obtain ⟨hpos_aΔ, _⟩ := tendsto_measureReal_quadA_pos_and_quadDisc_pos hnuis hc_m hm₀_pos hY_int
    hg_int hr_int hpsiA2_int hpsiB2_int hpsiAB_int hμ_a_ne hσ₀_pos hz
    hA_conv hA2_conv hB_conv hB2_conv hAB_conv
  obtain ⟨hA_sq_pos, _⟩ := tendsto_measureReal_gt_of_pos _ (sq_pos_of_ne_zero hμ_a_ne)
    hA_conv.sq_const_limit
  obtain ⟨hgood_compl, _⟩ := tendsto_measureReal_and_eq_one _ _ hpos_aΔ hA_sq_pos
  refine isBigOProb_congr_of_tendsto_measureReal_compl hrat ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgood_compl
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine measureReal_mono (Set.compl_subset_compl.mpr fun ω ⟨⟨ha_pos, _⟩, hA2_pos⟩ ↦ ?_)
  simp only [mem_ofPred_eq] at hA2_pos ⊢
  rw [quadA_def, quadB_def, drmlEst_def]
  rw [quadA_def] at ha_pos
  have hA1_ne : empiricalMean n (O n ω) (psiA (mHat n ω) (rHat n ω)) ≠ 0 := by
    intro h0; rw [h0, sq, mul_zero] at hA2_pos; linarith
  exact quadCenter_sub_drmlEst_algebra hn hA1_ne ha_pos.ne'

/-- **$O_{P_n}(1/n)$ quadratic half-width approximation**
(Theorem 1 proof, Equation (12), lines 439–468):
$n(\sqrt{\Delta_n} / (2 a_n) - z\widehat{\sigma}_n / \sqrt{n}) = O_{P_n}(1)$. -/
theorem isBigOProb_quadRadius_sub_waldRadius
    {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P₀ : Measure (Obs 𝒳)} [IsProbabilityMeasure P₀]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {O : (n : ℕ) → Ω n → Fin n → Obs 𝒳}
    {mHat rHat gHat : (n : ℕ) → Ω n → Bool → 𝒳 → ℝ}
    {m₀ r₀ g₀ : Bool → 𝒳 → ℝ} {c_m z : ℝ}
    (hnuis : IsTrueNuisance P₀ m₀ r₀ g₀) (hc_m : 0 < c_m)
    (hm₀_pos : ∀ z, ∀ᵐ o ∂P₀, c_m ≤ m₀ z (covariate o))
    (hY_int : Integrable outcome P₀)
    (hg_int : ∀ z, Integrable (fun o : Obs 𝒳 ↦ g₀ z (covariate o)) P₀)
    (hr_int : ∀ z, Integrable (fun o : Obs 𝒳 ↦ r₀ z (covariate o)) P₀)
    (hpsiA2_int : Integrable (fun o ↦ (psiA m₀ r₀ o) ^ 2) P₀)
    (hpsiB2_int : Integrable (fun o ↦ (psiB m₀ g₀ o) ^ 2) P₀)
    (hpsiAB_int : Integrable (fun o ↦ psiA m₀ r₀ o * psiB m₀ g₀ o) P₀)
    (hμ_a_ne : ∫ o, psiA m₀ r₀ o ∂P₀ ≠ 0)
    (hσ₀_pos : 0 < asympVar P₀ m₀ r₀ g₀)
    (hz : 0 < z)
    (hA_conv : TendstoInProb P (fun n ω ↦
      empiricalMean n (O n ω) (psiA (mHat n ω) (rHat n ω)) - ∫ o, psiA m₀ r₀ o ∂P₀))
    (hA2_conv : TendstoInProb P (fun n ω ↦
      empiricalMean n (O n ω) (fun o ↦ (psiA (mHat n ω) (rHat n ω) o) ^ 2) -
        ∫ o, (psiA m₀ r₀ o) ^ 2 ∂P₀))
    (hB_conv : TendstoInProb P (fun n ω ↦
      empiricalMean n (O n ω) (psiB (mHat n ω) (gHat n ω)) - ∫ o, psiB m₀ g₀ o ∂P₀))
    (hB2_conv : TendstoInProb P (fun n ω ↦
      empiricalMean n (O n ω) (fun o ↦ (psiB (mHat n ω) (gHat n ω) o) ^ 2) -
        ∫ o, (psiB m₀ g₀ o) ^ 2 ∂P₀))
    (hAB_conv : TendstoInProb P (fun n ω ↦
      empiricalMean n (O n ω)
          (fun o ↦ psiA (mHat n ω) (rHat n ω) o * psiB (mHat n ω) (gHat n ω) o) -
        ∫ o, psiA m₀ r₀ o * psiB m₀ g₀ o ∂P₀)) :
    IsBigOProb P (fun n ω ↦
      (n : ℝ) * (Real.sqrt (quadDisc
          (quadA n (O n ω) (mHat n ω) (rHat n ω) z)
          (quadB n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω) z)
          (quadC n (O n ω) (mHat n ω) (gHat n ω) z)) /
        (2 * quadA n (O n ω) (mHat n ω) (rHat n ω) z) -
        z * (Real.sqrt (drmlVarEst n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω)) /
          Real.sqrt n))) := by
  let μa := ∫ o, psiA m₀ r₀ o ∂P₀
  let μa2 := ∫ o, (psiA m₀ r₀ o) ^ 2 ∂P₀
  let μb := ∫ o, psiB m₀ g₀ o ∂P₀
  let μb2 := ∫ o, (psiB m₀ g₀ o) ^ 2 ∂P₀
  let μab := ∫ o, psiA m₀ r₀ o * psiB m₀ g₀ o ∂P₀
  have hμ4 : 0 < μa ^ 4 := by
    have h2 := sq_pos_of_ne_zero hμ_a_ne
    calc 0 < (μa ^ 2) ^ 2 := sq_pos_of_ne_zero h2.ne'
      _ = μa ^ 4 := by ring
  have hγ_pos : 0 < μa ^ 2 * μb2 + μb ^ 2 * μa2 - 2 * μa * μb * μab := by
    rw [pop_gamma_eq_asympVar_mul_pow_four hnuis hc_m hm₀_pos hY_int hg_int hr_int
      hpsiA2_int hpsiB2_int hpsiAB_int hμ_a_ne]
    exact mul_pos hμ4 hσ₀_pos
  have hσ_conv := drmlVarEst_tendstoInProb hnuis hc_m hm₀_pos hY_int hg_int hr_int
    hpsiA2_int hpsiB2_int hpsiAB_int hμ_a_ne hA_conv hA2_conv hB_conv hB2_conv hAB_conv
  have hrat := abstract_quadRadius_ratio_isBigOProb (z := z) hz hμ_a_ne hσ₀_pos.le hσ₀_pos
    hγ_pos hA_conv hA2_conv hB_conv hB2_conv hAB_conv hσ_conv
  have hrat' : IsBigOProb P (fun n ω ↦
      (Real.sqrt n)⁻¹ *
        (((z ^ 2 * drmlVarEst n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω)) /
          (Real.sqrt ((n : ℝ)⁻¹ * (4 * z ^ 4 *
              ((empiricalMean n (O n ω) (fun o ↦ psiA (mHat n ω) (rHat n ω) o *
                psiB (mHat n ω) (gHat n ω) o)) ^ 2 -
              empiricalMean n (O n ω) (fun o ↦ (psiA (mHat n ω) (rHat n ω) o) ^ 2) *
                empiricalMean n (O n ω) (fun o ↦ (psiB (mHat n ω) (gHat n ω) o) ^ 2))) +
            4 * z ^ 2 * ((empiricalMean n (O n ω) (psiA (mHat n ω) (rHat n ω))) ^ 2 *
              empiricalMean n (O n ω) (fun o ↦ (psiB (mHat n ω) (gHat n ω) o) ^ 2) +
              (empiricalMean n (O n ω) (psiB (mHat n ω) (gHat n ω))) ^ 2 *
                empiricalMean n (O n ω) (fun o ↦ (psiA (mHat n ω) (rHat n ω) o) ^ 2) -
              2 * empiricalMean n (O n ω) (fun o ↦ psiA (mHat n ω) (rHat n ω) o *
                psiB (mHat n ω) (gHat n ω) o) *
                empiricalMean n (O n ω) (psiA (mHat n ω) (rHat n ω)) *
                empiricalMean n (O n ω) (psiB (mHat n ω) (gHat n ω)))) /
            (2 * ((empiricalMean n (O n ω) (psiA (mHat n ω) (rHat n ω))) ^ 2 -
              (z ^ 2 / (n : ℝ)) *
                empiricalMean n (O n ω) (fun o ↦ (psiA (mHat n ω) (rHat n ω) o) ^ 2))) +
            z * Real.sqrt (drmlVarEst n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω)))) *
        ((z ^ 2 * ((empiricalMean n (O n ω) (fun o ↦ psiA (mHat n ω) (rHat n ω) o *
              psiB (mHat n ω) (gHat n ω) o)) ^ 2 -
            empiricalMean n (O n ω) (fun o ↦ (psiA (mHat n ω) (rHat n ω) o) ^ 2) *
              empiricalMean n (O n ω) (fun o ↦ (psiB (mHat n ω) (gHat n ω) o) ^ 2)) -
          drmlVarEst n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω) * (z ^ 4 / (n : ℝ)) *
            (empiricalMean n (O n ω) (fun o ↦ (psiA (mHat n ω) (rHat n ω) o) ^ 2)) ^ 2 +
          2 * drmlVarEst n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω) * z ^ 2 *
            (empiricalMean n (O n ω) (psiA (mHat n ω) (rHat n ω))) ^ 2 *
            empiricalMean n (O n ω) (fun o ↦ (psiA (mHat n ω) (rHat n ω) o) ^ 2)) /
         (((empiricalMean n (O n ω) (psiA (mHat n ω) (rHat n ω))) ^ 2 *
            empiricalMean n (O n ω) (fun o ↦ (psiB (mHat n ω) (gHat n ω) o) ^ 2) +
          (empiricalMean n (O n ω) (psiB (mHat n ω) (gHat n ω))) ^ 2 *
            empiricalMean n (O n ω) (fun o ↦ (psiA (mHat n ω) (rHat n ω) o) ^ 2) -
          2 * empiricalMean n (O n ω) (fun o ↦ psiA (mHat n ω) (rHat n ω) o *
              psiB (mHat n ω) (gHat n ω) o) *
            empiricalMean n (O n ω) (psiA (mHat n ω) (rHat n ω)) *
            empiricalMean n (O n ω) (psiB (mHat n ω) (gHat n ω))) +
          drmlVarEst n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω) * (z ^ 4 / (n : ℝ) ^ 2) *
            (empiricalMean n (O n ω) (fun o ↦ (psiA (mHat n ω) (rHat n ω) o) ^ 2)) ^ 2 -
          (2 / (n : ℝ)) * drmlVarEst n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω) * z ^ 2 *
            (empiricalMean n (O n ω) (psiA (mHat n ω) (rHat n ω))) ^ 2 *
            empiricalMean n (O n ω) (fun o ↦ (psiA (mHat n ω) (rHat n ω) o) ^ 2))))) :=
    (by simpa only [sub_zero] using hrat.inv_sqrt_nat_mul_tendstoInProb :
      TendstoInProb P (fun n ω ↦ _ - 0)).isBigOProb_of_sub_const 0
  obtain ⟨hpos_aΔ, _⟩ := tendsto_measureReal_quadA_pos_and_quadDisc_pos hnuis hc_m hm₀_pos hY_int
    hg_int hr_int hpsiA2_int hpsiB2_int hpsiAB_int hμ_a_ne hσ₀_pos hz
    hA_conv hA2_conv hB_conv hB2_conv hAB_conv
  obtain ⟨hA_sq_pos, _⟩ := tendsto_measureReal_gt_of_pos _ (sq_pos_of_ne_zero hμ_a_ne)
    hA_conv.sq_const_limit
  obtain ⟨hσ_pos, _⟩ := tendsto_measureReal_gt_of_pos _ hσ₀_pos hσ_conv
  have hden_lim := abstract_quadRadius_den_tendstoInProb (z := z)
    hA_conv hA2_conv hB_conv hB2_conv hAB_conv hσ_conv
  obtain ⟨hden_pos, _⟩ := tendsto_measureReal_gt_of_pos _ hγ_pos hden_lim
  obtain ⟨hgood_compl, _⟩ := tendsto_measureReal_and_eq_one _ _
    (tendsto_measureReal_and_eq_one _ _ hpos_aΔ hA_sq_pos).1
    (tendsto_measureReal_and_eq_one _ _ hσ_pos hden_pos).1
  refine isBigOProb_congr_of_tendsto_measureReal_compl hrat' ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgood_compl
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine measureReal_mono (Set.compl_subset_compl.mpr
    fun ω ⟨⟨⟨ha_pos, hΔ_pos⟩, hA2_pos⟩, ⟨hσ2_pos, hden_pos'⟩⟩ ↦ ?_)
  simp only [mem_ofPred_eq] at hA2_pos hσ2_pos hden_pos' ⊢
  have hA1_ne : empiricalMean n (O n ω) (psiA (mHat n ω) (rHat n ω)) ≠ 0 := by
    intro h0; rw [h0, sq, mul_zero] at hA2_pos; linarith
  have hσ2_eq : drmlVarEst n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω) =
      ((empiricalMean n (O n ω) (psiA (mHat n ω) (rHat n ω))) ^ 2 *
          empiricalMean n (O n ω) (fun o ↦ (psiB (mHat n ω) (gHat n ω) o) ^ 2) +
        (empiricalMean n (O n ω) (psiB (mHat n ω) (gHat n ω))) ^ 2 *
          empiricalMean n (O n ω) (fun o ↦ (psiA (mHat n ω) (rHat n ω) o) ^ 2) -
        2 * empiricalMean n (O n ω) (fun o ↦ psiA (mHat n ω) (rHat n ω) o *
            psiB (mHat n ω) (gHat n ω) o) *
          empiricalMean n (O n ω) (psiA (mHat n ω) (rHat n ω)) *
          empiricalMean n (O n ω) (psiB (mHat n ω) (gHat n ω))) /
        (empiricalMean n (O n ω) (psiA (mHat n ω) (rHat n ω))) ^ 4 := by
    rw [drmlVarEst_def, drmlEst_def]
    have hnum :
        empiricalMean n (O n ω) (fun o ↦
          (psiB (mHat n ω) (gHat n ω) o -
            (empiricalMean n (O n ω) (psiB (mHat n ω) (gHat n ω)) /
              empiricalMean n (O n ω) (psiA (mHat n ω) (rHat n ω))) *
            psiA (mHat n ω) (rHat n ω) o) ^ 2) =
        empiricalMean n (O n ω) (fun o ↦ (psiB (mHat n ω) (gHat n ω) o) ^ 2) -
          2 * (empiricalMean n (O n ω) (psiB (mHat n ω) (gHat n ω)) /
            empiricalMean n (O n ω) (psiA (mHat n ω) (rHat n ω))) *
            empiricalMean n (O n ω) (fun o ↦ psiA (mHat n ω) (rHat n ω) o *
              psiB (mHat n ω) (gHat n ω) o) +
          (empiricalMean n (O n ω) (psiB (mHat n ω) (gHat n ω)) /
            empiricalMean n (O n ω) (psiA (mHat n ω) (rHat n ω))) ^ 2 *
            empiricalMean n (O n ω) (fun o ↦ (psiA (mHat n ω) (rHat n ω) o) ^ 2) := by
      simp only [empiricalMean_def]
      have hpt (i : Fin n) :
          (psiB (mHat n ω) (gHat n ω) (O n ω i) -
            (empiricalMean n (O n ω) (psiB (mHat n ω) (gHat n ω)) /
              empiricalMean n (O n ω) (psiA (mHat n ω) (rHat n ω))) *
            psiA (mHat n ω) (rHat n ω) (O n ω i)) ^ 2 =
          (psiB (mHat n ω) (gHat n ω) (O n ω i)) ^ 2 -
            2 * (empiricalMean n (O n ω) (psiB (mHat n ω) (gHat n ω)) /
              empiricalMean n (O n ω) (psiA (mHat n ω) (rHat n ω))) *
              (psiA (mHat n ω) (rHat n ω) (O n ω i) * psiB (mHat n ω) (gHat n ω) (O n ω i)) +
            (empiricalMean n (O n ω) (psiB (mHat n ω) (gHat n ω)) /
              empiricalMean n (O n ω) (psiA (mHat n ω) (rHat n ω))) ^ 2 *
              (psiA (mHat n ω) (rHat n ω) (O n ω i)) ^ 2 := by ring
      simp only [empiricalMean_def] at hpt
      rw [Finset.sum_congr rfl (fun i _ ↦ hpt i), Finset.sum_add_distrib,
        Finset.sum_sub_distrib]
      rw [mul_add, mul_sub]
      simp only [Finset.mul_sum, mul_assoc, mul_left_comm]
    rw [hnum]
    field_simp [hA1_ne]
    ring
  rw [quadDisc_eq_gamma, quadA_def]
  rw [quadA_def] at ha_pos
  rw [quadDisc_eq_gamma] at hΔ_pos
  exact quadRadius_sub_waldRadius_algebra hn hz hA1_ne ha_pos hΔ_pos.le hσ2_pos hσ2_eq

/-- **Theorem 1** (lines 212–221): under fixed-law regularity and nuisance
consistency (Equations (2)–(6)), with $E_{P_0}\psi_{a,\eta_0} \ne 0$,
$\sigma^2_{P_0} > 0$, and $z > 0$, there exist stochastic remainder sequences $E_{1,n}, E_{2,n}$
with $n E_{1,n} = O_{P_n}(1)$ and $n E_{2,n} = O_{P_n}(1)$ such that
$$
P_n\Bigl\{C_n = \bigl[\widehat{\varphi}_n - z(\widehat{\sigma}_n/\sqrt{n}) + E_{1,n},\;
\widehat{\varphi}_n + z(\widehat{\sigma}_n/\sqrt{n}) + E_{2,n}\bigr]\Bigr\} \to 1
\quad \text{as } n \to \infty.
$$ -/
theorem scoreConfSet_asymptotic_wald_equiv
    {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P₀ : Measure (Obs 𝒳)} [IsProbabilityMeasure P₀]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {O : (n : ℕ) → Ω n → Fin n → Obs 𝒳}
    {mHat rHat gHat : (n : ℕ) → Ω n → Bool → 𝒳 → ℝ}
    {m₀ r₀ g₀ : Bool → 𝒳 → ℝ} {c_m z : ℝ}
    (hnuis : IsTrueNuisance P₀ m₀ r₀ g₀) (hc_m : 0 < c_m)
    (hm₀_pos : ∀ z, ∀ᵐ o ∂P₀, c_m ≤ m₀ z (covariate o))
    (hY_int : Integrable outcome P₀)
    (hg_int : ∀ z, Integrable (fun o : Obs 𝒳 ↦ g₀ z (covariate o)) P₀)
    (hr_int : ∀ z, Integrable (fun o : Obs 𝒳 ↦ r₀ z (covariate o)) P₀)
    (hpsiA2_int : Integrable (fun o ↦ (psiA m₀ r₀ o) ^ 2) P₀)
    (hpsiB2_int : Integrable (fun o ↦ (psiB m₀ g₀ o) ^ 2) P₀)
    (hpsiAB_int : Integrable (fun o ↦ psiA m₀ r₀ o * psiB m₀ g₀ o) P₀)
    (hμ_a_ne : ∫ o, psiA m₀ r₀ o ∂P₀ ≠ 0)
    (hσ₀_pos : 0 < asympVar P₀ m₀ r₀ g₀)
    (hz : 0 < z)
    (hA_conv : TendstoInProb P (fun n ω ↦
      empiricalMean n (O n ω) (psiA (mHat n ω) (rHat n ω)) - ∫ o, psiA m₀ r₀ o ∂P₀))
    (hA2_conv : TendstoInProb P (fun n ω ↦
      empiricalMean n (O n ω) (fun o ↦ (psiA (mHat n ω) (rHat n ω) o) ^ 2) -
        ∫ o, (psiA m₀ r₀ o) ^ 2 ∂P₀))
    (hB_conv : TendstoInProb P (fun n ω ↦
      empiricalMean n (O n ω) (psiB (mHat n ω) (gHat n ω)) - ∫ o, psiB m₀ g₀ o ∂P₀))
    (hB2_conv : TendstoInProb P (fun n ω ↦
      empiricalMean n (O n ω) (fun o ↦ (psiB (mHat n ω) (gHat n ω) o) ^ 2) -
        ∫ o, (psiB m₀ g₀ o) ^ 2 ∂P₀))
    (hAB_conv : TendstoInProb P (fun n ω ↦
      empiricalMean n (O n ω)
          (fun o ↦ psiA (mHat n ω) (rHat n ω) o * psiB (mHat n ω) (gHat n ω) o) -
        ∫ o, psiA m₀ r₀ o * psiB m₀ g₀ o ∂P₀)) :
    ∃ E₁ E₂ : (n : ℕ) → Ω n → ℝ,
      IsBigOProb P (fun n ω ↦ (n : ℝ) * E₁ n ω) ∧
      IsBigOProb P (fun n ω ↦ (n : ℝ) * E₂ n ω) ∧
      Tendsto (fun n ↦ (P n).real {ω |
        scoreConfSet n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω) z =
          Set.Icc
            (drmlEst n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω) -
              z * (Real.sqrt (drmlVarEst n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω)) /
                Real.sqrt n) + E₁ n ω)
            (drmlEst n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω) +
              z * (Real.sqrt (drmlVarEst n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω)) /
                Real.sqrt n) + E₂ n ω)}ᶜ) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (P n).real {ω |
        scoreConfSet n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω) z =
          Set.Icc
            (drmlEst n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω) -
              z * (Real.sqrt (drmlVarEst n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω)) /
                Real.sqrt n) + E₁ n ω)
            (drmlEst n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω) +
              z * (Real.sqrt (drmlVarEst n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω)) /
                Real.sqrt n) + E₂ n ω)}) atTop (𝓝 1) := by
  obtain ⟨hpos_aΔ_compl, hpos_aΔ⟩ := tendsto_measureReal_quadA_pos_and_quadDisc_pos hnuis hc_m
    hm₀_pos hY_int hg_int hr_int hpsiA2_int hpsiB2_int hpsiAB_int hμ_a_ne hσ₀_pos hz
    hA_conv hA2_conv hB_conv hB2_conv hAB_conv
  have hcent := isBigOProb_quadCenter_sub_drmlEst hnuis hc_m hm₀_pos hY_int
    hg_int hr_int hpsiA2_int hpsiB2_int hpsiAB_int hμ_a_ne hσ₀_pos hz
    hA_conv hA2_conv hB_conv hB2_conv hAB_conv
  have hrad := isBigOProb_quadRadius_sub_waldRadius hnuis hc_m hm₀_pos hY_int
    hg_int hr_int hpsiA2_int hpsiB2_int hpsiAB_int hμ_a_ne hσ₀_pos hz
    hA_conv hA2_conv hB_conv hB2_conv hAB_conv
  refine ⟨fun n ω ↦
      quadRoot1 (quadA n (O n ω) (mHat n ω) (rHat n ω) z)
        (quadB n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω) z)
        (quadC n (O n ω) (mHat n ω) (gHat n ω) z) -
      (drmlEst n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω) -
        z * (Real.sqrt (drmlVarEst n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω)) / Real.sqrt n)),
    fun n ω ↦
      quadRoot2 (quadA n (O n ω) (mHat n ω) (rHat n ω) z)
        (quadB n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω) z)
        (quadC n (O n ω) (mHat n ω) (gHat n ω) z) -
      (drmlEst n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω) +
        z * (Real.sqrt (drmlVarEst n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω)) / Real.sqrt n)),
    ?_, ?_, ?_, ?_⟩
  · exact isBigOProb_congr (hcent.sub hrad) fun n ω ↦ by
      dsimp only; rw [quadRoot1_def]; ring
  · exact isBigOProb_congr (hcent.add hrad) fun n ω ↦ by
      dsimp only; rw [quadRoot2_def]; ring
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpos_aΔ_compl
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine measureReal_mono fun ω hnot ⟨ha_pos, hΔ_pos⟩ ↦ hnot ?_
    simp only [mem_ofPred_eq]
    rw [scoreConfSet_eq_Icc_of_disc_pos_a_pos hn _ _ _ _ hz.le hΔ_pos ha_pos]
    ring_nf
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hpos_aΔ tendsto_const_nhds ?_
      (Eventually.of_forall fun n ↦ measureReal_le_one (μ := P n) (s := _))
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine measureReal_mono fun ω ⟨ha_pos, hΔ_pos⟩ ↦ ?_
    simp only [mem_ofPred_eq]
    rw [scoreConfSet_eq_Icc_of_disc_pos_a_pos hn _ _ _ _ hz.le hΔ_pos ha_pos]
    ring_nf

end TheoremOne

/-! ### Corollary 1: Efficiency and Asymptotic Diameter Dominance -/

section CorollaryOne

/-- **Strict asymptotic variance domination via the Hájek–Le Cam convolution theorem**
(Corollary 1, line 474, citing Theorem 25.20 of van der Vaart 1998): in a locally asymptotically
normal submodel where the efficient influence function variance equals `asympVar P₀ m₀ r₀ g₀`,
any locally regular estimator with limiting variance $s^2_{P_0} \ne \sigma^2_{P_0}$ satisfies
$\sigma^2_{P_0} < s^2_{P_0}$ and $\sigma_{P_0} < s_{P_0}$. -/
theorem asympVar_lt_of_hajek_inefficient
    {𝒳 : Type*} [MeasurableSpace 𝒳] {P₀ : Measure (Obs 𝒳)}
    {m₀ r₀ g₀ : Bool → 𝒳 → ℝ}
    {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → EuclideanSpace ℝ I₀ → Measure (Ω n)} [∀ n θ, IsProbabilityMeasure (P n θ)]
    {θ₀ : EuclideanSpace ℝ I₀} {r : ℕ → ℝ} {Δ : (n : ℕ) → Ω n → EuclideanSpace ℝ I₀}
    {Λ : (n : ℕ) → EuclideanSpace ℝ I₀ → Ω n → ℝ} {I₀_mat : Matrix I₀ I₀ ℝ}
    {ψ : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ (Fin 1)} {J : Matrix (Fin 1) I₀ ℝ}
    {T : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin 1)} {M : Measure (EuclideanSpace ℝ (Fin 1))}
    [IsProbabilityMeasure M]
    (hLAN : HasLAN atTop P θ₀ r Δ Λ I₀_mat) (hI₀ : I₀_mat.PosDef)
    (hψ_dir : ∀ h : EuclideanSpace ℝ I₀,
      Tendsto (fun n ↦ r n • (ψ (θ₀ + (r n)⁻¹ • h) - ψ θ₀)) atTop (𝓝 (J.toEuclideanLin h)))
    (hReg : IsLocallyRegularEstimator atTop P θ₀ r ψ T M)
    (hM_lp : MemLp id 2 M)
    (heff : (J * I₀_mat⁻¹ * J.transpose) 0 0 = asympVar P₀ m₀ r₀ g₀)
    (hne : asympVar P₀ m₀ r₀ g₀ ≠ TauCeti.covMatrix M 0 0) :
    asympVar P₀ m₀ r₀ g₀ < TauCeti.covMatrix M 0 0 ∧
      Real.sqrt (asympVar P₀ m₀ r₀ g₀) < Real.sqrt (TauCeti.covMatrix M 0 0) := by
  obtain ⟨_, _, _, _, _, hpsd⟩ := hajek_covMatrix_lower_bound hLAN hI₀ hψ_dir hReg hM_lp
  let e0 : Fin 1 →₀ ℝ := Finsupp.single 0 1
  have hquad := hpsd.dotProduct_mulVec_nonneg (fun i : Fin 1 ↦ e0 i)
  simp only [e0, Finsupp.single_apply, dotProduct, Matrix.mulVec, Matrix.sub_apply,
    Fin.sum_univ_one, ↓reduceIte, star_trivial, one_mul, mul_one, heff] at hquad
  have hlt : asympVar P₀ m₀ r₀ g₀ < TauCeti.covMatrix M 0 0 :=
    lt_of_le_of_ne (sub_nonneg.mp hquad) hne
  exact ⟨hlt, Real.sqrt_lt_sqrt (asympVar_nonneg P₀ m₀ r₀ g₀) hlt⟩

/-- **Corollary 1** (lines 230–237 & 473–495): when $\sigma_{P_0} < s_{P_0}$,
$z > 0$, $\widehat{\sigma}_n^2 \xrightarrow{P_n} \sigma^2_{P_0}$, and
$\widetilde{s}_n^2 \xrightarrow{P_n} s^2_{P_0}$, the diameter of the score confidence set $C_n$
is asymptotically strictly smaller than that of the Wald confidence interval
$I_n = [\widetilde{\varphi}_n - z(\widetilde{s}_n/\sqrt{n}),\;
\widetilde{\varphi}_n + z(\widetilde{s}_n/\sqrt{n})]$:
$$
P_n\{\mathrm{Metric.ediam}(C_n) < \mathrm{Metric.ediam}(I_n)\} \to 1 \quad \text{as } n \to \infty.
$$ -/
theorem tendsto_measureReal_diam_scoreConfSet_lt_wald
    {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P₀ : Measure (Obs 𝒳)} [IsProbabilityMeasure P₀]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {O : (n : ℕ) → Ω n → Fin n → Obs 𝒳}
    {mHat rHat gHat : (n : ℕ) → Ω n → Bool → 𝒳 → ℝ}
    {m₀ r₀ g₀ : Bool → 𝒳 → ℝ} {c_m z s₀ : ℝ}
    {phiTilde sTilde : (n : ℕ) → Ω n → ℝ}
    (hnuis : IsTrueNuisance P₀ m₀ r₀ g₀) (hc_m : 0 < c_m)
    (hm₀_pos : ∀ z, ∀ᵐ o ∂P₀, c_m ≤ m₀ z (covariate o))
    (hY_int : Integrable outcome P₀)
    (hg_int : ∀ z, Integrable (fun o : Obs 𝒳 ↦ g₀ z (covariate o)) P₀)
    (hr_int : ∀ z, Integrable (fun o : Obs 𝒳 ↦ r₀ z (covariate o)) P₀)
    (hpsiA2_int : Integrable (fun o ↦ (psiA m₀ r₀ o) ^ 2) P₀)
    (hpsiB2_int : Integrable (fun o ↦ (psiB m₀ g₀ o) ^ 2) P₀)
    (hpsiAB_int : Integrable (fun o ↦ psiA m₀ r₀ o * psiB m₀ g₀ o) P₀)
    (hμ_a_ne : ∫ o, psiA m₀ r₀ o ∂P₀ ≠ 0)
    (hσ₀_pos : 0 < asympVar P₀ m₀ r₀ g₀)
    (hz : 0 < z)
    (hs₀_nonneg : 0 ≤ s₀) (hsTilde_nonneg : ∀ n ω, 0 ≤ sTilde n ω)
    (hσ_lt_s : Real.sqrt (asympVar P₀ m₀ r₀ g₀) < s₀)
    (hs_conv : TendstoInProb P (fun n ω ↦ (sTilde n ω) ^ 2 - s₀ ^ 2))
    (hA_conv : TendstoInProb P (fun n ω ↦
      empiricalMean n (O n ω) (psiA (mHat n ω) (rHat n ω)) - ∫ o, psiA m₀ r₀ o ∂P₀))
    (hA2_conv : TendstoInProb P (fun n ω ↦
      empiricalMean n (O n ω) (fun o ↦ (psiA (mHat n ω) (rHat n ω) o) ^ 2) -
        ∫ o, (psiA m₀ r₀ o) ^ 2 ∂P₀))
    (hB_conv : TendstoInProb P (fun n ω ↦
      empiricalMean n (O n ω) (psiB (mHat n ω) (gHat n ω)) - ∫ o, psiB m₀ g₀ o ∂P₀))
    (hB2_conv : TendstoInProb P (fun n ω ↦
      empiricalMean n (O n ω) (fun o ↦ (psiB (mHat n ω) (gHat n ω) o) ^ 2) -
        ∫ o, (psiB m₀ g₀ o) ^ 2 ∂P₀))
    (hAB_conv : TendstoInProb P (fun n ω ↦
      empiricalMean n (O n ω)
          (fun o ↦ psiA (mHat n ω) (rHat n ω) o * psiB (mHat n ω) (gHat n ω) o) -
        ∫ o, psiA m₀ r₀ o * psiB m₀ g₀ o ∂P₀)) :
    Tendsto (fun n ↦ (P n).real {ω |
      Metric.ediam (scoreConfSet n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω) z) <
        Metric.ediam (Set.Icc
          (phiTilde n ω - z * (sTilde n ω / Real.sqrt n))
          (phiTilde n ω + z * (sTilde n ω / Real.sqrt n)))}ᶜ) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ (P n).real {ω |
      Metric.ediam (scoreConfSet n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω) z) <
        Metric.ediam (Set.Icc
          (phiTilde n ω - z * (sTilde n ω / Real.sqrt n))
          (phiTilde n ω + z * (sTilde n ω / Real.sqrt n)))}) atTop (𝓝 1) := by
  let σ₀ := Real.sqrt (asympVar P₀ m₀ r₀ g₀)
  let ε : ℝ := (s₀ - σ₀) / 4
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hσ2_conv := drmlVarEst_tendstoInProb hnuis hc_m hm₀_pos hY_int hg_int hr_int
    hpsiA2_int hpsiB2_int hpsiAB_int hμ_a_ne hA_conv hA2_conv hB_conv hB2_conv hAB_conv
  have hσ_conv : TendstoInProb P (fun n ω ↦
      Real.sqrt (drmlVarEst n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω)) - σ₀) :=
    hσ2_conv.sqrt_const_limit (asympVar_nonneg P₀ m₀ r₀ g₀)
  have hs_lin_conv : TendstoInProb P (fun n ω ↦ sTilde n ω - s₀) := by
    have hsqrt := tendstoInProb_iff.mp (hs_conv.sqrt_const_limit (sq_nonneg s₀))
    rw [tendstoInProb_iff]
    intro δ hδ
    refine (hsqrt δ hδ).congr fun n ↦ ?_
    congr 1; ext ω; simp only [mem_ofPred_eq]
    rw [Real.sqrt_sq (hsTilde_nonneg n ω), Real.sqrt_sq hs₀_nonneg]
  have hrad_bigO := isBigOProb_quadRadius_sub_waldRadius hnuis hc_m hm₀_pos hY_int
    hg_int hr_int hpsiA2_int hpsiB2_int hpsiAB_int hμ_a_ne hσ₀_pos hz
    hA_conv hA2_conv hB_conv hB2_conv hAB_conv
  have hrad_op := hrad_bigO.inv_sqrt_nat_mul_tendstoInProb
  obtain ⟨hpos_aΔ, _⟩ := tendsto_measureReal_quadA_pos_and_quadDisc_pos hnuis hc_m hm₀_pos hY_int
    hg_int hr_int hpsiA2_int hpsiB2_int hpsiAB_int hμ_a_ne hσ₀_pos hz
    hA_conv hA2_conv hB_conv hB2_conv hAB_conv
  have hev_σ : Tendsto (fun n ↦ (P n).real {ω |
      |Real.sqrt (drmlVarEst n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω)) - σ₀| ≤ ε}ᶜ)
      atTop (𝓝 0) := by
    refine ((tendstoInProb_iff.mp hσ_conv) ε hε_pos).congr fun n ↦ ?_
    congr 2; ext ω; simp [not_le]
  have hev_s : Tendsto (fun n ↦ (P n).real {ω | |sTilde n ω - s₀| ≤ ε}ᶜ) atTop (𝓝 0) := by
    refine ((tendstoInProb_iff.mp hs_lin_conv) ε hε_pos).congr fun n ↦ ?_
    congr 2; ext ω; simp [not_le]
  have hev_r : Tendsto (fun n ↦ (P n).real {ω |
      |(Real.sqrt n)⁻¹ * ((n : ℝ) * (Real.sqrt (quadDisc
          (quadA n (O n ω) (mHat n ω) (rHat n ω) z)
          (quadB n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω) z)
          (quadC n (O n ω) (mHat n ω) (gHat n ω) z)) /
        (2 * quadA n (O n ω) (mHat n ω) (rHat n ω) z) -
        z * (Real.sqrt (drmlVarEst n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω)) / Real.sqrt n)))| ≤
        z * ε}ᶜ) atTop (𝓝 0) := by
    refine ((tendstoInProb_iff.mp hrad_op) (z * ε) (mul_pos hz hε_pos)).congr fun n ↦ ?_
    congr 2; ext ω; simp [not_le]
  obtain ⟨hall_compl, hall⟩ := tendsto_measureReal_and_eq_one _ _
    (tendsto_measureReal_and_eq_one _ _ hpos_aΔ hev_σ).1
    (tendsto_measureReal_and_eq_one _ _ hev_s hev_r).1
  have hsub : ∀ᶠ n in atTop,
      ({ω | (0 < quadA n (O n ω) (mHat n ω) (rHat n ω) z ∧
          0 < quadDisc (quadA n (O n ω) (mHat n ω) (rHat n ω) z)
            (quadB n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω) z)
            (quadC n (O n ω) (mHat n ω) (gHat n ω) z)) ∧
          |Real.sqrt (drmlVarEst n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω)) - σ₀| ≤ ε} ∩
        ({ω | |sTilde n ω - s₀| ≤ ε} ∩
          {ω | |(Real.sqrt n)⁻¹ * ((n : ℝ) * (Real.sqrt (quadDisc
            (quadA n (O n ω) (mHat n ω) (rHat n ω) z)
            (quadB n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω) z)
            (quadC n (O n ω) (mHat n ω) (gHat n ω) z)) /
            (2 * quadA n (O n ω) (mHat n ω) (rHat n ω) z) -
            z * (Real.sqrt (drmlVarEst n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω)) /
              Real.sqrt n)))| ≤ z * ε})) ⊆
      {ω | Metric.ediam (scoreConfSet n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω) z) <
        Metric.ediam (Set.Icc
          (phiTilde n ω - z * (sTilde n ω / Real.sqrt n))
          (phiTilde n ω + z * (sTilde n ω / Real.sqrt n)))} := by
    filter_upwards [eventually_ge_atTop 1] with n hn ω ⟨⟨⟨ha_pos, hΔ_pos⟩, hσ_le⟩, ⟨hs_le, hr_le⟩⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
    have hsqrt_n : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    simp only [mem_ofPred_eq]
    rw [scoreConfSet_eq_Icc_of_disc_pos_a_pos hn _ _ _ _ hz.le hΔ_pos ha_pos]
    set a := quadA n (O n ω) (mHat n ω) (rHat n ω) z
    set b := quadB n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω) z
    set c := quadC n (O n ω) (mHat n ω) (gHat n ω) z
    set Δ := quadDisc a b c
    have hdiam_C : Metric.ediam (Set.Icc (quadRoot1 a b c) (quadRoot2 a b c)) =
        ENNReal.ofReal (2 * (Real.sqrt Δ / (2 * a))) := by
      rw [Real.ediam_Icc, quadRoot1_def, quadRoot2_def]
      congr 1; field_simp [ha_pos.ne']; ring
    have hdiam_I : Metric.ediam (Set.Icc
        (phiTilde n ω - z * (sTilde n ω / Real.sqrt n))
        (phiTilde n ω + z * (sTilde n ω / Real.sqrt n))) =
        ENNReal.ofReal (2 * z * (sTilde n ω / Real.sqrt n)) := by
      rw [Real.ediam_Icc]; congr 1; ring
    rw [hdiam_C, hdiam_I]
    have hrem_abs : |Real.sqrt n * (Real.sqrt Δ / (2 * a) -
        z * (Real.sqrt (drmlVarEst n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω)) / Real.sqrt n))| ≤
        z * ε := by
      have heq : (Real.sqrt n)⁻¹ * ((n : ℝ) * (Real.sqrt Δ / (2 * a) -
          z * (Real.sqrt (drmlVarEst n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω)) /
            Real.sqrt n))) =
          Real.sqrt n * (Real.sqrt Δ / (2 * a) -
            z * (Real.sqrt (drmlVarEst n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω)) /
              Real.sqrt n)) := by
        have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        field_simp [hsqrt_n.ne']; rw [sq, hsq]
      simp only [mem_ofPred_eq] at hσ_le hs_le hr_le
      rwa [heq] at hr_le
    simp only [mem_ofPred_eq] at hσ_le hs_le
    have hσ_upper : Real.sqrt (drmlVarEst n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω)) ≤ σ₀ + ε := by
      linarith [(abs_le.mp hσ_le).2]
    have hs_lower : s₀ - ε ≤ sTilde n ω := by
      linarith [(abs_le.mp hs_le).1]
    have hrem_upper : Real.sqrt n * (Real.sqrt Δ / (2 * a) -
        z * (Real.sqrt (drmlVarEst n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω)) / Real.sqrt n)) ≤
        z * ε := (abs_le.mp hrem_abs).2
    have hscale_C : Real.sqrt n * (Real.sqrt Δ / (2 * a)) ≤ z * (σ₀ + 2 * ε) := by
      have h1 : Real.sqrt n *
          (z * (Real.sqrt (drmlVarEst n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω)) /
            Real.sqrt n)) =
          z * Real.sqrt (drmlVarEst n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω)) := by
        field_simp [hsqrt_n.ne']
      have h2 : z * Real.sqrt (drmlVarEst n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω)) ≤
          z * (σ₀ + ε) := mul_le_mul_of_nonneg_left hσ_upper hz.le
      linarith [mul_sub (Real.sqrt n) (Real.sqrt Δ / (2 * a))
        (z * (Real.sqrt (drmlVarEst n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω)) / Real.sqrt n))]
    have hstrict : z * (σ₀ + 2 * ε) < z * (s₀ - ε) := by
      refine mul_lt_mul_of_pos_left ?_ hz
      dsimp [ε]; linarith
    have hscale_I : z * (s₀ - ε) ≤ Real.sqrt n * (z * (sTilde n ω / Real.sqrt n)) := by
      have h1 : Real.sqrt n * (z * (sTilde n ω / Real.sqrt n)) = z * sTilde n ω := by
        field_simp [hsqrt_n.ne']
      rw [h1]
      exact mul_le_mul_of_nonneg_left hs_lower hz.le
    have hlt_scaled : Real.sqrt n * (Real.sqrt Δ / (2 * a)) <
        Real.sqrt n * (z * (sTilde n ω / Real.sqrt n)) :=
      lt_of_le_of_lt hscale_C (lt_of_lt_of_le hstrict hscale_I)
    have hlt_unscaled := lt_of_mul_lt_mul_left hlt_scaled hsqrt_n.le
    have hrad_nn : 0 ≤ Real.sqrt Δ / (2 * a) := div_nonneg (Real.sqrt_nonneg _) (by linarith)
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hall_compl
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hall tendsto_const_nhds ?_
      (Eventually.of_forall fun n ↦ measureReal_le_one (μ := P n) (s := _))⟩
  · filter_upwards [hsub] with n hn_sub
    exact measureReal_mono (Set.compl_subset_compl.mpr hn_sub)
  · filter_upwards [hsub] with n hn_sub
    exact measureReal_mono hn_sub

end CorollaryOne

end Papers.arxiv_2506_10449

end
