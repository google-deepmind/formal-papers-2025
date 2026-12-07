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

public import PaperLib.Probability.Concentration.StochasticOrder
public import Papers.arxiv_2506_10449.ScoreConfidenceSet

/-!
# DRML Estimators, Asymptotic Variance, Wald Interval, and Stochastic Order Calculus

This module defines the Section 4 estimators, target asymptotic variance,
Wald confidence interval, and stochastic order predicates ($o_{P_n}(1)$ and $O_{P_n}(1)$) from
Ezequiel Smucler, Ludovico Lanni, and David Masip, *"A note on the properties of the confidence
set for the local average treatment effect obtained by inverting the score test"*
(`arXiv:2506.10449`), together with algebraic and continuous-mapping rules for convergence in
probability and stochastic boundedness:

* Doubly robust machine learning (DRML) point estimator `drmlEst` ($\widehat{\varphi}$, line 169),
  asymptotic variance estimator `drmlVarEst` ($\widehat{\sigma}^2$, line 191), true nonparametric
  asymptotic variance `asympVar` ($\sigma^2_P$, Equation (11), line 445), and Wald
  confidence interval `waldInterval` ($W_n$, line 201).
* Convergence in probability to zero `TendstoInProb` ($V_n = o_{P_n}(1)$, line 194) and
  stochastic boundedness `IsBigOProb` ($V_n = O_{P_n}(1)$), with algebraic closure under sums,
  differences, scalar multiples, products, reciprocals, quotients, square roots, and $n^{-1}$ or
  $n^{-1/2}$ scaling.

## Main declarations

* `Papers.arxiv_2506_10449.drmlEst`, `Papers.arxiv_2506_10449.drmlVarEst`,
  `Papers.arxiv_2506_10449.asympVar`, `Papers.arxiv_2506_10449.waldInterval`.
* `Papers.arxiv_2506_10449.TendstoInProb`, `Papers.arxiv_2506_10449.IsBigOProb`.

## Source correspondence

* `scoreconfidence.tex` (`arXiv:2506.10449`):
  * Line 169 ($\widehat{\varphi}$): `drmlEst`.
  * Line 191 ($\widehat{\sigma}^2$): `drmlVarEst`.
  * Line 194 ($V_n = o_P(1)$): `TendstoInProb`, `IsBigOProb`.
  * Line 201 ($W_n$): `waldInterval`, `diam_waldInterval_eq`.
  * Equation (11) (line 445): `asympVar`, `asympVar_eq_div`.

## Formalization Notes

None in the definitions of Section 4.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2506_10449

/-! ### Estimators, Asymptotic Variance, Wald Interval, and Stochastic Orders -/

section FixedLawDefs

/-- Doubly robust machine learning (DRML) estimator
$\widehat{\varphi} = \mathbb{P}_n \psi_{b,\widehat{\eta}} / \mathbb{P}_n \psi_{a,\widehat{\eta}}$
(line 169). -/
noncomputable def drmlEst {𝒳 : Type*} (n : ℕ) (O : Fin n → Obs 𝒳)
    (m r g : Bool → 𝒳 → ℝ) : ℝ :=
  empiricalMean n O (psiB m g) / empiricalMean n O (psiA m r)

/-- Definitional equality for `drmlEst`. -/
theorem drmlEst_def {𝒳 : Type*} (n : ℕ) (O : Fin n → Obs 𝒳) (m r g : Bool → 𝒳 → ℝ) :
    drmlEst n O m r g = empiricalMean n O (psiB m g) / empiricalMean n O (psiA m r) := by rfl

/-- DRML asymptotic variance estimator
$\widehat{\sigma}^2 =
\frac{\mathbb{P}_n(\psi_{b,\widehat{\eta}} - \widehat{\varphi}\psi_{a,\widehat{\eta}})^2}
{\mathbb{P}_n^2(\psi_{a,\widehat{\eta}})}$ (line 191). -/
noncomputable def drmlVarEst {𝒳 : Type*} (n : ℕ) (O : Fin n → Obs 𝒳)
    (m r g : Bool → 𝒳 → ℝ) : ℝ :=
  empiricalMean n O (fun o ↦ (psiB m g o - drmlEst n O m r g * psiA m r o) ^ 2) /
    (empiricalMean n O (psiA m r)) ^ 2

/-- Definitional equality for `drmlVarEst`. -/
theorem drmlVarEst_def {𝒳 : Type*} (n : ℕ) (O : Fin n → Obs 𝒳) (m r g : Bool → 𝒳 → ℝ) :
    drmlVarEst n O m r g =
      empiricalMean n O (fun o ↦ (psiB m g o - drmlEst n O m r g * psiA m r o) ^ 2) /
        (empiricalMean n O (psiA m r)) ^ 2 := by rfl

/-- Nonnegativity of `drmlVarEst`. -/
theorem drmlVarEst_nonneg {𝒳 : Type*} (n : ℕ) (O : Fin n → Obs 𝒳) (m r g : Bool → 𝒳 → ℝ) :
    0 ≤ drmlVarEst n O m r g := by
  rw [drmlVarEst_def, empiricalMean_def]
  refine div_nonneg ?_ (sq_nonneg _)
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Asymptotic variance $\sigma^2_P = \int (\varphi^1_P(o))^2\, dP$ of the nonparametric influence
function (Equation (11), line 445). -/
noncomputable def asympVar {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure (Obs 𝒳))
    (m r g : Bool → 𝒳 → ℝ) : ℝ :=
  ∫ o, (nonparamInfluenceFn P m r g o) ^ 2 ∂P

/-- Definitional equality for `asympVar`. -/
theorem asympVar_def {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure (Obs 𝒳))
    (m r g : Bool → 𝒳 → ℝ) :
    asympVar P m r g = ∫ o, (nonparamInfluenceFn P m r g o) ^ 2 ∂P := by rfl

/-- Nonnegativity of `asympVar`. -/
theorem asympVar_nonneg {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure (Obs 𝒳))
    (m r g : Bool → 𝒳 → ℝ) :
    0 ≤ asympVar P m r g :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Ratio formula
$\sigma^2_P = \frac{E_P\{\psi_{b,\eta_P} - \varphi(P)\psi_{a,\eta_P}\}^2}{E_P^2\psi_{a,\eta_P}}$
from Equation (11) (line 445). -/
theorem asympVar_eq_div {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure (Obs 𝒳)}
    [IsProbabilityMeasure P] {m r g : Bool → 𝒳 → ℝ} {c_m : ℝ}
    (hnuis : IsTrueNuisance P m r g) (hc_pos : 0 < c_m)
    (hm_pos : ∀ z, ∀ᵐ o ∂P, c_m ≤ m z (covariate o))
    (hr_int : ∀ z, Integrable (fun o : Obs 𝒳 ↦ r z (covariate o)) P) :
    asympVar P m r g =
      (∫ o, (psiB m g o - lateFunctional P r g * psiA m r o) ^ 2 ∂P) /
        (∫ o, psiA m r o ∂P) ^ 2 := by
  rw [asympVar_def, integral_psiA_true_eq hnuis hc_pos hm_pos hr_int]
  simp only [nonparamInfluenceFn_def, div_pow, integral_div]

/-- Wald confidence interval
$W_n = [\widehat{\varphi} - z(\widehat{\sigma}/\sqrt{n}),\;
\widehat{\varphi} + z(\widehat{\sigma}/\sqrt{n})]$
based on the DRML estimator $\widehat{\varphi}$ and standard error $\widehat{\sigma}/\sqrt{n}$
(line 201). -/
noncomputable def waldInterval {𝒳 : Type*} (n : ℕ) (O : Fin n → Obs 𝒳)
    (m r g : Bool → 𝒳 → ℝ) (z : ℝ) : Set ℝ :=
  Set.Icc
    (drmlEst n O m r g - z * (Real.sqrt (drmlVarEst n O m r g) / Real.sqrt n))
    (drmlEst n O m r g + z * (Real.sqrt (drmlVarEst n O m r g) / Real.sqrt n))

/-- Definitional equality for `waldInterval`. -/
theorem waldInterval_def {𝒳 : Type*} (n : ℕ) (O : Fin n → Obs 𝒳)
    (m r g : Bool → 𝒳 → ℝ) (z : ℝ) :
    waldInterval n O m r g z =
      Set.Icc
        (drmlEst n O m r g - z * (Real.sqrt (drmlVarEst n O m r g) / Real.sqrt n))
        (drmlEst n O m r g + z * (Real.sqrt (drmlVarEst n O m r g) / Real.sqrt n)) := by rfl

/-- Membership characterization for `waldInterval`. -/
@[grind =]
theorem mem_waldInterval_iff {𝒳 : Type*} {n : ℕ} {O : Fin n → Obs 𝒳}
    {m r g : Bool → 𝒳 → ℝ} {z θ : ℝ} :
    θ ∈ waldInterval n O m r g z ↔
      drmlEst n O m r g - z * (Real.sqrt (drmlVarEst n O m r g) / Real.sqrt n) ≤ θ ∧
        θ ≤ drmlEst n O m r g + z * (Real.sqrt (drmlVarEst n O m r g) / Real.sqrt n) :=
  Iff.rfl

/-- Diameter of `waldInterval` when $z \ge 0$. -/
theorem diam_waldInterval_eq {𝒳 : Type*} (n : ℕ) (O : Fin n → Obs 𝒳)
    (m r g : Bool → 𝒳 → ℝ) {z : ℝ} (hz : 0 ≤ z) :
    Metric.diam (waldInterval n O m r g z) =
      2 * z * (Real.sqrt (drmlVarEst n O m r g) / Real.sqrt n) := by
  have hrad : 0 ≤ z * (Real.sqrt (drmlVarEst n O m r g) / Real.sqrt n) :=
    mul_nonneg hz (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [waldInterval_def, Real.diam_Icc (by linarith)]
  ring

/-- Convergence in probability to zero ($V_n = o_{P_n}(1)$, line 194): for every $\varepsilon > 0$,
$P_n(\{|V_n| > \varepsilon\}) \to 0$ as $n \to \infty$. -/
def TendstoInProb {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) (V : (n : ℕ) → Ω n → ℝ) : Prop :=
  ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε < |V n ω|}) atTop (𝓝 0)

/-- Definitional equality for `TendstoInProb`. -/
theorem tendstoInProb_def {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) (V : (n : ℕ) → Ω n → ℝ) :
    TendstoInProb P V =
      ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε < |V n ω|}) atTop (𝓝 0) := by rfl

/-- Characterization of `TendstoInProb`. -/
@[grind =]
theorem tendstoInProb_iff {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} {V : (n : ℕ) → Ω n → ℝ} :
    TendstoInProb P V ↔
      ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε < |V n ω|}) atTop (𝓝 0) := by exact Iff.rfl

/-- Stochastic boundedness ($V_n = O_{P_n}(1)$): defined via `ProbabilityTheory.IsBigOProb` against
the constant sequence `1`. -/
abbrev IsBigOProb {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) (V : (n : ℕ) → Ω n → ℝ) : Prop :=
  ProbabilityTheory.IsBigOProb P V (fun _ _ ↦ 1)

/-- Definitional equality for `IsBigOProb`. -/
theorem isBigOProb_def {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) (V : (n : ℕ) → Ω n → ℝ) :
    IsBigOProb P V = ProbabilityTheory.IsBigOProb P V (fun _ _ ↦ 1) := by rfl

/-- Characterization of `IsBigOProb`. -/
@[grind =]
theorem isBigOProb_iff {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} {V : (n : ℕ) → Ω n → ℝ} :
    IsBigOProb P V ↔
      ∀ ε > 0, ∃ M > 0, ∃ N : ℕ, ∀ n ≥ N, (P n).real {ω | M < |V n ω|} < ε := by
  rw [isBigOProb_def, ProbabilityTheory.isBigOProb_def]
  constructor
  · intro h ε hε
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ0 : 0 < δ := lt_min (half_pos hε) one_half_pos
    have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    obtain ⟨N, M, hM, hN⟩ := h δ hδ0 hδ1
    refine ⟨M, hM, N + 1, fun n hn ↦ ?_⟩
    have htail : (P n).real {ω | M * |(1 : ℝ)| < |V n ω|} < δ := hN n (Nat.lt_of_succ_le hn)
    simp only [abs_one, mul_one] at htail
    exact htail.trans hδε
  · intro h δ hδ0 _
    obtain ⟨M, hM, N, hN⟩ := h δ hδ0
    refine ⟨N, M, hM, fun n hn ↦ ?_⟩
    simpa only [abs_one, mul_one] using hN n hn.le

end FixedLawDefs

/-! ### Stochastic Order Calculus ($o_{P_n}(1)$ and $O_{P_n}(1)$) -/

section StochasticCalculus

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]

private lemma measureReal_union_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (A B : Set α) :
    μ.real (A ∪ B) ≤ μ.real A + μ.real B := by
  have h1 := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ A, measure_ne_top μ B⟩) (measure_union_le A B)
  rwa [ENNReal.toReal_add (measure_ne_top μ A) (measure_ne_top μ B)] at h1

private lemma one_sub_measureReal_le_compl {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (A : Set α) :
    1 - μ.real A ≤ μ.real Aᶜ := by
  have huniv : (1 : ℝ) = μ.real (A ∪ Aᶜ) := by rw [Set.union_compl_self, probReal_univ]
  have hle := measureReal_union_le μ A Aᶜ
  rw [← huniv] at hle
  exact sub_le_iff_le_add'.mpr hle

private lemma measureReal_le_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (A : Set α) :
    μ.real A ≤ 1 := by
  calc μ.real A ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ A)
    _ = 1 := probReal_univ

private lemma tendsto_measureReal_zero_of_subset (V W : (n : ℕ) → Ω n → ℝ) (ε δ : ℝ)
    (hW : Tendsto (fun n ↦ (P n).real {ω | δ < |W n ω|}) atTop (𝓝 0))
    (hsub : ∀ᶠ n in atTop, {ω | ε < |V n ω|} ⊆ {ω | δ < |W n ω|}) :
    Tendsto (fun n ↦ (P n).real {ω | ε < |V n ω|}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hW
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hsub] with n hn
  exact measureReal_mono hn

/-- Pointwise absolute domination implies convergence in probability to zero. -/
theorem tendstoInProb_of_abs_le {U W : (n : ℕ) → Ω n → ℝ}
    (hW : TendstoInProb P W) (hle : ∀ n ω, |U n ω| ≤ W n ω) :
    TendstoInProb P U := by
  intro ε hε
  refine tendsto_measureReal_zero_of_subset U W ε ε (hW ε hε) ?_
  refine Eventually.of_forall fun n ω hω ↦ ?_
  simp only [mem_ofPred_eq] at hω ⊢
  exact hω.trans_le ((hle n ω).trans (le_abs_self _))

/-- Sum of two $o_{P_n}(1)$ sequences is $o_{P_n}(1)$. -/
theorem TendstoInProb.add {V W : (n : ℕ) → Ω n → ℝ}
    (hV : TendstoInProb P V) (hW : TendstoInProb P W) :
    TendstoInProb P (fun n ω ↦ V n ω + W n ω) := by
  intro ε hε
  have hsum : Tendsto (fun n ↦
      (P n).real {ω | ε / 2 < |V n ω|} + (P n).real {ω | ε / 2 < |W n ω|}) atTop (𝓝 0) := by
    simpa using (hV (ε / 2) (half_pos hε)).add (hW (ε / 2) (half_pos hε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
  have hsub : {ω | ε < |V n ω + W n ω|} ⊆
      {ω | ε / 2 < |V n ω|} ∪ {ω | ε / 2 < |W n ω|} := by
    intro ω hω
    simp only [mem_ofPred_eq, mem_union] at hω ⊢
    by_contra hnot
    push Not at hnot
    linarith [abs_add_le (V n ω) (W n ω)]
  exact (measureReal_mono hsub).trans (measureReal_union_le (P n) _ _)

omit [∀ n, IsFiniteMeasure (P n)] in
/-- Negation of an $o_{P_n}(1)$ sequence is $o_{P_n}(1)$. -/
theorem TendstoInProb.neg {V : (n : ℕ) → Ω n → ℝ} (hV : TendstoInProb P V) :
    TendstoInProb P (fun n ω ↦ -V n ω) := by
  intro ε hε
  simpa [abs_neg] using hV ε hε

/-- Difference of two $o_{P_n}(1)$ sequences is $o_{P_n}(1)$. -/
theorem TendstoInProb.sub {V W : (n : ℕ) → Ω n → ℝ}
    (hV : TendstoInProb P V) (hW : TendstoInProb P W) :
    TendstoInProb P (fun n ω ↦ V n ω - W n ω) := by
  simpa [sub_eq_add_neg] using hV.add hW.neg

/-- Constant scalar multiple of an $o_{P_n}(1)$ sequence is $o_{P_n}(1)$. -/
theorem TendstoInProb.const_mul {V : (n : ℕ) → Ω n → ℝ} (c : ℝ)
    (hV : TendstoInProb P V) :
    TendstoInProb P (fun n ω ↦ c * V n ω) := by
  intro ε hε
  by_cases hc : c = 0
  · subst hc; simp [hε.not_gt]
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    refine tendsto_measureReal_zero_of_subset _ V ε (ε / |c|)
      (hV (ε / |c|) (div_pos hε hc_pos)) ?_
    refine Eventually.of_forall fun n ω hω ↦ ?_
    simp only [mem_ofPred_eq, abs_mul] at hω ⊢
    exact (div_lt_iff₀' hc_pos).mpr hω

/-- Slutsky product rule: if $V_n - a = o_{P_n}(1)$ and $W_n - b = o_{P_n}(1)$, then
$V_n W_n - ab = o_{P_n}(1)$. -/
theorem TendstoInProb.mul_const_limit {V W : (n : ℕ) → Ω n → ℝ} {a b : ℝ}
    (hV : TendstoInProb P (fun n ω ↦ V n ω - a))
    (hW : TendstoInProb P (fun n ω ↦ W n ω - b)) :
    TendstoInProb P (fun n ω ↦ V n ω * W n ω - a * b) := by
  have h1 : TendstoInProb P (fun n ω ↦ (V n ω - a) * (W n ω - b)) := by
    intro ε hε
    have hsum : Tendsto (fun n ↦
        (P n).real {ω | Real.sqrt ε < |V n ω - a|} +
          (P n).real {ω | Real.sqrt ε < |W n ω - b|}) atTop (𝓝 0) := by
      simpa using (hV (Real.sqrt ε) (Real.sqrt_pos.mpr hε)).add
        (hW (Real.sqrt ε) (Real.sqrt_pos.mpr hε))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
    have hsub : {ω | ε < |(V n ω - a) * (W n ω - b)|} ⊆
        {ω | Real.sqrt ε < |V n ω - a|} ∪ {ω | Real.sqrt ε < |W n ω - b|} := by
      intro ω hω
      simp only [mem_ofPred_eq, mem_union, abs_mul] at hω ⊢
      by_contra hnot
      push Not at hnot
      have hprod : |V n ω - a| * |W n ω - b| ≤ Real.sqrt ε * Real.sqrt ε :=
        mul_le_mul hnot.1 hnot.2 (abs_nonneg _) (Real.sqrt_nonneg _)
      rw [Real.mul_self_sqrt hε.le] at hprod
      linarith
    exact (measureReal_mono hsub).trans (measureReal_union_le (P n) _ _)
  have hdecomp : (fun n ω ↦ V n ω * W n ω - a * b) =
      fun n ω ↦ (V n ω - a) * (W n ω - b) + b * (V n ω - a) + a * (W n ω - b) := by
    ext n ω; ring
  rw [hdecomp]
  exact (h1.add (hV.const_mul b)).add (hW.const_mul a)

/-- Continuous mapping for squaring: if $V_n - a = o_{P_n}(1)$, then $V_n^2 - a^2 = o_{P_n}(1)$. -/
theorem TendstoInProb.sq_const_limit {V : (n : ℕ) → Ω n → ℝ} {a : ℝ}
    (hV : TendstoInProb P (fun n ω ↦ V n ω - a)) :
    TendstoInProb P (fun n ω ↦ (V n ω) ^ 2 - a ^ 2) := by
  simpa [sq] using hV.mul_const_limit hV

/-- Continuous mapping for inversion: if $V_n - b = o_{P_n}(1)$ and $b \ne 0$, then
$V_n^{-1} - b^{-1} = o_{P_n}(1)$. -/
theorem TendstoInProb.inv_const_limit {V : (n : ℕ) → Ω n → ℝ} {b : ℝ} (hb : b ≠ 0)
    (hV : TendstoInProb P (fun n ω ↦ V n ω - b)) :
    TendstoInProb P (fun n ω ↦ (V n ω)⁻¹ - b⁻¹) := by
  intro ε hε
  have hb_pos : 0 < |b| := abs_pos.mpr hb
  let δ := min (|b| / 2) (ε * |b| ^ 2 / 2)
  have hδ : 0 < δ := lt_min (half_pos hb_pos) (by positivity)
  refine tendsto_measureReal_zero_of_subset _ (fun n ω ↦ V n ω - b) ε δ (hV δ hδ) ?_
  refine Eventually.of_forall fun n ω hω ↦ ?_
  simp only [mem_ofPred_eq] at hω ⊢
  by_contra hnot
  push Not at hnot
  have h1 : |V n ω - b| ≤ |b| / 2 := hnot.trans (min_le_left _ _)
  have h2 : |V n ω - b| ≤ ε * |b| ^ 2 / 2 := hnot.trans (min_le_right _ _)
  have hV_ge : |b| / 2 ≤ |V n ω| := by
    have htri : |b| ≤ |V n ω| + |V n ω - b| := by
      calc |b| = |V n ω - (V n ω - b)| := by ring_nf
        _ ≤ |V n ω| + |V n ω - b| := abs_sub _ _
    linarith
  have hV_pos : 0 < |V n ω| := lt_of_lt_of_le (half_pos hb_pos) hV_ge
  have hdiff : |(V n ω)⁻¹ - b⁻¹| = |V n ω - b| / (|V n ω| * |b|) := by
    rw [inv_sub_inv (abs_pos.mp hV_pos) hb, abs_div, abs_sub_comm, abs_mul]
  rw [hdiff, lt_div_iff₀ (mul_pos hV_pos hb_pos)] at hω
  have hprod_ge : |b| ^ 2 / 2 ≤ |V n ω| * |b| := by
    calc |b| ^ 2 / 2 = (|b| / 2) * |b| := by ring
      _ ≤ |V n ω| * |b| := mul_le_mul_of_nonneg_right hV_ge hb_pos.le
  have hmul : ε * (|b| ^ 2 / 2) ≤ ε * (|V n ω| * |b|) :=
    mul_le_mul_of_nonneg_left hprod_ge hε.le
  linarith

/-- Slutsky quotient rule: if $V_n - a = o_{P_n}(1)$, $W_n - b = o_{P_n}(1)$, and $b \ne 0$, then
$V_n / W_n - a / b = o_{P_n}(1)$. -/
theorem TendstoInProb.div_const_limit {V W : (n : ℕ) → Ω n → ℝ} {a b : ℝ} (hb : b ≠ 0)
    (hV : TendstoInProb P (fun n ω ↦ V n ω - a))
    (hW : TendstoInProb P (fun n ω ↦ W n ω - b)) :
    TendstoInProb P (fun n ω ↦ V n ω / W n ω - a / b) := by
  simpa [div_eq_mul_inv] using hV.mul_const_limit (hW.inv_const_limit hb)

/-- Continuous mapping for square roots: if $V_n - a = o_{P_n}(1)$ and $a \ge 0$, then
$\sqrt{V_n} - \sqrt{a} = o_{P_n}(1)$. -/
theorem TendstoInProb.sqrt_const_limit {V : (n : ℕ) → Ω n → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hV : TendstoInProb P (fun n ω ↦ V n ω - a)) :
    TendstoInProb P (fun n ω ↦ Real.sqrt (V n ω) - Real.sqrt a) := by
  intro ε hε
  by_cases ha0 : a = 0
  · subst ha0
    simp only [sub_zero, Real.sqrt_zero] at hV ⊢
    refine tendsto_measureReal_zero_of_subset _ V ε (ε ^ 2) (hV (ε ^ 2) (sq_pos_of_pos hε)) ?_
    refine Eventually.of_forall fun n ω hω ↦ ?_
    simp only [mem_ofPred_eq] at hω ⊢
    have hV_pos : 0 < V n ω := by
      by_contra hle; push Not at hle
      rw [Real.sqrt_eq_zero_of_nonpos hle, abs_zero] at hω; linarith
    rw [abs_of_pos (Real.sqrt_pos.mpr hV_pos)] at hω
    rw [abs_of_pos hV_pos]
    calc ε ^ 2 < (Real.sqrt (V n ω)) ^ 2 := sq_lt_sq.mpr (by
          rw [abs_of_pos hε, abs_of_pos (Real.sqrt_pos.mpr hV_pos)]; exact hω)
      _ = V n ω := Real.sq_sqrt hV_pos.le
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hsqrt_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
    refine tendsto_measureReal_zero_of_subset _ (fun n ω ↦ V n ω - a) ε (ε * Real.sqrt a)
      (hV (ε * Real.sqrt a) (mul_pos hε hsqrt_pos)) ?_
    refine Eventually.of_forall fun n ω hω ↦ ?_
    simp only [mem_ofPred_eq] at hω ⊢
    have hdiff : |Real.sqrt (V n ω) - Real.sqrt a| * Real.sqrt a ≤ |V n ω - a| := by
      by_cases hV0 : V n ω ≤ 0
      · rw [Real.sqrt_eq_zero_of_nonpos hV0, zero_sub, abs_neg, abs_of_pos hsqrt_pos,
          Real.mul_self_sqrt ha, abs_of_neg (by linarith)]
        linarith
      · push Not at hV0
        have hsq : (Real.sqrt (V n ω) - Real.sqrt a) * (Real.sqrt (V n ω) + Real.sqrt a) =
            V n ω - a := by
          nlinarith [Real.sq_sqrt hV0.le, Real.sq_sqrt ha]
        have habs : |V n ω - a| =
            |Real.sqrt (V n ω) - Real.sqrt a| * (Real.sqrt (V n ω) + Real.sqrt a) := by
          rw [← hsq, abs_mul, abs_of_pos (add_pos (Real.sqrt_pos.mpr hV0) hsqrt_pos)]
        rw [habs]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (abs_nonneg _)
    exact (mul_lt_mul_of_pos_right hω hsqrt_pos).trans_le hdiff

/-- Convergence in probability to a constant implies $V_n = O_{P_n}(1)$. -/
theorem TendstoInProb.isBigOProb_of_sub_const {V : (n : ℕ) → Ω n → ℝ} (c : ℝ)
    (hV : TendstoInProb P (fun n ω ↦ V n ω - c)) :
    IsBigOProb P V := by
  rw [isBigOProb_iff]
  intro ε hε
  refine ⟨|c| + 1, by positivity, ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hV 1 zero_lt_one) ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have hdist : (P n).real {ω | 1 < |V n ω - c|} < ε := by
    have hd := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hd
  have hsub : {ω | |c| + 1 < |V n ω|} ⊆ {ω | 1 < |V n ω - c|} := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω ⊢
    have htri : |V n ω| ≤ |V n ω - c| + |c| := by
      calc |V n ω| = |(V n ω - c) + c| := by ring_nf
        _ ≤ |V n ω - c| + |c| := abs_add_le _ _
    linarith
  exact (measureReal_mono hsub).trans_lt hdist

/-- Sum of two $O_{P_n}(1)$ sequences is $O_{P_n}(1)$. -/
theorem IsBigOProb.add {V W : (n : ℕ) → Ω n → ℝ}
    (hV : IsBigOProb P V) (hW : IsBigOProb P W) :
    IsBigOProb P (fun n ω ↦ V n ω + W n ω) :=
  ProbabilityTheory.IsBigOProb.add hV hW

omit [∀ n, IsFiniteMeasure (P n)] in
/-- Negation of an $O_{P_n}(1)$ sequence is $O_{P_n}(1)$. -/
theorem IsBigOProb.neg {V : (n : ℕ) → Ω n → ℝ} (hV : IsBigOProb P V) :
    IsBigOProb P (fun n ω ↦ -V n ω) :=
  ProbabilityTheory.IsBigOProb.neg_left hV

/-- Difference of two $O_{P_n}(1)$ sequences is $O_{P_n}(1)$. -/
theorem IsBigOProb.sub {V W : (n : ℕ) → Ω n → ℝ}
    (hV : IsBigOProb P V) (hW : IsBigOProb P W) :
    IsBigOProb P (fun n ω ↦ V n ω - W n ω) :=
  ProbabilityTheory.IsBigOProb.sub hV hW

/-- Scaling an $O_{P_n}(1)$ sequence by $n^{-1}$ produces an $o_{P_n}(1)$ sequence. -/
theorem IsBigOProb.inv_nat_mul_tendstoInProb {V : (n : ℕ) → Ω n → ℝ}
    (hV : IsBigOProb P V) :
    TendstoInProb P (fun n ω ↦ (n : ℝ)⁻¹ * V n ω) := by
  rw [isBigOProb_iff] at hV
  intro δ hδ
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM, N₀, hN₀⟩ := hV ε hε
  refine ⟨max N₀ (Nat.ceil (M / δ) + 1), fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hn_gt : M / δ < (n : ℝ) := by
    have h1 : (Nat.ceil (M / δ) : ℝ) + 1 ≤ n := by exact_mod_cast le_of_max_le_right hn
    linarith [Nat.le_ceil (M / δ)]
  have hn_pos : (0 : ℝ) < n := (div_pos hM hδ).trans hn_gt
  have hsub : {ω | δ < |(n : ℝ)⁻¹ * V n ω|} ⊆ {ω | M < |V n ω|} := by
    intro ω hω
    simp only [mem_ofPred_eq, abs_mul, abs_inv,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ n)] at hω ⊢
    rw [inv_mul_eq_div, lt_div_iff₀ hn_pos] at hω
    have := (div_lt_iff₀ hδ).mp hn_gt
    linarith
  exact (measureReal_mono hsub).trans_lt (hN₀ n (le_of_max_le_left hn))

/-- Scaling an $O_{P_n}(1)$ sequence by $n^{-1/2}$ produces an $o_{P_n}(1)$ sequence. -/
theorem IsBigOProb.inv_sqrt_nat_mul_tendstoInProb {V : (n : ℕ) → Ω n → ℝ}
    (hV : IsBigOProb P V) :
    TendstoInProb P (fun n ω ↦ (Real.sqrt n)⁻¹ * V n ω) := by
  rw [isBigOProb_iff] at hV
  intro δ hδ
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM, N₀, hN₀⟩ := hV ε hε
  refine ⟨max N₀ (Nat.ceil ((M / δ) ^ 2) + 1), fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hn_gt : (M / δ) ^ 2 < (n : ℝ) := by
    have h1 : (Nat.ceil ((M / δ) ^ 2) : ℝ) + 1 ≤ n := by exact_mod_cast le_of_max_le_right hn
    linarith [Nat.le_ceil ((M / δ) ^ 2)]
  have hsqrt_gt : M / δ < Real.sqrt n := by
    rw [← Real.sqrt_sq (div_nonneg hM.le hδ.le)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hn_gt
  have hsqrt_pos : 0 < Real.sqrt n := (div_pos hM hδ).trans hsqrt_gt
  have hsub : {ω | δ < |(Real.sqrt n)⁻¹ * V n ω|} ⊆ {ω | M < |V n ω|} := by
    intro ω hω
    simp only [mem_ofPred_eq, abs_mul, abs_inv, abs_of_nonneg (Real.sqrt_nonneg n)] at hω ⊢
    rw [inv_mul_eq_div, lt_div_iff₀ hsqrt_pos] at hω
    have := (div_lt_iff₀ hδ).mp hsqrt_gt
    linarith
  exact (measureReal_mono hsub).trans_lt (hN₀ n (le_of_max_le_left hn))

/-- If $V_n - c = o_{P_n}(1)$ with $c > 0$, then $P_n\{V_n \le 0\} \to 0$ and
$P_n\{V_n > 0\} \to 1$. -/
theorem tendsto_measureReal_gt_of_pos [∀ n, IsProbabilityMeasure (P n)]
    (V : (n : ℕ) → Ω n → ℝ) {c : ℝ}
    (hc : 0 < c) (hV : TendstoInProb P (fun n ω ↦ V n ω - c)) :
    Tendsto (fun n ↦ (P n).real {ω | 0 < V n ω}ᶜ) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (P n).real {ω | 0 < V n ω}) atTop (𝓝 1) := by
  have hcomp : Tendsto (fun n ↦ (P n).real {ω | 0 < V n ω}ᶜ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hV (c / 2) (half_pos hc)) (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    refine Eventually.of_forall fun n ↦ measureReal_mono fun ω hω ↦ ?_
    simp only [mem_compl_iff, mem_ofPred_eq, not_lt] at hω ⊢
    rw [abs_of_neg (by linarith)]
    linarith
  refine ⟨hcomp, tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hcomp) tendsto_const_nhds
    (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ measureReal_le_one (P n) _)⟩
  linarith [one_sub_measureReal_le_compl (P n) {ω : Ω n | 0 < V n ω}]

/-- If $P_n(A_n^c) \to 0$ and $P_n(B_n^c) \to 0$, then $P_n((A_n \cap B_n)^c) \to 0$ and
$P_n(A_n \cap B_n) \to 1$. -/
theorem tendsto_measureReal_and_eq_one [∀ n, IsProbabilityMeasure (P n)]
    (A B : (n : ℕ) → Set (Ω n))
    (hA : Tendsto (fun n ↦ (P n).real (A n)ᶜ) atTop (𝓝 0))
    (hB : Tendsto (fun n ↦ (P n).real (B n)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n).real (A n ∩ B n)ᶜ) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (P n).real (A n ∩ B n)) atTop (𝓝 1) := by
  have hcomp : Tendsto (fun n ↦ (P n).real (A n ∩ B n)ᶜ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hA.add hB) (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
    rw [Set.compl_inter]
    exact measureReal_union_le (P n) _ _
  refine ⟨hcomp, tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hcomp) tendsto_const_nhds
    (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ measureReal_le_one (P n) _)⟩
  rw [← Set.compl_inter]
  linarith [one_sub_measureReal_le_compl (P n) (A n ∩ B n)]

end StochasticCalculus

end Papers.arxiv_2506_10449

end
