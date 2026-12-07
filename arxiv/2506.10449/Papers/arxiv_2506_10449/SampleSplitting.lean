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

public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2506_10449.StochasticOrder

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Sample-Splitting Weak Law and DRML Estimator Consistency

This module formalizes the sample-splitting moment convergence and consistency of the DRML point
and variance estimators in Section 4 (Equations (2)–(6), lines 173–194, and Appendix lines
375–381, 448) of Ezequiel Smucler, Ludovico Lanni, and David Masip, *"A note on the properties of
the confidence set for the local average treatment effect obtained by inverting the score test"*
(`arXiv:2506.10449`):

* `sampleSplit_psi_moments_tendstoInProb`: under independent auxiliary nuisance estimation
  (Equation (2)), almost-surely bounded outcomes (Equation (3)), uniform propensity positivity
  (Equation (4)), and $L^2(P_0)$ nuisance consistency (Equation (6)), the empirical first, second,
  and cross moments of $\psi_{a,\widehat{\eta}}$ and $\psi_{b,\widehat{\eta}}$ converge in
  probability to their population expectations under `P₀`.
* `drmlEst_tendstoInProb` and `drmlVarEst_tendstoInProb`: consistency
  $\widehat{\varphi}_n \xrightarrow{P_n} \varphi(P_0)$ and
  $\widehat{\sigma}_n^2 \xrightarrow{P_n} \sigma^2_{P_0}$ when $E_{P_0}\psi_{a,\eta_{P_0}} \ne 0$.

## Main declarations

* `Papers.arxiv_2506_10449.sampleSplit_psi_moments_tendstoInProb`.
* `Papers.arxiv_2506_10449.drmlEst_tendstoInProb`.
* `Papers.arxiv_2506_10449.drmlVarEst_tendstoInProb`.

## Source correspondence

* `scoreconfidence.tex` (`arXiv:2506.10449`):
  * Lines 173–188 (Equations (2)–(6)) and Appendix lines 375–381:
    `sampleSplit_psi_moments_tendstoInProb`.
  * Lines 189–193 and Appendix line 448 ($\widehat{\sigma}^2 \convP \sigma^2_P$):
    `drmlEst_tendstoInProb`, `drmlVarEst_tendstoInProb`.

## Formalization Notes

None in the sample-splitting consistency arguments.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2506_10449

/-! ### Sample-Splitting Chebyshev WLLN and Moment Consistency -/

section SampleSplitWLLN

private lemma measurable_outcome_obs {𝒳 : Type*} [MeasurableSpace 𝒳] :
    Measurable (outcome (𝒳 := 𝒳)) := by
  rw [show (outcome (𝒳 := 𝒳)) = Prod.fst from funext outcome_def]; exact measurable_fst

private lemma measurable_covariate_obs {𝒳 : Type*} [MeasurableSpace 𝒳] :
    Measurable (covariate (𝒳 := 𝒳)) := by
  rw [show (covariate (𝒳 := 𝒳)) = fun o ↦ o.2.2.2 from funext covariate_def]
  exact measurable_snd.comp (measurable_snd.comp measurable_snd)

private lemma measurable_instrument_obs' {𝒳 : Type*} [MeasurableSpace 𝒳] :
    Measurable (instrument (𝒳 := 𝒳)) := by
  rw [show (instrument (𝒳 := 𝒳)) = fun o ↦ if o.2.2.1 then 1 else 0 from
    funext instrument_def]
  exact Measurable.ite ((measurable_fst.comp (measurable_snd.comp measurable_snd))
    (MeasurableSet.singleton true)) measurable_const measurable_const

private lemma measurable_treatment_obs' {𝒳 : Type*} [MeasurableSpace 𝒳] :
    Measurable (treatment (𝒳 := 𝒳)) := by
  rw [show (treatment (𝒳 := 𝒳)) = fun o ↦ if o.2.1 then 1 else 0 from funext treatment_def]
  exact Measurable.ite ((measurable_fst.comp measurable_snd) (MeasurableSet.singleton true))
    measurable_const measurable_const

private lemma measurable_arm_eval {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω' : Type*}
    [MeasurableSpace Ω'] {f : Ω' → Bool → 𝒳 → ℝ}
    (hf : ∀ z, Measurable (fun p : Ω' × 𝒳 ↦ f p.1 z p.2)) :
    Measurable (fun q : Ω' × Obs 𝒳 ↦ f q.1 q.2.2.2.1 (covariate q.2)) := by
  have heq : (fun q : Ω' × Obs 𝒳 ↦ f q.1 q.2.2.2.1 (covariate q.2)) =
      fun q ↦ if q.2.2.2.1 then f q.1 true (covariate q.2) else f q.1 false (covariate q.2) := by
    ext ⟨ω, y, a, z, x⟩; cases z <;> rfl
  rw [heq]
  exact Measurable.ite
    ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
      (MeasurableSet.singleton true))
    ((hf true).comp (measurable_fst.prodMk (measurable_covariate_obs.comp measurable_snd)))
    ((hf false).comp (measurable_fst.prodMk (measurable_covariate_obs.comp measurable_snd)))

private lemma measurable_arm_obs {𝒳 : Type*} [MeasurableSpace 𝒳] {f : Bool → 𝒳 → ℝ}
    (hf : ∀ z, Measurable (f z)) :
    Measurable (fun o : Obs 𝒳 ↦ f o.2.2.1 (covariate o)) :=
  (measurable_arm_eval (Ω' := Unit) (f := fun _ z x ↦ f z x)
    fun z ↦ (hf z).comp measurable_snd).comp
    ((measurable_const (a := ())).prodMk measurable_id)

private lemma measurable_psiCore_joint {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω' : Type*}
    [MeasurableSpace Ω'] {m f : Ω' → Bool → 𝒳 → ℝ} {y : Obs 𝒳 → ℝ}
    (hy : Measurable y) (hm : ∀ z, Measurable (fun p : Ω' × 𝒳 ↦ m p.1 z p.2))
    (hf : ∀ z, Measurable (fun p : Ω' × 𝒳 ↦ f p.1 z p.2)) :
    Measurable (fun q : Ω' × Obs 𝒳 ↦
      instrumentSign q.2 / m q.1 q.2.2.2.1 (covariate q.2) *
        (y q.2 - f q.1 q.2.2.2.1 (covariate q.2)) +
        f q.1 true (covariate q.2) - f q.1 false (covariate q.2)) := by
  have hsign : Measurable (fun q : Ω' × Obs 𝒳 ↦ instrumentSign q.2) := by
    rw [show (fun q : Ω' × Obs 𝒳 ↦ instrumentSign q.2) =
        fun q ↦ if q.2.2.2.1 then (1 : ℝ) else -1 from
      funext fun q ↦ instrumentSign_def q.2]
    exact Measurable.ite ((measurable_fst.comp (measurable_snd.comp
      (measurable_snd.comp measurable_snd))) (MeasurableSet.singleton true))
      measurable_const measurable_const
  exact (((hsign.div (measurable_arm_eval hm)).mul
    ((hy.comp measurable_snd).sub (measurable_arm_eval hf))).add
    ((hf true).comp (measurable_fst.prodMk (measurable_covariate_obs.comp measurable_snd)))).sub
    ((hf false).comp (measurable_fst.prodMk (measurable_covariate_obs.comp measurable_snd)))

private lemma measurable_psiA_joint {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω' : Type*}
    [MeasurableSpace Ω'] {m r : Ω' → Bool → 𝒳 → ℝ}
    (hm : ∀ z, Measurable (fun p : Ω' × 𝒳 ↦ m p.1 z p.2))
    (hr : ∀ z, Measurable (fun p : Ω' × 𝒳 ↦ r p.1 z p.2)) :
    Measurable (fun q : Ω' × Obs 𝒳 ↦ psiA (m q.1) (r q.1) q.2) := by
  simpa only [psiA_def] using measurable_psiCore_joint measurable_treatment_obs' hm hr

private lemma measurable_psiB_joint {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω' : Type*}
    [MeasurableSpace Ω'] {m g : Ω' → Bool → 𝒳 → ℝ}
    (hm : ∀ z, Measurable (fun p : Ω' × 𝒳 ↦ m p.1 z p.2))
    (hg : ∀ z, Measurable (fun p : Ω' × 𝒳 ↦ g p.1 z p.2)) :
    Measurable (fun q : Ω' × Obs 𝒳 ↦ psiB (m q.1) (g q.1) q.2) := by
  simpa only [psiB_def] using measurable_psiCore_joint measurable_outcome_obs hm hg

private lemma sampleSplit_offDiag_integral_eq_zero
    {𝒳 : Type*} [MeasurableSpace 𝒳] {P₀ : Measure (Obs 𝒳)} [IsProbabilityMeasure P₀]
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {O : Ω → Fin n → Obs 𝒳} {ξ : Ω → Ξ}
    {S₀ : Set (Obs 𝒳)} (hS₀_ae : ∀ᵐ o ∂P₀, o ∈ S₀)
    {F : Ξ → Obs 𝒳 → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hF_meas : Measurable (Function.uncurry F)) (hF_bdd : ∀ u, ∀ o ∈ S₀, |F u o| ≤ B)
    (hF_int : ∀ u, Integrable (F u) P₀)
    (hμF_meas : Measurable (fun u ↦ ∫ o, F u o ∂P₀)) (hμF_bdd : ∀ u, |∫ o, F u o ∂P₀| ≤ B)
    (hO_meas : ∀ i : Fin n, Measurable (fun ω ↦ O ω i))
    (hO_ident : ∀ i : Fin n, P.map (fun ω ↦ O ω i) = P₀)
    (hO_indep : iIndepFun (fun i ω ↦ O ω i) P)
    (hξ_meas : Measurable ξ) (hSplit : IndepFun ξ O P) {i j : Fin n} (hij : i ≠ j) :
    ∫ ω, (F (ξ ω) (O ω i) - ∫ o, F (ξ ω) o ∂P₀) *
      (F (ξ ω) (O ω j) - ∫ o, F (ξ ω) o ∂P₀) ∂P = 0 := by
  let μF : Ξ → ℝ := fun u ↦ ∫ o, F u o ∂P₀
  let pair : Ω → Obs 𝒳 × Obs 𝒳 := fun ω ↦ (O ω i, O ω j)
  have hpair_meas : Measurable pair := (hO_meas i).prodMk (hO_meas j)
  have hpair_law : P.map pair = P₀.prod P₀ := by
    rw [((hO_indep.indepFun hij).map_prod_eq_prod_map_map
      (hO_meas i).aemeasurable (hO_meas j).aemeasurable), hO_ident i, hO_ident j]
  have hsplit_ij : IndepFun ξ pair P :=
    hSplit.comp measurable_id ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  have hjoint_law : P.map (fun ω ↦ (ξ ω, pair ω)) = (P.map ξ).prod (P₀.prod P₀) := by
    rw [hsplit_ij.map_prod_eq_prod_map_map hξ_meas.aemeasurable hpair_meas.aemeasurable, hpair_law]
  let Φ : Ξ × (Obs 𝒳 × Obs 𝒳) → ℝ :=
    fun q ↦ (F q.1 q.2.1 - μF q.1) * (F q.1 q.2.2 - μF q.1)
  have hΦ_meas : Measurable Φ :=
    ((hF_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).sub
      (hμF_meas.comp measurable_fst)).mul
      ((hF_meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).sub
        (hμF_meas.comp measurable_fst))
  have hS₀_prod : ∀ᵐ p ∂(P₀.prod P₀), p.1 ∈ S₀ ∧ p.2 ∈ S₀ :=
    (QuasiMeasurePreserving.ae measurePreserving_fst.quasiMeasurePreserving hS₀_ae).and
      (QuasiMeasurePreserving.ae measurePreserving_snd.quasiMeasurePreserving hS₀_ae)
  have hS₀_joint : ∀ᵐ q ∂((P.map ξ).prod (P₀.prod P₀)), q.2.1 ∈ S₀ ∧ q.2.2 ∈ S₀ :=
    QuasiMeasurePreserving.ae measurePreserving_snd.quasiMeasurePreserving hS₀_prod
  have hΦ_int : Integrable Φ ((P.map ξ).prod (P₀.prod P₀)) := by
    refine Integrable.of_bound hΦ_meas.aestronglyMeasurable ((2 * B) ^ 2) ?_
    filter_upwards [hS₀_joint] with q ⟨hq1, hq2⟩
    dsimp [Φ]; simp only [abs_mul, sq]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
    · linarith [abs_sub (F q.1 q.2.1) (μF q.1), hF_bdd q.1 q.2.1 hq1, hμF_bdd q.1]
    · linarith [abs_sub (F q.1 q.2.2) (μF q.1), hF_bdd q.1 q.2.2 hq2, hμF_bdd q.1]
  have hmap_int : ∫ ω, (F (ξ ω) (O ω i) - μF (ξ ω)) * (F (ξ ω) (O ω j) - μF (ξ ω)) ∂P =
      ∫ q, Φ q ∂((P.map ξ).prod (P₀.prod P₀)) := by
    rw [← hjoint_law,
      integral_map (hξ_meas.prodMk hpair_meas).aemeasurable hΦ_meas.aestronglyMeasurable]
  rw [hmap_int, integral_prod Φ hΦ_int]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun u ↦ ?_)
  have hinner_int : Integrable
      (fun p : Obs 𝒳 × Obs 𝒳 ↦ (F u p.1 - μF u) * (F u p.2 - μF u)) (P₀.prod P₀) := by
    refine Integrable.of_bound (((hF_meas.comp (measurable_const.prodMk measurable_fst)).sub
        measurable_const).mul ((hF_meas.comp (measurable_const.prodMk measurable_snd)).sub
        measurable_const)).aestronglyMeasurable ((2 * B) ^ 2) ?_
    filter_upwards [hS₀_prod] with p ⟨hp1, hp2⟩
    rw [Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul (by linarith [abs_sub (F u p.1) (μF u), hF_bdd u p.1 hp1, hμF_bdd u])
      (by linarith [abs_sub (F u p.2) (μF u), hF_bdd u p.2 hp2, hμF_bdd u])
      (abs_nonneg _) (by positivity)
  dsimp only
  rw [integral_prod _ hinner_int]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun _ ↦ ?_)
  simp only [Pi.zero_apply]; rw [integral_const_mul]
  have hzero : ∫ o₂, (F u o₂ - μF u) ∂P₀ = 0 := by
    rw [integral_sub (hF_int u) (integrable_const (μF u))]; simp [μF]
  rw [hzero, mul_zero]

private lemma integrable_sum_fin {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {n : ℕ} {f : Fin n → α → ℝ} (hf : ∀ i, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i : Fin n, f i x) μ := by
  induction n with
  | zero => simp
  | succ n ih => simp only [Fin.sum_univ_succ]; exact (hf 0).add (ih fun i ↦ hf i.succ)

private lemma integral_sum_fin {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {n : ℕ} {f : Fin n → α → ℝ} (hf : ∀ i, Integrable (f i) μ) :
    ∫ x, (∑ i : Fin n, f i x) ∂μ = ∑ i : Fin n, ∫ x, f i x ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Fin.sum_univ_succ]
    rw [integral_add (hf 0) (integrable_sum_fin fun i ↦ hf i.succ), ih fun i ↦ hf i.succ]

private lemma sampleSplit_empiricalMean_sub_condExp_tendstoInProb
    {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P₀ : Measure (Obs 𝒳)} [IsProbabilityMeasure P₀]
    {Ω Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ξ n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {O : (n : ℕ) → Ω n → Fin n → Obs 𝒳}
    {ξ : (n : ℕ) → Ω n → Ξ n}
    {S₀ : Set (Obs 𝒳)} (hS₀_meas : MeasurableSet S₀) (hS₀_ae : ∀ᵐ o ∂P₀, o ∈ S₀)
    {F : (n : ℕ) → Ξ n → Obs 𝒳 → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hF_meas : ∀ n, Measurable (Function.uncurry (F n)))
    (hF_bdd : ∀ n u, ∀ o ∈ S₀, |F n u o| ≤ B)
    (hO_meas : ∀ n (i : Fin n), Measurable (fun ω ↦ O n ω i))
    (hO_ident : ∀ n (i : Fin n), (P n).map (fun ω ↦ O n ω i) = P₀)
    (hO_indep : ∀ n, iIndepFun (fun i ω ↦ O n ω i) (P n))
    (hξ_meas : ∀ n, Measurable (ξ n))
    (hSplit : ∀ n, IndepFun (ξ n) (O n) (P n)) :
    TendstoInProb P (fun n ω ↦
      empiricalMean n (O n ω) (F n (ξ n ω)) - ∫ o, F n (ξ n ω) o ∂P₀) := by
  let μF : (n : ℕ) → Ξ n → ℝ := fun n u ↦ ∫ o, F n u o ∂P₀
  have hμF_meas (n : ℕ) : Measurable (μF n) :=
    (hF_meas n).stronglyMeasurable.integral_prod_right.measurable
  have hF_int (n : ℕ) (u : Ξ n) : Integrable (F n u) P₀ :=
    Integrable.of_bound ((hF_meas n).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable B
      (by filter_upwards [hS₀_ae] with o ho; simpa [Real.norm_eq_abs] using hF_bdd n u o ho)
  have hμF_bdd (n : ℕ) (u : Ξ n) : |μF n u| ≤ B := by
    refine abs_integral_le_integral_abs.trans ((integral_mono_ae (hF_int n u).abs
      (integrable_const B) ?_).trans_eq (by simp))
    filter_upwards [hS₀_ae] with o ho; exact hF_bdd n u o ho
  rw [tendstoInProb_iff]; intro ε hε
  have hbound (n : ℕ) (hn : 1 ≤ n) :
      (P n).real {ω | ε < |empiricalMean n (O n ω) (F n (ξ n ω)) - μF n (ξ n ω)|} ≤
        4 * B ^ 2 / (ε ^ 2 * n) := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
    let D : Fin n → Ω n → ℝ := fun i ω ↦ F n (ξ n ω) (O n ω i) - μF n (ξ n ω)
    have hD_meas (i : Fin n) : Measurable (D i) :=
      ((hF_meas n).comp ((hξ_meas n).prodMk (hO_meas n i))).sub ((hμF_meas n).comp (hξ_meas n))
    have hS₀_obs (i : Fin n) : ∀ᵐ ω ∂(P n), O n ω i ∈ S₀ := by
      rw [ae_iff]
      have hpre : {ω : Ω n | O n ω i ∉ S₀} = (fun ω ↦ O n ω i) ⁻¹' S₀ᶜ := rfl
      rw [hpre, ← Measure.map_apply (hO_meas n i) hS₀_meas.compl, hO_ident n i]
      exact ae_iff.mp hS₀_ae
    have hD_bdd (i : Fin n) : ∀ᵐ ω ∂(P n), |D i ω| ≤ 2 * B := by
      filter_upwards [hS₀_obs i] with ω hω; dsimp [D]
      linarith [abs_sub (F n (ξ n ω) (O n ω i)) (μF n (ξ n ω)),
        hF_bdd n (ξ n ω) (O n ω i) hω, hμF_bdd n (ξ n ω)]
    have hD_prod_int (i j : Fin n) : Integrable (fun ω ↦ D i ω * D j ω) (P n) := by
      refine Integrable.of_bound ((hD_meas i).mul (hD_meas j)).aestronglyMeasurable
        ((2 * B) ^ 2) ?_
      filter_upwards [hD_bdd i, hD_bdd j] with ω hi hj
      rw [Real.norm_eq_abs, abs_mul, sq]
      exact mul_le_mul hi hj (abs_nonneg _) (by positivity)
    have hdiag (i : Fin n) : ∫ ω, D i ω * D i ω ∂(P n) ≤ 4 * B ^ 2 := by
      calc ∫ ω, D i ω * D i ω ∂(P n) ≤ ∫ _, (2 * B) ^ 2 ∂(P n) := by
            refine integral_mono_ae (hD_prod_int i i) (integrable_const _) ?_
            filter_upwards [hD_bdd i] with ω hω
            rw [← sq]
            exact sq_le_sq.mpr (by rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * B)]; exact hω)
        _ = 4 * B ^ 2 := by simp; ring
    have hoff (i j : Fin n) (hij : i ≠ j) : ∫ ω, D i ω * D j ω ∂(P n) = 0 :=
      sampleSplit_offDiag_integral_eq_zero hS₀_ae hB (hF_meas n) (hF_bdd n) (hF_int n)
        (hμF_meas n) (hμF_bdd n) (hO_meas n) (hO_ident n) (hO_indep n) (hξ_meas n) (hSplit n) hij
    have hsq_eq (ω : Ω n) :
        (empiricalMean n (O n ω) (F n (ξ n ω)) - μF n (ξ n ω)) ^ 2 =
          (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, D i ω * D j ω := by
      have hdiff : empiricalMean n (O n ω) (F n (ξ n ω)) - μF n (ξ n ω) =
          (n : ℝ)⁻¹ * ∑ i : Fin n, D i ω := by
        dsimp [D]
        rw [empiricalMean_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
      rw [hdiff, mul_pow, sq (∑ i : Fin n, D i ω), Finset.sum_mul_sum]
    have hsec_mom :
        ∫ ω, (empiricalMean n (O n ω) (F n (ξ n ω)) - μF n (ξ n ω)) ^ 2 ∂(P n) ≤
          4 * B ^ 2 / n := by
      simp_rw [hsq_eq]
      rw [integral_const_mul,
        integral_sum_fin fun i ↦ integrable_sum_fin fun j ↦ hD_prod_int i j]
      simp_rw [integral_sum_fin fun j ↦ hD_prod_int _ j]
      have hrow (i : Fin n) : ∑ j : Fin n, ∫ ω, D i ω * D j ω ∂(P n) ≤ 4 * B ^ 2 := by
        rw [Finset.sum_eq_single i (fun j _ hji ↦ hoff i j hji.symm)
          (fun hi ↦ absurd (Finset.mem_univ i) hi)]
        exact hdiag i
      calc (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, ∫ ω, D i ω * D j ω ∂(P n)
        _ ≤ (n : ℝ)⁻¹ ^ 2 * ∑ _ : Fin n, (4 * B ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hrow i) (sq_nonneg _)
        _ = 4 * B ^ 2 / n := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hn_pos.ne']
    have hsq_int : Integrable
        (fun ω ↦ (empiricalMean n (O n ω) (F n (ξ n ω)) - μF n (ξ n ω)) ^ 2) (P n) := by
      simp_rw [hsq_eq]
      exact (integrable_sum_fin fun i ↦ integrable_sum_fin fun j ↦ hD_prod_int i j).const_mul _
    have hmark := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hsq_int (ε ^ 2)
    have hsub : {ω | ε < |empiricalMean n (O n ω) (F n (ξ n ω)) - μF n (ξ n ω)|} ⊆
        {ω | ε ^ 2 ≤ (empiricalMean n (O n ω) (F n (ξ n ω)) - μF n (ξ n ω)) ^ 2} := by
      intro ω hω
      have hlt : ε ^ 2 < |empiricalMean n (O n ω) (F n (ξ n ω)) - μF n (ξ n ω)| ^ 2 :=
        sq_lt_sq.mpr (by rwa [abs_of_pos hε, abs_abs])
      rw [sq_abs] at hlt; exact hlt.le
    have hmark_real : ε ^ 2 * (P n).real
        {ω | ε < |empiricalMean n (O n ω) (F n (ξ n ω)) - μF n (ξ n ω)|} ≤ 4 * B ^ 2 / n :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg ε)).trans (hmark.trans hsec_mom)
    rw [le_div_iff₀' (mul_pos (sq_pos_of_pos hε) hn_pos), mul_assoc]
    calc ε ^ 2 * ((n : ℝ) * (P n).real
          {ω | ε < |empiricalMean n (O n ω) (F n (ξ n ω)) - μF n (ξ n ω)|})
      _ = (n : ℝ) * (ε ^ 2 * (P n).real
          {ω | ε < |empiricalMean n (O n ω) (F n (ξ n ω)) - μF n (ξ n ω)|}) := by ring
      _ ≤ (n : ℝ) * (4 * B ^ 2 / n) := mul_le_mul_of_nonneg_left hmark_real hn_pos.le
      _ = 4 * B ^ 2 := mul_div_cancel₀ _ hn_pos.ne'
  have hlim : Tendsto (fun n : ℕ ↦ 4 * B ^ 2 / (ε ^ 2 * n)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (4 * B ^ 2 / ε ^ 2) * ((n : ℝ)⁻¹)) atTop
        (𝓝 ((4 * B ^ 2 / ε ^ 2) * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    refine (by simpa only [mul_zero] using h0 :
        Tendsto (fun n : ℕ ↦ (4 * B ^ 2 / ε ^ 2) * (n : ℝ)⁻¹) atTop (𝓝 0)).congr fun n ↦ by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact hbound n hn

private lemma integral_abs_le_sqrt_integral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {h : α → ℝ}
    (hh : Integrable h μ) (hh2 : Integrable (fun x ↦ (h x) ^ 2) μ) :
    ∫ x, |h x| ∂μ ≤ Real.sqrt (∫ x, (h x) ^ 2 ∂μ) := by
  let m := ∫ x, |h x| ∂μ
  have hm_nn : 0 ≤ m := integral_nonneg fun _ ↦ abs_nonneg _
  have heq : (fun x ↦ (|h x| - m) ^ 2) = fun x ↦ (h x) ^ 2 - 2 * m * |h x| + m ^ 2 := by
    ext x; rw [sub_sq, sq_abs]; ring
  have hnonneg : 0 ≤ ∫ x, (|h x| - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : ∫ x, (|h x| - m) ^ 2 ∂μ = ∫ x, (h x) ^ 2 ∂μ - m ^ 2 := by
    rw [heq, integral_add (f := fun x ↦ (h x) ^ 2 - 2 * m * |h x|) (g := fun _ ↦ m ^ 2)
        (hh2.sub (hh.abs.const_mul (2 * m))) (integrable_const _),
      integral_sub (f := fun x ↦ (h x) ^ 2) (g := fun x ↦ 2 * m * |h x|)
        hh2 (hh.abs.const_mul (2 * m)),
      integral_const_mul (2 * m) (fun x ↦ |h x|)]
    simp only [integral_const, probReal_univ, one_smul, m]
    ring
  change m ≤ Real.sqrt (∫ x, (h x) ^ 2 ∂μ)
  rw [← Real.sqrt_sq hm_nn]
  exact Real.sqrt_le_sqrt (by linarith)

private lemma ae_arm_le_of_ae_inst_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P₀ : Measure (Obs 𝒳)} [IsProbabilityMeasure P₀]
    {m₀ f : Bool → 𝒳 → ℝ} {c_m C : ℝ}
    (hm_meas : ∀ z, Measurable (m₀ z)) (hm_sum : ∀ x, m₀ true x + m₀ false x = 1)
    (hm_ce : P₀[instrument | covarSigma 𝒳] =ᵐ[P₀] fun o ↦ m₀ true (covariate o))
    (hc_m : 0 < c_m) (hm₀_pos : ∀ z, ∀ᵐ o ∂P₀, c_m ≤ m₀ z (covariate o))
    (hf_meas : ∀ z, Measurable (f z))
    (hf_ae : ∀ᵐ o ∂P₀, |f o.2.2.1 (covariate o)| ≤ C) (z : Bool) :
    ∀ᵐ o ∂P₀, |f z (covariate o)| ≤ C := by
  let S : Set (Obs 𝒳) := {o | C < |f z (covariate o)|}
  have hS_cov : MeasurableSet[covarSigma 𝒳] S :=
    ⟨{x : 𝒳 | C < |f z x|}, measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (hf_meas z)), rfl⟩
  have hS_meas : MeasurableSet S := covarSigma_le _ hS_cov
  have hm_int : Integrable (fun o : Obs 𝒳 ↦ m₀ z (covariate o)) P₀ := by
    refine Integrable.of_bound ((hm_meas z).comp measurable_covariate_obs).aestronglyMeasurable 1 ?_
    filter_upwards [hm₀_pos true, hm₀_pos false] with o h1 h0
    have hpos : 0 < m₀ z (covariate o) := by
      cases z with | false => exact hc_m.trans_le h0 | true => exact hc_m.trans_le h1
    rw [Real.norm_eq_abs, abs_of_pos hpos]
    cases z <;> linarith [hm_sum (covariate o), hc_m.trans_le h1, hc_m.trans_le h0]
  have hinst_int : Integrable (instrument (𝒳 := 𝒳)) P₀ :=
    Integrable.of_bound measurable_instrument_obs'.aestronglyMeasurable 1
      (Eventually.of_forall fun ⟨_, _, b, _⟩ ↦ by cases b <;> simp)
  have hset_zero : ∫ o in S, m₀ z (covariate o) ∂P₀ = 0 := by
    cases z
    · have hce_false :
          P₀[fun o : Obs 𝒳 ↦ 1 - instrument o | covarSigma 𝒳] =ᵐ[P₀]
            fun o ↦ m₀ false (covariate o) := by
        have hsub := condExp_sub (integrable_const (1 : ℝ)) hinst_int (covarSigma 𝒳)
        have hconst := condExp_const (μ := P₀) (m := covarSigma 𝒳) covarSigma_le (1 : ℝ)
        filter_upwards [hsub, hm_ce] with o ho1 ho2
        change P₀[(fun _ ↦ 1) - instrument | covarSigma 𝒳] o = _
        rw [ho1]; dsimp only [Pi.sub_apply]; rw [hconst, ho2]; linarith [hm_sum (covariate o)]
      calc ∫ o in S, m₀ false (covariate o) ∂P₀
        _ = ∫ o in S, P₀[fun o' : Obs 𝒳 ↦ 1 - instrument o' | covarSigma 𝒳] o ∂P₀ :=
            setIntegral_congr_ae hS_meas (hce_false.mono fun o ho _ ↦ ho.symm)
        _ = ∫ o in S, (1 - instrument o) ∂P₀ :=
            setIntegral_condExp covarSigma_le ((integrable_const 1).sub hinst_int) hS_cov
        _ = 0 := setIntegral_eq_zero_of_ae_eq_zero (by
            filter_upwards [hf_ae] with o ho hoS
            rcases o with ⟨_, _, b, x⟩; cases b
            · exact absurd (by simpa [S] using hoS : C < |f false x|)
                (not_lt.mpr (by simpa only [covariate_mk] using ho))
            · simp)
    · calc ∫ o in S, m₀ true (covariate o) ∂P₀
        _ = ∫ o in S, P₀[instrument | covarSigma 𝒳] o ∂P₀ :=
            setIntegral_congr_ae hS_meas (hm_ce.mono fun o ho _ ↦ ho.symm)
        _ = ∫ o in S, instrument o ∂P₀ := setIntegral_condExp covarSigma_le hinst_int hS_cov
        _ = 0 := setIntegral_eq_zero_of_ae_eq_zero (by
            filter_upwards [hf_ae] with o ho hoS
            rcases o with ⟨_, _, b, x⟩; cases b
            · simp
            · exact absurd (by simpa [S] using hoS : C < |f true x|)
                (not_lt.mpr (by simpa only [covariate_mk] using ho)))
  have hcm_le : c_m * P₀.real S ≤ 0 := calc
    c_m * P₀.real S = ∫ _ in S, c_m ∂P₀ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ o in S, m₀ z (covariate o) ∂P₀ :=
        setIntegral_mono_ae integrableOn_const hm_int.integrableOn (hm₀_pos z)
    _ = 0 := hset_zero
  have hS_zero : P₀ S = 0 :=
    (measureReal_eq_zero_iff).mp
      (le_antisymm (nonpos_of_mul_nonpos_right hcm_le hc_m) measureReal_nonneg)
  rw [ae_iff]; convert hS_zero using 2; ext o; simp [S]

private lemma ae_le_condExp_bound {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P₀ : Measure (Obs 𝒳)} [IsProbabilityMeasure P₀] {g : Obs 𝒳 → ℝ} {f : Bool → 𝒳 → ℝ} {C : ℝ}
    (hg_int : Integrable g P₀) (hg_bdd : ∀ᵐ o ∂P₀, |g o| ≤ C)
    (hf_ce : P₀[g | covarInstSigma 𝒳] =ᵐ[P₀] fun o ↦ f o.2.2.1 (covariate o)) :
    ∀ᵐ o ∂P₀, |f o.2.2.1 (covariate o)| ≤ C := by
  have h1 := abs_condExp_ae_le_condExp_abs (μ := P₀) (m := covarInstSigma 𝒳) g
  have h2 := condExp_mono hg_int.abs (integrable_const C) hg_bdd (m := covarInstSigma 𝒳)
  have hconst := condExp_const (μ := P₀) (m := covarInstSigma 𝒳) covarInstSigma_le C
  filter_upwards [hf_ce, h1, h2] with o ho_ce ho1 ho2
  rw [← ho_ce]; exact ho1.trans (ho2.trans (by rw [hconst]))

private lemma trueNuisance_ae_bounds {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P₀ : Measure (Obs 𝒳)} [IsProbabilityMeasure P₀]
    {m₀ r₀ g₀ : Bool → 𝒳 → ℝ} {c_m C_Y : ℝ}
    (hnuis : IsTrueNuisance P₀ m₀ r₀ g₀) (hc_m : 0 < c_m)
    (hm₀_pos : ∀ z, ∀ᵐ o ∂P₀, c_m ≤ m₀ z (covariate o))
    (hY_bdd : ∀ᵐ o ∂P₀, |outcome o| ≤ C_Y) :
    (0 ≤ C_Y) ∧
    (∀ z, ∀ᵐ o ∂P₀, |r₀ z (covariate o)| ≤ 1) ∧
    (∀ z, ∀ᵐ o ∂P₀, |g₀ z (covariate o)| ≤ C_Y) := by
  rw [isTrueNuisance_iff] at hnuis
  rcases hnuis with ⟨hm_meas, hr_meas, hg_meas, hm_sum, hm_ce, hr_ce, hg_ce⟩
  obtain ⟨o₀, ho₀⟩ := Filter.Eventually.exists hY_bdd
  have hA_int : Integrable (treatment (𝒳 := 𝒳)) P₀ :=
    Integrable.of_bound measurable_treatment_obs'.aestronglyMeasurable 1
      (Eventually.of_forall fun ⟨_, a, _, _⟩ ↦ by cases a <;> simp)
  have hY_int : Integrable (outcome (𝒳 := 𝒳)) P₀ :=
    Integrable.of_bound measurable_outcome_obs.aestronglyMeasurable C_Y hY_bdd
  have hr_inst := ae_le_condExp_bound (C := 1) hA_int
    (Eventually.of_forall fun ⟨_, a, _, _⟩ ↦ by cases a <;> simp) hr_ce
  have hg_inst := ae_le_condExp_bound (C := C_Y) hY_int hY_bdd hg_ce
  exact ⟨(abs_nonneg _).trans ho₀,
    fun z ↦ ae_arm_le_of_ae_inst_le hm_meas hm_sum hm_ce hc_m hm₀_pos hr_meas hr_inst z,
    fun z ↦ ae_arm_le_of_ae_inst_le hm_meas hm_sum hm_ce hc_m hm₀_pos hg_meas hg_inst z⟩

private lemma integral_mul_le_sqrt_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ Real.sqrt (∫ x, (f x) ^ 2 ∂μ) * Real.sqrt (∫ x, (g x) ^ 2 ∂μ) := by
  have hf2 := MeasureTheory.MemLp.integrable_sq hf
  have hg2 := MeasureTheory.MemLp.integrable_sq hg
  have hfg : Integrable (fun x ↦ |f x| * |g x|) μ := by
    simpa only [Pi.mul_apply, abs_mul] using (MeasureTheory.MemLp.integrable_mul hf hg).abs
  let A := ∫ x, (f x) ^ 2 ∂μ
  let B := ∫ x, (g x) ^ 2 ∂μ
  let C := ∫ x, |f x| * |g x| ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hC : 0 ≤ C := integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * A - 2 * t * C + B := by
    have heq : (fun x ↦ (t * |f x| - |g x|) ^ 2) =
        fun x ↦ t ^ 2 * (f x) ^ 2 - 2 * t * (|f x| * |g x|) + (g x) ^ 2 := by
      ext x; rw [sub_sq, mul_pow, sq_abs, sq_abs]; ring
    have hnn : 0 ≤ ∫ x, (t * |f x| - |g x|) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    rw [heq, integral_add (f := fun x ↦ t ^ 2 * (f x) ^ 2 - 2 * t * (|f x| * |g x|))
        (g := fun x ↦ (g x) ^ 2) ((hf2.const_mul _).sub (hfg.const_mul _)) hg2,
      integral_sub (hf2.const_mul _) (hfg.const_mul _),
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hC2 : C ^ 2 ≤ A * B := by
    by_cases hA0 : A = 0
    · have hC0 : C = 0 := by
        by_contra hne
        have hCp : 0 < C := lt_of_le_of_ne hC (Ne.symm hne)
        have hq := hquad ((B + 1) / (2 * C))
        rw [hA0, mul_zero, zero_sub] at hq
        have hneg : -(2 * ((B + 1) / (2 * C)) * C) + B = -1 := by field_simp [hCp.ne']; ring
        linarith
      rw [hC0, hA0]; norm_num
    · have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hq := hquad (C / A)
      have hsimp : (C / A) ^ 2 * A - 2 * (C / A) * C + B = (A * B - C ^ 2) / A := by
        field_simp [hAp.ne']; ring
      rw [hsimp, le_div_iff₀ hAp] at hq; linarith
  have habs : |∫ x, f x * g x ∂μ| ≤ C := abs_integral_le_integral_abs.trans
    (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _) hfg
      (Eventually.of_forall fun x ↦ (abs_mul (f x) (g x)).le))
  calc |∫ x, f x * g x ∂μ| ≤ C := habs
    _ = Real.sqrt (C ^ 2) := (Real.sqrt_sq hC).symm
    _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hC2
    _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA _

private lemma sqrt_integral_add_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Real.sqrt (∫ x, (f x + g x) ^ 2 ∂μ) ≤
      Real.sqrt (∫ x, (f x) ^ 2 ∂μ) + Real.sqrt (∫ x, (g x) ^ 2 ∂μ) := by
  let a := Real.sqrt (∫ x, (f x) ^ 2 ∂μ)
  let b := Real.sqrt (∫ x, (g x) ^ 2 ∂μ)
  have ha_sq : a ^ 2 = ∫ x, (f x) ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hb_sq : b ^ 2 = ∫ x, (g x) ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hmul : ∫ x, f x * g x ∂μ ≤ a * b :=
    (le_abs_self _).trans (integral_mul_le_sqrt_sq hf hg)
  have hexp : (fun x ↦ (f x + g x) ^ 2) = fun x ↦ (f x) ^ 2 + 2 * (f x * g x) + (g x) ^ 2 := by
    ext x; ring
  have hint : ∫ x, (f x + g x) ^ 2 ∂μ =
      ∫ x, (f x) ^ 2 ∂μ + 2 * ∫ x, f x * g x ∂μ + ∫ x, (g x) ^ 2 ∂μ := by
    rw [hexp,
      integral_add (f := fun x ↦ (f x) ^ 2 + 2 * (f x * g x)) (g := fun x ↦ (g x) ^ 2)
        ((MeasureTheory.MemLp.integrable_sq hf).add
          ((MeasureTheory.MemLp.integrable_mul hf hg).const_mul 2))
        (MeasureTheory.MemLp.integrable_sq hg),
      integral_add (f := fun x ↦ (f x) ^ 2) (g := fun x ↦ 2 * (f x * g x))
        (MeasureTheory.MemLp.integrable_sq hf)
        ((MeasureTheory.MemLp.integrable_mul hf hg).const_mul 2),
      integral_const_mul 2 (fun x ↦ f x * g x)]
  have hle : ∫ x, (f x + g x) ^ 2 ∂μ ≤ (a + b) ^ 2 := by
    rw [hint, ← ha_sq, ← hb_sq]; nlinarith
  calc Real.sqrt (∫ x, (f x + g x) ^ 2 ∂μ)
    _ ≤ Real.sqrt ((a + b) ^ 2) := Real.sqrt_le_sqrt hle
    _ = a + b := Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private lemma sqrt_integral_const_mul_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {c : ℝ} (hc : 0 ≤ c) (f : α → ℝ) :
    Real.sqrt (∫ x, (c * f x) ^ 2 ∂μ) = c * Real.sqrt (∫ x, (f x) ^ 2 ∂μ) := by
  have heq : (fun x ↦ (c * f x) ^ 2) = fun x ↦ c ^ 2 * (f x) ^ 2 := by ext x; ring
  rw [heq, integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private lemma integral_arm_sq_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P₀ : Measure (Obs 𝒳)} [IsProbabilityMeasure P₀] {m₀ f : Bool → 𝒳 → ℝ} {c_m : ℝ}
    (hm_meas : ∀ z, Measurable (m₀ z)) (hm_sum : ∀ x, m₀ true x + m₀ false x = 1)
    (hm_ce : P₀[instrument | covarSigma 𝒳] =ᵐ[P₀] fun o ↦ m₀ true (covariate o))
    (hc_m : 0 < c_m) (hm₀_pos : ∀ z, ∀ᵐ o ∂P₀, c_m ≤ m₀ z (covariate o))
    (hf_meas : ∀ z, Measurable (f z))
    (hf_memLp : ∀ b, MemLp (fun o : Obs 𝒳 ↦ f b (covariate o)) 2 P₀) (z : Bool) :
    Real.sqrt (∫ o, (f z (covariate o)) ^ 2 ∂P₀) ≤
      Real.sqrt c_m⁻¹ * Real.sqrt (∫ o, (f o.2.2.1 (covariate o)) ^ 2 ∂P₀) := by
  let q : Bool → 𝒳 → ℝ := fun b x ↦ (f b x) ^ 2
  have hq_sm (b : Bool) : StronglyMeasurable[covarSigma 𝒳] (fun o : Obs 𝒳 ↦ q b (covariate o)) :=
    (((hf_meas b).pow_const 2).comp (comap_measurable covariate)).stronglyMeasurable
  have hq_int (b : Bool) : Integrable (fun o : Obs 𝒳 ↦ q b (covariate o)) P₀ :=
    MeasureTheory.MemLp.integrable_sq (hf_memLp b)
  have hinst_int : Integrable (instrument (𝒳 := 𝒳)) P₀ :=
    Integrable.of_bound measurable_instrument_obs'.aestronglyMeasurable 1
      (Eventually.of_forall fun ⟨_, _, b, _⟩ ↦ by cases b <;> simp)
  have hprod1_int : Integrable (fun o : Obs 𝒳 ↦ instrument o * q true (covariate o)) P₀ :=
    (hq_int true).bdd_mul (c := 1) measurable_instrument_obs'.aestronglyMeasurable
      (Eventually.of_forall fun ⟨_, _, b, _⟩ ↦ by cases b <;> simp)
  have hprod0_int :
      Integrable (fun o : Obs 𝒳 ↦ (1 - instrument o) * q false (covariate o)) P₀ :=
    (hq_int false).bdd_mul (c :=
      1) (measurable_const.sub measurable_instrument_obs').aestronglyMeasurable
      (Eventually.of_forall fun ⟨_, _, b, _⟩ ↦ by cases b <;> simp)
  have hce1 : ∫ o, instrument o * q true (covariate o) ∂P₀ =
      ∫ o, m₀ true (covariate o) * q true (covariate o) ∂P₀ := by
    rw [← integral_condExp covarSigma_le]
    refine integral_congr_ae ?_
    have hpull := condExp_mul_of_stronglyMeasurable_right (hq_sm true) hprod1_int hinst_int
    filter_upwards [hpull, hm_ce] with o ho1 ho2
    change P₀[instrument * fun o' ↦ q true (covariate o') | covarSigma 𝒳] o = _
    rw [ho1]; dsimp only [Pi.mul_apply]; rw [ho2]
  have hce0 : ∫ o, (1 - instrument o) * q false (covariate o) ∂P₀ =
      ∫ o, m₀ false (covariate o) * q false (covariate o) ∂P₀ := by
    rw [← integral_condExp covarSigma_le]
    refine integral_congr_ae ?_
    have hpull := condExp_mul_of_stronglyMeasurable_right (hq_sm false) hprod0_int
      ((integrable_const 1).sub hinst_int)
    have hce_sub := condExp_sub (integrable_const (1 : ℝ)) hinst_int (covarSigma 𝒳)
    have hce_one := condExp_const (μ := P₀) (m := covarSigma 𝒳) covarSigma_le (1 : ℝ)
    filter_upwards [hpull, hce_sub, hm_ce] with o ho1 ho2 ho4
    change P₀[(fun o' ↦ 1 - instrument o') * fun o' ↦ q false (covariate o') | covarSigma 𝒳] o = _
    rw [ho1]; dsimp only [Pi.mul_apply]
    change P₀[(fun _ ↦ 1) - instrument | covarSigma 𝒳] o * _ = _
    rw [ho2]; dsimp only [Pi.sub_apply]; rw [hce_one, ho4]
    rw [show 1 - m₀ true (covariate o) = m₀ false (covariate o) by linarith [hm_sum (covariate o)]]
  have hsplit_q : (fun o : Obs 𝒳 ↦ (f o.2.2.1 (covariate o)) ^ 2) =
      fun o ↦ instrument o * q true (covariate o) + (1 - instrument o) * q false (covariate o) := by
    ext ⟨_, _, b, _⟩; cases b <;> simp [q]
  have hm_q_int (b : Bool)
    : Integrable (fun o : Obs 𝒳 ↦ m₀ b (covariate o) * q b (covariate o)) P₀ := by
    refine (hq_int b).bdd_mul (c := 1)
      ((hm_meas b).comp measurable_covariate_obs).aestronglyMeasurable ?_
    filter_upwards [hm₀_pos true, hm₀_pos false] with o h1 h0
    have hpos : 0 < m₀ b (covariate o) := by
      cases b with | false => exact hc_m.trans_le h0 | true => exact hc_m.trans_le h1
    rw [Real.norm_eq_abs, abs_of_pos hpos]
    cases b <;> linarith [hm_sum (covariate o), hc_m.trans_le h1, hc_m.trans_le h0]
  have htot_eq : ∫ o, (f o.2.2.1 (covariate o)) ^ 2 ∂P₀ =
      ∫ o, (m₀ true (covariate o) * q true (covariate o) +
        m₀ false (covariate o) * q false (covariate o)) ∂P₀ := by
    rw [hsplit_q, integral_add hprod1_int hprod0_int, hce1, hce0,
      integral_add (hm_q_int true) (hm_q_int false)]
  have harm_le : ∫ o, (f z (covariate o)) ^ 2 ∂P₀ ≤
      c_m⁻¹ * ∫ o, (f o.2.2.1 (covariate o)) ^ 2 ∂P₀ := by
    rw [le_inv_mul_iff₀ hc_m, htot_eq, ← integral_const_mul]
    refine integral_mono_ae ((hq_int z).const_mul c_m)
      ((hm_q_int true).add (hm_q_int false)) ?_
    filter_upwards [hm₀_pos true, hm₀_pos false] with o h1p h0p
    have h1 : 0 ≤ m₀ true (covariate o) * q true (covariate o) :=
      mul_nonneg (hc_m.le.trans h1p) (sq_nonneg _)
    have h0 : 0 ≤ m₀ false (covariate o) * q false (covariate o) :=
      mul_nonneg (hc_m.le.trans h0p) (sq_nonneg _)
    cases z
    · exact (mul_le_mul_of_nonneg_right h0p (sq_nonneg _)).trans
        (le_add_of_nonneg_left h1)
    · exact (mul_le_mul_of_nonneg_right h1p (sq_nonneg _)).trans
        (le_add_of_nonneg_right h0)
  calc Real.sqrt (∫ o, (f z (covariate o)) ^ 2 ∂P₀)
    _ ≤ Real.sqrt (c_m⁻¹ * ∫ o, (f o.2.2.1 (covariate o)) ^ 2 ∂P₀) := Real.sqrt_le_sqrt harm_le
    _ = Real.sqrt c_m⁻¹ * Real.sqrt (∫ o, (f o.2.2.1 (covariate o)) ^ 2 ∂P₀) :=
      Real.sqrt_mul (inv_nonneg.mpr hc_m.le) _

private lemma psiCore_abs_le {𝒳 : Type*} {m f : Bool → 𝒳 → ℝ} {c_m C_y C_f y : ℝ}
    (hc_m : 0 < c_m) {o : Obs 𝒳} (hm_pos : c_m ≤ m o.2.2.1 (covariate o))
    (hy : |y| ≤ C_y) (hf1 : |f true (covariate o)| ≤ C_f) (hf0 : |f false (covariate o)| ≤ C_f) :
    |instrumentSign o / m o.2.2.1 (covariate o) * (y - f o.2.2.1 (covariate o)) +
      f true (covariate o) - f false (covariate o)| ≤ c_m⁻¹ * (C_y + C_f) + 2 * C_f := by
  have hfz : |f o.2.2.1 (covariate o)| ≤ C_f := by cases o.2.2.1 <;> assumption
  have hsign : |instrumentSign o| = 1 := by rcases o with ⟨_, _, z, _⟩; cases z <;> simp
  have hm_ge : c_m ≤ |m o.2.2.1 (covariate o)| := by
    rw [abs_of_pos (hc_m.trans_le hm_pos)]; exact hm_pos
  have hdiv_le : |instrumentSign o / m o.2.2.1 (covariate o)| ≤ c_m⁻¹ := by
    rw [abs_div, hsign, ← one_div]; exact div_le_div₀ zero_le_one le_rfl hc_m hm_ge
  have hdiff_le : |y - f o.2.2.1 (covariate o)| ≤ C_y + C_f := by
    linarith [abs_sub y (f o.2.2.1 (covariate o)), hy, hfz]
  have hprod_le : |instrumentSign o / m o.2.2.1 (covariate o) *
      (y - f o.2.2.1 (covariate o))| ≤ c_m⁻¹ * (C_y + C_f) := by
    rw [abs_mul]; exact mul_le_mul hdiv_le hdiff_le (abs_nonneg _) (inv_nonneg.mpr hc_m.le)
  linarith [abs_sub (instrumentSign o / m o.2.2.1 (covariate o) *
      (y - f o.2.2.1 (covariate o)) + f true (covariate o)) (f false (covariate o)),
    abs_add_le (instrumentSign o / m o.2.2.1 (covariate o) *
      (y - f o.2.2.1 (covariate o))) (f true (covariate o)), hf1, hf0]

private lemma inv_sub_abs_le {a b c : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) :
    |a⁻¹ - b⁻¹| ≤ c⁻¹ ^ 2 * |a - b| := by
  have ha_pos : 0 < a := hc.trans_le ha
  have hb_pos : 0 < b := hc.trans_le hb
  rw [inv_sub_inv ha_pos.ne' hb_pos.ne', abs_div, abs_sub_comm, abs_mul,
    abs_of_pos ha_pos, abs_of_pos hb_pos, div_eq_mul_inv, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [sq, ← mul_inv]
  exact inv_anti₀ (mul_pos hc hc) (mul_le_mul ha hb hc.le ha_pos.le)

private lemma psiCore_sub_abs_le {𝒳 : Type*} {m f m₀ f₀ : Bool → 𝒳 → ℝ} {c_m C_y C_f y : ℝ}
    (hc_m : 0 < c_m) {o : Obs 𝒳}
    (hm_pos : c_m ≤ m o.2.2.1 (covariate o)) (hm₀_pos : c_m ≤ m₀ o.2.2.1 (covariate o))
    (hy : |y| ≤ C_y) (hf1 : |f₀ true (covariate o)| ≤ C_f)
    (hf0 : |f₀ false (covariate o)| ≤ C_f) :
    |(instrumentSign o / m o.2.2.1 (covariate o) * (y - f o.2.2.1 (covariate o)) +
        f true (covariate o) - f false (covariate o)) -
      (instrumentSign o / m₀ o.2.2.1 (covariate o) * (y - f₀ o.2.2.1 (covariate o)) +
        f₀ true (covariate o) - f₀ false (covariate o))| ≤
      (C_y + C_f) * c_m⁻¹ ^ 2 * |m o.2.2.1 (covariate o) - m₀ o.2.2.1 (covariate o)| +
        c_m⁻¹ * |f o.2.2.1 (covariate o) - f₀ o.2.2.1 (covariate o)| +
        |f true (covariate o) - f₀ true (covariate o)| +
        |f false (covariate o) - f₀ false (covariate o)| := by
  have hfz : |f₀ o.2.2.1 (covariate o)| ≤ C_f := by cases o.2.2.1 <;> assumption
  have hsign : |instrumentSign o| = 1 := by rcases o with ⟨_, _, z, _⟩; cases z <;> simp
  have hm_pos' : 0 < m o.2.2.1 (covariate o) := hc_m.trans_le hm_pos
  let t1 := instrumentSign o * (y - f₀ o.2.2.1 (covariate o)) *
    ((m o.2.2.1 (covariate o))⁻¹ - (m₀ o.2.2.1 (covariate o))⁻¹)
  let t2 := (instrumentSign o / m o.2.2.1 (covariate o)) *
    (f o.2.2.1 (covariate o) - f₀ o.2.2.1 (covariate o))
  let t3 := f true (covariate o) - f₀ true (covariate o)
  let t4 := f false (covariate o) - f₀ false (covariate o)
  have ht1 : |t1| ≤
    (C_y + C_f) * c_m⁻¹ ^ 2 * |m o.2.2.1 (covariate o) - m₀ o.2.2.1 (covariate o)| := by
    dsimp [t1]; rw [abs_mul, abs_mul, hsign, one_mul, mul_assoc]
    exact mul_le_mul (by linarith [abs_sub y (f₀ o.2.2.1 (covariate o))])
      (inv_sub_abs_le hc_m hm_pos hm₀_pos) (abs_nonneg _)
      (by have : 0 ≤ C_f := (abs_nonneg _).trans hfz; have : 0 ≤ C_y :=
        (abs_nonneg _).trans hy; positivity)
  have ht2 : |t2| ≤ c_m⁻¹ * |f o.2.2.1 (covariate o) - f₀ o.2.2.1 (covariate o)| := by
    dsimp [t2]; rw [abs_mul, abs_div, hsign, abs_of_pos hm_pos', ← one_div]
    exact mul_le_mul_of_nonneg_right (div_le_div₀ zero_le_one le_rfl hc_m hm_pos)
      (abs_nonneg _)
  have hdecomp :
      (instrumentSign o / m o.2.2.1 (covariate o) * (y - f o.2.2.1 (covariate o)) +
          f true (covariate o) - f false (covariate o)) -
        (instrumentSign o / m₀ o.2.2.1 (covariate o) * (y - f₀ o.2.2.1 (covariate o)) +
          f₀ true (covariate o) - f₀ false (covariate o)) = t1 - t2 + t3 - t4 := by
    dsimp [t1, t2, t3, t4]; ring
  rw [hdecomp]
  linarith [abs_sub (t1 - t2 + t3) t4, abs_add_le (t1 - t2) t3, abs_sub t1 t2]

private lemma memLp_arm_obs {𝒳 : Type*} [MeasurableSpace 𝒳] {P₀ : Measure (Obs 𝒳)}
    {d : Bool → 𝒳 → ℝ} (hd_meas : ∀ z, Measurable (d z))
    (hd_memLp : ∀ z, MemLp (fun o : Obs 𝒳 ↦ d z (covariate o)) 2 P₀) :
    MemLp (fun o : Obs 𝒳 ↦ d o.2.2.1 (covariate o)) 2 P₀ := by
  refine MeasureTheory.MemLp.mono'
    ((MeasureTheory.MemLp.abs (hd_memLp true)).add (MeasureTheory.MemLp.abs (hd_memLp false)))
    (measurable_arm_obs hd_meas).aestronglyMeasurable
    (Eventually.of_forall fun o ↦ by rw [Real.norm_eq_abs]; cases o.2.2.1 <;> simp [abs_nonneg])

private lemma l2_arm_combo_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P₀ : Measure (Obs 𝒳)} [IsProbabilityMeasure P₀] {m₀ d1 d2 : Bool → 𝒳 → ℝ} {c_m c1 c2 : ℝ}
    (hm_meas : ∀ z, Measurable (m₀ z)) (hm_sum : ∀ x, m₀ true x + m₀ false x = 1)
    (hm_ce : P₀[instrument | covarSigma 𝒳] =ᵐ[P₀] fun o ↦ m₀ true (covariate o))
    (hc_m : 0 < c_m) (hm₀_pos : ∀ z, ∀ᵐ o ∂P₀, c_m ≤ m₀ z (covariate o))
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hd1_meas : ∀ z, Measurable (d1 z)) (hd2_meas : ∀ z, Measurable (d2 z))
    (hd1_memLp : ∀ z, MemLp (fun o : Obs 𝒳 ↦ d1 z (covariate o)) 2 P₀)
    (hd2_memLp : ∀ z, MemLp (fun o : Obs 𝒳 ↦ d2 z (covariate o)) 2 P₀)
    {g : Obs 𝒳 → ℝ} (hg_meas : Measurable g)
    (hg_le : ∀ᵐ o ∂P₀, |g o| ≤ c1 * |d1 o.2.2.1 (covariate o)| + c2 * |d2 o.2.2.1 (covariate o)| +
        |d2 true (covariate o)| + |d2 false (covariate o)|) :
    MemLp g 2 P₀ ∧ Real.sqrt (∫ o, (g o) ^ 2 ∂P₀) ≤
      c1 * Real.sqrt (∫ o, (d1 o.2.2.1 (covariate o)) ^ 2 ∂P₀) +
        (c2 + 2 * Real.sqrt c_m⁻¹) * Real.sqrt (∫ o, (d2 o.2.2.1 (covariate o)) ^ 2 ∂P₀) := by
  let h1 : Obs 𝒳 → ℝ := fun o ↦ c1 * |d1 o.2.2.1 (covariate o)|
  let h2 : Obs 𝒳 → ℝ := fun o ↦ c2 * |d2 o.2.2.1 (covariate o)|
  let h3 : Obs 𝒳 → ℝ := fun o ↦ |d2 true (covariate o)|
  let h4 : Obs 𝒳 → ℝ := fun o ↦ |d2 false (covariate o)|
  have hh1 : MemLp h1 2 P₀ :=
    (MeasureTheory.MemLp.abs (memLp_arm_obs hd1_meas hd1_memLp)).const_mul c1
  have hh2 : MemLp h2 2 P₀ :=
    (MeasureTheory.MemLp.abs (memLp_arm_obs hd2_meas hd2_memLp)).const_mul c2
  have hh3 : MemLp h3 2 P₀ := MeasureTheory.MemLp.abs (hd2_memLp true)
  have hh4 : MemLp h4 2 P₀ := MeasureTheory.MemLp.abs (hd2_memLp false)
  have hsum : MemLp (fun o ↦ h1 o + h2 o + h3 o + h4 o) 2 P₀ := ((hh1.add hh2).add hh3).add hh4
  have hg_memLp : MemLp g 2 P₀ := MeasureTheory.MemLp.mono' hsum hg_meas.aestronglyMeasurable
    (by filter_upwards [hg_le] with o ho; rwa [Real.norm_eq_abs])
  refine ⟨hg_memLp, ?_⟩
  have hsq_le : ∫ o, (g o) ^ 2 ∂P₀ ≤ ∫ o, (h1 o + h2 o + h3 o + h4 o) ^ 2 ∂P₀ := by
    refine integral_mono_ae (MeasureTheory.MemLp.integrable_sq hg_memLp)
      (MeasureTheory.MemLp.integrable_sq hsum) ?_
    filter_upwards [hg_le] with o ho
    exact sq_le_sq.mpr (by
      rwa [abs_of_nonneg (by dsimp [h1, h2, h3, h4]; positivity : 0 ≤ h1 o + h2 o + h3 o + h4 o)])
  have htri : Real.sqrt (∫ o, (h1 o + h2 o + h3 o + h4 o) ^ 2 ∂P₀) ≤
      Real.sqrt (∫ o, (h1 o) ^ 2 ∂P₀) + Real.sqrt (∫ o, (h2 o) ^ 2 ∂P₀) +
        Real.sqrt (∫ o, (h3 o) ^ 2 ∂P₀) + Real.sqrt (∫ o, (h4 o) ^ 2 ∂P₀) := by
    have h123 := sqrt_integral_add_sq_le ((hh1.add hh2).add hh3) hh4
    have h12 := sqrt_integral_add_sq_le (hh1.add hh2) hh3
    have h1_2 := sqrt_integral_add_sq_le hh1 hh2
    dsimp only [Pi.add_apply] at h123 h12 h1_2; linarith
  have heq1 : Real.sqrt (∫ o, (h1 o) ^ 2 ∂P₀) =
      c1 * Real.sqrt (∫ o, (d1 o.2.2.1 (covariate o)) ^ 2 ∂P₀) := by
    simpa [h1, sq_abs] using
      sqrt_integral_const_mul_sq (μ := P₀) hc1 (fun o ↦ |d1 o.2.2.1 (covariate o)|)
  have heq2 : Real.sqrt (∫ o, (h2 o) ^ 2 ∂P₀) =
      c2 * Real.sqrt (∫ o, (d2 o.2.2.1 (covariate o)) ^ 2 ∂P₀) := by
    simpa [h2, sq_abs] using
      sqrt_integral_const_mul_sq (μ := P₀) hc2 (fun o ↦ |d2 o.2.2.1 (covariate o)|)
  have harm_t : Real.sqrt (∫ o, (h3 o) ^ 2 ∂P₀) ≤
      Real.sqrt c_m⁻¹ * Real.sqrt (∫ o, (d2 o.2.2.1 (covariate o)) ^ 2 ∂P₀) := by
    simpa [h3, sq_abs] using
      integral_arm_sq_le hm_meas hm_sum hm_ce hc_m hm₀_pos hd2_meas hd2_memLp true
  have harm_f : Real.sqrt (∫ o, (h4 o) ^ 2 ∂P₀) ≤
      Real.sqrt c_m⁻¹ * Real.sqrt (∫ o, (d2 o.2.2.1 (covariate o)) ^ 2 ∂P₀) := by
    simpa [h4, sq_abs] using
      integral_arm_sq_le hm_meas hm_sum hm_ce hc_m hm₀_pos hd2_meas hd2_memLp false
  calc Real.sqrt (∫ o, (g o) ^ 2 ∂P₀)
    _ ≤ Real.sqrt (∫ o, (h1 o + h2 o + h3 o + h4 o) ^ 2 ∂P₀) := Real.sqrt_le_sqrt hsq_le
    _ ≤ Real.sqrt (∫ o, (h1 o) ^ 2 ∂P₀) + Real.sqrt (∫ o, (h2 o) ^ 2 ∂P₀) +
          Real.sqrt (∫ o, (h3 o) ^ 2 ∂P₀) + Real.sqrt (∫ o, (h4 o) ^ 2 ∂P₀) := htri
    _ ≤ c1 * Real.sqrt (∫ o, (d1 o.2.2.1 (covariate o)) ^ 2 ∂P₀) +
          (c2 + 2 * Real.sqrt c_m⁻¹) * Real.sqrt (∫ o, (d2 o.2.2.1 (covariate o)) ^ 2 ∂P₀) := by
        rw [heq1, heq2]; linarith

private lemma sampleSplit_condMarkov_tendstoInProb
    {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P₀ : Measure (Obs 𝒳)}
    {Ω Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ξ n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {O : (n : ℕ) → Ω n → Fin n → Obs 𝒳}
    {ξ : (n : ℕ) → Ω n → Ξ n}
    {R : (n : ℕ) → Ξ n → Obs 𝒳 → ℝ}
    {err : (n : ℕ) → Ξ n → ℝ}
    (hR_meas : ∀ n, Measurable (Function.uncurry (R n)))
    (herr_meas : ∀ n, Measurable (err n))
    (hR_int : ∀ n u, Integrable (R n u) P₀)
    (hR_bound : ∀ n u, ∫ o, |R n u o| ∂P₀ ≤ err n u)
    (herr_conv : TendstoInProb P (fun n ω ↦ err n (ξ n ω)))
    (hO_meas : ∀ n (i : Fin n), Measurable (fun ω ↦ O n ω i))
    (hO_ident : ∀ n (i : Fin n), (P n).map (fun ω ↦ O n ω i) = P₀)
    (hξ_meas : ∀ n, Measurable (ξ n))
    (hSplit : ∀ n, IndepFun (ξ n) (O n) (P n)) :
    TendstoInProb P (fun n ω ↦ empiricalMean n (O n ω) (R n (ξ n ω))) := by
  rw [tendstoInProb_iff] at herr_conv ⊢
  intro ε hε
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let η : ℝ := ε * δ / 2
  have hη : 0 < η := by positivity
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (herr_conv η hη) (δ / 2) (half_pos hδ)
  refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn1)
  have hA1 : (P n).real {ω | η < |err n (ξ n ω)|} < δ / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hN₀ n ((le_max_left _ _).trans hn)
  let E : Set (Ω n) := {ω | ε < |empiricalMean n (O n ω) (R n (ξ n ω))|}
  let A₁ : Set (Ω n) := {ω | η < |err n (ξ n ω)|}
  let B : Set (Ω n) := {ω | ε < |empiricalMean n (O n ω) (R n (ξ n ω))| ∧ err n (ξ n ω) ≤ η}
  have hE_sub : E ⊆ A₁ ∪ B := fun ω hω ↦
    if h : η < err n (ξ n ω) then Or.inl (h.trans_le (le_abs_self _))
    else Or.inr ⟨hω, not_lt.mp h⟩
  have hM_meas : Measurable (fun ω ↦ empiricalMean n (O n ω) (R n (ξ n ω))) := by
    simp_rw [empiricalMean_def]
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      (hR_meas n).comp ((hξ_meas n).prodMk (hO_meas n i)))
  have hB_meas : MeasurableSet B :=
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp hM_meas)).inter
      (measurableSet_le ((herr_meas n).comp (hξ_meas n)) measurable_const)
  let g : Ξ n × (Fin n → Obs 𝒳) → ℝ≥0∞ := fun q ↦
    (if err n q.1 ≤ η then ENNReal.ofReal (n : ℝ)⁻¹ else 0) *
      ∑ i : Fin n, ENNReal.ofReal |R n q.1 (q.2 i)|
  have hg_meas : Measurable g := by
    refine (Measurable.ite
      (measurableSet_le ((herr_meas n).comp measurable_fst) measurable_const)
      measurable_const measurable_const).mul (Finset.measurable_sum _ fun i _ ↦ ?_)
    exact (continuous_abs.measurable.comp
      ((hR_meas n).comp
        (measurable_fst.prodMk ((measurable_pi_iff.mp measurable_snd) i)))).ennreal_ofReal
  have hB_le : ∀ ω ∈ B, ENNReal.ofReal ε ≤ g (ξ n ω, O n ω) := by
    intro ω ⟨hε_lt, hη_le⟩
    have hmean_le : ε ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |R n (ξ n ω) (O n ω i)| := by
      refine hε_lt.le.trans ?_
      rw [empiricalMean_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
        (inv_nonneg.mpr (Nat.cast_nonneg n))
    have hofReal := ENNReal.ofReal_le_ofReal hmean_le
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg n)),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)] at hofReal
    simpa [g, hη_le] using hofReal
  have hO_all_meas : Measurable (O n) := measurable_pi_iff.mpr (hO_meas n)
  let μξ : Measure (Ξ n) := (P n).map (ξ n)
  let μO : Measure (Fin n → Obs 𝒳) := (P n).map (O n)
  have hμξ_prob : IsProbabilityMeasure μξ :=
    ⟨by rw [Measure.map_apply (hξ_meas n) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hμO_prob : IsProbabilityMeasure μO :=
    ⟨by rw [Measure.map_apply hO_all_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hlint_eq : ∫⁻ ω, g (ξ n ω, O n ω) ∂(P n) = ∫⁻ u, ∫⁻ oVec, g (u, oVec) ∂μO ∂μξ := by
    rw [← lintegral_map hg_meas ((hξ_meas n).prodMk hO_all_meas),
      (hSplit n).map_prod_eq_prod_map_map (hξ_meas n).aemeasurable hO_all_meas.aemeasurable,
      lintegral_prod g hg_meas.aemeasurable]
  have hinner_le (u : Ξ n) : ∫⁻ oVec, g (u, oVec) ∂μO ≤ ENNReal.ofReal η := by
    by_cases hu : err n u ≤ η
    · let φ : Obs 𝒳 → ℝ≥0∞ := fun o ↦ ENNReal.ofReal |R n u o|
      have hφ_meas : Measurable φ :=
        (continuous_abs.measurable.comp
          ((hR_meas n).comp (measurable_const.prodMk measurable_id))).ennreal_ofReal
      have hφi_meas (i : Fin n) : Measurable (fun oVec : Fin n → Obs 𝒳 ↦ φ (oVec i)) :=
        hφ_meas.comp (measurable_pi_apply i)
      have hg_u : (fun oVec ↦ g (u, oVec)) =
          fun oVec ↦ ENNReal.ofReal (n : ℝ)⁻¹ * ∑ i : Fin n, φ (oVec i) := by
        ext oVec; simp [g, φ, hu]
      rw [hg_u, lintegral_const_mul _ (Finset.measurable_sum _ fun i _ ↦ hφi_meas i),
        lintegral_finsetSum _ fun i _ ↦ hφi_meas i]
      have hterm (i : Fin n) : ∫⁻ oVec, φ (oVec i) ∂μO ≤ ENNReal.ofReal η := by
        calc ∫⁻ oVec, φ (oVec i) ∂((P n).map (O n))
          _ = ∫⁻ ω, φ (O n ω i) ∂(P n) := lintegral_map (hφi_meas i) hO_all_meas
          _ = ∫⁻ o, φ o ∂((P n).map (fun ω ↦ O n ω i)) := (lintegral_map hφ_meas (hO_meas n i)).symm
          _ = ∫⁻ o, φ o ∂P₀ := by rw [hO_ident n i]
          _ = ENNReal.ofReal (∫ o, |R n u o| ∂P₀) :=
              (ofReal_integral_eq_lintegral_ofReal (hR_int n u).abs
                (Eventually.of_forall fun _ ↦ abs_nonneg _)).symm
          _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal ((hR_bound n u).trans hu)
      calc ENNReal.ofReal (n : ℝ)⁻¹ * ∑ i : Fin n, ∫⁻ oVec, φ (oVec i) ∂μO
        _ ≤ ENNReal.ofReal (n : ℝ)⁻¹ * ∑ _ : Fin n, ENNReal.ofReal η :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) zero_le
        _ = ENNReal.ofReal ((n : ℝ)⁻¹ * ((n : ℝ) * η)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
              ← ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg n))]
        _ = ENNReal.ofReal η := by congr 1; field_simp [hn_pos.ne']
    · have hg_u : (fun oVec ↦ g (u, oVec)) = fun _ ↦ 0 := by ext oVec; simp [g, hu]
      rw [hg_u, lintegral_zero]; exact zero_le
  have hB_enn : ENNReal.ofReal ε * (P n) B ≤ ENNReal.ofReal η := by
    calc ENNReal.ofReal ε * (P n) B
      _ = ∫⁻ _ in B, ENNReal.ofReal ε ∂(P n) := by rw [setLIntegral_const]
      _ ≤ ∫⁻ ω in B, g (ξ n ω, O n ω) ∂(P n) := setLIntegral_mono' hB_meas fun ω hω ↦ hB_le ω hω
      _ ≤ ∫⁻ ω, g (ξ n ω, O n ω) ∂(P n) := setLIntegral_le_lintegral _ _
      _ = ∫⁻ u, ∫⁻ oVec, g (u, oVec) ∂μO ∂μξ := hlint_eq
      _ ≤ ∫⁻ _, ENNReal.ofReal η ∂μξ := lintegral_mono hinner_le
      _ = ENNReal.ofReal η := by simp
  have hB_real : (P n).real B ≤ δ / 2 := by
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hB_enn
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε.le, ENNReal.toReal_ofReal hη.le] at htoReal
    calc (P n).real B ≤ η / ε := (le_div_iff₀' hε).mpr htoReal
      _ = δ / 2 := by dsimp [η]; field_simp [hε.ne']
  have hE_le : (P n).real E ≤ (P n).real A₁ + (P n).real B := by
    have hm := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top (P n) A₁, measure_ne_top (P n) B⟩)
      (measure_union_le (μ := P n) A₁ B)
    rw [ENNReal.toReal_add (measure_ne_top (P n) A₁) (measure_ne_top (P n) B)] at hm
    exact (measureReal_mono hE_sub).trans hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith

private lemma sampleSplit_prod_moment_tendstoInProb
    {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P₀ : Measure (Obs 𝒳)} [IsProbabilityMeasure P₀]
    {Ω Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ξ n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {O : (n : ℕ) → Ω n → Fin n → Obs 𝒳}
    {ξ : (n : ℕ) → Ω n → Ξ n}
    {S₀ : Set (Obs 𝒳)} (hS₀_meas : MeasurableSet S₀) (hS₀_ae : ∀ᵐ o ∂P₀, o ∈ S₀)
    {F G : (n : ℕ) → Ξ n → Obs 𝒳 → ℝ} {F₀ G₀ : Obs 𝒳 → ℝ}
    {B_F B_G : ℝ} (hBF : 0 ≤ B_F) (hBG : 0 ≤ B_G)
    (hF_meas : ∀ n, Measurable (Function.uncurry (F n)))
    (hG_meas : ∀ n, Measurable (Function.uncurry (G n)))
    (hF₀_meas : Measurable F₀) (hG₀_meas : Measurable G₀)
    (hF₀_bdd : ∀ o ∈ S₀, |F₀ o| ≤ B_F) (hG₀_bdd : ∀ o ∈ S₀, |G₀ o| ≤ B_G)
    (hF_memLp : ∀ n u, MemLp (F n u) 2 P₀) (hG_memLp : ∀ n u, MemLp (G n u) 2 P₀)
    (hDF_conv : TendstoInProb P (fun n ω ↦ Real.sqrt (∫ o, (F n (ξ n ω) o - F₀ o) ^ 2 ∂P₀)))
    (hDG_conv : TendstoInProb P (fun n ω ↦ Real.sqrt (∫ o, (G n (ξ n ω) o - G₀ o) ^ 2 ∂P₀)))
    (hO_meas : ∀ n (i : Fin n), Measurable (fun ω ↦ O n ω i))
    (hO_ident : ∀ n (i : Fin n), (P n).map (fun ω ↦ O n ω i) = P₀)
    (hO_indep : ∀ n, iIndepFun (fun i ω ↦ O n ω i) (P n))
    (hξ_meas : ∀ n, Measurable (ξ n))
    (hSplit : ∀ n, IndepFun (ξ n) (O n) (P n)) :
    TendstoInProb P (fun n ω ↦
      empiricalMean n (O n ω) (fun o ↦ F n (ξ n ω) o * G n (ξ n ω) o) - ∫ o, F₀ o * G₀ o ∂P₀) := by
  have hF₀_memLp : MemLp F₀ 2 P₀ := MemLp.of_bound hF₀_meas.aestronglyMeasurable B_F
    (by filter_upwards [hS₀_ae] with o ho; simpa [Real.norm_eq_abs] using hF₀_bdd o ho)
  have hG₀_memLp : MemLp G₀ 2 P₀ := MemLp.of_bound hG₀_meas.aestronglyMeasurable B_G
    (by filter_upwards [hS₀_ae] with o ho; simpa [Real.norm_eq_abs] using hG₀_bdd o ho)
  let R : (n : ℕ) → Ξ n → Obs 𝒳 → ℝ := fun n u o ↦ F n u o * G n u o - F₀ o * G₀ o
  let nF : (n : ℕ) → Ξ n → ℝ := fun n u ↦ Real.sqrt (∫ o, (F n u o - F₀ o) ^ 2 ∂P₀)
  let nG : (n : ℕ) → Ξ n → ℝ := fun n u ↦ Real.sqrt (∫ o, (G n u o - G₀ o) ^ 2 ∂P₀)
  let err : (n : ℕ) → Ξ n → ℝ := fun n u ↦ nF n u * nG n u + B_F * nG n u + B_G * nF n u
  have hR_meas (n : ℕ) : Measurable (Function.uncurry (R n)) :=
    ((hF_meas n).mul (hG_meas n)).sub ((hF₀_meas.mul hG₀_meas).comp measurable_snd)
  have hnF_meas (n : ℕ) : Measurable (nF n) :=
    (((hF_meas n).sub (hF₀_meas.comp measurable_snd)).pow_const
      2).stronglyMeasurable.integral_prod_right.measurable.sqrt
  have hnG_meas (n : ℕ) : Measurable (nG n) :=
    (((hG_meas n).sub (hG₀_meas.comp measurable_snd)).pow_const
      2).stronglyMeasurable.integral_prod_right.measurable.sqrt
  have herr_meas (n : ℕ) : Measurable (err n) :=
    ((hnF_meas n).mul (hnG_meas n)).add (measurable_const.mul (hnG_meas n)) |>.add
      (measurable_const.mul (hnF_meas n))
  have hR_int (n : ℕ) (u : Ξ n) : Integrable (R n u) P₀ :=
    (MeasureTheory.MemLp.integrable_mul (hF_memLp n u) (hG_memLp n u)).sub
      (MeasureTheory.MemLp.integrable_mul hF₀_memLp hG₀_memLp)
  have hR_bound (n : ℕ) (u : Ξ n) : ∫ o, |R n u o| ∂P₀ ≤ err n u := by
    have hDF : MemLp (fun o ↦ F n u o - F₀ o) 2 P₀ := (hF_memLp n u).sub hF₀_memLp
    have hDG : MemLp (fun o ↦ G n u o - G₀ o) 2 P₀ := (hG_memLp n u).sub hG₀_memLp
    have hDF_int := MeasureTheory.MemLp.integrable (by norm_num) hDF
    have hDG_int := MeasureTheory.MemLp.integrable (by norm_num) hDG
    have h1 := MeasureTheory.MemLp.integrable_mul (MeasureTheory.MemLp.abs hDF)
      (MeasureTheory.MemLp.abs hDG)
    have h2 : Integrable (fun o ↦ B_F * |G n u o - G₀ o|) P₀ := hDG_int.abs.const_mul B_F
    have h3 : Integrable (fun o ↦ B_G * |F n u o - F₀ o|) P₀ := hDF_int.abs.const_mul B_G
    have hpt : ∀ᵐ o ∂P₀, |R n u o| ≤
        |F n u o - F₀ o| * |G n u o - G₀ o| + B_F * |G n u o - G₀ o| + B_G * |F n u o - F₀ o| := by
      filter_upwards [hS₀_ae] with o ho
      have hdecomp : R n u o =
          (F n u o - F₀ o) * (G n u o - G₀ o) + F₀ o * (G n u o - G₀ o) +
            G₀ o * (F n u o - F₀ o) := by dsimp [R]; ring
      have ht1 : |F₀ o * (G n u o - G₀ o)| ≤ B_F * |G n u o - G₀ o| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hF₀_bdd o ho) (abs_nonneg _)
      have ht2 : |G₀ o * (F n u o - F₀ o)| ≤ B_G * |F n u o - F₀ o| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hG₀_bdd o ho) (abs_nonneg _)
      rw [hdecomp]
      have htri1 := abs_add_le
        ((F n u o - F₀ o) * (G n u o - G₀ o) + F₀ o * (G n u o - G₀ o)) (G₀ o * (F n u o - F₀ o))
      have htri2 := abs_add_le ((F n u o - F₀ o) * (G n u o - G₀ o)) (F₀ o * (G n u o - G₀ o))
      rw [abs_mul] at htri2
      linarith
    have hcs : ∫ o, |F n u o - F₀ o| * |G n u o - G₀ o| ∂P₀ ≤ nF n u * nG n u := by
      have hle := (le_abs_self _).trans
        (integral_mul_le_sqrt_sq (MeasureTheory.MemLp.abs hDF) (MeasureTheory.MemLp.abs hDG))
      simpa [nF, nG, sq_abs] using hle
    have hl1F := integral_abs_le_sqrt_integral_sq hDF_int (MeasureTheory.MemLp.integrable_sq hDF)
    have hl1G := integral_abs_le_sqrt_integral_sq hDG_int (MeasureTheory.MemLp.integrable_sq hDG)
    calc ∫ o, |R n u o| ∂P₀
      _ ≤ ∫ o, (|F n u o - F₀ o| * |G n u o - G₀ o| +
            B_F * |G n u o - G₀ o| + B_G * |F n u o - F₀ o|) ∂P₀ :=
          integral_mono_ae (hR_int n u).abs ((h1.add h2).add h3) hpt
      _ = ∫ o, |F n u o - F₀ o| * |G n u o - G₀ o| ∂P₀ +
            B_F * ∫ o, |G n u o - G₀ o| ∂P₀ + B_G * ∫ o, |F n u o - F₀ o| ∂P₀ := by
          rw [integral_add
                (f := fun o ↦ |F n u o - F₀ o| * |G n u o - G₀ o| + B_F * |G n u o - G₀ o|)
                (g := fun o ↦ B_G * |F n u o - F₀ o|) (h1.add h2) h3,
            integral_add (f := fun o ↦ |F n u o - F₀ o| * |G n u o - G₀ o|)
              (g := fun o ↦ B_F * |G n u o - G₀ o|) h1 h2,
            integral_const_mul B_F _, integral_const_mul B_G _]
      _ ≤ err n u := by
          dsimp [err]
          exact add_le_add (add_le_add hcs (mul_le_mul_of_nonneg_left hl1G hBF))
            (mul_le_mul_of_nonneg_left hl1F hBG)
  have herr_conv : TendstoInProb P (fun n ω ↦ err n (ξ n ω)) := by
    have hDF0 : TendstoInProb P (fun n ω ↦ nF n (ξ n ω) - 0) := by
      simpa only [sub_zero] using hDF_conv
    have hDG0 : TendstoInProb P (fun n ω ↦ nG n (ξ n ω) - 0) := by
      simpa only [sub_zero] using hDG_conv
    have hmul : TendstoInProb P (fun n ω ↦ nF n (ξ n ω) * nG n (ξ n ω)) := by
      simpa only [mul_zero, sub_zero] using hDF0.mul_const_limit hDG0
    exact (hmul.add (hDG_conv.const_mul B_F)).add (hDF_conv.const_mul B_G)
  have h1 := sampleSplit_condMarkov_tendstoInProb hR_meas herr_meas hR_int hR_bound herr_conv
    hO_meas hO_ident hξ_meas hSplit
  have h2_bdd : ∀ n (_ : Ξ n), ∀ o ∈ S₀, |F₀ o * G₀ o| ≤ B_F * B_G := fun _ _ o ho ↦
    (abs_mul _ _).trans_le (mul_le_mul (hF₀_bdd o ho) (hG₀_bdd o ho) (abs_nonneg _) hBF)
  have h2 := sampleSplit_empiricalMean_sub_condExp_tendstoInProb hS₀_meas hS₀_ae
    (F := fun n (_ : Ξ n) o ↦ F₀ o * G₀ o) (mul_nonneg hBF hBG)
    (fun _ ↦ (hF₀_meas.mul hG₀_meas).comp measurable_snd) h2_bdd
    hO_meas hO_ident hO_indep hξ_meas hSplit
  have heq : (fun n ω ↦
      empiricalMean n (O n ω) (fun o ↦ F n (ξ n ω) o * G n (ξ n ω) o) - ∫ o, F₀ o * G₀ o ∂P₀) =
      fun n ω ↦ empiricalMean n (O n ω) (R n (ξ n ω)) +
        (empiricalMean n (O n ω) (fun o ↦ F₀ o * G₀ o) - ∫ o, F₀ o * G₀ o ∂P₀) := by
    ext n ω; simp only [empiricalMean_def, R, Finset.sum_sub_distrib, mul_sub]; ring
  rw [heq]; exact h1.add h2

private lemma sampleSplit_psi_single_and_sq
    {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P₀ : Measure (Obs 𝒳)} [IsProbabilityMeasure P₀]
    {Ω Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ξ n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {O : (n : ℕ) → Ω n → Fin n → Obs 𝒳}
    {ξ : (n : ℕ) → Ω n → Ξ n}
    {S₀ : Set (Obs 𝒳)} (hS₀_meas : MeasurableSet S₀) (hS₀_ae : ∀ᵐ o ∂P₀, o ∈ S₀)
    {F : (n : ℕ) → Ξ n → Obs 𝒳 → ℝ} {F₀ : Obs 𝒳 → ℝ} {B_F : ℝ} (hBF : 0 ≤ B_F)
    (hF_meas : ∀ n, Measurable (Function.uncurry (F n)))
    (hF₀_meas : Measurable F₀) (hF₀_bdd : ∀ o ∈ S₀, |F₀ o| ≤ B_F)
    (hF_memLp : ∀ n u, MemLp (F n u) 2 P₀)
    (hDF_conv : TendstoInProb P (fun n ω ↦ Real.sqrt (∫ o, (F n (ξ n ω) o - F₀ o) ^ 2 ∂P₀)))
    (hO_meas : ∀ n (i : Fin n), Measurable (fun ω ↦ O n ω i))
    (hO_ident : ∀ n (i : Fin n), (P n).map (fun ω ↦ O n ω i) = P₀)
    (hO_indep : ∀ n, iIndepFun (fun i ω ↦ O n ω i) (P n))
    (hξ_meas : ∀ n, Measurable (ξ n)) (hSplit : ∀ n, IndepFun (ξ n) (O n) (P n)) :
    TendstoInProb P (fun n ω ↦ empiricalMean n (O n ω) (F n (ξ n ω)) - ∫ o, F₀ o ∂P₀) ∧
    TendstoInProb P
      (fun n ω ↦ empiricalMean n (O n ω) (fun o ↦ (F n (ξ n ω) o) ^ 2) - ∫ o, (F₀ o) ^ 2 ∂P₀) := by
  have h0 : TendstoInProb P (fun _ _ ↦ Real.sqrt (∫ _ : Obs 𝒳, ((1 : ℝ) - 1) ^ 2 ∂P₀)) := by
    rw [tendstoInProb_iff]; intro ε hε; simp [hε.not_gt]
  have h1 := sampleSplit_prod_moment_tendstoInProb hS₀_meas hS₀_ae hBF zero_le_one hF_meas
    (fun _ ↦ measurable_const) hF₀_meas measurable_const hF₀_bdd (fun _ _ ↦ by norm_num)
    hF_memLp (fun _ _ ↦ memLp_const 1) hDF_conv h0 hO_meas hO_ident hO_indep hξ_meas hSplit
  have h2 := sampleSplit_prod_moment_tendstoInProb hS₀_meas hS₀_ae hBF hBF hF_meas hF_meas hF₀_meas
    hF₀_meas hF₀_bdd hF₀_bdd hF_memLp hF_memLp hDF_conv hDF_conv hO_meas hO_ident hO_indep
    hξ_meas hSplit
  exact ⟨by simpa only [mul_one] using h1, by simpa only [← sq] using h2⟩

private lemma psiA_diff_l2_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P₀ : Measure (Obs 𝒳)} [IsProbabilityMeasure P₀]
    {m r m₀ r₀ : Bool → 𝒳 → ℝ} {c_m : ℝ}
    (hm₀_meas : ∀ z, Measurable (m₀ z)) (hr₀_meas : ∀ z, Measurable (r₀ z))
    (hm₀_sum : ∀ x, m₀ true x + m₀ false x = 1)
    (hm₀_ce : P₀[instrument | covarSigma 𝒳] =ᵐ[P₀] fun o ↦ m₀ true (covariate o))
    (hc_m : 0 < c_m)
    (hm_pos : ∀ᵐ o ∂P₀, c_m ≤ m o.2.2.1 (covariate o))
    (hm₀_pos : ∀ z, ∀ᵐ o ∂P₀, c_m ≤ m₀ z (covariate o))
    (hm_meas : ∀ z, Measurable (m z)) (hr_meas : ∀ z, Measurable (r z))
    (hm_memLp : ∀ z, MemLp (fun o : Obs 𝒳 ↦ m z (covariate o)) 2 P₀)
    (hr_memLp : ∀ z, MemLp (fun o : Obs 𝒳 ↦ r z (covariate o)) 2 P₀)
    (hm₀_memLp : ∀ z, MemLp (fun o : Obs 𝒳 ↦ m₀ z (covariate o)) 2 P₀)
    (hr₀_memLp : ∀ z, MemLp (fun o : Obs 𝒳 ↦ r₀ z (covariate o)) 2 P₀)
    (hFA_meas : Measurable (psiA m r)) (hA₀_meas : Measurable (psiA m₀ r₀))
    (hr₀_ae : ∀ z, ∀ᵐ o ∂P₀, |r₀ z (covariate o)| ≤ 1) :
    MemLp (fun o ↦ psiA m r o - psiA m₀ r₀ o) 2 P₀ ∧
      Real.sqrt (∫ o, (psiA m r o - psiA m₀ r₀ o) ^ 2 ∂P₀) ≤
        (2 * c_m⁻¹ ^ 2) *
          Real.sqrt (∫ o, (m o.2.2.1 (covariate o) - m₀ o.2.2.1 (covariate o)) ^ 2 ∂P₀) +
        (c_m⁻¹ + 2 * Real.sqrt c_m⁻¹) *
          Real.sqrt (∫ o, (r o.2.2.1 (covariate o) - r₀ o.2.2.1 (covariate o)) ^ 2 ∂P₀) := by
  refine l2_arm_combo_le (d1 := fun z x ↦ m z x - m₀ z x) (d2 := fun z x ↦ r z x - r₀ z x)
    (c1 := 2 * c_m⁻¹ ^ 2) (c2 := c_m⁻¹)
    hm₀_meas hm₀_sum hm₀_ce hc_m hm₀_pos (by positivity) (inv_nonneg.mpr hc_m.le)
    (fun z ↦ (hm_meas z).sub (hm₀_meas z)) (fun z ↦ (hr_meas z).sub (hr₀_meas z))
    (fun z ↦ (hm_memLp z).sub (hm₀_memLp z)) (fun z ↦ (hr_memLp z).sub (hr₀_memLp z))
    (hFA_meas.sub hA₀_meas) ?_
  filter_upwards [hr₀_ae true, hr₀_ae false, hm_pos, hm₀_pos true, hm₀_pos false]
    with o ho1 ho0 hmp hm0t hm0f
  have hm₀_o : c_m ≤ m₀ o.2.2.1 (covariate o) := by
    cases o.2.2.1 with | false => exact hm0f | true => exact hm0t
  have htr : |treatment o| ≤ 1 := by rcases o with ⟨_, a, _, _⟩; cases a <;> simp
  have hle := psiCore_sub_abs_le (f := r) hc_m hmp hm₀_o htr ho1 ho0
  simpa only [psiA_def, one_add_one_eq_two] using hle

private lemma psiB_diff_l2_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P₀ : Measure (Obs 𝒳)} [IsProbabilityMeasure P₀]
    {m g m₀ g₀ : Bool → 𝒳 → ℝ} {c_m C_Y : ℝ}
    (hm₀_meas : ∀ z, Measurable (m₀ z)) (hg₀_meas : ∀ z, Measurable (g₀ z))
    (hm₀_sum : ∀ x, m₀ true x + m₀ false x = 1)
    (hm₀_ce : P₀[instrument | covarSigma 𝒳] =ᵐ[P₀] fun o ↦ m₀ true (covariate o))
    (hc_m : 0 < c_m) (hCY_nn : 0 ≤ C_Y)
    (hm_pos : ∀ᵐ o ∂P₀, c_m ≤ m o.2.2.1 (covariate o))
    (hm₀_pos : ∀ z, ∀ᵐ o ∂P₀, c_m ≤ m₀ z (covariate o))
    (hm_meas : ∀ z, Measurable (m z)) (hg_meas : ∀ z, Measurable (g z))
    (hm_memLp : ∀ z, MemLp (fun o : Obs 𝒳 ↦ m z (covariate o)) 2 P₀)
    (hg_memLp : ∀ z, MemLp (fun o : Obs 𝒳 ↦ g z (covariate o)) 2 P₀)
    (hm₀_memLp : ∀ z, MemLp (fun o : Obs 𝒳 ↦ m₀ z (covariate o)) 2 P₀)
    (hg₀_memLp : ∀ z, MemLp (fun o : Obs 𝒳 ↦ g₀ z (covariate o)) 2 P₀)
    (hFB_meas : Measurable (psiB m g)) (hB₀_meas : Measurable (psiB m₀ g₀))
    (hY_bdd : ∀ᵐ o ∂P₀, |outcome o| ≤ C_Y)
    (hg₀_ae : ∀ z, ∀ᵐ o ∂P₀, |g₀ z (covariate o)| ≤ C_Y) :
    MemLp (fun o ↦ psiB m g o - psiB m₀ g₀ o) 2 P₀ ∧
      Real.sqrt (∫ o, (psiB m g o - psiB m₀ g₀ o) ^ 2 ∂P₀) ≤
        (2 * C_Y * c_m⁻¹ ^ 2) *
          Real.sqrt (∫ o, (m o.2.2.1 (covariate o) - m₀ o.2.2.1 (covariate o)) ^ 2 ∂P₀) +
        (c_m⁻¹ + 2 * Real.sqrt c_m⁻¹) *
          Real.sqrt (∫ o, (g o.2.2.1 (covariate o) - g₀ o.2.2.1 (covariate o)) ^ 2 ∂P₀) := by
  refine l2_arm_combo_le (d1 := fun z x ↦ m z x - m₀ z x) (d2 := fun z x ↦ g z x - g₀ z x)
    (c1 := 2 * C_Y * c_m⁻¹ ^ 2) (c2 := c_m⁻¹)
    hm₀_meas hm₀_sum hm₀_ce hc_m hm₀_pos (by positivity) (inv_nonneg.mpr hc_m.le)
    (fun z ↦ (hm_meas z).sub (hm₀_meas z)) (fun z ↦ (hg_meas z).sub (hg₀_meas z))
    (fun z ↦ (hm_memLp z).sub (hm₀_memLp z)) (fun z ↦ (hg_memLp z).sub (hg₀_memLp z))
    (hFB_meas.sub hB₀_meas) ?_
  filter_upwards [hY_bdd, hg₀_ae true, hg₀_ae false, hm_pos, hm₀_pos true, hm₀_pos false]
    with o hoY ho1 ho0 hmp hm0t hm0f
  have hm₀_o : c_m ≤ m₀ o.2.2.1 (covariate o) := by
    cases o.2.2.1 with | false => exact hm0f | true => exact hm0t
  have hle := psiCore_sub_abs_le (f := g) hc_m hmp hm₀_o hoY ho1 ho0
  simpa only [psiB_def, ← two_mul] using hle

private lemma sampleSplit_psiA_arm {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P₀ : Measure (Obs 𝒳)} [IsProbabilityMeasure P₀]
    {Ω Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ξ n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {O : (n : ℕ) → Ω n → Fin n → Obs 𝒳} {ξ : (n : ℕ) → Ω n → Ξ n}
    {S₀ : Set (Obs 𝒳)} (hS₀_meas : MeasurableSet S₀) (hS₀_ae : ∀ᵐ o ∂P₀, o ∈ S₀)
    {mHat rHat : (n : ℕ) → Ξ n → Bool → 𝒳 → ℝ} {m₀ r₀ : Bool → 𝒳 → ℝ} {c_m : ℝ}
    (hm₀_meas : ∀ z, Measurable (m₀ z)) (hr₀_meas : ∀ z, Measurable (r₀ z))
    (hm₀_sum : ∀ x, m₀ true x + m₀ false x = 1)
    (hm₀_ce : P₀[instrument | covarSigma 𝒳] =ᵐ[P₀] fun o ↦ m₀ true (covariate o))
    (hc_m : 0 < c_m)
    (hm₀_pos : ∀ z, ∀ᵐ o ∂P₀, c_m ≤ m₀ z (covariate o))
    (hmHat_pos : ∀ n u, ∀ᵐ o ∂P₀, c_m ≤ mHat n u o.2.2.1 (covariate o))
    (hr₀_ae : ∀ z, ∀ᵐ o ∂P₀, |r₀ z (covariate o)| ≤ 1)
    (hA₀_bdd : ∀ o ∈ S₀, |psiA m₀ r₀ o| ≤ c_m⁻¹ * 2 + 2)
    (hm₀_memLp : ∀ z, MemLp (fun o : Obs 𝒳 ↦ m₀ z (covariate o)) 2 P₀)
    (hO_meas : ∀ n (i : Fin n), Measurable (fun ω ↦ O n ω i))
    (hO_ident : ∀ n (i : Fin n), (P n).map (fun ω ↦ O n ω i) = P₀)
    (hO_indep : ∀ n, iIndepFun (fun i ω ↦ O n ω i) (P n)) (hξ_meas : ∀ n, Measurable (ξ n))
    (hmHat_meas : ∀ n z, Measurable (fun p : Ξ n × 𝒳 ↦ mHat n p.1 z p.2))
    (hrHat_meas : ∀ n z, Measurable (fun p : Ξ n × 𝒳 ↦ rHat n p.1 z p.2))
    (hmHat_memLp : ∀ n u z, MemLp (fun o : Obs 𝒳 ↦ mHat n u z (covariate o)) 2 P₀)
    (hrHat_memLp : ∀ n u z, MemLp (fun o : Obs 𝒳 ↦ rHat n u z (covariate o)) 2 P₀)
    (hSplit : ∀ n, IndepFun (ξ n) (O n) (P n))
    (hm_conv : TendstoInProb P (fun n ω ↦
      Real.sqrt (∫ o, (mHat n (ξ n ω) o.2.2.1 (covariate o) - m₀ o.2.2.1 (covariate o)) ^ 2 ∂P₀)))
    (hr_conv : TendstoInProb P (fun n ω ↦ Real.sqrt
      (∫ o, (rHat n (ξ n ω) o.2.2.1 (covariate o) - r₀ o.2.2.1 (covariate o)) ^ 2 ∂P₀))) :
    (∀ n, Measurable (Function.uncurry fun u : Ξ n ↦ psiA (mHat n u) (rHat n u))) ∧
    Measurable (psiA m₀ r₀) ∧ (∀ n u, MemLp (psiA (mHat n u) (rHat n u)) 2 P₀) ∧
    TendstoInProb P (fun n ω ↦
      Real.sqrt (∫ o, (psiA (mHat n (ξ n ω)) (rHat n (ξ n ω)) o - psiA m₀ r₀ o) ^ 2 ∂P₀)) ∧
    TendstoInProb P (fun n ω ↦
      empiricalMean n (O n ω) (psiA (mHat n (ξ n ω)) (rHat n (ξ n ω))) - ∫ o, psiA m₀ r₀ o ∂P₀) ∧
    TendstoInProb P (fun n ω ↦ empiricalMean n (O n ω)
      (fun o ↦ (psiA (mHat n (ξ n ω)) (rHat n (ξ n ω)) o) ^ 2) - ∫ o, (psiA m₀ r₀ o) ^ 2 ∂P₀) := by
  have hr₀_memLp (z : Bool) : MemLp (fun o : Obs 𝒳 ↦ r₀ z (covariate o)) 2 P₀ :=
    MemLp.of_bound ((hr₀_meas z).comp measurable_covariate_obs).aestronglyMeasurable 1
      (by filter_upwards [hr₀_ae z] with o ho; simpa [Real.norm_eq_abs] using ho)
  have hFA_meas (n : ℕ) := measurable_psiA_joint (hmHat_meas n) (hrHat_meas n)
  have hA₀_meas : Measurable (psiA m₀ r₀) :=
    (measurable_psiA_joint (Ω' := Unit) (m := fun _ ↦ m₀) (r := fun _ ↦ r₀)
      (fun z ↦ (hm₀_meas z).comp measurable_snd) (fun z ↦ (hr₀_meas z).comp measurable_snd)).comp
      ((measurable_const (a := ())).prodMk measurable_id)
  have hA₀_memLp : MemLp (psiA m₀ r₀) 2 P₀ := MemLp.of_bound hA₀_meas.aestronglyMeasurable
    (c_m⁻¹ * 2 + 2)
    (by filter_upwards [hS₀_ae] with o ho; simpa [Real.norm_eq_abs] using hA₀_bdd o ho)
  have hDA_est (n : ℕ) (u : Ξ n) := psiA_diff_l2_le hm₀_meas hr₀_meas hm₀_sum hm₀_ce hc_m
    (hmHat_pos n u) hm₀_pos (fun z ↦ (hmHat_meas n z).comp (measurable_const.prodMk measurable_id))
    (fun z ↦ (hrHat_meas n z).comp (measurable_const.prodMk measurable_id)) (hmHat_memLp n u)
    (hrHat_memLp n u) hm₀_memLp hr₀_memLp
    ((hFA_meas n).comp (measurable_const.prodMk measurable_id)) hA₀_meas hr₀_ae
  have hFA_memLp (n : ℕ) (u : Ξ n) : MemLp (psiA (mHat n u) (rHat n u)) 2 P₀ := by
    have heq : psiA (mHat n u) (rHat n u) =
        (fun o ↦ psiA (mHat n u) (rHat n u) o - psiA m₀ r₀ o) + psiA m₀ r₀ := by ext o; simp
    rw [heq]; exact (hDA_est n u).1.add hA₀_memLp
  have hDA_conv : TendstoInProb P (fun n ω ↦
      Real.sqrt (∫ o, (psiA (mHat n (ξ n ω)) (rHat n (ξ n ω)) o - psiA m₀ r₀ o) ^ 2 ∂P₀)) :=
    tendstoInProb_of_abs_le ((hm_conv.const_mul (2 * c_m⁻¹ ^ 2)).add
      (hr_conv.const_mul (c_m⁻¹ + 2 * Real.sqrt c_m⁻¹)))
      fun n ω ↦ by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact (hDA_est n (ξ n ω)).2
  have hA12 := sampleSplit_psi_single_and_sq hS₀_meas hS₀_ae (by positivity)
    (F := fun n u ↦ psiA (mHat n u) (rHat n u)) (F₀ := psiA m₀ r₀) hFA_meas hA₀_meas hA₀_bdd
    hFA_memLp hDA_conv hO_meas hO_ident hO_indep hξ_meas hSplit
  exact ⟨hFA_meas, hA₀_meas, hFA_memLp, hDA_conv, hA12.1, hA12.2⟩

private lemma sampleSplit_psiB_arm {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P₀ : Measure (Obs 𝒳)} [IsProbabilityMeasure P₀]
    {Ω Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ξ n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {O : (n : ℕ) → Ω n → Fin n → Obs 𝒳} {ξ : (n : ℕ) → Ω n → Ξ n}
    {S₀ : Set (Obs 𝒳)} (hS₀_meas : MeasurableSet S₀) (hS₀_ae : ∀ᵐ o ∂P₀, o ∈ S₀)
    {mHat gHat : (n : ℕ) → Ξ n → Bool → 𝒳 → ℝ} {m₀ g₀ : Bool → 𝒳 → ℝ} {c_m C_Y : ℝ}
    (hm₀_meas : ∀ z, Measurable (m₀ z)) (hg₀_meas : ∀ z, Measurable (g₀ z))
    (hm₀_sum : ∀ x, m₀ true x + m₀ false x = 1)
    (hm₀_ce : P₀[instrument | covarSigma 𝒳] =ᵐ[P₀] fun o ↦ m₀ true (covariate o))
    (hc_m : 0 < c_m) (hCY_nn : 0 ≤ C_Y)
    (hm₀_pos : ∀ z, ∀ᵐ o ∂P₀, c_m ≤ m₀ z (covariate o))
    (hmHat_pos : ∀ n u, ∀ᵐ o ∂P₀, c_m ≤ mHat n u o.2.2.1 (covariate o))
    (hY_bdd : ∀ᵐ o ∂P₀, |outcome o| ≤ C_Y) (hg₀_ae : ∀ z, ∀ᵐ o ∂P₀, |g₀ z (covariate o)| ≤ C_Y)
    (hB₀_bdd : ∀ o ∈ S₀, |psiB m₀ g₀ o| ≤ c_m⁻¹ * (2 * C_Y) + 2 * C_Y)
    (hm₀_memLp : ∀ z, MemLp (fun o : Obs 𝒳 ↦ m₀ z (covariate o)) 2 P₀)
    (hO_meas : ∀ n (i : Fin n), Measurable (fun ω ↦ O n ω i))
    (hO_ident : ∀ n (i : Fin n), (P n).map (fun ω ↦ O n ω i) = P₀)
    (hO_indep : ∀ n, iIndepFun (fun i ω ↦ O n ω i) (P n)) (hξ_meas : ∀ n, Measurable (ξ n))
    (hmHat_meas : ∀ n z, Measurable (fun p : Ξ n × 𝒳 ↦ mHat n p.1 z p.2))
    (hgHat_meas : ∀ n z, Measurable (fun p : Ξ n × 𝒳 ↦ gHat n p.1 z p.2))
    (hmHat_memLp : ∀ n u z, MemLp (fun o : Obs 𝒳 ↦ mHat n u z (covariate o)) 2 P₀)
    (hgHat_memLp : ∀ n u z, MemLp (fun o : Obs 𝒳 ↦ gHat n u z (covariate o)) 2 P₀)
    (hSplit : ∀ n, IndepFun (ξ n) (O n) (P n))
    (hm_conv : TendstoInProb P (fun n ω ↦
      Real.sqrt (∫ o, (mHat n (ξ n ω) o.2.2.1 (covariate o) - m₀ o.2.2.1 (covariate o)) ^ 2 ∂P₀)))
    (hg_conv : TendstoInProb P (fun n ω ↦ Real.sqrt
      (∫ o, (gHat n (ξ n ω) o.2.2.1 (covariate o) - g₀ o.2.2.1 (covariate o)) ^ 2 ∂P₀))) :
    (∀ n, Measurable (Function.uncurry fun u : Ξ n ↦ psiB (mHat n u) (gHat n u))) ∧
    Measurable (psiB m₀ g₀) ∧ (∀ n u, MemLp (psiB (mHat n u) (gHat n u)) 2 P₀) ∧
    TendstoInProb P (fun n ω ↦
      Real.sqrt (∫ o, (psiB (mHat n (ξ n ω)) (gHat n (ξ n ω)) o - psiB m₀ g₀ o) ^ 2 ∂P₀)) ∧
    TendstoInProb P (fun n ω ↦
      empiricalMean n (O n ω) (psiB (mHat n (ξ n ω)) (gHat n (ξ n ω))) - ∫ o, psiB m₀ g₀ o ∂P₀) ∧
    TendstoInProb P (fun n ω ↦ empiricalMean n (O n ω)
      (fun o ↦ (psiB (mHat n (ξ n ω)) (gHat n (ξ n ω)) o) ^ 2) - ∫ o, (psiB m₀ g₀ o) ^ 2 ∂P₀) := by
  have hg₀_memLp (z : Bool) : MemLp (fun o : Obs 𝒳 ↦ g₀ z (covariate o)) 2 P₀ :=
    MemLp.of_bound ((hg₀_meas z).comp measurable_covariate_obs).aestronglyMeasurable C_Y
      (by filter_upwards [hg₀_ae z] with o ho; simpa [Real.norm_eq_abs] using ho)
  have hFB_meas (n : ℕ) := measurable_psiB_joint (hmHat_meas n) (hgHat_meas n)
  have hB₀_meas : Measurable (psiB m₀ g₀) :=
    (measurable_psiB_joint (Ω' := Unit) (m := fun _ ↦ m₀) (g := fun _ ↦ g₀)
      (fun z ↦ (hm₀_meas z).comp measurable_snd) (fun z ↦ (hg₀_meas z).comp measurable_snd)).comp
      ((measurable_const (a := ())).prodMk measurable_id)
  have hB₀_memLp : MemLp (psiB m₀ g₀) 2 P₀ :=
    MemLp.of_bound hB₀_meas.aestronglyMeasurable (c_m⁻¹ * (2 * C_Y) + 2 * C_Y)
      (by filter_upwards [hS₀_ae] with o ho; simpa [Real.norm_eq_abs] using hB₀_bdd o ho)
  have hDB_est (n : ℕ) (u : Ξ n) := psiB_diff_l2_le hm₀_meas hg₀_meas hm₀_sum hm₀_ce hc_m hCY_nn
    (hmHat_pos n u) hm₀_pos (fun z ↦ (hmHat_meas n z).comp (measurable_const.prodMk measurable_id))
    (fun z ↦ (hgHat_meas n z).comp (measurable_const.prodMk measurable_id)) (hmHat_memLp n u)
    (hgHat_memLp n u) hm₀_memLp hg₀_memLp
    ((hFB_meas n).comp (measurable_const.prodMk measurable_id)) hB₀_meas hY_bdd hg₀_ae
  have hFB_memLp (n : ℕ) (u : Ξ n) : MemLp (psiB (mHat n u) (gHat n u)) 2 P₀ := by
    have heq : psiB (mHat n u) (gHat n u) =
        (fun o ↦ psiB (mHat n u) (gHat n u) o - psiB m₀ g₀ o) + psiB m₀ g₀ := by ext o; simp
    rw [heq]; exact (hDB_est n u).1.add hB₀_memLp
  have hDB_conv : TendstoInProb P (fun n ω ↦
      Real.sqrt (∫ o, (psiB (mHat n (ξ n ω)) (gHat n (ξ n ω)) o - psiB m₀ g₀ o) ^ 2 ∂P₀)) :=
    tendstoInProb_of_abs_le ((hm_conv.const_mul (2 * C_Y * c_m⁻¹ ^ 2)).add
      (hg_conv.const_mul (c_m⁻¹ + 2 * Real.sqrt c_m⁻¹)))
      fun n ω ↦ by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact (hDB_est n (ξ n ω)).2
  have hB12 := sampleSplit_psi_single_and_sq hS₀_meas hS₀_ae (by positivity)
    (F := fun n u ↦ psiB (mHat n u) (gHat n u)) (F₀ := psiB m₀ g₀) hFB_meas hB₀_meas hB₀_bdd
    hFB_memLp hDB_conv hO_meas hO_ident hO_indep hξ_meas hSplit
  exact ⟨hFB_meas, hB₀_meas, hFB_memLp, hDB_conv, hB12.1, hB12.2⟩

/-- **Sample-Splitting Moment Convergence** (Equations (2)–(6)):
under i.i.d. observations `O n ω : Fin n → Obs 𝒳` with law `P₀`, nuisances
`(mHat n (ξ n ω), rHat n (ξ n ω), gHat n (ξ n ω))` trained on an independent auxiliary sample
`ξ n ω : Ξ n`, almost-surely bounded outcome `Y`, almost-sure propensity overlap `c_m > 0`,
square-integrable estimated nuisances, and $L^2(P_0)$ nuisance consistency in probability, the
empirical first, second, and cross moments of $\psi_{a,\widehat{\eta}}$ and
$\psi_{b,\widehat{\eta}}$ converge in probability to their population counterparts under `P₀`. -/
theorem sampleSplit_psi_moments_tendstoInProb
    {𝒳 : Type*} [MeasurableSpace 𝒳] {P₀ : Measure (Obs 𝒳)} [IsProbabilityMeasure P₀]
    {Ω Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ξ n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {O : (n : ℕ) → Ω n → Fin n → Obs 𝒳} {ξ : (n : ℕ) → Ω n → Ξ n}
    {mHat rHat gHat : (n : ℕ) → Ξ n → Bool → 𝒳 → ℝ} {m₀ r₀ g₀ : Bool → 𝒳 → ℝ} {c_m C_Y : ℝ}
    (hnuis : IsTrueNuisance P₀ m₀ r₀ g₀) (hc_m : 0 < c_m)
    (hm₀_pos : ∀ z, ∀ᵐ o ∂P₀, c_m ≤ m₀ z (covariate o))
    (hmHat_pos : ∀ n u, ∀ᵐ o ∂P₀, c_m ≤ mHat n u o.2.2.1 (covariate o))
    (hY_bdd : ∀ᵐ o ∂P₀, |outcome o| ≤ C_Y)
    (hO_meas : ∀ n (i : Fin n), Measurable (fun ω ↦ O n ω i))
    (hO_ident : ∀ n (i : Fin n), (P n).map (fun ω ↦ O n ω i) = P₀)
    (hO_indep : ∀ n, iIndepFun (fun i ω ↦ O n ω i) (P n)) (hξ_meas : ∀ n, Measurable (ξ n))
    (hmHat_meas : ∀ n z, Measurable (fun p : Ξ n × 𝒳 ↦ mHat n p.1 z p.2))
    (hrHat_meas : ∀ n z, Measurable (fun p : Ξ n × 𝒳 ↦ rHat n p.1 z p.2))
    (hgHat_meas : ∀ n z, Measurable (fun p : Ξ n × 𝒳 ↦ gHat n p.1 z p.2))
    (hmHat_memLp : ∀ n u z, MemLp (fun o : Obs 𝒳 ↦ mHat n u z (covariate o)) 2 P₀)
    (hrHat_memLp : ∀ n u z, MemLp (fun o : Obs 𝒳 ↦ rHat n u z (covariate o)) 2 P₀)
    (hgHat_memLp : ∀ n u z, MemLp (fun o : Obs 𝒳 ↦ gHat n u z (covariate o)) 2 P₀)
    (hSplit : ∀ n, IndepFun (ξ n) (O n) (P n))
    (hm_conv : TendstoInProb P (fun n ω ↦
      Real.sqrt (∫ o, (mHat n (ξ n ω) o.2.2.1 (covariate o) - m₀ o.2.2.1 (covariate o)) ^ 2 ∂P₀)))
    (hr_conv : TendstoInProb P (fun n ω ↦ Real.sqrt
      (∫ o, (rHat n (ξ n ω) o.2.2.1 (covariate o) - r₀ o.2.2.1 (covariate o)) ^ 2 ∂P₀)))
    (hg_conv : TendstoInProb P (fun n ω ↦ Real.sqrt
      (∫ o, (gHat n (ξ n ω) o.2.2.1 (covariate o) - g₀ o.2.2.1 (covariate o)) ^ 2 ∂P₀))) :
    TendstoInProb P (fun n ω ↦
      empiricalMean n (O n ω) (psiA (mHat n (ξ n ω)) (rHat n (ξ n ω))) - ∫ o, psiA m₀ r₀ o ∂P₀) ∧
    TendstoInProb P (fun n ω ↦ empiricalMean n (O n ω)
      (fun o ↦ (psiA (mHat n (ξ n ω)) (rHat n (ξ n ω)) o) ^ 2) - ∫ o, (psiA m₀ r₀ o) ^ 2 ∂P₀) ∧
    TendstoInProb P (fun n ω ↦
      empiricalMean n (O n ω) (psiB (mHat n (ξ n ω)) (gHat n (ξ n ω))) - ∫ o, psiB m₀ g₀ o ∂P₀) ∧
    TendstoInProb P (fun n ω ↦ empiricalMean n (O n ω)
      (fun o ↦ (psiB (mHat n (ξ n ω)) (gHat n (ξ n ω)) o) ^ 2) - ∫ o, (psiB m₀ g₀ o) ^ 2 ∂P₀) ∧
    TendstoInProb P (fun n ω ↦ empiricalMean n (O n ω)
        (fun o ↦ psiA (mHat n (ξ n ω)) (rHat n (ξ n ω)) o *
          psiB (mHat n (ξ n ω)) (gHat n (ξ n ω)) o) -
      ∫ o, psiA m₀ r₀ o * psiB m₀ g₀ o ∂P₀) := by
  obtain ⟨hCY_nn, hr₀_ae, hg₀_ae⟩ := trueNuisance_ae_bounds hnuis hc_m hm₀_pos hY_bdd
  rw [isTrueNuisance_iff] at hnuis
  rcases hnuis with ⟨hm₀_meas, hr₀_meas, hg₀_meas, hm₀_sum, hm₀_ce, _, _⟩
  obtain ⟨S₀, hS₀_meas, hS₀_ae, hS₀_Y, hS₀_r, hS₀_g, hS₀_m⟩ :
      ∃ S₀ : Set (Obs 𝒳), MeasurableSet S₀ ∧ (∀ᵐ o ∂P₀, o ∈ S₀) ∧
        (∀ o ∈ S₀, |outcome o| ≤ C_Y) ∧ (∀ o ∈ S₀, ∀ z, |r₀ z (covariate o)| ≤ 1) ∧
        (∀ o ∈ S₀, ∀ z, |g₀ z (covariate o)| ≤ C_Y) ∧
        (∀ o ∈ S₀, ∀ z, c_m ≤ m₀ z (covariate o)) := by
    refine ⟨{o | |outcome o| ≤ C_Y ∧ |r₀ true (covariate o)| ≤ 1 ∧ |r₀ false (covariate o)| ≤ 1 ∧
      |g₀ true (covariate o)| ≤ C_Y ∧ |g₀ false (covariate o)| ≤ C_Y ∧
      c_m ≤ m₀ true (covariate o) ∧ c_m ≤ m₀ false (covariate o)}, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have mAbs {f : 𝒳 → ℝ} (hf : Measurable f) (C : ℝ) :
          MeasurableSet {o : Obs 𝒳 | |f (covariate o)| ≤ C} :=
        measurableSet_le (continuous_abs.measurable.comp (hf.comp measurable_covariate_obs))
          measurable_const
      have mLow {f : 𝒳 → ℝ} (hf : Measurable f) :
          MeasurableSet {o : Obs 𝒳 | c_m ≤ f (covariate o)} :=
        measurableSet_le measurable_const (hf.comp measurable_covariate_obs)
      exact (measurableSet_le (continuous_abs.measurable.comp measurable_outcome_obs)
        measurable_const).inter ((mAbs (hr₀_meas true) 1).inter ((mAbs (hr₀_meas false) 1).inter
        ((mAbs (hg₀_meas true) C_Y).inter ((mAbs (hg₀_meas false) C_Y).inter
        ((mLow (hm₀_meas true)).inter (mLow (hm₀_meas false)))))))
    · exact hY_bdd.and ((hr₀_ae true).and ((hr₀_ae false).and ((hg₀_ae true).and
        ((hg₀_ae false).and ((hm₀_pos true).and (hm₀_pos false))))))
    · exact fun _ ho ↦ ho.1
    · intro o ho z; cases z with | false => exact ho.2.2.1 | true => exact ho.2.1
    · intro o ho z; cases z with | false => exact ho.2.2.2.2.1 | true => exact ho.2.2.2.1
    · intro o ho z; cases z with | false => exact ho.2.2.2.2.2.2 | true => exact ho.2.2.2.2.2.1
  have hA₀_bdd : ∀ o ∈ S₀, |psiA m₀ r₀ o| ≤ c_m⁻¹ * 2 + 2 := fun o ho ↦ by
    have htr : |treatment o| ≤ 1 := by rcases o with ⟨_, a, _, _⟩; cases a <;> simp
    simpa only [psiA_def, one_add_one_eq_two, mul_one] using
      psiCore_abs_le hc_m (hS₀_m o ho o.2.2.1) htr (hS₀_r o ho true) (hS₀_r o ho false)
  have hB₀_bdd : ∀ o ∈ S₀, |psiB m₀ g₀ o| ≤ c_m⁻¹ * (2 * C_Y) + 2 * C_Y := fun o ho ↦ by
    simpa only [psiB_def, ← two_mul] using
      psiCore_abs_le hc_m (hS₀_m o ho o.2.2.1) (hS₀_Y o ho) (hS₀_g o ho true) (hS₀_g o ho false)
  have hm₀_memLp (z : Bool) : MemLp (fun o : Obs 𝒳 ↦ m₀ z (covariate o)) 2 P₀ := by
    refine MemLp.of_bound ((hm₀_meas z).comp measurable_covariate_obs).aestronglyMeasurable 1 ?_
    filter_upwards [hm₀_pos true, hm₀_pos false] with o h1 h0
    have hpos : 0 < m₀ z (covariate o) := by
      cases z with | false => exact hc_m.trans_le h0 | true => exact hc_m.trans_le h1
    rw [Real.norm_eq_abs, abs_of_pos hpos]
    cases z <;> linarith [hm₀_sum (covariate o), hc_m.trans_le h1, hc_m.trans_le h0]
  obtain ⟨hFA_meas, hA₀_meas, hFA_memLp, hDA_conv, hA1, hA2⟩ := sampleSplit_psiA_arm hS₀_meas hS₀_ae
    hm₀_meas hr₀_meas hm₀_sum hm₀_ce hc_m hm₀_pos hmHat_pos hr₀_ae hA₀_bdd hm₀_memLp hO_meas
    hO_ident hO_indep hξ_meas hmHat_meas hrHat_meas hmHat_memLp hrHat_memLp hSplit hm_conv hr_conv
  obtain ⟨hFB_meas, hB₀_meas, hFB_memLp, hDB_conv, hB1, hB2⟩ := sampleSplit_psiB_arm hS₀_meas hS₀_ae
    hm₀_meas hg₀_meas hm₀_sum hm₀_ce hc_m hCY_nn hm₀_pos hmHat_pos hY_bdd hg₀_ae hB₀_bdd hm₀_memLp
    hO_meas hO_ident hO_indep hξ_meas hmHat_meas hgHat_meas hmHat_memLp hgHat_memLp hSplit hm_conv
    hg_conv
  have hAB := sampleSplit_prod_moment_tendstoInProb hS₀_meas hS₀_ae (by positivity) (by positivity)
    (F := fun n u ↦ psiA (mHat n u) (rHat n u)) (G := fun n u ↦ psiB (mHat n u) (gHat n u))
    (F₀ := psiA m₀ r₀) (G₀ := psiB m₀ g₀) hFA_meas hFB_meas hA₀_meas hB₀_meas hA₀_bdd hB₀_bdd
    hFA_memLp hFB_memLp hDA_conv hDB_conv hO_meas hO_ident hO_indep hξ_meas hSplit
  exact ⟨hA1, hA2, hB1, hB2, hAB⟩

/-- Consistency of the DRML estimator $\widehat{\varphi}_n \xrightarrow{P_n} \varphi(P_0)$
(lines 169–189). -/
theorem drmlEst_tendstoInProb
    {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P₀ : Measure (Obs 𝒳)} [IsProbabilityMeasure P₀]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {O : (n : ℕ) → Ω n → Fin n → Obs 𝒳}
    {mHat rHat gHat : (n : ℕ) → Ω n → Bool → 𝒳 → ℝ} {m₀ r₀ g₀ : Bool → 𝒳 → ℝ} {c_m : ℝ}
    (hnuis : IsTrueNuisance P₀ m₀ r₀ g₀) (hc_m : 0 < c_m)
    (hm₀_pos : ∀ z, ∀ᵐ o ∂P₀, c_m ≤ m₀ z (covariate o)) (hY_int : Integrable outcome P₀)
    (hg_int : ∀ z, Integrable (fun o : Obs 𝒳 ↦ g₀ z (covariate o)) P₀)
    (hr_int : ∀ z, Integrable (fun o : Obs 𝒳 ↦ r₀ z (covariate o)) P₀)
    (hμ_a_ne : ∫ o, psiA m₀ r₀ o ∂P₀ ≠ 0)
    (hA_conv : TendstoInProb P (fun n ω ↦
      empiricalMean n (O n ω) (psiA (mHat n ω) (rHat n ω)) - ∫ o, psiA m₀ r₀ o ∂P₀))
    (hB_conv : TendstoInProb P (fun n ω ↦
      empiricalMean n (O n ω) (psiB (mHat n ω) (gHat n ω)) - ∫ o, psiB m₀ g₀ o ∂P₀)) :
    TendstoInProb P (fun n ω ↦
      drmlEst n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω) - lateFunctional P₀ r₀ g₀) := by
  rw [lateFunctional_eq_div_integral_psi hnuis hc_m hm₀_pos hY_int hg_int hr_int]
  simpa only [drmlEst_def] using hB_conv.div_const_limit hμ_a_ne hA_conv

private lemma drmlVarEst_num_tendstoInProb {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {Φ A₂ B₂ M : (n : ℕ) → Ω n → ℝ} {φ₀ μa2 μb2 μab : ℝ}
    (hΦ : TendstoInProb P (fun n ω ↦ Φ n ω - φ₀)) (hA₂ : TendstoInProb P (fun n ω ↦ A₂ n ω - μa2))
    (hB₂ : TendstoInProb P (fun n ω ↦ B₂ n ω - μb2))
    (hM : TendstoInProb P (fun n ω ↦ M n ω - μab)) :
    TendstoInProb P (fun n ω ↦
      (B₂ n ω - 2 * Φ n ω * M n ω + (Φ n ω) ^ 2 * A₂ n ω) -
        (μb2 - 2 * φ₀ * μab + φ₀ ^ 2 * μa2)) := by
  have h2Φ : TendstoInProb P (fun n ω ↦ 2 * Φ n ω - 2 * φ₀) := by
    simpa only [mul_sub] using hΦ.const_mul 2
  have h1 := h2Φ.mul_const_limit (a := 2 * φ₀) (b := μab) hM
  have h2 := (hΦ.sq_const_limit (a := φ₀)).mul_const_limit (a := φ₀ ^ 2) (b := μa2) hA₂
  have hcomb := (hB₂.sub h1).add h2
  rw [tendstoInProb_iff] at hcomb ⊢
  intro ε hε
  refine (hcomb ε hε).congr fun n ↦ ?_
  congr 1; ext ω; simp only [mem_ofPred_eq]
  rw [show (B₂ n ω - 2 * Φ n ω * M n ω + (Φ n ω) ^ 2 * A₂ n ω) -
        (μb2 - 2 * φ₀ * μab + φ₀ ^ 2 * μa2) =
      (B₂ n ω - μb2 - (2 * Φ n ω * M n ω - 2 * φ₀ * μab)) +
        (Φ n ω ^ 2 * A₂ n ω - φ₀ ^ 2 * μa2) by ring]

/-- Consistency of the DRML variance estimator
$\widehat{\sigma}_n^2 \xrightarrow{P_n} \sigma^2_{P_0}$ (lines 191–193 and 448). -/
theorem drmlVarEst_tendstoInProb
    {𝒳 : Type*} [MeasurableSpace 𝒳] {P₀ : Measure (Obs 𝒳)} [IsProbabilityMeasure P₀]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {O : (n : ℕ) → Ω n → Fin n → Obs 𝒳}
    {mHat rHat gHat : (n : ℕ) → Ω n → Bool → 𝒳 → ℝ} {m₀ r₀ g₀ : Bool → 𝒳 → ℝ} {c_m : ℝ}
    (hnuis : IsTrueNuisance P₀ m₀ r₀ g₀) (hc_m : 0 < c_m)
    (hm₀_pos : ∀ z, ∀ᵐ o ∂P₀, c_m ≤ m₀ z (covariate o)) (hY_int : Integrable outcome P₀)
    (hg_int : ∀ z, Integrable (fun o : Obs 𝒳 ↦ g₀ z (covariate o)) P₀)
    (hr_int : ∀ z, Integrable (fun o : Obs 𝒳 ↦ r₀ z (covariate o)) P₀)
    (hpsiA2_int : Integrable (fun o ↦ (psiA m₀ r₀ o) ^ 2) P₀)
    (hpsiB2_int : Integrable (fun o ↦ (psiB m₀ g₀ o) ^ 2) P₀)
    (hpsiAB_int : Integrable (fun o ↦ psiA m₀ r₀ o * psiB m₀ g₀ o) P₀)
    (hμ_a_ne : ∫ o, psiA m₀ r₀ o ∂P₀ ≠ 0)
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
    TendstoInProb P (fun n ω ↦
      drmlVarEst n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω) - asympVar P₀ m₀ r₀ g₀) := by
  have hphi_conv := drmlEst_tendstoInProb hnuis hc_m hm₀_pos hY_int hg_int hr_int hμ_a_ne
    hA_conv hB_conv
  have hnum_eq (n : ℕ) (ω : Ω n) :
      empiricalMean n (O n ω) (fun o ↦ (psiB (mHat n ω) (gHat n ω) o -
          drmlEst n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω) * psiA (mHat n ω) (rHat n ω) o) ^ 2) =
      empiricalMean n (O n ω) (fun o ↦ (psiB (mHat n ω) (gHat n ω) o) ^ 2) -
        2 * drmlEst n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω) * empiricalMean n (O n ω)
          (fun o ↦ psiA (mHat n ω) (rHat n ω) o * psiB (mHat n ω) (gHat n ω) o) +
        (drmlEst n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω)) ^ 2 *
          empiricalMean n (O n ω) (fun o ↦ (psiA (mHat n ω) (rHat n ω) o) ^ 2) := by
    rw [empiricalMean_def, empiricalMean_def, empiricalMean_def, empiricalMean_def]
    have hpt (i : Fin n) : (psiB (mHat n ω) (gHat n ω) (O n ω i) -
          drmlEst n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω) *
            psiA (mHat n ω) (rHat n ω) (O n ω i)) ^ 2 =
        (psiB (mHat n ω) (gHat n ω) (O n ω i)) ^ 2 - 2 * drmlEst n (O n ω) (mHat n ω) (rHat n ω)
          (gHat n ω) * (psiA (mHat n ω) (rHat n ω) (O n ω i) *
            psiB (mHat n ω) (gHat n ω) (O n ω i)) + (drmlEst n (O n ω) (mHat n ω) (rHat n ω)
          (gHat n ω)) ^ 2 * (psiA (mHat n ω) (rHat n ω) (O n ω i)) ^ 2 := by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [mul_add, mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    simp only [mul_assoc, mul_left_comm]
  have hpop_eq : ∫ o, (psiB m₀ g₀ o - lateFunctional P₀ r₀ g₀ * psiA m₀ r₀ o) ^ 2 ∂P₀ =
      ∫ o, (psiB m₀ g₀ o) ^ 2 ∂P₀ -
        2 * lateFunctional P₀ r₀ g₀ * ∫ o, psiA m₀ r₀ o * psiB m₀ g₀ o ∂P₀ +
        (lateFunctional P₀ r₀ g₀) ^ 2 * ∫ o, (psiA m₀ r₀ o) ^ 2 ∂P₀ := by
    have h1 := integral_sub hpsiB2_int (hpsiAB_int.const_mul (2 * lateFunctional P₀ r₀ g₀))
    have h2 := integral_add (hpsiB2_int.sub (hpsiAB_int.const_mul (2 * lateFunctional P₀ r₀ g₀)))
      (hpsiA2_int.const_mul ((lateFunctional P₀ r₀ g₀) ^ 2))
    have hlin : ∀ o, (psiB m₀ g₀ o - lateFunctional P₀ r₀ g₀ * psiA m₀ r₀ o) ^ 2 =
        (psiB m₀ g₀ o ^ 2 - 2 * lateFunctional P₀ r₀ g₀ * (psiA m₀ r₀ o * psiB m₀ g₀ o)) +
          lateFunctional P₀ r₀ g₀ ^ 2 * psiA m₀ r₀ o ^ 2 := fun o ↦ by ring
    simp_rw [hlin]
    change ∫ o, ((fun x ↦ psiB m₀ g₀ x ^ 2) -
        fun x ↦ (2 * lateFunctional P₀ r₀ g₀) * (psiA m₀ r₀ x * psiB m₀ g₀ x)) o +
        (fun x ↦ lateFunctional P₀ r₀ g₀ ^ 2 * psiA m₀ r₀ x ^ 2) o ∂P₀ = _
    rw [h2]; dsimp [Pi.sub_apply]; rw [h1, integral_const_mul, integral_const_mul]
  have hnum_conv := drmlVarEst_num_tendstoInProb hphi_conv hA2_conv hB2_conv hAB_conv
  have hcongr : (fun n ω ↦ drmlVarEst n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω) -
        asympVar P₀ m₀ r₀ g₀) = fun n ω ↦
      (empiricalMean n (O n ω) (fun o ↦ (psiB (mHat n ω) (gHat n ω) o) ^ 2) -
        2 * drmlEst n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω) * empiricalMean n (O n ω)
          (fun o ↦ psiA (mHat n ω) (rHat n ω) o * psiB (mHat n ω) (gHat n ω) o) +
        (drmlEst n (O n ω) (mHat n ω) (rHat n ω) (gHat n ω)) ^ 2 *
          empiricalMean n (O n ω) (fun o ↦ (psiA (mHat n ω) (rHat n ω) o) ^ 2)) /
        (empiricalMean n (O n ω) (psiA (mHat n ω) (rHat n ω))) ^ 2 -
      (∫ o, (psiB m₀ g₀ o) ^ 2 ∂P₀ - 2 * lateFunctional P₀ r₀ g₀ *
        ∫ o, psiA m₀ r₀ o * psiB m₀ g₀ o ∂P₀ +
        (lateFunctional P₀ r₀ g₀) ^ 2 * ∫ o, (psiA m₀ r₀ o) ^ 2 ∂P₀) /
        (∫ o, psiA m₀ r₀ o ∂P₀) ^ 2 := by
    ext n ω
    rw [drmlVarEst_def, hnum_eq n ω, asympVar_eq_div hnuis hc_m hm₀_pos hr_int, hpop_eq]
  rw [hcongr]
  exact hnum_conv.div_const_limit (pow_ne_zero 2 hμ_a_ne) hA_conv.sq_const_limit
end SampleSplitWLLN
end Papers.arxiv_2506_10449
end
