module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakob R. Juergens, "Jackknife Variance
   Estimation for Hájek-Dominated Generalized U-Statistics", arXiv:2509.12356,
   https://arxiv.org/abs/2509.12356. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12356.GenUStatAssumptions
public import Papers.arxiv_2509_12356.DNNKernelAsymptotics

import PaperLib.Probability.Copula.Measure
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Papers.arxiv_2509_12356.HoeffdingOrthogonality
import Papers.arxiv_2509_12356.HoeffdingVariance
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Single-Scale DNN Expectations and Second Moments

Formalization of the single-scale distributional nearest-neighbor (DNN) kernel $L^2$
integrability, expectation convergence ($\mathbb{E}[h_s(x; D_{[s]})] \to \mu(x)$), and
second-moment identity and uniform finite-sample bound
($\Omega_s(x) \to \mu(x)^2 + \sigma_\varepsilon^2(x)$ and $\zeta_s^s(x) \le \Omega_s(x) \le
M_\mu^2 + \overline{\sigma}_\varepsilon^2$) under standard Lean axioms.

## Main declarations

- `dnnKernelVar`, `memLp_dnnKernel`, `integral_dnnKernel_eq`, `tendsto_integral_dnnKernel`:
  DNN kernel $L^2$ integrability, exact expectation identity, and consistency (`lem:DNN_k_exp`).
- `integral_dnnKernel_sq_eq`, `integral_dnnKernel_sq_le`, `zetaFullVar_dnnKernel_le`,
  `tendsto_integral_dnnKernel_sq`: second moment $\Omega_s(x)$ formula, uniform finite-sample
  bound $\zeta_s^s(x) \le M_\mu^2 + \overline{\sigma}_\varepsilon^2$, and limit
  $\Omega_s(x) \to \mu(x)^2 + \sigma_\varepsilon^2(x)$ (`lem:omega_s`).

## Source correspondence

From `arXiv:2509.12356` (`Parts/Supp_TDNN_Expectations.tex`, `Parts/Supp_DNN_Covariances.tex`)
under standard Lean axioms:

- Lemma 12: `integral_dnnKernel_eq`, `tendsto_integral_dnnKernel`.
- Lemma 14: `dnnKernelVar`, `integral_dnnKernel_sq_eq`, `integral_dnnKernel_sq_le`,
  `zetaFullVar_dnnKernel_le`, `tendsto_integral_dnnKernel_sq`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval Topology

namespace Papers.arxiv_2509_12356

/-! ### 1. DNN Kernel L² Integrability, Expectations, and Second Moments -/

section DnnExpectationsAndVariances

variable {k : ℕ} {φ : Measure (EuclideanSpace ℝ (Fin k))}
  {f μ σSq : EuclideanSpace ℝ (Fin k) → ℝ}
  {P_XY : Measure (EuclideanSpace ℝ (Fin k) × ℝ)}

/-- Unnormalized second moment $\Omega_s(x) = \mathbb{E}[h_s(x; D_{[s]})^2]$ of the single-scale
DNN kernel. -/
noncomputable def dnnKernelVar (P_XY : Measure (EuclideanSpace ℝ (Fin k) × ℝ)) (s : ℕ)
    (x : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∫ D : Fin s → EuclideanSpace ℝ (Fin k) × ℝ, dnnKernel x D () ^ 2
    ∂(Measure.pi fun _ ↦ P_XY)

lemma dnnKernelVar_def (P_XY : Measure (EuclideanSpace ℝ (Fin k) × ℝ)) (s : ℕ)
    (x : EuclideanSpace ℝ (Fin k)) :
    dnnKernelVar P_XY s x =
      ∫ D : Fin s → EuclideanSpace ℝ (Fin k) × ℝ, dnnKernel x D () ^ 2
        ∂(Measure.pi fun _ ↦ P_XY) := (rfl)

lemma dnnSelector_sq_eq {s : ℕ} (x : EuclideanSpace ℝ (Fin k))
    (D : Fin s → EuclideanSpace ℝ (Fin k) × ℝ) (i : Fin s) :
    dnnSelector x D i ^ 2 = dnnSelector x D i := by
  rw [dnnSelector_eq_ite_lt]
  split_ifs <;> norm_num

lemma dnnKernel_sq_eq_sum {s : ℕ} (x : EuclideanSpace ℝ (Fin k))
    (D : Fin s → EuclideanSpace ℝ (Fin k) × ℝ) :
    dnnKernel x D () ^ 2 = ∑ i : Fin s, (D i).2 ^ 2 * dnnSelector x D i := by
  rw [dnnKernel_eq_sum, sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · rw [← sq, mul_pow, dnnSelector_sq_eq, mul_comm]
  · intro j _ hij
    have hm : dnnSelector x D i * dnnSelector x D j = 0 :=
      dnnSelector_mul_eq_zero_of_ne x D hij.symm
    calc (dnnSelector x D i * (D i).2) * (dnnSelector x D j * (D j).2)
        = (dnnSelector x D i * dnnSelector x D j) * ((D i).2 * (D j).2) := by ring
      _ = 0 := by rw [hm, zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma abs_dnnKernel_le_sum {s : ℕ} (x : EuclideanSpace ℝ (Fin k))
    (D : Fin s → EuclideanSpace ℝ (Fin k) × ℝ) :
    |dnnKernel x D ()| ≤ ∑ i : Fin s, |(D i).2| := by
  rw [dnnKernel_eq_sum]
  calc |∑ i : Fin s, dnnSelector x D i * (D i).2|
      ≤ ∑ i : Fin s, |dnnSelector x D i * (D i).2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin s, 1 * |(D i).2| := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul, abs_of_nonneg (dnnSelector_nonneg x D i)]
        exact mul_le_mul_of_nonneg_right (dnnSelector_le_one x D i) (abs_nonneg _)
    _ = ∑ i : Fin s, |(D i).2| := by simp

lemma memLp_dnnKernel_pi (hM : IsNprModel φ f μ σSq P_XY) (x : EuclideanSpace ℝ (Fin k))
    (s : ℕ) :
    MemLp (fun D : Fin s → EuclideanSpace ℝ (Fin k) × ℝ ↦ dnnKernel x D ()) 2
      (Measure.pi fun _ ↦ P_XY) := by
  have := hM.prob_P_XY
  let π : Measure (Fin s → EuclideanSpace ℝ (Fin k) × ℝ) := Measure.pi fun _ ↦ P_XY
  have hY : ∀ i : Fin s,
      MemLp (fun D : Fin s → EuclideanSpace ℝ (Fin k) × ℝ ↦ |(D i).2|) 2 π := fun i ↦
    hM.memLp_Y.norm.comp_measurePreserving (measurePreserving_eval (fun _ ↦ P_XY) i)
  have hsum : MemLp (fun D : Fin s → EuclideanSpace ℝ (Fin k) × ℝ ↦
      ∑ i : Fin s, |(D i).2|) 2 π :=
    memLp_finset_sum_fun Finset.univ fun i _ ↦ hY i
  refine hsum.mono' (measurable_dnnKernel x).aestronglyMeasurable
    (Eventually.of_forall fun D ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_dnnKernel_le_sum x D

/-- Square-integrability of `Function.uncurry (dnnKernel x)` against `P_XY^{⊗ s} × δ_()`. -/
theorem memLp_dnnKernel (hM : IsNprModel φ f μ σSq P_XY) (x : EuclideanSpace ℝ (Fin k))
    (s : ℕ) :
    MemLp (Function.uncurry (dnnKernel (s := s) x)) 2
      ((Measure.pi fun _ : Fin s ↦ P_XY).prod (Measure.dirac ())) := by
  have := hM.prob_P_XY
  exact (memLp_dnnKernel_pi hM x s).comp_measurePreserving measurePreserving_fst

private lemma integral_mul_Z_cond_dnnSelector (hM : IsNprModel φ f μ σSq P_XY) {s : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Fin s → Ω → EuclideanSpace ℝ (Fin k) × ℝ} (hZ_indep : iIndepFun Z P)
    (hZ_law : ∀ i, HasLaw (Z i) P_XY P) (hZ_meas : ∀ i, Measurable (Z i))
    (x : EuclideanSpace ℝ (Fin k)) (i : Fin s)
    {φ_Y : ℝ → ℝ} (hφ_meas : Measurable φ_Y)
    (hφ_int : Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦ φ_Y z.2) P_XY) :
    ∫ ω, φ_Y (Z i ω).2 * dnnSelector x (fun r ↦ Z r ω) i ∂P =
      ∫ z : EuclideanSpace ℝ (Fin k) × ℝ, φ_Y z.2 * dnnSelectorProfile φ s x z.1 ∂P_XY := by
  have := hM.prob_φ; have := hM.prob_P_XY
  have hmZ : MeasurableSpace.comap (Z i) inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
    (hZ_meas i).comap_le
  have hφZ_sm : StronglyMeasurable[MeasurableSpace.comap (Z i) inferInstance]
      (fun ω ↦ φ_Y (Z i ω).2) :=
    ((hφ_meas.comp measurable_snd).comp (comap_measurable (Z i))).stronglyMeasurable
  have hmpZ : MeasurePreserving (Z i) P P_XY := ⟨hZ_meas i, (hZ_law i).map_eq⟩
  have hφZ_int : Integrable (fun ω ↦ φ_Y (Z i ω).2) P :=
    hmpZ.integrable_comp_of_integrable hφ_int
  have hκ_int : Integrable (fun ω ↦ dnnSelector x (fun r ↦ Z r ω) i) P :=
    integrable_dnnSelector x hZ_law i
  have hprod_int : Integrable (fun ω ↦ φ_Y (Z i ω).2 * dnnSelector x (fun r ↦ Z r ω) i) P := by
    refine (hφZ_int.bdd_mul (c := (1 : ℝ)) hκ_int.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
    rw [Real.norm_of_nonneg (dnnSelector_nonneg x _ i)]
    exact dnnSelector_le_one x _ i
  have hpull := condExp_mul_of_stronglyMeasurable_left hφZ_sm hprod_int hκ_int
  have hce := condExp_dnnSelector_ae_eq_profile_pair hM hZ_indep hZ_law x i (hZ_meas i)
  have hprof_int : Integrable
      (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦ φ_Y z.2 * dnnSelectorProfile φ s x z.1) P_XY := by
    refine (hφ_int.bdd_mul (c := (1 : ℝ))
      ((measurable_dnnSelectorProfile φ s x).comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
    have hbd := dnnSelectorProfile_nonneg_le_one φ s x z.1
    dsimp only [Function.comp_apply]
    rw [Real.norm_of_nonneg hbd.1]; exact hbd.2
  rw [← integral_condExp hmZ]
  have hcongr : P[(fun ω ↦ φ_Y (Z i ω).2 * dnnSelector x (fun r ↦ Z r ω) i) |
        MeasurableSpace.comap (Z i) inferInstance] =ᵐ[P]
      fun ω ↦ φ_Y (Z i ω).2 * dnnSelectorProfile φ s x (Z i ω).1 := by
    refine hpull.trans ?_
    filter_upwards [hce] with ω hω
    rw [Pi.mul_apply, hω]
  rw [integral_congr_ae hcongr]
  exact (hZ_law i).integral_comp hprof_int.aestronglyMeasurable

/-- Exact single-scale expectation formula `lem:DNN_k_exp`:
$\mathbb{E}[h_s(x; D_{[s]})] = s \int \mu(u)\, q_s(u)\,\varphi(du)$ for $s \ge 1$. -/
theorem integral_dnnKernel_eq (hM : IsNprModel φ f μ σSq P_XY)
    (x : EuclideanSpace ℝ (Fin k)) {s : ℕ} (_hs : 1 ≤ s) :
    genKernelMean P_XY (Measure.dirac ()) s (dnnKernel x) =
      (s : ℝ) * ∫ u, μ u * dnnSelectorProfile φ s x u ∂φ := by
  have := hM.prob_φ; have := hM.prob_P_XY
  let π : Measure (Fin s → EuclideanSpace ℝ (Fin k) × ℝ) := Measure.pi fun _ ↦ P_XY
  let Z : Fin s → (Fin s → EuclideanSpace ℝ (Fin k) × ℝ) → EuclideanSpace ℝ (Fin k) × ℝ :=
    fun i D ↦ D i
  have hZ_indep : iIndepFun Z π := iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hZ_law : ∀ i, HasLaw (Z i) P_XY π := fun i ↦
    (measurePreserving_eval (fun _ : Fin s ↦ P_XY) i).hasLaw
  have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦ measurable_pi_apply i
  have hint : Integrable (fun p : (Fin s → EuclideanSpace ℝ (Fin k) × ℝ) × Unit ↦
      dnnKernel x p.1 p.2) ((Measure.pi fun _ : Fin s ↦ P_XY).prod (Measure.dirac ())) :=
    (memLp_dnnKernel hM x s).integrable one_le_two
  rw [genKernelMean_def, integral_prod_symm _ hint]
  simp_rw [integral_dirac, dnnKernel_eq_sum]
  have hterm_int : ∀ i : Fin s,
      Integrable (fun D : Fin s → EuclideanSpace ℝ (Fin k) × ℝ ↦
        dnnSelector x D i * (D i).2) π := fun i ↦ by
    have hYi_int : Integrable (fun D : Fin s → EuclideanSpace ℝ (Fin k) × ℝ ↦ (D i).2) π :=
      (measurePreserving_eval (fun _ : Fin s ↦ P_XY) i).integrable_comp_of_integrable
        hM.integrable_Y
    refine hYi_int.bdd_mul (c := (1 : ℝ)) (measurable_dnnSelector x i).aestronglyMeasurable
      (Eventually.of_forall fun D ↦ ?_)
    rw [Real.norm_of_nonneg (dnnSelector_nonneg x D i)]
    exact dnnSelector_le_one x D i
  rw [integral_finset_sum_fun Finset.univ fun i _ ↦ hterm_int i]
  have hterm_eq : ∀ i : Fin s,
      ∫ D, dnnSelector x D i * (D i).2 ∂π =
        ∫ u, μ u * dnnSelectorProfile φ s x u ∂φ := fun i ↦ by
    have hmul := integral_mul_Z_cond_dnnSelector hM hZ_indep hZ_law hZ_meas x i
      (φ_Y := fun y : ℝ ↦ y) measurable_id hM.integrable_Y
    have hcomm : ∫ D, dnnSelector x D i * (D i).2 ∂π =
        ∫ D, (Z i D).2 * dnnSelector x (fun r ↦ Z r D) i ∂π :=
      integral_congr_ae (Eventually.of_forall fun D ↦ mul_comm _ _)
    rw [hcomm, hmul]
    have heq2 : ∫ z : EuclideanSpace ℝ (Fin k) × ℝ,
          z.2 * dnnSelectorProfile φ s x z.1 ∂P_XY =
        ∫ z : EuclideanSpace ℝ (Fin k) × ℝ,
          dnnSelectorProfile φ s x z.1 * z.2 ∂P_XY :=
      integral_congr_ae (Eventually.of_forall fun z ↦ mul_comm _ _)
    rw [heq2, hM.integral_mul_Y_eq (measurable_dnnSelectorProfile φ s x)
      ⟨1, fun u ↦ by
        have hbd := dnnSelectorProfile_nonneg_le_one φ s x u
        rw [abs_of_nonneg hbd.1]; exact hbd.2⟩]
    exact integral_congr_ae (Eventually.of_forall fun u ↦ mul_comm _ _)
  simp_rw [hterm_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Consistency of the expected DNN kernel (`lem:DNN_k_exp`):
$\mathbb{E}[h_s(x; D_{[s]})] \to \mu(x)$ as $s \to \infty$ for $x \in \mathrm{supp}(\varphi)$ at
which $\mu$ is continuous. -/
theorem tendsto_integral_dnnKernel (hM : IsNprModel φ f μ σSq P_XY)
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ Measure.support φ)
    (hμ_cont : ContinuousWithinAt μ (Measure.support φ) x) :
    Tendsto (fun s : ℕ ↦ genKernelMean P_XY (Measure.dirac ()) s (dnnKernel x))
      atTop (𝓝 (μ x)) := by
  have ht := tendsto_integral_mul_nat_mul_dnnSelectorProfile hM hx hM.integrable_mu hμ_cont
  refine ht.congr' (eventually_atTop.mpr ⟨1, fun s hs ↦ ?_⟩)
  dsimp only
  rw [integral_dnnKernel_eq hM x hs, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun u ↦ by ring)

/-- Exact second-moment identity (`lem:omega_s`):
$\Omega_s(x) = s \int (\mu(u)^2 + \sigma_\varepsilon^2(u))\, q_s(u)\,\varphi(du)$ for $s \ge 1$.
-/
theorem integral_dnnKernel_sq_eq (hM : IsNprModel φ f μ σSq P_XY)
    (x : EuclideanSpace ℝ (Fin k)) {s : ℕ} (_hs : 1 ≤ s) :
    dnnKernelVar P_XY s x =
      (s : ℝ) * ∫ u, (μ u ^ 2 + σSq u) * dnnSelectorProfile φ s x u ∂φ := by
  have := hM.prob_φ; have := hM.prob_P_XY
  let π : Measure (Fin s → EuclideanSpace ℝ (Fin k) × ℝ) := Measure.pi fun _ ↦ P_XY
  let Z : Fin s → (Fin s → EuclideanSpace ℝ (Fin k) × ℝ) → EuclideanSpace ℝ (Fin k) × ℝ :=
    fun i D ↦ D i
  have hZ_indep : iIndepFun Z π := iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hZ_law : ∀ i, HasLaw (Z i) P_XY π := fun i ↦
    (measurePreserving_eval (fun _ : Fin s ↦ P_XY) i).hasLaw
  have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦ measurable_pi_apply i
  rw [dnnKernelVar_def]
  simp_rw [dnnKernel_sq_eq_sum]
  have hterm_int : ∀ i : Fin s,
      Integrable (fun D : Fin s → EuclideanSpace ℝ (Fin k) × ℝ ↦
        (D i).2 ^ 2 * dnnSelector x D i) π := fun i ↦ by
    have hYsq_int : Integrable (fun D : Fin s → EuclideanSpace ℝ (Fin k) × ℝ ↦ (D i).2 ^ 2) π :=
      (measurePreserving_eval (fun _ : Fin s ↦ P_XY) i).integrable_comp_of_integrable
        hM.integrable_Y_sq
    refine (hYsq_int.bdd_mul (c := (1 : ℝ)) (measurable_dnnSelector x i).aestronglyMeasurable
      (Eventually.of_forall fun D ↦ ?_)).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
    rw [Real.norm_of_nonneg (dnnSelector_nonneg x D i)]
    exact dnnSelector_le_one x D i
  rw [integral_finset_sum_fun Finset.univ fun i _ ↦ hterm_int i]
  have hterm_eq : ∀ i : Fin s,
      ∫ D, (D i).2 ^ 2 * dnnSelector x D i ∂π =
        ∫ u, (μ u ^ 2 + σSq u) * dnnSelectorProfile φ s x u ∂φ := fun i ↦ by
    have hmul := integral_mul_Z_cond_dnnSelector hM hZ_indep hZ_law hZ_meas x i
      (φ_Y := fun y : ℝ ↦ y ^ 2) (measurable_id.pow_const 2) hM.integrable_Y_sq
    refine hmul.trans ?_
    have heq2 : ∫ z : EuclideanSpace ℝ (Fin k) × ℝ,
          z.2 ^ 2 * dnnSelectorProfile φ s x z.1 ∂P_XY =
        ∫ z : EuclideanSpace ℝ (Fin k) × ℝ,
          dnnSelectorProfile φ s x z.1 * z.2 ^ 2 ∂P_XY :=
      integral_congr_ae (Eventually.of_forall fun z ↦ mul_comm _ _)
    rw [heq2, hM.integral_mul_Y_sq_eq (measurable_dnnSelectorProfile φ s x)
      ⟨1, fun u ↦ by
        have hbd := dnnSelectorProfile_nonneg_le_one φ s x u
        rw [abs_of_nonneg hbd.1]; exact hbd.2⟩]
    exact integral_congr_ae (Eventually.of_forall fun u ↦ mul_comm _ _)
  simp_rw [hterm_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Uniform finite-sample bound $\Omega_s(x) \le M_\mu^2 + \overline{\sigma}_\varepsilon^2$ for
all $s \ge 1$. -/
theorem integral_dnnKernel_sq_le (hM : IsNprModel φ f μ σSq P_XY)
    (hD : IsTdnnVarianceDesign φ f μ σSq) {M_mu : ℝ} (_hM_nn : 0 ≤ M_mu)
    (hmu_bdd : ∀ u ∈ Measure.support φ, |μ u| ≤ M_mu)
    (x : EuclideanSpace ℝ (Fin k)) {s : ℕ} (hs : 1 ≤ s) :
    dnnKernelVar P_XY s x ≤ M_mu ^ 2 + hD.σSqHi := by
  have := hM.prob_φ
  rw [integral_dnnKernel_sq_eq hM x hs, ← integral_const_mul]
  have h1_int : Integrable (fun u ↦ (s : ℝ) * ((μ u ^ 2 + σSq u) *
      dnnSelectorProfile φ s x u)) φ :=
    (integrable_mul_dnnSelectorProfile hM x s
      (((hM.memLp_mu.integrable_mul hM.memLp_mu).congr
        (Eventually.of_forall fun u ↦ (sq (μ u)).symm)).add hM.integrable_σSq)).congr
      (Eventually.of_forall fun u ↦ by dsimp only [Pi.add_apply]; ring)
  have h2_int : Integrable (fun u ↦ (M_mu ^ 2 + hD.σSqHi) *
      ((s : ℝ) * dnnSelectorProfile φ s x u)) φ :=
    (integrable_mul_dnnSelectorProfile hM x s (integrable_const (M_mu ^ 2 + hD.σSqHi))).congr
      (Eventually.of_forall fun u ↦ by ring)
  have hae : ∀ᵐ u ∂φ, (s : ℝ) * ((μ u ^ 2 + σSq u) * dnnSelectorProfile φ s x u) ≤
      (M_mu ^ 2 + hD.σSqHi) * ((s : ℝ) * dnnSelectorProfile φ s x u) := by
    filter_upwards [hD.ae_mem_support] with u hu
    have hμ_sq : μ u ^ 2 ≤ M_mu ^ 2 := by
      rw [← sq_abs (μ u)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hmu_bdd u hu) 2
    have hσ_le : σSq u ≤ hD.σSqHi := (hD.σSq_bounds u hu).2
    have hq_nn : 0 ≤ (s : ℝ) * dnnSelectorProfile φ s x u :=
      mul_nonneg (Nat.cast_nonneg s) (dnnSelectorProfile_nonneg_le_one φ s x u).1
    calc (s : ℝ) * ((μ u ^ 2 + σSq u) * dnnSelectorProfile φ s x u)
        = (μ u ^ 2 + σSq u) * ((s : ℝ) * dnnSelectorProfile φ s x u) := by ring
      _ ≤ (M_mu ^ 2 + hD.σSqHi) * ((s : ℝ) * dnnSelectorProfile φ s x u) :=
          mul_le_mul_of_nonneg_right (add_le_add hμ_sq hσ_le) hq_nn
  calc ∫ u, (s : ℝ) * ((μ u ^ 2 + σSq u) * dnnSelectorProfile φ s x u) ∂φ
      ≤ ∫ u, (M_mu ^ 2 + hD.σSqHi) * ((s : ℝ) * dnnSelectorProfile φ s x u) ∂φ :=
        integral_mono_ae h1_int h2_int hae
    _ = (M_mu ^ 2 + hD.σSqHi) * ∫ u, (s : ℝ) * dnnSelectorProfile φ s x u ∂φ :=
        integral_const_mul _ _
    _ = M_mu ^ 2 + hD.σSqHi := by
        rw [integral_nat_mul_dnnSelectorProfile_eq_one hM x hs, mul_one]

/-- Uniform finite-sample bound $\zeta_s^s(x) \le M_\mu^2 + \overline{\sigma}_\varepsilon^2$ for
all $s \ge 1$. -/
theorem zetaFullVar_dnnKernel_le (hM : IsNprModel φ f μ σSq P_XY)
    (hD : IsTdnnVarianceDesign φ f μ σSq) {M_mu : ℝ} (hM_nn : 0 ≤ M_mu)
    (hmu_bdd : ∀ u ∈ Measure.support φ, |μ u| ≤ M_mu)
    (x : EuclideanSpace ℝ (Fin k)) {s : ℕ} (hs : 1 ≤ s) :
    zetaFullVar P_XY (Measure.dirac ()) s (dnnKernel x) ≤ M_mu ^ 2 + hD.σSqHi := by
  have := hM.prob_P_XY
  have h2 := memLp_dnnKernel hM x s
  have h2_sq : Integrable (fun p : (Fin s → EuclideanSpace ℝ (Fin k) × ℝ) × Unit ↦
      dnnKernel x p.1 () ^ 2) ((Measure.pi fun _ : Fin s ↦ P_XY).prod (Measure.dirac ())) :=
    h2.integrable_sq
  have hvar_le : zetaFullVar P_XY (Measure.dirac ()) s (dnnKernel x) ≤
      ∫ p : (Fin s → EuclideanSpace ℝ (Fin k) × ℝ) × Unit, dnnKernel x p.1 () ^ 2
        ∂((Measure.pi fun _ : Fin s ↦ P_XY).prod (Measure.dirac ())) := by
    rw [zetaFullVar_def]
    exact (variance_eq_sub h2).trans_le (sub_le_self _ (sq_nonneg _))
  have hint_eq : ∫ p : (Fin s → EuclideanSpace ℝ (Fin k) × ℝ) × Unit, dnnKernel x p.1 () ^ 2
        ∂((Measure.pi fun _ : Fin s ↦ P_XY).prod (Measure.dirac ())) =
      dnnKernelVar P_XY s x := by
    rw [integral_prod_symm _ h2_sq]
    simp [dnnKernelVar_def]
  exact (hvar_le.trans_eq hint_eq).trans (integral_dnnKernel_sq_le hM hD hM_nn hmu_bdd x hs)

/-- Second-moment convergence (`lem:omega_s`):
$\Omega_s(x) \to \mu(x)^2 + \sigma_\varepsilon^2(x)$ as $s \to \infty$, when $\mu$ and
$\sigma_\varepsilon^2$ are continuous at $x \in \mathrm{supp}(\varphi)$ within
$\mathrm{supp}(\varphi)$. -/
theorem tendsto_integral_dnnKernel_sq (hM : IsNprModel φ f μ σSq P_XY)
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ Measure.support φ)
    (hμ_cont : ContinuousWithinAt μ (Measure.support φ) x)
    (hσ_cont : ContinuousWithinAt σSq (Measure.support φ) x) :
    Tendsto (fun s : ℕ ↦ dnnKernelVar P_XY s x) atTop (𝓝 (μ x ^ 2 + σSq x)) := by
  have hg_int : Integrable (fun u ↦ μ u ^ 2 + σSq u) φ :=
    ((hM.memLp_mu.integrable_mul hM.memLp_mu).congr
      (Eventually.of_forall fun u ↦ (sq (μ u)).symm)).add hM.integrable_σSq
  have ht := tendsto_integral_mul_nat_mul_dnnSelectorProfile hM hx hg_int
    ((hμ_cont.pow 2).add hσ_cont)
  refine ht.congr' (eventually_atTop.mpr ⟨1, fun s hs ↦ ?_⟩)
  dsimp only
  rw [integral_dnnKernel_sq_eq hM x hs, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun u ↦ by dsimp only [Pi.add_apply]; ring)

end DnnExpectationsAndVariances

end Papers.arxiv_2509_12356
