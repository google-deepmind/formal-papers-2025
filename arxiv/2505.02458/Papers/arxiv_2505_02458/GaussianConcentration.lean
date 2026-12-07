module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anouar Kouraich, Chokri Manai, Simone
   Warzel, "The Quantum Random Energy Model is the Limit of Quantum $ p $-Spin Glasses",
   arXiv:2505.02458 (v2), https://arxiv.org/abs/2505.02458. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2505_02458.Defs

import PaperLib.InformationTheory.QuantumEntropy.Gibbs
import PaperLib.Probability.LogSobolev.Gaussian
import PaperLib.Probability.LogSobolev.Herbst
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Gaussian Tail Bounds, Maximal Inequalities, and Pressure Self-Averaging

Concentration and covariance results for Kouraich, Manai, and Warzel,
*The Quantum Random Energy Model is the Limit of Quantum $p$-Spin Glasses*
(`arXiv:2505.02458v2`):

1. **Gaussian tail bounds** (`gaussianReal_Iic_neg_le`, `gaussianReal_Ici_le`,
   `isGaussianProcess_sum_tail_le`, Equation (2.8)): sub-Gaussian lower and upper tail bounds
   for centered Gaussian random variables and finite sums of centered Gaussian processes.
2. **Finite Gaussian maximum expectation bound** (`integral_sup'_gaussian_le`,
   `integral_inf'_gaussian_ge`, Section 1.1): Massart's finite-class inequality
   $\mathbb{E}[\max_{i \in \iota} X_i] \le \sqrt{2 \ln |\iota| \, \sigma^2}$.
3. **Quantum and classical pressure Lipschitz continuity and self-averaging**
   (`abs_quantumPressure_sub_le`, `abs_classicalPressure_sub_le`,
   `isPSpinProcess_satisfiesPressureSelfAveraging`, Equation (1.13)): Lipschitz bound in the
   supremum norm of the potential via trace-exponential Loewner monotonicity and Gaussian
   concentration of $\Phi_{p,N}(\beta, \Gamma)$ via covariance square-root factorization and
   Herbst's logarithmic Sobolev argument.
4. **Pure $p$-spin realization** (`purePSpinCov`, `isPSpinProcess_purePSpinEnergy`,
   Equation (1.4)): exact normalized covariance function $c_{p,N}$ for strictly increasing
   $p$-spin couplings, range and uniform convergence properties, and verification of
   `IsPSpinProcess` for i.i.d. standard Gaussian couplings.

## Source correspondence

`PSpinLimit_v2.tex`:
- Section 1.1 (`\label{eq:cov}`, `\label{eq:ass}`, `\label{eq:pspin}`):
  `integral_sup'_gaussian_le`, `integral_inf'_gaussian_ge`, `purePSpinCov`,
  `isPSpinProcess_purePSpinEnergy`.
- Section 1.2 (`\label{eq:selfaveraging}`):
  `abs_quantumPressure_sub_le`, `abs_classicalPressure_sub_le`,
  `isPSpinProcess_satisfiesPressureSelfAveraging`.
- Section 2.2 (Equation (2.8)):
  `gaussianReal_Iic_neg_le`, `isGaussianProcess_sum_tail_le`.
-/

@[expose] public section

namespace Papers.arxiv_2505_02458

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real Topology WithLp
open scoped ComplexOrder NNReal ENNReal RealInnerProductSpace MatrixOrder

noncomputable section

private lemma integrable_sum_of_mem {α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset α) {f : α → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_of_mem {α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset α) {f : α → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [h1, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_of_mem s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma memLp_sum_of_mem {α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {q : ℝ≥0∞}
    (s : Finset α) {f : α → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) q P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) q P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma aemeasurable_sup'_of_mem {α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset α) (hs : s.Nonempty) {f : α → Ω → ℝ} (hf : ∀ i ∈ s, AEMeasurable (f i) P) :
    AEMeasurable (fun ω ↦ s.sup' hs fun i ↦ f i ω) P := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have h1 : (fun ω ↦ (Finset.cons a s ha).sup' (by simp) fun i ↦ f i ω) =
        fun ω ↦ f a ω ⊔ s.sup' hs fun i ↦ f i ω := by
      ext ω; exact Finset.sup'_cons hs _
    rw [h1]
    exact (hf a (Finset.mem_cons_self a s)).sup
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-! ### Section 1: Gaussian Tail Bounds (Equation 2.8) -/

/-- Lower-tail Chernoff bound for a centered Gaussian random variable $\mathcal{N}(0, v)$:
$\mathbb{P}(X \le -a) \le \exp(-a^2 / (2v))$ for $v > 0$ and $a \ge 0$. -/
theorem gaussianReal_Iic_neg_le {v : ℝ≥0} (hv : 0 < (v : ℝ)) {a : ℝ} (ha : 0 ≤ a) :
    (gaussianReal 0 v).real (Set.Iic (-a)) ≤ Real.exp (-a ^ 2 / (2 * (v : ℝ))) := by
  let μ : Measure ℝ := gaussianReal 0 v
  let Y : ℝ → ℝ := -id
  have hY : HasLaw Y μ μ := by
    have h0 : HasLaw (-id) (gaussianReal (-0) v) μ :=
      gaussianReal_neg (μ := 0) (v := v) (P := μ)
        { aemeasurable := aemeasurable_id, map_eq := Measure.map_id }
    simpa [μ, Y] using h0
  have hset : Set.Iic (-a) = {x : ℝ | a ≤ Y x} := by
    ext x; simp [Y, le_neg]
  let t : ℝ := a / (v : ℝ)
  have ht : 0 ≤ t := div_nonneg ha hv.le
  have hint : Integrable (fun x ↦ Real.exp (t * Y x)) μ :=
    hY.integrable_comp (integrable_exp_mul_gaussianReal t)
  have hchernoff := measure_ge_le_exp_cgf (μ := μ) (X := Y) a ht hint
  rw [cgf_gaussianReal hY t] at hchernoff
  have hexp_eq : -t * a + (0 * t + (v : ℝ) * t ^ 2 / 2) = -a ^ 2 / (2 * (v : ℝ)) := by
    dsimp [t]; field_simp [hv.ne']; ring
  rw [hset]
  exact hchernoff.trans (le_of_eq (congrArg Real.exp hexp_eq))

/-- Upper-tail Chernoff bound for a centered Gaussian random variable $\mathcal{N}(0, v)$:
$\mathbb{P}(X \ge a) \le \exp(-a^2 / (2v))$ for $v > 0$ and $a \ge 0$. -/
theorem gaussianReal_Ici_le {v : ℝ≥0} (hv : 0 < (v : ℝ)) {a : ℝ} (ha : 0 ≤ a) :
    (gaussianReal 0 v).real (Set.Ici a) ≤ Real.exp (-a ^ 2 / (2 * (v : ℝ))) := by
  have hmap : (gaussianReal 0 v).map (fun x ↦ -x) = gaussianReal 0 v := by
    simpa using gaussianReal_map_neg (μ := 0) (v := v)
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ici a = Set.Iic (-a) := by ext x; simp
  calc (gaussianReal 0 v).real (Set.Ici a)
      = ((gaussianReal 0 v).map (fun x ↦ -x)).real (Set.Ici a) := by rw [hmap]
    _ = (gaussianReal 0 v).real (Set.Iic (-a)) := by
        rw [Measure.real, Measure.map_apply measurable_neg measurableSet_Ici, hpre]; rfl
    _ ≤ Real.exp (-a ^ 2 / (2 * (v : ℝ))) := gaussianReal_Iic_neg_le hv ha

/-- Lower-tail bound for a finite sum of a centered Gaussian process (Equation (2.8)):
$$\mathbb{P}\left(\sum_{i \in \sigma_s} X_i \le -a\right) \le
\exp\left(-\frac{a^2}{2 \mathbb{E}[(\sum_{i \in \sigma_s} X_i)^2]}\right).$$ -/
theorem isGaussianProcess_sum_tail_le {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℝ} (hX : IsGaussianProcess X P)
    (hmean : ∀ σ, ∫ ω, X σ ω ∂P = 0) (σs : Finset ι)
    (hvar : 0 < ∫ ω, (∑ i ∈ σs, X i ω) ^ 2 ∂P) {a : ℝ} (ha : 0 ≤ a) :
    P.real {ω | ∑ i ∈ σs, X i ω ≤ -a} ≤
      Real.exp (-a ^ 2 / (2 * ∫ ω, (∑ i ∈ σs, X i ω) ^ 2 ∂P)) := by
  let S : Ω → ℝ := fun ω ↦ ∑ i ∈ σs, X i ω
  have hS : HasGaussianLaw S P := hX.hasGaussianLaw_fun_sum (I := σs)
  have hS_mean : P[S] = 0 := by
    change ∫ ω, ∑ i ∈ σs, X i ω ∂P = 0
    rw [integral_sum_of_mem σs fun i _ ↦ (hX.hasGaussianLaw_eval i).integrable]
    simp [hmean]
  have hS_var : Var[S; P] = ∫ ω, (S ω) ^ 2 ∂P := by
    rw [variance_eq_integral hS.aemeasurable, hS_mean]; simp
  let v : ℝ≥0 := Var[S; P].toNNReal
  have hv_coe : (v : ℝ) = ∫ ω, (S ω) ^ 2 ∂P := by
    rw [Real.coe_toNNReal _ (hS_var ▸ hvar.le), hS_var]
  have hv_pos : 0 < (v : ℝ) := hv_coe ▸ hvar
  have hmap : P.map S = gaussianReal 0 v := by
    simpa [hS_mean, v] using hS.map_eq_gaussianReal
  have hreal_eq : P.real {ω | S ω ≤ -a} = (gaussianReal 0 v).real (Set.Iic (-a)) := by
    rw [← hmap, Measure.real, Measure.real,
      Measure.map_apply_of_aemeasurable hS.aemeasurable measurableSet_Iic]
    rfl
  rw [hreal_eq, ← hv_coe]
  exact gaussianReal_Iic_neg_le hv_pos ha

/-! ### Section 2: Finite Gaussian Maximum Expectation Bound (Section 1.1) -/

/-- Massart's finite-class maximal inequality for centered Gaussian random variables:
$\mathbb{E}[\max_{i \in \iota} X_i] \le \sqrt{2 \ln |\iota| \, \sigma^2}$ whenever
$|\iota| \ge 2$ and $\mathbb{E}[X_i^2] \le \sigma^2$ for all $i \in \iota$. -/
theorem integral_sup'_gaussian_le {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    (hcard : 2 ≤ Fintype.card ι) [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (hgauss : ∀ i, HasGaussianLaw (X i) P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) {σSq : ℝ} (hσ : 0 ≤ σSq)
    (hvar : ∀ i, ∫ ω, (X i ω) ^ 2 ∂P ≤ σSq) :
    ∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ X i ω) ∂P ≤
      Real.sqrt (2 * Real.log (Fintype.card ι : ℝ) * σSq) := by
  let M : Ω → ℝ := fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ X i ω
  have hX_int : ∀ i, Integrable (X i) P := fun i ↦ (hgauss i).integrable
  have hM_meas : AEMeasurable M P :=
    aemeasurable_sup'_of_mem Finset.univ Finset.univ_nonempty fun i _ ↦ (hgauss i).aemeasurable
  have hM_bound : ∀ ω, ‖M ω‖ ≤ ∑ i : ι, |X i ω| := by
    intro ω
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, Finset.sup'_le _ _ fun i _ ↦ (le_abs_self _).trans
      (Finset.single_le_sum (fun j _ ↦ abs_nonneg (X j ω)) (Finset.mem_univ i))⟩
    obtain ⟨i₀, _⟩ := Finset.univ_nonempty (α := ι)
    have h1 : -(∑ i : ι, |X i ω|) ≤ -|X i₀ ω| :=
      neg_le_neg (Finset.single_le_sum (fun i _ ↦ abs_nonneg (X i ω)) (Finset.mem_univ i₀))
    linarith [neg_abs_le (X i₀ ω), Finset.le_sup' (fun i ↦ X i ω) (Finset.mem_univ i₀)]
  have hM_int : Integrable M P :=
    (integrable_sum_of_mem Finset.univ fun i _ ↦ (hX_int i).abs).mono'
      hM_meas.aestronglyMeasurable (.of_forall hM_bound)
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · have hzero : ∀ i, X i =ᵐ[P] 0 := by
      intro i
      have hvar_i : Var[X i; P] = 0 := by
        rw [variance_eq_integral (hgauss i).aemeasurable, hmean i]
        have hnonneg : 0 ≤ ∫ ω, (X i ω) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
        simpa using le_antisymm (hvar i) hnonneg
      have hmap_i : P.map (X i) = Measure.dirac 0 := by
        have h0 := (hgauss i).map_eq_gaussianReal
        rwa [hmean i, hvar_i, Real.toNNReal_zero, gaussianReal_zero_var] at h0
      exact ae_of_ae_map (hgauss i).aemeasurable
        (by rw [hmap_i]; exact (ae_dirac_iff (measurableSet_singleton 0)).mpr rfl)
    have hM_zero : M =ᵐ[P] 0 := by
      filter_upwards [ae_all_iff.mpr hzero] with ω hω
      have : (fun i : ι ↦ X i ω) = fun _ ↦ (0 : ℝ) := funext hω
      simp [M, this]
    rw [integral_congr_ae hM_zero]; simp
  · have hcard_gt_one : (1 : ℝ) < (Fintype.card ι : ℝ) := by
      have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_le.mpr hcard
      linarith
    have hlog_pos : 0 < Real.log (Fintype.card ι : ℝ) := Real.log_pos hcard_gt_one
    let t : ℝ := Real.sqrt (2 * Real.log (Fintype.card ι : ℝ) / σSq)
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
    have ht_sq : t ^ 2 = 2 * Real.log (Fintype.card ι : ℝ) / σSq := Real.sq_sqrt (by positivity)
    have hexp_le : ∀ ω, Real.exp (t * M ω) ≤ ∑ i : ι, Real.exp (t * X i ω) := by
      intro ω
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ X i ω)
      rw [show M ω = X i₀ ω from hi₀]
      exact Finset.single_le_sum (fun j _ ↦ (Real.exp_pos (t * X j ω)).le) (Finset.mem_univ i₀)
    have hexp_int_i : ∀ i, Integrable (fun ω ↦ Real.exp (t * X i ω)) P := fun i ↦
      HasLaw.integrable_comp
        { aemeasurable := (hgauss i).aemeasurable
          map_eq := by simpa [hmean i] using (hgauss i).map_eq_gaussianReal }
        (integrable_exp_mul_gaussianReal t)
    have hexp_sum_int : Integrable (fun ω ↦ ∑ i : ι, Real.exp (t * X i ω)) P :=
      integrable_sum_of_mem Finset.univ fun i _ ↦ hexp_int_i i
    have hexp_M_int : Integrable (fun ω ↦ Real.exp (t * M ω)) P :=
      hexp_sum_int.mono' (hM_meas.const_mul t).exp.aestronglyMeasurable (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hexp_le ω)
    set m := ∫ ω, M ω ∂P
    have hjensen_pt : ∀ ω, t * (M ω - m) + 1 ≤ Real.exp (-t * m) * Real.exp (t * M ω) := by
      intro ω
      have h1 := Real.add_one_le_exp (t * (M ω - m))
      have h2 : Real.exp (t * (M ω - m)) = Real.exp (-t * m) * Real.exp (t * M ω) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    have hjensen_int : 1 ≤ Real.exp (-t * m) * ∫ ω, Real.exp (t * M ω) ∂P := by
      have hint_sub : Integrable (fun ω ↦ t * (M ω - m)) P :=
        (hM_int.sub (integrable_const m)).const_mul t
      have hint_lhs : Integrable (fun ω ↦ t * (M ω - m) + 1) P :=
        hint_sub.add (integrable_const 1)
      have hmono := integral_mono hint_lhs (hexp_M_int.const_mul _) hjensen_pt
      rw [integral_add hint_sub (integrable_const 1), integral_const_mul,
        integral_sub hM_int (integrable_const m), integral_const_mul] at hmono
      simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul, m, sub_self,
        mul_zero, zero_add] at hmono
      exact hmono
    have hexp_tm_le : Real.exp (t * m) ≤ ∫ ω, Real.exp (t * M ω) ∂P := by
      calc Real.exp (t * m) = Real.exp (t * m) * 1 := (mul_one _).symm
        _ ≤ Real.exp (t * m) * (Real.exp (-t * m) * ∫ ω, Real.exp (t * M ω) ∂P) :=
            mul_le_mul_of_nonneg_left hjensen_int (Real.exp_pos _).le
        _ = (Real.exp (t * m) * Real.exp (-t * m)) * ∫ ω, Real.exp (t * M ω) ∂P := by ring
        _ = ∫ ω, Real.exp (t * M ω) ∂P := by
            rw [← Real.exp_add, show t * m + -t * m = 0 by ring, Real.exp_zero, one_mul]
    have hsum_bound : ∫ ω, Real.exp (t * M ω) ∂P ≤
        (Fintype.card ι : ℝ) * Real.exp (σSq * t ^ 2 / 2) := by
      calc ∫ ω, Real.exp (t * M ω) ∂P
          ≤ ∫ ω, ∑ i : ι, Real.exp (t * X i ω) ∂P :=
            integral_mono hexp_M_int hexp_sum_int hexp_le
        _ = ∑ i : ι, ∫ ω, Real.exp (t * X i ω) ∂P :=
            integral_sum_of_mem Finset.univ fun i _ ↦ hexp_int_i i
        _ ≤ ∑ _i : ι, Real.exp (σSq * t ^ 2 / 2) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            let v_i : ℝ≥0 := Var[X i; P].toNNReal
            have hv_i_eq : (v_i : ℝ) = ∫ ω, (X i ω) ^ 2 ∂P := by
              rw [Real.coe_toNNReal _ (variance_nonneg _ _),
                variance_eq_integral (hgauss i).aemeasurable, hmean i]
              simp
            have hlaw_i : HasLaw (X i) (gaussianReal 0 v_i) P :=
              { aemeasurable := (hgauss i).aemeasurable
                map_eq := by simpa [hmean i, v_i] using (hgauss i).map_eq_gaussianReal }
            have hmgf_i : ∫ ω, Real.exp (t * X i ω) ∂P = Real.exp ((v_i : ℝ) * t ^ 2 / 2) := by
              simpa [mgf] using mgf_gaussianReal hlaw_i t
            rw [hmgf_i]
            exact Real.exp_le_exp.mpr (by nlinarith [hv_i_eq, hvar i, sq_nonneg t])
        _ = (Fintype.card ι : ℝ) * Real.exp (σSq * t ^ 2 / 2) := by simp
    have hlog := Real.log_le_log (Real.exp_pos _) (hexp_tm_le.trans hsum_bound)
    rw [Real.log_exp, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hdiv : m ≤ (Real.log (Fintype.card ι : ℝ) + σSq * t ^ 2 / 2) / t := by
      rwa [le_div_iff₀ ht_pos, mul_comm]
    have hfinal : (Real.log (Fintype.card ι : ℝ) + σSq * t ^ 2 / 2) / t =
        Real.sqrt (2 * Real.log (Fintype.card ι : ℝ) * σSq) := by
      rw [ht_sq, mul_div_cancel₀ _ hσ_pos.ne']
      have hnum : Real.log (Fintype.card ι : ℝ) + 2 * Real.log (Fintype.card ι : ℝ) / 2 =
          2 * Real.log (Fintype.card ι : ℝ) := by ring
      rw [hnum]
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      rw [div_pow, ht_sq, Real.sq_sqrt (by positivity)]
      field_simp [hlog_pos.ne', hσ_pos.ne']
    exact hdiv.trans (le_of_eq hfinal)

/-- Minimum lower bound for centered Gaussian random variables:
$-\sqrt{2 \ln |\iota| \, \sigma^2} \le \mathbb{E}[\min_{i \in \iota} X_i]$. -/
theorem integral_inf'_gaussian_ge {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    (hcard : 2 ≤ Fintype.card ι) [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (hgauss : ∀ i, HasGaussianLaw (X i) P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) {σSq : ℝ} (hσ : 0 ≤ σSq)
    (hvar : ∀ i, ∫ ω, (X i ω) ^ 2 ∂P ≤ σSq) :
    -Real.sqrt (2 * Real.log (Fintype.card ι : ℝ) * σSq) ≤
      ∫ ω, (Finset.univ.inf' Finset.univ_nonempty fun i ↦ X i ω) ∂P := by
  have hneg := integral_sup'_gaussian_le hcard (X := fun i ω ↦ -X i ω)
    (fun i ↦ (hgauss i).fun_neg) (fun i ↦ by rw [integral_neg, hmean i, neg_zero])
    hσ (fun i ↦ by simpa using hvar i)
  have hinf_eq : (fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ X i ω) =
      fun ω ↦ -(Finset.univ.sup' Finset.univ_nonempty fun i ↦ -X i ω) := by
    ext ω
    refine le_antisymm ?_ ?_
    · rw [le_neg]
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      rw [le_neg, neg_neg]
      exact Finset.inf'_le (fun j ↦ X j ω) (Finset.mem_univ i)
    · refine Finset.le_inf' _ _ fun i _ ↦ ?_
      rw [neg_le]
      exact Finset.le_sup' (fun j ↦ -X j ω) (Finset.mem_univ i)
  rw [hinf_eq, integral_neg]
  linarith

/-! ### Section 3: Quantum & Classical Pressure Lipschitz Continuity and Self-Averaging -/

private lemma exp_real_smul_one {m : Type*} [Fintype m] [DecidableEq m] (r : ℝ) :
    NormedSpace.exp (r • (1 : Matrix m m ℂ)) = Real.exp r • (1 : Matrix m m ℂ) := by
  let A : Matrix m m ℂ := r • (1 : Matrix m m ℂ)
  have hA : A.IsHermitian := by
    ext i j
    simp only [A, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      Complex.real_smul]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  rw [← hA.cfc_exp, show A = algebraMap ℝ (Matrix m m ℂ) r by rw [Algebra.algebraMap_eq_smul_one],
    cfc_algebraMap, Algebra.algebraMap_eq_smul_one]

private lemma quantumPressure_sub_le_abs_sup {N : ℕ} (β Γ : ℝ) (U₁ U₂ : SpinConfig N → ℝ)
    {δ : ℝ} (hδ : ∀ σ, |U₂ σ - U₁ σ| ≤ δ) :
    quantumPressure N U₁ β Γ - quantumPressure N U₂ β Γ ≤ |β| / (N : ℝ) * δ := by
  set A₁ : Matrix (SpinConfig N) (SpinConfig N) ℂ := -(β • quantumPSpinHamiltonian N U₁ Γ)
  set A₂ : Matrix (SpinConfig N) (SpinConfig N) ℂ := -(β • quantumPSpinHamiltonian N U₂ Γ)
  set B : Matrix (SpinConfig N) (SpinConfig N) ℂ := A₂ + (|β| * δ) • 1
  have hA₁ : A₁.IsHermitian :=
    ((isHermitian_quantumPSpinHamiltonian N U₁ Γ).smul (IsSelfAdjoint.all β)).neg
  have hdiff : B - A₁ =
      Matrix.diagonal (fun σ : SpinConfig N ↦ ((|β| * δ - β * (U₂ σ - U₁ σ) : ℝ) : ℂ)) := by
    ext σ σ'
    simp only [B, A₁, A₂, quantumPSpinHamiltonian_def, Matrix.add_apply, Matrix.sub_apply,
      Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
      Complex.real_smul]
    split_ifs with h
    · subst h; push_cast; ring
    · simp
  have hpsd : (B - A₁).PosSemidef := by
    rw [hdiff]
    refine Matrix.PosSemidef.diagonal fun σ ↦ ?_
    change (0 : ℂ) ≤ ((|β| * δ - β * (U₂ σ - U₁ σ) : ℝ) : ℂ)
    rw [Complex.nonneg_iff]
    refine ⟨?_, by simp⟩
    have hmul : β * (U₂ σ - U₁ σ) ≤ |β| * δ := by
      calc β * (U₂ σ - U₁ σ) ≤ |β * (U₂ σ - U₁ σ)| := le_abs_self _
        _ = |β| * |U₂ σ - U₁ σ| := abs_mul _ _
        _ ≤ |β| * δ := mul_le_mul_of_nonneg_left (hδ σ) (abs_nonneg β)
    simp only [Complex.ofReal_re]; linarith
  have hmono := hA₁.re_trace_exp_mono hpsd
  have hA₂ : A₂.IsHermitian :=
    ((isHermitian_quantumPSpinHamiltonian N U₂ Γ).smul (IsSelfAdjoint.all β)).neg
  have hB : B.IsHermitian := hA₂.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all (|β| * δ)))
  have hB_cfc : cfc (fun x : ℝ ↦ x + |β| * δ) A₂ = B := by
    rw [cfc_add (f := fun x : ℝ ↦ x) (g := fun _ : ℝ ↦ |β| * δ), cfc_id' ℝ A₂,
      cfc_const (|β| * δ) A₂, Algebra.algebraMap_eq_smul_one]
  have hexpB : NormedSpace.exp B = Real.exp (|β| * δ) • NormedSpace.exp A₂ := by
    rw [← hB.cfc_exp, ← hA₂.cfc_exp, ← hB_cfc, ← cfc_comp Real.exp (fun x : ℝ ↦ x + |β| * δ) A₂]
    have hfun : (Real.exp ∘ fun x : ℝ ↦ x + |β| * δ) =
        fun x : ℝ ↦ Real.exp (|β| * δ) * Real.exp x := by
      ext x; simp [Real.exp_add, mul_comm]
    rw [hfun, cfc_const_mul (Real.exp (|β| * δ)) Real.exp A₂]
  have htrB : RCLike.re (NormedSpace.exp B).trace =
      Real.exp (|β| * δ) * RCLike.re (NormedSpace.exp A₂).trace := by
    rw [hexpB, Matrix.trace_smul, Complex.real_smul, RCLike.re_eq_complex_re, Complex.re_ofReal_mul]
  rw [htrB] at hmono
  have hpart_le : quantumPartition N U₁ β Γ ≤ Real.exp (|β| * δ) * quantumPartition N U₂ β Γ := by
    rw [quantumPartition_def, quantumPartition_def]
    calc ((2 : ℝ) ^ N)⁻¹ * Complex.re (NormedSpace.exp A₁).trace
        ≤ ((2 : ℝ) ^ N)⁻¹ * (Real.exp (|β| * δ) * Complex.re (NormedSpace.exp A₂).trace) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = Real.exp (|β| * δ) * (((2 : ℝ) ^ N)⁻¹ * Complex.re (NormedSpace.exp A₂).trace) := by ring
  have hlog_le := Real.log_le_log (quantumPartition_pos N U₁ β Γ) hpart_le
  rw [Real.log_mul (Real.exp_pos _).ne' (quantumPartition_pos N U₂ β Γ).ne',
    Real.log_exp] at hlog_le
  rw [quantumPressure_def, quantumPressure_def, ← mul_sub]
  have hinv_le : (N : ℝ)⁻¹ * (Real.log (quantumPartition N U₁ β Γ) -
      Real.log (quantumPartition N U₂ β Γ)) ≤ (N : ℝ)⁻¹ * (|β| * δ) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hring : (N : ℝ)⁻¹ * (|β| * δ) = |β| / (N : ℝ) * δ := by ring
  linarith

/-- Lipschitz continuity of the quantum $p$-spin pressure $\Phi_{p,N}(\beta, \Gamma)$ with
respect to the supremum norm on potentials $U : \mathcal{Q}_N \to \mathbb{R}$:
$$\left|\Phi_N(U_1; \beta, \Gamma) - \Phi_N(U_2; \beta, \Gamma)\right| \le
\frac{\beta}{N} \max_{\sigma \in \mathcal{Q}_N} |U_1(\sigma) - U_2(\sigma)|.$$ -/
theorem abs_quantumPressure_sub_le {N : ℕ} (_hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (Γ : ℝ)
    (U₁ U₂ : SpinConfig N → ℝ) :
    |quantumPressure N U₁ β Γ - quantumPressure N U₂ β Γ| ≤
      β / (N : ℝ) * (Finset.univ.sup' Finset.univ_nonempty fun σ ↦ |U₁ σ - U₂ σ|) := by
  let δ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun σ ↦ |U₁ σ - U₂ σ|
  have h1 := quantumPressure_sub_le_abs_sup β Γ U₁ U₂ (δ := δ) fun σ ↦ by
    rw [abs_sub_comm]; exact Finset.le_sup' (fun τ ↦ |U₁ τ - U₂ τ|) (Finset.mem_univ σ)
  have h2 := quantumPressure_sub_le_abs_sup β Γ U₂ U₁ (δ := δ) fun σ ↦
    Finset.le_sup' (fun τ ↦ |U₁ τ - U₂ τ|) (Finset.mem_univ σ)
  rw [abs_of_nonneg hβ] at h1 h2
  rw [abs_le]; exact ⟨by linarith, h1⟩

/-- Lipschitz continuity of the classical pressure $\Phi_{p,N}(\beta, 0)$ with respect to the
supremum norm on potentials $U : \mathcal{Q}_N \to \mathbb{R}$. -/
theorem abs_classicalPressure_sub_le {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β)
    (U₁ U₂ : SpinConfig N → ℝ) :
    |classicalPressure N U₁ β - classicalPressure N U₂ β| ≤
      β / (N : ℝ) * (Finset.univ.sup' Finset.univ_nonempty fun σ ↦ |U₁ σ - U₂ σ|) := by
  rw [← quantumPressure_zero_gamma, ← quantumPressure_zero_gamma]
  exact abs_quantumPressure_sub_le hN hβ 0 U₁ U₂

private lemma continuous_quantumPressure (N : ℕ) (β Γ : ℝ) :
    Continuous (fun u : EuclideanSpace ℝ (SpinConfig N) ↦ quantumPressure N u.ofLp β Γ) := by
  let K : ℝ≥0 := (|β| / (N : ℝ)).toNNReal
  refine (LipschitzWith.of_dist_le_mul (K := K) fun u₁ u₂ ↦ ?_).continuous
  have hcoord : ∀ a b : EuclideanSpace ℝ (SpinConfig N), ∀ σ, |a.ofLp σ - b.ofLp σ| ≤ dist b a := by
    intro a b σ
    rw [show a.ofLp σ - b.ofLp σ = -(b - a).ofLp σ by simp, abs_neg, dist_eq_norm]
    exact PiLp.norm_apply_le (b - a) σ
  have h1 := quantumPressure_sub_le_abs_sup β Γ u₁.ofLp u₂.ofLp (hcoord u₂ u₁)
  have h2 := quantumPressure_sub_le_abs_sup β Γ u₂.ofLp u₁.ofLp (hcoord u₁ u₂)
  rw [dist_comm] at h2
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, abs_le]
  exact ⟨by linarith, h1⟩

/-- Gaussian self-averaging concentration of the quantum pressure $\Phi_{p,N}(\beta, \Gamma)$
for any $p$-spin Gaussian process (Equation (1.13)):
$$\mathbb{P}\left(\left|\Phi_{p,N}(\beta, \Gamma) - \mathbb{E}[\Phi_{p,N}(\beta, \Gamma)]\right|
> \frac{t \beta}{\sqrt{N}}\right) \le 2 \exp\left(-\frac{t^2}{4}\right).$$ -/
theorem isPSpinProcess_satisfiesPressureSelfAveraging {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → ∀ N : ℕ, SpinConfig N → Ω → ℝ} {c : ℕ → ℕ → ℝ → ℝ}
    (hU : IsPSpinProcess P U c) :
    SatisfiesPressureSelfAveraging P U := by
  intro p hp N hN β hβ Γ _hΓ t ht
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · have hempty : {ω | t * 0 / Real.sqrt (N : ℝ) <
        |quantumPressure N (U p N · ω) 0 Γ - ∫ ω', quantumPressure N (U p N · ω') 0 Γ ∂P|} = ∅ := by
      ext ω; simp
    rw [hempty, measureReal_empty]; positivity
  · let ι := SpinConfig N
    let covMat : Matrix ι ι ℝ := Matrix.of fun σ τ ↦ ∫ ω, U p N σ ω * U p N τ ω ∂P
    have hmem2 : ∀ σ : ι, MemLp (U p N σ) 2 P := fun σ ↦
      ((hU.isGaussianProcess p hp N hN).hasGaussianLaw_eval σ).memLp_two
    have hint_prod : ∀ σ τ : ι, Integrable (fun ω ↦ U p N σ ω * U p N τ ω) P := fun σ τ ↦
      (hmem2 σ).integrable_mul (hmem2 τ)
    have hquad_eq : ∀ y : ι → ℝ,
        ∑ σ : ι, ∑ τ : ι, (y σ * y τ) * (∫ ω, U p N σ ω * U p N τ ω ∂P) =
          ∫ ω, (∑ σ : ι, y σ * U p N σ ω) ^ 2 ∂P := by
      intro y
      have h1 : ∀ ω, (∑ σ : ι, y σ * U p N σ ω) ^ 2 =
          ∑ σ : ι, ∑ τ : ι, (y σ * y τ) * (U p N σ ω * U p N τ ω) := fun ω ↦ by
        rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ ↦ by ring
      simp_rw [h1]
      rw [integral_sum_of_mem Finset.univ fun σ _ ↦
        integrable_sum_of_mem Finset.univ fun τ _ ↦ (hint_prod σ τ).const_mul _]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [integral_sum_of_mem Finset.univ fun τ _ ↦ (hint_prod σ τ).const_mul _]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_; rw [integral_const_mul]
    have hcov_psd : covMat.PosSemidef := by
      refine ⟨by ext σ τ; simp [covMat, mul_comm], fun x ↦ ?_⟩
      simp only [star_trivial, covMat, Matrix.of_apply]
      rw [Finsupp.sum_fintype x _ (fun _ ↦ by simp)]
      have hinner_sum : ∀ i : ι, (x.sum fun j xj ↦ (x i * ∫ ω, U p N i ω * U p N j ω ∂P) * xj) =
          ∑ j : ι, (x i * x j) * ∫ ω, U p N i ω * U p N j ω ∂P := fun i ↦ by
        rw [Finsupp.sum_fintype x _ (fun _ ↦ by simp)]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hinner_sum]; rw [hquad_eq]; exact integral_nonneg fun _ ↦ sq_nonneg _
    let B : Matrix ι ι ℝ := CFC.sqrt covMat
    have hBBT : B * Bᵀ = covMat := hcov_psd.sqrt_mul_transpose_sqrt
    have hc1_le : c p N 1 ≤ 1 := (hU.mapsTo_Icc p hp N hN ⟨by norm_num, le_rfl⟩).2
    have hcov_diag_le : ∀ σ : ι, covMat σ σ ≤ (N : ℝ) := fun σ ↦ by
      have hcov_diag : covMat σ σ = (N : ℝ) * c p N 1 := by
        change ∫ ω, U p N σ ω * U p N σ ω ∂P = (N : ℝ) * c p N 1
        rw [hU.cov_eq p hp N hN σ σ,
          ProbabilityTheory.PSpin.overlap_self (Nat.succ_le_iff.mp hN)]
      rw [hcov_diag]; nlinarith
    let T_B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) B
    have hTB_coord_le : ∀ (z : EuclideanSpace ℝ ι) (σ : ι),
        |(T_B z).ofLp σ| ≤ Real.sqrt (N : ℝ) * ‖z‖ := by
      intro z σ
      have hcoord : (T_B z).ofLp σ = ∑ τ : ι, B σ τ * z.ofLp τ := by
        simp [T_B, Matrix.mulVec, dotProduct]
      rw [hcoord]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
        (fun τ ↦ B σ τ) (fun τ ↦ z.ofLp τ)
      have hrow_sq : ∑ τ : ι, B σ τ ^ 2 = covMat σ σ := by
        rw [show covMat σ σ = (B * Bᵀ) σ σ by rw [hBBT], Matrix.mul_apply]
        exact Finset.sum_congr rfl fun τ _ ↦ by simp [sq]
      have hz_sq : ∑ τ : ι, z.ofLp τ ^ 2 = ‖z‖ ^ 2 := by
        simpa [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.real_norm_sq_eq z).symm
      rw [hrow_sq, hz_sq] at hcs
      have hsq_le : (∑ τ : ι, B σ τ * z.ofLp τ) ^ 2 ≤ (Real.sqrt (N : ℝ) * ‖z‖) ^ 2 := by
        calc (∑ τ : ι, B σ τ * z.ofLp τ) ^ 2 ≤ covMat σ σ * ‖z‖ ^ 2 := hcs
          _ ≤ (N : ℝ) * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right (hcov_diag_le σ) (sq_nonneg _)
          _ = (Real.sqrt (N : ℝ) * ‖z‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt hN_pos.le]
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_le (by positivity))
    let Φ_euc : EuclideanSpace ℝ ι → ℝ := fun u ↦ quantumPressure N u.ofLp β Γ
    let F : EuclideanSpace ℝ ι → ℝ := Φ_euc ∘ T_B
    let L_real : ℝ := β / Real.sqrt (N : ℝ)
    let K : ℝ≥0 := L_real.toNNReal
    have hK_coe : (K : ℝ) = L_real := Real.coe_toNNReal L_real (by positivity)
    have hF_lip : LipschitzWith K F := by
      refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
      rw [hK_coe, Real.dist_eq]
      have h1 := abs_quantumPressure_sub_le hN hβ_pos.le Γ (T_B z₁).ofLp (T_B z₂).ofLp
      have hsup : (Finset.univ.sup' Finset.univ_nonempty fun σ : ι ↦
          |(T_B z₁).ofLp σ - (T_B z₂).ofLp σ|) ≤ Real.sqrt (N : ℝ) * ‖z₁ - z₂‖ := by
        refine Finset.sup'_le _ _ fun σ _ ↦ ?_
        have hsub : (T_B z₁).ofLp σ - (T_B z₂).ofLp σ = (T_B (z₁ - z₂)).ofLp σ := by simp [map_sub]
        rw [hsub, ← dist_eq_norm]; exact hTB_coord_le (z₁ - z₂) σ
      calc |F z₁ - F z₂| ≤ β / (N : ℝ) * (Real.sqrt (N : ℝ) * ‖z₁ - z₂‖) :=
            h1.trans (mul_le_mul_of_nonneg_left hsup (by positivity))
        _ = L_real * dist z₁ z₂ := by
            rw [dist_eq_norm]; dsimp [L_real]
            have hN_sqrt : (N : ℝ) = Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
              (Real.mul_self_sqrt hN_pos.le).symm
            have hN0 : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
            calc β / (N : ℝ) * (Real.sqrt (N : ℝ) * ‖z₁ - z₂‖)
                = β / (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) *
                    (Real.sqrt (N : ℝ) * ‖z₁ - z₂‖) := by rw [← hN_sqrt]
              _ = β / Real.sqrt (N : ℝ) * ‖z₁ - z₂‖ := by field_simp [hN0]
    let X_euc : Ω → EuclideanSpace ℝ ι := fun ω ↦ WithLp.toLp 2 (U p N · ω)
    let L_pi : (Finset.univ → ℝ) →L[ℝ] EuclideanSpace ℝ ι :=
      { toLinearMap :=
          { toFun := fun y ↦ WithLp.toLp 2 fun σ : ι ↦ y ⟨σ, Finset.mem_univ σ⟩
            map_add' := fun _ _ ↦ by ext σ; simp
            map_smul' := fun _ _ ↦ by ext σ; simp }
        cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_apply _) }
    have hX_euc : HasGaussianLaw X_euc P := by
      have hcomp : X_euc = L_pi ∘ (fun ω ↦ Finset.univ.restrict (U p N · ω)) := by ext ω σ; rfl
      rw [hcomp]; exact ((hU.isGaussianProcess p hp N hN).hasGaussianLaw Finset.univ).map L_pi
    have hlaw_eq : P.map X_euc = multivariateGaussian 0 covMat := by
      apply Measure.ext_of_charFun; ext x
      rw [hX_euc.charFun_map_eq x, charFun_multivariateGaussian hcov_psd x]
      have hinner_eq : (fun ω ↦ ⟪x, X_euc ω⟫) = fun ω ↦ ∑ σ : ι, x.ofLp σ * U p N σ ω := by
        ext ω; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, X_euc]
        exact Finset.sum_congr rfl fun σ _ ↦ mul_comm _ _
      have hint_x : Integrable (fun ω ↦ ∑ σ : ι, x.ofLp σ * U p N σ ω) P :=
        integrable_sum_of_mem Finset.univ fun σ _ ↦
          (((hU.isGaussianProcess p hp N hN).hasGaussianLaw_eval σ).integrable).const_mul _
      have hmean_x : P[fun ω ↦ ⟪x, X_euc ω⟫] = 0 := by
        rw [hinner_eq, integral_sum_of_mem Finset.univ fun σ _ ↦
          (((hU.isGaussianProcess p hp N hN).hasGaussianLaw_eval σ).integrable).const_mul _]
        simp [integral_const_mul, hU.mean_zero p hp N hN]
      have hvar_x : Var[fun ω ↦ ⟪x, X_euc ω⟫; P] = x.ofLp ⬝ᵥ (covMat *ᵥ x.ofLp) := by
        rw [hinner_eq, variance_eq_integral hint_x.aemeasurable]
        have hmean_x' : P[fun ω ↦ ∑ σ : ι, x.ofLp σ * U p N σ ω] = 0 := by rwa [← hinner_eq]
        rw [hmean_x']
        simp only [sub_zero, dotProduct, mulVec, covMat, Matrix.of_apply, Finset.mul_sum,
          ← hquad_eq]
        refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ by ring
      simp [hmean_x, hvar_x]
    have hmult_eq : multivariateGaussian 0 covMat = (stdGaussian (EuclideanSpace ℝ ι)).map T_B := by
      simp only [multivariateGaussian, zero_add]; rfl
    have hΦ_cont : Continuous Φ_euc := continuous_quantumPressure N β Γ
    have hint_eq : ∫ ω', quantumPressure N (U p N · ω') β Γ ∂P =
        ∫ z, F z ∂(stdGaussian (EuclideanSpace ℝ ι)) := by
      calc ∫ ω', quantumPressure N (U p N · ω') β Γ ∂P
          = ∫ u, Φ_euc u ∂(P.map X_euc) :=
            (integral_map hX_euc.aemeasurable hΦ_cont.aestronglyMeasurable).symm
        _ = ∫ z, F z ∂(stdGaussian (EuclideanSpace ℝ ι)) := by
            rw [hlaw_eq, hmult_eq]
            exact integral_map T_B.continuous.aemeasurable hΦ_cont.aestronglyMeasurable
    let ε : ℝ := t * β / Real.sqrt (N : ℝ)
    have hε : 0 ≤ ε := by positivity
    let m₀ : ℝ := ∫ z, F z ∂(stdGaussian (EuclideanSpace ℝ ι))
    have hmeas_set : MeasurableSet {u : EuclideanSpace ℝ ι | ε < |Φ_euc u - m₀|} :=
      measurableSet_lt measurable_const (hΦ_cont.sub continuous_const).abs.measurable
    have hprob_eq : P.real {ω | ε < |quantumPressure N (U p N · ω) β Γ -
        ∫ ω', quantumPressure N (U p N · ω') β Γ ∂P|} =
        (stdGaussian (EuclideanSpace ℝ ι)).real {z | ε < |F z - m₀|} := by
      have hset1 : {ω | ε < |quantumPressure N (U p N · ω) β Γ -
          ∫ ω', quantumPressure N (U p N · ω') β Γ ∂P|} =
          X_euc ⁻¹' {u : EuclideanSpace ℝ ι | ε < |Φ_euc u - m₀|} := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, hint_eq]; rfl
      rw [hset1, Measure.real,
        ← Measure.map_apply_of_aemeasurable hX_euc.aemeasurable hmeas_set,
        hlaw_eq, hmult_eq, Measure.map_apply T_B.continuous.measurable hmeas_set]; rfl
    have hherbst :=
      MeasureTheory.Measure.LogSobolevInequality.measureReal_abs_sub_integral_ge_le_of_lipschitzWith
        (C := 1) (logSobolevInequality_stdGaussian (EuclideanSpace ℝ ι)) hF_lip hε
    have hexp_le : 2 * Real.exp (-ε ^ 2 / (2 * (1 : ℝ) * (K : ℝ) ^ 2)) ≤
        2 * Real.exp (-t ^ 2 / 4) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      rw [hK_coe]
      have hquot : -ε ^ 2 / (2 * (1 : ℝ) * L_real ^ 2) = -t ^ 2 / 2 := by
        dsimp [ε, L_real]
        have hβ0 : β ≠ 0 := hβ_pos.ne'
        have hN0 : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
        field_simp [hβ0, hN0]
      rw [hquot]; nlinarith [sq_nonneg t]
    calc P.real {ω | t * β / Real.sqrt (N : ℝ) < |quantumPressure N (U p N · ω) β Γ -
            ∫ ω', quantumPressure N (U p N · ω') β Γ ∂P|}
        = (stdGaussian (EuclideanSpace ℝ ι)).real {z | ε < |F z - m₀|} := hprob_eq
      _ ≤ (stdGaussian (EuclideanSpace ℝ ι)).real {z | ε ≤ |F z - m₀|} :=
          measureReal_mono fun z (hz : ε < |F z - m₀|) ↦ hz.le
      _ ≤ 2 * Real.exp (-ε ^ 2 / (2 * (1 : ℝ) * (K : ℝ) ^ 2)) := hherbst
      _ ≤ 2 * Real.exp (-t ^ 2 / 4) := hexp_le

/-! ### Section 4: Pure $p$-Spin Realization (Equation 1.4) -/

/-- Exact normalized covariance function $c_{p,N}(x)$ for the pure $p$-spin interaction with
strictly increasing coupling indices $1 \le j_1 < \dots < j_p \le N$ (Equation (1.4)):
$$c_{p,N}(x) = \mathrm{clamp}_{[-1,1]}\!\left(
\sum_{a=0}^p \binom{p}{a} \prod_{r=0}^{a-1}\!\left(\frac{1+x}{2} - \frac{r}{N}\right)
\prod_{s=0}^{p-a-1}\!\left(\frac{x-1}{2} + \frac{s}{N}\right)\right).$$ -/
def purePSpinCov (p N : ℕ) (x : ℝ) : ℝ :=
  max (-1) (min 1 (∑ a ∈ Finset.range (p + 1), (p.choose a : ℝ) *
    (∏ r ∈ Finset.range a, ((1 + x) / 2 - (r : ℝ) / (N : ℝ))) *
    (∏ s ∈ Finset.range (p - a), ((x - 1) / 2 + (s : ℝ) / (N : ℝ)))))

theorem purePSpinCov_def (p N : ℕ) (x : ℝ) :
    purePSpinCov p N x =
      max (-1) (min 1 (∑ a ∈ Finset.range (p + 1), (p.choose a : ℝ) *
        (∏ r ∈ Finset.range a, ((1 + x) / 2 - (r : ℝ) / (N : ℝ))) *
        (∏ s ∈ Finset.range (p - a), ((x - 1) / 2 + (s : ℝ) / (N : ℝ))))) := rfl

theorem purePSpinCov_mapsTo_Icc (p N : ℕ) :
    Set.MapsTo (purePSpinCov p N) (Set.Icc (-1) 1) (Set.Icc (-1) 1) := by
  intro x _
  refine ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma abs_clamp_sub_le {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) (z : ℝ) :
    |max (-1) (min 1 z) - y| ≤ |z - y| := by
  rcases le_total z (-1) with hz1 | hz1
  · rw [min_eq_right (hz1.trans (by norm_num)), max_eq_left hz1,
      abs_of_nonpos (by linarith [hy.1]), abs_of_nonpos (by linarith [hy.1])]; linarith
  · rcases le_total z 1 with hz2 | hz2
    · rw [min_eq_right hz2, max_eq_right hz1]
    · rw [min_eq_left hz2, max_eq_right (by norm_num),
        abs_of_nonneg (by linarith [hy.2]), abs_of_nonneg (by linarith [hy.2])]; linarith

private lemma abs_prod_range_sub_pow_le {m : ℕ} {u d : ℝ} (hu : |u| ≤ 1)
    (hud : ∀ r ∈ Finset.range m, |u + (r : ℝ) * d| ≤ 1) :
    |(∏ r ∈ Finset.range m, (u + (r : ℝ) * d)) - u ^ m| ≤
      ∑ r ∈ Finset.range m, (r : ℝ) * |d| := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, pow_succ, Finset.sum_range_succ]
    have hih := ih fun r hr ↦
      hud r (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hr)))
    have hk_bnd := hud k (Finset.mem_range.mpr (Nat.lt_succ_self k))
    have hpow_bnd : |u ^ k| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg u) hu
    have hsplit : (∏ r ∈ Finset.range k, (u + (r : ℝ) * d)) * (u + (k : ℝ) * d) - u ^ k * u =
        ((∏ r ∈ Finset.range k, (u + (r : ℝ) * d)) - u ^ k) * (u + (k : ℝ) * d) +
          u ^ k * ((u + (k : ℝ) * d) - u) := by ring
    rw [hsplit]
    calc |((∏ r ∈ Finset.range k, (u + (r : ℝ) * d)) - u ^ k) * (u + (k : ℝ) * d) +
            u ^ k * ((u + (k : ℝ) * d) - u)|
        ≤ |(∏ r ∈ Finset.range k, (u + (r : ℝ) * d)) - u ^ k| * |u + (k : ℝ) * d| +
            |u ^ k| * |(k : ℝ) * d| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, add_sub_cancel_left])
      _ ≤ |(∏ r ∈ Finset.range k, (u + (r : ℝ) * d)) - u ^ k| * 1 + 1 * ((k : ℝ) * |d|) := by
          gcongr; rw [abs_mul, Nat.abs_cast]
      _ ≤ (∑ r ∈ Finset.range k, (r : ℝ) * |d|) + (k : ℝ) * |d| := by linarith

private lemma abs_prod_shift_sub_pow_le {p N m : ℕ} (hm : m ≤ p)
    {u sgn : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) (hsgn : |sgn| = 1)
    (hud : ∀ r ∈ Finset.range m, u + sgn * ((r : ℝ) / (N : ℝ)) ∈ Set.Icc (-1 : ℝ) 1) :
    |(∏ r ∈ Finset.range m, (u + sgn * ((r : ℝ) / (N : ℝ)))) - u ^ m| ≤
      (m : ℝ) * ((p : ℝ) / (N : ℝ)) := by
  have hrew : (∏ r ∈ Finset.range m, (u + sgn * ((r : ℝ) / (N : ℝ)))) =
      ∏ r ∈ Finset.range m, (u + (r : ℝ) * (sgn * (N : ℝ)⁻¹)) :=
    Finset.prod_congr rfl fun r _ ↦ by ring
  rw [hrew]
  have hstep := abs_prod_range_sub_pow_le (abs_le.mpr hu) fun r hr ↦ by
    have hval : u + (r : ℝ) * (sgn * (N : ℝ)⁻¹) = u + sgn * ((r : ℝ) / (N : ℝ)) := by ring
    rw [hval, abs_le]; exact hud r hr
  have habs_d : |sgn * (N : ℝ)⁻¹| = (N : ℝ)⁻¹ := by
    rw [abs_mul, hsgn, one_mul, abs_of_nonneg (by positivity)]
  refine hstep.trans ?_; rw [habs_d]
  calc ∑ r ∈ Finset.range m, (r : ℝ) * (N : ℝ)⁻¹
      ≤ ∑ _r ∈ Finset.range m, (p : ℝ) * (N : ℝ)⁻¹ :=
        Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (le_trans (Nat.le_of_lt (Finset.mem_range.mp hr)) hm)) (by positivity)
    _ = (m : ℝ) * ((p : ℝ) / (N : ℝ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_eq_mul_inv]

/-- Uniform convergence $\lim_{N \to \infty} \sup_{x \in [-1, 1]} |c_{p,N}(x) - x^p| = 0$
for the pure $p$-spin covariance function (Equation (1.3)). -/
theorem tendstoUniformlyOn_purePSpinCov (p : ℕ) :
    TendstoUniformlyOn (fun N x ↦ purePSpinCov p N x) (fun x ↦ x ^ p) atTop (Set.Icc (-1) 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let F : ℕ → ℝ → ℝ := fun N x ↦ ∑ a ∈ Finset.range (p + 1), (p.choose a : ℝ) *
    (∏ r ∈ Finset.range a, ((1 + x) / 2 - (r : ℝ) / (N : ℝ))) *
    (∏ s ∈ Finset.range (p - a), ((x - 1) / 2 + (s : ℝ) / (N : ℝ)))
  have hF_bound : ∀ N : ℕ, p ≤ N → ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |F N x - x ^ p| ≤ ((2 : ℝ) ^ p * (p : ℝ) ^ 2) / (N : ℝ) := by
    intro N hNp x hx
    have hbinom : x ^ p = ∑ a ∈ Finset.range (p + 1), (p.choose a : ℝ) *
        ((1 + x) / 2) ^ a * ((x - 1) / 2) ^ (p - a) := by
      conv_lhs => rw [show x = (1 + x) / 2 + (x - 1) / 2 by ring, add_pow]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    have hterm_le : ∀ a ∈ Finset.range (p + 1),
        |(p.choose a : ℝ) *
          (∏ r ∈ Finset.range a, ((1 + x) / 2 - (r : ℝ) / (N : ℝ))) *
          (∏ s ∈ Finset.range (p - a), ((x - 1) / 2 + (s : ℝ) / (N : ℝ))) -
         (p.choose a : ℝ) * ((1 + x) / 2) ^ a * ((x - 1) / 2) ^ (p - a)| ≤
          (p.choose a : ℝ) * ((p : ℝ) ^ 2 / (N : ℝ)) := by
      intro a ha
      have ha_le : a ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      let P₁ := ∏ r ∈ Finset.range a, ((1 + x) / 2 - (r : ℝ) / (N : ℝ))
      let P₂ := ∏ s ∈ Finset.range (p - a), ((x - 1) / 2 + (s : ℝ) / (N : ℝ))
      let Q₁ := ((1 + x) / 2) ^ a
      let Q₂ := ((x - 1) / 2) ^ (p - a)
      have hdiv_mem : ∀ {k m : ℕ}, k < m → m ≤ p → (k : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
        intro k m hk hm; refine ⟨by positivity, ?_⟩
        rcases eq_or_lt_of_le (Nat.zero_le N) with rfl | hN_pos
        · simp
        · exact (div_le_one (Nat.cast_pos.mpr hN_pos)).mpr (Nat.cast_le.mpr (by omega))
      have hQ₁ : |Q₁| ≤ 1 := by
        dsimp [Q₁]; rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      have hP₂ : |P₂| ≤ 1 := by
        dsimp [P₂]
        have hstep : ∀ m ≤ p - a,
            |∏ s ∈ Finset.range m, ((x - 1) / 2 + (s : ℝ) / (N : ℝ))| ≤ 1 := by
          intro m hm; induction m with
          | zero => simp
          | succ k ih =>
            rw [Finset.prod_range_succ, abs_mul]
            have h01 := hdiv_mem (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hm) (Nat.sub_le p a)
            have hk1 : |(x - 1) / 2 + (k : ℝ) / (N : ℝ)| ≤ 1 :=
              abs_le.mpr ⟨by linarith [hx.1, h01.1], by linarith [hx.2, h01.2]⟩
            exact (mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le hm)) (abs_nonneg _)).trans
              ((mul_le_mul_of_nonneg_left hk1 zero_le_one).trans_eq (one_mul 1))
        exact hstep (p - a) le_rfl
      have hdiff₁ : |P₁ - Q₁| ≤ (a : ℝ) * ((p : ℝ) / (N : ℝ)) := by
        have hrew : P₁ = ∏ r ∈ Finset.range a, ((1 + x) / 2 + (-1) * ((r : ℝ) / (N : ℝ))) :=
          Finset.prod_congr rfl fun r _ ↦ by ring
        rw [hrew]
        refine abs_prod_shift_sub_pow_le ha_le ⟨by linarith [hx.1], by linarith [hx.2]⟩
          (by norm_num) fun r hr ↦ ?_
        have h01 := hdiv_mem (Finset.mem_range.mp hr) ha_le
        exact ⟨by linarith [hx.1, h01.2], by linarith [hx.2, h01.1]⟩
      have hdiff₂ : |P₂ - Q₂| ≤ ((p - a : ℕ) : ℝ) * ((p : ℝ) / (N : ℝ)) := by
        have hrew : P₂ = ∏ s ∈ Finset.range (p - a), ((x - 1) / 2 + 1 * ((s : ℝ) / (N : ℝ))) :=
          Finset.prod_congr rfl fun s _ ↦ by ring
        rw [hrew]
        refine abs_prod_shift_sub_pow_le (Nat.sub_le p a)
          ⟨by linarith [hx.1], by linarith [hx.2]⟩ (by norm_num) fun s hs ↦ ?_
        have h01 := hdiv_mem (Finset.mem_range.mp hs) (Nat.sub_le p a)
        exact ⟨by linarith [hx.1, h01.1], by linarith [hx.2, h01.2]⟩
      have hprod_diff : |P₁ * P₂ - Q₁ * Q₂| ≤ (p : ℝ) ^ 2 / (N : ℝ) := by
        have hap : (a : ℝ) + ((p - a : ℕ) : ℝ) = (p : ℝ) := by
          exact_mod_cast Nat.add_sub_of_le ha_le
        calc |P₁ * P₂ - Q₁ * Q₂|
            = |(P₁ - Q₁) * P₂ + Q₁ * (P₂ - Q₂)| := by congr 1; ring
          _ ≤ |P₁ - Q₁| * |P₂| + |Q₁| * |P₂ - Q₂| :=
              (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
          _ ≤ |P₁ - Q₁| * 1 + 1 * |P₂ - Q₂| := by gcongr
          _ ≤ (a : ℝ) * ((p : ℝ) / (N : ℝ)) + ((p - a : ℕ) : ℝ) * ((p : ℝ) / (N : ℝ)) := by
              linarith
          _ = ((a : ℝ) + ((p - a : ℕ) : ℝ)) * ((p : ℝ) / (N : ℝ)) := by ring
          _ = (p : ℝ) ^ 2 / (N : ℝ) := by rw [hap]; ring
      have hfactor : (p.choose a : ℝ) * P₁ * P₂ - (p.choose a : ℝ) * Q₁ * Q₂ =
          (p.choose a : ℝ) * (P₁ * P₂ - Q₁ * Q₂) := by ring
      rw [hfactor, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left hprod_diff (Nat.cast_nonneg _)
    have hchoose_sum : ∑ a ∈ Finset.range (p + 1), (p.choose a : ℝ) = (2 : ℝ) ^ p := by
      exact_mod_cast Nat.sum_range_choose p
    dsimp [F]; rw [hbinom, ← Finset.sum_sub_distrib]
    calc |∑ a ∈ Finset.range (p + 1),
            ((p.choose a : ℝ) * (∏ r ∈ Finset.range a, ((1 + x) / 2 - (r : ℝ) / (N : ℝ))) *
              (∏ s ∈ Finset.range (p - a), ((x - 1) / 2 + (s : ℝ) / (N : ℝ))) -
             (p.choose a : ℝ) * ((1 + x) / 2) ^ a * ((x - 1) / 2) ^ (p - a))|
        ≤ ∑ a ∈ Finset.range (p + 1), (p.choose a : ℝ) * ((p : ℝ) ^ 2 / (N : ℝ)) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_le)
      _ = ((2 : ℝ) ^ p * (p : ℝ) ^ 2) / (N : ℝ) := by rw [← Finset.sum_mul, hchoose_sum]; ring
  have ht_tend : Tendsto (fun N : ℕ ↦ ((2 : ℝ) ^ p * (p : ℝ) ^ 2) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop p, ht_tend.eventually (Iio_mem_nhds hε)] with N hNp hNε x hx
  have hxp_mem : x ^ p ∈ Set.Icc (-1 : ℝ) 1 :=
    abs_le.mp (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) (abs_le.mpr hx))
  rw [Real.dist_eq, abs_sub_comm]
  exact (abs_clamp_sub_le hxp_mem (F N x)).trans_lt ((hF_bound N hNp x hx).trans_lt hNε)

private def purePSpinCouplingEquiv (p N : ℕ) :
    purePSpinCouplingIndices p N ≃ Finset.univ.powersetCard p (α := Fin N) where
  toFun J := ⟨Finset.univ.image J.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
    rw [Finset.card_image_of_injective _ J.2.injective, Finset.card_fin]⟩⟩
  invFun A := ⟨A.1.orderEmbOfFin (Finset.mem_powersetCard.mp A.2).2,
    (A.1.orderEmbOfFin (Finset.mem_powersetCard.mp A.2).2).strictMono⟩
  left_inv J := by
    refine Subtype.ext (funext fun k ↦ ?_)
    have hcard : (Finset.univ.image J.1).card = p := by
      rw [Finset.card_image_of_injective _ J.2.injective, Finset.card_fin]
    exact congrFun (Finset.orderEmbOfFin_unique hcard
      (fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)) J.2).symm k
  right_inv A := by
    refine Subtype.ext ?_; dsimp only
    have hA := (Finset.mem_powersetCard.mp A.2).2
    have hsub : Finset.univ.image (A.1.orderEmbOfFin hA) ⊆ A.1 :=
      Finset.image_subset_iff.mpr fun k _ ↦ A.1.orderEmbOfFin_mem hA k
    have hcard : (Finset.univ.image (A.1.orderEmbOfFin hA)).card = A.1.card := by
      rw [Finset.card_image_of_injective _ (A.1.orderEmbOfFin hA).injective, Finset.card_fin, hA]
    exact Finset.eq_of_subset_of_card_le hsub hcard.ge

private lemma spin_inter_split {N : ℕ} (σ τ : SpinConfig N) (A : Finset (Fin N)) :
    A = (A ∩ Finset.univ.filter fun j : Fin N ↦ σ j = τ j) ∪
        (A ∩ Finset.univ.filter fun j : Fin N ↦ σ j ≠ τ j) ∧
      Disjoint (A ∩ Finset.univ.filter fun j : Fin N ↦ σ j = τ j)
        (A ∩ Finset.univ.filter fun j : Fin N ↦ σ j ≠ τ j) := by
  refine ⟨by ext j; simp only [mem_union, mem_inter, mem_filter, mem_univ, true_and]; tauto, ?_⟩
  rw [Finset.disjoint_left]; intro j hj1 hj2
  simp only [mem_inter, mem_filter] at hj1 hj2; exact hj2.2.2 hj1.2.2

private lemma strictMono_prod_spin_eq_sum_choose {p N : ℕ} (σ τ : SpinConfig N) :
    (∑ J : purePSpinCouplingIndices p N,
      ∏ k : Fin p, (spinVal (σ (J.1 k)) * spinVal (τ (J.1 k)))) =
      ∑ a ∈ Finset.range (p + 1), (-1 : ℝ) ^ (p - a) *
        ((Finset.univ.filter fun j : Fin N ↦ σ j = τ j).card.choose a : ℝ) *
        ((Finset.univ.filter fun j : Fin N ↦ σ j ≠ τ j).card.choose (p - a) : ℝ) := by
  let S_pos : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ σ j = τ j
  let S_neg : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ σ j ≠ τ j
  have hsum_powerset : (∑ J : purePSpinCouplingIndices p N,
      ∏ k : Fin p, (spinVal (σ (J.1 k)) * spinVal (τ (J.1 k)))) =
      ∑ A ∈ Finset.univ.powersetCard p, ∏ j ∈ A, (spinVal (σ j) * spinVal (τ j)) := by
    have h1 : (∑ J : purePSpinCouplingIndices p N,
        ∏ k : Fin p, (spinVal (σ (J.1 k)) * spinVal (τ (J.1 k)))) =
        ∑ J : purePSpinCouplingIndices p N,
          ∏ j ∈ (purePSpinCouplingEquiv p N J).1, (spinVal (σ j) * spinVal (τ j)) := by
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      exact Finset.prod_bij (M := ℝ) (fun k _ ↦ J.1 k)
        (fun k _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ k))
        (fun _ _ _ _ h ↦ J.2.injective h)
        (fun j hj ↦ by
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj; exact ⟨k, Finset.mem_univ k, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [h1, Equiv.sum_comp (purePSpinCouplingEquiv p N)
      (fun A : Finset.univ.powersetCard p ↦ ∏ j ∈ A.1, (spinVal (σ j) * spinVal (τ j))),
      Finset.sum_coe_sort (Finset.univ.powersetCard p)
        (fun A ↦ ∏ j ∈ A, (spinVal (σ j) * spinVal (τ j)))]
  rw [hsum_powerset]
  have hprod_A : ∀ A : Finset (Fin N),
      (∏ j ∈ A, (spinVal (σ j) * spinVal (τ j))) = (-1 : ℝ) ^ (A ∩ S_neg).card := by
    intro A; obtain ⟨hsplit, hdisj⟩ := spin_inter_split σ τ A
    conv_lhs => rw [hsplit, Finset.prod_union hdisj]
    have hpos_prod : ∏ j ∈ A ∩ S_pos, (spinVal (σ j) * spinVal (τ j)) = 1 :=
      Finset.prod_eq_one (M := ℝ) fun j hj ↦ by
        simp only [S_pos, mem_inter, mem_filter] at hj; rw [hj.2.2, ← sq, spinVal_sq]
    have hneg_prod : ∏ j ∈ A ∩ S_neg, (spinVal (σ j) * spinVal (τ j)) =
        (-1 : ℝ) ^ (A ∩ S_neg).card := by
      rw [Finset.prod_congr rfl fun j hj ↦ ?_, Finset.prod_const]
      simp only [S_neg, mem_inter, mem_filter] at hj
      cases h1 : σ j <;> cases h2 : τ j <;> simp [h1, h2] at hj ⊢
    rw [hpos_prod, one_mul, hneg_prod]
  simp_rw [hprod_A]
  have hfiber : (∑ A ∈ Finset.univ.powersetCard p, (-1 : ℝ) ^ (A ∩ S_neg).card) =
      ∑ a ∈ Finset.range (p + 1),
        ∑ _A ∈ (Finset.univ.powersetCard p).filter (fun A ↦ (A ∩ S_pos).card = a),
          (-1 : ℝ) ^ (p - a) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun A ↦ (A ∩ S_pos).card)
      (t := Finset.range (p + 1))]
    · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun A hA ↦ ?_
      simp only [mem_filter, mem_powersetCard] at hA
      obtain ⟨hsplit, hdisj⟩ := spin_inter_split σ τ A
      have hcard_sum : (A ∩ S_pos).card + (A ∩ S_neg).card = p := by
        rw [← Finset.card_union_of_disjoint hdisj, ← hsplit, hA.1.2]
      rw [show (A ∩ S_neg).card = p - a by omega]
    · intro A hA; rw [mem_powersetCard] at hA
      rw [Finset.mem_range, Nat.lt_succ_iff, ← hA.2]
      exact Finset.card_le_card Finset.inter_subset_left
  rw [hfiber]; refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_fiber : ((Finset.univ.powersetCard p).filter (fun A ↦ (A ∩ S_pos).card = a)).card =
      S_pos.card.choose a * S_neg.card.choose (p - a) := by
    rw [← Finset.card_powersetCard, ← Finset.card_powersetCard, ← Finset.card_product]
    refine Finset.card_bij (fun A _ ↦ (A ∩ S_pos, A ∩ S_neg)) ?_ ?_ ?_
    · intro A hA; simp only [mem_filter, mem_powersetCard, mem_product] at hA ⊢
      obtain ⟨hsplit, hdisj⟩ := spin_inter_split σ τ A
      have hcard_sum : (A ∩ S_pos).card + (A ∩ S_neg).card = p := by
        rw [← Finset.card_union_of_disjoint hdisj, ← hsplit, hA.1.2]
      exact ⟨⟨Finset.inter_subset_right, hA.2⟩, ⟨Finset.inter_subset_right, by omega⟩⟩
    · intro A₁ _ A₂ _ heq
      obtain ⟨h1, _⟩ := spin_inter_split σ τ A₁; obtain ⟨h2, _⟩ := spin_inter_split σ τ A₂
      have h12 := Prod.ext_iff.mp heq; dsimp only at h12; rw [h1, h2, h12.1, h12.2]
    · intro ⟨B₁, B₂⟩ hB; simp only [mem_product, mem_powersetCard] at hB
      have hA_pos : (B₁ ∪ B₂) ∩ S_pos = B₁ := by
        ext j; simp only [mem_inter, mem_union, S_pos, mem_filter, mem_univ, true_and]
        refine ⟨?_, fun hj ↦ ⟨Or.inl hj, (mem_filter.mp (hB.1.1 hj)).2⟩⟩
        rintro ⟨hj | hj, h⟩
        · exact hj
        · exact absurd h (mem_filter.mp (hB.2.1 hj)).2
      have hA_neg : (B₁ ∪ B₂) ∩ S_neg = B₂ := by
        ext j; simp only [mem_inter, mem_union, S_neg, mem_filter, mem_univ, true_and]
        refine ⟨?_, fun hj ↦ ⟨Or.inr hj, (mem_filter.mp (hB.2.1 hj)).2⟩⟩
        rintro ⟨hj | hj, h⟩
        · exact absurd (mem_filter.mp (hB.1.1 hj)).2 h
        · exact hj
      have hdisj : Disjoint B₁ B₂ := Finset.disjoint_left.mpr fun j hj1 hj2 ↦
        (mem_filter.mp (hB.2.1 hj2)).2 (mem_filter.mp (hB.1.1 hj1)).2
      have ha_le : a ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      refine ⟨B₁ ∪ B₂, ?_, Prod.ext hA_pos hA_neg⟩
      simp only [mem_filter, mem_powersetCard]
      exact ⟨⟨Finset.subset_univ _, by
        rw [Finset.card_union_of_disjoint hdisj, hB.1.2, hB.2.2]; omega⟩, by
        rw [hA_pos, hB.1.2]⟩
  rw [hcard_fiber, Nat.cast_mul]; ring

private lemma descFactorial_eq_prod_sub (n m : ℕ) :
    (n.descFactorial m : ℝ) = ∏ r ∈ Finset.range m, ((n : ℝ) - (r : ℝ)) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih]
    by_cases hk : k ≤ n
    · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hk]; ring
    · push Not at hk
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_succ_of_lt hk),
        Nat.descFactorial_eq_zero_iff_lt.mpr hk]; simp

/-- Centeredness of the pure $p$-spin interaction energy under centered Gaussian couplings. -/
theorem mean_purePSpinEnergy_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (p N : ℕ) {g : purePSpinCouplingIndices p N → Ω → ℝ}
    (hg_int : ∀ J, Integrable (g J) P) (hg_mean : ∀ J, ∫ ω, g J ω ∂P = 0)
    (σ : SpinConfig N) :
    ∫ ω, purePSpinEnergy p N g σ ω ∂P = 0 := by
  simp only [purePSpinEnergy_def, integral_const_mul]
  rw [integral_sum_of_mem Finset.univ fun J _ ↦ (hg_int J).mul_const _]
  simp [integral_mul_const, hg_mean]

private lemma abs_integral_mul_le_of_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f₁ f₂ : Ω → ℝ} (hf₁ : MemLp f₁ 2 P) (hf₂ : MemLp f₂ 2 P) {B : ℝ}
    (h1 : ∫ ω, f₁ ω * f₁ ω ∂P ≤ B) (h2 : ∫ ω, f₂ ω * f₂ ω ∂P ≤ B) :
    |∫ ω, f₁ ω * f₂ ω ∂P| ≤ B := by
  have h11 : Integrable (fun ω ↦ f₁ ω * f₁ ω) P := hf₁.integrable_mul hf₁
  have h12 : Integrable (fun ω ↦ 2 * (f₁ ω * f₂ ω)) P := (hf₁.integrable_mul hf₂).const_mul 2
  have h22 : Integrable (fun ω ↦ f₂ ω * f₂ ω) P := hf₂.integrable_mul hf₂
  have hpos : 0 ≤ (∫ ω, f₁ ω * f₁ ω ∂P) + 2 * (∫ ω, f₁ ω * f₂ ω ∂P) + (∫ ω, f₂ ω * f₂ ω ∂P) := by
    calc 0 ≤ ∫ ω, (f₁ ω + f₂ ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
      _ = ∫ ω, ((f₁ ω * f₁ ω + 2 * (f₁ ω * f₂ ω)) + f₂ ω * f₂ ω) ∂P :=
          integral_congr_ae (.of_forall fun _ ↦ by ring)
      _ = (∫ ω, (f₁ ω * f₁ ω + 2 * (f₁ ω * f₂ ω)) ∂P) + (∫ ω, f₂ ω * f₂ ω ∂P) :=
          integral_add (h11.add h12) h22
      _ = (∫ ω, f₁ ω * f₁ ω ∂P) + 2 * (∫ ω, f₁ ω * f₂ ω ∂P) + (∫ ω, f₂ ω * f₂ ω ∂P) := by
          rw [integral_add h11 h12, integral_const_mul]
  have hneg : 0 ≤ (∫ ω, f₁ ω * f₁ ω ∂P) - 2 * (∫ ω, f₁ ω * f₂ ω ∂P) + (∫ ω, f₂ ω * f₂ ω ∂P) := by
    calc 0 ≤ ∫ ω, (f₁ ω - f₂ ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
      _ = ∫ ω, ((f₁ ω * f₁ ω - 2 * (f₁ ω * f₂ ω)) + f₂ ω * f₂ ω) ∂P :=
          integral_congr_ae (.of_forall fun _ ↦ by ring)
      _ = (∫ ω, (f₁ ω * f₁ ω - 2 * (f₁ ω * f₂ ω)) ∂P) + (∫ ω, f₂ ω * f₂ ω ∂P) :=
          integral_add (h11.sub h12) h22
      _ = (∫ ω, f₁ ω * f₁ ω ∂P) - 2 * (∫ ω, f₁ ω * f₂ ω ∂P) + (∫ ω, f₂ ω * f₂ ω ∂P) := by
          rw [integral_sub h11 h12, integral_const_mul]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Exact covariance identity for the pure $p$-spin interaction energy (Equations (1.1) and (1.4))
under i.i.d. centered unit-variance Gaussian couplings:
$\mathbb{E}[U_{p,N}(\sigma) U_{p,N}(\tau)] = N c_{p,N}(r_N(\sigma, \tau))$. -/
theorem cov_purePSpinEnergy_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p N : ℕ} (hp : 1 ≤ p) (hN : 1 ≤ N)
    {g : purePSpinCouplingIndices p N → Ω → ℝ}
    (hg_law : ∀ J, HasLaw (g J) (gaussianReal 0 1) P)
    (hg_indep : iIndepFun g P) (σ τ : SpinConfig N) :
    ∫ ω, purePSpinEnergy p N g σ ω * purePSpinEnergy p N g τ ω ∂P =
      (N : ℝ) * purePSpinCov p N (overlap N σ τ) := by
  classical
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hg_gauss : ∀ J, HasGaussianLaw (g J) P := fun J ↦ (hg_law J).hasGaussianLaw
  have hg_mem2 : ∀ J, MemLp (g J) 2 P := fun J ↦ (hg_gauss J).memLp_two
  have hg_mean : ∀ J, ∫ ω, g J ω ∂P = 0 := fun J ↦ by rw [(hg_law J).integral_eq]; simp
  have hg_cov : ∀ J₁ J₂ : purePSpinCouplingIndices p N,
      ∫ ω, g J₁ ω * g J₂ ω ∂P = if J₁ = J₂ then 1 else 0 := by
    intro J₁ J₂
    by_cases hJ : J₁ = J₂
    · subst hJ
      have hvar : Var[g J₁; P] = 1 := by
        rw [(hg_law J₁).variance_eq]; exact variance_id_gaussianReal
      rw [variance_eq_integral (hg_gauss J₁).aemeasurable, hg_mean J₁] at hvar
      simpa [sq] using hvar
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hJ,
        (hg_indep.indepFun hJ).integral_fun_mul_eq_mul_integral
          (hg_gauss J₁).aemeasurable.aestronglyMeasurable
          (hg_gauss J₂).aemeasurable.aestronglyMeasurable, hg_mean J₁, zero_mul]
  let c_norm : ℝ := Real.sqrt ((p.factorial : ℝ) / (N : ℝ) ^ (p - 1))
  let w : SpinConfig N → purePSpinCouplingIndices p N → ℝ :=
    fun η J ↦ ∏ k : Fin p, spinVal (η (J.1 k))
  have hexpand : ∀ η₁ η₂ ω, purePSpinEnergy p N g η₁ ω * purePSpinEnergy p N g η₂ ω =
      c_norm ^ 2 * ∑ J₁, ∑ J₂, (w η₁ J₁ * w η₂ J₂) * (g J₁ ω * g J₂ ω) := by
    intro η₁ η₂ ω
    rw [purePSpinEnergy_def, purePSpinEnergy_def]
    have hprod : (∑ J₁, g J₁ ω * w η₁ J₁) * (∑ J₂, g J₂ ω * w η₂ J₂) =
        ∑ J₁, ∑ J₂, (w η₁ J₁ * w η₂ J₂) * (g J₁ ω * g J₂ ω) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun J₁ _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun J₂ _ ↦ by ring
    change (c_norm * ∑ J₁, g J₁ ω * w η₁ J₁) * (c_norm * ∑ J₂, g J₂ ω * w η₂ J₂) = _
    rw [show (c_norm * ∑ J₁, g J₁ ω * w η₁ J₁) * (c_norm * ∑ J₂, g J₂ ω * w η₂ J₂) =
      c_norm ^ 2 * ((∑ J₁, g J₁ ω * w η₁ J₁) * (∑ J₂, g J₂ ω * w η₂ J₂)) by ring, hprod]
  have hcov_pair : ∀ η₁ η₂ : SpinConfig N,
      ∫ ω, purePSpinEnergy p N g η₁ ω * purePSpinEnergy p N g η₂ ω ∂P =
        ((p.factorial : ℝ) / (N : ℝ) ^ (p - 1)) *
          ∑ J : purePSpinCouplingIndices p N,
            ∏ k : Fin p, (spinVal (η₁ (J.1 k)) * spinVal (η₂ (J.1 k))) := by
    intro η₁ η₂; simp_rw [hexpand η₁ η₂]
    rw [integral_const_mul, integral_sum_of_mem Finset.univ (f := fun J₁ ω ↦
        ∑ J₂, (w η₁ J₁ * w η₂ J₂) * (g J₁ ω * g J₂ ω)) fun J₁ _ ↦
      integrable_sum_of_mem Finset.univ fun J₂ _ ↦
        ((hg_mem2 J₁).integrable_mul (hg_mem2 J₂)).const_mul _]
    have hsum_eq : ∑ J₁, ∫ ω, ∑ J₂, (w η₁ J₁ * w η₂ J₂) * (g J₁ ω * g J₂ ω) ∂P =
        ∑ J : purePSpinCouplingIndices p N,
          ∏ k : Fin p, (spinVal (η₁ (J.1 k)) * spinVal (η₂ (J.1 k))) := by
      refine Finset.sum_congr rfl fun J₁ _ ↦ ?_
      rw [integral_sum_of_mem Finset.univ (f := fun J₂ ω ↦
          (w η₁ J₁ * w η₂ J₂) * (g J₁ ω * g J₂ ω)) fun J₂ _ ↦
        ((hg_mem2 J₁).integrable_mul (hg_mem2 J₂)).const_mul _]
      simp_rw [integral_const_mul, hg_cov, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ J₁) h]
      dsimp [w]; rw [← Finset.prod_mul_distrib]
    rw [hsum_eq, Real.sq_sqrt (by positivity)]
  have hcov_raw := hcov_pair σ τ
  let S_pos : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ σ j = τ j
  let S_neg : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ σ j ≠ τ j
  have hcard_sum : S_pos.card + S_neg.card = N := by
    simpa [S_pos, S_neg] using
      Finset.card_filter_add_card_filter_not (fun j : Fin N ↦ σ j = τ j) (s := Finset.univ)
  have hov : overlap N σ τ = 1 - 2 * (S_neg.card : ℝ) / (N : ℝ) :=
    overlap_eq_one_sub_two_div_hammingDist (Nat.succ_le_iff.mp hN) σ τ
  have hplus : (1 + overlap N σ τ) / 2 = (S_pos.card : ℝ) / (N : ℝ) := by
    have hc : (S_pos.card : ℝ) + (S_neg.card : ℝ) = (N : ℝ) := by exact_mod_cast hcard_sum
    rw [hov]; field_simp [hN_ne]; linarith
  have hminus : (overlap N σ τ - 1) / 2 = -((S_neg.card : ℝ) / (N : ℝ)) := by
    rw [hov]; field_simp [hN_ne]; ring
  let rawCov : ℝ := ∑ a ∈ Finset.range (p + 1), (p.choose a : ℝ) *
    (∏ r ∈ Finset.range a, ((1 + overlap N σ τ) / 2 - (r : ℝ) / (N : ℝ))) *
    (∏ s ∈ Finset.range (p - a), ((overlap N σ τ - 1) / 2 + (s : ℝ) / (N : ℝ)))
  have hraw_eq : ((p.factorial : ℝ) / (N : ℝ) ^ (p - 1)) *
      (∑ J : purePSpinCouplingIndices p N,
        ∏ k : Fin p, (spinVal (σ (J.1 k)) * spinVal (τ (J.1 k)))) =
      (N : ℝ) * rawCov := by
    rw [strictMono_prod_spin_eq_sum_choose]; dsimp [rawCov]; rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha_le : a ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hprod_a : (∏ r ∈ Finset.range a, ((1 + overlap N σ τ) / 2 - (r : ℝ) / (N : ℝ))) =
        ((N : ℝ) ^ a)⁻¹ * (a.factorial : ℝ) * (S_pos.card.choose a : ℝ) := by
      rw [Finset.prod_congr rfl fun r _ ↦ by rw [hplus, ← sub_div], Finset.prod_div_distrib,
        Finset.prod_const, Finset.card_range, div_eq_inv_mul, ← descFactorial_eq_prod_sub,
        Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]; ring
    have hprod_b : (∏ s ∈ Finset.range (p - a), ((overlap N σ τ - 1) / 2 + (s : ℝ) / (N : ℝ))) =
        ((N : ℝ) ^ (p - a))⁻¹ * (-1 : ℝ) ^ (p - a) *
          ((p - a).factorial : ℝ) * (S_neg.card.choose (p - a) : ℝ) := by
      have hneg_prod : ∀ m : ℕ, (∏ s ∈ Finset.range m, (-((S_neg.card : ℝ) - (s : ℝ)))) =
          (-1 : ℝ) ^ m * ∏ s ∈ Finset.range m, ((S_neg.card : ℝ) - (s : ℝ)) := fun m ↦ by
        induction m with
        | zero => simp
        | succ k ih => rw [Finset.prod_range_succ, Finset.prod_range_succ, pow_succ, ih]; ring
      rw [Finset.prod_congr rfl fun s _ ↦ by rw [hminus, ← neg_div, ← add_div],
        Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, div_eq_inv_mul]
      have hnum : (∏ s ∈ Finset.range (p - a), (-(S_neg.card : ℝ) + (s : ℝ))) =
          (-1 : ℝ) ^ (p - a) * ∏ s ∈ Finset.range (p - a), ((S_neg.card : ℝ) - (s : ℝ)) := by
        rw [← hneg_prod]; exact Finset.prod_congr rfl fun s _ ↦ by ring
      rw [hnum, ← descFactorial_eq_prod_sub, Nat.descFactorial_eq_factorial_mul_choose,
        Nat.cast_mul]; ring
    rw [hprod_a, hprod_b]
    have hchoose_fac : (p.choose a : ℝ) * (a.factorial : ℝ) * ((p - a).factorial : ℝ) =
        (p.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial ha_le
    have hpow_N : ((N : ℝ) ^ a)⁻¹ * ((N : ℝ) ^ (p - a))⁻¹ = ((N : ℝ) ^ p)⁻¹ := by
      rw [← mul_inv, ← pow_add, Nat.add_sub_of_le ha_le]
    have hN_pow : (N : ℝ) * ((N : ℝ) ^ p)⁻¹ = ((N : ℝ) ^ (p - 1))⁻¹ := by
      obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hp)
      simp only [Nat.succ_sub_one, pow_succ']
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul]
    rw [div_eq_mul_inv, ← hchoose_fac, ← hN_pow, ← hpow_N]; ring
  have hraw_mem : rawCov ∈ Set.Icc (-1 : ℝ) 1 := by
    have hdiag_le : ∀ η : SpinConfig N,
        ∫ ω, purePSpinEnergy p N g η ω * purePSpinEnergy p N g η ω ∂P ≤ (N : ℝ) := by
      intro η; rw [hcov_pair η η]
      have hterm : ∀ J : purePSpinCouplingIndices p N,
          (∏ k : Fin p, (spinVal (η (J.1 k)) * spinVal (η (J.1 k)))) = 1 := fun J ↦
        Finset.prod_eq_one fun k _ ↦ by rw [← sq, spinVal_sq]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [Fintype.card_congr (purePSpinCouplingEquiv p N), Fintype.card_coe,
        Finset.card_powersetCard, Finset.card_fin]
      have hchoose_fac : (p.factorial : ℝ) * (N.choose p : ℝ) ≤ (N : ℝ) ^ p := by
        exact_mod_cast
          (Nat.descFactorial_eq_factorial_mul_choose N p ▸ Nat.descFactorial_le_pow N p)
      obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hp)
      calc ((q + 1).factorial : ℝ) / (N : ℝ) ^ (q + 1 - 1) * (N.choose (q + 1) : ℝ)
          = (((q + 1).factorial : ℝ) * (N.choose (q + 1) : ℝ)) / (N : ℝ) ^ q := by
            simp only [Nat.add_sub_cancel]; ring
        _ ≤ (N : ℝ) ^ (q + 1) / (N : ℝ) ^ q :=
            div_le_div_of_nonneg_right hchoose_fac (by positivity)
        _ = (N : ℝ) := by rw [pow_succ', mul_div_cancel_right₀ _ (pow_ne_zero q hN_ne)]
    have hU_mem2 : ∀ η : SpinConfig N, MemLp (purePSpinEnergy p N g η) 2 P := fun η ↦ by
      have hfun : purePSpinEnergy p N g η = fun ω ↦ c_norm * ∑ J, g J ω * w η J :=
        funext fun ω ↦ purePSpinEnergy_def p N g η ω
      rw [hfun]
      exact (memLp_sum_of_mem Finset.univ fun J _ ↦ (hg_mem2 J).mul_const _).const_mul _
    have hcov_abs := abs_integral_mul_le_of_sq_le (hU_mem2 σ) (hU_mem2 τ) (hdiag_le σ) (hdiag_le τ)
    rw [hcov_raw, hraw_eq, abs_mul, abs_of_pos hN_pos] at hcov_abs
    exact abs_le.mp ((mul_le_mul_iff_of_pos_left hN_pos).mp (by simpa [mul_one] using hcov_abs))
  have hclamp_eq : purePSpinCov p N (overlap N σ τ) = rawCov := by
    rw [purePSpinCov_def, min_eq_right hraw_mem.2, max_eq_right hraw_mem.1]
  rw [hcov_raw, hraw_eq, hclamp_eq]

/-- The pure $p$-spin interaction energy $U_{p,N}$ with i.i.d. standard Gaussian couplings is a
Gaussian process on $\mathcal{Q}_N$. -/
theorem isGaussianProcess_purePSpinEnergy {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (p N : ℕ) {g : purePSpinCouplingIndices p N → Ω → ℝ}
    (hg_law : ∀ J, HasLaw (g J) (gaussianReal 0 1) P)
    (hg_indep : iIndepFun g P) :
    IsGaussianProcess (purePSpinEnergy p N g) P := by
  have hg_proc : IsGaussianProcess g P := ⟨fun I ↦
    (hg_indep.precomp Subtype.val_injective).hasGaussianLaw
      fun i ↦ (hg_law i.1).hasGaussianLaw⟩
  refine hg_proc.of_isGaussianProcess fun σ ↦ ?_
  let c_norm : ℝ := Real.sqrt ((p.factorial : ℝ) / (N : ℝ) ^ (p - 1))
  let w : purePSpinCouplingIndices p N → ℝ := fun J ↦ ∏ k : Fin p, spinVal (σ (J.1 k))
  let L_σ : (Finset.univ → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ c_norm * ∑ J : purePSpinCouplingIndices p N,
        x ⟨J, Finset.mem_univ J⟩ * w J
      map_add' := fun x y ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
      map_smul' := fun r x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        calc c_norm * ∑ J : purePSpinCouplingIndices p N, (r * x ⟨J, Finset.mem_univ J⟩) * w J
            = (c_norm * r) * ∑ J : purePSpinCouplingIndices p N,
                x ⟨J, Finset.mem_univ J⟩ * w J := by
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun J _ ↦ by ring
          _ = r * (c_norm * ∑ J : purePSpinCouplingIndices p N,
                x ⟨J, Finset.mem_univ J⟩ * w J) := by ring }
  exact ⟨Finset.univ, L_σ.toContinuousLinearMap, fun ω ↦ purePSpinEnergy_def p N g σ ω⟩

/-- The pure $p$-spin interaction energy $U_{p,N}$ under i.i.d. standard Gaussian couplings
satisfies `IsPSpinProcess` with covariance function `purePSpinCov` (Equations (1.1)–(1.4)). -/
theorem isPSpinProcess_purePSpinEnergy {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : ∀ p N : ℕ, purePSpinCouplingIndices p N → Ω → ℝ}
    (hg_law : ∀ p N J, HasLaw (g p N J) (gaussianReal 0 1) P)
    (hg_indep : ∀ p N, iIndepFun (g p N) P) :
    IsPSpinProcess P (fun p N ↦ purePSpinEnergy p N (g p N)) purePSpinCov where
  isGaussianProcess p _ N _ := isGaussianProcess_purePSpinEnergy p N (hg_law p N) (hg_indep p N)
  mean_zero p _ N _ σ := mean_purePSpinEnergy_eq_zero p N
    (fun J ↦ (hg_law p N J).hasGaussianLaw.integrable)
    (fun J ↦ by rw [(hg_law p N J).integral_eq]; simp) σ
  cov_eq p hp N hN σ τ := cov_purePSpinEnergy_eq (by omega) hN (hg_law p N) (hg_indep p N) σ τ
  mapsTo_Icc p _ N _ := purePSpinCov_mapsTo_Icc p N
  tendstoUniformlyOn p _ := tendstoUniformlyOn_purePSpinCov p

end

end Papers.arxiv_2505_02458
