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

public import Papers.arxiv_2505_02458.Defs

import PaperLib.Probability.ConfigurationModel.CutCounting
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Moments.SubGaussian
import Papers.arxiv_2505_02458.GaussianConcentration
import Papers.arxiv_2505_02458.LowerBound

/-!
# Classical $p$-Spin Limit to the Random Energy Model

Proof of Proposition 1.1 (`\label{prop:Clpinfty}`, Equation (1.7)) of Kouraich, Manai, and
Warzel, *The Quantum Random Energy Model is the Limit of Quantum $p$-Spin Glasses*
(`arXiv:2505.02458v2`):

1. **Upper bounds on the classical quenched pressure** (`expected_classicalPressure_le_half_sq`,
   `classicalPressure_sub_le_max_neg_energy`, `expected_classicalPressure_le_remPressure`,
   `classicalPressure_limsup_le_remPressure`): annealed Jensen bound
   $\mathbb{E}[\Phi_{p,N}(\beta, 0)] \le \frac{1}{2}\beta^2 c_{p,N}(1)$, zero-temperature slope
   bound $\Phi_{p,N}(\beta_2, 0) - \Phi_{p,N}(\beta_1, 0) \le (\beta_2 - \beta_1) N^{-1}
   \max_\sigma (-U_p(\sigma))$, and Massart's Gaussian maximum bound
   $\mathbb{E}[\max_\sigma (-U_p(\sigma))] \le \beta_c N$ yielding
   $\mathbb{E}[\Phi_{p,N}(\beta, 0)] \le \Phi_\infty(\beta, 0)$.
2. **Convexity and truncated second-moment lower bound** (`convexOn_classicalPressure`,
   `classicalPressure_liminf_ge_half_sq_of_lt_betaCrit`,
   `classicalPressure_liminf_ge_remPressure`): Hölder convexity of $\beta \mapsto
   \Phi_{p,N}(\beta, 0)$ on $[0, \infty)$, truncated partition-function second moment with
   binomial entropy counting (`choose_le_exp_binaryEntropy`), Paley–Zygmund concentration, and
   pressure self-averaging at $\Gamma = 0$ establishing
   $\liminf_{p \to \infty} \liminf_{N \to \infty} \mathbb{E}[\Phi_{p,N}(\beta, 0)] \ge
   \Phi_\infty(\beta, 0)$.
3. **Convergence of the classical $p$-spin quenched pressure**
   (`classicalPressure_liminf_tendsto_remPressure`,
   `classicalPressure_limsup_tendsto_remPressure`,
   `classicalPressure_tendsto_remPressure_of_tendsto`, Proposition 1.1, Equation (1.7)):
   $$\lim_{p \to \infty} \lim_{N \to \infty} \mathbb{E}[\Phi_{p,N}(\beta, 0)] =
     \Phi_\infty(\beta, 0).$$

## Source correspondence

`PSpinLimit_v2.tex`:
- Section 1.1 (`\label{prop:Clpinfty}`, `\label{eq:convclassical}`):
  `expected_classicalPressure_le_half_sq`, `classicalPressure_sub_le_max_neg_energy`,
  `expected_classicalPressure_le_remPressure`, `classicalPressure_limsup_le_remPressure`,
  `convexOn_classicalPressure`, `classicalPressure_liminf_ge_half_sq_of_lt_betaCrit`,
  `classicalPressure_liminf_ge_remPressure`, `classicalPressure_liminf_tendsto_remPressure`,
  `classicalPressure_limsup_tendsto_remPressure`,
  `classicalPressure_tendsto_remPressure_of_tendsto`.
-/

@[expose] public section

namespace Papers.arxiv_2505_02458

open Filter Finset MeasureTheory ProbabilityTheory ProbabilityTheory.ConfigurationModel
open Real Topology
open scoped NNReal ENNReal

noncomputable section

private lemma integrable_sum_of_mem {α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset α) {f : α → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [show (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω from
      funext fun ω ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_of_mem {α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset α) {f : α → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [show (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω from
      funext fun ω ↦ Finset.sum_insert ha, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_of_mem s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma aemeasurable_sum_of_mem {α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset α) {f : α → Ω → ℝ} (hf : ∀ i ∈ s, AEMeasurable (f i) P) :
    AEMeasurable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [show (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω from
      funext fun ω ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma aemeasurable_sup'_of_mem {α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset α) (hs : s.Nonempty) {f : α → Ω → ℝ} (hf : ∀ i ∈ s, AEMeasurable (f i) P) :
    AEMeasurable (fun ω ↦ s.sup' hs fun i ↦ f i ω) P := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    rw [show (fun ω ↦ (Finset.cons a s ha).sup' (by simp) fun i ↦ f i ω) =
        fun ω ↦ f a ω ⊔ s.sup' hs fun i ↦ f i ω from funext fun ω ↦ Finset.sup'_cons hs _]
    exact (hf a (Finset.mem_cons_self a s)).sup (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma indicator_ae_eq_toMeasurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Set Ω} (hE : NullMeasurableSet E P) (f : Ω → ℝ) :
    E.indicator f =ᵐ[P] (toMeasurable P E).indicator f := by
  filter_upwards [hE.toMeasurable_ae_eq] with ω hω
  by_cases h : ω ∈ toMeasurable P E
  · have h' : ω ∈ E := hω.mp h
    rw [Set.indicator_of_mem h', Set.indicator_of_mem h]
  · have h' : ω ∉ E := fun h0 ↦ h (hω.mpr h0)
    rw [Set.indicator_of_notMem h', Set.indicator_of_notMem h]

private lemma integrable_indicator_of_nullMeasurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : Set Ω} (hE : NullMeasurableSet E P) {f : Ω → ℝ} (hf : Integrable f P) :
    Integrable (E.indicator f) P :=
  (hf.indicator (measurableSet_toMeasurable P E)).congr (indicator_ae_eq_toMeasurable hE f).symm

private lemma eventually_le_of_tendsto_zero {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop (nhds 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in Filter.atTop, f N ≤ ε := by
  have hmem : ∀ᶠ N in Filter.atTop, dist (f N) 0 < ε :=
    (Metric.tendsto_nhds.mp hf) ε hε
  filter_upwards [hmem] with N hN
  rw [Real.dist_eq, sub_zero] at hN
  exact ((le_abs_self _).trans_lt hN).le

private lemma exp_mul_gaussian_mgf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasGaussianLaw X P)
    (hmean : ∫ ω, X ω ∂P = 0) {v : ℝ} (hvar : ∫ ω, (X ω) ^ 2 ∂P = v) (t : ℝ) :
    ∫ ω, Real.exp (t * X ω) ∂P = Real.exp ((1 / 2 : ℝ) * t ^ 2 * v) := by
  let v₀ : ℝ≥0 := Var[X; P].toNNReal
  have hv₀_coe : (v₀ : ℝ) = v := by
    rw [Real.coe_toNNReal _ (variance_nonneg _ _), variance_eq_integral hX.aemeasurable, hmean]
    simpa using hvar
  have hlaw : HasLaw X (gaussianReal 0 v₀) P :=
    { aemeasurable := hX.aemeasurable
      map_eq := by simpa [hmean, v₀] using hX.map_eq_gaussianReal }
  have hmgf := mgf_gaussianReal hlaw t
  rw [mgf] at hmgf
  rw [hmgf, hv₀_coe]; congr 1; ring

private lemma integrable_exp_mul_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasGaussianLaw X P)
    (hmean : ∫ ω, X ω ∂P = 0) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * X ω)) P := by
  let v₀ : ℝ≥0 := Var[X; P].toNNReal
  have hlaw : HasLaw X (gaussianReal 0 v₀) P :=
    { aemeasurable := hX.aemeasurable
      map_eq := by simpa [hmean, v₀] using hX.map_eq_gaussianReal }
  exact hlaw.integrable_comp (integrable_exp_mul_gaussianReal t)

private lemma hasGaussianLaw_pair_add {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : SpinConfig N → Ω → ℝ} (hU : IsGaussianProcess U P) (σ τ : SpinConfig N) :
    HasGaussianLaw (fun ω ↦ U σ ω + U τ ω) P := by
  let L : (Finset.univ → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset.univ ↦ ℝ) ⟨σ, Finset.mem_univ σ⟩) +
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset.univ ↦ ℝ) ⟨τ, Finset.mem_univ τ⟩)
  have hcomp : (fun ω ↦ U σ ω + U τ ω) = L ∘ (fun ω ↦ Finset.univ.restrict (U · ω)) := by
    ext ω; rfl
  rw [hcomp]
  exact (hU.hasGaussianLaw Finset.univ).map L

/-! ### Section 1: Upper Bounds on the Classical Quenched Pressure -/

/-- **Annealed Jensen upper bound** on the classical quenched pressure: for $p \ge 2$, $N \ge 1$,
and $\beta \ge 0$,
$$\mathbb{E}[\Phi_{p,N}(\beta, 0)] \le \frac{1}{2} \beta^2 c_{p,N}(1).$$ -/
theorem expected_classicalPressure_le_half_sq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → ∀ N : ℕ, SpinConfig N → Ω → ℝ} {c : ℕ → ℕ → ℝ → ℝ}
    (hU : IsPSpinProcess P U c) {p N : ℕ} (hp : 2 ≤ p) (hN : 1 ≤ N)
    {β : ℝ} (hβ : 0 ≤ β) :
    ∫ ω, classicalPressure N (U p N · ω) β ∂P ≤ (1 / 2 : ℝ) * β ^ 2 * c p N 1 := by
  have _ := hβ
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hN)
  have h2N_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  let Z : Ω → ℝ := fun ω ↦ classicalPartition N (U p N · ω) β
  have hvar_σ : ∀ σ : SpinConfig N, ∫ ω, (U p N σ ω) ^ 2 ∂P = (N : ℝ) * c p N 1 := fun σ ↦ by
    have hcov := hU.cov_eq p hp N hN σ σ
    simp_rw [← sq] at hcov
    rwa [ProbabilityTheory.PSpin.overlap_self (Nat.zero_lt_of_lt hN) σ] at hcov
  have hexp_int_σ : ∀ σ : SpinConfig N, Integrable (fun ω ↦ Real.exp (-β * U p N σ ω)) P :=
    fun σ ↦ integrable_exp_mul_gaussian ((hU.isGaussianProcess p hp N hN).hasGaussianLaw_eval σ)
      (hU.mean_zero p hp N hN σ) (-β)
  have hZ_int : Integrable Z P := by
    simpa only [Z, classicalPartition_def] using
      (integrable_sum_of_mem Finset.univ fun σ _ ↦ hexp_int_σ σ).const_mul (((2 : ℝ) ^ N)⁻¹)
  have hZ_mean : ∫ ω, Z ω ∂P = Real.exp ((1 / 2 : ℝ) * β ^ 2 * (N : ℝ) * c p N 1) := by
    dsimp only [Z]; simp_rw [classicalPartition_def]
    rw [integral_const_mul, integral_sum_of_mem Finset.univ fun σ _ ↦ hexp_int_σ σ]
    have hterm : ∀ σ : SpinConfig N,
        ∫ ω, Real.exp (-β * U p N σ ω) ∂P =
          Real.exp ((1 / 2 : ℝ) * β ^ 2 * (N : ℝ) * c p N 1) := fun σ ↦ by
      rw [exp_mul_gaussian_mgf ((hU.isGaussianProcess p hp N hN).hasGaussianLaw_eval σ)
        (hU.mean_zero p hp N hN σ) (hvar_σ σ) (-β)]
      congr 1; ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact inv_mul_cancel_left₀ h2N_pos.ne' _
  set m : ℝ := ∫ ω, Z ω ∂P
  have hm_pos : 0 < m := by rw [hZ_mean]; exact Real.exp_pos _
  have hlogZ_int : Integrable (fun ω ↦ Real.log (Z ω)) P := by
    have heq : (fun ω ↦ Real.log (Z ω)) =
        fun ω ↦ (N : ℝ) * classicalPressure N (U p N · ω) β := by
      ext ω; rw [classicalPressure_def, ← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul]
    rw [heq]; exact (integrable_classicalPressure (hU.isGaussianProcess p hp N hN) β).const_mul _
  have hjensen_pt : ∀ ω, Real.log (Z ω) - Real.log m ≤ Z ω / m - 1 := fun ω ↦ by
    rw [← Real.log_div (classicalPartition_pos N (U p N · ω) β).ne' hm_pos.ne']
    exact Real.log_le_sub_one_of_pos (div_pos (classicalPartition_pos N (U p N · ω) β) hm_pos)
  have hmono := integral_mono (hlogZ_int.sub (integrable_const _))
    ((hZ_int.div_const m).sub (integrable_const 1)) hjensen_pt
  dsimp only [Pi.sub_apply] at hmono
  rw [integral_sub hlogZ_int (integrable_const _), integral_sub (hZ_int.div_const m)
    (integrable_const 1), integral_div, integral_const, integral_const, probReal_univ,
    one_smul, one_smul, div_self hm_pos.ne', sub_self] at hmono
  have hlogZ_le : ∫ ω, Real.log (Z ω) ∂P ≤ Real.log m := by linarith
  rw [hZ_mean, Real.log_exp] at hlogZ_le
  simp_rw [classicalPressure_def]
  rw [integral_const_mul]
  calc (N : ℝ)⁻¹ * ∫ ω, Real.log (Z ω) ∂P
      ≤ (N : ℝ)⁻¹ * ((1 / 2 : ℝ) * β ^ 2 * (N : ℝ) * c p N 1) :=
        mul_le_mul_of_nonneg_left hlogZ_le (inv_nonneg.mpr hN_pos.le)
    _ = (1 / 2 : ℝ) * β ^ 2 * c p N 1 := by field_simp [hN_pos.ne']

/-- **Temperature-increment upper bound** on the classical finite-volume pressure: for $N \ge 1$
and $0 \le \beta_1 \le \beta_2$,
$$\Phi_{p,N}(\beta_2, 0) - \Phi_{p,N}(\beta_1, 0) \le
  (\beta_2 - \beta_1) \frac{1}{N} \max_{\sigma \in \mathcal{Q}_N} (-U(\sigma)).$$ -/
theorem classicalPressure_sub_le_max_neg_energy {N : ℕ} (hN : 1 ≤ N)
    {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂) (U : SpinConfig N → ℝ) :
    classicalPressure N U β₂ - classicalPressure N U β₁ ≤
      (β₂ - β₁) * ((N : ℝ)⁻¹ * (Finset.univ.sup' Finset.univ_nonempty fun σ ↦ -U σ)) := by
  have _ := hβ₁
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hN)
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun σ ↦ -U σ
  have hterm : ∀ σ : SpinConfig N,
      Real.exp (-β₂ * U σ) ≤ Real.exp (-β₁ * U σ) * Real.exp ((β₂ - β₁) * M) := fun σ ↦ by
    have hM : -U σ ≤ M := Finset.le_sup' (fun τ ↦ -U τ) (Finset.mem_univ σ)
    have hexp_eq : Real.exp (-β₂ * U σ) =
        Real.exp (-β₁ * U σ) * Real.exp ((β₂ - β₁) * (-U σ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_eq]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hM (sub_nonneg.mpr hβ)))
      (Real.exp_pos _).le
  have hpart_le : classicalPartition N U β₂ ≤
      classicalPartition N U β₁ * Real.exp ((β₂ - β₁) * M) := by
    rw [classicalPartition_def, classicalPartition_def]
    calc ((2 : ℝ) ^ N)⁻¹ * ∑ σ : SpinConfig N, Real.exp (-β₂ * U σ)
        ≤ ((2 : ℝ) ^ N)⁻¹ * ∑ σ : SpinConfig N,
            (Real.exp (-β₁ * U σ) * Real.exp ((β₂ - β₁) * M)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ hterm σ) (by positivity)
      _ = (((2 : ℝ) ^ N)⁻¹ * ∑ σ : SpinConfig N, Real.exp (-β₁ * U σ)) *
            Real.exp ((β₂ - β₁) * M) := by rw [← Finset.sum_mul]; ring
  have hlog := Real.log_le_log (classicalPartition_pos N U β₂) hpart_le
  rw [Real.log_mul (classicalPartition_pos N U β₁).ne' (Real.exp_pos _).ne',
    Real.log_exp] at hlog
  rw [classicalPressure_def, classicalPressure_def, ← mul_sub]
  calc (N : ℝ)⁻¹ * (Real.log (classicalPartition N U β₂) - Real.log (classicalPartition N U β₁))
      ≤ (N : ℝ)⁻¹ * ((β₂ - β₁) * M) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hN_pos.le)
    _ = (β₂ - β₁) * ((N : ℝ)⁻¹ * M) := by ring

/-- **Finite-volume REM upper bound** on the classical quenched pressure: for $p \ge 2$,
$N \ge 1$, and $\beta \ge 0$,
$$\mathbb{E}[\Phi_{p,N}(\beta, 0)] \le \Phi_\infty(\beta, 0).$$ -/
theorem expected_classicalPressure_le_remPressure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → ∀ N : ℕ, SpinConfig N → Ω → ℝ} {c : ℕ → ℕ → ℝ → ℝ}
    (hU : IsPSpinProcess P U c) {p N : ℕ} (hp : 2 ≤ p) (hN : 1 ≤ N)
    {β : ℝ} (hβ : 0 ≤ β) :
    ∫ ω, classicalPressure N (U p N · ω) β ∂P ≤ remPressure β := by
  have hc1_le : c p N 1 ≤ 1 := (hU.mapsTo_Icc p hp N hN ⟨by norm_num, le_rfl⟩).2
  by_cases hβc : β ≤ betaCrit
  · rw [remPressure_of_le hβc]
    have h1 := expected_classicalPressure_le_half_sq hU hp hN hβ
    nlinarith [sq_nonneg β]
  · push Not at hβc
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hN)
    let M : Ω → ℝ := fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun σ ↦ -U p N σ ω
    have hpt : ∀ ω, classicalPressure N (U p N · ω) β ≤
        classicalPressure N (U p N · ω) betaCrit + (β - betaCrit) * ((N : ℝ)⁻¹ * M ω) := fun ω ↦ by
      have hsub := classicalPressure_sub_le_max_neg_energy hN betaCrit_pos.le hβc.le (U p N · ω)
      linarith
    have hcard : 2 ≤ Fintype.card (SpinConfig N) := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      exact (pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by norm_num) hN)
    have hvar_neg : ∀ σ : SpinConfig N, ∫ ω, (-U p N σ ω) ^ 2 ∂P ≤ (N : ℝ) := fun σ ↦ by
      have hcov := hU.cov_eq p hp N hN σ σ
      simp_rw [← sq] at hcov
      rw [ProbabilityTheory.PSpin.overlap_self (Nat.zero_lt_of_lt hN) σ] at hcov
      have hsq : ∫ ω, (-U p N σ ω) ^ 2 ∂P = (N : ℝ) * c p N 1 := by simpa using hcov
      rw [hsq]; nlinarith
    have hM_sup := integral_sup'_gaussian_le hcard
      (fun σ ↦ ((hU.isGaussianProcess p hp N hN).hasGaussianLaw_eval σ).fun_neg)
      (fun σ ↦ by rw [integral_neg, hU.mean_zero p hp N hN σ, neg_zero])
      hN_pos.le hvar_neg
    have hsqrt_eq : Real.sqrt (2 * Real.log (Fintype.card (SpinConfig N) : ℝ) * (N : ℝ)) =
        (N : ℝ) * betaCrit := by
      have hcard_eq : (Fintype.card (SpinConfig N) : ℝ) = (2 : ℝ) ^ N := by
        simp [Fintype.card_bool, Fintype.card_fin]
      rw [hcard_eq, Real.log_pow]
      have hrad : 2 * ((N : ℝ) * Real.log 2) * (N : ℝ) = ((N : ℝ) * betaCrit) ^ 2 := by
        calc 2 * ((N : ℝ) * Real.log 2) * (N : ℝ) = (N : ℝ) ^ 2 * (2 * Real.log 2) := by ring
          _ = (N : ℝ) ^ 2 * betaCrit ^ 2 := by rw [betaCrit_sq]
          _ = ((N : ℝ) * betaCrit) ^ 2 := by ring
      rw [hrad, Real.sqrt_sq (mul_nonneg hN_pos.le betaCrit_pos.le)]
    rw [hsqrt_eq] at hM_sup
    have hM_meas : AEMeasurable M P :=
      aemeasurable_sup'_of_mem Finset.univ Finset.univ_nonempty fun σ _ ↦
        ((hU.isGaussianProcess p hp N hN).hasGaussianLaw_eval σ).fun_neg.aemeasurable
    have hM_dom : Integrable (fun ω ↦ ∑ σ : SpinConfig N, |U p N σ ω|) P :=
      integrable_sum_of_mem Finset.univ fun σ _ ↦
        ((hU.isGaussianProcess p hp N hN).hasGaussianLaw_eval σ).integrable.norm
    have hM_int : Integrable M P := by
      refine hM_dom.mono' hM_meas.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_le]
      refine ⟨?_, Finset.sup'_le _ _ fun σ _ ↦ (neg_le_abs _).trans
        (Finset.single_le_sum (f := fun τ : SpinConfig N ↦ |U p N τ ω|)
          (fun τ _ ↦ abs_nonneg _) (Finset.mem_univ σ))⟩
      obtain ⟨σ₀, _, hσ₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun σ ↦ -U p N σ ω)
      have h2 : |U p N σ₀ ω| ≤ ∑ σ : SpinConfig N, |U p N σ ω| :=
        Finset.single_le_sum (f := fun σ : SpinConfig N ↦ |U p N σ ω|)
          (fun σ _ ↦ abs_nonneg _) (Finset.mem_univ σ₀)
      calc -∑ σ : SpinConfig N, |U p N σ ω|
          ≤ -|U p N σ₀ ω| := neg_le_neg h2
        _ ≤ -U p N σ₀ ω := neg_le_neg (le_abs_self _)
        _ = M ω := hσ₀.symm
    have hint_cl := integrable_classicalPressure (hU.isGaussianProcess p hp N hN) betaCrit
    have hmono := integral_mono (integrable_classicalPressure (hU.isGaussianProcess p hp N hN) β)
      (hint_cl.add ((hM_int.const_mul _).const_mul _)) hpt
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add hint_cl ((hM_int.const_mul _).const_mul _), integral_const_mul,
      integral_const_mul] at hmono
    have hbc_le : ∫ ω, classicalPressure N (U p N · ω) betaCrit ∂P ≤
        (1 / 2 : ℝ) * betaCrit ^ 2 := by
      have h1 := expected_classicalPressure_le_half_sq hU hp hN betaCrit_pos.le
      nlinarith [sq_nonneg betaCrit]
    have hM_scaled : (β - betaCrit) * ((N : ℝ)⁻¹ * ∫ ω, M ω ∂P) ≤
        (β - betaCrit) * betaCrit := by
      have h1 : (N : ℝ)⁻¹ * ∫ ω, M ω ∂P ≤ betaCrit :=
        (mul_le_mul_of_nonneg_left hM_sup (inv_nonneg.mpr hN_pos.le)).trans_eq
          (inv_mul_cancel_left₀ hN_pos.ne' _)
      exact mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hβc.le)
    rw [remPressure_of_gt hβc]; linarith

private lemma integral_classicalPressure_bdd_below
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : ℕ → ∀ N : ℕ, SpinConfig N → Ω → ℝ} {c : ℕ → ℕ → ℝ → ℝ}
    (hU : IsPSpinProcess P U c) {p : ℕ} (hp : 2 ≤ p) (β : ℝ) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun N ↦ ∫ ω, classicalPressure N (U p N · ω) β ∂P) :=
  ⟨0, Filter.eventually_atTop.mpr ⟨1, fun _ hN ↦
    zero_le_integral_classicalPressure hN (hU.isGaussianProcess p hp _ hN)
      (hU.mean_zero p hp _ hN) β⟩⟩

private lemma integral_classicalPressure_bdd_above
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → ∀ N : ℕ, SpinConfig N → Ω → ℝ} {c : ℕ → ℕ → ℝ → ℝ}
    (hU : IsPSpinProcess P U c) {p : ℕ} (hp : 2 ≤ p) {β : ℝ} (hβ : 0 ≤ β) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun N ↦ ∫ ω, classicalPressure N (U p N · ω) β ∂P) :=
  ⟨remPressure β, Filter.eventually_atTop.mpr ⟨1, fun _ hN ↦
    expected_classicalPressure_le_remPressure hU hp hN hβ⟩⟩

/-- **Thermodynamic $\limsup$ upper bound** on the classical quenched pressure: for $p \ge 2$
and $\beta \ge 0$,
$$\limsup_{N \to \infty} \mathbb{E}[\Phi_{p,N}(\beta, 0)] \le \Phi_\infty(\beta, 0).$$ -/
theorem classicalPressure_limsup_le_remPressure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → ∀ N : ℕ, SpinConfig N → Ω → ℝ} {c : ℕ → ℕ → ℝ → ℝ}
    (hU : IsPSpinProcess P U c) {p : ℕ} (hp : 2 ≤ p) {β : ℝ} (hβ : 0 ≤ β) :
    Filter.limsup (fun N ↦ ∫ ω, classicalPressure N (U p N · ω) β ∂P) Filter.atTop ≤
      remPressure β :=
  Filter.limsup_le_of_le (integral_classicalPressure_bdd_below hU hp β).isCoboundedUnder_le
    (Filter.eventually_atTop.mpr ⟨1, fun _ hN ↦
      expected_classicalPressure_le_remPressure hU hp hN hβ⟩)

private lemma liminf_classicalPressure_bdd_below
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → ∀ N : ℕ, SpinConfig N → Ω → ℝ} {c : ℕ → ℕ → ℝ → ℝ}
    (hU : IsPSpinProcess P U c) {β : ℝ} (hβ : 0 ≤ β) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun p ↦ Filter.liminf (fun N ↦ ∫ ω, classicalPressure N (U p N · ω) β ∂P) Filter.atTop) :=
  ⟨0, Filter.eventually_atTop.mpr ⟨2, fun p hp ↦
    Filter.le_liminf_of_le (integral_classicalPressure_bdd_above hU hp hβ).isCoboundedUnder_ge
      (Filter.eventually_atTop.mpr ⟨1, fun _ hN ↦
        zero_le_integral_classicalPressure hN (hU.isGaussianProcess p hp _ hN)
          (hU.mean_zero p hp _ hN) β⟩)⟩⟩

private lemma liminf_classicalPressure_bdd_above
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → ∀ N : ℕ, SpinConfig N → Ω → ℝ} {c : ℕ → ℕ → ℝ → ℝ}
    (hU : IsPSpinProcess P U c) {β : ℝ} (hβ : 0 ≤ β) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun p ↦ Filter.liminf (fun N ↦ ∫ ω, classicalPressure N (U p N · ω) β ∂P) Filter.atTop) :=
  ⟨remPressure β, Filter.eventually_atTop.mpr ⟨2, fun _ hp ↦
    (Filter.liminf_le_limsup (integral_classicalPressure_bdd_above hU hp hβ)
      (integral_classicalPressure_bdd_below hU hp β)).trans
      (classicalPressure_limsup_le_remPressure hU hp hβ)⟩⟩

/-! ### Section 2: Convexity and Truncated Second-Moment Lower Bound -/

/-- **Convexity of the classical finite-volume pressure** in inverse temperature $\beta \ge 0$,
via Hölder's inequality on $\mathcal{Q}_N$. -/
theorem convexOn_classicalPressure {N : ℕ} (hN : 1 ≤ N) (U : SpinConfig N → ℝ) :
    ConvexOn ℝ (Set.Ici 0) (classicalPressure N U) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hN)
  have h2N_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  refine ⟨convex_Ici 0, fun β₁ hβ₁ β₂ hβ₂ a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simp
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1; simp
    · let p : ℝ := a⁻¹
      let q : ℝ := b⁻¹
      have hpq : p.HolderConjugate q := by
        rw [Real.holderConjugate_iff]
        exact ⟨(one_lt_inv₀ ha_pos).mpr (by linarith), by simp [p, q, hab]⟩
      let f : SpinConfig N → ℝ := fun σ ↦ Real.exp (-a * β₁ * U σ)
      let g : SpinConfig N → ℝ := fun σ ↦ Real.exp (-b * β₂ * U σ)
      have hholder := Real.inner_le_Lp_mul_Lq (Finset.univ : Finset (SpinConfig N)) f g hpq
      have hfg : ∑ σ : SpinConfig N, f σ * g σ =
          ∑ σ : SpinConfig N, Real.exp (-(a * β₁ + b * β₂) * U σ) :=
        Finset.sum_congr rfl fun σ _ ↦ by dsimp [f, g]; rw [← Real.exp_add]; congr 1; ring
      have hfp : (∑ σ : SpinConfig N, |f σ| ^ p) ^ (1 / p) =
          (∑ σ : SpinConfig N, Real.exp (-β₁ * U σ)) ^ a := by
        rw [show 1 / p = a by simp [p]]
        congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_
        dsimp only [f]; rw [abs_of_pos (Real.exp_pos _), ← Real.exp_mul]; congr 1
        calc -a * β₁ * U σ * p = -(a * p) * β₁ * U σ := by ring
          _ = -β₁ * U σ := by rw [show a * p = 1 from mul_inv_cancel₀ ha_pos.ne', neg_one_mul]
      have hgq : (∑ σ : SpinConfig N, |g σ| ^ q) ^ (1 / q) =
          (∑ σ : SpinConfig N, Real.exp (-β₂ * U σ)) ^ b := by
        rw [show 1 / q = b by simp [q]]
        congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_
        dsimp only [g]; rw [abs_of_pos (Real.exp_pos _), ← Real.exp_mul]; congr 1
        calc -b * β₂ * U σ * q = -(b * q) * β₂ * U σ := by ring
          _ = -β₂ * U σ := by rw [show b * q = 1 from mul_inv_cancel₀ hb_pos.ne', neg_one_mul]
      rw [hfg, hfp, hgq] at hholder
      have hpart_le : classicalPartition N U (a * β₁ + b * β₂) ≤
          (classicalPartition N U β₁) ^ a * (classicalPartition N U β₂) ^ b := by
        rw [classicalPartition_def, classicalPartition_def, classicalPartition_def,
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity)]
        have h2pow : (((2 : ℝ) ^ N)⁻¹) ^ a * (((2 : ℝ) ^ N)⁻¹) ^ b = ((2 : ℝ) ^ N)⁻¹ := by
          rw [← Real.rpow_add (inv_pos.mpr h2N_pos), hab, Real.rpow_one]
        calc ((2 : ℝ) ^ N)⁻¹ * ∑ σ : SpinConfig N, Real.exp (-(a * β₁ + b * β₂) * U σ)
            ≤ ((2 : ℝ) ^ N)⁻¹ * ((∑ σ : SpinConfig N, Real.exp (-β₁ * U σ)) ^ a *
                (∑ σ : SpinConfig N, Real.exp (-β₂ * U σ)) ^ b) :=
              mul_le_mul_of_nonneg_left hholder (by positivity)
          _ = (((2 : ℝ) ^ N)⁻¹ ^ a * (∑ σ : SpinConfig N, Real.exp (-β₁ * U σ)) ^ a) *
                ((((2 : ℝ) ^ N)⁻¹) ^ b * (∑ σ : SpinConfig N, Real.exp (-β₂ * U σ)) ^ b) := by
              rw [← mul_assoc, ← mul_assoc, mul_right_comm _ _ (((2 : ℝ) ^ N)⁻¹ ^ b), h2pow]
      have hlog := Real.log_le_log (classicalPartition_pos N U (a * β₁ + b * β₂)) hpart_le
      rw [Real.log_mul (Real.rpow_pos_of_pos (classicalPartition_pos N U β₁) _).ne'
          (Real.rpow_pos_of_pos (classicalPartition_pos N U β₂) _).ne',
        Real.log_rpow (classicalPartition_pos N U β₁),
        Real.log_rpow (classicalPartition_pos N U β₂)] at hlog
      rw [classicalPressure_def, classicalPressure_def, classicalPressure_def, smul_eq_mul,
        smul_eq_mul]
      calc (N : ℝ)⁻¹ * Real.log (classicalPartition N U (a * β₁ + b * β₂))
          ≤ (N : ℝ)⁻¹ * (a * Real.log (classicalPartition N U β₁) +
              b * Real.log (classicalPartition N U β₂)) :=
            mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hN_pos.le)
        _ = a * ((N : ℝ)⁻¹ * Real.log (classicalPartition N U β₁)) +
              b * ((N : ℝ)⁻¹ * Real.log (classicalPartition N U β₂)) := by ring

/-! #### Private Helpers for the Truncated Second-Moment Method -/

private lemma card_hammingDist_eq (N : ℕ) (σ₀ : SpinConfig N) (j : ℕ) :
    (Finset.univ.filter fun τ : SpinConfig N ↦ hammingDist σ₀ τ = j).card = N.choose j := by
  classical
  have hchoose : N.choose j = ((Finset.univ : Finset (Fin N)).powersetCard j).card := by
    rw [Finset.card_powersetCard, Finset.card_fin]
  rw [hchoose]
  refine Finset.card_bij (fun τ _ ↦ Finset.univ.filter fun i : Fin N ↦ σ₀ i ≠ τ i) ?_ ?_ ?_
  · intro τ hτ
    exact Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by simpa [hammingDist] using (Finset.mem_filter.mp hτ).2⟩
  · intro τ₁ _ τ₂ _ heq
    ext i
    have hi : σ₀ i ≠ τ₁ i ↔ σ₀ i ≠ τ₂ i := by simpa using Finset.ext_iff.mp heq i
    cases h0 : σ₀ i <;> cases h1 : τ₁ i <;> cases h2 : τ₂ i <;> simp_all
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    refine ⟨fun i ↦ if i ∈ S then !σ₀ i else σ₀ i, ?_, ?_⟩
    · have hfilt : (Finset.univ.filter fun i : Fin N ↦
          σ₀ i ≠ if i ∈ S then !σ₀ i else σ₀ i) = S := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi : i ∈ S <;> cases σ₀ i <;> simp [hi]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hammingDist, hfilt, hS.2]⟩
    · ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i ∈ S <;> cases σ₀ i <;> simp [hi]

private lemma card_hammingBall_le_exp_binaryEntropy {N : ℕ} (hN : 1 ≤ N)
    (σ₀ : SpinConfig N) {α : ℝ} (hα0 : 0 ≤ α) (hα12 : α ≤ 1 / 2) :
    ((Finset.univ.filter fun τ : SpinConfig N ↦
        (hammingDist σ₀ τ : ℝ) ≤ α * (N : ℝ)).card : ℝ) ≤
      ((N + 1 : ℕ) : ℝ) * Real.exp ((N : ℝ) * binaryEntropy α) := by
  classical
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hN)
  let k : ℕ := Nat.floor (α * (N : ℝ))
  have hk_le_real : (k : ℝ) ≤ α * (N : ℝ) := Nat.floor_le (mul_nonneg hα0 hN_pos.le)
  have hk_div_le : (k : ℝ) / (N : ℝ) ≤ α := (div_le_iff₀ hN_pos).mpr hk_le_real
  have hk_le_N : k ≤ N := Nat.cast_le.mp (hk_le_real.trans (by nlinarith))
  have hsub : (Finset.univ.filter fun τ : SpinConfig N ↦
      (hammingDist σ₀ τ : ℝ) ≤ α * (N : ℝ)) ⊆
      (Finset.range (k + 1)).biUnion
        (fun j ↦ Finset.univ.filter fun τ : SpinConfig N ↦ hammingDist σ₀ τ = j) := fun τ hτ ↦
    Finset.mem_biUnion.mpr ⟨hammingDist σ₀ τ,
      Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor (Finset.mem_filter.mp hτ).2)),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hcard_le : ((Finset.univ.filter fun τ : SpinConfig N ↦
      (hammingDist σ₀ τ : ℝ) ≤ α * (N : ℝ)).card : ℝ) ≤
      ∑ j ∈ Finset.range (k + 1), (N.choose j : ℝ) := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_biUnion] at h1
    · exact_mod_cast h1.trans_eq (Finset.sum_congr rfl fun j _ ↦ card_hammingDist_eq N σ₀ j)
    · intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro τ hτ1 hτ2
      exact hij ((Finset.mem_filter.mp hτ1).2.symm.trans (Finset.mem_filter.mp hτ2).2)
  have hterm : ∀ j ∈ Finset.range (k + 1),
      (N.choose j : ℝ) ≤ Real.exp ((N : ℝ) * binaryEntropy α) := fun j hj ↦ by
    have hj_le_k : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hj_div : (j : ℝ) / (N : ℝ) ≤ α :=
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hj_le_k) hN_pos.le).trans hk_div_le
    exact (choose_le_exp_binaryEntropy hN (hj_le_k.trans hk_le_N)).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (binaryEntropy_mono_on ⟨by positivity, hj_div.trans hα12⟩ ⟨hα0, hα12⟩ hj_div) hN_pos.le))
  calc ((Finset.univ.filter fun τ : SpinConfig N ↦
          (hammingDist σ₀ τ : ℝ) ≤ α * (N : ℝ)).card : ℝ)
      ≤ ∑ j ∈ Finset.range (k + 1), (N.choose j : ℝ) := hcard_le
    _ ≤ ∑ _j ∈ Finset.range (k + 1), Real.exp ((N : ℝ) * binaryEntropy α) :=
        Finset.sum_le_sum hterm
    _ = ((k + 1 : ℕ) : ℝ) * Real.exp ((N : ℝ) * binaryEntropy α) := by simp [Finset.sum_const]
    _ ≤ ((N + 1 : ℕ) : ℝ) * Real.exp ((N : ℝ) * binaryEntropy α) := by gcongr

private lemma card_large_overlap_le {N : ℕ} (hN : 1 ≤ N) (σ : SpinConfig N)
    {α : ℝ} (hα0 : 0 ≤ α) (hα12 : α ≤ 1 / 2) :
    ((Finset.univ.filter fun τ : SpinConfig N ↦ 1 - 2 * α < |overlap N σ τ|).card : ℝ) ≤
      2 * ((N + 1 : ℕ) : ℝ) * Real.exp ((N : ℝ) * binaryEntropy α) := by
  classical
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hN)
  let negσ : SpinConfig N := fun i ↦ !σ i
  have hover_neg : ∀ τ : SpinConfig N, overlap N negσ τ = -overlap N σ τ := fun τ ↦ by
    simp only [overlap_def, negσ, spinVal_not, neg_mul, Finset.sum_neg_distrib, mul_neg]
  let B₁ := Finset.univ.filter fun τ : SpinConfig N ↦ (hammingDist σ τ : ℝ) ≤ α * (N : ℝ)
  let B₂ := Finset.univ.filter fun τ : SpinConfig N ↦ (hammingDist negσ τ : ℝ) ≤ α * (N : ℝ)
  have hsub : (Finset.univ.filter fun τ : SpinConfig N ↦ 1 - 2 * α < |overlap N σ τ|) ⊆
      B₁ ∪ B₂ := by
    intro τ hτ
    rw [Finset.mem_union]
    rcases lt_abs.mp (Finset.mem_filter.mp hτ).2 with hpos | hneg
    · left; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hid := one_sub_overlap_eq_two_div_hammingDist (Nat.zero_lt_of_lt hN) σ τ
      have hmul :=
        (div_lt_iff₀ hN_pos).mp (by linarith : 2 * (hammingDist σ τ : ℝ) / (N : ℝ) < 2 * α)
      linarith
    · right; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hid := one_sub_overlap_eq_two_div_hammingDist (Nat.zero_lt_of_lt hN) negσ τ
      rw [hover_neg] at hid
      have hmul :=
        (div_lt_iff₀ hN_pos).mp (by linarith : 2 * (hammingDist negσ τ : ℝ) / (N : ℝ) < 2 * α)
      linarith
  have hunion : ((Finset.univ.filter fun τ : SpinConfig N ↦ 1 - 2 * α < |overlap N σ τ|).card : ℝ) ≤
      (B₁.card : ℝ) + (B₂.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le B₁ B₂)
  linarith [card_hammingBall_le_exp_binaryEntropy hN σ hα0 hα12,
    card_hammingBall_le_exp_binaryEntropy hN negσ hα0 hα12]

private lemma exists_alpha_binaryEntropy_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ α : ℝ, 0 < α ∧ α < 1 / 2 ∧ binaryEntropy α < ε := by
  have hcont : Continuous binaryEntropy :=
    (Real.continuous_mul_log.add
      (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))).neg
  obtain ⟨d, hd_pos, hd⟩ := Metric.eventually_nhds_iff.mp
    ((Metric.tendsto_nhds.mp (hcont.continuousAt (x := 0))) ε hε)
  refine ⟨min (1 / 4) (d / 2), lt_min (by norm_num) (half_pos hd_pos),
    (min_le_left _ _).trans_lt (by norm_num), ?_⟩
  have hdist : dist (min (1 / 4 : ℝ) (d / 2)) 0 < d := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (by norm_num) (half_pos hd_pos))]
    exact (min_le_right _ _).trans_lt (half_lt_self hd_pos)
  have hval := hd hdist
  rw [binaryEntropy_zero, Real.dist_eq, sub_zero] at hval
  exact (le_abs_self _).trans_lt hval

private def truncTerm (N : ℕ) (U : SpinConfig N → ℝ) (β δ : ℝ) (σ : SpinConfig N) : ℝ :=
  Set.indicator {u : SpinConfig N → ℝ | -u σ ≤ (β + δ) * (N : ℝ)}
    (fun u ↦ Real.exp (-β * u σ)) U

private def truncatedPartition (N : ℕ) (U : SpinConfig N → ℝ) (β δ : ℝ) : ℝ :=
  ((2 : ℝ) ^ N)⁻¹ * ∑ σ : SpinConfig N, truncTerm N U β δ σ

private lemma truncatedPartition_nonneg (N : ℕ) (U : SpinConfig N → ℝ) (β δ : ℝ) :
    0 ≤ truncatedPartition N U β δ :=
  mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) U)

private lemma truncatedPartition_le_classicalPartition (N : ℕ) (U : SpinConfig N → ℝ) (β δ : ℝ) :
    truncatedPartition N U β δ ≤ classicalPartition N U β := by
  rw [classicalPartition_def]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun _ _ ↦ Set.indicator_apply_le' (fun _ ↦ le_rfl)
      (fun _ ↦ (Real.exp_pos _).le))
    (by positivity)

private lemma truncatedPartition_expectation_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : ℕ → ∀ N : ℕ, SpinConfig N → Ω → ℝ} {c : ℕ → ℕ → ℝ → ℝ}
    (hU : IsPSpinProcess P U c) {p N : ℕ} (hp : 2 ≤ p) (hN : 1 ≤ N)
    {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) :
    (1 - Real.exp (-(1 / 2 : ℝ) * δ ^ 2 * (N : ℝ))) *
      Real.exp ((1 / 2 : ℝ) * β ^ 2 * (N : ℝ) * c p N 1) ≤
      ∫ ω, truncatedPartition N (U p N · ω) β δ ∂P := by
  have hc1_le : c p N 1 ≤ 1 := (hU.mapsTo_Icc p hp N hN ⟨by norm_num, le_rfl⟩).2
  have hvar_σ : ∀ σ : SpinConfig N, ∫ ω, (U p N σ ω) ^ 2 ∂P = (N : ℝ) * c p N 1 := fun σ ↦ by
    have hcov := hU.cov_eq p hp N hN σ σ
    simp_rw [← sq] at hcov
    rwa [ProbabilityTheory.PSpin.overlap_self (Nat.zero_lt_of_lt hN) σ] at hcov
  have hterm_ge : ∀ σ : SpinConfig N,
      (1 - Real.exp (-(1 / 2 : ℝ) * δ ^ 2 * (N : ℝ))) *
        Real.exp ((1 / 2 : ℝ) * β ^ 2 * (N : ℝ) * c p N 1) ≤
        ∫ ω, truncTerm N (U p N · ω) β δ σ ∂P := fun σ ↦ by
    have hgauss := (hU.isGaussianProcess p hp N hN).hasGaussianLaw_eval σ
    have hmean := hU.mean_zero p hp N hN σ
    have hint1 := integrable_exp_mul_gaussian hgauss hmean (-β)
    have hint2 := integrable_exp_mul_gaussian hgauss hmean (-(β + δ))
    let E : Set Ω := {ω | -U p N σ ω ≤ (β + δ) * (N : ℝ)}
    have hE_null : NullMeasurableSet E P :=
      nullMeasurableSet_le hgauss.fun_neg.aemeasurable aemeasurable_const
    let E₀ : Set Ω := toMeasurable P E
    have hE₀_meas : MeasurableSet E₀ := measurableSet_toMeasurable P E
    have hE_ae : E =ᵐ[P] E₀ := hE_null.toMeasurable_ae_eq.symm
    have hsplit : ∀ ω, Real.exp (-β * U p N σ ω) =
        E₀.indicator (fun ω ↦ Real.exp (-β * U p N σ ω)) ω +
        E₀ᶜ.indicator (fun ω ↦ Real.exp (-β * U p N σ ω)) ω := fun ω ↦
      (congrFun (Set.indicator_self_add_compl E₀ (fun ω ↦ Real.exp (-β * U p N σ ω))) ω).symm
    have htail_pt : ∀ ω, Eᶜ.indicator (fun ω ↦ Real.exp (-β * U p N σ ω)) ω ≤
        Real.exp (-δ * (β + δ) * (N : ℝ)) * Real.exp (-(β + δ) * U p N σ ω) := fun ω ↦ by
      by_cases hω : ω ∈ Eᶜ
      · rw [Set.indicator_of_mem hω]
        have hgt : (β + δ) * (N : ℝ) < -U p N σ ω := by simpa [E] using hω
        calc Real.exp (-β * U p N σ ω)
            ≤ Real.exp (-δ * (β + δ) * (N : ℝ) + -(β + δ) * U p N σ ω) :=
              Real.exp_le_exp.mpr (by nlinarith)
          _ = Real.exp (-δ * (β + δ) * (N : ℝ)) * Real.exp (-(β + δ) * U p N σ ω) :=
              Real.exp_add _ _
      · rw [Set.indicator_of_notMem hω]; positivity
    have htail_ae : E₀ᶜ.indicator (fun ω ↦ Real.exp (-β * U p N σ ω)) ≤ᵐ[P]
        fun ω ↦ Real.exp (-δ * (β + δ) * (N : ℝ)) * Real.exp (-(β + δ) * U p N σ ω) := by
      filter_upwards [hE_ae.compl] with ω hω
      have heq : E₀ᶜ.indicator (fun ω ↦ Real.exp (-β * U p N σ ω)) ω =
          Eᶜ.indicator (fun ω ↦ Real.exp (-β * U p N σ ω)) ω := by
        by_cases h : ω ∈ Eᶜ
        · have h' : ω ∈ E₀ᶜ := hω.mp h
          rw [Set.indicator_of_mem h', Set.indicator_of_mem h]
        · have h' : ω ∉ E₀ᶜ := fun h0 ↦ h (hω.mpr h0)
          rw [Set.indicator_of_notMem h', Set.indicator_of_notMem h]
      rw [heq]; exact htail_pt ω
    have htail_int : ∫ ω, E₀ᶜ.indicator (fun ω ↦ Real.exp (-β * U p N σ ω)) ω ∂P ≤
        Real.exp (-(1 / 2 : ℝ) * δ ^ 2 * (N : ℝ)) *
          Real.exp ((1 / 2 : ℝ) * β ^ 2 * (N : ℝ) * c p N 1) := by
      have h1 := integral_mono_ae (hint1.indicator hE₀_meas.compl) (hint2.const_mul _) htail_ae
      rw [integral_const_mul,
        exp_mul_gaussian_mgf hgauss hmean (hvar_σ σ) (-(β + δ)), ← Real.exp_add] at h1
      rw [← Real.exp_add]
      refine h1.trans (Real.exp_le_exp.mpr ?_)
      have hdiff : (-δ * (β + δ) * (N : ℝ) + (1 / 2 : ℝ) * (-(β + δ)) ^ 2 * ((N : ℝ) * c p N 1)) -
          (-(1 / 2 : ℝ) * δ ^ 2 * (N : ℝ) + (1 / 2 : ℝ) * β ^ 2 * (N : ℝ) * c p N 1) =
          (N : ℝ) * δ * (β + δ / 2) * (c p N 1 - 1) := by ring
      have hnonpos : (N : ℝ) * δ * (β + δ / 2) * (c p N 1 - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hc1_le)
      linarith
    have hint_eq_split : ∫ ω, Real.exp (-β * U p N σ ω) ∂P =
        ∫ ω, (E₀.indicator (fun ω ↦ Real.exp (-β * U p N σ ω)) ω +
          E₀ᶜ.indicator (fun ω ↦ Real.exp (-β * U p N σ ω)) ω) ∂P :=
      integral_congr_ae (Filter.Eventually.of_forall hsplit)
    rw [integral_add (hint1.indicator hE₀_meas) (hint1.indicator hE₀_meas.compl),
      exp_mul_gaussian_mgf hgauss hmean (hvar_σ σ) (-β)] at hint_eq_split
    have hmgf_arg : (1 / 2 : ℝ) * (-β) ^ 2 * ((N : ℝ) * c p N 1) =
        (1 / 2 : ℝ) * β ^ 2 * (N : ℝ) * c p N 1 := by ring
    rw [hmgf_arg] at hint_eq_split
    have hind_eq : (fun ω ↦ truncTerm N (U p N · ω) β δ σ) =
        E.indicator (fun ω ↦ Real.exp (-β * U p N σ ω)) := by
      ext ω; simp [truncTerm, E, Set.indicator]
    rw [hind_eq, integral_congr_ae
      (indicator_ae_eq_toMeasurable hE_null (fun ω ↦ Real.exp (-β * U p N σ ω)))]
    linarith
  have hint_ind : ∀ σ : SpinConfig N, Integrable (fun ω ↦ truncTerm N (U p N · ω) β δ σ) P :=
    fun σ ↦ by
      have hgauss := (hU.isGaussianProcess p hp N hN).hasGaussianLaw_eval σ
      exact integrable_indicator_of_nullMeasurable
        (nullMeasurableSet_le hgauss.fun_neg.aemeasurable aemeasurable_const)
        (integrable_exp_mul_gaussian hgauss (hU.mean_zero p hp N hN σ) (-β))
  dsimp only [truncatedPartition]
  rw [integral_const_mul, integral_sum_of_mem Finset.univ fun σ _ ↦ hint_ind σ]
  calc (1 - Real.exp (-(1 / 2 : ℝ) * δ ^ 2 * (N : ℝ))) *
          Real.exp ((1 / 2 : ℝ) * β ^ 2 * (N : ℝ) * c p N 1)
      = ((2 : ℝ) ^ N)⁻¹ * ∑ _σ : SpinConfig N,
          ((1 - Real.exp (-(1 / 2 : ℝ) * δ ^ 2 * (N : ℝ))) *
            Real.exp ((1 / 2 : ℝ) * β ^ 2 * (N : ℝ) * c p N 1)) := by
        simp [Finset.sum_const]
    _ ≤ ((2 : ℝ) ^ N)⁻¹ * ∑ σ : SpinConfig N, ∫ ω, truncTerm N (U p N · ω) β δ σ ∂P :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ hterm_ge σ) (by positivity)

private lemma truncatedPartition_sq_expectation_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : ℕ → ∀ N : ℕ, SpinConfig N → Ω → ℝ} {c : ℕ → ℕ → ℝ → ℝ}
    (hU : IsPSpinProcess P U c) {p N : ℕ} (hp : 2 ≤ p) (hN : 1 ≤ N)
    {β δ α η : ℝ} (hβ : 0 < β) (_hδ0 : 0 < δ) (hδβ : δ < β)
    (hα0 : 0 < α) (hα12 : α < 1 / 2)
    (hc_unif : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |c p N x - x ^ p| ≤ η) :
    ∫ ω, (truncatedPartition N (U p N · ω) β δ) ^ 2 ∂P ≤
      Real.exp (β ^ 2 * (N : ℝ) * (c p N 1 + (1 - 2 * α) ^ p + η)) +
        2 * ((N + 1 : ℕ) : ℝ) *
          Real.exp ((N : ℝ) * ((3 / 2 : ℝ) * β ^ 2 + β * δ - (1 / 2 : ℝ) * δ ^ 2 -
            (Real.log 2 - binaryEntropy α))) := by
  classical
  have h2N_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hc1_le : c p N 1 ≤ 1 := (hU.mapsTo_Icc p hp N hN ⟨by norm_num, le_rfl⟩).2
  let I : SpinConfig N → Ω → ℝ := fun σ ω ↦ truncTerm N (U p N · ω) β δ σ
  have hI_nonneg : ∀ σ ω, 0 ≤ I σ ω := fun σ ω ↦
    Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _
  have hI_le_exp : ∀ σ ω, I σ ω ≤ Real.exp (-β * U p N σ ω) := fun σ ω ↦
    Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ (Real.exp_pos _).le)
  have hI_meas : ∀ σ, AEMeasurable (I σ) P := fun σ ↦ by
    have hgauss := (hU.isGaussianProcess p hp N hN).hasGaussianLaw_eval σ
    exact (integrable_indicator_of_nullMeasurable
      (nullMeasurableSet_le hgauss.fun_neg.aemeasurable aemeasurable_const)
      (integrable_exp_mul_gaussian hgauss (hU.mean_zero p hp N hN σ) (-β))).aemeasurable
  have hmean_sum : ∀ σ τ : SpinConfig N, ∫ ω, (U p N σ ω + U p N τ ω) ∂P = 0 := fun σ τ ↦ by
    rw [integral_add ((hU.isGaussianProcess p hp N hN).hasGaussianLaw_eval σ).integrable
      ((hU.isGaussianProcess p hp N hN).hasGaussianLaw_eval τ).integrable,
      hU.mean_zero p hp N hN σ, hU.mean_zero p hp N hN τ, add_zero]
  have hpair_int : ∀ σ τ : SpinConfig N, Integrable (fun ω ↦ I σ ω * I τ ω) P := fun σ τ ↦ by
    have hint_exp := integrable_exp_mul_gaussian
      (hasGaussianLaw_pair_add (hU.isGaussianProcess p hp N hN) σ τ) (hmean_sum σ τ) (-β)
    refine hint_exp.mono' ((hI_meas σ).mul (hI_meas τ)).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hI_nonneg σ ω) (hI_nonneg τ ω))]
    calc I σ ω * I τ ω ≤ Real.exp (-β * U p N σ ω) * Real.exp (-β * U p N τ ω) :=
          mul_le_mul (hI_le_exp σ ω) (hI_le_exp τ ω) (hI_nonneg τ ω) (Real.exp_pos _).le
      _ = Real.exp (-β * (U p N σ ω + U p N τ ω)) := by rw [← Real.exp_add]; congr 1; ring
  have hvar_pair : ∀ σ τ : SpinConfig N,
      ∫ ω, (U p N σ ω + U p N τ ω) ^ 2 ∂P =
        2 * (N : ℝ) * c p N 1 + 2 * (N : ℝ) * c p N (overlap N σ τ) := fun σ τ ↦ by
    have hmem2 : ∀ ρ : SpinConfig N, MemLp (U p N ρ) 2 P := fun ρ ↦
      ((hU.isGaussianProcess p hp N hN).hasGaussianLaw_eval ρ).memLp_two
    have hsq_eq : (fun ω ↦ (U p N σ ω + U p N τ ω) ^ 2) =
        fun ω ↦ (U p N σ ω * U p N σ ω + 2 * (U p N σ ω * U p N τ ω)) +
          U p N τ ω * U p N τ ω := by ext ω; ring
    rw [hsq_eq,
      integral_add (f := fun ω ↦ U p N σ ω * U p N σ ω + 2 * (U p N σ ω * U p N τ ω))
        (g := fun ω ↦ U p N τ ω * U p N τ ω)
        (((hmem2 σ).integrable_mul (hmem2 σ)).add
          (((hmem2 σ).integrable_mul (hmem2 τ)).const_mul 2))
        ((hmem2 τ).integrable_mul (hmem2 τ)),
      integral_add (f := fun ω ↦ U p N σ ω * U p N σ ω)
        (g := fun ω ↦ 2 * (U p N σ ω * U p N τ ω))
        ((hmem2 σ).integrable_mul (hmem2 σ))
        (((hmem2 σ).integrable_mul (hmem2 τ)).const_mul 2),
      integral_const_mul,
      hU.cov_eq p hp N hN σ σ, hU.cov_eq p hp N hN σ τ, hU.cov_eq p hp N hN τ τ,
      ProbabilityTheory.PSpin.overlap_self (Nat.zero_lt_of_lt hN) σ,
      ProbabilityTheory.PSpin.overlap_self (Nat.zero_lt_of_lt hN) τ]
    ring
  let A : ℝ := Real.exp (β ^ 2 * (N : ℝ) * (c p N 1 + (1 - 2 * α) ^ p + η))
  let B : ℝ := Real.exp ((N : ℝ) * ((3 / 2 : ℝ) * β ^ 2 + β * δ - (1 / 2 : ℝ) * δ ^ 2))
  have hsmall_pair : ∀ σ τ : SpinConfig N, |overlap N σ τ| ≤ 1 - 2 * α →
      ∫ ω, I σ ω * I τ ω ∂P ≤ A := fun σ τ hover ↦ by
    have hgauss_sum := hasGaussianLaw_pair_add (hU.isGaussianProcess p hp N hN) σ τ
    have hmono := integral_mono (hpair_int σ τ)
      (integrable_exp_mul_gaussian hgauss_sum (hmean_sum σ τ) (-β)) fun ω ↦ by
        calc I σ ω * I τ ω ≤ Real.exp (-β * U p N σ ω) * Real.exp (-β * U p N τ ω) :=
              mul_le_mul (hI_le_exp σ ω) (hI_le_exp τ ω) (hI_nonneg τ ω) (Real.exp_pos _).le
          _ = Real.exp (-β * (U p N σ ω + U p N τ ω)) := by rw [← Real.exp_add]; congr 1; ring
    rw [exp_mul_gaussian_mgf hgauss_sum (hmean_sum σ τ) (hvar_pair σ τ) (-β)] at hmono
    refine hmono.trans (Real.exp_le_exp.mpr ?_)
    have hc_bound : c p N (overlap N σ τ) ≤ (1 - 2 * α) ^ p + η := by
      have habs := (abs_le.mp
        (hc_unif (overlap N σ τ) (overlap_mem_Icc (Nat.zero_lt_of_lt hN) σ τ))).2
      have hpow : (overlap N σ τ) ^ p ≤ (1 - 2 * α) ^ p :=
        (by rw [← abs_pow]; exact le_abs_self _ : (overlap N σ τ) ^ p ≤ |overlap N σ τ| ^ p).trans
          (pow_le_pow_left₀ (abs_nonneg _) hover p)
      linarith
    have harg : (1 / 2 : ℝ) * (-β) ^ 2 *
        (2 * (N : ℝ) * c p N 1 + 2 * (N : ℝ) * c p N (overlap N σ τ)) =
        β ^ 2 * (N : ℝ) * (c p N 1 + c p N (overlap N σ τ)) := by ring
    rw [harg]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hlarge_pair : ∀ σ τ : SpinConfig N, ∫ ω, I σ ω * I τ ω ∂P ≤ B := fun σ τ ↦ by
    let t : ℝ := (β + δ) / 2
    have hbt_pos : 0 < β - t := by dsimp [t]; linarith
    have hgauss_sum := hasGaussianLaw_pair_add (hU.isGaussianProcess p hp N hN) σ τ
    have hint_exp := integrable_exp_mul_gaussian hgauss_sum (hmean_sum σ τ) (-t)
    have hpt : ∀ ω, I σ ω * I τ ω ≤
        Real.exp ((β ^ 2 - δ ^ 2) * (N : ℝ)) * Real.exp (-t * (U p N σ ω + U p N τ ω)) := fun ω ↦ by
      dsimp only [I, truncTerm]
      by_cases hσ : -U p N σ ω ≤ (β + δ) * (N : ℝ)
      · by_cases hτ : -U p N τ ω ≤ (β + δ) * (N : ℝ)
        · rw [Set.indicator_of_mem hσ _, Set.indicator_of_mem hτ _, ← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hmul_le := mul_le_mul_of_nonneg_left
            (by linarith : -U p N σ ω + -U p N τ ω ≤ 2 * (β + δ) * (N : ℝ)) hbt_pos.le
          have hid : (β - t) * (2 * (β + δ) * (N : ℝ)) = (β ^ 2 - δ ^ 2) * (N : ℝ) := by
            dsimp [t]; ring
          linarith
        · rw [Set.indicator_of_notMem
            (show (fun x ↦ U p N x ω) ∉ {u : SpinConfig N → ℝ | -u τ ≤ (β + δ) * (N : ℝ)} by
              simpa using hτ) _, mul_zero]; positivity
      · rw [Set.indicator_of_notMem
          (show (fun x ↦ U p N x ω) ∉ {u : SpinConfig N → ℝ | -u σ ≤ (β + δ) * (N : ℝ)} by
            simpa using hσ) _, zero_mul]; positivity
    have hmono := integral_mono (hpair_int σ τ) (hint_exp.const_mul _) hpt
    rw [integral_const_mul, exp_mul_gaussian_mgf hgauss_sum (hmean_sum σ τ) (hvar_pair σ τ) (-t),
      ← Real.exp_add] at hmono
    refine hmono.trans (Real.exp_le_exp.mpr ?_)
    have hcr_le : c p N (overlap N σ τ) ≤ 1 :=
      (hU.mapsTo_Icc p hp N hN (overlap_mem_Icc (Nat.zero_lt_of_lt hN) σ τ)).2
    have hvar_le : 2 * (N : ℝ) * c p N 1 + 2 * (N : ℝ) * c p N (overlap N σ τ) ≤ 4 * (N : ℝ) := by
      nlinarith
    have hquad_le := mul_le_mul_of_nonneg_left hvar_le (by positivity : 0 ≤ (1 / 2 : ℝ) * (-t) ^ 2)
    have hfinal_id : (β ^ 2 - δ ^ 2) * (N : ℝ) + (1 / 2 : ℝ) * (-t) ^ 2 * (4 * (N : ℝ)) =
        (N : ℝ) * ((3 / 2 : ℝ) * β ^ 2 + β * δ - (1 / 2 : ℝ) * δ ^ 2) := by
      dsimp [t]; ring
    linarith
  have hsq_eq : (fun ω ↦ (truncatedPartition N (U p N · ω) β δ) ^ 2) =
      fun ω ↦ ((2 : ℝ) ^ N)⁻¹ * ((2 : ℝ) ^ N)⁻¹ *
        ∑ σ : SpinConfig N, ∑ τ : SpinConfig N, I σ ω * I τ ω := by
    ext ω; dsimp only [truncatedPartition, I]; rw [sq, mul_mul_mul_comm]; congr 1
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun σ _ ↦ Finset.mul_sum _ _ _
  rw [hsq_eq, integral_const_mul,
    integral_sum_of_mem Finset.univ fun σ _ ↦
      integrable_sum_of_mem Finset.univ fun τ _ ↦ hpair_int σ τ]
  simp_rw [integral_sum_of_mem Finset.univ fun τ _ ↦ hpair_int _ τ]
  let C : ℝ := 2 * ((N + 1 : ℕ) : ℝ) * Real.exp ((N : ℝ) * binaryEntropy α)
  have hrow_le : ∀ σ : SpinConfig N,
      (∑ τ : SpinConfig N, ∫ ω, I σ ω * I τ ω ∂P) ≤ (2 : ℝ) ^ N * A + C * B := fun σ ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (SpinConfig N))
      (fun τ ↦ |overlap N σ τ| ≤ 1 - 2 * α)]
    have hsum1 : (∑ τ ∈ Finset.univ.filter (fun τ ↦ |overlap N σ τ| ≤ 1 - 2 * α),
        ∫ ω, I σ ω * I τ ω ∂P) ≤ (2 : ℝ) ^ N * A := by
      calc _ ≤ ∑ _τ ∈ Finset.univ.filter (fun τ ↦ |overlap N σ τ| ≤ 1 - 2 * α), A :=
            Finset.sum_le_sum fun τ hτ ↦ hsmall_pair σ τ (Finset.mem_filter.mp hτ).2
        _ = ((Finset.univ.filter (fun τ : SpinConfig N ↦ |overlap N σ τ| ≤ 1 - 2 * α)).card : ℝ) *
              A := by simp [Finset.sum_const]
        _ ≤ (2 : ℝ) ^ N * A := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)
    have hsum2 : (∑ τ ∈ Finset.univ.filter (fun τ ↦ ¬(|overlap N σ τ| ≤ 1 - 2 * α)),
        ∫ ω, I σ ω * I τ ω ∂P) ≤ C * B := by
      have hfilt_eq : Finset.univ.filter (fun τ : SpinConfig N ↦ ¬(|overlap N σ τ| ≤ 1 - 2 * α)) =
          Finset.univ.filter (fun τ : SpinConfig N ↦ 1 - 2 * α < |overlap N σ τ|) := by
        ext τ; simp [not_le]
      rw [hfilt_eq]
      calc _ ≤ ∑ _τ ∈ Finset.univ.filter (fun τ ↦ 1 - 2 * α < |overlap N σ τ|), B :=
            Finset.sum_le_sum fun τ _ ↦ hlarge_pair σ τ
        _ = ((Finset.univ.filter (fun τ : SpinConfig N ↦ 1 - 2 * α < |overlap N σ τ|)).card : ℝ) *
              B := by simp [Finset.sum_const]
        _ ≤ C * B := mul_le_mul_of_nonneg_right
            (card_large_overlap_le hN σ hα0.le hα12.le) (Real.exp_pos _).le
    linarith
  have hsum_rows : (∑ σ : SpinConfig N, ∑ τ : SpinConfig N, ∫ ω, I σ ω * I τ ω ∂P) ≤
      (2 : ℝ) ^ N * ((2 : ℝ) ^ N * A + C * B) := by
    calc _ ≤ ∑ _σ : SpinConfig N, ((2 : ℝ) ^ N * A + C * B) :=
          Finset.sum_le_sum fun σ _ ↦ hrow_le σ
      _ = _ := by simp [Finset.sum_const]; ring
  have h2N_exp : ((2 : ℝ) ^ N)⁻¹ = Real.exp (-(N : ℝ) * Real.log 2) := by
    rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  calc ((2 : ℝ) ^ N)⁻¹ * ((2 : ℝ) ^ N)⁻¹ *
          ∑ σ : SpinConfig N, ∑ τ : SpinConfig N, ∫ ω, I σ ω * I τ ω ∂P
      ≤ ((2 : ℝ) ^ N)⁻¹ * ((2 : ℝ) ^ N)⁻¹ * ((2 : ℝ) ^ N * ((2 : ℝ) ^ N * A + C * B)) :=
        mul_le_mul_of_nonneg_left hsum_rows (by positivity)
    _ = A + C * (((2 : ℝ) ^ N)⁻¹ * B) := by
        have h1 : ((2 : ℝ) ^ N)⁻¹ * ((2 : ℝ) ^ N)⁻¹ * ((2 : ℝ) ^ N * (2 : ℝ) ^ N) = 1 := by
          field_simp [h2N_pos.ne']
        have h2 : ((2 : ℝ) ^ N)⁻¹ * ((2 : ℝ) ^ N)⁻¹ * (2 : ℝ) ^ N = ((2 : ℝ) ^ N)⁻¹ := by
          field_simp [h2N_pos.ne']
        calc _ = (((2 : ℝ) ^ N)⁻¹ * ((2 : ℝ) ^ N)⁻¹ * ((2 : ℝ) ^ N * (2 : ℝ) ^ N)) * A +
                C * ((((2 : ℝ) ^ N)⁻¹ * ((2 : ℝ) ^ N)⁻¹ * (2 : ℝ) ^ N) * B) := by ring
          _ = _ := by rw [h1, h2, one_mul]
    _ = _ := by
        dsimp only [A, B, C]
        rw [h2N_exp, mul_assoc (2 * ((N + 1 : ℕ) : ℝ)), ← Real.exp_add, ← Real.exp_add]
        congr 3; ring

private lemma paley_zygmund_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ_int : Integrable Z P) (hZ_sq_int : Integrable (fun ω ↦ (Z ω) ^ 2) P)
    {m : ℝ} (hm_eq : ∫ ω, Z ω ∂P = m) (hm_pos : 0 < m)
    {s : ℝ} (hs_ge : ∫ ω, (Z ω) ^ 2 ∂P ≤ s) (hs_pos : 0 < s) :
    m ^ 2 / (4 * s) ≤ P.real {ω | m / 2 ≤ Z ω} := by
  let E : Set Ω := {ω | m / 2 ≤ Z ω}
  have hE_null : NullMeasurableSet E P :=
    nullMeasurableSet_le aemeasurable_const hZ_int.aemeasurable
  let E₀ : Set Ω := toMeasurable P E
  have hE₀_meas : MeasurableSet E₀ := measurableSet_toMeasurable P E
  let c : ℝ := 2 * s / m
  have hc_pos : 0 < c := by positivity
  have hpt : ∀ ω, Z ω ≤ m / 2 + (1 / (2 * c)) * (Z ω) ^ 2 +
      (c / 2) * E.indicator (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω, mul_one]
      have hdiv : 2 * c * ((1 / (2 * c)) * (Z ω) ^ 2 + c / 2) = (Z ω) ^ 2 + c ^ 2 := by
        field_simp [hc_pos.ne']
      nlinarith [sq_nonneg (Z ω - c)]
    · rw [Set.indicator_of_notMem hω, mul_zero, add_zero]
      have hlt : Z ω < m / 2 := by simpa [E] using hω
      have hnonneg : 0 ≤ (1 / (2 * c)) * (Z ω) ^ 2 := by positivity
      linarith
  have hae : Z ≤ᵐ[P] fun ω ↦ (m / 2 + (1 / (2 * c)) * (Z ω) ^ 2) +
      (c / 2) * E₀.indicator (fun _ ↦ (1 : ℝ)) ω := by
    filter_upwards [indicator_ae_eq_toMeasurable hE_null (fun _ ↦ (1 : ℝ))] with ω hω
    have h := hpt ω; rw [hω] at h; linarith
  have hmono := integral_mono_ae hZ_int
    (((integrable_const _).add (hZ_sq_int.const_mul _)).add
      (((integrable_const (1 : ℝ)).indicator hE₀_meas).const_mul _)) hae
  dsimp only [Pi.add_apply] at hmono
  rw [integral_add (f := fun ω ↦ m / 2 + (1 / (2 * c)) * (Z ω) ^ 2)
    (g := fun ω ↦ (c / 2) * E₀.indicator (fun _ ↦ (1 : ℝ)) ω)
    ((integrable_const _).add (hZ_sq_int.const_mul _))
    (((integrable_const (1 : ℝ)).indicator hE₀_meas).const_mul _),
    integral_add (f := fun _ ↦ m / 2) (g := fun ω ↦ (1 / (2 * c)) * (Z ω) ^ 2)
    (integrable_const _) (hZ_sq_int.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_indicator hE₀_meas, setIntegral_const, smul_eq_mul, mul_one, hm_eq] at hmono
  have hsq_term : (1 / (2 * c)) * ∫ ω, (Z ω) ^ 2 ∂P ≤ m / 4 :=
    (mul_le_mul_of_nonneg_left hs_ge (by positivity)).trans_eq
      (by dsimp [c]; field_simp [hm_pos.ne', hs_pos.ne']; ring)
  have hreal_eq : P.real E₀ = P.real E := by simp [E₀, Measure.real]
  rw [hreal_eq] at hmono
  have h1 : m / 4 ≤ (c / 2) * P.real E := by linarith
  have h2 : m ^ 2 / (4 * s) = (m / 4) / (c / 2) := by
    dsimp [c]; field_simp [hm_pos.ne', hs_pos.ne']
  rw [h2, div_le_iff₀ (by positivity)]
  exact h1.trans_eq (mul_comm _ _)

private lemma classicalPressure_liminf_N_ge_of_lt_betaCrit
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → ∀ N : ℕ, SpinConfig N → Ω → ℝ} {c : ℕ → ℕ → ℝ → ℝ}
    (hU : IsPSpinProcess P U c) {β : ℝ} (hβ0 : 0 < β) (hβc : β < betaCrit)
    {δ α : ℝ} (hδ0 : 0 < δ) (hδβ : δ < β) (hα0 : 0 < α) (hα12 : α < 1 / 2)
    (hgap : (3 / 2 : ℝ) * β ^ 2 + β * δ - (1 / 2 : ℝ) * δ ^ 2 -
      (Real.log 2 - binaryEntropy α) ≤ β ^ 2 - (Real.log 2 - (1 / 2 : ℝ) * β ^ 2) / 2)
    {p : ℕ} (hp : 2 ≤ p) :
    (1 / 2 : ℝ) * β ^ 2 - 2 * β ^ 2 * Real.sqrt ((1 - 2 * α) ^ p) ≤
      Filter.liminf (fun N ↦ ∫ ω, classicalPressure N (U p N · ω) β ∂P) Filter.atTop := by
  let gap : ℝ := Real.log 2 - (1 / 2 : ℝ) * β ^ 2
  have hgap_pos : 0 < gap := by
    dsimp [gap]
    have hsq : β ^ 2 < betaCrit ^ 2 := sq_lt_sq.mpr (by
      rw [abs_of_pos hβ0, abs_of_pos betaCrit_pos]; exact hβc)
    rw [betaCrit_sq] at hsq; linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hcont_η : ContinuousAt (fun x : ℝ ↦ 2 * β ^ 2 * Real.sqrt ((1 - 2 * α) ^ p + x)) 0 := by
    fun_prop
  obtain ⟨dη, hdη_pos, hdη⟩ := Metric.eventually_nhds_iff.mp
    ((Metric.tendsto_nhds.mp hcont_η.tendsto) (ε / 2) (half_pos hε))
  let η : ℝ := dη / 2
  have hη_pos : 0 < η := half_pos hdη_pos
  have hη_diff : 2 * β ^ 2 * Real.sqrt ((1 - 2 * α) ^ p + η) ≤
      2 * β ^ 2 * Real.sqrt ((1 - 2 * α) ^ p) + ε / 2 := by
    have hval := hdη (show dist η 0 < dη by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]; exact half_lt_self hdη_pos)
    rw [add_zero, Real.dist_eq] at hval
    linarith [(le_abs_self _).trans_lt hval]
  refine sub_le_iff_le_add.mp (Filter.le_liminf_of_le
    (integral_classicalPressure_bdd_above hU hp hβ0.le).isCoboundedUnder_ge ?_)
  have hev_unif : ∀ᶠ N in Filter.atTop, ∀ x ∈ Set.Icc (-1 : ℝ) 1, |c p N x - x ^ p| ≤ η := by
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hU.tendstoUniformlyOn p hp)) η hη_pos] with
      N hN x hx
    have hdx := (hN x hx).le
    rw [Real.dist_eq, abs_sub_comm] at hdx
    exact hdx
  have hev_c1 : ∀ᶠ N in Filter.atTop,
      (1 / 2 : ℝ) * β ^ 2 - ε / 4 ≤ (1 / 2 : ℝ) * β ^ 2 * c p N 1 ∧
        β ^ 2 - gap / 4 ≤ β ^ 2 * c p N 1 := by
    have hc1_tend : Filter.Tendsto (fun N ↦ c p N 1) Filter.atTop (nhds 1) := by
      simpa using (hU.tendstoUniformlyOn p hp).tendsto_at ⟨by norm_num, le_rfl⟩
    have hpos : 0 < min (ε / (2 * β ^ 2)) (gap / (4 * β ^ 2)) :=
      lt_min (by positivity) (by positivity)
    have hmem_c1 : ∀ᶠ N in Filter.atTop,
        dist (c p N 1) 1 < min (ε / (2 * β ^ 2)) (gap / (4 * β ^ 2)) :=
      (Metric.tendsto_nhds.mp hc1_tend) _ hpos
    filter_upwards [hmem_c1] with N hN
    rw [Real.dist_eq] at hN
    have hm1 : 1 - ε / (2 * β ^ 2) ≤ c p N 1 := by
      linarith [(abs_lt.mp hN).1, min_le_left (ε / (2 * β ^ 2)) (gap / (4 * β ^ 2))]
    have hm2 : 1 - gap / (4 * β ^ 2) ≤ c p N 1 := by
      linarith [(abs_lt.mp hN).1, min_le_right (ε / (2 * β ^ 2)) (gap / (4 * β ^ 2))]
    refine ⟨?_, ?_⟩
    · have hmul := mul_le_mul_of_nonneg_left hm1 (by positivity : 0 ≤ (1 / 2 : ℝ) * β ^ 2)
      have hid : (1 / 2 : ℝ) * β ^ 2 * (1 - ε / (2 * β ^ 2)) = (1 / 2 : ℝ) * β ^ 2 - ε / 4 := by
        field_simp [hβ0.ne']; ring
      linarith
    · have hmul := mul_le_mul_of_nonneg_left hm2 (sq_nonneg β)
      have hid : β ^ 2 * (1 - gap / (4 * β ^ 2)) = β ^ 2 - gap / 4 := by field_simp [hβ0.ne']
      linarith
  have hev_tail : ∀ᶠ N : ℕ in Filter.atTop,
      Real.exp (-(1 / 2 : ℝ) * δ ^ 2 * (N : ℝ)) ≤ 1 / 2 := by
    have h1 : Filter.Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) * δ ^ 2 * (N : ℝ))
        Filter.atTop Filter.atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by positivity)
    have h2 : Filter.Tendsto (fun N : ℕ ↦ -((1 / 2 : ℝ) * δ ^ 2 * (N : ℝ)))
        Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp h1
    have htail_tend : Filter.Tendsto
        (fun N : ℕ ↦ Real.exp (-(1 / 2 : ℝ) * δ ^ 2 * (N : ℝ))) Filter.atTop (nhds 0) :=
      (Real.tendsto_exp_atBot.comp h2).congr fun N ↦ by
        dsimp only [Function.comp_def]; congr 1; ring
    exact eventually_le_of_tendsto_zero htail_tend (by norm_num)
  have hev_large_term : ∀ᶠ N : ℕ in Filter.atTop,
      2 * ((N + 1 : ℕ) : ℝ) * Real.exp (-(N : ℝ) * (gap / 4)) ≤ 1 := by
    have hcomp : Filter.Tendsto
        (fun N : ℕ ↦ ((gap / 4) * (N : ℝ)) ^ 1 * Real.exp (-((gap / 4) * (N : ℝ))))
        Filter.atTop (nhds 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by positivity))
    have h0a : Filter.Tendsto (fun N : ℕ ↦ -((gap / 4) * (N : ℝ))) Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by positivity))
    have h0 : Filter.Tendsto (fun N : ℕ ↦ Real.exp (-(gap / 4) * (N : ℝ)))
        Filter.atTop (nhds 0) :=
      (Real.tendsto_exp_atBot.comp h0a).congr fun N ↦ by
        dsimp only [Function.comp_def]; congr 1; ring
    have hsum : Filter.Tendsto
        (fun N : ℕ ↦ 2 * ((N + 1 : ℕ) : ℝ) * Real.exp (-(N : ℝ) * (gap / 4)))
        Filter.atTop (nhds 0) := by
      have hlin := ((hcomp.const_mul (4 / gap)).add h0).const_mul 2
      rw [mul_zero, add_zero, mul_zero] at hlin
      refine hlin.congr fun N ↦ ?_
      push_cast; rw [pow_one]; field_simp [hgap_pos.ne']
    exact eventually_le_of_tendsto_zero hsum zero_lt_one
  have hev_N_err : ∀ᶠ N : ℕ in Filter.atTop,
      Real.log 4 / (N : ℝ) + 2 * β * Real.sqrt (Real.log 128 / (N : ℝ)) ≤ ε / 4 := by
    have h1 : Filter.Tendsto (fun N : ℕ ↦ Real.log 4 / (N : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
    have hinner : Filter.Tendsto (fun N : ℕ ↦ Real.log 128 / (N : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
    have h2 : Filter.Tendsto (fun N : ℕ ↦ 2 * β * Real.sqrt (Real.log 128 / (N : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hinner).const_mul (2 * β)
    have hsum : Filter.Tendsto
        (fun N : ℕ ↦ Real.log 4 / (N : ℝ) + 2 * β * Real.sqrt (Real.log 128 / (N : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa using h1.add h2
    exact eventually_le_of_tendsto_zero hsum (by positivity)
  filter_upwards [Filter.eventually_ge_atTop 1, hev_unif, hev_c1, hev_tail, hev_large_term,
    hev_N_err] with N hN hc_unif hc1 htail hlarge_dom hN_err
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hN)
  let Z : Ω → ℝ := fun ω ↦ truncatedPartition N (U p N · ω) β δ
  have hZ_nonneg : ∀ ω, 0 ≤ Z ω := fun ω ↦ truncatedPartition_nonneg N (U p N · ω) β δ
  have hZ_le_part : ∀ ω, Z ω ≤ classicalPartition N (U p N · ω) β := fun ω ↦
    truncatedPartition_le_classicalPartition N (U p N · ω) β δ
  have hZ_meas : AEMeasurable Z P := by
    have hmeas_vec : AEMeasurable (fun ω (σ : SpinConfig N) ↦ U p N σ ω) P :=
      AEMeasurable.of_eval fun σ ↦
        ((hU.isGaussianProcess p hp N hN).hasGaussianLaw_eval σ).aemeasurable
    have hterm_meas : ∀ σ : SpinConfig N, AEMeasurable (fun ω ↦ truncTerm N (U p N · ω) β δ σ) P :=
      fun σ ↦ (Measurable.indicator (by fun_prop)
        (measurableSet_le (by fun_prop) measurable_const)).comp_aemeasurable hmeas_vec
    have hsum_meas := aemeasurable_sum_of_mem Finset.univ fun σ _ ↦ hterm_meas σ
    exact (aemeasurable_const : AEMeasurable (fun _ : Ω ↦ ((2 : ℝ) ^ N)⁻¹) P).mul hsum_meas
  have hZ_int : Integrable Z P := by
    have hdom := (integrable_sum_of_mem Finset.univ fun σ _ ↦ integrable_exp_mul_gaussian
      ((hU.isGaussianProcess p hp N hN).hasGaussianLaw_eval σ)
      (hU.mean_zero p hp N hN σ) (-β)).const_mul (((2 : ℝ) ^ N)⁻¹)
    refine hdom.mono' hZ_meas.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hZ_nonneg ω), ← classicalPartition_def]; exact hZ_le_part ω
  have hZ_sq_int : Integrable (fun ω ↦ (Z ω) ^ 2) P := by
    have hdom : Integrable (fun ω ↦ (classicalPartition N (U p N · ω) β) ^ 2) P := by
      have heq : (fun ω ↦ (classicalPartition N (U p N · ω) β) ^ 2) =
          fun ω ↦ ((2 : ℝ) ^ N)⁻¹ * ((2 : ℝ) ^ N)⁻¹ *
            ∑ σ : SpinConfig N, ∑ τ : SpinConfig N, Real.exp (-β * (U p N σ ω + U p N τ ω)) := by
        ext ω; rw [classicalPartition_def, sq, mul_mul_mul_comm]; congr 1
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [← Real.exp_add]; congr 1; ring
      rw [heq]
      refine (integrable_sum_of_mem Finset.univ fun σ _ ↦
        integrable_sum_of_mem Finset.univ fun τ _ ↦ ?_).const_mul _
      have hmean_sum : ∫ ω, (U p N σ ω + U p N τ ω) ∂P = 0 := by
        rw [integral_add ((hU.isGaussianProcess p hp N hN).hasGaussianLaw_eval σ).integrable
          ((hU.isGaussianProcess p hp N hN).hasGaussianLaw_eval τ).integrable,
          hU.mean_zero p hp N hN σ, hU.mean_zero p hp N hN τ, add_zero]
      exact integrable_exp_mul_gaussian
        (hasGaussianLaw_pair_add (hU.isGaussianProcess p hp N hN) σ τ) hmean_sum (-β)
    have hZ2_meas : AEMeasurable (fun ω ↦ (Z ω) ^ 2) P :=
      (hZ_meas.mul hZ_meas).congr (.of_forall fun ω ↦ (sq (Z ω)).symm)
    refine hdom.mono' hZ2_meas.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg (hZ_nonneg ω), abs_of_nonneg (classicalPartition_pos _ _ _).le]
      exact hZ_le_part ω)
  set m : ℝ := ∫ ω, Z ω ∂P
  have hm_ge : (1 / 2 : ℝ) * Real.exp ((1 / 2 : ℝ) * β ^ 2 * (N : ℝ) * c p N 1) ≤ m :=
    (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans
      (truncatedPartition_expectation_ge hU hp hN hβ0 hδ0)
  have hm_pos : 0 < m := lt_of_lt_of_le (by positivity) hm_ge
  let rem : ℝ := (1 - 2 * α) ^ p + η
  have hrem_pos : 0 < rem := by
    dsimp [rem]; have h1 : 0 ≤ 1 - 2 * α := by linarith
    positivity
  let s : ℝ := 2 * Real.exp (β ^ 2 * (N : ℝ) * (c p N 1 + rem))
  have hs_pos : 0 < s := by positivity
  have hs_ge : ∫ ω, (Z ω) ^ 2 ∂P ≤ s := by
    have h2 : ∫ ω, (Z ω) ^ 2 ∂P ≤
        Real.exp (β ^ 2 * (N : ℝ) * (c p N 1 + (1 - 2 * α) ^ p + η)) +
          2 * ((N + 1 : ℕ) : ℝ) *
            Real.exp ((N : ℝ) * ((3 / 2 : ℝ) * β ^ 2 + β * δ - (1 / 2 : ℝ) * δ ^ 2 -
              (Real.log 2 - binaryEntropy α))) :=
      truncatedPartition_sq_expectation_le hU hp hN hβ0 hδ0 hδβ hα0 hα12 hc_unif
    rw [add_assoc (c p N 1)] at h2
    have hexp_split : (N : ℝ) * ((3 / 2 : ℝ) * β ^ 2 + β * δ - (1 / 2 : ℝ) * δ ^ 2 -
        (Real.log 2 - binaryEntropy α)) ≤
        -(N : ℝ) * (gap / 4) + β ^ 2 * (N : ℝ) * (c p N 1 + rem) := by
      have h1 := mul_le_mul_of_nonneg_left hgap hN_pos.le
      have hc1' := mul_le_mul_of_nonneg_left hc1.2 hN_pos.le
      have h3 : 0 ≤ β ^ 2 * (N : ℝ) * rem := by positivity
      dsimp only [gap] at hc1' ⊢; linarith
    have hlarge_le : 2 * ((N + 1 : ℕ) : ℝ) *
        Real.exp ((N : ℝ) * ((3 / 2 : ℝ) * β ^ 2 + β * δ - (1 / 2 : ℝ) * δ ^ 2 -
          (Real.log 2 - binaryEntropy α))) ≤
        Real.exp (β ^ 2 * (N : ℝ) * (c p N 1 + rem)) :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_split) (by positivity)).trans
        ((by rw [Real.exp_add]; ring :
            2 * ((N + 1 : ℕ) : ℝ) *
              Real.exp (-(N : ℝ) * (gap / 4) + β ^ 2 * (N : ℝ) * (c p N 1 + rem)) =
            (2 * ((N + 1 : ℕ) : ℝ) * Real.exp (-(N : ℝ) * (gap / 4))) *
              Real.exp (β ^ 2 * (N : ℝ) * (c p N 1 + rem))) ▸
          (mul_le_mul_of_nonneg_right hlarge_dom (Real.exp_pos _).le).trans_eq (one_mul _))
    dsimp only [s, rem] at *; linarith
  have hpz := paley_zygmund_half hZ_int hZ_sq_int rfl hm_pos hs_ge hs_pos
  have hpz_lower : (1 / 32 : ℝ) * Real.exp (-β ^ 2 * (N : ℝ) * rem) ≤
      P.real {ω | m / 2 ≤ Z ω} := by
    have hm_sq : (1 / 4 : ℝ) * Real.exp (β ^ 2 * (N : ℝ) * c p N 1) ≤ m ^ 2 := by
      calc (1 / 4 : ℝ) * Real.exp (β ^ 2 * (N : ℝ) * c p N 1)
          = ((1 / 2 : ℝ) * Real.exp ((1 / 2 : ℝ) * β ^ 2 * (N : ℝ) * c p N 1)) ^ 2 := by
            rw [mul_pow, ← Real.exp_nat_mul]; congr 2 <;> ring
        _ ≤ m ^ 2 := sq_le_sq.mpr (by
            rw [abs_of_nonneg (by positivity), abs_of_nonneg hm_pos.le]; exact hm_ge)
    have hquot : (1 / 32 : ℝ) * Real.exp (-β ^ 2 * (N : ℝ) * rem) =
        ((1 / 4 : ℝ) * Real.exp (β ^ 2 * (N : ℝ) * c p N 1)) / (4 * s) := by
      dsimp only [s]
      rw [eq_div_iff (ne_of_gt (by positivity :
        0 < 4 * (2 * Real.exp (β ^ 2 * (N : ℝ) * (c p N 1 + rem)))))]
      calc _ = (1 / 4 : ℝ) * (Real.exp (-β ^ 2 * (N : ℝ) * rem) *
              Real.exp (β ^ 2 * (N : ℝ) * (c p N 1 + rem))) := by ring
        _ = (1 / 4 : ℝ) * Real.exp (β ^ 2 * (N : ℝ) * c p N 1) := by
            rw [← Real.exp_add]; congr 2; ring
    rw [hquot]
    exact (div_le_div_of_nonneg_right hm_sq (by positivity : 0 ≤ 4 * s)).trans hpz
  have hlog128 : 0 < Real.log 128 := Real.log_pos (by norm_num)
  let t : ℝ := 2 * Real.sqrt (Real.log 128 + β ^ 2 * (N : ℝ) * rem)
  have ht_pos : 0 < t := by positivity
  have ht_sq : t ^ 2 / 4 = Real.log 128 + β ^ 2 * (N : ℝ) * rem := by
    dsimp [t]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  set μ_N : ℝ := ∫ ω, classicalPressure N (U p N · ω) β ∂P
  have hconc :=
    isPSpinProcess_satisfiesPressureSelfAveraging hU p hp N hN β hβ0.le 0 le_rfl t ht_pos
  simp only [quantumPressure_zero_gamma] at hconc
  have hconc_lt : P.real {ω | t * β / Real.sqrt (N : ℝ) <
      |classicalPressure N (U p N · ω) β - μ_N|} <
      (1 / 32 : ℝ) * Real.exp (-β ^ 2 * (N : ℝ) * rem) := by
    refine hconc.trans_lt ?_
    have hexp_eq : 2 * Real.exp (-t ^ 2 / 4) =
        (1 / 64 : ℝ) * Real.exp (-β ^ 2 * (N : ℝ) * rem) := by
      have harg : -t ^ 2 / 4 = -Real.log 128 + -β ^ 2 * (N : ℝ) * rem := by linarith
      rw [harg, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num)]; ring
    rw [hexp_eq]; exact mul_lt_mul_of_pos_right (by norm_num) (Real.exp_pos _)
  have hexists : ∃ ω, ω ∈ {ω | m / 2 ≤ Z ω} ∧
      ω ∉ {ω | t * β / Real.sqrt (N : ℝ) < |classicalPressure N (U p N · ω) β - μ_N|} := by
    by_contra hall; push Not at hall
    have hlt := hconc_lt.trans_le hpz_lower
    linarith [measureReal_mono (μ := P) hall]
  obtain ⟨ω₀, hω₀_good, hω₀_not_bad⟩ := hexists
  have hpress_ω₀ : (1 / 2 : ℝ) * β ^ 2 * c p N 1 - Real.log 4 / (N : ℝ) ≤
      classicalPressure N (U p N · ω₀) β := by
    have hpart_ge : (1 / 4 : ℝ) * Real.exp ((1 / 2 : ℝ) * β ^ 2 * (N : ℝ) * c p N 1) ≤
        classicalPartition N (U p N · ω₀) β :=
      (by linarith : (1 / 4 : ℝ) * Real.exp _ ≤ m / 2).trans (hω₀_good.trans (hZ_le_part ω₀))
    have hlog := Real.log_le_log (by positivity) hpart_ge
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp,
      show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, Real.log_inv] at hlog
    rw [classicalPressure_def]
    calc (1 / 2 : ℝ) * β ^ 2 * c p N 1 - Real.log 4 / (N : ℝ)
        = (N : ℝ)⁻¹ * (-Real.log 4 + (1 / 2 : ℝ) * β ^ 2 * (N : ℝ) * c p N 1) := by
          field_simp [hN_pos.ne']; ring
      _ ≤ (N : ℝ)⁻¹ * Real.log (classicalPartition N (U p N · ω₀) β) :=
          mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hN_pos.le)
  have ht_div : t * β / Real.sqrt (N : ℝ) =
      2 * β * Real.sqrt (Real.log 128 / (N : ℝ) + β ^ 2 * rem) := by
    dsimp [t]
    have hsqrt_N : Real.sqrt (Real.log 128 + β ^ 2 * (N : ℝ) * rem) / Real.sqrt (N : ℝ) =
        Real.sqrt (Real.log 128 / (N : ℝ) + β ^ 2 * rem) := by
      rw [← Real.sqrt_div (by positivity)]; congr 1; field_simp [hN_pos.ne']
    calc _ = 2 * β * (Real.sqrt (Real.log 128 + β ^ 2 * (N : ℝ) * rem) / Real.sqrt (N : ℝ)) := by
          ring
      _ = 2 * β * Real.sqrt (Real.log 128 / (N : ℝ) + β ^ 2 * rem) := by rw [hsqrt_N]
  have hsqrt_sub : Real.sqrt (Real.log 128 / (N : ℝ) + β ^ 2 * rem) ≤
      Real.sqrt (Real.log 128 / (N : ℝ)) + β * Real.sqrt rem := by
    have h1 : Real.sqrt (Real.log 128 / (N : ℝ) + β ^ 2 * rem) ≤
        Real.sqrt (Real.log 128 / (N : ℝ)) + Real.sqrt (β ^ 2 * rem) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have hsq1 : Real.sqrt (Real.log 128 / (N : ℝ)) ^ 2 = Real.log 128 / (N : ℝ) :=
        Real.sq_sqrt (by positivity)
      have hsq2 : Real.sqrt (β ^ 2 * rem) ^ 2 = β ^ 2 * rem := Real.sq_sqrt (by positivity)
      nlinarith [Real.sqrt_nonneg (Real.log 128 / (N : ℝ)), Real.sqrt_nonneg (β ^ 2 * rem)]
    rwa [Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ0.le] at h1
  have hmul_sqrt := mul_le_mul_of_nonneg_left hsqrt_sub (by positivity : 0 ≤ 2 * β)
  have hdist_sqrt : 2 * β * (Real.sqrt (Real.log 128 / (N : ℝ)) + β * Real.sqrt rem) =
      2 * β * Real.sqrt (Real.log 128 / (N : ℝ)) + 2 * β * (β * Real.sqrt rem) := by ring
  have hnot_lt : ¬(t * β / Real.sqrt (N : ℝ) <
      |classicalPressure N (U p N · ω₀) β - μ_N|) := by simpa using hω₀_not_bad
  have habs := (abs_le.mp (not_lt.mp hnot_lt)).2
  have hrem_eq : 2 * β * (β * Real.sqrt rem) =
      2 * β ^ 2 * Real.sqrt ((1 - 2 * α) ^ p + η) := by dsimp [rem]; ring
  linarith [hc1.1, hη_diff, hN_err]

/-- **High-temperature truncated second-moment lower bound**: for $0 \le \beta < \beta_c$,
$$\frac{1}{2} \beta^2 \le
  \liminf_{p \to \infty} \liminf_{N \to \infty} \mathbb{E}[\Phi_{p,N}(\beta, 0)].$$ -/
theorem classicalPressure_liminf_ge_half_sq_of_lt_betaCrit
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → ∀ N : ℕ, SpinConfig N → Ω → ℝ} {c : ℕ → ℕ → ℝ → ℝ}
    (hU : IsPSpinProcess P U c) {β : ℝ} (hβ : 0 ≤ β) (hβc : β < betaCrit) :
    (1 / 2 : ℝ) * β ^ 2 ≤
      Filter.liminf (fun p ↦ Filter.liminf (fun N ↦ ∫ ω, classicalPressure N (U p N · ω) β ∂P)
        Filter.atTop) Filter.atTop := by
  rcases eq_or_lt_of_le hβ with rfl | hβ0
  · simp [Filter.liminf_const]
  · let gap : ℝ := Real.log 2 - (1 / 2 : ℝ) * β ^ 2
    have hgap_pos : 0 < gap := by
      dsimp [gap]
      have hsq : β ^ 2 < betaCrit ^ 2 := sq_lt_sq.mpr (by
        rw [abs_of_pos hβ0, abs_of_pos betaCrit_pos]; exact hβc)
      rw [betaCrit_sq] at hsq; linarith
    let δ : ℝ := min (β / 2) (gap / (4 * β))
    have hδ0 : 0 < δ := lt_min (half_pos hβ0) (by positivity)
    have hδβ : δ < β := (min_le_left _ _).trans_lt (half_lt_self hβ0)
    have hβδ : β * δ ≤ gap / 4 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hβ0.le).trans_eq (by field_simp [hβ0.ne'])
    obtain ⟨α, hα0, hα12, hα_ent⟩ := exists_alpha_binaryEntropy_lt (ε := gap / 4) (by positivity)
    have hgap_cond : (3 / 2 : ℝ) * β ^ 2 + β * δ - (1 / 2 : ℝ) * δ ^ 2 -
        (Real.log 2 - binaryEntropy α) ≤ β ^ 2 - (Real.log 2 - (1 / 2 : ℝ) * β ^ 2) / 2 := by
      dsimp [gap] at hβδ hα_ent ⊢; nlinarith [sq_nonneg δ]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    refine sub_le_iff_le_add.mp (Filter.le_liminf_of_le
      (liminf_classicalPressure_bdd_above hU hβ0.le).isCoboundedUnder_ge ?_)
    have hev_p : ∀ᶠ p : ℕ in Filter.atTop, 2 * β ^ 2 * Real.sqrt ((1 - 2 * α) ^ p) ≤ ε := by
      refine eventually_le_of_tendsto_zero ?_ hε
      have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ 1 - 2 * α)
        (by linarith : 1 - 2 * α < 1)
      simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp h1).const_mul (2 * β ^ 2)
    filter_upwards [Filter.eventually_ge_atTop 2, hev_p] with p hp hperr
    linarith [classicalPressure_liminf_N_ge_of_lt_betaCrit hU hβ0 hβc hδ0 hδβ
      hα0 hα12 hgap_cond hp]

private lemma classicalPressure_liminf_ge_secant_of_lt_betaCrit
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → ∀ N : ℕ, SpinConfig N → Ω → ℝ} {c : ℕ → ℕ → ℝ → ℝ}
    (hU : IsPSpinProcess P U c) {β₁ β₂ β : ℝ} (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ < β₂)
    (hβ₂c : β₂ < betaCrit) (hβ₂β : β₂ ≤ β) :
    (1 / 2 : ℝ) * β * (β₂ + β₁) - (1 / 2 : ℝ) * β₁ * β₂ ≤
      Filter.liminf (fun p ↦ Filter.liminf (fun N ↦ ∫ ω, classicalPressure N (U p N · ω) β ∂P)
        Filter.atTop) Filter.atTop := by
  have hβ₁_lt_β : β₁ < β := hβ₁₂.trans_le hβ₂β
  have hβ_pos : 0 < β := hβ₁.trans hβ₁_lt_β
  have hβ₂_pos : 0 < β₂ := hβ₁.trans hβ₁₂
  let a : ℝ := (β - β₂) / (β - β₁)
  let b : ℝ := (β₂ - β₁) / (β - β₁)
  have ha_nonneg : 0 ≤ a := div_nonneg (sub_nonneg.mpr hβ₂β) (sub_pos.mpr hβ₁_lt_β).le
  have hb_pos : 0 < b := div_pos (sub_pos.mpr hβ₁₂) (sub_pos.mpr hβ₁_lt_β)
  have hab : a + b = 1 := by
    dsimp [a, b]; rw [← add_div, sub_add_sub_cancel, div_self (sub_pos.mpr hβ₁_lt_β).ne']
  have hcombo : a * β₁ + b * β = β₂ := by
    dsimp [a, b]; field_simp [(sub_pos.mpr hβ₁_lt_β).ne']; ring
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hεb : 0 < ε * b := mul_pos hε hb_pos
  have hlow₂ := classicalPressure_liminf_ge_half_sq_of_lt_betaCrit hU hβ₂_pos.le (β := β₂) hβ₂c
  have hev_p : ∀ᶠ p : ℕ in Filter.atTop, (1 / 2 : ℝ) * β₂ ^ 2 - ε * b <
      Filter.liminf (fun N ↦ ∫ ω, classicalPressure N (U p N · ω) β₂ ∂P) Filter.atTop :=
    Filter.eventually_lt_of_lt_liminf (by linarith)
      (liminf_classicalPressure_bdd_below hU hβ₂_pos.le)
  refine sub_le_iff_le_add.mp (Filter.le_liminf_of_le
    (liminf_classicalPressure_bdd_above hU hβ_pos.le).isCoboundedUnder_ge ?_)
  filter_upwards [Filter.eventually_ge_atTop 2, hev_p] with p hp hp2
  have hev_N : ∀ᶠ N : ℕ in Filter.atTop,
      (1 / 2 : ℝ) * β₂ ^ 2 - ε * b < ∫ ω, classicalPressure N (U p N · ω) β₂ ∂P :=
    Filter.eventually_lt_of_lt_liminf hp2 (integral_classicalPressure_bdd_below hU hp β₂)
  refine Filter.le_liminf_of_le
    (integral_classicalPressure_bdd_above hU hp hβ_pos.le).isCoboundedUnder_ge ?_
  filter_upwards [Filter.eventually_ge_atTop 1, hev_N] with N hN hN2
  have hconv_int : ∫ ω, classicalPressure N (U p N · ω) β₂ ∂P ≤
      a * ∫ ω, classicalPressure N (U p N · ω) β₁ ∂P +
        b * ∫ ω, classicalPressure N (U p N · ω) β ∂P := by
    have hpt : ∀ ω, classicalPressure N (U p N · ω) β₂ ≤
        a * classicalPressure N (U p N · ω) β₁ +
          b * classicalPressure N (U p N · ω) β := fun ω ↦ by
      have hc := (convexOn_classicalPressure hN (U p N · ω)).2
        (show β₁ ∈ Set.Ici 0 from hβ₁.le) (show β ∈ Set.Ici 0 from hβ_pos.le)
        ha_nonneg hb_pos.le hab
      simpa only [hcombo, smul_eq_mul] using hc
    have hint1 := integrable_classicalPressure (hU.isGaussianProcess p hp N hN) β₁
    have hint2 := integrable_classicalPressure (hU.isGaussianProcess p hp N hN) β
    have hmono := integral_mono (integrable_classicalPressure (hU.isGaussianProcess p hp N hN) β₂)
      ((hint1.const_mul a).add (hint2.const_mul b)) hpt
    dsimp only [Pi.add_apply] at hmono
    rwa [integral_add (f := fun ω ↦ a * classicalPressure N (U p N · ω) β₁)
      (g := fun ω ↦ b * classicalPressure N (U p N · ω) β)
      (hint1.const_mul a) (hint2.const_mul b),
      integral_const_mul, integral_const_mul] at hmono
  have hup₁ : ∫ ω, classicalPressure N (U p N · ω) β₁ ∂P ≤ (1 / 2 : ℝ) * β₁ ^ 2 := by
    have h1 := expected_classicalPressure_le_remPressure hU hp hN hβ₁.le
    rwa [remPressure_of_le (hβ₁₂.trans hβ₂c).le] at h1
  have hlin : (1 / 2 : ℝ) * β₂ ^ 2 - ε * b ≤
      a * ((1 / 2 : ℝ) * β₁ ^ 2) + b * ∫ ω, classicalPressure N (U p N · ω) β ∂P := by
    have hmul := mul_le_mul_of_nonneg_left hup₁ ha_nonneg; linarith
  have hmul_denom := mul_le_mul_of_nonneg_left hlin (sub_pos.mpr hβ₁_lt_β).le
  have hclear : (β - β₁) * ((1 / 2 : ℝ) * β₂ ^ 2) - ε * (β₂ - β₁) ≤
      (β - β₂) * ((1 / 2 : ℝ) * β₁ ^ 2) +
        (β₂ - β₁) * ∫ ω, classicalPressure N (U p N · ω) β ∂P := by
    have hL : (β - β₁) * ((1 / 2 : ℝ) * β₂ ^ 2 - ε * b) =
        (β - β₁) * ((1 / 2 : ℝ) * β₂ ^ 2) - ε * (β₂ - β₁) := by
      dsimp [b]; field_simp [(sub_pos.mpr hβ₁_lt_β).ne']
    have hR : (β - β₁) *
        (a * ((1 / 2 : ℝ) * β₁ ^ 2) + b * ∫ ω, classicalPressure N (U p N · ω) β ∂P) =
        (β - β₂) * ((1 / 2 : ℝ) * β₁ ^ 2) +
          (β₂ - β₁) * ∫ ω, classicalPressure N (U p N · ω) β ∂P := by
      dsimp [a, b]; field_simp [(sub_pos.mpr hβ₁_lt_β).ne']
    linarith
  have hfact : (β - β₁) * ((1 / 2 : ℝ) * β₂ ^ 2) - (β - β₂) * ((1 / 2 : ℝ) * β₁ ^ 2) =
      (β₂ - β₁) * ((1 / 2 : ℝ) * β * (β₂ + β₁) - (1 / 2 : ℝ) * β₁ * β₂) := by ring
  have hexp : (β₂ - β₁) * ((1 / 2 : ℝ) * β * (β₂ + β₁) - (1 / 2 : ℝ) * β₁ * β₂ - ε) =
      (β₂ - β₁) * ((1 / 2 : ℝ) * β * (β₂ + β₁) - (1 / 2 : ℝ) * β₁ * β₂) - ε * (β₂ - β₁) := by
    ring
  exact le_of_mul_le_mul_left (by linarith) (sub_pos.mpr hβ₁₂)

/-- **Full-temperature asymptotic lower bound** on the classical quenched pressure: for any
$\beta \ge 0$,
$$\Phi_\infty(\beta, 0) \le
  \liminf_{p \to \infty} \liminf_{N \to \infty} \mathbb{E}[\Phi_{p,N}(\beta, 0)].$$ -/
theorem classicalPressure_liminf_ge_remPressure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → ∀ N : ℕ, SpinConfig N → Ω → ℝ} {c : ℕ → ℕ → ℝ → ℝ}
    (hU : IsPSpinProcess P U c) {β : ℝ} (hβ : 0 ≤ β) :
    remPressure β ≤
      Filter.liminf (fun p ↦ Filter.liminf (fun N ↦ ∫ ω, classicalPressure N (U p N · ω) β ∂P)
        Filter.atTop) Filter.atTop := by
  by_cases hβc : β < betaCrit
  · rw [remPressure_of_le hβc.le]
    exact classicalPressure_liminf_ge_half_sq_of_lt_betaCrit hU hβ hβc
  · push Not at hβc
    have hrem : remPressure β = β * betaCrit - (1 / 2 : ℝ) * betaCrit ^ 2 := by
      rcases eq_or_lt_of_le hβc with rfl | hgt
      · rw [remPressure_of_le le_rfl]; ring
      · exact remPressure_of_gt hgt
    rw [hrem]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hbc_pos : 0 < betaCrit := betaCrit_pos
    have hβ_pos : 0 < β := hbc_pos.trans_le hβc
    let η : ℝ := min (1 / 4 : ℝ) (ε / (3 * β * betaCrit))
    have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
    have hη_lt14 : η ≤ 1 / 4 := min_le_left _ _
    have hη_eps : η * (3 * β * betaCrit) ≤ ε :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
        (div_mul_cancel₀ _ (by positivity))
    let β₁ : ℝ := betaCrit * (1 - 2 * η)
    let β₂ : ℝ := betaCrit * (1 - η)
    have hβ₁_pos : 0 < β₁ := mul_pos hbc_pos (by linarith)
    have hβ₁₂ : β₁ < β₂ := mul_lt_mul_of_pos_left (by linarith) hbc_pos
    have hβ₂c : β₂ < betaCrit :=
      (mul_lt_mul_of_pos_left (by linarith) hbc_pos).trans_eq (mul_one _)
    have hsec := classicalPressure_liminf_ge_secant_of_lt_betaCrit hU hβ₁_pos hβ₁₂ hβ₂c
      (hβ₂c.le.trans hβc)
    have hid : (β * betaCrit - (1 / 2 : ℝ) * betaCrit ^ 2) -
        ((1 / 2 : ℝ) * β * (β₂ + β₁) - (1 / 2 : ℝ) * β₁ * β₂) =
        η * ((3 / 2 : ℝ) * β * betaCrit - (3 / 2 : ℝ) * betaCrit ^ 2 +
          betaCrit ^ 2 * η) := by dsimp [β₁, β₂]; ring
    have hquad_le : (3 / 2 : ℝ) * β * betaCrit - (3 / 2 : ℝ) * betaCrit ^ 2 +
        betaCrit ^ 2 * η ≤ 3 * β * betaCrit := by
      have hbc_sq : betaCrit ^ 2 ≤ β * betaCrit := by nlinarith
      nlinarith [sq_nonneg betaCrit]
    have hmul_le := mul_le_mul_of_nonneg_left hquad_le hη_pos.le
    linarith

/-! ### Section 3: Proposition 1.1 (`prop:Clpinfty`, Equation 1.7) -/

/-- **Classical $p$-spin $\liminf$ convergence** (Proposition 1.1, Equation (1.7)): for any
$\beta \ge 0$,
$$\lim_{p \to \infty} \liminf_{N \to \infty} \mathbb{E}[\Phi_{p,N}(\beta, 0)] =
  \Phi_\infty(\beta, 0).$$ -/
theorem classicalPressure_liminf_tendsto_remPressure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → ∀ N : ℕ, SpinConfig N → Ω → ℝ} {c : ℕ → ℕ → ℝ → ℝ}
    (hU : IsPSpinProcess P U c) {β : ℝ} (hβ : 0 ≤ β) :
    Filter.Tendsto
      (fun p ↦ Filter.liminf (fun N ↦ ∫ ω, classicalPressure N (U p N · ω) β ∂P) Filter.atTop)
      Filter.atTop (nhds (remPressure β)) :=
  tendsto_of_le_liminf_of_limsup_le
    (classicalPressure_liminf_ge_remPressure hU hβ)
    (Filter.limsup_le_of_le (liminf_classicalPressure_bdd_below hU hβ).isCoboundedUnder_le
      (Filter.eventually_atTop.mpr ⟨2, fun p hp ↦
        (Filter.liminf_le_limsup (integral_classicalPressure_bdd_above hU (p := p) hp hβ)
          (integral_classicalPressure_bdd_below hU (p := p) hp β)).trans
          (classicalPressure_limsup_le_remPressure hU hp hβ)⟩))
    (liminf_classicalPressure_bdd_above hU hβ)
    (liminf_classicalPressure_bdd_below hU hβ)

/-- **Classical $p$-spin $\limsup$ convergence** (Proposition 1.1, Equation (1.7)): for any
$\beta \ge 0$,
$$\lim_{p \to \infty} \limsup_{N \to \infty} \mathbb{E}[\Phi_{p,N}(\beta, 0)] =
  \Phi_\infty(\beta, 0).$$ -/
theorem classicalPressure_limsup_tendsto_remPressure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → ∀ N : ℕ, SpinConfig N → Ω → ℝ} {c : ℕ → ℕ → ℝ → ℝ}
    (hU : IsPSpinProcess P U c) {β : ℝ} (hβ : 0 ≤ β) :
    Filter.Tendsto
      (fun p ↦ Filter.limsup (fun N ↦ ∫ ω, classicalPressure N (U p N · ω) β ∂P) Filter.atTop)
      Filter.atTop (nhds (remPressure β)) := by
  let L_inf : ℕ → ℝ := fun p ↦
    Filter.liminf (fun N ↦ ∫ ω, classicalPressure N (U p N · ω) β ∂P) Filter.atTop
  let L_sup : ℕ → ℝ := fun p ↦
    Filter.limsup (fun N ↦ ∫ ω, classicalPressure N (U p N · ω) β ∂P) Filter.atTop
  have h_le : ∀ p : ℕ, 2 ≤ p → L_inf p ≤ L_sup p := fun p hp ↦
    Filter.liminf_le_limsup (integral_classicalPressure_bdd_above hU hp hβ)
      (integral_classicalPressure_bdd_below hU hp β)
  have hL_sup_le : ∀ p : ℕ, 2 ≤ p → L_sup p ≤ remPressure β :=
    fun p hp ↦ classicalPressure_limsup_le_remPressure hU hp hβ
  have hL_sup_bdd_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop L_sup :=
    ⟨0, Filter.eventually_atTop.mpr ⟨2, fun p hp ↦
      (Filter.le_liminf_of_le (integral_classicalPressure_bdd_above hU hp hβ).isCoboundedUnder_ge
        (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦
          zero_le_integral_classicalPressure hN (hU.isGaussianProcess p hp N hN)
            (hU.mean_zero p hp N hN) β⟩)).trans (h_le p hp)⟩⟩
  have hL_sup_bdd_above : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop L_sup :=
    ⟨remPressure β, Filter.eventually_atTop.mpr ⟨2, hL_sup_le⟩⟩
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_ hL_sup_bdd_above hL_sup_bdd_below
  · exact (classicalPressure_liminf_ge_remPressure hU hβ).trans
      (Filter.liminf_le_liminf (Filter.eventually_atTop.mpr ⟨2, h_le⟩)
        (liminf_classicalPressure_bdd_below hU hβ) hL_sup_bdd_above.isCoboundedUnder_ge)
  · exact Filter.limsup_le_of_le hL_sup_bdd_below.isCoboundedUnder_le
      (Filter.eventually_atTop.mpr ⟨2, hL_sup_le⟩)

/-- **Proposition 1.1 (`\label{prop:Clpinfty}`, Equation (1.7))**: whenever the thermodynamic
limit $\Phi_{\mathrm{cl}}(p) = \lim_{N \to \infty} \mathbb{E}[\Phi_{p,N}(\beta, 0)]$ exists for
every $p \ge 2$,
$$\lim_{p \to \infty} \lim_{N \to \infty} \mathbb{E}[\Phi_{p,N}(\beta, 0)] =
  \Phi_\infty(\beta, 0).$$ -/
theorem classicalPressure_tendsto_remPressure_of_tendsto
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → ∀ N : ℕ, SpinConfig N → Ω → ℝ} {c : ℕ → ℕ → ℝ → ℝ}
    (hU : IsPSpinProcess P U c) {β : ℝ} (hβ : 0 ≤ β) {Φ_cl : ℕ → ℝ}
    (hΦ : ∀ p : ℕ, 2 ≤ p →
      Filter.Tendsto (fun N ↦ ∫ ω, classicalPressure N (U p N · ω) β ∂P)
        Filter.atTop (nhds (Φ_cl p))) :
    Filter.Tendsto Φ_cl Filter.atTop (nhds (remPressure β)) := by
  refine (classicalPressure_liminf_tendsto_remPressure hU hβ).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with p hp
  exact (hΦ p hp).liminf_eq

end

end Papers.arxiv_2505_02458
