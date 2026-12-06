module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo López-Rivera, "A uniform rate of
   convergence for the entropic potentials in the quadratic Euclidean setting",
   arXiv:2502.00084, https://arxiv.org/abs/2502.00084. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2502_00084.EnergyBounds
public import Papers.arxiv_2502_00084.Preliminaries

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.OptimalTransport.Coupling
import TauCeti.MeasureTheory.OptimalTransport.Entropic.Basic
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Section 2 $O(\varepsilon)$ Cost Suboptimality and Eq. (13) $L^2(\mu)$ Gradient Estimate

This module establishes a direct $O(\varepsilon)$ transport cost suboptimality bound
(`cost_suboptimality_le_mul_eps`) and Eq. (13) (`\label{eq:step_3_0}`) for the $L^2(\mu)$ gradient
error $\|\nabla \varphi_\varepsilon - \nabla \varphi_0\|_{L^2(\mu)}^2 \le C_1 \varepsilon$ under
standard Lean axioms.

Specifically, `cost_suboptimality_le_mul_eps` proves an Assumption-(A1) + $C^1$ $L$-Lipschitz-
gradient Brenier potential specialization of the cited Theorem 2.5 (`\label{thm:malamut-sylvestre}`,
Malamut–Sylvestre Theorem 3.7): rather than assuming $(2+\delta)$-moments and finite differential
entropies for arbitrary $\mu, \nu$, it assumes `SatisfiesAssumptionA1 V W μ ν α β`, finite second
moment of $\mu$, and a $C^1$ convex Brenier potential $\varphi_0$ with $L$-Lipschitz gradient
(without requiring Assumption (A3) on $\mu$, via Gaussian Gibbs comparison). This specialization
suffices for Eq. (13) and Theorems 1.2–1.3.

## Main declarations

* `Papers.arxiv_2502_00084.cost_suboptimality_le_mul_eps`: direct $O(\varepsilon)$ bound
  $\int \frac{1}{2}\|x-y\|^2\,d\pi_\varepsilon - \int \frac{1}{2}\|x-y\|^2\,d\pi_0 \le
  C_{\mathrm{MS}}\varepsilon$ valid for all $\varepsilon > 0$ under Assumption (A1), finite second
  moment of $\mu$, and $L$-Lipschitz gradient of $\varphi_0$, via grid cube quantization, Gaussian
  Gibbs comparison, and Donsker–Varadhan KL duality.
* `Papers.arxiv_2502_00084.integral_norm_gradient_entropic_sub_sq_le`: Eq. (13)
  (`\label{eq:step_3_0}`) combining Proposition 2.4 with `cost_suboptimality_le_mul_eps`.

## Source correspondence

* `main.tex`, Section 2:
  * Theorem 2.5 (`\label{thm:malamut-sylvestre}`, Assumption-(A1) + Lipschitz-gradient
    specialization): `cost_suboptimality_le_mul_eps`.
  * Eq. (13) (`\label{eq:step_3_0}`, $L^2(\mu)$ gradient convergence rate):
    `integral_norm_gradient_entropic_sub_sq_le`.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Gradient NNReal RealInnerProductSpace

namespace Papers.arxiv_2502_00084

/-! ### 1. Cube partition of `E` and geometric/measure properties -/

private def cubeSet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) (δ : ℝ) (k : Fin d → ℤ) : Set E :=
  {x : E | ∀ i : Fin d, (k i : ℝ) * δ ≤ b.repr x i ∧ b.repr x i < ((k i : ℝ) + 1) * δ}

private lemma cubeSet_measurable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) (δ : ℝ) (k : Fin d → ℤ) :
    MeasurableSet (cubeSet b δ k) := by
  have heq : cubeSet b δ k =
      ⋂ i : Fin d, (fun x : E ↦ b.repr x i) ⁻¹'
        Set.Ico ((k i : ℝ) * δ) (((k i : ℝ) + 1) * δ) := by
    ext x; simp [cubeSet]
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ ?_
  have hcont : Continuous (fun x : E ↦ b.repr x i) :=
    (EuclideanSpace.proj i).continuous.comp b.repr.continuous
  exact measurableSet_Ico.preimage hcont.measurable

private lemma cubeSet_pairwise_disjoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) {δ : ℝ} (hδ : 0 < δ) :
    Pairwise (Function.onFun Disjoint (cubeSet b δ)) := by
  intro k₁ k₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  have hdiff : ∃ i : Fin d, k₁ i ≠ k₂ i := by
    by_contra! hall; exact hne (funext hall)
  obtain ⟨i, hi⟩ := hdiff
  obtain ⟨h1l, h1u⟩ := hx₁ i
  obtain ⟨h2l, h2u⟩ := hx₂ i
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · have hle : (k₁ i : ℝ) + 1 ≤ k₂ i := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    have hmul : ((k₁ i : ℝ) + 1) * δ ≤ (k₂ i : ℝ) * δ := mul_le_mul_of_nonneg_right hle hδ.le
    linarith
  · have hle : (k₂ i : ℝ) + 1 ≤ k₁ i := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    have hmul : ((k₂ i : ℝ) + 1) * δ ≤ (k₁ i : ℝ) * δ := mul_le_mul_of_nonneg_right hle hδ.le
    linarith

private lemma cubeSet_iUnion_eq_univ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) {δ : ℝ} (hδ : 0 < δ) :
    (⋃ k : Fin d → ℤ, cubeSet b δ k) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  refine ⟨fun i ↦ ⌊b.repr x i / δ⌋, fun i ↦ ?_⟩
  have h1 : ((⌊b.repr x i / δ⌋ : ℤ) : ℝ) ≤ b.repr x i / δ := Int.floor_le _
  have h2 : b.repr x i / δ < ((⌊b.repr x i / δ⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  exact ⟨(le_div_iff₀ hδ).mp h1, (div_lt_iff₀ hδ).mp h2⟩

private lemma cubeSet_volume_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) {δ : ℝ} (hδ : 0 < δ) (k : Fin d → ℤ) :
    volume (cubeSet b δ k) = ENNReal.ofReal (δ ^ d) := by
  let S : Set (Fin d → ℝ) := Set.univ.pi fun i ↦ Set.Ico ((k i : ℝ) * δ) (((k i : ℝ) + 1) * δ)
  have hS_meas : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hpre : cubeSet b δ k = (fun x : E ↦ (b.repr x).ofLp) ⁻¹' S := by
    ext x; simp [cubeSet, S]
  have hmp : MeasurePreserving (fun x : E ↦ (b.repr x).ofLp)
      (volume : Measure E) (volume : Measure (Fin d → ℝ)) :=
    (PiLp.volume_preserving_ofLp (Fin d)).comp b.measurePreserving_repr
  rw [hpre, hmp.measure_preimage hS_meas.nullMeasurableSet]
  have hvol : volume S = ∏ i : Fin d, ENNReal.ofReal ((((k i : ℝ) + 1) * δ) - (k i : ℝ) * δ) :=
    Real.volume_pi_Ico
  rw [hvol]
  simp only [add_mul, one_mul, add_sub_cancel_left, Finset.prod_const, Finset.card_fin]
  exact (ENNReal.ofReal_pow hδ.le d).symm

private lemma cubeSet_measure_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {V : E → ℝ} {μ : Measure E} (hμ_dens : IsGibbsDensityMeasure V μ) (hV_meas : Measurable V)
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) {δ : ℝ} (hδ : 0 < δ) (k : Fin d → ℤ) :
    0 < μ (cubeSet b δ k) := by
  let U : Set E :=
    {x : E | ∀ i : Fin d, (k i : ℝ) * δ < b.repr x i ∧ b.repr x i < ((k i : ℝ) + 1) * δ}
  have hU_eq : U = ⋂ i : Fin d, (fun x : E ↦ b.repr x i) ⁻¹'
      Set.Ioo ((k i : ℝ) * δ) (((k i : ℝ) + 1) * δ) := by
    ext x; simp [U]
  have hU_open : IsOpen U := by
    rw [hU_eq]
    refine isOpen_iInter_of_finite fun i ↦ ?_
    have hcont : Continuous (fun x : E ↦ b.repr x i) :=
      (EuclideanSpace.proj i).continuous.comp b.repr.continuous
    exact isOpen_Ioo.preimage hcont
  let x₀ : E := b.repr.symm (WithLp.toLp 2 fun i : Fin d ↦ ((k i : ℝ) + (1 / 2 : ℝ)) * δ)
  have hx₀ : x₀ ∈ U := by
    intro i
    simp only [x₀, LinearIsometryEquiv.apply_symm_apply, WithLp.ofLp_toLp]
    constructor <;> linarith
  have hU_sub : U ⊆ cubeSet b δ k := fun x hx i ↦ ⟨(hx i).1.le, (hx i).2⟩
  exact (hμ_dens.measure_pos_of_isOpen hV_meas hU_open ⟨x₀, hx₀⟩).trans_le (measure_mono hU_sub)

private lemma cubeSet_norm_sub_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) {δ : ℝ} {k : Fin d → ℤ}
    {x x' : E} (hx : x ∈ cubeSet b δ k) (hx' : x' ∈ cubeSet b δ k) :
    ‖x - x'‖ ^ 2 ≤ (d : ℝ) * δ ^ 2 := by
  have hnorm_eq : ‖x - x'‖ ^ 2 = ∑ i : Fin d, (b.repr x i - b.repr x' i) ^ 2 := by
    rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [map_sub, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [hnorm_eq]
  have hterm : ∀ i : Fin d, (b.repr x i - b.repr x' i) ^ 2 ≤ δ ^ 2 := fun i ↦ by
    obtain ⟨hxl, hxu⟩ := hx i
    obtain ⟨hx'l, hx'u⟩ := hx' i
    have habs : |b.repr x i - b.repr x' i| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [← sq_abs (b.repr x i - b.repr x' i)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  calc ∑ i : Fin d, (b.repr x i - b.repr x' i) ^ 2
      ≤ ∑ _i : Fin d, δ ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (d : ℝ) * δ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

/-! ### 2. Quantized coupling cost gap and KL upper bound -/

private lemma integrable_potential_of_gibbs_entropy {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {W : E → ℝ} {ν : Measure E}
    (hν_dens : IsGibbsDensityMeasure W ν) (hW_meas : Measurable W)
    (hW_ent : SatisfiesAssumptionA3 W) :
    Integrable W ν ∧ ∫ y : E, W y ∂ν = ∫ y : E, W y * Real.exp (-W y) := by
  have hmeas : Measurable (fun y : E ↦ ENNReal.ofReal (Real.exp (-W y))) :=
    ENNReal.measurable_ofReal.comp hW_meas.neg.exp
  have hlt : ∀ᵐ y ∂volume, ENNReal.ofReal (Real.exp (-W y)) < ⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hWe := (satisfiesAssumptionA3_iff W).mp hW_ent
  have hν_wd := (isGibbsDensityMeasure_iff W ν).mp hν_dens
  have hW_int_ν : Integrable W ν := by
    rw [hν_wd, integrable_withDensity_iff_integrable_smul' hmeas hlt]
    exact hWe.congr (ae_of_all _ fun y ↦ by
      dsimp only
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm])
  have h_eq : ∫ y : E, W y ∂ν = ∫ y : E, W y * Real.exp (-W y) := by
    rw [hν_wd, integral_withDensity_eq_integral_toReal_smul hmeas hlt]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]
  exact ⟨hW_int_ν, h_eq⟩

private lemma kl_upper_and_cost_sub_of_cubes {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E]
    {V : E → ℝ} {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_dens : IsGibbsDensityMeasure V μ) (hV_meas : Measurable V)
    (hμ2 : TauCeti.HasFiniteMoment 2 μ) (hν2 : TauCeti.HasFiniteMoment 2 ν)
    {φ₀ : E → ℝ} (hconv : ConvexOn ℝ Set.univ φ₀) (hC1 : ContDiff ℝ 1 φ₀)
    {L : ℝ} (hL : 0 < L) (hlip : ∀ u v : E, ‖∇ φ₀ u - ∇ φ₀ v‖ ≤ L * ‖u - v‖)
    (hpush : HasLaw (∇ φ₀) ν μ) {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1) :
    ∃ σ : Measure (E × E), TauCeti.IsCoupling σ μ ν ∧
      (∫ z : E × E, ‖z.1 - z.2‖ ^ 2 / 2 ∂σ) -
          (∫ z : E × E, ‖z.1 - z.2‖ ^ 2 / 2 ∂(TauCeti.graphPlan (∇ φ₀) μ)) ≤
        (L * (Module.finrank ℝ E : ℝ) / 2) * ε ∧
      klDiv σ (μ.prod ν) ≤ ENNReal.ofReal
        (((Module.finrank ℝ E : ℝ) / 2) * Real.log (1 / ε) +
          (((Module.finrank ℝ E : ℝ) / 2) * Real.log (2 * Real.pi) +
            (Module.finrank ℝ E : ℝ) + ∫ x : E, ‖x‖ ^ 2 ∂μ)) ∧
      0 ≤ ((Module.finrank ℝ E : ℝ) / 2) * Real.log (1 / ε) +
        (((Module.finrank ℝ E : ℝ) / 2) * Real.log (2 * Real.pi) +
          (Module.finrank ℝ E : ℝ) + ∫ x : E, ‖x‖ ^ 2 ∂μ) := by
  let d : ℕ := Module.finrank ℝ E
  have hd_pos : 0 < d := Module.finrank_pos
  let b := stdOrthonormalBasis ℝ E
  let δ : ℝ := Real.sqrt ε
  have hδ : 0 < δ := Real.sqrt_pos.mpr hε
  have hδ_sq : δ ^ 2 = ε := Real.sq_sqrt hε.le
  let ι := Fin d → ℤ
  let Q : ι → Set E := cubeSet b δ
  have hQ_meas : ∀ k : ι, MeasurableSet (Q k) := cubeSet_measurable b δ
  have hQ_disj : Pairwise (Function.onFun Disjoint Q) := cubeSet_pairwise_disjoint b hδ
  have hQ_univ : (⋃ k : ι, Q k) = Set.univ := cubeSet_iUnion_eq_univ b hδ
  have hgrad₀_cont : Continuous (∇ φ₀) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hC1.continuous_fderiv one_ne_zero)
  have hgrad₀_meas : Measurable (∇ φ₀) := hgrad₀_cont.measurable
  let μk : ι → Measure E := fun k ↦ μ.restrict (Q k)
  let νk : ι → Measure E := fun k ↦ (μk k).map (∇ φ₀)
  let mk : ι → ℝ := fun k ↦ μ.real (Q k)
  have hμk_pos : ∀ k : ι, 0 < μ (Q k) := cubeSet_measure_pos hμ_dens hV_meas b hδ
  have hμk_ne_top : ∀ k : ι, μ (Q k) ≠ ⊤ := fun k ↦ measure_ne_top μ (Q k)
  have hmk_pos : ∀ k : ι, 0 < mk k := fun k ↦
    ENNReal.toReal_pos (hμk_pos k).ne' (hμk_ne_top k)
  have hmk_le_one : ∀ k : ι, mk k ≤ 1 := fun k ↦ by
    simp [mk]
  have hμk_eq_ofReal : ∀ k : ι, μ (Q k) = ENNReal.ofReal (mk k) := fun k ↦
    (ENNReal.ofReal_toReal (hμk_ne_top k)).symm
  let σk : ι → Measure (E × E) := fun k ↦ (μ (Q k))⁻¹ • (μk k).prod (νk k)
  let σ : Measure (E × E) := Measure.sum σk
  have hσ_coup : TauCeti.IsCoupling σ μ ν := by
    have hsum_μ : Measure.sum μk = μ := by
      rw [← Measure.restrict_iUnion hQ_disj hQ_meas, hQ_univ, Measure.restrict_univ]
    have hsum_ν : Measure.sum νk = ν := by
      ext s hs
      rw [Measure.sum_apply _ hs]
      simp_rw [νk, Measure.map_apply hgrad₀_meas hs]
      rw [← Measure.sum_apply _ (hs.preimage hgrad₀_meas), hsum_μ,
        ← Measure.map_apply hgrad₀_meas hs, hpush.map_eq]
    have hσk_coup : ∀ k : ι, TauCeti.IsCoupling (σk k) (μk k) (νk k) := fun k ↦ by
      have hνk_univ : νk k Set.univ = μ (Q k) := by
        rw [Measure.map_apply hgrad₀_meas MeasurableSet.univ, Set.preimage_univ,
          Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      have hμk_univ : μk k Set.univ = μ (Q k) := by
        rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      have hinv : (μ (Q k))⁻¹ * μ (Q k) = 1 :=
        ENNReal.inv_mul_cancel (hμk_pos k).ne' (hμk_ne_top k)
      refine ⟨?_, ?_⟩
      · change Measure.map Prod.fst (σk k) = μk k
        dsimp only [σk]
        rw [Measure.map_smul, Measure.map_fst_prod, hνk_univ, smul_smul, hinv, one_smul]
        exact measurable_fst.aemeasurable
      · change Measure.map Prod.snd (σk k) = νk k
        dsimp only [σk]
        rw [Measure.map_smul, Measure.map_snd_prod, hμk_univ, smul_smul, hinv, one_smul]
        exact measurable_snd.aemeasurable
    simpa [σ, hsum_μ, hsum_ν] using TauCeti.IsCoupling.sum hσk_coup
  have hcost_gap :
      (∫ z : E × E, ‖z.1 - z.2‖ ^ 2 / 2 ∂σ) -
          (∫ z : E × E, ‖z.1 - z.2‖ ^ 2 / 2 ∂(TauCeti.graphPlan (∇ φ₀) μ)) ≤
        (L * (d : ℝ) / 2) * ε := by
    obtain ⟨hfy_int, _, hfy_eq⟩ :=
      integral_fenchelYoung_eq_cost_sub hμ2 hν2 hconv hC1 hlip hpush hσ_coup
    rw [← hfy_eq]
    let ψ₀ : E → ℝ := fun y ↦
      (TauCeti.fenchelConjugate (innerₗ E) (fun w ↦ (φ₀ w : EReal)) y).toReal
    let F : E × E → ℝ := fun z ↦ φ₀ z.1 + ψ₀ z.2 - ⟪z.1, z.2⟫
    have hψ₀_meas : Measurable ψ₀ :=
      measurable_ereal_toReal.comp
        (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ _).measurable
    have hF_meas : Measurable F :=
      ((hC1.continuous.measurable.comp measurable_fst).add
        (hψ₀_meas.comp measurable_snd)).sub (continuous_fst.inner continuous_snd).measurable
    have hF_nn : ∀ z : E × E, z.2 ∈ Set.range (∇ φ₀) → 0 ≤ F z := fun z ⟨x', hx'⟩ ↦ by
      dsimp only [F, ψ₀]
      rw [← hx', fenchelConjugate_gradient_eq hconv hC1 x', EReal.toReal_coe]
      have hdesc := hconv.inner_gradient_sub_le ((hC1.differentiable one_ne_zero) x') z.1
      rw [inner_sub_right] at hdesc
      linarith [real_inner_comm (∇ φ₀ x') z.1, real_inner_comm (∇ φ₀ x') x']
    have hσ_range : ∀ᵐ z ∂σ, z.2 ∈ Set.range (∇ φ₀) := by
      have hrange_meas : MeasurableSet (Set.range (∇ φ₀)) := by
        rw [← Set.image_univ]; obtain ⟨K, hKc, hKu⟩ := isSigmaCompact_univ.image hgrad₀_cont
        rw [← hKu]; exact MeasurableSet.iUnion fun n ↦ (hKc n).isClosed.measurableSet
      have hν_range : ∀ᵐ y ∂ν, y ∈ Set.range (∇ φ₀) := by
        rw [← hpush.map_eq]
        exact (ae_map_iff hpush.aemeasurable hrange_meas).mpr
          (ae_of_all _ fun w ↦ Set.mem_range_self w)
      rw [ae_iff]
      have hmap : Measure.map Prod.snd σ = ν := hσ_coup.snd_eq
      change σ (Prod.snd ⁻¹' (Set.range (∇ φ₀))ᶜ) = 0
      rw [← Measure.map_apply measurable_snd hrange_meas.compl, hmap]
      exact ae_iff.mp hν_range
    have hofReal_F : ENNReal.ofReal (∫ z : E × E, F z ∂σ) =
        ∫⁻ z : E × E, ENNReal.ofReal (F z) ∂σ :=
      ofReal_integral_eq_lintegral_ofReal hfy_int (hσ_range.mono hF_nn)
    have hbound_lint : ∫⁻ z : E × E, ENNReal.ofReal (F z) ∂σ ≤
        ENNReal.ofReal ((L * (d : ℝ) / 2) * ε) := by
      rw [lintegral_sum_measure]
      have hk_le : ∀ k : ι, ∫⁻ z : E × E, ENNReal.ofReal (F z) ∂(σk k) ≤
          μ (Q k) * ENNReal.ofReal ((L * (d : ℝ) / 2) * ε) := fun k ↦ by
        dsimp only [σk]
        rw [lintegral_smul_measure, smul_eq_mul]
        have hprod_eq : ∫⁻ z : E × E, ENNReal.ofReal (F z) ∂((μk k).prod (νk k)) =
            ∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal (F (x, y)) ∂(νk k) ∂(μk k) :=
          lintegral_prod _ (ENNReal.measurable_ofReal.comp hF_meas).aemeasurable
        rw [hprod_eq]
        have hinner_le : ∀ x ∈ Q k, ∫⁻ y : E, ENNReal.ofReal (F (x, y)) ∂(νk k) ≤
            μ (Q k) * ENNReal.ofReal ((L * (d : ℝ) / 2) * ε) := fun x hx ↦ by
          have hmeas_y : Measurable (fun y : E ↦ ENNReal.ofReal (F (x, y))) :=
            ENNReal.measurable_ofReal.comp (hF_meas.comp (measurable_const.prodMk measurable_id))
          dsimp only [νk]
          rw [lintegral_map hmeas_y hgrad₀_meas]
          have hpt : ∀ x' ∈ Q k, ENNReal.ofReal (F (x, ∇ φ₀ x')) ≤
              ENNReal.ofReal ((L * (d : ℝ) / 2) * ε) := fun x' hx' ↦ by
            refine ENNReal.ofReal_le_ofReal ?_
            dsimp only [F, ψ₀]
            rw [fenchelConjugate_gradient_eq hconv hC1 x', EReal.toReal_coe]
            have hdesc := quadratic_upper_bound_of_lipschitz_gradient hC1 hlip x' x
            have hdist_sq := cubeSet_norm_sub_sq_le b hx hx'
            rw [hδ_sq] at hdist_sq
            have hL_half : 0 ≤ L / 2 := by positivity
            have hnorm_le := mul_le_mul_of_nonneg_left hdist_sq hL_half
            rw [inner_sub_right] at hdesc
            linarith [real_inner_comm (∇ φ₀ x') x, real_inner_comm (∇ φ₀ x') x']
          calc ∫⁻ x' : E, ENNReal.ofReal (F (x, ∇ φ₀ x')) ∂(μk k)
              = ∫⁻ x' in Q k, ENNReal.ofReal (F (x, ∇ φ₀ x')) ∂μ := rfl
            _ ≤ ∫⁻ _x' in Q k, ENNReal.ofReal ((L * (d : ℝ) / 2) * ε) ∂μ :=
                setLIntegral_mono_ae' (hQ_meas k) (ae_of_all _ hpt)
            _ = μ (Q k) * ENNReal.ofReal ((L * (d : ℝ) / 2) * ε) := by
                rw [setLIntegral_const, mul_comm]
        calc (μ (Q k))⁻¹ * ∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal (F (x, y)) ∂(νk k) ∂(μk k)
            ≤ (μ (Q k))⁻¹ *
                ∫⁻ _x in Q k, μ (Q k) * ENNReal.ofReal ((L * (d : ℝ) / 2) * ε) ∂μ :=
              mul_le_mul_of_nonneg_left
                (setLIntegral_mono_ae' (hQ_meas k) (ae_of_all _ hinner_le)) zero_le
          _ = (μ (Q k))⁻¹ * (μ (Q k) * (μ (Q k) * ENNReal.ofReal ((L * (d : ℝ) / 2) * ε))) := by
              rw [setLIntegral_const, mul_comm (μ (Q k) * _)]
          _ = ((μ (Q k))⁻¹ * μ (Q k)) * (μ (Q k) * ENNReal.ofReal ((L * (d : ℝ) / 2) * ε)) := by
              ring
          _ = μ (Q k) * ENNReal.ofReal ((L * (d : ℝ) / 2) * ε) := by
              rw [ENNReal.inv_mul_cancel (hμk_pos k).ne' (hμk_ne_top k), one_mul]
      calc ∑' k : ι, ∫⁻ z : E × E, ENNReal.ofReal (F z) ∂(σk k)
          ≤ ∑' k : ι, μ (Q k) * ENNReal.ofReal ((L * (d : ℝ) / 2) * ε) :=
            tsum_le_tsum hk_le
        _ = (∑' k : ι, μ (Q k)) * ENNReal.ofReal ((L * (d : ℝ) / 2) * ε) := ENNReal.tsum_mul_right
        _ = ENNReal.ofReal ((L * (d : ℝ) / 2) * ε) := by
            rw [← measure_iUnion hQ_disj hQ_meas, hQ_univ, measure_univ, one_mul]
    rw [← hofReal_F] at hbound_lint
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbound_lint
  let qk : ι → E → ℝ≥0∞ := fun k ↦ (νk k).rnDeriv ν
  let gk : ι → E → ℝ≥0∞ := fun k y ↦ min (qk k y) 1
  have hνk_le_ν : ∀ k : ι, νk k ≤ ν := fun k ↦ Measure.le_iff.mpr fun s hs ↦ by
    dsimp only [νk]
    rw [← hpush.map_eq, Measure.map_apply hgrad₀_meas hs, Measure.map_apply hgrad₀_meas hs]
    exact Measure.restrict_le_self _
  have hgk_meas : ∀ k : ι, Measurable (gk k) := fun k ↦
    (Measure.measurable_rnDeriv (νk k) ν).min measurable_const
  have hgk_ae : ∀ k : ι, gk k =ᵐ[ν] qk k := fun k ↦ by
    filter_upwards [Measure.rnDeriv_le_one_of_le (hνk_le_ν k)] with y hy
    exact min_eq_left hy
  have hgk_le_one : ∀ k : ι, ∀ y : E, gk k y ≤ 1 := fun k y ↦ min_le_right _ _
  let fk : ι → E × E → ℝ≥0∞ := fun k z ↦
    Set.indicator (Q k) (fun _ ↦ (μ (Q k))⁻¹) z.1 * gk k z.2
  have hfk_meas : ∀ k : ι, Measurable (fk k) := fun k ↦
    ((measurable_const.indicator (hQ_meas k)).comp measurable_fst).mul
      ((hgk_meas k).comp measurable_snd)
  let dens : E × E → ℝ≥0∞ := fun z ↦ ∑' k : ι, fk k z
  have hdens_meas : Measurable dens := Measurable.tsum hfk_meas
  have hσ_eq_withDensity : σ = (μ.prod ν).withDensity dens := by
    have hdens_eq : dens = ∑' k : ι, fk k := by
      ext z
      dsimp only [dens]
      exact (Pi.tsum_apply (Pi.summable.2 fun _ ↦ CompleteLattice.summable)).symm
    dsimp only [σ]
    rw [hdens_eq, withDensity_tsum hfk_meas]
    have hσk_eq : ∀ k : ι, σk k = (μ.prod ν).withDensity (fk k) := fun k ↦ by
      have hνk_wd : νk k = ν.withDensity (gk k) := by
        rw [withDensity_congr_ae (hgk_ae k)]
        exact (Measure.withDensity_rnDeriv_eq (νk k) ν
          (Measure.absolutelyContinuous_of_le (hνk_le_ν k))).symm
      refine Measure.ext fun s hs ↦ ?_
      dsimp only [σk]
      rw [smul_apply, smul_eq_mul, Measure.prod_apply hs, hνk_wd]
      rw [withDensity_apply _ hs, ← lintegral_indicator hs,
        lintegral_prod _ ((hfk_meas k).indicator hs).aemeasurable]
      have hsub_meas : Measurable (fun x : E ↦ (ν.withDensity (gk k)) (Prod.mk x ⁻¹' s)) := by
        have heq : (fun x : E ↦ (ν.withDensity (gk k)) (Prod.mk x ⁻¹' s)) =
            fun x ↦ ∫⁻ y : E, s.indicator (fun z : E × E ↦ gk k z.2) (x, y) ∂ν := by
          ext x
          rw [withDensity_apply _ (hs.preimage measurable_prodMk_left),
            ← lintegral_indicator (hs.preimage measurable_prodMk_left)]
          refine lintegral_congr fun y ↦ ?_
          by_cases hy : (x, y) ∈ s
          · have hy' : y ∈ Prod.mk x ⁻¹' s := hy
            rw [Set.indicator_of_mem hy', Set.indicator_of_mem hy]
          · have hy' : y ∉ Prod.mk x ⁻¹' s := hy
            rw [Set.indicator_of_notMem hy', Set.indicator_of_notMem hy]
        rw [heq]
        exact (((hgk_meas k).comp measurable_snd).indicator hs).lintegral_prod_right'
      have hpull : (μ (Q k))⁻¹ * ∫⁻ x : E,
          (ν.withDensity (gk k)) (Prod.mk x ⁻¹' s) ∂(μk k) =
          ∫⁻ x : E, (μ (Q k))⁻¹ *
            ((ν.withDensity (gk k)) (Prod.mk x ⁻¹' s)) ∂(μk k) :=
        (lintegral_const_mul _ hsub_meas).symm
      rw [hpull]
      change ∫⁻ x in Q k, (μ (Q k))⁻¹ * ((ν.withDensity (gk k)) (Prod.mk x ⁻¹' s)) ∂μ =
        ∫⁻ x : E, ∫⁻ y : E, s.indicator (fk k) (x, y) ∂ν ∂μ
      rw [← lintegral_indicator (hQ_meas k)]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ Q k
      · have hsx : MeasurableSet (Prod.mk x ⁻¹' s) := hs.preimage measurable_prodMk_left
        rw [Set.indicator_of_mem hx, withDensity_apply _ hsx, ← lintegral_indicator hsx,
          ← lintegral_const_mul _ ((hgk_meas k).indicator hsx)]
        refine lintegral_congr fun y ↦ ?_
        by_cases hy : (x, y) ∈ s
        · have hy' : y ∈ Prod.mk x ⁻¹' s := hy
          rw [Set.indicator_of_mem hy', Set.indicator_of_mem hy]
          dsimp only [fk]
          rw [Set.indicator_of_mem hx]
        · have hy' : y ∉ Prod.mk x ⁻¹' s := hy
          rw [Set.indicator_of_notMem hy', Set.indicator_of_notMem hy, mul_zero]
      · rw [Set.indicator_of_notMem hx]
        symm
        calc ∫⁻ y : E, s.indicator (fk k) (x, y) ∂ν
            = ∫⁻ _y : E, (0 : ℝ≥0∞) ∂ν := lintegral_congr fun y ↦ by
              by_cases hy : (x, y) ∈ s
              · rw [Set.indicator_of_mem hy]
                dsimp only [fk]
                rw [Set.indicator_of_notMem hx, zero_mul]
              · exact Set.indicator_of_notMem hy _
          _ = 0 := lintegral_zero
    rw [show σk = fun k ↦ (μ.prod ν).withDensity (fk k) from funext hσk_eq]
  have : IsProbabilityMeasure σ := hσ_coup.isProbabilityMeasure
  have hkl_le : klDiv σ (μ.prod ν) ≤ ENNReal.ofReal
      (((d : ℝ) / 2) * Real.log (1 / ε) +
        (((d : ℝ) / 2) * Real.log (2 * Real.pi) + (d : ℝ) + ∫ x : E, ‖x‖ ^ 2 ∂μ)) ∧
      0 ≤ ((d : ℝ) / 2) * Real.log (1 / ε) +
        (((d : ℝ) / 2) * Real.log (2 * Real.pi) + (d : ℝ) + ∫ x : E, ‖x‖ ^ 2 ∂μ) := by
    have hσ_ac : σ ≪ μ.prod ν := by
      rw [hσ_eq_withDensity]; exact withDensity_absolutelyContinuous _ _
    have hrn : σ.rnDeriv (μ.prod ν) =ᵐ[μ.prod ν] dens := by
      rw [hσ_eq_withDensity]; exact Measure.rnDeriv_withDensity (μ.prod ν) hdens_meas
    rw [klDiv_eq_lintegral_klFun_of_ac hσ_ac]
    have hkl_congr : ∫⁻ z : E × E, ENNReal.ofReal (klFun (σ.rnDeriv (μ.prod ν) z).toReal)
        ∂(μ.prod ν) = ∫⁻ z : E × E, ENNReal.ofReal (klFun (dens z).toReal) ∂(μ.prod ν) :=
      lintegral_congr_ae (hrn.mono fun z hz ↦ by dsimp only; rw [hz])
    rw [hkl_congr]
    let Qprod : ι → Set (E × E) := fun k ↦ Q k ×ˢ Set.univ
    have hQp_meas : ∀ k : ι, MeasurableSet (Qprod k) := fun k ↦ (hQ_meas k).prod MeasurableSet.univ
    have hQp_disj : Pairwise (Function.onFun Disjoint Qprod) := fun k₁ k₂ hne ↦ by
      rw [Function.onFun, Set.disjoint_left]
      intro z hz₁ hz₂
      exact Set.disjoint_left.mp (hQ_disj hne) hz₁.1 hz₂.1
    have hQp_univ : (⋃ k : ι, Qprod k) = Set.univ := by
      ext z; simp only [Qprod, Set.mem_iUnion, Set.mem_prod, Set.mem_univ, and_true, iff_true]
      have hz : z.1 ∈ ⋃ k : ι, Q k := hQ_univ ▸ Set.mem_univ z.1
      simpa [Set.mem_iUnion] using hz
    rw [← setLIntegral_univ, ← hQp_univ, lintegral_iUnion hQp_meas hQp_disj]
    have hkl_block : ∀ k : ι,
        ∫⁻ z in Qprod k, ENNReal.ofReal (klFun (dens z).toReal) ∂(μ.prod ν) ≤
          ENNReal.ofReal (-(mk k * Real.log (mk k))) := fun k ↦ by
      let rk : E → ℝ := fun y ↦ (gk k y).toReal
      have hrk_meas : Measurable rk := ENNReal.measurable_toReal.comp (hgk_meas k)
      have hrk_nn : ∀ y : E, 0 ≤ rk y := fun _ ↦ ENNReal.toReal_nonneg
      have hrk_le : ∀ y : E, rk y ≤ 1 := fun y ↦
        (ENNReal.toReal_mono ENNReal.one_ne_top (hgk_le_one k y)).trans_eq ENNReal.toReal_one
      have hrk_int : Integrable rk ν :=
        (integrable_const (1 : ℝ)).mono' hrk_meas.aestronglyMeasurable
          (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (hrk_nn y)]; exact hrk_le y)
      have hνk_wd : νk k = ν.withDensity (gk k) := by
        rw [withDensity_congr_ae (hgk_ae k)]
        exact (Measure.withDensity_rnDeriv_eq (νk k) ν
          (Measure.absolutelyContinuous_of_le (hνk_le_ν k))).symm
      have hrk_int_eq : ∫ y : E, rk y ∂ν = mk k := by
        have h1 : ∫⁻ y : E, gk k y ∂ν = μ (Q k) := by
          have h2 : (ν.withDensity (gk k)) Set.univ = νk k Set.univ := by rw [hνk_wd]
          dsimp only [νk] at h2
          rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
            Measure.map_apply hgrad₀_meas MeasurableSet.univ, Set.preimage_univ,
            Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at h2
          exact h2
        have hof : ENNReal.ofReal (∫ y : E, rk y ∂ν) = ∫⁻ y : E, ENNReal.ofReal (rk y) ∂ν :=
          ofReal_integral_eq_lintegral_ofReal hrk_int (ae_of_all _ hrk_nn)
        have hcongr : ∫⁻ y : E, ENNReal.ofReal (rk y) ∂ν = ∫⁻ y : E, gk k y ∂ν := by
          refine lintegral_congr fun y ↦ ENNReal.ofReal_toReal ?_
          exact ne_of_lt ((hgk_le_one k y).trans_lt ENNReal.one_lt_top)
        rw [hcongr, h1, hμk_eq_ofReal k] at hof
        exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hrk_nn) (hmk_pos k).le).mp hof
      have hdens_on : ∀ z ∈ Qprod k, (dens z).toReal = (mk k)⁻¹ * rk z.2 := fun z hz ↦ by
        have hd_eq : dens z = fk k z := by
          refine tsum_eq_single k fun j hjk ↦ ?_
          have hnot : z.1 ∉ Q j := Set.disjoint_left.mp (hQ_disj hjk.symm) hz.1
          simp [fk, Set.indicator_of_notMem hnot]
        rw [hd_eq]
        dsimp only [fk]
        rw [Set.indicator_of_mem hz.1, ENNReal.toReal_mul, hμk_eq_ofReal k,
          ENNReal.toReal_inv, ENNReal.toReal_ofReal (hmk_pos k).le]
      have hcongr_set : ∫⁻ z in Qprod k, ENNReal.ofReal (klFun (dens z).toReal) ∂(μ.prod ν) =
          ∫⁻ z in Qprod k, ENNReal.ofReal (klFun ((mk k)⁻¹ * rk z.2)) ∂(μ.prod ν) := by
        refine setLIntegral_congr_fun (hQp_meas k) fun z hz ↦ ?_
        rw [hdens_on z hz]
      rw [hcongr_set, show (μ.prod ν).restrict (Qprod k) = (μ.restrict (Q k)).prod ν from
        (Measure.restrict_prod_eq_prod_univ (Q k)).symm]
      let B : ℝ := max 1 (klFun (mk k)⁻¹)
      have hkl_int : Integrable (fun z : E × E ↦ klFun ((mk k)⁻¹ * rk z.2))
          ((μ.restrict (Q k)).prod ν) := by
        have : IsFiniteMeasure (μ.restrict (Q k)) := inferInstance
        have hm : Measurable (fun z : E × E ↦ klFun ((mk k)⁻¹ * rk z.2)) :=
          continuous_klFun.measurable.comp (measurable_const.mul (hrk_meas.comp measurable_snd))
        refine (integrable_const B).mono' hm.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
        have ht_nn : 0 ≤ (mk k)⁻¹ * rk z.2 := mul_nonneg (inv_nonneg.mpr (hmk_pos k).le) (hrk_nn _)
        have ht_le : (mk k)⁻¹ * rk z.2 ≤ (mk k)⁻¹ := by
          simpa using mul_le_mul_of_nonneg_left (hrk_le z.2) (inv_nonneg.mpr (hmk_pos k).le)
        rw [Real.norm_of_nonneg (klFun_nonneg ht_nn)]
        have hconv_seg := convexOn_klFun.2 (Set.mem_Ici.mpr (le_refl 0))
          (Set.mem_Ici.mpr (inv_nonneg.mpr (hmk_pos k).le))
          (sub_nonneg.mpr (hrk_le z.2)) (hrk_nn z.2) (by ring)
        have hpt_eq : (1 - rk z.2) • (0 : ℝ) + rk z.2 • (mk k)⁻¹ = (mk k)⁻¹ * rk z.2 := by
          simp [smul_eq_mul, mul_comm]
        rw [hpt_eq, smul_eq_mul, smul_eq_mul, klFun_zero] at hconv_seg
        have hbd1 : (1 - rk z.2) * 1 + rk z.2 * klFun (mk k)⁻¹ ≤ B := by
          have h1 : (1 : ℝ) ≤ B := le_max_left _ _
          have h2 : klFun (mk k)⁻¹ ≤ B := le_max_right _ _
          nlinarith [sub_nonneg.mpr (hrk_le z.2), hrk_nn z.2]
        exact hconv_seg.trans hbd1
      rw [← ofReal_integral_eq_lintegral_ofReal hkl_int
        (ae_of_all _ fun z ↦ klFun_nonneg (mul_nonneg (inv_nonneg.mpr (hmk_pos k).le) (hrk_nn _)))]
      refine ENNReal.ofReal_le_ofReal ?_
      let rhsFn : E × E → ℝ := fun z ↦
        ((mk k)⁻¹ * Real.log (mk k)⁻¹) * rk z.2 + (1 - (mk k)⁻¹ * rk z.2)
      have hrhs_int : Integrable rhsFn ((μ.restrict (Q k)).prod ν) := by
        have : IsFiniteMeasure (μ.restrict (Q k)) := inferInstance
        have hr_prod : Integrable (fun z : E × E ↦ rk z.2) ((μ.restrict (Q k)).prod ν) :=
          hrk_int.comp_snd (μ.restrict (Q k))
        exact (hr_prod.const_mul _).add ((integrable_const (1 : ℝ)).sub (hr_prod.const_mul _))
      have hpt_le : ∀ z : E × E, klFun ((mk k)⁻¹ * rk z.2) ≤ rhsFn z := fun z ↦ by
        rw [klFun_apply]
        dsimp only [rhsFn]
        rcases eq_or_lt_of_le (hrk_nn z.2) with hr0 | hr_pos
        · simp [← hr0]
        · have hlog_mul : Real.log ((mk k)⁻¹ * rk z.2) =
              Real.log (mk k)⁻¹ + Real.log (rk z.2) :=
            Real.log_mul (inv_pos.mpr (hmk_pos k)).ne' hr_pos.ne'
          have hlog_le : Real.log (rk z.2) ≤ 0 := Real.log_nonpos hr_pos.le (hrk_le z.2)
          have hnn : 0 ≤ (mk k)⁻¹ * rk z.2 := mul_nonneg (inv_pos.mpr (hmk_pos k)).le hr_pos.le
          have hmul : (mk k)⁻¹ * rk z.2 * Real.log (rk z.2) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hnn hlog_le
          rw [hlog_mul]
          linarith
      have hrhs_eq : ∫ z : E × E, rhsFn z ∂((μ.restrict (Q k)).prod ν) =
          -(mk k * Real.log (mk k)) := by
        have : IsFiniteMeasure (μ.restrict (Q k)) := inferInstance
        have hr_prod : Integrable (fun z : E × E ↦ rk z.2) ((μ.restrict (Q k)).prod ν) :=
          hrk_int.comp_snd (μ.restrict (Q k))
        have hr_int_prod : ∫ z : E × E, rk z.2 ∂((μ.restrict (Q k)).prod ν) = mk k * mk k := by
          have hmul := integral_prod_mul (μ := μ.restrict (Q k)) (ν := ν) (fun _ : E ↦ (1 : ℝ)) rk
          simp only [one_mul, integral_const, smul_eq_mul, mul_one] at hmul
          have hm_univ : (μ.restrict (Q k)).real Set.univ = mk k := by
            simp [mk, measureReal_def]
          rw [hmul, hm_univ, hrk_int_eq]
        have h1_int_prod : ∫ _z : E × E, (1 : ℝ) ∂((μ.restrict (Q k)).prod ν) = mk k := by
          rw [integral_const, smul_eq_mul, mul_one, measureReal_def, ← Set.univ_prod_univ,
            Measure.prod_prod, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
            measure_univ, mul_one, ← measureReal_def]
        have hsub_int : Integrable (fun z : E × E ↦ 1 - (mk k)⁻¹ * rk z.2)
            ((μ.restrict (Q k)).prod ν) :=
          (integrable_const (1 : ℝ)).sub (hr_prod.const_mul _)
        have hmul_int : Integrable (fun z : E × E ↦ (mk k)⁻¹ * Real.log (mk k)⁻¹ * rk z.2)
            ((μ.restrict (Q k)).prod ν) :=
          hr_prod.const_mul _
        have h_add_rw : ∫ z : E × E,
              ((mk k)⁻¹ * Real.log (mk k)⁻¹ * rk z.2 + (1 - (mk k)⁻¹ * rk z.2))
              ∂((μ.restrict (Q k)).prod ν) =
            (∫ z : E × E, (mk k)⁻¹ * Real.log (mk k)⁻¹ * rk z.2 ∂((μ.restrict (Q k)).prod ν)) +
              (∫ z : E × E, (1 - (mk k)⁻¹ * rk z.2) ∂((μ.restrict (Q k)).prod ν)) :=
          integral_add hmul_int hsub_int
        have h_sub_rw : ∫ z : E × E, (1 - (mk k)⁻¹ * rk z.2) ∂((μ.restrict (Q k)).prod ν) =
            (∫ _z : E × E, (1 : ℝ) ∂((μ.restrict (Q k)).prod ν)) -
              ∫ z : E × E, (mk k)⁻¹ * rk z.2 ∂((μ.restrict (Q k)).prod ν) :=
          integral_sub (integrable_const (1 : ℝ)) (hr_prod.const_mul _)
        calc ∫ z : E × E, rhsFn z ∂((μ.restrict (Q k)).prod ν)
            = ((mk k)⁻¹ * Real.log (mk k)⁻¹) *
                ∫ z : E × E, rk z.2 ∂((μ.restrict (Q k)).prod ν) +
                ((∫ _z : E × E, (1 : ℝ) ∂((μ.restrict (Q k)).prod ν)) -
                  (mk k)⁻¹ * ∫ z : E × E, rk z.2 ∂((μ.restrict (Q k)).prod ν)) := by
              dsimp only [rhsFn]
              rw [h_add_rw, h_sub_rw, integral_const_mul, integral_const_mul]
          _ = ((mk k)⁻¹ * Real.log (mk k)⁻¹) * (mk k * mk k) +
                (mk k - (mk k)⁻¹ * (mk k * mk k)) := by rw [hr_int_prod, h1_int_prod]
          _ = -(mk k * Real.log (mk k)) := by
              rw [Real.log_inv]
              field_simp [(hmk_pos k).ne']
              ring
      exact (integral_mono hkl_int hrhs_int hpt_le).trans_eq hrhs_eq
    let γ : Measure E := stdGaussian E
    have hγ_dens : IsGibbsDensityMeasure
        (fun x : E ↦ ‖x‖ ^ 2 / 2 + ((d : ℝ) / 2) * Real.log (2 * Real.pi)) γ := by
      rw [isGibbsDensityMeasure_iff, show γ = stdGaussian E from rfl,
        TauCeti.Probability.stdGaussian_eq_withDensity_norm E]
      congr 1 with x
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      have hpow : Real.exp (-(((d : ℝ) / 2) * Real.log (2 * Real.pi))) =
          (2 * Real.pi) ^ (-(d : ℝ) / 2) := by
        rw [Real.rpow_def_of_pos h2pi]; ring_nf
      rw [neg_add, Real.exp_add, hpow, mul_comm, show -(‖x‖ ^ 2 / 2) = -‖x‖ ^ 2 / 2 by ring]
    have hVγ_meas :
        Measurable (fun x : E ↦ ‖x‖ ^ 2 / 2 + ((d : ℝ) / 2) * Real.log (2 * Real.pi)) :=
      ((continuous_norm.pow 2).div_const 2).add continuous_const |>.measurable
    let ck : ι → ℝ := fun k ↦ γ.real (Q k)
    have hγ_pos : ∀ k : ι, 0 < γ (Q k) := cubeSet_measure_pos hγ_dens hVγ_meas b hδ
    have hck_pos : ∀ k : ι, 0 < ck k := fun k ↦
      ENNReal.toReal_pos (hγ_pos k).ne' (measure_ne_top γ (Q k))
    have hμ_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ := by
      simpa using hμ2.memLp_id.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    let Aconst : ℝ := ((d : ℝ) / 2) * Real.log (1 / ε) + ((d : ℝ) / 2) * Real.log (2 * Real.pi) +
      (d : ℝ)
    have hlog_ck_bd : ∀ k : ι, -(mk k * Real.log (mk k)) ≤
        mk k * Aconst + (∫ x in Q k, ‖x‖ ^ 2 ∂μ) + (ck k - mk k) := fun k ↦ by
      have hgibbs_nn : 0 ≤ ck k * klFun (mk k / ck k) :=
        mul_nonneg (hck_pos k).le (klFun_nonneg (div_nonneg (hmk_pos k).le (hck_pos k).le))
      rw [klFun_apply] at hgibbs_nn
      have hmul_kl : ck k * ((mk k / ck k) * Real.log (mk k / ck k) + 1 - mk k / ck k) =
          mk k * (Real.log (mk k) - Real.log (ck k)) + (ck k - mk k) := by
        rw [Real.log_div (hmk_pos k).ne' (hck_pos k).ne']
        field_simp [(hck_pos k).ne']
        ring
      rw [hmul_kl] at hgibbs_nn
      have hstep1 : -(mk k * Real.log (mk k)) ≤ mk k * (-Real.log (ck k)) + (ck k - mk k) := by
        linarith
      have hck_lower : ∀ x' ∈ Q k,
          ENNReal.ofReal (δ ^ d * ((2 * Real.pi) ^ (-(d : ℝ) / 2) *
            Real.exp (-‖x'‖ ^ 2 - (d : ℝ)))) ≤ γ (Q k) := fun x' hx' ↦ by
        rw [show γ = stdGaussian E from rfl, TauCeti.Probability.stdGaussian_eq_withDensity_norm E,
          withDensity_apply _ (hQ_meas k)]
        have hvol_mul :
            ENNReal.ofReal (δ ^ d * ((2 * Real.pi) ^ (-(d : ℝ) / 2) *
              Real.exp (-‖x'‖ ^ 2 - (d : ℝ)))) =
            volume (Q k) * ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ) / 2) *
              Real.exp (-‖x'‖ ^ 2 - (d : ℝ))) := by
          rw [cubeSet_volume_eq b hδ k, ENNReal.ofReal_mul (pow_pos hδ d).le]
        rw [hvol_mul, mul_comm (volume (Q k)), ← setLIntegral_const (Q k)]
        refine setLIntegral_mono' (hQ_meas k) fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hdist := cubeSet_norm_sub_sq_le b hx hx'
        rw [hδ_sq] at hdist
        have hsq : ‖x‖ ^ 2 ≤ 2 * ‖x'‖ ^ 2 + 2 * ‖x - x'‖ ^ 2 := by
          have h1 : ‖x‖ ≤ ‖x'‖ + ‖x - x'‖ := by simpa using norm_add_le x' (x - x')
          have h2 : ‖x‖ ^ 2 ≤ (‖x'‖ + ‖x - x'‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
          nlinarith [sq_nonneg (‖x'‖ - ‖x - x'‖)]
        have hd_mul : (d : ℝ) * ε ≤ (d : ℝ) :=
          mul_le_of_le_one_right (Nat.cast_nonneg d) hε_le
        linarith
      have hneg_log_le : ∀ x' ∈ Q k, -Real.log (ck k) ≤ Aconst + ‖x'‖ ^ 2 := fun x' hx' ↦ by
        have hmono := ENNReal.toReal_mono (measure_ne_top γ (Q k)) (hck_lower x' hx')
        rw [ENNReal.toReal_ofReal (by positivity)] at hmono
        have hck_eq : (γ (Q k)).toReal = ck k := (measureReal_def γ (Q k)).symm
        rw [hck_eq] at hmono
        have hlog := Real.log_le_log (by positivity) hmono
        have hlog_lhs : Real.log (δ ^ d * ((2 * Real.pi) ^ (-(d : ℝ) / 2) *
            Real.exp (-‖x'‖ ^ 2 - (d : ℝ)))) = -(Aconst + ‖x'‖ ^ 2) := by
          have hδ_pos : 0 < δ ^ d := pow_pos hδ d
          have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
          rw [Real.log_mul hδ_pos.ne' (by positivity),
            Real.log_mul (Real.rpow_pos_of_pos h2pi_pos _).ne' (Real.exp_pos _).ne',
            Real.log_pow, Real.log_rpow h2pi_pos, Real.log_exp]
          have hsqrt : Real.log δ = (1 / 2 : ℝ) * Real.log ε := by
            dsimp only [δ]; rw [Real.sqrt_eq_rpow, Real.log_rpow hε]
          have hlog_inv : Real.log (1 / ε) = -Real.log ε := by
            rw [Real.log_div one_ne_zero hε.ne', Real.log_one, zero_sub]
          dsimp only [Aconst]
          rw [hsqrt, hlog_inv]
          ring
        rw [hlog_lhs] at hlog
        linarith
      have hint_set : mk k * (-Real.log (ck k)) ≤ mk k * Aconst + ∫ x in Q k, ‖x‖ ^ 2 ∂μ := by
        have h1 : IntegrableOn (fun _ : E ↦ -Real.log (ck k)) (Q k) μ :=
          integrableOn_const (hs := (measure_lt_top μ (Q k)).ne)
        have h2 : IntegrableOn (fun x : E ↦ Aconst + ‖x‖ ^ 2) (Q k) μ :=
          (integrableOn_const (hs := (measure_lt_top μ (Q k)).ne)).add hμ_sq.integrableOn
        have hmono := setIntegral_mono_on h1 h2 (hQ_meas k) hneg_log_le
        have hlhs : ∫ _x in Q k, -Real.log (ck k) ∂μ = mk k * (-Real.log (ck k)) := by
          rw [setIntegral_const, smul_eq_mul]
        have hrhs : ∫ x in Q k, (Aconst + ‖x‖ ^ 2) ∂μ =
            mk k * Aconst + ∫ x in Q k, ‖x‖ ^ 2 ∂μ := by
          rw [integral_add (integrableOn_const (hs := (measure_lt_top μ (Q k)).ne))
              hμ_sq.integrableOn,
            setIntegral_const, smul_eq_mul]
        linarith
      linarith
    have hnn_kl : ∀ k : ι, 0 ≤ -(mk k * Real.log (mk k)) := fun k ↦ by
      have hlog : Real.log (mk k) ≤ 0 := Real.log_nonpos (hmk_pos k).le (hmk_le_one k)
      nlinarith [hmk_pos k]
    let bk : ι → ℝ := fun k ↦ mk k * Aconst + (∫ x in Q k, ‖x‖ ^ 2 ∂μ) + (ck k - mk k)
    have hsum_mk : HasSum mk 1 := by
      have hs := hasSum_integral_iUnion hQ_meas hQ_disj
        (integrable_const (1 : ℝ) : IntegrableOn _ _ μ)
      have hterm : (fun n : ι ↦ ∫ _x in Q n, (1 : ℝ) ∂μ) = mk := funext fun n ↦ by
        simp [mk, measureReal_def]
      have huniv1 : ∫ _x in ⋃ k : ι, Q k, (1 : ℝ) ∂μ = 1 := by
        rw [hQ_univ, Measure.restrict_univ, integral_const, probReal_univ, one_smul]
      rwa [hterm, huniv1] at hs
    have hsum_ck : HasSum ck 1 := by
      have hs := hasSum_integral_iUnion hQ_meas hQ_disj
        (integrable_const (1 : ℝ) : IntegrableOn _ _ γ)
      have hterm : (fun n : ι ↦ ∫ _x in Q n, (1 : ℝ) ∂γ) = ck := funext fun n ↦ by
        simp [ck, measureReal_def]
      have huniv1 : ∫ _x in ⋃ k : ι, Q k, (1 : ℝ) ∂γ = 1 := by
        rw [hQ_univ, Measure.restrict_univ, integral_const, probReal_univ, one_smul]
      rwa [hterm, huniv1] at hs
    have hsum_sq : HasSum (fun k : ι ↦ ∫ x in Q k, ‖x‖ ^ 2 ∂μ) (∫ x : E, ‖x‖ ^ 2 ∂μ) := by
      have hs := hasSum_integral_iUnion hQ_meas hQ_disj hμ_sq.integrableOn
      simpa [hQ_univ] using hs
    have hsum_bk : HasSum bk (Aconst + ∫ x : E, ‖x‖ ^ 2 ∂μ) := by
      have h1 : HasSum (fun k : ι ↦ mk k * Aconst + ∫ x in Q k, ‖x‖ ^ 2 ∂μ)
          (Aconst + ∫ x : E, ‖x‖ ^ 2 ∂μ) := by
        simpa [one_mul] using (hsum_mk.mul_right Aconst).add hsum_sq
      have h2 : HasSum (fun k : ι ↦ ck k - mk k) (0 : ℝ) := by
        simpa using hsum_ck.sub hsum_mk
      simpa [bk] using h1.add h2
    have hA_eq : Aconst + ∫ x : E, ‖x‖ ^ 2 ∂μ =
        ((d : ℝ) / 2) * Real.log (1 / ε) +
          (((d : ℝ) / 2) * Real.log (2 * Real.pi) + (d : ℝ) + ∫ x : E, ‖x‖ ^ 2 ∂μ) := by
      dsimp only [Aconst]; ring
    refine ⟨?_, ?_⟩
    · calc ∑' k : ι, ∫⁻ z in Qprod k, ENNReal.ofReal (klFun (dens z).toReal) ∂(μ.prod ν)
          ≤ ∑' k : ι, ENNReal.ofReal (-(mk k * Real.log (mk k))) := tsum_le_tsum hkl_block
        _ ≤ ∑' k : ι, ENNReal.ofReal (bk k) :=
            tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal (hlog_ck_bd k)
        _ = ENNReal.ofReal (∑' k : ι, bk k) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (hnn_kl k).trans (hlog_ck_bd k))
              hsum_bk.summable).symm
        _ = ENNReal.ofReal (((d : ℝ) / 2) * Real.log (1 / ε) +
              (((d : ℝ) / 2) * Real.log (2 * Real.pi) + (d : ℝ) + ∫ x : E, ‖x‖ ^ 2 ∂μ)) := by
            rw [hsum_bk.tsum_eq, hA_eq]
    · rw [← hA_eq, ← hsum_bk.tsum_eq]
      exact tsum_nonneg fun k ↦ (hnn_kl k).trans (hlog_ck_bd k)
  exact ⟨σ, hσ_coup, hcost_gap, hkl_le.1, hkl_le.2⟩

/-! ### 3. Donsker–Varadhan KL lower bound and `cost_suboptimality_le_mul_eps` -/

private lemma kl_lower_bound_entropic {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {W : E → ℝ} {μ ν : Measure E}
    (hν_dens : IsGibbsDensityMeasure W ν) (hW_meas : Measurable W)
    (hW_ent : SatisfiesAssumptionA3 W)
    {φ₀ : E → ℝ} (hC1 : ContDiff ℝ 1 φ₀)
    {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    {φ ψ : E → ℝ} (hpair : IsEntropicPotentialPair ε μ ν φ ψ)
    (hdiff_int : Integrable (fun z : E × E ↦ ‖z.2 - ∇ φ₀ z.1‖ ^ 2)
      ((μ.prod ν).withDensity fun z ↦ ENNReal.ofReal (entropicGibbsDensity ε φ ψ z))) :
    let π := (μ.prod ν).withDensity fun z ↦ ENNReal.ofReal (entropicGibbsDensity ε φ ψ z)
    let τ : ℝ := 2 * L * ε
    ENNReal.ofReal ((∫ y : E, W y * Real.exp (-W y)) -
        (∫ z : E × E, ‖z.2 - ∇ φ₀ z.1‖ ^ 2 ∂π) / (2 * τ) -
        ((Module.finrank ℝ E : ℝ) / 2) * Real.log (2 * Real.pi * τ)) ≤ klDiv π (μ.prod ν) := by
  intro π τ
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  obtain ⟨_, _, _, _, _, _, _, hπ_coup⟩ := (isEntropicPotentialPair_iff ε μ ν φ ψ).mp hpair
  have hπ_exp_eq : (μ.prod ν).withDensity
        (fun z ↦ ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - φ z.1 - ψ z.2) / ε))) = π := rfl
  rw [hπ_exp_eq] at hπ_coup
  have : IsProbabilityMeasure π := hπ_coup.isProbabilityMeasure
  obtain ⟨hW_int_ν, hW_eq⟩ := integrable_potential_of_gibbs_entropy hν_dens hW_meas hW_ent
  let fDV : E × E → ℝ := fun z ↦ W z.2 - ‖z.2 - ∇ φ₀ z.1‖ ^ 2 / (2 * τ)
  have hf_int_π : Integrable fDV π :=
    (integrable_snd_of_isCoupling hπ_coup hW_int_ν).sub (hdiff_int.div_const (2 * τ))
  have hf_int_val : ∫ z : E × E, fDV z ∂π =
      (∫ y : E, W y * Real.exp (-W y)) - (∫ z : E × E, ‖z.2 - ∇ φ₀ z.1‖ ^ 2 ∂π) / (2 * τ) := by
    dsimp only [fDV]
    rw [integral_sub (integrable_snd_of_isCoupling hπ_coup hW_int_ν) (hdiff_int.div_const (2 * τ)),
      integral_snd_of_isCoupling hπ_coup hW_meas.aestronglyMeasurable, hW_eq, integral_div]
  have hgrad₀_cont : Continuous (∇ φ₀) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hC1.continuous_fderiv one_ne_zero)
  have hgrad₀_meas : Measurable (∇ φ₀) := hgrad₀_cont.measurable
  let b : ℝ := 1 / (2 * τ)
  have hb : 0 < b := by positivity
  let I₀ : ℝ := (Real.pi / b) ^ ((Module.finrank ℝ E : ℝ) / 2)
  have hI₀_pos : 0 < I₀ := Real.rpow_pos_of_pos (div_pos Real.pi_pos hb) _
  have hgauss_base : ∫ v : E, Real.exp (-b * ‖v‖ ^ 2) = I₀ :=
    GaussianFourier.integral_rexp_neg_mul_sq_norm hb
  have hgauss_base_int : Integrable (fun v : E ↦ Real.exp (-b * ‖v‖ ^ 2)) volume := by
    by_contra hnot
    have h0 := integral_undef hnot
    rw [hgauss_base] at h0
    exact hI₀_pos.ne' h0
  have hexp_fiber : ∀ x : E, Integrable (fun y : E ↦ Real.exp (fDV (x, y))) ν ∧
      ∫ y : E, Real.exp (fDV (x, y)) ∂ν = I₀ := fun x ↦ by
    have hν_meas : Measurable (fun y : E ↦ ENNReal.ofReal (Real.exp (-W y))) :=
      ENNReal.measurable_ofReal.comp hW_meas.neg.exp
    have hlt : ∀ᵐ y ∂volume, ENNReal.ofReal (Real.exp (-W y)) < ⊤ :=
      ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
    have htrans_int : Integrable (fun y : E ↦ Real.exp (-b * ‖y - ∇ φ₀ x‖ ^ 2)) volume := by
      have hmp := measurePreserving_add_right (volume : Measure E) (-∇ φ₀ x)
      have haesm : AEStronglyMeasurable (fun v : E ↦ Real.exp (-b * ‖v‖ ^ 2)) volume :=
        (Real.continuous_exp.comp ((continuous_norm.pow 2).const_mul (-b))).aestronglyMeasurable
      have hcomp := (hmp.integrable_comp haesm).mpr hgauss_base_int
      exact hcomp.congr (ae_of_all _ fun y ↦ by simp [sub_eq_add_neg])
    have htrans_eq : ∫ y : E, Real.exp (-b * ‖y - ∇ φ₀ x‖ ^ 2) = I₀ := by
      have h := integral_add_right_eq_self (μ := (volume : Measure E))
        (fun v : E ↦ Real.exp (-b * ‖v‖ ^ 2)) (-∇ φ₀ x)
      rw [hgauss_base] at h
      simpa [sub_eq_add_neg] using h
    have hexp_split : ∀ y : E, Real.exp (-W y) * Real.exp (fDV (x, y)) =
        Real.exp (-b * ‖y - ∇ φ₀ x‖ ^ 2) := fun y ↦ by
      dsimp only [fDV, b]
      rw [← Real.exp_add]
      congr 1
      ring
    have hν_wd := (isGibbsDensityMeasure_iff W ν).mp hν_dens
    have hfDV_int : Integrable (fun y : E ↦ Real.exp (fDV (x, y))) ν := by
      rw [hν_wd, integrable_withDensity_iff_integrable_smul' hν_meas hlt]
      refine htrans_int.congr (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, hexp_split y]
    have hfDV_eq : ∫ y : E, Real.exp (fDV (x, y)) ∂ν = I₀ := by
      rw [hν_wd, integral_withDensity_eq_integral_toReal_smul hν_meas hlt, ← htrans_eq]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, hexp_split y]
    exact ⟨hfDV_int, hfDV_eq⟩
  have hexp_meas : Measurable (fun z : E × E ↦ Real.exp (fDV z)) := by
    refine Real.measurable_exp.comp ((hW_meas.comp measurable_snd).sub ?_)
    exact ((measurable_snd.sub (hgrad₀_meas.comp measurable_fst)).norm.pow_const 2).div_const
      (2 * τ)
  have hexp_int_prod : Integrable (fun z : E × E ↦ Real.exp (fDV z)) (μ.prod ν) := by
    rw [integrable_prod_iff hexp_meas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun x ↦ (hexp_fiber x).1, ?_⟩
    have hconst : (fun x : E ↦ ∫ y : E, ‖Real.exp (fDV (x, y))‖ ∂ν) = fun _ ↦ I₀ := by
      ext x
      simp_rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (hexp_fiber x).2
    rw [hconst]
    exact integrable_const I₀
  have hexp_prod_val : ∫ z : E × E, Real.exp (fDV z) ∂(μ.prod ν) = I₀ := by
    rw [integral_prod _ hexp_int_prod]
    simp_rw [(hexp_fiber _).2]
    simp
  have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv (μ := π) (ν := μ.prod ν)
    hf_int_π hexp_int_prod
  rw [hf_int_val, hexp_prod_val] at hdv
  have hlogI₀ : Real.log I₀ = ((Module.finrank ℝ E : ℝ) / 2) * Real.log (2 * Real.pi * τ) := by
    dsimp only [I₀, b]
    rw [Real.log_rpow (div_pos Real.pi_pos (by positivity))]
    congr 1
    field_simp
  rwa [hlogI₀] at hdv

/-- **Direct $O(\varepsilon)$ entropic transport cost suboptimality bound (Assumption-(A1) +
Lipschitz-gradient specialization of Theorem 2.5, standard Lean axioms).**
Under `SatisfiesAssumptionA1 V W μ ν α β`, finite second moment of $\mu$, and global convexity
and $L$-Lipschitz gradient regularity of a Brenier potential $\varphi_0$, there exists a constant
$C_{\mathrm{MS}} > 0$ independent of $\varepsilon$ and of the entropic potential pair
$(\varphi, \psi)$ such that for every $\varepsilon > 0$,
$$\int \frac{1}{2}\|x - y\|^2\,d\pi_\varepsilon - \int \frac{1}{2}\|x - y\|^2\,d\pi_0
  \le C_{\mathrm{MS}} \varepsilon.$$
This specializes the cited Theorem 2.5 (`\label{thm:malamut-sylvestre}`, Malamut–Sylvestre
Theorem 3.7) to the Assumption-(A1) + Lipschitz-gradient setting (while omitting Assumption (A3)
on $\mu$), which suffices for Eq. (13) (`\label{eq:step_3_0}`) and Theorems 1.2–1.3. -/
theorem cost_suboptimality_le_mul_eps {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {V W : E → ℝ} {μ ν : Measure E} {α β : ℝ}
    (hA1 : SatisfiesAssumptionA1 V W μ ν α β)
    (hμ2 : TauCeti.HasFiniteMoment 2 μ)
    {φ₀ : E → ℝ} (hconv : ConvexOn ℝ Set.univ φ₀) (hC1 : ContDiff ℝ 1 φ₀)
    {L : ℝ} (hL : 0 < L) (hlip : ∀ u v : E, ‖∇ φ₀ u - ∇ φ₀ v‖ ≤ L * ‖u - v‖)
    (hpush : HasLaw (∇ φ₀) ν μ) :
    ∃ C_MS > 0, ∀ {ε : ℝ}, 0 < ε → ∀ {φ ψ : E → ℝ},
      IsEntropicPotentialPair ε μ ν φ ψ →
      (∫ z : E × E, ‖z.1 - z.2‖ ^ 2 / 2 ∂
          ((μ.prod ν).withDensity fun z ↦ ENNReal.ofReal (entropicGibbsDensity ε φ ψ z))) -
        (∫ z : E × E, ‖z.1 - z.2‖ ^ 2 / 2 ∂(TauCeti.graphPlan (∇ φ₀) μ)) ≤
          C_MS * ε := by
  obtain ⟨hμ_prob, hν_prob, hμ_dens, hν_dens, hV_cd, hW_cd, _, hβ, _, hW_hess⟩ :=
    (satisfiesAssumptionA1_iff V W μ ν α β).mp hA1
  rcases subsingleton_or_nontrivial E with hsub | _
  · refine ⟨1, zero_lt_one, fun {ε} hε {φ ψ} _ ↦ ?_⟩
    have hzero : ∀ z : E × E, ‖z.1 - z.2‖ ^ 2 / 2 = 0 := fun z ↦ by
      have hz : z.1 = z.2 := Subsingleton.elim _ _
      simp [hz]
    simp_rw [hzero, integral_zero, sub_self]
    linarith
  have hW_sc : StrongConvexOn Set.univ β W :=
    strongConvexOn_of_hessian_lower_bound (hW_cd.of_le (WithTop.coe_le_coe.mpr le_top)) hW_hess
  have hν_eq : ν = logConcaveMeasure W :=
    hν_dens.eq_logConcaveMeasure (hW_sc.integrable_exp_neg hβ)
  have hν_mom_ent := hasFiniteMoment_and_finiteEntropy_of_strongConvex
    (hW_cd.of_le (WithTop.coe_le_coe.mpr le_top)) hβ hW_hess
  have hν2 : TauCeti.HasFiniteMoment 2 ν := by
    rw [hν_eq]; exact hν_mom_ent.1 ENNReal.ofNat_ne_top
  have hW_ent : SatisfiesAssumptionA3 W := hν_mom_ent.2.2
  let d : ℕ := Module.finrank ℝ E
  let M₂ : ℝ := ∫ x : E, ‖x‖ ^ 2 ∂μ
  let N₂ : ℝ := ∫ y : E, ‖y‖ ^ 2 ∂ν
  let IW : ℝ := ∫ y : E, W y * Real.exp (-W y)
  let C_MS : ℝ :=
    L * (d : ℝ) + (d : ℝ) * |Real.log (4 * Real.pi * L)| +
      (d : ℝ) * |Real.log (2 * Real.pi)| + 2 * (d : ℝ) + 2 * M₂ + N₂ + 2 * |IW| + 1
  have hM₂_nn : 0 ≤ M₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have hN₂_nn : 0 ≤ N₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have hC_MS_pos : 0 < C_MS := by dsimp only [C_MS]; positivity
  refine ⟨C_MS, hC_MS_pos, fun {ε} hε {φ ψ} hpair ↦ ?_⟩
  let π := (μ.prod ν).withDensity fun z ↦ ENNReal.ofReal (entropicGibbsDensity ε φ ψ z)
  let π₀ := TauCeti.graphPlan (∇ φ₀) μ
  let Δ : ℝ := (∫ z : E × E, ‖z.1 - z.2‖ ^ 2 / 2 ∂π) - (∫ z : E × E, ‖z.1 - z.2‖ ^ 2 / 2 ∂π₀)
  change Δ ≤ C_MS * ε
  obtain ⟨_, _, _, _, _, _, _, hπ_coup⟩ := (isEntropicPotentialPair_iff ε μ ν φ ψ).mp hpair
  have hπ_exp_eq : (μ.prod ν).withDensity
        (fun z ↦ ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - φ z.1 - ψ z.2) / ε))) = π := rfl
  rw [hπ_exp_eq] at hπ_coup
  have : IsProbabilityMeasure π := hπ_coup.isProbabilityMeasure
  have hπ_cost_int : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2 / 2) π :=
    (TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment (hπ_coup.fst_eq ▸ hμ2)
      (hπ_coup.snd_eq ▸ hν2)).div_const 2
  have hπ_cost_eq : ∫⁻ z : E × E, quadraticCost E z ∂π =
      ENNReal.ofReal (∫ z : E × E, ‖z.1 - z.2‖ ^ 2 / 2 ∂π) := by
    rw [quadraticCost_def E,
      ← ofReal_integral_eq_lintegral_ofReal hπ_cost_int (ae_of_all _ fun _ ↦ by positivity)]
  let ε₀ : ℝ≥0 := ⟨ε, hε.le⟩
  have hopt_π : ∫⁻ z : E × E, quadraticCost E z ∂π + (ε₀ : ℝ≥0∞) * klDiv π (μ.prod ν) =
      TauCeti.entropicTransportCost (quadraticCost E) ε₀ μ ν :=
    isOptimalCoupling_of_isEntropicPotentialPair hpair hμ2 hν2
  by_cases hε_le : ε ≤ 1
  case neg =>
    have hε_gt : 1 < ε := lt_of_not_ge hε_le
    have hprod_coup : TauCeti.IsCoupling (μ.prod ν) μ ν := TauCeti.isCoupling_prod μ ν
    have hprod_cost_int : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2 / 2) (μ.prod ν) := by
      have h1 : TauCeti.HasFiniteMoment 2 (μ.prod ν).fst := by rw [hprod_coup.fst_eq]; exact hμ2
      have h2 : TauCeti.HasFiniteMoment 2 (μ.prod ν).snd := by rw [hprod_coup.snd_eq]; exact hν2
      exact (TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment h1 h2).div_const 2
    have hprod_cost_eq : ∫⁻ z : E × E, quadraticCost E z ∂(μ.prod ν) =
        ENNReal.ofReal (∫ z : E × E, ‖z.1 - z.2‖ ^ 2 / 2 ∂(μ.prod ν)) := by
      rw [quadraticCost_def E,
        ← ofReal_integral_eq_lintegral_ofReal hprod_cost_int (ae_of_all _ fun _ ↦ by positivity)]
    have hle_prod := hopt_π.symm ▸ TauCeti.entropicTransportCost_le hprod_coup (quadraticCost E) ε₀
    rw [klDiv_self] at hle_prod
    simp only [mul_zero, add_zero] at hle_prod
    have hπ_le_prod_lint : ∫⁻ z : E × E, quadraticCost E z ∂π ≤
        ∫⁻ z : E × E, quadraticCost E z ∂(μ.prod ν) := le_self_add.trans hle_prod
    have hπ_le_prod : ∫ z : E × E, ‖z.1 - z.2‖ ^ 2 / 2 ∂π ≤
        ∫ z : E × E, ‖z.1 - z.2‖ ^ 2 / 2 ∂(μ.prod ν) := by
      rw [hπ_cost_eq, hprod_cost_eq] at hπ_le_prod_lint
      exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ by positivity)).mp
        hπ_le_prod_lint
    have hμ_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ := by
      simpa using hμ2.memLp_id.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    have hν_sq : Integrable (fun y : E ↦ ‖y‖ ^ 2) ν := by
      simpa using hν2.memLp_id.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    have hfst_sq : Integrable (fun z : E × E ↦ ‖z.1‖ ^ 2) (μ.prod ν) := hμ_sq.comp_fst ν
    have hsnd_sq : Integrable (fun z : E × E ↦ ‖z.2‖ ^ 2) (μ.prod ν) := hν_sq.comp_snd μ
    have hprod_le_moms : ∫ z : E × E, ‖z.1 - z.2‖ ^ 2 / 2 ∂(μ.prod ν) ≤ M₂ + N₂ := by
      have hpt : ∀ z : E × E, ‖z.1 - z.2‖ ^ 2 / 2 ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := fun z ↦ by
        have h1 : ‖z.1 - z.2‖ ^ 2 ≤ (‖z.1‖ + ‖z.2‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
        nlinarith [sq_nonneg (‖z.1‖ - ‖z.2‖)]
      calc ∫ z : E × E, ‖z.1 - z.2‖ ^ 2 / 2 ∂(μ.prod ν)
          ≤ ∫ z : E × E, (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ∂(μ.prod ν) :=
            integral_mono hprod_cost_int (hfst_sq.add hsnd_sq) hpt
        _ = (∫ z : E × E, ‖z.1‖ ^ 2 ∂(μ.prod ν)) + ∫ z : E × E, ‖z.2‖ ^ 2 ∂(μ.prod ν) :=
            integral_add hfst_sq hsnd_sq
        _ = M₂ + N₂ := by
            rw [integral_fst_of_isCoupling hprod_coup hμ_sq.aestronglyMeasurable,
              integral_snd_of_isCoupling hprod_coup hν_sq.aestronglyMeasurable]
    have hπ₀_nn : 0 ≤ ∫ z : E × E, ‖z.1 - z.2‖ ^ 2 / 2 ∂π₀ :=
      integral_nonneg fun _ ↦ by positivity
    have hΔ_le : Δ ≤ M₂ + N₂ := by dsimp only [Δ]; linarith
    have hmom_le_CMS : M₂ + N₂ ≤ C_MS := by
      dsimp only [C_MS]
      have h1 : 0 ≤ L * (d : ℝ) := by positivity
      have h2 : 0 ≤ (d : ℝ) * |Real.log (4 * Real.pi * L)| := by positivity
      have h3 : 0 ≤ (d : ℝ) * |Real.log (2 * Real.pi)| := by positivity
      linarith [abs_nonneg IW]
    calc Δ ≤ M₂ + N₂ := hΔ_le
      _ ≤ C_MS := hmom_le_CMS
      _ ≤ C_MS * ε := le_mul_of_one_le_right hC_MS_pos.le hε_gt.le
  obtain ⟨σ, hσ_coup, hσ_cost, hσ_kl, hkl_rhs_nn⟩ :=
    kl_upper_and_cost_sub_of_cubes hμ_dens hV_cd.continuous.measurable hμ2 hν2
      hconv hC1 hL hlip hpush hε hε_le
  have : IsProbabilityMeasure σ := hσ_coup.isProbabilityMeasure
  have hσ_cost_int : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2 / 2) σ :=
    (TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment (hσ_coup.fst_eq ▸ hμ2)
      (hσ_coup.snd_eq ▸ hν2)).div_const 2
  have hσ_cost_eq : ∫⁻ z : E × E, quadraticCost E z ∂σ =
      ENNReal.ofReal (∫ z : E × E, ‖z.1 - z.2‖ ^ 2 / 2 ∂σ) := by
    rw [quadraticCost_def E,
      ← ofReal_integral_eq_lintegral_ofReal hσ_cost_int (ae_of_all _ fun _ ↦ by positivity)]
  have hle_σ := hopt_π.symm ▸ TauCeti.entropicTransportCost_le hσ_coup (quadraticCost E) ε₀
  have hkl_σ_ne_top : klDiv σ (μ.prod ν) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hσ_kl
  have hrhs_ne_top : ∫⁻ z : E × E, quadraticCost E z ∂σ +
      (ε₀ : ℝ≥0∞) * klDiv σ (μ.prod ν) ≠ ⊤ := by
    rw [hσ_cost_eq]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.coe_ne_top hkl_σ_ne_top⟩
  have hkl_π_ne_top : klDiv π (μ.prod ν) ≠ ⊤ := by
    have hmul_ne_top : (ε₀ : ℝ≥0∞) * klDiv π (μ.prod ν) ≠ ⊤ :=
      ne_top_of_le_ne_top hrhs_ne_top (le_add_self.trans hle_σ)
    intro htop
    have hε₀_ne : (ε₀ : ℝ≥0∞) ≠ 0 := by
      rw [ne_eq, ENNReal.coe_eq_zero, ← NNReal.coe_eq_zero]
      exact hε.ne'
    exact hmul_ne_top (ENNReal.mul_eq_top.mpr (Or.inl ⟨hε₀_ne, htop⟩))
  have hreal_ineq := ENNReal.toReal_mono hrhs_ne_top hle_σ
  rw [ENNReal.toReal_add (hπ_cost_eq ▸ ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hkl_π_ne_top),
    ENNReal.toReal_add (hσ_cost_eq ▸ ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hkl_σ_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
    hπ_cost_eq, hσ_cost_eq,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity)] at hreal_ineq
  have hε₀_coe : (ε₀ : ℝ) = ε := rfl
  rw [hε₀_coe] at hreal_ineq
  let C₀ : ℝ := ((d : ℝ) / 2) * Real.log (2 * Real.pi) + (d : ℝ) + M₂
  have hkl_σ_real : (klDiv σ (μ.prod ν)).toReal ≤ ((d : ℝ) / 2) * Real.log (1 / ε) + C₀ := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hσ_kl
    rwa [ENNReal.toReal_ofReal hkl_rhs_nn] at h1
  obtain ⟨_, hdiff_int, _⟩ :=
    integral_fenchelYoung_eq_cost_sub hμ2 hν2 hconv hC1 hlip hpush hπ_coup
  have hdiff_bd := integral_norm_snd_sub_gradient_sq_le_two_mul_lipschitz_mul_cost_sub
    hμ2 hν2 hconv hC1 hL hlip hpush hπ_coup
  have hdv := kl_lower_bound_entropic hν_dens hW_cd.continuous.measurable hW_ent hC1 hL hε
    hpair hdiff_int
  have hdv_real := ENNReal.toReal_mono hkl_π_ne_top hdv
  rw [ENNReal.toReal_ofReal'] at hdv_real
  set τ : ℝ := 2 * L * ε
  have hkl_π_real : IW - (∫ z : E × E, ‖z.2 - ∇ φ₀ z.1‖ ^ 2 ∂π) / (2 * τ) -
      ((d : ℝ) / 2) * Real.log (2 * Real.pi * τ) ≤ (klDiv π (μ.prod ν)).toReal :=
    (le_max_left _ _).trans hdv_real
  have hlog_cancel : Real.log (1 / ε) + Real.log (2 * Real.pi * τ) =
      Real.log (4 * Real.pi * L) := by
    have hτ_pos : 0 < τ := by dsimp only [τ]; positivity
    rw [← Real.log_mul (one_div_pos.mpr hε).ne' (by positivity)]
    congr 1
    dsimp only [τ]
    field_simp [hε.ne']
    ring
  have hdiff_div_le : (∫ z : E × E, ‖z.2 - ∇ φ₀ z.1‖ ^ 2 ∂π) / (2 * τ) * ε ≤ Δ / 2 := by
    have hmul : (∫ z : E × E, ‖z.2 - ∇ φ₀ z.1‖ ^ 2 ∂π) * ε ≤ (2 * L * Δ) * ε :=
      mul_le_mul_of_nonneg_right hdiff_bd hε.le
    have h4Lε : 0 < 2 * τ := by dsimp only [τ]; positivity
    have heq : (2 * L * Δ) * ε / (2 * τ) = Δ / 2 := by
      dsimp only [τ]; field_simp [hL.ne', hε.ne']
    rw [div_mul_eq_mul_div, div_le_iff₀ h4Lε]
    rw [← heq]
    calc (∫ z : E × E, ‖z.2 - ∇ φ₀ z.1‖ ^ 2 ∂π) * ε
        ≤ (2 * L * Δ) * ε := hmul
      _ = (2 * L * Δ) * ε / (2 * τ) * (2 * τ) := by rw [div_mul_cancel₀ _ h4Lε.ne']
  have heps_kl_σ := mul_le_mul_of_nonneg_left hkl_σ_real hε.le
  have heps_kl_π := mul_le_mul_of_nonneg_left hkl_π_real hε.le
  have hhalf_le : Δ / 2 ≤
      ((L * (d : ℝ) / 2) + ((d : ℝ) / 2) * Real.log (4 * Real.pi * L) + C₀ - IW) * ε := by
    have hlog_id :
        ε * (((d : ℝ) / 2) * Real.log (1 / ε)) +
          ε * (((d : ℝ) / 2) * Real.log (2 * Real.pi * τ)) =
        (((d : ℝ) / 2) * Real.log (4 * Real.pi * L)) * ε := by
      calc ε * (((d : ℝ) / 2) * Real.log (1 / ε)) +
              ε * (((d : ℝ) / 2) * Real.log (2 * Real.pi * τ))
          = (((d : ℝ) / 2) * (Real.log (1 / ε) + Real.log (2 * Real.pi * τ))) * ε := by ring
        _ = (((d : ℝ) / 2) * Real.log (4 * Real.pi * L)) * ε := by rw [hlog_cancel]
    have hsub_cost : (∫ z : E × E, ‖z.1 - z.2‖ ^ 2 / 2 ∂π) -
        (∫ z : E × E, ‖z.1 - z.2‖ ^ 2 / 2 ∂σ) ≥ Δ - (L * (d : ℝ) / 2) * ε := by
      dsimp only [Δ]; linarith
    have h1 : ε * (IW - (∫ z : E × E, ‖z.2 - ∇ φ₀ z.1‖ ^ 2 ∂π) / (2 * τ) -
          ((d : ℝ) / 2) * Real.log (2 * Real.pi * τ)) ≤
        ε * (((d : ℝ) / 2) * Real.log (1 / ε) + C₀) +
          ((∫ z : E × E, ‖z.1 - z.2‖ ^ 2 / 2 ∂σ) -
            (∫ z : E × E, ‖z.1 - z.2‖ ^ 2 / 2 ∂π)) := by
      linarith
    have h2 : ε * ((∫ z : E × E, ‖z.2 - ∇ φ₀ z.1‖ ^ 2 ∂π) / (2 * τ)) =
        (∫ z : E × E, ‖z.2 - ∇ φ₀ z.1‖ ^ 2 ∂π) / (2 * τ) * ε := mul_comm _ _
    nlinarith
  have hcoef_le : (L * (d : ℝ) / 2) + ((d : ℝ) / 2) * Real.log (4 * Real.pi * L) + C₀ - IW ≤
      C_MS / 2 := by
    have hlog_abs : Real.log (4 * Real.pi * L) ≤ |Real.log (4 * Real.pi * L)| := le_abs_self _
    have h2pi_abs : Real.log (2 * Real.pi) ≤ |Real.log (2 * Real.pi)| := le_abs_self _
    have hIW_abs : -IW ≤ |IW| := neg_le_abs _
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
    have hdlog : ((d : ℝ) / 2) * Real.log (4 * Real.pi * L) ≤
        ((d : ℝ) / 2) * |Real.log (4 * Real.pi * L)| :=
      mul_le_mul_of_nonneg_left hlog_abs hd_nn
    have hd2pi : ((d : ℝ) / 2) * Real.log (2 * Real.pi) ≤
        ((d : ℝ) / 2) * |Real.log (2 * Real.pi)| :=
      mul_le_mul_of_nonneg_left h2pi_abs hd_nn
    dsimp only [C₀, C_MS]
    linarith
  have hmul_c : ((L * (d : ℝ) / 2) + ((d : ℝ) / 2) * Real.log (4 * Real.pi * L) + C₀ - IW) * ε ≤
      (C_MS / 2) * ε := mul_le_mul_of_nonneg_right hcoef_le hε.le
  linarith

/-- **$O(\varepsilon)$ $L^2(\mu)$ entropic gradient convergence rate (Eq. (13),
`\label{eq:step_3_0}`, standard Lean axioms).**
Combining Proposition 2.4 with `cost_suboptimality_le_mul_eps` under
`SatisfiesAssumptionA1 V W μ ν α β`, finite second moment of $\mu$, and a smooth convex
Brenier potential $\varphi_0$ with $L$-Lipschitz gradient ($L > 0$), there exists $C_1 > 0$
independent of $\varepsilon > 0$ and $(\varphi, \psi)$ such that every entropic potential pair
solving the Schrödinger system satisfies
$$\int_E \|\nabla \varphi(x) - \nabla \varphi_0(x)\|^2\,d\mu(x) \le C_1 \varepsilon.$$ -/
theorem integral_norm_gradient_entropic_sub_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {V W : E → ℝ} {μ ν : Measure E} {α β : ℝ}
    (hA1 : SatisfiesAssumptionA1 V W μ ν α β)
    (hμ2 : TauCeti.HasFiniteMoment 2 μ)
    {φ₀ : E → ℝ} (hconv : ConvexOn ℝ Set.univ φ₀) (hC1 : ContDiff ℝ 1 φ₀)
    {L : ℝ} (hL : 0 < L) (hlip : ∀ u v : E, ‖∇ φ₀ u - ∇ φ₀ v‖ ≤ L * ‖u - v‖)
    (hpush : HasLaw (∇ φ₀) ν μ) :
    ∃ C₁ > 0, ∀ {ε : ℝ}, 0 < ε → ∀ {φ ψ : E → ℝ},
      IsEntropicPotentialPair ε μ ν φ ψ →
      IsSchroedingerPotentialSystem ε μ ν φ ψ →
      ∫ x : E, ‖∇ φ x - ∇ φ₀ x‖ ^ 2 ∂μ ≤ C₁ * ε := by
  obtain ⟨hμ_prob, hν_prob, _, hν_dens, _, hW_cd, _, hβ, _, hW_hess⟩ :=
    (satisfiesAssumptionA1_iff V W μ ν α β).mp hA1
  have hW_sc : StrongConvexOn Set.univ β W :=
    strongConvexOn_of_hessian_lower_bound (hW_cd.of_le (WithTop.coe_le_coe.mpr le_top)) hW_hess
  have hν_eq : ν = logConcaveMeasure W :=
    hν_dens.eq_logConcaveMeasure (hW_sc.integrable_exp_neg hβ)
  have hν2 : TauCeti.HasFiniteMoment 2 ν := by
    rw [hν_eq]
    exact (hasFiniteMoment_and_finiteEntropy_of_strongConvex
      (hW_cd.of_le (WithTop.coe_le_coe.mpr le_top)) hβ hW_hess).1 ENNReal.ofNat_ne_top
  obtain ⟨C_MS, hC_MS_pos, hcost⟩ :=
    cost_suboptimality_le_mul_eps hA1 hμ2 hconv hC1 hL hlip hpush
  refine ⟨2 * L * C_MS, by positivity, fun {ε} hε {φ ψ} hpair hschr ↦ ?_⟩
  obtain ⟨_, _, _, hφ_m, hψ_m, _, _, hπ_coup⟩ := (isEntropicPotentialPair_iff ε μ ν φ ψ).mp hpair
  obtain ⟨hx, _, hbary⟩ := (isSchroedingerPotentialSystem_iff ε μ ν φ ψ).mp hschr
  have hπ_exp : (μ.prod ν).withDensity
        (fun z ↦ ENNReal.ofReal (entropicGibbsDensity ε φ ψ z)) =
      (μ.prod ν).withDensity (fun z ↦ ENNReal.ofReal
        (Real.exp ((⟪z.1, z.2⟫ - φ z.1 - ψ z.2) / ε))) := rfl
  have hprop := integral_norm_gradient_sub_sq_le_two_mul_lipschitz_mul_cost_sub hμ2 hν2
    hconv hC1 hL hlip hpush (measurable_entropicGibbsDensity ε hφ_m hψ_m)
    (fun z ↦ (entropicGibbsDensity_pos ε φ ψ z).le) hx (hπ_exp ▸ hπ_coup) hbary
  have hgap := hcost hε hpair
  nlinarith [mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ 2 * L)]

end Papers.arxiv_2502_00084

end

end
