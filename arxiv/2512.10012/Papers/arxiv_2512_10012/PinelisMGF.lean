module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattes Mollenhauer, Christian Fiedler,
   "Fuk-Nagaev inequality in smooth Banach spaces: Optimum bounds for distributions of
   heavy-tailed martingales", arXiv:2512.10012v2, https://arxiv.org/abs/2512.10012v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Martingale.Basic
public import PaperLib.Analysis.NormedSpace.TwoSmooth

import Mathlib.Analysis.MeanInequalities
import Papers.arxiv_2512_10012.PinelisInequality
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Pinelis Exponential Supermartingale and Moment Generating Function Bound (arXiv:2512.10012v2)

Formalization of Section 4.3 (*Bounding the truncated martingale*, Lemma 4.1, and equations
(4.4)–(4.5)) of Mollenhauer–Fiedler (2025), *"Fuk–Nagaev inequality in smooth Banach spaces"*
(`arXiv:2512.10012v2`), together with the linear-`D` drift generalization for arbitrary adapted
processes:

1. **One-step conditional expectation inequalities** (`setIntegral_cosh_norm_add_le_drift`,
   `ae_condExp_cosh_norm_add_le_drift`, and the centered `D ^ 2` corollaries
   `setIntegral_cosh_norm_add_le_of_condExp_zero`, `integral_cosh_norm_add_le_of_condExp_zero`,
   `ae_condExp_cosh_norm_add_le`):
   using `StronglyMeasurable.approx` and level sets,
   `μ[fun ω ↦ Real.cosh (t * ‖X ω + Y ω‖) | m] ≤ᵐ[μ] fun ω ↦ (1 + (t * ‖μ[Y | m] ω‖ +
   D * μ[fun ω' ↦ Real.exp (t * ‖Y ω'‖) - 1 - t * ‖Y ω'‖ | m] ω)) * Real.cosh (t * ‖X ω‖)`.
2. **Linear-`D` drift Pinelis supermartingale and MGF bounds** (`pinelisDriftIncrement`,
   `pinelisDriftSupermartingale`, `pinelisDriftSupermartingale_ae_nonneg`,
   `supermartingale_pinelisDriftSupermartingale`, `integral_cosh_norm_le_exp_of_sum_drift_le`,
   `integral_exp_norm_le_two_mul_exp_of_sum_drift_le`): valid for any adapted process starting at
   `0` with bounded increments.
3. **Centered `D ^ 2` martingale supermartingale and MGF bounds** (`pinelisExpIncrement`,
   `pinelisSupermartingale`, `pinelisSupermartingale_ae_nonneg`,
   `supermartingale_pinelisSupermartingale`, `integral_cosh_norm_le_prod`,
   `integral_exp_norm_le_two_mul_exp_sum`, `integral_cosh_norm_le_exp_of_sum_le`,
   `integral_exp_norm_le_two_mul_exp_of_sum_le`): Lemma 4.1 and equations (4.4)–(4.5).

## Source correspondence

* `main.tex` (Section 4.3, lines 847–905, Lemma 4.1 and Eq. (4.4) at line 883).
-/

public section

namespace Papers.arxiv_2512_10012

open Filter Finset MeasureTheory NormedSpace ProbabilityTheory Set TopologicalSpace
open scoped ENNReal Nat Topology

private lemma cosh_add_le_cosh_mul_exp' (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    Real.cosh (a + b) ≤ Real.cosh a * Real.exp b := by
  rw [Real.cosh_eq, Real.cosh_eq, Real.exp_add, neg_add, Real.exp_add]
  have hexp_le : Real.exp (-b) ≤ Real.exp b := Real.exp_le_exp.mpr (by linarith)
  have hnonneg : 0 ≤ Real.exp (-a) := (Real.exp_pos (-a)).le
  nlinarith

private lemma exp_sub_one_sub_nonneg' (u : ℝ) : 0 ≤ Real.exp u - 1 - u := by
  linarith [Real.add_one_le_exp u]

private lemma exp_sub_one_sub_mono_nonneg' {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    Real.exp u - 1 - u ≤ Real.exp v - 1 - v := by
  have h1 : 1 ≤ Real.exp u := Real.one_le_exp hu
  have h2 : v - u ≤ Real.exp (v - u) - 1 := by linarith [Real.add_one_le_exp (v - u)]
  have h3 : Real.exp u * Real.exp (v - u) = Real.exp v := by rw [← Real.exp_add]; ring_nf
  nlinarith

private lemma cosh_mono_nonneg' {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    Real.cosh u ≤ Real.cosh v := by
  rw [Real.cosh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg]
  have ha1 : 1 ≤ Real.exp u := Real.one_le_exp hu
  have hab : Real.exp u ≤ Real.exp v := Real.exp_le_exp.mpr huv
  have ha_pos : 0 < Real.exp u := Real.exp_pos u
  have hb_pos : 0 < Real.exp v := Real.exp_pos v
  have hdiff : 0 ≤ (Real.exp v - Real.exp u) * (Real.exp u * Real.exp v - 1) :=
    mul_nonneg (by linarith) (by nlinarith)
  have hid : (Real.exp v + (Real.exp v)⁻¹) - (Real.exp u + (Real.exp u)⁻¹) =
      (Real.exp v - Real.exp u) * (Real.exp u * Real.exp v - 1) / (Real.exp u * Real.exp v) := by
    field_simp [ha_pos.ne', hb_pos.ne']; ring
  linarith [div_nonneg hdiff (mul_pos ha_pos hb_pos).le]

private lemma prod_one_add_ae_ge_one {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} (hf : ∀ i, 0 ≤ᵐ[μ] f i) (k : ℕ) :
    ∀ᵐ ω ∂μ, 1 ≤ ∏ i ∈ Finset.range k, (1 + f i ω) := by
  induction k with
  | zero => simp
  | succ k ih =>
    filter_upwards [ih, hf k] with ω h1 h2
    dsimp only [Pi.zero_apply] at h2
    rw [Finset.prod_range_succ]
    have h12 : 1 ≤ 1 + f k ω := by linarith
    nlinarith

/-! ### 1. One-step conditional expectation inequality via simple-function approximation -/

private lemma setIntegral_cosh_norm_add_le_simpleFunc
    {Ω E : Type*} {m m0 : MeasurableSpace Ω} (hm : m ≤ m0)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [MeasurableSingletonClass E]
    {D : ℝ} [IsTwoSmoothWith E D]
    {t : ℝ} (ht : 0 ≤ t)
    (S : @SimpleFunc Ω m E)
    {Y : Ω → E} (hY_int : Integrable Y μ)
    (hexpY_int : Integrable (fun ω ↦ Real.exp (t * ‖Y ω‖) - 1 - t * ‖Y ω‖) μ)
    {A : Set Ω} (hA : m.MeasurableSet' A)
    {b : ℝ}
    (hb : ∀ᵐ ω ∂μ, ω ∈ A →
      t * ‖μ[Y | m] ω‖ +
        D * μ[fun ω' ↦ Real.exp (t * ‖Y ω'‖) - 1 - t * ‖Y ω'‖ | m] ω ≤ b) :
    ∫ ω in A, Real.cosh (t * ‖S ω + Y ω‖) ∂μ ≤ (1 + b) * ∫ ω in A, Real.cosh (t * ‖S ω‖) ∂μ := by
  have hS_meas : Measurable[m] S := @SimpleFunc.measurable Ω E m _ S
  have hY_norm_int : Integrable (fun ω ↦ ‖Y ω‖) μ := hY_int.norm
  have hexp_raw_int : Integrable (fun ω ↦ Real.exp (t * ‖Y ω‖)) μ := by
    have heq : (fun ω ↦ Real.exp (t * ‖Y ω‖)) =
        fun ω ↦ (Real.exp (t * ‖Y ω‖) - 1 - t * ‖Y ω‖) + 1 + t * ‖Y ω‖ := by ext ω; ring
    rw [heq]
    exact (hexpY_int.add (integrable_const 1)).add (hY_norm_int.const_mul t)
  have hS0 : StronglyMeasurable[m0] S := (@SimpleFunc.stronglyMeasurable Ω E m _ S).mono hm
  let Srange : Finset E := @SimpleFunc.range Ω E m S
  let C_S : ℝ := ∑ x ∈ Srange, ‖x‖
  have hC_S : ∀ ω, ‖S ω‖ ≤ C_S := fun ω ↦
    Finset.single_le_sum (fun x _ ↦ norm_nonneg x) (@SimpleFunc.mem_range_self Ω E m S ω)
  have hcoshSY_int : Integrable (fun ω ↦ Real.cosh (t * ‖S ω + Y ω‖)) μ := by
    refine Integrable.mono' (hexp_raw_int.const_mul (Real.cosh (t * C_S))) ?_ ?_
    · exact Real.continuous_cosh.comp_aestronglyMeasurable
        ((hS0.aestronglyMeasurable.add hY_int.aestronglyMeasurable).norm.const_mul t)
    · filter_upwards with ω
      rw [Real.norm_of_nonneg (Real.cosh_pos _).le]
      have h1 : ‖S ω + Y ω‖ ≤ C_S + ‖Y ω‖ := (norm_add_le _ _).trans (by linarith [hC_S ω])
      calc Real.cosh (t * ‖S ω + Y ω‖) ≤ Real.cosh (t * (C_S + ‖Y ω‖)) :=
            cosh_mono_nonneg' (by positivity) (mul_le_mul_of_nonneg_left h1 ht)
        _ = Real.cosh (t * C_S + t * ‖Y ω‖) := by ring_nf
        _ ≤ Real.cosh (t * C_S) * Real.exp (t * ‖Y ω‖) :=
            cosh_add_le_cosh_mul_exp' _ (by positivity)
  have hcoshS_int : Integrable (fun ω ↦ Real.cosh (t * ‖S ω‖)) μ := by
    refine Integrable.mono' (integrable_const (Real.cosh (t * C_S)))
      (Real.continuous_cosh.comp_aestronglyMeasurable
        (hS0.norm.aestronglyMeasurable.const_mul t)) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.cosh_pos _).le]
    exact cosh_mono_nonneg' (by positivity) (mul_le_mul_of_nonneg_left (hC_S ω) ht)
  have hpart : A = ⋃ x ∈ Srange, (A ∩ S ⁻¹' {x}) := by
    ext ω
    simp only [Srange, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨S ω, @SimpleFunc.mem_range_self Ω E m S ω, h, rfl⟩,
      fun ⟨_, _, h, _⟩ ↦ h⟩
  have hdisj : (Srange : Set E).PairwiseDisjoint (fun x ↦ A ∩ S ⁻¹' {x}) := by
    intro x _ y _ hxy
    refine Set.disjoint_left.mpr fun ω h1 h2 ↦ hxy ?_
    rw [← Set.mem_singleton_iff.mp h1.2, ← Set.mem_singleton_iff.mp h2.2]
  have hmeas_fib_m : ∀ x ∈ Srange, m.MeasurableSet' (A ∩ S ⁻¹' {x}) := fun x _ ↦
    @MeasurableSet.inter Ω m _ _ hA (hS_meas (measurableSet_singleton x))
  have hmeas_fib : ∀ x ∈ Srange, MeasurableSet (A ∩ S ⁻¹' {x}) := fun x hx ↦
    hm _ (hmeas_fib_m x hx)
  have hsum_lhs : ∫ ω in A, Real.cosh (t * ‖S ω + Y ω‖) ∂μ =
      ∑ x ∈ Srange, ∫ ω in A ∩ S ⁻¹' {x}, Real.cosh (t * ‖S ω + Y ω‖) ∂μ := by
    conv_lhs => rw [hpart]
    exact integral_biUnion_finset Srange hmeas_fib hdisj fun _ _ ↦ hcoshSY_int.integrableOn
  have hsum_rhs : ∫ ω in A, Real.cosh (t * ‖S ω‖) ∂μ =
      ∑ x ∈ Srange, ∫ ω in A ∩ S ⁻¹' {x}, Real.cosh (t * ‖S ω‖) ∂μ := by
    conv_lhs => rw [hpart]
    exact integral_biUnion_finset Srange hmeas_fib hdisj fun _ _ ↦ hcoshS_int.integrableOn
  rw [hsum_lhs, hsum_rhs, Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  obtain ⟨fx, hfx⟩ := TauCeti.dualitySet_nonempty ℝ x
  have hAx_m : m.MeasurableSet' (A ∩ S ⁻¹' {x}) := hmeas_fib_m x hx
  have hAx_m0 : MeasurableSet (A ∩ S ⁻¹' {x}) := hmeas_fib x hx
  have hS_on : ∀ ω ∈ A ∩ S ⁻¹' {x}, S ω = x := fun _ h ↦ Set.mem_singleton_iff.mp h.2
  have hpt : ∀ ω ∈ A ∩ S ⁻¹' {x},
      Real.cosh (t * ‖S ω + Y ω‖) ≤
        Real.cosh (t * ‖x‖) + sinhDivNorm t x * fx (Y ω) +
          D * Real.cosh (t * ‖x‖) * (Real.exp (t * ‖Y ω‖) - 1 - t * ‖Y ω‖) := by
    intro ω hω
    rw [hS_on ω hω]
    exact cosh_norm_add_le_linear (D := D) ht x (Y ω) hfx
  have hint1 : ∫ ω in A ∩ S ⁻¹' {x}, Real.cosh (t * ‖S ω + Y ω‖) ∂μ ≤
      ∫ ω in A ∩ S ⁻¹' {x},
        (Real.cosh (t * ‖x‖) + sinhDivNorm t x * fx (Y ω) +
          D * Real.cosh (t * ‖x‖) * (Real.exp (t * ‖Y ω‖) - 1 - t * ‖Y ω‖)) ∂μ := by
    refine setIntegral_mono_on hcoshSY_int.integrableOn ?_ hAx_m0 hpt
    exact ((integrable_const _).integrableOn.add
      ((fx.integrable_comp hY_int).const_mul _).integrableOn).add
      ((hexpY_int.const_mul _).integrableOn)
  have h_lin_le : ∫ ω in A ∩ S ⁻¹' {x}, sinhDivNorm t x * fx (Y ω) ∂μ ≤
      Real.cosh (t * ‖x‖) * ∫ ω in A ∩ S ⁻¹' {x}, t * ‖μ[Y | m] ω‖ ∂μ := by
    rw [integral_const_mul, fx.integral_comp_comm hY_int.integrableOn,
      ← setIntegral_condExp hm hY_int hAx_m]
    obtain ⟨_, hfx_norm⟩ := TauCeti.mem_dualitySet_iff.mp hfx
    set I : E := ∫ ω in A ∩ S ⁻¹' {x}, μ[Y | m] ω ∂μ
    have hfx_le : fx I ≤ ‖x‖ * ‖I‖ := by
      calc fx I ≤ ‖fx I‖ := Real.le_norm_self _
        _ ≤ ‖fx‖ * ‖I‖ := fx.le_opNorm I
        _ = ‖x‖ * ‖I‖ := by rw [hfx_norm]
    have hI_norm : ‖I‖ ≤ ∫ ω in A ∩ S ⁻¹' {x}, ‖μ[Y | m] ω‖ ∂μ :=
      norm_integral_le_integral_norm _
    have hsinh_nn : 0 ≤ sinhDivNorm t x := sinhDivNorm_nonneg ht x
    have hsinh_mul : sinhDivNorm t x * ‖x‖ ≤ t * Real.cosh (t * ‖x‖) :=
      sinhDivNorm_mul_norm_le ht x
    calc sinhDivNorm t x * fx I
        ≤ sinhDivNorm t x * (‖x‖ * ‖I‖) := mul_le_mul_of_nonneg_left hfx_le hsinh_nn
      _ = (sinhDivNorm t x * ‖x‖) * ‖I‖ := by ring
      _ ≤ (t * Real.cosh (t * ‖x‖)) * ∫ ω in A ∩ S ⁻¹' {x}, ‖μ[Y | m] ω‖ ∂μ :=
          mul_le_mul hsinh_mul hI_norm (norm_nonneg I)
            (mul_nonneg ht (Real.cosh_pos _).le)
      _ = Real.cosh (t * ‖x‖) * (t * ∫ ω in A ∩ S ⁻¹' {x}, ‖μ[Y | m] ω‖ ∂μ) := by ring
      _ = Real.cosh (t * ‖x‖) * ∫ ω in A ∩ S ⁻¹' {x}, t * ‖μ[Y | m] ω‖ ∂μ := by
          rw [integral_const_mul]
  have h_quad_eq : ∫ ω in A ∩ S ⁻¹' {x},
      D * Real.cosh (t * ‖x‖) * (Real.exp (t * ‖Y ω‖) - 1 - t * ‖Y ω‖) ∂μ =
      Real.cosh (t * ‖x‖) * ∫ ω in A ∩ S ⁻¹' {x},
        D * μ[fun ω' ↦ Real.exp (t * ‖Y ω'‖) - 1 - t * ‖Y ω'‖ | m] ω ∂μ := by
    have hrew : (fun ω ↦ D * Real.cosh (t * ‖x‖) * (Real.exp (t * ‖Y ω‖) - 1 - t * ‖Y ω‖)) =
        fun ω ↦ Real.cosh (t * ‖x‖) * (D * (Real.exp (t * ‖Y ω‖) - 1 - t * ‖Y ω‖)) := by
      ext ω; ring
    rw [hrew, integral_const_mul, integral_const_mul,
      ← setIntegral_condExp hm hexpY_int hAx_m, ← integral_const_mul]
  have h_comb_le : (∫ ω in A ∩ S ⁻¹' {x}, sinhDivNorm t x * fx (Y ω) ∂μ) +
      (∫ ω in A ∩ S ⁻¹' {x},
        D * Real.cosh (t * ‖x‖) * (Real.exp (t * ‖Y ω‖) - 1 - t * ‖Y ω‖) ∂μ) ≤
      b * ∫ ω in A ∩ S ⁻¹' {x}, Real.cosh (t * ‖S ω‖) ∂μ := by
    have hmono : ∫ ω in A ∩ S ⁻¹' {x},
        (t * ‖μ[Y | m] ω‖ +
          D * μ[fun ω' ↦ Real.exp (t * ‖Y ω'‖) - 1 - t * ‖Y ω'‖ | m] ω) ∂μ ≤
        ∫ _ in A ∩ S ⁻¹' {x}, b ∂μ := by
      refine setIntegral_mono_ae_restrict
        (((integrable_condExp.norm.const_mul t).add
          (integrable_condExp.const_mul D)).integrableOn)
        (integrable_const _).integrableOn ?_
      exact ((ae_restrict_mem hAx_m0).and (ae_restrict_of_ae hb)).mono fun ω ⟨hωA, hω⟩ ↦
        hω hωA.1
    rw [integral_add (integrable_condExp.norm.const_mul t).integrableOn
      (integrable_condExp.const_mul D).integrableOn] at hmono
    have hS_const : ∫ ω in A ∩ S ⁻¹' {x}, Real.cosh (t * ‖S ω‖) ∂μ =
        ∫ _ in A ∩ S ⁻¹' {x}, Real.cosh (t * ‖x‖) ∂μ :=
      setIntegral_congr_fun hAx_m0 fun ω hω ↦ by rw [hS_on ω hω]
    rw [hS_const]
    simp only [setIntegral_const, smul_eq_mul] at hmono ⊢
    have hcosh_nn : 0 ≤ Real.cosh (t * ‖x‖) := (Real.cosh_pos _).le
    nlinarith [h_lin_le, h_quad_eq]
  have hsplit_int : ∫ ω in A ∩ S ⁻¹' {x},
      (Real.cosh (t * ‖x‖) + sinhDivNorm t x * fx (Y ω) +
        D * Real.cosh (t * ‖x‖) * (Real.exp (t * ‖Y ω‖) - 1 - t * ‖Y ω‖)) ∂μ =
      (∫ _ in A ∩ S ⁻¹' {x}, Real.cosh (t * ‖x‖) ∂μ) +
        (∫ ω in A ∩ S ⁻¹' {x}, sinhDivNorm t x * fx (Y ω) ∂μ) +
        (∫ ω in A ∩ S ⁻¹' {x},
          D * Real.cosh (t * ‖x‖) * (Real.exp (t * ‖Y ω‖) - 1 - t * ‖Y ω‖) ∂μ) := by
    rw [integral_add, integral_add]
    · exact (integrable_const _).integrableOn
    · exact ((fx.integrable_comp hY_int).const_mul _).integrableOn
    · exact ((integrable_const _).integrableOn.add
        ((fx.integrable_comp hY_int).const_mul _).integrableOn)
    · exact (hexpY_int.const_mul _).integrableOn
  have hS_const : ∫ _ in A ∩ S ⁻¹' {x}, Real.cosh (t * ‖x‖) ∂μ =
      ∫ ω in A ∩ S ⁻¹' {x}, Real.cosh (t * ‖S ω‖) ∂μ :=
    setIntegral_congr_fun hAx_m0 fun ω hω ↦ by rw [hS_on ω hω]
  linarith

private lemma setIntegral_cosh_norm_add_le_of_bounded
    {Ω E : Type*} {m m0 : MeasurableSpace Ω} (hm : m ≤ m0)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : ℝ} [IsTwoSmoothWith E D]
    {t : ℝ} (ht : 0 ≤ t)
    {X Y : Ω → E}
    (hX_meas : StronglyMeasurable[m] X)
    {M : ℝ} (hX_bdd : ∀ ω, ‖X ω‖ ≤ M)
    (hY_int : Integrable Y μ)
    (hexpY_int : Integrable (fun ω ↦ Real.exp (t * ‖Y ω‖) - 1 - t * ‖Y ω‖) μ)
    {A : Set Ω} (hA : m.MeasurableSet' A)
    {b : ℝ}
    (hb : ∀ᵐ ω ∂μ, ω ∈ A →
      t * ‖μ[Y | m] ω‖ +
        D * μ[fun ω' ↦ Real.exp (t * ‖Y ω'‖) - 1 - t * ‖Y ω'‖ | m] ω ≤ b) :
    ∫ ω in A, Real.cosh (t * ‖X ω + Y ω‖) ∂μ ≤ (1 + b) * ∫ ω in A, Real.cosh (t * ‖X ω‖) ∂μ := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let _ : MeasurableSpace Ω := m
  have : SeparableSpace (Set.range X ∪ {0} : Set E) :=
    hX_meas.separableSpace_range_union_singleton
  let S : ℕ → @SimpleFunc Ω m E :=
    SimpleFunc.approxOn X hX_meas.measurable (Set.range X ∪ {0}) 0
      (Set.mem_union_right _ (Set.mem_singleton 0))
  have hS_tendsto : ∀ ω, Tendsto (fun n ↦ S n ω) atTop (nhds (X ω)) := fun ω ↦
    SimpleFunc.tendsto_approxOn hX_meas.measurable
      (Set.mem_union_right _ (Set.mem_singleton 0))
      (subset_closure (Set.mem_union_left {0} (Set.mem_range_self ω)))
  have hS_bdd : ∀ n ω, ‖S n ω‖ ≤ 2 * M := by
    intro n ω
    have h1 : ‖S n ω‖ ≤ ‖X ω‖ + ‖X ω‖ :=
      SimpleFunc.norm_approxOn_zero_le hX_meas.measurable
        (Set.mem_union_right _ (Set.mem_singleton 0)) ω n
    linarith [hX_bdd ω]
  have hexp_raw_int : Integrable (fun ω ↦ Real.exp (t * ‖Y ω‖)) μ := by
    have heq : (fun ω ↦ Real.exp (t * ‖Y ω‖)) =
        fun ω ↦ (Real.exp (t * ‖Y ω‖) - 1 - t * ‖Y ω‖) + 1 + t * ‖Y ω‖ := by ext ω; ring
    rw [heq]
    exact (hexpY_int.add (integrable_const 1)).add (hY_int.norm.const_mul t)
  have hdom_rhs : ∀ n ω, ‖Real.cosh (t * ‖S n ω‖)‖ ≤ Real.cosh (t * (2 * M)) := by
    intro n ω
    rw [Real.norm_of_nonneg (Real.cosh_pos _).le]
    exact cosh_mono_nonneg' (by positivity)
      (mul_le_mul_of_nonneg_left (hS_bdd n ω) ht)
  have hdom_lhs : ∀ n ω, ‖Real.cosh (t * ‖S n ω + Y ω‖)‖ ≤
      Real.cosh (t * (2 * M)) * Real.exp (t * ‖Y ω‖) := by
    intro n ω
    rw [Real.norm_of_nonneg (Real.cosh_pos _).le]
    have h1 : ‖S n ω + Y ω‖ ≤ 2 * M + ‖Y ω‖ :=
      (norm_add_le _ _).trans (add_le_add (hS_bdd n ω) le_rfl)
    calc Real.cosh (t * ‖S n ω + Y ω‖) ≤ Real.cosh (t * (2 * M + ‖Y ω‖)) :=
          cosh_mono_nonneg' (by positivity) (mul_le_mul_of_nonneg_left h1 ht)
      _ = Real.cosh (t * (2 * M) + t * ‖Y ω‖) := by ring_nf
      _ ≤ Real.cosh (t * (2 * M)) * Real.exp (t * ‖Y ω‖) :=
          cosh_add_le_cosh_mul_exp' _ (by positivity)
  have hlim_lhs : Tendsto (fun n ↦ ∫ ω in A, Real.cosh (t * ‖S n ω + Y ω‖) ∂μ) atTop
      (nhds (∫ ω in A, Real.cosh (t * ‖X ω + Y ω‖) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun ω ↦ Real.cosh (t * (2 * M)) * Real.exp (t * ‖Y ω‖))
      (fun n ↦ Real.continuous_cosh.comp_aestronglyMeasurable
        ((((@SimpleFunc.stronglyMeasurable Ω E m _ (S n)).mono
          hm).aestronglyMeasurable.add hY_int.aestronglyMeasurable).norm.const_mul t).restrict)
      (hexp_raw_int.const_mul _).integrableOn
      (fun n ↦ Eventually.of_forall fun ω ↦ hdom_lhs n ω)
      (Eventually.of_forall fun ω ↦ ?_)
    have hlim := ((hS_tendsto ω).add (tendsto_const_nhds (x := Y ω))).norm.const_mul t
    exact (Real.continuous_cosh.tendsto _).comp hlim
  have hlim_rhs : Tendsto (fun n ↦ (1 + b) * ∫ ω in A, Real.cosh (t * ‖S n ω‖) ∂μ) atTop
      (nhds ((1 + b) * ∫ ω in A, Real.cosh (t * ‖X ω‖) ∂μ)) := by
    refine tendsto_const_nhds.mul (tendsto_integral_of_dominated_convergence
      (fun _ ↦ Real.cosh (t * (2 * M)))
      (fun n ↦ Real.continuous_cosh.comp_aestronglyMeasurable
        (((@SimpleFunc.stronglyMeasurable Ω E m _ (S n)).mono
          hm).norm.aestronglyMeasurable.const_mul t).restrict)
      (integrable_const _).integrableOn
      (fun n ↦ Eventually.of_forall fun ω ↦ hdom_rhs n ω)
      (Eventually.of_forall fun ω ↦ ?_))
    exact (Real.continuous_cosh.tendsto _).comp ((hS_tendsto ω).norm.const_mul t)
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
    (Eventually.of_forall fun n ↦
      setIntegral_cosh_norm_add_le_simpleFunc hm ht (S n) hY_int hexpY_int hA hb)

/-- **One-step drift set-integral hyperbolic cosine bound**: for any `m`-strongly measurable `X`
and integrable `Y` (not necessarily conditionally centered) in a `(2, D)`-smooth Banach space,
extends the linear-`D` drift inequality from bounded `X` via level-set truncation and Dominated
Convergence. -/
theorem setIntegral_cosh_norm_add_le_drift
    {Ω E : Type*} {m m0 : MeasurableSpace Ω} (hm : m ≤ m0)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : ℝ} [IsTwoSmoothWith E D]
    {t : ℝ} (ht : 0 ≤ t)
    {X Y : Ω → E}
    (hX_meas : StronglyMeasurable[m] X)
    (hY_int : Integrable Y μ)
    (hcoshX_int : Integrable (fun ω ↦ Real.cosh (t * ‖X ω‖)) μ)
    (hexpY_int : Integrable (fun ω ↦ Real.exp (t * ‖Y ω‖) - 1 - t * ‖Y ω‖) μ)
    (hprod_int : Integrable (fun ω ↦
      Real.cosh (t * ‖X ω‖) * (Real.exp (t * ‖Y ω‖) - 1 - t * ‖Y ω‖)) μ)
    {A : Set Ω} (hA : m.MeasurableSet' A)
    {b : ℝ}
    (hb : ∀ᵐ ω ∂μ, ω ∈ A →
      t * ‖μ[Y | m] ω‖ +
        D * μ[fun ω' ↦ Real.exp (t * ‖Y ω'‖) - 1 - t * ‖Y ω'‖ | m] ω ≤ b) :
    ∫ ω in A, Real.cosh (t * ‖X ω + Y ω‖) ∂μ ≤ (1 + b) * ∫ ω in A, Real.cosh (t * ‖X ω‖) ∂μ := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have hX0 : StronglyMeasurable[m0] X := hX_meas.mono hm
  let E_M : ℕ → Set Ω := fun M ↦ {ω | ‖X ω‖ ≤ (M : ℝ)}
  have hEM_m : ∀ M, m.MeasurableSet' (E_M M) := fun M ↦ by
    let _ : MeasurableSpace Ω := m
    exact hX_meas.norm.measurable measurableSet_Iic
  let X_M : ℕ → Ω → E := fun M ↦ Set.indicator (E_M M) X
  have hXM_meas : ∀ M, StronglyMeasurable[m] (X_M M) := fun M ↦ hX_meas.indicator (hEM_m M)
  have hXM_bdd : ∀ M ω, ‖X_M M ω‖ ≤ (M : ℝ) := by
    intro M ω
    by_cases hω : ω ∈ E_M M
    · simp only [X_M, Set.indicator_of_mem hω]
      exact hω
    · simp only [X_M, Set.indicator_of_notMem hω, norm_zero]
      exact Nat.cast_nonneg M
  have hXM_le_X : ∀ M ω, ‖X_M M ω‖ ≤ ‖X ω‖ := fun M ω ↦ norm_indicator_le_norm_self X ω
  have hXM_tendsto : ∀ ω, Tendsto (fun M ↦ X_M M ω) atTop (nhds (X ω)) := by
    intro ω
    refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil ‖X ω‖) fun M hM ↦ ?_
    have hmem : ω ∈ E_M M := (Nat.le_ceil ‖X ω‖).trans (Nat.cast_le.mpr hM)
    simp [X_M, Set.indicator_of_mem hmem]
  have hdom_rhs : ∀ M ω, ‖Real.cosh (t * ‖X_M M ω‖)‖ ≤ Real.cosh (t * ‖X ω‖) := by
    intro M ω
    rw [Real.norm_of_nonneg (Real.cosh_pos _).le]
    exact cosh_mono_nonneg' (by positivity) (mul_le_mul_of_nonneg_left (hXM_le_X M ω) ht)
  have hdom_lhs_int : Integrable (fun ω ↦ Real.cosh (t * ‖X ω‖) * Real.exp (t * ‖Y ω‖)) μ := by
    have heq : (fun ω ↦ Real.cosh (t * ‖X ω‖) * Real.exp (t * ‖Y ω‖)) =
        fun ω ↦ Real.cosh (t * ‖X ω‖) * (Real.exp (t * ‖Y ω‖) - 1 - t * ‖Y ω‖) +
          Real.cosh (t * ‖X ω‖) +
          t * (Real.cosh (t * ‖X ω‖) * ‖Y ω‖) := by ext ω; ring
    have hXY_prod_int : Integrable (fun ω ↦ Real.cosh (t * ‖X ω‖) * ‖Y ω‖) μ := by
      rcases ht.eq_or_lt with rfl | ht_pos
      · simpa using hY_int.norm
      · refine Integrable.mono' ((hprod_int.add hcoshX_int).const_mul (1 / t)) ?_ ?_
        · exact (Real.continuous_cosh.comp_aestronglyMeasurable
            (hX0.norm.aestronglyMeasurable.const_mul t)).mul hY_int.norm.aestronglyMeasurable
        · filter_upwards with ω
          rw [Real.norm_of_nonneg (mul_nonneg (Real.cosh_pos _).le (norm_nonneg _))]
          have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have hexp2 : t * ‖Y ω‖ ≤ Real.exp (t * ‖Y ω‖ - 1) := by
            linarith [Real.add_one_le_exp (t * ‖Y ω‖ - 1)]
          have hexp3 : 2 * (t * ‖Y ω‖) ≤ Real.exp (t * ‖Y ω‖) := by
            calc 2 * (t * ‖Y ω‖) ≤ Real.exp 1 * Real.exp (t * ‖Y ω‖ - 1) :=
                  mul_le_mul hexp1 hexp2 (by positivity) (by positivity)
              _ = Real.exp (1 + (t * ‖Y ω‖ - 1)) := (Real.exp_add _ _).symm
              _ = Real.exp (t * ‖Y ω‖) := by ring_nf
          have h1 : t * ‖Y ω‖ ≤ (Real.exp (t * ‖Y ω‖) - 1 - t * ‖Y ω‖) + 1 := by linarith
          have h2 : Real.cosh (t * ‖X ω‖) * (t * ‖Y ω‖) ≤
              Real.cosh (t * ‖X ω‖) * ((Real.exp (t * ‖Y ω‖) - 1 - t * ‖Y ω‖) + 1) :=
            mul_le_mul_of_nonneg_left h1 (Real.cosh_pos _).le
          have h2a : Real.cosh (t * ‖X ω‖) * ((Real.exp (t * ‖Y ω‖) - 1 - t * ‖Y ω‖) + 1) =
              Real.cosh (t * ‖X ω‖) * (Real.exp (t * ‖Y ω‖) - 1 - t * ‖Y ω‖) +
                Real.cosh (t * ‖X ω‖) := by ring
          have h3 : Real.cosh (t * ‖X ω‖) * ‖Y ω‖ =
              1 / t * (Real.cosh (t * ‖X ω‖) * (t * ‖Y ω‖)) := by field_simp [ht_pos.ne']
          rw [h3]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          dsimp only [Pi.add_apply, Pi.mul_apply]
          linarith only [h2, h2a]
    rw [heq]
    exact (hprod_int.add hcoshX_int).add (hXY_prod_int.const_mul t)
  have hdom_lhs : ∀ M ω, ‖Real.cosh (t * ‖X_M M ω + Y ω‖)‖ ≤
      Real.cosh (t * ‖X ω‖) * Real.exp (t * ‖Y ω‖) := by
    intro M ω
    rw [Real.norm_of_nonneg (Real.cosh_pos _).le]
    have h1 : ‖X_M M ω + Y ω‖ ≤ ‖X ω‖ + ‖Y ω‖ :=
      (norm_add_le _ _).trans (add_le_add (hXM_le_X M ω) le_rfl)
    calc Real.cosh (t * ‖X_M M ω + Y ω‖) ≤ Real.cosh (t * (‖X ω‖ + ‖Y ω‖)) :=
          cosh_mono_nonneg' (by positivity) (mul_le_mul_of_nonneg_left h1 ht)
      _ = Real.cosh (t * ‖X ω‖ + t * ‖Y ω‖) := by ring_nf
      _ ≤ Real.cosh (t * ‖X ω‖) * Real.exp (t * ‖Y ω‖) :=
          cosh_add_le_cosh_mul_exp' _ (by positivity)
  have hlim_lhs : Tendsto (fun M ↦ ∫ ω in A, Real.cosh (t * ‖X_M M ω + Y ω‖) ∂μ) atTop
      (nhds (∫ ω in A, Real.cosh (t * ‖X ω + Y ω‖) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun ω ↦ Real.cosh (t * ‖X ω‖) * Real.exp (t * ‖Y ω‖))
      (fun M ↦ Real.continuous_cosh.comp_aestronglyMeasurable
        ((((hXM_meas M).mono hm).aestronglyMeasurable.add
          hY_int.aestronglyMeasurable).norm.const_mul t).restrict)
      hdom_lhs_int.integrableOn
      (fun M ↦ Eventually.of_forall fun ω ↦ hdom_lhs M ω)
      (Eventually.of_forall fun ω ↦ ?_)
    have hlim := ((hXM_tendsto ω).add (tendsto_const_nhds (x := Y ω))).norm.const_mul t
    exact (Real.continuous_cosh.tendsto _).comp hlim
  have hlim_rhs : Tendsto (fun M ↦ (1 + b) * ∫ ω in A, Real.cosh (t * ‖X_M M ω‖) ∂μ) atTop
      (nhds ((1 + b) * ∫ ω in A, Real.cosh (t * ‖X ω‖) ∂μ)) := by
    refine tendsto_const_nhds.mul (tendsto_integral_of_dominated_convergence
      (fun ω ↦ Real.cosh (t * ‖X ω‖))
      (fun M ↦ Real.continuous_cosh.comp_aestronglyMeasurable
        (((hXM_meas M).mono hm).norm.aestronglyMeasurable.const_mul t).restrict)
      hcoshX_int.integrableOn
      (fun M ↦ Eventually.of_forall fun ω ↦ hdom_rhs M ω)
      (Eventually.of_forall fun ω ↦ ?_))
    exact (Real.continuous_cosh.tendsto _).comp ((hXM_tendsto ω).norm.const_mul t)
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
    (Eventually.of_forall fun M ↦
      setIntegral_cosh_norm_add_le_of_bounded hm ht (hXM_meas M) (hXM_bdd M)
        hY_int hexpY_int hA hb)

/-- **Almost-everywhere conditional hyperbolic cosine drift inequality**: for any `m`-strongly
measurable `X` and integrable `Y` in a `(2, D)`-smooth Banach space,
`μ[fun ω ↦ Real.cosh (t * ‖X ω + Y ω‖) | m] ≤ᵐ[μ] fun ω ↦ (1 + (t * ‖μ[Y | m] ω‖ +
D * μ[fun ω' ↦ Real.exp (t * ‖Y ω'‖) - 1 - t * ‖Y ω'‖ | m] ω)) * Real.cosh (t * ‖X ω‖)`. -/
theorem ae_condExp_cosh_norm_add_le_drift
    {Ω E : Type*} {m m0 : MeasurableSpace Ω} (hm : m ≤ m0)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : ℝ} [IsTwoSmoothWith E D]
    {t : ℝ} (ht : 0 ≤ t)
    {X Y : Ω → E}
    (hX_meas : StronglyMeasurable[m] X)
    (hY_int : Integrable Y μ)
    (hcoshX_int : Integrable (fun ω ↦ Real.cosh (t * ‖X ω‖)) μ)
    (hcoshXY_int : Integrable (fun ω ↦ Real.cosh (t * ‖X ω + Y ω‖)) μ)
    (hexpY_int : Integrable (fun ω ↦ Real.exp (t * ‖Y ω‖) - 1 - t * ‖Y ω‖) μ)
    (hprod_int : Integrable (fun ω ↦
      Real.cosh (t * ‖X ω‖) * (Real.exp (t * ‖Y ω‖) - 1 - t * ‖Y ω‖)) μ)
    (hrhs_int : Integrable (fun ω ↦
      (1 + (t * ‖μ[Y | m] ω‖ +
        D * μ[fun ω' ↦ Real.exp (t * ‖Y ω'‖) - 1 - t * ‖Y ω'‖ | m] ω)) *
        Real.cosh (t * ‖X ω‖)) μ) :
    μ[fun ω ↦ Real.cosh (t * ‖X ω + Y ω‖) | m] ≤ᵐ[μ]
      fun ω ↦ (1 + (t * ‖μ[Y | m] ω‖ +
        D * μ[fun ω' ↦ Real.exp (t * ‖Y ω'‖) - 1 - t * ‖Y ω'‖ | m] ω)) *
        Real.cosh (t * ‖X ω‖) := by
  have : IsFiniteMeasure (μ.trim hm) := isFiniteMeasure_trim hm
  have hD_nn : 0 ≤ D := zero_le_one.trans (IsTwoSmoothWith.one_le_const (E := E) (D := D))
  let e : Ω → ℝ := fun ω ↦
    t * ‖μ[Y | m] ω‖ + D * μ[fun ω' ↦ Real.exp (t * ‖Y ω'‖) - 1 - t * ‖Y ω'‖ | m] ω
  have he_sm : StronglyMeasurable[m] e :=
    (stronglyMeasurable_condExp.norm.const_mul t).add (stronglyMeasurable_condExp.const_mul D)
  have he_meas : Measurable[m] e := he_sm.measurable
  have hrhs_sm : StronglyMeasurable[m] (fun ω ↦ (1 + e ω) * Real.cosh (t * ‖X ω‖)) :=
    (stronglyMeasurable_const.add he_sm).mul
      (Real.continuous_cosh.comp_stronglyMeasurable (hX_meas.norm.const_mul t))
  have he_nn : 0 ≤ᵐ[μ] e := by
    have hce_nn : 0 ≤ᵐ[μ] μ[fun ω' ↦ Real.exp (t * ‖Y ω'‖) - 1 - t * ‖Y ω'‖ | m] :=
      condExp_nonneg (Eventually.of_forall fun ω' ↦ exp_sub_one_sub_nonneg' _)
    exact hce_nn.mono fun ω hω ↦
      add_nonneg (mul_nonneg ht (norm_nonneg _)) (mul_nonneg hD_nn hω)
  refine ae_le_of_ae_le_trim (hm := hm)
    (ae_le_of_forall_setIntegral_le (integrable_condExp.trim hm stronglyMeasurable_condExp)
      (hrhs_int.trim hm hrhs_sm) fun A hA _ ↦ ?_)
  rw [← setIntegral_trim hm stronglyMeasurable_condExp hA,
    ← setIntegral_trim hm hrhs_sm hA, setIntegral_condExp hm hcoshXY_int hA]
  suffices heps : ∀ n : ℕ,
      ∫ ω in A, Real.cosh (t * ‖X ω + Y ω‖) ∂μ ≤
        ∫ ω in A, (1 + e ω + 1 / ((n : ℝ) + 1)) * Real.cosh (t * ‖X ω‖) ∂μ by
    have hlim_rhs : Tendsto (fun n : ℕ ↦
        ∫ ω in A, (1 + e ω + 1 / ((n : ℝ) + 1)) * Real.cosh (t * ‖X ω‖) ∂μ) atTop
        (nhds (∫ ω in A, (1 + e ω) * Real.cosh (t * ‖X ω‖) ∂μ)) := by
      have hrew : ∀ n : ℕ,
          (∫ ω in A, (1 + e ω + 1 / ((n : ℝ) + 1)) * Real.cosh (t * ‖X ω‖) ∂μ) =
          (∫ ω in A, (1 + e ω) * Real.cosh (t * ‖X ω‖) ∂μ) +
            1 / ((n : ℝ) + 1) * (∫ ω in A, Real.cosh (t * ‖X ω‖) ∂μ) := by
        intro n
        have hfn : (fun ω ↦ (1 + e ω + 1 / ((n : ℝ) + 1)) * Real.cosh (t * ‖X ω‖)) =
            fun ω ↦ (1 + e ω) * Real.cosh (t * ‖X ω‖) +
              1 / ((n : ℝ) + 1) * Real.cosh (t * ‖X ω‖) := by ext ω; ring
        rw [hfn, integral_add hrhs_int.integrableOn (hcoshX_int.const_mul _).integrableOn,
          integral_const_mul]
      simp_rw [hrew]
      have h0 : Tendsto (fun n : ℕ ↦
          (∫ ω in A, (1 + e ω) * Real.cosh (t * ‖X ω‖) ∂μ) +
            1 / ((n : ℝ) + 1) * (∫ ω in A, Real.cosh (t * ‖X ω‖) ∂μ)) atTop
          (nhds ((∫ ω in A, (1 + e ω) * Real.cosh (t * ‖X ω‖) ∂μ) +
            0 * (∫ ω in A, Real.cosh (t * ‖X ω‖) ∂μ))) :=
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.mul tendsto_const_nhds)
      simpa using h0
    exact ge_of_tendsto' hlim_rhs heps
  intro n
  set ε : ℝ := 1 / ((n : ℝ) + 1)
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  let B_k : ℕ → Set Ω := fun k ↦
    A ∩ {ω | (k : ℝ) * ε ≤ e ω ∧ e ω < ((k + 1 : ℕ) : ℝ) * ε}
  have hBk_m : ∀ k, m.MeasurableSet' (B_k k) := fun k ↦
    hA.inter ((he_meas measurableSet_Ici).inter (he_meas measurableSet_Iio))
  have hBk_meas : ∀ k, MeasurableSet (B_k k) := fun k ↦ hm _ (hBk_m k)
  have hBk_disj : Pairwise (Function.onFun Disjoint B_k) := by
    intro j k hjk
    refine Set.disjoint_left.mpr fun ω hj hk ↦ hjk ?_
    have hj_hi : e ω < ((j + 1 : ℕ) : ℝ) * ε := hj.2.2
    have hk_lo : (k : ℝ) * ε ≤ e ω := hk.2.1
    have hk_hi : e ω < ((k + 1 : ℕ) : ℝ) * ε := hk.2.2
    have hj_lo : (j : ℝ) * ε ≤ e ω := hj.2.1
    have hlt1 : (k : ℝ) < (j + 1 : ℕ) := by
      have : (k : ℝ) * ε < ((j + 1 : ℕ) : ℝ) * ε := hk_lo.trans_lt hj_hi
      exact (mul_lt_mul_iff_of_pos_right hε_pos).mp this
    have hlt2 : (j : ℝ) < (k + 1 : ℕ) := by
      have : (j : ℝ) * ε < ((k + 1 : ℕ) : ℝ) * ε := hj_lo.trans_lt hk_hi
      exact (mul_lt_mul_iff_of_pos_right hε_pos).mp this
    have hk_lt : k < j + 1 := by exact_mod_cast hlt1
    have hj_lt : j < k + 1 := by exact_mod_cast hlt2
    omega
  have hBk_union : ⋃ k : ℕ, B_k k = A ∩ {ω | 0 ≤ e ω} := by
    ext ω
    simp only [B_k, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨k, hωA, hk_lo, _⟩
      exact ⟨hωA, mul_nonneg (Nat.cast_nonneg k) hε_pos.le |>.trans hk_lo⟩
    · rintro ⟨hωA, h0⟩
      refine ⟨Nat.floor (e ω / ε), hωA, ?_, ?_⟩
      · have hfl := Nat.floor_le (div_nonneg h0 hε_pos.le)
        exact (le_div_iff₀ hε_pos).mp hfl
      · have hfl := Nat.lt_floor_add_one (e ω / ε)
        push_cast
        exact (div_lt_iff₀ hε_pos).mp hfl
  have hA_ae : A =ᵐ[μ] ⋃ k : ℕ, B_k k := by
    rw [hBk_union]
    filter_upwards [he_nn] with ω hω
    dsimp only [Pi.zero_apply] at hω
    exact ⟨fun hAω ↦ ⟨hAω, hω⟩, fun h ↦ h.1⟩
  have hrhs_n_int : Integrable (fun ω ↦ (1 + e ω + ε) * Real.cosh (t * ‖X ω‖)) μ := by
    have hrew : (fun ω ↦ (1 + e ω + ε) * Real.cosh (t * ‖X ω‖)) =
        fun ω ↦ (1 + e ω) * Real.cosh (t * ‖X ω‖) + ε * Real.cosh (t * ‖X ω‖) := by ext ω; ring
    rw [hrew]
    exact hrhs_int.add (hcoshX_int.const_mul ε)
  let U : ℕ → Set Ω := fun N ↦ ⋃ k ∈ Finset.range N, B_k k
  have hU_mono : Monotone U := fun N M hNM ↦
    Set.biUnion_mono (Finset.range_mono hNM) fun _ _ ↦ Subset.rfl
  have hU_union : ⋃ N : ℕ, U N = ⋃ k : ℕ, B_k k := by
    ext ω
    simp only [U, mem_iUnion, Finset.mem_range]
    exact ⟨fun ⟨_, k, _, hk⟩ ↦ ⟨k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨k + 1, k, Nat.lt_succ_self k, hk⟩⟩
  have hlim_lhs : Tendsto (fun N : ℕ ↦ ∫ ω in U N, Real.cosh (t * ‖X ω + Y ω‖) ∂μ) atTop
      (nhds (∫ ω in A, Real.cosh (t * ‖X ω + Y ω‖) ∂μ)) := by
    rw [setIntegral_congr_set hA_ae, ← hU_union]
    exact tendsto_setIntegral_of_monotone (fun N ↦ (Finset.range N).measurableSet_biUnion
      fun k _ ↦ hBk_meas k) hU_mono hcoshXY_int.integrableOn
  have hlim_rhs : Tendsto (fun N : ℕ ↦
      ∫ ω in U N, (1 + e ω + ε) * Real.cosh (t * ‖X ω‖) ∂μ) atTop
      (nhds (∫ ω in A, (1 + e ω + ε) * Real.cosh (t * ‖X ω‖) ∂μ)) := by
    rw [setIntegral_congr_set hA_ae, ← hU_union]
    exact tendsto_setIntegral_of_monotone (fun N ↦ (Finset.range N).measurableSet_biUnion
      fun k _ ↦ hBk_meas k) hU_mono hrhs_n_int.integrableOn
  refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall fun N ↦ ?_)
  dsimp only
  have hfin_lhs : ∫ ω in U N, Real.cosh (t * ‖X ω + Y ω‖) ∂μ =
      ∑ k ∈ Finset.range N, ∫ ω in B_k k, Real.cosh (t * ‖X ω + Y ω‖) ∂μ :=
    integral_biUnion_finset (Finset.range N) (fun k _ ↦ hBk_meas k)
      (hBk_disj.set_pairwise _) fun _ _ ↦ hcoshXY_int.integrableOn
  have hfin_rhs : ∫ ω in U N, (1 + e ω + ε) * Real.cosh (t * ‖X ω‖) ∂μ =
      ∑ k ∈ Finset.range N, ∫ ω in B_k k, (1 + e ω + ε) * Real.cosh (t * ‖X ω‖) ∂μ :=
    integral_biUnion_finset (Finset.range N) (fun k _ ↦ hBk_meas k)
      (hBk_disj.set_pairwise _) fun _ _ ↦ hrhs_n_int.integrableOn
  rw [hfin_lhs, hfin_rhs]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hstep1 := setIntegral_cosh_norm_add_le_drift (D := D) hm ht hX_meas hY_int
    hcoshX_int hexpY_int hprod_int (hBk_m k)
    (Eventually.of_forall fun ω hω ↦ hω.2.2.le)
  have hstep2 : (1 + ((k + 1 : ℕ) : ℝ) * ε) * ∫ ω in B_k k, Real.cosh (t * ‖X ω‖) ∂μ ≤
      ∫ ω in B_k k, (1 + e ω + ε) * Real.cosh (t * ‖X ω‖) ∂μ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hcoshX_int.const_mul _).integrableOn
      hrhs_n_int.integrableOn (hBk_meas k) fun ω hω ↦ ?_
    have hk_le : ((k + 1 : ℕ) : ℝ) * ε ≤ e ω + ε := by
      push_cast; linarith [hω.2.1]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.cosh_pos _).le
  exact hstep1.trans hstep2

/-- **One-step set-integral hyperbolic cosine bound** for conditionally centered `Y` (with factor
`D ^ 2`): specialization of `setIntegral_cosh_norm_add_le_drift`. -/
theorem setIntegral_cosh_norm_add_le_of_condExp_zero
    {Ω E : Type*} {m m0 : MeasurableSpace Ω} (hm : m ≤ m0)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : ℝ} [IsTwoSmoothWith E D]
    {t : ℝ} (ht : 0 ≤ t)
    {X Y : Ω → E}
    (hX_meas : StronglyMeasurable[m] X)
    (hY_int : Integrable Y μ)
    (hY_zero : μ[Y | m] =ᵐ[μ] 0)
    (hcoshX_int : Integrable (fun ω ↦ Real.cosh (t * ‖X ω‖)) μ)
    (hexpY_int : Integrable (fun ω ↦ Real.exp (t * ‖Y ω‖) - 1 - t * ‖Y ω‖) μ)
    (hprod_int : Integrable (fun ω ↦
      Real.cosh (t * ‖X ω‖) * (Real.exp (t * ‖Y ω‖) - 1 - t * ‖Y ω‖)) μ)
    {A : Set Ω} (hA : m.MeasurableSet' A)
    {b : ℝ}
    (hb : ∀ᵐ ω ∂μ, ω ∈ A →
      D ^ 2 * μ[fun ω' ↦ Real.exp (t * ‖Y ω'‖) - 1 - t * ‖Y ω'‖ | m] ω ≤ b) :
    ∫ ω in A, Real.cosh (t * ‖X ω + Y ω‖) ∂μ ≤ (1 + b) * ∫ ω in A, Real.cosh (t * ‖X ω‖) ∂μ := by
  have hD : 1 ≤ D := IsTwoSmoothWith.one_le_const (E := E) (D := D)
  have hce_nn : 0 ≤ᵐ[μ] μ[fun ω' ↦ Real.exp (t * ‖Y ω'‖) - 1 - t * ‖Y ω'‖ | m] :=
    condExp_nonneg (Eventually.of_forall fun ω' ↦ exp_sub_one_sub_nonneg' _)
  refine setIntegral_cosh_norm_add_le_drift (D := D) hm ht hX_meas hY_int hcoshX_int hexpY_int
    hprod_int hA ?_
  filter_upwards [hb, hY_zero, hce_nn] with ω hω h0 hnn hAω
  dsimp only [Pi.zero_apply] at h0 hnn
  rw [h0, norm_zero, mul_zero, zero_add]
  exact (mul_le_mul_of_nonneg_right (by nlinarith : D ≤ D ^ 2) hnn).trans (hω hAω)

/-- **Global one-step hyperbolic cosine expectation inequality**: specialization of
`setIntegral_cosh_norm_add_le_of_condExp_zero` to `A = Set.univ`. -/
theorem integral_cosh_norm_add_le_of_condExp_zero
    {Ω E : Type*} {m m0 : MeasurableSpace Ω} (hm : m ≤ m0)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : ℝ} [IsTwoSmoothWith E D]
    {t : ℝ} (ht : 0 ≤ t)
    {X Y : Ω → E}
    (hX_meas : StronglyMeasurable[m] X)
    (hY_int : Integrable Y μ)
    (hY_zero : μ[Y | m] =ᵐ[μ] 0)
    (hcoshX_int : Integrable (fun ω ↦ Real.cosh (t * ‖X ω‖)) μ)
    (hexpY_int : Integrable (fun ω ↦ Real.exp (t * ‖Y ω‖) - 1 - t * ‖Y ω‖) μ)
    (hprod_int : Integrable (fun ω ↦
      Real.cosh (t * ‖X ω‖) * (Real.exp (t * ‖Y ω‖) - 1 - t * ‖Y ω‖)) μ)
    {b : ℝ}
    (hb : (fun ω ↦ D ^ 2 * μ[fun ω' ↦ Real.exp (t * ‖Y ω'‖) - 1 - t * ‖Y ω'‖ | m] ω) ≤ᵐ[μ]
      fun _ ↦ b) :
    ∫ ω, Real.cosh (t * ‖X ω + Y ω‖) ∂μ ≤ (1 + b) * ∫ ω, Real.cosh (t * ‖X ω‖) ∂μ := by
  simpa using setIntegral_cosh_norm_add_le_of_condExp_zero hm ht hX_meas hY_int hY_zero
    hcoshX_int hexpY_int hprod_int (@MeasurableSet.univ Ω m)
    (hb.mono fun ω hω _ ↦ hω)

/-- **Almost-everywhere conditional hyperbolic cosine inequality**: for any `m`-strongly measurable
`X` and `m`-conditionally centered `Y`,
`μ[fun ω ↦ Real.cosh (t * ‖X ω + Y ω‖) | m] ≤ᵐ[μ] fun ω ↦ (1 + D ^ 2 * μ[fun ω' ↦
Real.exp (t * ‖Y ω'‖) - 1 - t * ‖Y ω'‖ | m] ω) * Real.cosh (t * ‖X ω‖)`. -/
theorem ae_condExp_cosh_norm_add_le
    {Ω E : Type*} {m m0 : MeasurableSpace Ω} (hm : m ≤ m0)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : ℝ} [IsTwoSmoothWith E D]
    {t : ℝ} (ht : 0 ≤ t)
    {X Y : Ω → E}
    (hX_meas : StronglyMeasurable[m] X)
    (hY_int : Integrable Y μ)
    (hY_zero : μ[Y | m] =ᵐ[μ] 0)
    (hcoshX_int : Integrable (fun ω ↦ Real.cosh (t * ‖X ω‖)) μ)
    (hcoshXY_int : Integrable (fun ω ↦ Real.cosh (t * ‖X ω + Y ω‖)) μ)
    (hexpY_int : Integrable (fun ω ↦ Real.exp (t * ‖Y ω‖) - 1 - t * ‖Y ω‖) μ)
    (hprod_int : Integrable (fun ω ↦
      Real.cosh (t * ‖X ω‖) * (Real.exp (t * ‖Y ω‖) - 1 - t * ‖Y ω‖)) μ)
    (hrhs_int : Integrable (fun ω ↦
      (1 + D ^ 2 * μ[fun ω' ↦ Real.exp (t * ‖Y ω'‖) - 1 - t * ‖Y ω'‖ | m] ω) *
        Real.cosh (t * ‖X ω‖)) μ) :
    μ[fun ω ↦ Real.cosh (t * ‖X ω + Y ω‖) | m] ≤ᵐ[μ]
      fun ω ↦ (1 + D ^ 2 * μ[fun ω' ↦ Real.exp (t * ‖Y ω'‖) - 1 - t * ‖Y ω'‖ | m] ω) *
        Real.cosh (t * ‖X ω‖) := by
  have hD : 1 ≤ D := IsTwoSmoothWith.one_le_const (E := E) (D := D)
  have hD_nn : 0 ≤ D := by linarith
  have hce_nn : 0 ≤ᵐ[μ] μ[fun ω' ↦ Real.exp (t * ‖Y ω'‖) - 1 - t * ‖Y ω'‖ | m] :=
    condExp_nonneg (Eventually.of_forall fun ω' ↦ exp_sub_one_sub_nonneg' _)
  have hsm_drift : StronglyMeasurable[m] (fun ω ↦
      (1 + (t * ‖μ[Y | m] ω‖ +
        D * μ[fun ω' ↦ Real.exp (t * ‖Y ω'‖) - 1 - t * ‖Y ω'‖ | m] ω)) *
        Real.cosh (t * ‖X ω‖)) :=
    (stronglyMeasurable_const.add
      ((stronglyMeasurable_condExp.norm.const_mul t).add
        (stronglyMeasurable_condExp.const_mul D))).mul
      (Real.continuous_cosh.comp_stronglyMeasurable (hX_meas.norm.const_mul t))
  have hrhs_drift_int : Integrable (fun ω ↦
      (1 + (t * ‖μ[Y | m] ω‖ +
        D * μ[fun ω' ↦ Real.exp (t * ‖Y ω'‖) - 1 - t * ‖Y ω'‖ | m] ω)) *
        Real.cosh (t * ‖X ω‖)) μ := by
    refine Integrable.mono' hrhs_int (hsm_drift.mono hm).aestronglyMeasurable ?_
    filter_upwards [hY_zero, hce_nn] with ω h0 hnn
    dsimp only [Pi.zero_apply] at h0 hnn
    rw [h0, norm_zero, mul_zero, zero_add]
    have hnn_lhs : 0 ≤ (1 + D * μ[fun ω' ↦ Real.exp (t * ‖Y ω'‖) - 1 - t * ‖Y ω'‖ | m] ω) *
        Real.cosh (t * ‖X ω‖) :=
      mul_nonneg (by nlinarith) (Real.cosh_pos _).le
    rw [Real.norm_of_nonneg hnn_lhs]
    exact mul_le_mul_of_nonneg_right
      (add_le_add_right (mul_le_mul_of_nonneg_right (by nlinarith : D ≤ D ^ 2) hnn) 1)
      (Real.cosh_pos _).le
  have hdrift := ae_condExp_cosh_norm_add_le_drift hm ht hX_meas hY_int hcoshX_int hcoshXY_int
    hexpY_int hprod_int hrhs_drift_int
  filter_upwards [hdrift, hY_zero, hce_nn] with ω hω h0 hnn
  dsimp only [Pi.zero_apply] at h0 hnn
  rw [h0, norm_zero, mul_zero, zero_add] at hω
  exact hω.trans (mul_le_mul_of_nonneg_right
    (add_le_add_right (mul_le_mul_of_nonneg_right (by nlinarith : D ≤ D ^ 2) hnn) 1)
    (Real.cosh_pos _).le)

/-! ### 2. Linear-`D` drift Pinelis supermartingale and MGF bounds -/

/-- One-step linear-`D` drift cumulant majorant
$d_i = t \|\mathbb{E}[\xi_{i+1} \mid \mathcal{F}_i]\| +
D \mathbb{E}[\exp(t \|\xi_{i+1}\|) - 1 - t \|\xi_{i+1}\| \mid \mathcal{F}_i]$. -/
@[expose]
noncomputable def pinelisDriftIncrement {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m0 : MeasurableSpace Ω} (μ : Measure Ω) (ℱ : Filtration ℕ m0) (D t : ℝ) (ξ : ℕ → Ω → E)
    (i : ℕ) : Ω → ℝ :=
  fun ω ↦ t * ‖μ[ξ (i + 1) | ℱ i] ω‖ +
    D * μ[fun ω' ↦ Real.exp (t * ‖ξ (i + 1) ω'‖) - 1 - t * ‖ξ (i + 1) ω'‖ | ℱ i] ω

/-- Linear-`D` drift Pinelis exponential supermartingale process
$G_k^{\mathrm{drift}} = \cosh(t \|M_k\|) / \prod_{i=0}^{k-1} (1 + d_i)$. -/
@[expose] noncomputable def pinelisDriftSupermartingale {Ω E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m0 : MeasurableSpace Ω} (μ : Measure Ω) (ℱ : Filtration ℕ m0) (D t : ℝ)
    (M ξ : ℕ → Ω → E) (k : ℕ) : Ω → ℝ :=
  fun ω ↦ Real.cosh (t * ‖M k ω‖) /
    ∏ i ∈ Finset.range k, (1 + pinelisDriftIncrement μ ℱ D t ξ i ω)

/-- Definitional unfolding of `pinelisDriftIncrement`. -/
lemma pinelisDriftIncrement_def {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m0 : MeasurableSpace Ω} (μ : Measure Ω) (ℱ : Filtration ℕ m0) (D t : ℝ) (ξ : ℕ → Ω → E)
    (i : ℕ) (ω : Ω) :
    pinelisDriftIncrement μ ℱ D t ξ i ω =
      t * ‖μ[ξ (i + 1) | ℱ i] ω‖ +
        D * μ[fun ω' ↦ Real.exp (t * ‖ξ (i + 1) ω'‖) - 1 - t * ‖ξ (i + 1) ω'‖ | ℱ i] ω :=
  rfl

/-- Definitional unfolding of `pinelisDriftSupermartingale`. -/
lemma pinelisDriftSupermartingale_def {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m0 : MeasurableSpace Ω} (μ : Measure Ω) (ℱ : Filtration ℕ m0) (D t : ℝ) (M ξ : ℕ → Ω → E)
    (k : ℕ) (ω : Ω) :
    pinelisDriftSupermartingale μ ℱ D t M ξ k ω =
      Real.cosh (t * ‖M k ω‖) /
        ∏ i ∈ Finset.range k, (1 + pinelisDriftIncrement μ ℱ D t ξ i ω) :=
  rfl

/-- `ℱ i`-strong measurability of `pinelisDriftIncrement μ ℱ D t ξ i`. -/
lemma pinelisDriftIncrement_stronglyMeasurable {Ω E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m0 : MeasurableSpace Ω} (μ : Measure Ω) (ℱ : Filtration ℕ m0) (D t : ℝ)
    (ξ : ℕ → Ω → E) (i : ℕ) :
    StronglyMeasurable[ℱ i] (pinelisDriftIncrement μ ℱ D t ξ i) := by
  unfold pinelisDriftIncrement
  exact (stronglyMeasurable_condExp.norm.const_mul t).add (stronglyMeasurable_condExp.const_mul D)

/-- Almost-everywhere nonnegativity of `pinelisDriftIncrement` for `0 ≤ D` and `0 ≤ t`. -/
lemma pinelisDriftIncrement_ae_nonneg {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m0 : MeasurableSpace Ω} (μ : Measure Ω) (ℱ : Filtration ℕ m0) {D t : ℝ} (hD : 0 ≤ D)
    (ht : 0 ≤ t) (ξ : ℕ → Ω → E) (i : ℕ) :
    0 ≤ᵐ[μ] pinelisDriftIncrement μ ℱ D t ξ i := by
  have hce : 0 ≤ᵐ[μ] μ[fun ω' ↦ Real.exp (t * ‖ξ (i + 1) ω'‖) - 1 - t * ‖ξ (i + 1) ω'‖ | ℱ i] :=
    condExp_nonneg (Eventually.of_forall fun ω' ↦ exp_sub_one_sub_nonneg' _)
  exact hce.mono fun ω hω ↦
    add_nonneg (mul_nonneg ht (norm_nonneg _)) (mul_nonneg hD hω)

/-- Almost-everywhere nonnegativity of `pinelisDriftSupermartingale` for `0 ≤ D` and `0 ≤ t`. -/
theorem pinelisDriftSupermartingale_ae_nonneg {Ω E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m0 : MeasurableSpace Ω} (μ : Measure Ω) (ℱ : Filtration ℕ m0)
    {D t : ℝ} (hD : 0 ≤ D) (ht : 0 ≤ t) (M ξ : ℕ → Ω → E) (k : ℕ) :
    0 ≤ᵐ[μ] pinelisDriftSupermartingale μ ℱ D t M ξ k := by
  filter_upwards [prod_one_add_ae_ge_one (pinelisDriftIncrement_ae_nonneg μ ℱ hD ht ξ) k]
    with ω hden
  exact div_nonneg (Real.cosh_pos _).le (by linarith)

private lemma ae_norm_le_mul_of_step
    {Ω E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E] {L : ℝ} {M ξ : ℕ → Ω → E}
    (hM_zero : M 0 = 0)
    (hM_step : ∀ i, M (i + 1) = M i + ξ (i + 1))
    {n : ℕ} (hξ_bdd : ∀ i < n, ∀ᵐ ω ∂μ, ‖ξ (i + 1) ω‖ ≤ L) :
    ∀ k ≤ n, ∀ᵐ ω ∂μ, ‖M k ω‖ ≤ (k : ℝ) * L := by
  intro k
  induction k with
  | zero => intro _; filter_upwards with ω; simp [hM_zero]
  | succ k ih =>
    intro hkn
    filter_upwards [ih (Nat.le_of_succ_le hkn), hξ_bdd k (Nat.lt_of_succ_le hkn)] with ω hMk hξk
    rw [hM_step k, Pi.add_apply]
    calc ‖M k ω + ξ (k + 1) ω‖ ≤ ‖M k ω‖ + ‖ξ (k + 1) ω‖ := norm_add_le _ _
      _ ≤ (k : ℝ) * L + L := add_le_add hMk hξk
      _ = ((k + 1 : ℕ) : ℝ) * L := by push_cast; ring

private lemma integrable_cosh_norm_of_step
    {Ω E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} [NormedAddCommGroup E]
    {t L : ℝ} (ht : 0 ≤ t)
    {M ξ : ℕ → Ω → E}
    (hM_adapt : StronglyAdapted ℱ M)
    (hM_zero : M 0 = 0)
    (hM_step : ∀ i, M (i + 1) = M i + ξ (i + 1))
    {n : ℕ} (hξ_bdd : ∀ i < n, ∀ᵐ ω ∂μ, ‖ξ (i + 1) ω‖ ≤ L)
    {k : ℕ} (hkn : k ≤ n) :
    Integrable (fun ω ↦ Real.cosh (t * ‖M k ω‖)) μ := by
  refine Integrable.mono' (integrable_const (Real.cosh (t * ((k : ℝ) * L)))) ?_ ?_
  · exact Real.continuous_cosh.comp_aestronglyMeasurable
      (((hM_adapt k).mono (ℱ.le k)).norm.aestronglyMeasurable.const_mul t)
  · filter_upwards [ae_norm_le_mul_of_step hM_zero hM_step hξ_bdd k hkn] with ω hω
    rw [Real.norm_of_nonneg (Real.cosh_pos _).le]
    exact cosh_mono_nonneg' (by positivity) (mul_le_mul_of_nonneg_left hω ht)

private lemma integral_exp_le_two_mul_cosh_of_step
    {Ω E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} [NormedAddCommGroup E]
    {t L : ℝ} (ht : 0 ≤ t)
    {M ξ : ℕ → Ω → E}
    (hM_adapt : StronglyAdapted ℱ M)
    (hM_zero : M 0 = 0)
    (hM_step : ∀ i, M (i + 1) = M i + ξ (i + 1))
    {n : ℕ} (hξ_bdd : ∀ i < n, ∀ᵐ ω ∂μ, ‖ξ (i + 1) ω‖ ≤ L) :
    ∫ ω, Real.exp (t * ‖M n ω‖) ∂μ ≤ 2 * ∫ ω, Real.cosh (t * ‖M n ω‖) ∂μ := by
  have hexp_int : Integrable (fun ω ↦ Real.exp (t * ‖M n ω‖)) μ := by
    refine Integrable.mono' (integrable_const (Real.exp (t * ((n : ℝ) * L)))) ?_ ?_
    · exact Real.continuous_exp.comp_aestronglyMeasurable
        (((hM_adapt n).mono (ℱ.le n)).norm.aestronglyMeasurable.const_mul t)
    · filter_upwards [ae_norm_le_mul_of_step hM_zero hM_step hξ_bdd n le_rfl] with ω hω
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω ht)
  have hcosh_int := integrable_cosh_norm_of_step ht hM_adapt hM_zero hM_step hξ_bdd le_rfl
  rw [← integral_const_mul]
  refine integral_mono hexp_int (hcosh_int.const_mul 2) fun ω ↦ ?_
  rw [Real.cosh_eq]
  linarith [Real.exp_pos (-(t * ‖M n ω‖))]

private lemma supermartingale_cosh_div_prod
    {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0}
    [NormedAddCommGroup E]
    {t L : ℝ} (ht : 0 ≤ t)
    {M ξ : ℕ → Ω → E}
    (hM_adapt : StronglyAdapted ℱ M)
    (hM_zero : M 0 = 0)
    (hM_step : ∀ i, M (i + 1) = M i + ξ (i + 1))
    {n : ℕ}
    (hξ_bdd : ∀ i < n, ∀ᵐ ω ∂μ, ‖ξ (i + 1) ω‖ ≤ L)
    (e : ℕ → Ω → ℝ)
    (he_sm : ∀ i, StronglyMeasurable[ℱ i] (e i))
    (he_nn : ∀ i, 0 ≤ᵐ[μ] e i)
    (hstep : ∀ k < n,
      μ[fun ω ↦ Real.cosh (t * ‖M k ω + ξ (k + 1) ω‖) | ℱ k] ≤ᵐ[μ]
        fun ω ↦ (1 + e k ω) * Real.cosh (t * ‖M k ω‖)) :
    Supermartingale
      (fun k ω ↦ Real.cosh (t * ‖M (min k n) ω‖) /
        ∏ i ∈ Finset.range (min k n), (1 + e i ω)) ℱ μ := by
  have hcoshM_int : ∀ k ≤ n, Integrable (fun ω ↦ Real.cosh (t * ‖M k ω‖)) μ :=
    fun k hkn ↦ integrable_cosh_norm_of_step ht hM_adapt hM_zero hM_step hξ_bdd hkn
  have hprod_den_meas : ∀ k,
      StronglyMeasurable[ℱ k] (fun ω ↦ ∏ i ∈ Finset.range k, (1 + e i ω)) := by
    intro k
    induction k with
    | zero => simp [stronglyMeasurable_const]
    | succ k ih =>
      simp_rw [Finset.prod_range_succ]
      exact (ih.mono (ℱ.mono (Nat.le_succ k))).mul
        ((stronglyMeasurable_const.add (he_sm k)).mono (ℱ.mono (Nat.le_succ k)))
  have hprod_den_ae_ge_one : ∀ k, ∀ᵐ ω ∂μ, 1 ≤ ∏ i ∈ Finset.range k, (1 + e i ω) :=
    prod_one_add_ae_ge_one he_nn
  have hG_int : ∀ k ≤ n,
      Integrable (fun ω ↦ Real.cosh (t * ‖M k ω‖) / ∏ i ∈ Finset.range k, (1 + e i ω)) μ := by
    intro k hkn
    refine Integrable.mono' (hcoshM_int k hkn) ?_ ?_
    · exact (Real.continuous_cosh.comp_aestronglyMeasurable
        (((hM_adapt k).mono (ℱ.le k)).norm.aestronglyMeasurable.const_mul t)).mul
        ((hprod_den_meas k).mono (ℱ.le k)).measurable.inv.aestronglyMeasurable
    · filter_upwards [hprod_den_ae_ge_one k] with ω hden
      have hnum_nn : 0 ≤ Real.cosh (t * ‖M k ω‖) := (Real.cosh_pos _).le
      rw [Real.norm_of_nonneg (div_nonneg hnum_nn (by linarith))]
      exact div_le_self hnum_nn hden
  have hprod_den_succ_meas : ∀ k,
      StronglyMeasurable[ℱ k] (fun ω ↦ ∏ i ∈ Finset.range (k + 1), (1 + e i ω)) := by
    intro k
    simp_rw [Finset.prod_range_succ]
    exact (hprod_den_meas k).mul (stronglyMeasurable_const.add (he_sm k))
  have hinv_den_bdd : ∀ k, ∀ᵐ ω ∂μ,
      ‖(∏ i ∈ Finset.range (k + 1), (1 + e i ω))⁻¹‖ ≤ (1 : ℝ) := by
    intro k
    filter_upwards [hprod_den_ae_ge_one (k + 1)] with ω hden
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
    exact inv_le_one_of_one_le₀ hden
  have hhadp : StronglyAdapted ℱ
      (fun k ω ↦ Real.cosh (t * ‖M (min k n) ω‖) /
        ∏ i ∈ Finset.range (min k n), (1 + e i ω)) := by
    intro k
    exact (Real.continuous_cosh.comp_stronglyMeasurable
      (((hM_adapt (min k n)).mono (ℱ.mono (min_le_left k n))).norm.const_mul t)).div
      ((hprod_den_meas (min k n)).mono (ℱ.mono (min_le_left k n)))
  refine supermartingale_nat hhadp (fun k ↦ hG_int (min k n) (min_le_right k n)) fun k ↦ ?_
  by_cases hkn : k < n
  · have hmin_k : min k n = k := Nat.min_eq_left hkn.le
    have hmin_k1 : min (k + 1) n = k + 1 := Nat.min_eq_left (Nat.succ_le_of_lt hkn)
    simp only [hmin_k, hmin_k1]
    have hcosh_step_int : Integrable (fun ω ↦ Real.cosh (t * ‖M k ω + ξ (k + 1) ω‖)) μ := by
      simpa [hM_step k] using hcoshM_int (k + 1) (Nat.succ_le_of_lt hkn)
    have hG_rew : (fun ω ↦ Real.cosh (t * ‖M (k + 1) ω‖) /
        ∏ i ∈ Finset.range (k + 1), (1 + e i ω)) =
        (fun ω ↦ (∏ i ∈ Finset.range (k + 1), (1 + e i ω))⁻¹) *
          (fun ω ↦ Real.cosh (t * ‖M k ω + ξ (k + 1) ω‖)) := by
      ext ω
      dsimp only [Pi.mul_apply]
      rw [hM_step k, Pi.add_apply, div_eq_inv_mul]
    rw [hG_rew]
    have hpull := condExp_smul_of_aestronglyMeasurable_left
      (hprod_den_succ_meas k).measurable.inv.aestronglyMeasurable
      (hcosh_step_int.bdd_mul
        ((hprod_den_succ_meas k).mono (ℱ.le k)).measurable.inv.aestronglyMeasurable
        (hinv_den_bdd k))
      hcosh_step_int
    simp only [smul_eq_mul] at hpull
    filter_upwards [hpull, hstep k hkn, hprod_den_ae_ge_one k, he_nn k] with
      ω hω_pull hω_step hden_k he_k
    dsimp only [Pi.zero_apply] at he_k
    have hω_pull' :
        μ[(fun ω ↦ (∏ i ∈ Finset.range (k + 1), (1 + e i ω))⁻¹) *
            fun ω ↦ Real.cosh (t * ‖M k ω + ξ (k + 1) ω‖) | ℱ k] ω =
          (∏ i ∈ Finset.range (k + 1), (1 + e i ω))⁻¹ *
            μ[fun x ↦ Real.cosh (t * ‖M k x + ξ (k + 1) x‖) | ℱ k] ω := hω_pull
    rw [hω_pull']
    have hden_k_pos : 0 < ∏ i ∈ Finset.range k, (1 + e i ω) := by linarith
    have he_k_pos : 0 < 1 + e k ω := by linarith
    have hden_k1_pos : 0 < ∏ i ∈ Finset.range (k + 1), (1 + e i ω) := by
      rw [Finset.prod_range_succ]
      exact mul_pos hden_k_pos he_k_pos
    have hmul := mul_le_mul_of_nonneg_left hω_step (inv_nonneg.mpr hden_k1_pos.le)
    refine hmul.trans_eq ?_
    rw [Finset.prod_range_succ]
    field_simp [hden_k_pos.ne', he_k_pos.ne']
  · push Not at hkn
    have hmin_k : min k n = n := Nat.min_eq_right hkn
    have hmin_k1 : min (k + 1) n = n := Nat.min_eq_right (hkn.trans (Nat.le_succ k))
    simp only [hmin_k, hmin_k1]
    have hadp_n : StronglyMeasurable[ℱ k]
        (fun ω ↦ Real.cosh (t * ‖M n ω‖) / ∏ i ∈ Finset.range n, (1 + e i ω)) := by
      simpa only [hmin_k] using hhadp k
    exact (Filter.EventuallyEq.of_eq
      (condExp_of_stronglyMeasurable (ℱ.le k) hadp_n (hG_int n le_rfl))).le

private lemma ae_condExp_cosh_step_drift
    {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : ℝ} [IsTwoSmoothWith E D]
    {t L : ℝ} (ht : 0 ≤ t) (hL : 0 ≤ L)
    {M ξ : ℕ → Ω → E}
    (hM_adapt : StronglyAdapted ℱ M)
    (hM_zero : M 0 = 0)
    (hM_step : ∀ i, M (i + 1) = M i + ξ (i + 1))
    {n : ℕ}
    (hξ_bdd : ∀ i < n, ∀ᵐ ω ∂μ, ‖ξ (i + 1) ω‖ ≤ L)
    {k : ℕ} (hkn : k < n) :
    μ[fun ω ↦ Real.cosh (t * ‖M k ω + ξ (k + 1) ω‖) | ℱ k] ≤ᵐ[μ]
      fun ω ↦ (1 + pinelisDriftIncrement μ ℱ D t ξ k ω) * Real.cosh (t * ‖M k ω‖) := by
  have hD_nn : 0 ≤ D := zero_le_one.trans (IsTwoSmoothWith.one_le_const (E := E) (D := D))
  have htL : 0 ≤ t * L := mul_nonneg ht hL
  have hξ_sm : StronglyMeasurable[m0] (ξ (k + 1)) := by
    have hrew : ξ (k + 1) = M (k + 1) - M k := by rw [hM_step k]; abel
    rw [hrew]
    exact ((hM_adapt (k + 1)).mono (ℱ.le (k + 1))).sub ((hM_adapt k).mono (ℱ.le k))
  have hξ_int : Integrable (ξ (k + 1)) μ :=
    Integrable.mono' (integrable_const L) hξ_sm.aestronglyMeasurable (hξ_bdd k hkn)
  have hcoshM_k : Integrable (fun ω ↦ Real.cosh (t * ‖M k ω‖)) μ :=
    integrable_cosh_norm_of_step ht hM_adapt hM_zero hM_step hξ_bdd hkn.le
  have hcosh_step_int : Integrable (fun ω ↦ Real.cosh (t * ‖M k ω + ξ (k + 1) ω‖)) μ := by
    simpa [hM_step k] using
      integrable_cosh_norm_of_step ht hM_adapt hM_zero hM_step hξ_bdd (Nat.succ_le_of_lt hkn)
  have hexpξ_int :
      Integrable (fun ω ↦ Real.exp (t * ‖ξ (k + 1) ω‖) - 1 - t * ‖ξ (k + 1) ω‖) μ := by
    refine Integrable.mono' (integrable_const (Real.exp (t * L) - 1 - t * L)) ?_ ?_
    · have hmeas : AEStronglyMeasurable (ξ (k + 1)) μ := hξ_int.aestronglyMeasurable
      exact (((Real.continuous_exp.comp_aestronglyMeasurable (hmeas.norm.const_mul t)).sub
        aestronglyMeasurable_const).sub (hmeas.norm.const_mul t))
    · filter_upwards [hξ_bdd k hkn] with ω hω
      rw [Real.norm_of_nonneg (exp_sub_one_sub_nonneg' _)]
      exact exp_sub_one_sub_mono_nonneg' (by positivity) (mul_le_mul_of_nonneg_left hω ht)
  have hprod_int : Integrable (fun ω ↦
      Real.cosh (t * ‖M k ω‖) *
        (Real.exp (t * ‖ξ (k + 1) ω‖) - 1 - t * ‖ξ (k + 1) ω‖)) μ := by
    refine Integrable.mono' (hcoshM_k.const_mul (Real.exp (t * L) - 1 - t * L)) ?_ ?_
    · exact (Real.continuous_cosh.comp_aestronglyMeasurable
        (((hM_adapt k).mono (ℱ.le k)).norm.aestronglyMeasurable.const_mul t)).mul
        hexpξ_int.aestronglyMeasurable
    · filter_upwards [hξ_bdd k hkn] with ω hω
      have h1 : 0 ≤ Real.cosh (t * ‖M k ω‖) := (Real.cosh_pos _).le
      have h2 : 0 ≤ Real.exp (t * ‖ξ (k + 1) ω‖) - 1 - t * ‖ξ (k + 1) ω‖ :=
        exp_sub_one_sub_nonneg' _
      rw [Real.norm_of_nonneg (mul_nonneg h1 h2), mul_comm]
      exact mul_le_mul_of_nonneg_right
        (exp_sub_one_sub_mono_nonneg' (by positivity) (mul_le_mul_of_nonneg_left hω ht)) h1
  have hrhs_step_int : Integrable (fun ω ↦
      (1 + pinelisDriftIncrement μ ℱ D t ξ k ω) * Real.cosh (t * ‖M k ω‖)) μ := by
    have he_bdd : ∀ᵐ ω ∂μ,
        ‖1 + pinelisDriftIncrement μ ℱ D t ξ k ω‖ ≤
          1 + (t * L + D * (Real.exp (t * L) - 1 - t * L)) := by
      have hnorm_le : ∀ᵐ ω ∂μ, ‖μ[ξ (k + 1) | ℱ k] ω‖ ≤ L :=
        ae_bdd_norm_condExp_of_ae_bdd_norm (hξ_bdd k hkn)
      have hce_le : μ[fun ω' ↦ Real.exp (t * ‖ξ (k + 1) ω'‖) - 1 - t * ‖ξ (k + 1) ω'‖ | ℱ k] ≤ᵐ[μ]
          fun _ ↦ Real.exp (t * L) - 1 - t * L := by
        have h1 : (fun ω' ↦ Real.exp (t * ‖ξ (k + 1) ω'‖) - 1 - t * ‖ξ (k + 1) ω'‖) ≤ᵐ[μ]
            fun _ ↦ Real.exp (t * L) - 1 - t * L := by
          filter_upwards [hξ_bdd k hkn] with ω' hω'
          exact exp_sub_one_sub_mono_nonneg' (by positivity) (mul_le_mul_of_nonneg_left hω' ht)
        refine (condExp_mono hexpξ_int (integrable_const _) h1).trans ?_
        rw [condExp_const (ℱ.le k)]
      filter_upwards [pinelisDriftIncrement_ae_nonneg μ ℱ hD_nn ht ξ k, hnorm_le, hce_le] with
        ω hnn hnorm hle
      unfold pinelisDriftIncrement at hnn ⊢
      dsimp only [Pi.zero_apply] at hnn
      rw [Real.norm_of_nonneg (by linarith)]
      have h1 : t * ‖μ[ξ (k + 1) | ℱ k] ω‖ ≤ t * L := mul_le_mul_of_nonneg_left hnorm ht
      have h2 : D * μ[fun ω' ↦ Real.exp (t * ‖ξ (k + 1) ω'‖) - 1 - t * ‖ξ (k + 1) ω'‖ | ℱ k] ω ≤
          D * (Real.exp (t * L) - 1 - t * L) := mul_le_mul_of_nonneg_left hle hD_nn
      linarith
    refine hcoshM_k.bdd_mul ?_ he_bdd
    exact ((stronglyMeasurable_const.add
      (pinelisDriftIncrement_stronglyMeasurable μ ℱ D t ξ k)).mono (ℱ.le k)).aestronglyMeasurable
  unfold pinelisDriftIncrement at hrhs_step_int ⊢
  exact ae_condExp_cosh_norm_add_le_drift (ℱ.le k) ht (hM_adapt k) hξ_int hcoshM_k
    hcosh_step_int hexpξ_int hprod_int hrhs_step_int

/-- **Linear-`D` drift Pinelis supermartingale**: for any `(2, D)`-smooth Banach space `E` and any
`ℱ`-adapted process `(M_k)` starting at `M 0 = 0` with bounded increments `‖ξ (i + 1)‖ ≤ L` a.s.
(`M (k + 1) = M k + ξ (k + 1)`), the stopped drift process `G^{\mathrm{drift}}_{\min(k, n)}` is
an `ℱ`-supermartingale (without requiring `M` to be a martingale). -/
theorem supermartingale_pinelisDriftSupermartingale
    {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : ℝ} [IsTwoSmoothWith E D]
    {t L : ℝ} (ht : 0 ≤ t) (hL : 0 ≤ L)
    {M ξ : ℕ → Ω → E}
    (hM_adapt : StronglyAdapted ℱ M)
    (hM_zero : M 0 = 0)
    (hM_step : ∀ i, M (i + 1) = M i + ξ (i + 1))
    {n : ℕ}
    (hξ_bdd : ∀ i < n, ∀ᵐ ω ∂μ, ‖ξ (i + 1) ω‖ ≤ L) :
    Supermartingale (fun k ↦ pinelisDriftSupermartingale μ ℱ D t M ξ (min k n)) ℱ μ := by
  have hD_nn : 0 ≤ D := zero_le_one.trans (IsTwoSmoothWith.one_le_const (E := E) (D := D))
  exact supermartingale_cosh_div_prod ht hM_adapt hM_zero hM_step hξ_bdd
    (pinelisDriftIncrement μ ℱ D t ξ)
    (pinelisDriftIncrement_stronglyMeasurable μ ℱ D t ξ)
    (pinelisDriftIncrement_ae_nonneg μ ℱ hD_nn ht ξ)
    (fun k hkn ↦ ae_condExp_cosh_step_drift (D := D) ht hL hM_adapt hM_zero hM_step hξ_bdd hkn)

private lemma integral_cosh_le_of_supermartingale_div_prod
    {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} [NormedAddCommGroup E]
    {t L P : ℝ} (ht : 0 ≤ t) (hP_pos : 0 < P)
    {M ξ : ℕ → Ω → E}
    (hM_adapt : StronglyAdapted ℱ M)
    (hM_zero : M 0 = 0)
    (hM_step : ∀ i, M (i + 1) = M i + ξ (i + 1))
    {n : ℕ} (hξ_bdd : ∀ i < n, ∀ᵐ ω ∂μ, ‖ξ (i + 1) ω‖ ≤ L)
    {e : ℕ → Ω → ℝ} (he_nn : ∀ i, 0 ≤ᵐ[μ] e i)
    (hsuper : Supermartingale
      (fun k ω ↦ Real.cosh (t * ‖M (min k n) ω‖) /
        ∏ i ∈ Finset.range (min k n), (1 + e i ω)) ℱ μ)
    (hprod_le : ∀ᵐ ω ∂μ, ∏ i ∈ Finset.range n, (1 + e i ω) ≤ P) :
    ∫ ω, Real.cosh (t * ‖M n ω‖) ∂μ ≤ P := by
  have hset := hsuper.setIntegral_le (i := 0) (j := n) (Nat.zero_le n) MeasurableSet.univ
  simp only [setIntegral_univ, Nat.zero_min, Nat.min_self] at hset
  have hG0 : ∫ ω, (Real.cosh (t * ‖M 0 ω‖) / ∏ i ∈ Finset.range 0, (1 + e i ω)) ∂μ = 1 := by
    have h0 : (fun ω ↦ Real.cosh (t * ‖M 0 ω‖) / ∏ i ∈ Finset.range 0, (1 + e i ω)) =
        fun _ ↦ (1 : ℝ) := by ext ω; rw [hM_zero]; simp
    rw [h0, integral_const, probReal_univ, one_smul]
  rw [hG0] at hset
  have hae_le_G : (fun ω ↦ Real.cosh (t * ‖M n ω‖) / P) ≤ᵐ[μ]
      (fun ω ↦ Real.cosh (t * ‖M n ω‖) / ∏ i ∈ Finset.range n, (1 + e i ω)) := by
    filter_upwards [prod_one_add_ae_ge_one he_nn n, hprod_le] with ω hge1 hle
    exact div_le_div_of_nonneg_left (Real.cosh_pos _).le (by linarith) hle
  have hint_div : ∫ ω, Real.cosh (t * ‖M n ω‖) / P ∂μ ≤ 1 := by
    have hcosh_int := integrable_cosh_norm_of_step ht hM_adapt hM_zero hM_step hξ_bdd le_rfl
    have hGn_int : Integrable
        (fun ω ↦ Real.cosh (t * ‖M n ω‖) / ∏ i ∈ Finset.range n, (1 + e i ω)) μ := by
      simpa only [Nat.min_self] using hsuper.integrable n
    exact (integral_mono_ae (hcosh_int.div_const P) hGn_int hae_le_G).trans
      (by simpa using hset)
  rw [integral_div] at hint_div
  exact (div_le_one hP_pos).mp hint_div

/-- **Linear-`D` drift hyperbolic cosine MGF bound**: for any `ℱ`-adapted process `(M_k)` starting
at `M 0 = 0` with bounded increments `‖ξ (i + 1)‖ ≤ L` a.s., if
$\sum_{i=0}^{n-1} d_i(\omega) \le B$ a.s., then $\mathbb{E}[\cosh(t \|M_n\|)] \le \exp(B)$. -/
theorem integral_cosh_norm_le_exp_of_sum_drift_le
    {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : ℝ} [IsTwoSmoothWith E D]
    {t L B : ℝ} (ht : 0 ≤ t) (hL : 0 ≤ L)
    {M ξ : ℕ → Ω → E}
    (hM_adapt : StronglyAdapted ℱ M)
    (hM_zero : M 0 = 0)
    (hM_step : ∀ i, M (i + 1) = M i + ξ (i + 1))
    {n : ℕ}
    (hξ_bdd : ∀ i < n, ∀ᵐ ω ∂μ, ‖ξ (i + 1) ω‖ ≤ L)
    (hsum_le : (fun ω ↦ ∑ i ∈ Finset.range n, pinelisDriftIncrement μ ℱ D t ξ i ω) ≤ᵐ[μ]
      fun _ ↦ B) :
    ∫ ω, Real.cosh (t * ‖M n ω‖) ∂μ ≤ Real.exp B := by
  have hD_nn : 0 ≤ D := zero_le_one.trans (IsTwoSmoothWith.one_le_const (E := E) (D := D))
  have hsuper := supermartingale_pinelisDriftSupermartingale (D := D) ht hL hM_adapt hM_zero
    hM_step hξ_bdd
  have hall_nn : ∀ᵐ ω ∂μ, ∀ i ∈ Finset.range n,
      0 ≤ pinelisDriftIncrement μ ℱ D t ξ i ω :=
    ae_all_iff.mpr fun i ↦
      (pinelisDriftIncrement_ae_nonneg μ ℱ hD_nn ht ξ i).mono fun ω hω _ ↦ hω
  refine integral_cosh_le_of_supermartingale_div_prod ht (Real.exp_pos B) hM_adapt hM_zero
    hM_step hξ_bdd (pinelisDriftIncrement_ae_nonneg μ ℱ hD_nn ht ξ) hsuper ?_
  filter_upwards [hall_nn, hsum_le] with ω hnn hsum
  have h1 : ∏ i ∈ Finset.range n, (1 + pinelisDriftIncrement μ ℱ D t ξ i ω) ≤
      ∏ i ∈ Finset.range n, Real.exp (pinelisDriftIncrement μ ℱ D t ξ i ω) :=
    Finset.prod_le_prod₀
      (fun i hi ↦ by linarith [hnn i hi])
      (fun i _ ↦ by linarith [Real.add_one_le_exp (pinelisDriftIncrement μ ℱ D t ξ i ω)])
  rw [← Real.exp_sum] at h1
  exact h1.trans (Real.exp_le_exp.mpr hsum)

/-- **Linear-`D` drift exponential MGF bound**: for any `ℱ`-adapted process `(M_k)` starting at
`M 0 = 0` with bounded increments `‖ξ (i + 1)‖ ≤ L` a.s., if $\sum_{i=0}^{n-1} d_i(\omega) \le B$
a.s., then $\mathbb{E}[\exp(t \|M_n\|)] \le 2 \exp(B)$. -/
theorem integral_exp_norm_le_two_mul_exp_of_sum_drift_le
    {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : ℝ} [IsTwoSmoothWith E D]
    {t L B : ℝ} (ht : 0 ≤ t) (hL : 0 ≤ L)
    {M ξ : ℕ → Ω → E}
    (hM_adapt : StronglyAdapted ℱ M)
    (hM_zero : M 0 = 0)
    (hM_step : ∀ i, M (i + 1) = M i + ξ (i + 1))
    {n : ℕ}
    (hξ_bdd : ∀ i < n, ∀ᵐ ω ∂μ, ‖ξ (i + 1) ω‖ ≤ L)
    (hsum_le : (fun ω ↦ ∑ i ∈ Finset.range n, pinelisDriftIncrement μ ℱ D t ξ i ω) ≤ᵐ[μ]
      fun _ ↦ B) :
    ∫ ω, Real.exp (t * ‖M n ω‖) ∂μ ≤ 2 * Real.exp B := by
  have h1 := integral_exp_le_two_mul_cosh_of_step ht hM_adapt hM_zero hM_step hξ_bdd
  have h2 := integral_cosh_norm_le_exp_of_sum_drift_le (D := D) ht hL hM_adapt hM_zero hM_step
    hξ_bdd hsum_le
  linarith

/-! ### 3. Centered `D ^ 2` Pinelis exponential supermartingale and MGF bounds -/

/-- One-step exponential cumulant majorant
$e_i = D^2 \mathbb{E}[\exp(t \|\xi_{i+1}\|) - 1 - t \|\xi_{i+1}\| \mid \mathcal{F}_i]$ (with
0-indexed `i` corresponding to step `i + 1`). -/
@[expose] noncomputable def pinelisExpIncrement {Ω E : Type*} [SeminormedAddCommGroup E]
    {m0 : MeasurableSpace Ω} (μ : Measure Ω) (ℱ : Filtration ℕ m0) (D t : ℝ) (ξ : ℕ → Ω → E)
    (i : ℕ) : Ω → ℝ :=
  fun ω ↦ D ^ 2 * μ[fun ω' ↦ Real.exp (t * ‖ξ (i + 1) ω'‖) - 1 - t * ‖ξ (i + 1) ω'‖ | ℱ i] ω

/-- Pinelis exponential supermartingale process
$G_k = \cosh(t \|M_k\|) / \prod_{i=0}^{k-1} (1 + e_i)$. -/
@[expose] noncomputable def pinelisSupermartingale {Ω E : Type*} [SeminormedAddCommGroup E]
    {m0 : MeasurableSpace Ω} (μ : Measure Ω) (ℱ : Filtration ℕ m0) (D t : ℝ) (M ξ : ℕ → Ω → E)
    (k : ℕ) : Ω → ℝ :=
  fun ω ↦ Real.cosh (t * ‖M k ω‖) /
    ∏ i ∈ Finset.range k, (1 + pinelisExpIncrement μ ℱ D t ξ i ω)

/-- Definitional unfolding of `pinelisExpIncrement`. -/
lemma pinelisExpIncrement_def {Ω E : Type*} [SeminormedAddCommGroup E]
    {m0 : MeasurableSpace Ω} (μ : Measure Ω) (ℱ : Filtration ℕ m0) (D t : ℝ) (ξ : ℕ → Ω → E)
    (i : ℕ) (ω : Ω) :
    pinelisExpIncrement μ ℱ D t ξ i ω =
      D ^ 2 * μ[fun ω' ↦ Real.exp (t * ‖ξ (i + 1) ω'‖) - 1 - t * ‖ξ (i + 1) ω'‖ | ℱ i] ω :=
  rfl

/-- Definitional unfolding of `pinelisSupermartingale`. -/
lemma pinelisSupermartingale_def {Ω E : Type*} [SeminormedAddCommGroup E]
    {m0 : MeasurableSpace Ω} (μ : Measure Ω) (ℱ : Filtration ℕ m0) (D t : ℝ) (M ξ : ℕ → Ω → E)
    (k : ℕ) (ω : Ω) :
    pinelisSupermartingale μ ℱ D t M ξ k ω =
      Real.cosh (t * ‖M k ω‖) /
        ∏ i ∈ Finset.range k, (1 + pinelisExpIncrement μ ℱ D t ξ i ω) :=
  rfl

/-- `ℱ i`-strong measurability of `pinelisExpIncrement μ ℱ D t ξ i`. -/
lemma pinelisExpIncrement_stronglyMeasurable {Ω E : Type*} [SeminormedAddCommGroup E]
    {m0 : MeasurableSpace Ω} (μ : Measure Ω) (ℱ : Filtration ℕ m0) (D t : ℝ) (ξ : ℕ → Ω → E)
    (i : ℕ) : StronglyMeasurable[ℱ i] (pinelisExpIncrement μ ℱ D t ξ i) := by
  unfold pinelisExpIncrement
  exact stronglyMeasurable_condExp.const_mul (D ^ 2)

/-- Almost-everywhere nonnegativity of `pinelisExpIncrement`. -/
lemma pinelisExpIncrement_ae_nonneg {Ω E : Type*} [SeminormedAddCommGroup E]
    {m0 : MeasurableSpace Ω} (μ : Measure Ω) (ℱ : Filtration ℕ m0) (D : ℝ) (t : ℝ)
    (ξ : ℕ → Ω → E) (i : ℕ) :
    0 ≤ᵐ[μ] pinelisExpIncrement μ ℱ D t ξ i := by
  have hce : 0 ≤ᵐ[μ] μ[fun ω' ↦ Real.exp (t * ‖ξ (i + 1) ω'‖) - 1 - t * ‖ξ (i + 1) ω'‖ | ℱ i] :=
    condExp_nonneg (Eventually.of_forall fun ω' ↦ exp_sub_one_sub_nonneg' _)
  exact hce.mono fun ω hω ↦ mul_nonneg (sq_nonneg D) hω

/-- Almost-everywhere nonnegativity of `pinelisSupermartingale`. -/
theorem pinelisSupermartingale_ae_nonneg {Ω E : Type*} [SeminormedAddCommGroup E]
    {m0 : MeasurableSpace Ω} (μ : Measure Ω) (ℱ : Filtration ℕ m0) (D t : ℝ)
    (M ξ : ℕ → Ω → E) (k : ℕ) :
    0 ≤ᵐ[μ] pinelisSupermartingale μ ℱ D t M ξ k := by
  filter_upwards [prod_one_add_ae_ge_one (pinelisExpIncrement_ae_nonneg μ ℱ D t ξ) k]
    with ω hden
  exact div_nonneg (Real.cosh_pos _).le (by linarith)

private lemma pinelisDriftIncrement_ae_le_expIncrement_of_martingale
    {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : ℝ} (hD : 1 ≤ D) {t : ℝ}
    {M ξ : ℕ → Ω → E}
    (hM_mart : Martingale M ℱ μ)
    (hM_step : ∀ i, M (i + 1) = M i + ξ (i + 1)) (i : ℕ) :
    pinelisDriftIncrement μ ℱ D t ξ i ≤ᵐ[μ] pinelisExpIncrement μ ℱ D t ξ i := by
  have hξ_zero : μ[ξ (i + 1) | ℱ i] =ᵐ[μ] 0 := by
    have hrew : ξ (i + 1) = M (i + 1) - M i := by rw [hM_step i]; abel
    rw [hrew]
    have hsub := condExp_sub (hM_mart.integrable (i + 1)) (hM_mart.integrable i) (ℱ i)
    have hself : μ[M i | ℱ i] = M i :=
      condExp_of_stronglyMeasurable (ℱ.le i) (hM_mart.stronglyMeasurable i) (hM_mart.integrable i)
    filter_upwards [hsub, hM_mart.condExp_ae_eq (Nat.le_succ i)] with ω h1 h2
    simp only [Pi.sub_apply, Pi.zero_apply] at h1 ⊢
    rw [h1, h2, hself, sub_self]
  have hce_nn : 0 ≤ᵐ[μ] μ[fun ω' ↦ Real.exp (t * ‖ξ (i + 1) ω'‖) - 1 - t * ‖ξ (i + 1) ω'‖ | ℱ i] :=
    condExp_nonneg (Eventually.of_forall fun ω' ↦ exp_sub_one_sub_nonneg' _)
  filter_upwards [hξ_zero, hce_nn] with ω h0 hnn
  unfold pinelisDriftIncrement pinelisExpIncrement
  dsimp only [Pi.zero_apply] at h0 hnn
  rw [h0, norm_zero, mul_zero, zero_add]
  exact mul_le_mul_of_nonneg_right (by nlinarith : D ≤ D ^ 2) hnn

/-- **Pinelis exponential supermartingale** for centered martingales: for any `(2, D)`-smooth
Banach space `E`, `ℱ`-martingale `(M_k)` starting at `M 0 = 0` with bounded increments
`‖ξ (i + 1)‖ ≤ L` a.s. (`M (k + 1) = M k + ξ (k + 1)`), the stopped process `G_{min k n}` is a
nonnegative `ℱ`-supermartingale. -/
theorem supermartingale_pinelisSupermartingale
    {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : ℝ} [IsTwoSmoothWith E D]
    {t L : ℝ} (ht : 0 ≤ t) (hL : 0 ≤ L)
    {M ξ : ℕ → Ω → E}
    (hM_mart : Martingale M ℱ μ)
    (hM_zero : M 0 = 0)
    (hM_step : ∀ i, M (i + 1) = M i + ξ (i + 1))
    {n : ℕ}
    (hξ_bdd : ∀ i < n, ∀ᵐ ω ∂μ, ‖ξ (i + 1) ω‖ ≤ L) :
    Supermartingale (fun k ↦ pinelisSupermartingale μ ℱ D t M ξ (min k n)) ℱ μ := by
  have hD : 1 ≤ D := IsTwoSmoothWith.one_le_const (E := E) (D := D)
  refine supermartingale_cosh_div_prod ht hM_mart.stronglyAdapted hM_zero hM_step hξ_bdd
    (pinelisExpIncrement μ ℱ D t ξ)
    (pinelisExpIncrement_stronglyMeasurable μ ℱ D t ξ)
    (pinelisExpIncrement_ae_nonneg μ ℱ D t ξ) fun k hkn ↦ ?_
  have hdrift := ae_condExp_cosh_step_drift (D := D) ht hL hM_mart.stronglyAdapted hM_zero
    hM_step hξ_bdd hkn
  have hcmp := pinelisDriftIncrement_ae_le_expIncrement_of_martingale hD (t := t) hM_mart hM_step k
  filter_upwards [hdrift, hcmp] with ω h1 h2
  exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.cosh_pos _).le)

/-- **Product hyperbolic cosine bound**: if each increment cumulant majorant
`pinelisExpIncrement μ ℱ D t ξ i` is almost surely bounded by a deterministic constant `b i ≥ 0`,
then $\mathbb{E}[\cosh(t \|M_n\|)] \le \prod_{i=0}^{n-1} (1 + b_i)$. -/
theorem integral_cosh_norm_le_prod
    {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : ℝ} [IsTwoSmoothWith E D]
    {t L : ℝ} (ht : 0 ≤ t) (hL : 0 ≤ L)
    {M ξ : ℕ → Ω → E}
    (hM_mart : Martingale M ℱ μ)
    (hM_zero : M 0 = 0)
    (hM_step : ∀ i, M (i + 1) = M i + ξ (i + 1))
    {n : ℕ}
    (hξ_bdd : ∀ i < n, ∀ᵐ ω ∂μ, ‖ξ (i + 1) ω‖ ≤ L)
    {b : ℕ → ℝ}
    (hb_nn : ∀ i < n, 0 ≤ b i)
    (hb_ae : ∀ i < n, pinelisExpIncrement μ ℱ D t ξ i ≤ᵐ[μ] fun _ ↦ b i) :
    ∫ ω, Real.cosh (t * ‖M n ω‖) ∂μ ≤ ∏ i ∈ Finset.range n, (1 + b i) := by
  have hsuper :=
    supermartingale_pinelisSupermartingale (D := D) ht hL hM_mart hM_zero hM_step hξ_bdd
  have hP_pos : 0 < ∏ i ∈ Finset.range n, (1 + b i) := Finset.prod_pos fun i hi ↦ by
    have := hb_nn i (Finset.mem_range.mp hi); linarith
  have hall_nn : ∀ᵐ ω ∂μ, ∀ i ∈ Finset.range n,
      0 ≤ pinelisExpIncrement μ ℱ D t ξ i ω :=
    ae_all_iff.mpr fun i ↦
      (pinelisExpIncrement_ae_nonneg μ ℱ D t ξ i).mono fun ω hω _ ↦ hω
  have hall_le : ∀ᵐ ω ∂μ, ∀ i ∈ Finset.range n,
      pinelisExpIncrement μ ℱ D t ξ i ω ≤ b i :=
    ae_all_iff.mpr fun i ↦ by
      by_cases hi : i < n
      · exact (hb_ae i hi).mono fun ω hω _ ↦ hω
      · exact Eventually.of_forall fun ω hmem ↦ absurd (Finset.mem_range.mp hmem) hi
  refine integral_cosh_le_of_supermartingale_div_prod ht hP_pos hM_mart.stronglyAdapted hM_zero
    hM_step hξ_bdd (pinelisExpIncrement_ae_nonneg μ ℱ D t ξ) hsuper ?_
  filter_upwards [hall_nn, hall_le] with ω hnn hle
  exact Finset.prod_le_prod₀
    (fun i hi ↦ by linarith [hnn i hi])
    (fun i hi ↦ by linarith [hle i hi])

/-- **Exponential MGF bound from per-step bounds**:
$\mathbb{E}[\exp(t \|M_n\|)] \le 2 \exp(\sum_{i=0}^{n-1} b_i)$. -/
theorem integral_exp_norm_le_two_mul_exp_sum
    {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : ℝ} [IsTwoSmoothWith E D]
    {t L : ℝ} (ht : 0 ≤ t) (hL : 0 ≤ L)
    {M ξ : ℕ → Ω → E}
    (hM_mart : Martingale M ℱ μ)
    (hM_zero : M 0 = 0)
    (hM_step : ∀ i, M (i + 1) = M i + ξ (i + 1))
    {n : ℕ}
    (hξ_bdd : ∀ i < n, ∀ᵐ ω ∂μ, ‖ξ (i + 1) ω‖ ≤ L)
    {b : ℕ → ℝ}
    (hb_nn : ∀ i < n, 0 ≤ b i)
    (hb_ae : ∀ i < n, pinelisExpIncrement μ ℱ D t ξ i ≤ᵐ[μ] fun _ ↦ b i) :
    ∫ ω, Real.exp (t * ‖M n ω‖) ∂μ ≤ 2 * Real.exp (∑ i ∈ Finset.range n, b i) := by
  have h1 := integral_exp_le_two_mul_cosh_of_step ht hM_mart.stronglyAdapted hM_zero hM_step hξ_bdd
  have h2 := integral_cosh_norm_le_prod (D := D) ht hL hM_mart hM_zero hM_step hξ_bdd hb_nn hb_ae
  have h3 : ∏ i ∈ Finset.range n, (1 + b i) ≤ Real.exp (∑ i ∈ Finset.range n, b i) := by
    rw [Real.exp_sum]
    exact Finset.prod_le_prod₀
      (fun i hi ↦ by have := hb_nn i (Finset.mem_range.mp hi); linarith)
      (fun i _ ↦ by linarith [Real.add_one_le_exp (b i)])
  linarith

/-- **Cumulative hyperbolic cosine MGF bound**: if `0 ≤ t`, `0 ≤ L`, `‖ξ (i + 1) ω‖ ≤ L` a.e. for
`i < n`, and $\sum_{i=0}^{n-1} e_i(\omega) \le B$ a.s., then
$\mathbb{E}[\cosh(t \|M_n\|)] \le \exp(B)$. -/
theorem integral_cosh_norm_le_exp_of_sum_le
    {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : ℝ} [IsTwoSmoothWith E D]
    {t L B : ℝ} (ht : 0 ≤ t) (hL : 0 ≤ L)
    {M ξ : ℕ → Ω → E}
    (hM_mart : Martingale M ℱ μ)
    (hM_zero : M 0 = 0)
    (hM_step : ∀ i, M (i + 1) = M i + ξ (i + 1))
    {n : ℕ}
    (hξ_bdd : ∀ i < n, ∀ᵐ ω ∂μ, ‖ξ (i + 1) ω‖ ≤ L)
    (hsum_le : (fun ω ↦ ∑ i ∈ Finset.range n, pinelisExpIncrement μ ℱ D t ξ i ω) ≤ᵐ[μ]
      fun _ ↦ B) :
    ∫ ω, Real.cosh (t * ‖M n ω‖) ∂μ ≤ Real.exp B := by
  have hD : 1 ≤ D := IsTwoSmoothWith.one_le_const (E := E) (D := D)
  have hall_cmp : ∀ᵐ ω ∂μ, ∀ i ∈ Finset.range n,
      pinelisDriftIncrement μ ℱ D t ξ i ω ≤ pinelisExpIncrement μ ℱ D t ξ i ω :=
    ae_all_iff.mpr fun i ↦
      (pinelisDriftIncrement_ae_le_expIncrement_of_martingale hD (t := t) hM_mart hM_step i).mono
        fun ω hω _ ↦ hω
  refine integral_cosh_norm_le_exp_of_sum_drift_le (D := D) ht hL hM_mart.stronglyAdapted hM_zero
    hM_step hξ_bdd ?_
  filter_upwards [hall_cmp, hsum_le] with ω hcmp hsum
  exact (Finset.sum_le_sum fun i hi ↦ hcmp i hi).trans hsum

/-- **Cumulative exponential MGF bound**: if `0 ≤ t`, `0 ≤ L`, `‖ξ (i + 1) ω‖ ≤ L` a.e. for
`i < n`, and $\sum_{i=0}^{n-1} e_i(\omega) \le B$ a.s., then
$\mathbb{E}[\exp(t \|M_n\|)] \le 2 \exp(B)$. -/
theorem integral_exp_norm_le_two_mul_exp_of_sum_le
    {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : ℝ} [IsTwoSmoothWith E D]
    {t L B : ℝ} (ht : 0 ≤ t) (hL : 0 ≤ L)
    {M ξ : ℕ → Ω → E}
    (hM_mart : Martingale M ℱ μ)
    (hM_zero : M 0 = 0)
    (hM_step : ∀ i, M (i + 1) = M i + ξ (i + 1))
    {n : ℕ}
    (hξ_bdd : ∀ i < n, ∀ᵐ ω ∂μ, ‖ξ (i + 1) ω‖ ≤ L)
    (hsum_le : (fun ω ↦ ∑ i ∈ Finset.range n, pinelisExpIncrement μ ℱ D t ξ i ω) ≤ᵐ[μ]
      fun _ ↦ B) :
    ∫ ω, Real.exp (t * ‖M n ω‖) ∂μ ≤ 2 * Real.exp B := by
  have h1 := integral_exp_le_two_mul_cosh_of_step ht hM_mart.stronglyAdapted hM_zero hM_step hξ_bdd
  have h2 :=
    integral_cosh_norm_le_exp_of_sum_le (D := D) ht hL hM_mart hM_zero hM_step hξ_bdd hsum_le
  linarith

end Papers.arxiv_2512_10012
