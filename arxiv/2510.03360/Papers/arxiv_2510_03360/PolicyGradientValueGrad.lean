module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zelin Zhao, Zongyi Li, Kimia Hassibi,
   Kamyar Azizzadenesheli, Junchi Yan, H. Jane Bae, Di Zhou, Anima Anandkumar, "Physics-informed
   Neural-operator Predictive Control for Drag Reduction in Turbulent Flows", arXiv:2510.03360
   (v1), https://arxiv.org/abs/2510.03360. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2510_03360.PolicyGradientSeries
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Parameter Fréchet Derivative of the State-Value Function

This module derives the existence, uniform finite-horizon convergence, Bellman recursion, and
chain-rule Leibniz integral formula (Eq. (17)–Eq. (22), `texts/6_appendix.tex:57`) for the
parameter Fréchet derivative $D_\theta V^{\mu_\theta}(x)$ in Appendix B of Z. Zhao et al.,
*Physics-informed Neural-operator Predictive Control for Drag Reduction in Turbulent Flows*,
`arXiv:2510.03360v1`, under standard Lean axioms.

## Main Results

* `Papers.arxiv_2510_03360.hasFDerivAt_stateValue`: existence of the Fréchet derivative
  $D_\theta V^{\mu_\theta}(x)$ equal to `stateValueGradSeries`.
* `Papers.arxiv_2510_03360.fderiv_stateValue_eq_actionValue_comp`: identity
  $D_\theta V^{\mu_\theta}(x) = D_\theta Q^{\mu_\theta}(x, \mu_\theta(x))$.
* `Papers.arxiv_2510_03360.fderiv_stateValue_bellman_eq` and
  `Papers.arxiv_2510_03360.fderiv_stateValue_chain_rule`: recursive Bellman equation and
  expanded chain-rule Leibniz integral representation for $D_\theta V^{\mu_\theta}(x)$.
-/

public section

namespace Papers.arxiv_2510_03360

open MeasureTheory Filter
open scoped Topology ENNReal

/-! ### Internal Parametric and Bochner Integration Helpers -/

private theorem abs_of_nonneg_le' {x B : ℝ} (h0 : 0 ≤ x) (hB : x ≤ B) : |x| ≤ B :=
  (abs_of_nonneg h0).symm ▸ hB

private theorem continuous_at_param {P Y Z : Type*} [TopologicalSpace P] [TopologicalSpace Y]
    [TopologicalSpace Z] {μ : P → Y → Z} (hμ : Continuous (Function.uncurry μ)) (θ : P) :
    Continuous (μ θ) :=
  hμ.comp ((continuous_const (y := θ)).prodMk continuous_id)

private theorem integrable_of_cont_bdd {Y E : Type*}
    [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [NormedAddCommGroup E] (μ : Measure Y) [IsFiniteMeasure μ]
    (C : ℝ) {f : Y → E} (hf_cont : Continuous f) (hf_bdd : ∀ y, ‖f y‖ ≤ C) :
    Integrable f μ :=
  (integrable_const C).mono' hf_cont.aestronglyMeasurable (Filter.Eventually.of_forall hf_bdd)

private theorem integrable_smul_of_cont_bdd {Y E : Type*}
    [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Y) [IsFiniteMeasure μ] (B C : ℝ) {w : Y → ℝ} {g : Y → E}
    (hw_cont : Continuous w) (hw_bdd : ∀ y, |w y| ≤ B)
    (hg_cont : Continuous g) (hg_bdd : ∀ y, ‖g y‖ ≤ C) :
    Integrable (fun y ↦ w y • g y) μ :=
  integrable_of_cont_bdd μ (B * C) (hw_cont.smul hg_cont) fun y ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hw_bdd y) (hg_bdd y) (norm_nonneg _) ((abs_nonneg _).trans (hw_bdd y))

private theorem continuous_integral_of_cont_bdd {P Y E : Type*}
    [TopologicalSpace P] [FirstCountableTopology P]
    [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Y) [IsFiniteMeasure μ] (C : ℝ) {F : P → Y → E}
    (hF_cont : Continuous (Function.uncurry F)) (hF_bdd : ∀ q y, ‖F q y‖ ≤ C) :
    Continuous (fun q ↦ ∫ y, F q y ∂μ) :=
  continuous_of_dominated (fun q ↦ (hF_cont.comp
      ((continuous_const (y := q)).prodMk continuous_id)).aestronglyMeasurable)
    (fun q ↦ Filter.Eventually.of_forall (hF_bdd q)) (integrable_const C)
    (Filter.Eventually.of_forall fun _ ↦ hF_cont.comp (continuous_id.prodMk continuous_const))

private theorem norm_integral_smul_le_of_mass_one {Y E : Type*}
    [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Y) [IsFiniteMeasure μ] {w : Y → ℝ} {g : Y → E} {b C : ℝ}
    (hw_cont : Continuous w) (hw_nn : ∀ y, 0 ≤ w y) (hw_mass : ∫ y, w y ∂μ = 1)
    (hw_bdd : ∀ y, w y ≤ b) (hg_cont : Continuous g) (hg_bdd : ∀ y, ‖g y‖ ≤ C) :
    ‖∫ y, w y • g y ∂μ‖ ≤ C := by
  have hy₀ : Nonempty Y := by
    by_contra! h; simp only [integral_of_isEmpty, zero_ne_one] at hw_mass
  obtain ⟨y₀⟩ := hy₀
  have hC : 0 ≤ C := (norm_nonneg (g y₀)).trans (hg_bdd y₀)
  calc
    ‖∫ y, w y • g y ∂μ‖ ≤ ∫ y, ‖w y • g y‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ y, w y * ‖g y‖ ∂μ := by
      congr 1 with y; rw [norm_smul, Real.norm_of_nonneg (hw_nn y)]
    _ ≤ ∫ y, w y * C ∂μ := by
      refine integral_mono
        (integrable_of_cont_bdd μ (b * C) (hw_cont.mul hg_cont.norm) fun y ↦ ?_)
        (integrable_of_cont_bdd μ (b * C) (hw_cont.mul continuous_const) fun y ↦ ?_)
        fun y ↦ mul_le_mul_of_nonneg_left (hg_bdd y) (hw_nn y)
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn y), abs_of_nonneg (norm_nonneg _)]
        exact mul_le_mul (hw_bdd y) (hg_bdd y) (norm_nonneg _) ((hw_nn y).trans (hw_bdd y))
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn y), abs_of_nonneg hC]
        exact mul_le_mul (hw_bdd y) le_rfl hC ((hw_nn y).trans (hw_bdd y))
    _ = C := by rw [integral_mul_const, hw_mass, one_mul]


private theorem clm_comp_add_integral_eq {Y A Θ : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (ν : Measure Y) (r' : A →L[ℝ] ℝ) (μ' : Θ →L[ℝ] A) (γ : ℝ)
    (w v : Y → ℝ) (p' : Y → A →L[ℝ] ℝ) (W : Y → Θ →L[ℝ] ℝ)
    (hv_int : Integrable (fun y ↦ v y • p' y) ν)
    (hw_int : Integrable (fun y ↦ w y • W y) ν)
    (hvc_int : Integrable (fun y ↦ v y • (p' y).comp μ') ν) :
    (r' + γ • ∫ y, v y • p' y ∂ν).comp μ' + γ • ∫ y, w y • W y ∂ν =
      r'.comp μ' + γ • ∫ y, (w y • W y + v y • (p' y).comp μ') ∂ν := by
  ext dθ
  have hw_real : Integrable (fun y ↦ w y * W y dθ) ν := by
    have h1 : (fun y ↦ w y * W y dθ) =
        fun y ↦ (ContinuousLinearMap.apply ℝ ℝ dθ) (w y • W y) :=
      funext fun _ ↦ by simp only [ContinuousLinearMap.apply_apply, smul_apply, smul_eq_mul]
    exact h1 ▸ (ContinuousLinearMap.apply ℝ ℝ dθ).integrable_comp hw_int
  have hv_real : Integrable (fun y ↦ v y * p' y (μ' dθ)) ν := by
    have h1 : (fun y ↦ v y * p' y (μ' dθ)) =
        fun y ↦ (ContinuousLinearMap.apply ℝ ℝ (μ' dθ)) (v y • p' y) :=
      funext fun _ ↦ by simp only [ContinuousLinearMap.apply_apply, smul_apply, smul_eq_mul]
    exact h1 ▸ (ContinuousLinearMap.apply ℝ ℝ (μ' dθ)).integrable_comp hv_int
  have hsum_int : Integrable (fun y ↦ w y • W y + v y • (p' y).comp μ') ν := hw_int.add hvc_int
  simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul]
  rw [ContinuousLinearMap.integral_apply hv_int (μ' dθ),
    ContinuousLinearMap.integral_apply hw_int dθ,
    ContinuousLinearMap.integral_apply hsum_int dθ]
  have h_pt : (fun y ↦ (w y • W y + v y • (p' y).comp μ') dθ) =
      fun y ↦ w y * W y dθ + v y * p' y (μ' dθ) :=
    funext fun _ ↦ by simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul]
  rw [h_pt, integral_add hw_real hv_real]
  simp only [smul_apply, smul_eq_mul]
  ring


/-! ### Finite-Horizon Induction and Fréchet Derivative of `stateValue` -/

section StateValueDerivative

variable {X A Θ : Type*} [TopologicalSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

private noncomputable def finiteHorizonValueGrad
    (ν : Measure X) (p : X → X → A → ℝ) (r : X → A → ℝ) (γ : ℝ)
    (μ : Θ → X → A) : ℕ → Θ → X → (Θ →L[ℝ] ℝ)
  | 0, _, _ => 0
  | n + 1, θ, x =>
      (fderiv ℝ
        (fun a ↦ r x a + γ * ∫ x', p x' x a * finiteHorizonValue ν p r γ (μ θ) n x' ∂ν)
        (μ θ x)).comp (fderiv ℝ (fun θ' ↦ μ θ' x) θ) +
      γ • ∫ x', p x' x (μ θ x) • finiteHorizonValueGrad ν p r γ μ n θ x' ∂ν

private theorem finiteHorizonValueGrad_induction (ν : Measure X) [IsFiniteMeasure ν]
    {p : X → X → A → ℝ} {r : X → A → ℝ} {μ : Θ → X → A} {γ b L M ε : ℝ} {θ₀ : Θ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2))
    (hr_cont : Continuous (Function.uncurry r)) (hμ_cont : Continuous (Function.uncurry μ))
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (hr_bdd : ∀ x a, |r x a| ≤ b)
    (hp_diff : ∀ x' x, Differentiable ℝ (p x' x))
    (hp_fderiv_cont : Continuous (fun q : X × X × A ↦ fderiv ℝ (p q.1 q.2.1) q.2.2))
    (hp_fderiv_bdd : ∀ x' x a, ‖fderiv ℝ (p x' x) a‖ ≤ L) (hr_diff : ∀ x, Differentiable ℝ (r x))
    (hr_fderiv_cont : Continuous (fun q : X × A ↦ fderiv ℝ (r q.1) q.2))
    (hr_fderiv_bdd : ∀ x a, ‖fderiv ℝ (r x) a‖ ≤ L)
    (hμ_diff : ∀ x, Differentiable ℝ (fun θ ↦ μ θ x))
    (hμ_fderiv_cont : Continuous (fun q : Θ × X ↦ fderiv ℝ (fun θ ↦ μ θ q.2) q.1))
    (hμ_fderiv_bdd : ∀ θ ∈ Metric.ball θ₀ ε, ∀ x, ‖fderiv ℝ (fun θ' ↦ μ θ' x) θ‖ ≤ M) (n : ℕ) :
    (∀ θ ∈ Metric.ball θ₀ ε, Continuous (finiteHorizonValueGrad ν p r γ μ n θ)) ∧
      (∀ θ ∈ Metric.ball θ₀ ε, ∀ x, ‖finiteHorizonValueGrad ν p r γ μ n θ x‖ ≤
        (L + γ * ν.real Set.univ * (b / (1 - γ)) * L) * M / (1 - γ)) ∧
      (∀ θ ∈ Metric.ball θ₀ ε, ∀ x,
        HasFDerivAt (fun θ' ↦ finiteHorizonValue ν p r γ (μ θ') n x)
          (finiteHorizonValueGrad ν p r γ μ n θ x) θ) := by
  set K := (L + γ * ν.real Set.univ * (b / (1 - γ)) * L) * M
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  induction n with
  | zero =>
    refine ⟨fun _ _ ↦ continuous_const, fun θ hθ x ↦ ?_, fun θ _ x ↦ ?_⟩
    · simp only [finiteHorizonValueGrad, norm_zero]
      have hb : 0 ≤ b := (abs_nonneg (r x 0)).trans (hr_bdd x 0)
      have hL : 0 ≤ L := (norm_nonneg _).trans (hr_fderiv_bdd x 0)
      have hM : 0 ≤ M := (norm_nonneg _).trans (hμ_fderiv_bdd θ hθ x)
      exact div_nonneg (mul_nonneg (add_nonneg hL (mul_nonneg (mul_nonneg
        (mul_nonneg hγ₀ ENNReal.toReal_nonneg) (div_nonneg hb h1γ.le)) hL)) hM) h1γ.le
    · simp only [finiteHorizonValue_zero, finiteHorizonValueGrad]
      exact hasFDerivAt_const (0 : ℝ) θ
  | succ n ih =>
    rcases ih with ⟨ih_cont, ih_bdd, ih_fderiv⟩
    have hQ_fderiv_eq : ∀ θ x,
        fderiv ℝ (fun a ↦ r x a + γ * ∫ x', p x' x a * finiteHorizonValue ν p r γ (μ θ) n x' ∂ν)
          (μ θ x) =
        fderiv ℝ (r x) (μ θ x) +
          γ • ∫ x', finiteHorizonValue ν p r γ (μ θ) n x' • fderiv ℝ (p x' x) (μ θ x) ∂ν :=
      fun θ x ↦ (hasFDerivAt_finiteHorizonActionValue ν hp_cont hr_cont
        (continuous_at_param hμ_cont θ) hp_nonneg hp_mass hp_bdd hr_bdd hp_diff hp_fderiv_cont
        hp_fderiv_bdd hr_diff n x (μ θ x)).fderiv
    have hQ_norm_le : ∀ θ x,
        ‖fderiv ℝ (fun a ↦ r x a + γ * ∫ x', p x' x a * finiteHorizonValue ν p r γ (μ θ) n x' ∂ν)
          (μ θ x)‖ ≤ L + γ * ν.real Set.univ * (b / (1 - γ)) * L := by
      intro θ x
      have hb : 0 ≤ b := (abs_nonneg (r x 0)).trans (hr_bdd x 0)
      have hB : 0 ≤ b / (1 - γ) := div_nonneg hb h1γ.le
      have hπ_cont := continuous_at_param hμ_cont θ
      rw [hQ_fderiv_eq θ x]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hγ₀]
      have h_int_le :
          ‖∫ x', finiteHorizonValue ν p r γ (μ θ) n x' • fderiv ℝ (p x' x) (μ θ x) ∂ν‖ ≤
            (b / (1 - γ) * L) * ν.real Set.univ :=
        norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun x' ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (abs_finiteHorizonValue_le ν hγ₀ hγ₁ hp_cont hr_cont hπ_cont
            hp_nonneg hp_mass hp_bdd hr_bdd n x') (hp_fderiv_bdd x' x (μ θ x)) (norm_nonneg _) hB)
      exact (add_le_add (hr_fderiv_bdd x (μ θ x))
        (mul_le_mul_of_nonneg_left h_int_le hγ₀)).trans_eq (by ring)
    refine ⟨?_, ?_, ?_⟩
    · intro θ hθ
      rcases isEmpty_or_nonempty X with hX | hne
      · exact continuous_iff_continuousAt.mpr fun x ↦ hX.elim x
      · obtain ⟨x₀⟩ := hne
        have hπ_cont := continuous_at_param hμ_cont θ
        have hB : 0 ≤ b / (1 - γ) := div_nonneg ((abs_nonneg (r x₀ 0)).trans (hr_bdd x₀ 0)) h1γ.le
        have h_eq : finiteHorizonValueGrad ν p r γ μ (n + 1) θ = fun x ↦
            (fderiv ℝ (r x) (μ θ x) +
              γ • ∫ x', finiteHorizonValue ν p r γ (μ θ) n x' • fderiv ℝ (p x' x) (μ θ x) ∂ν).comp
              (fderiv ℝ (fun θ' ↦ μ θ' x) θ) +
            γ • ∫ x', p x' x (μ θ x) • finiteHorizonValueGrad ν p r γ μ n θ x' ∂ν := by
          ext x dθ; simp only [finiteHorizonValueGrad, hQ_fderiv_eq θ x]
        rw [h_eq]
        have h1_cont : Continuous (fun x ↦ fderiv ℝ (r x) (μ θ x) +
            γ • ∫ x', finiteHorizonValue ν p r γ (μ θ) n x' •
              fderiv ℝ (p x' x) (μ θ x) ∂ν) := by
          refine (hr_fderiv_cont.comp (continuous_id.prodMk hπ_cont)).add
            (Continuous.const_smul ?_ γ)
          refine continuous_integral_of_cont_bdd ν (b / (1 - γ) * L)
            (((finiteHorizonValue_continuous ν hp_cont hr_cont hπ_cont hp_nonneg hp_mass
              hp_bdd hr_bdd n).comp continuous_snd).smul
              (hp_fderiv_cont.comp (continuous_snd.prodMk
                (continuous_fst.prodMk (hπ_cont.comp continuous_fst))))) fun x x' ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (abs_finiteHorizonValue_le ν hγ₀ hγ₁ hp_cont hr_cont hπ_cont
            hp_nonneg hp_mass hp_bdd hr_bdd n x') (hp_fderiv_bdd x' x (μ θ x)) (norm_nonneg _) hB
        have h2_cont : Continuous (fun x ↦
            ∫ x', p x' x (μ θ x) • finiteHorizonValueGrad ν p r γ μ n θ x' ∂ν) := by
          refine continuous_integral_of_cont_bdd ν (b * (K / (1 - γ)))
            ((hp_cont.comp (continuous_snd.prodMk (continuous_fst.prodMk
              (hπ_cont.comp continuous_fst)))).smul
              ((ih_cont θ hθ).comp continuous_snd)) fun x x' ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (hp_nonneg x' x (μ θ x))]
          exact mul_le_mul (hp_bdd x' x (μ θ x)) (ih_bdd θ hθ x') (norm_nonneg _)
            ((hp_nonneg x' x (μ θ x)).trans (hp_bdd x' x (μ θ x)))
        exact (h1_cont.clm_comp
          (hμ_fderiv_cont.comp ((continuous_const (y := θ)).prodMk continuous_id))).add
          (Continuous.const_smul h2_cont γ)
    · intro θ hθ x
      simp only [finiteHorizonValueGrad]
      have h1_le :
          ‖(fderiv ℝ (fun a ↦ r x a + γ *
              ∫ x', p x' x a * finiteHorizonValue ν p r γ (μ θ) n x' ∂ν) (μ θ x)).comp
            (fderiv ℝ (fun θ' ↦ μ θ' x) θ)‖ ≤ K :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hQ_norm_le θ x) (hμ_fderiv_bdd θ hθ x) (norm_nonneg _)
            ((norm_nonneg _).trans (hQ_norm_le θ x)))
      have h2_le :
          ‖∫ x', p x' x (μ θ x) • finiteHorizonValueGrad ν p r γ μ n θ x' ∂ν‖ ≤ K / (1 - γ) :=
        norm_integral_smul_le_of_mass_one ν
          (hp_cont.comp (continuous_id.prodMk
            ((continuous_const (y := x)).prodMk continuous_const)))
          (fun x' ↦ hp_nonneg x' x (μ θ x)) (hp_mass x (μ θ x))
          (fun x' ↦ hp_bdd x' x (μ θ x)) (ih_cont θ hθ) (ih_bdd θ hθ)
      calc
        ‖(fderiv ℝ (fun a ↦ r x a + γ *
              ∫ x', p x' x a * finiteHorizonValue ν p r γ (μ θ) n x' ∂ν) (μ θ x)).comp
            (fderiv ℝ (fun θ' ↦ μ θ' x) θ) +
            γ • ∫ x', p x' x (μ θ x) • finiteHorizonValueGrad ν p r γ μ n θ x' ∂ν‖
            ≤ K + γ * (K / (1 - γ)) := by
          refine (norm_add_le _ _).trans (add_le_add h1_le ?_)
          rw [norm_smul, Real.norm_of_nonneg hγ₀]
          exact mul_le_mul_of_nonneg_left h2_le hγ₀
        _ = K / (1 - γ) := by field_simp [h1γ.ne']; ring
    · intro θ hθ x
      have hb : 0 ≤ b := (abs_nonneg (r x 0)).trans (hr_bdd x 0)
      have hL : 0 ≤ L := (norm_nonneg _).trans (hr_fderiv_bdd x 0)
      have hπ_cont := continuous_at_param hμ_cont θ
      have hp_x_cont : Continuous (fun x' : X ↦ p x' x (μ θ x)) :=
        hp_cont.comp (continuous_id.prodMk ((continuous_const (y := x)).prodMk continuous_const))
      have hp'_x_cont : Continuous (fun x' : X ↦ fderiv ℝ (p x' x) (μ θ x)) :=
        hp_fderiv_cont.comp (continuous_id.prodMk
          ((continuous_const (y := x)).prodMk continuous_const))
      have hVn_cont := finiteHorizonValue_continuous (γ := γ) ν hp_cont hr_cont hπ_cont
        hp_nonneg hp_mass hp_bdd hr_bdd n
      have hVn_bdd := abs_finiteHorizonValue_le ν hγ₀ hγ₁ hp_cont hr_cont hπ_cont hp_nonneg
        hp_mass hp_bdd hr_bdd n
      set F' : Θ → X → (Θ →L[ℝ] ℝ) := fun θ' x' ↦
        p x' x (μ θ' x) • finiteHorizonValueGrad ν p r γ μ n θ' x' +
          finiteHorizonValue ν p r γ (μ θ') n x' •
            ((fderiv ℝ (p x' x) (μ θ' x)).comp (fderiv ℝ (fun θ'' ↦ μ θ'' x) θ'))
      have h_int_step :
          HasFDerivAt (fun θ' ↦ ∫ x', p x' x (μ θ' x) * finiteHorizonValue ν p r γ (μ θ') n x' ∂ν)
            (∫ x', F' θ x' ∂ν) θ := by
        refine hasFDerivAt_integral_of_dominated_of_fderiv_le
          (F' := F') (bound := fun _ ↦ b * (K / (1 - γ)) + b / (1 - γ) * (L * M))
          (s := Metric.ball θ₀ ε) (Metric.isOpen_ball.mem_nhds hθ)
          (Filter.Eventually.of_forall fun θ' ↦
            ((hp_cont.comp (continuous_id.prodMk ((continuous_const (y := x)).prodMk
              continuous_const))).mul (finiteHorizonValue_continuous ν hp_cont hr_cont
                (continuous_at_param hμ_cont θ') hp_nonneg hp_mass hp_bdd
                hr_bdd n)).aestronglyMeasurable)
          (integrable_of_cont_bdd ν (b * (b / (1 - γ))) (hp_x_cont.mul hVn_cont) fun x' ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (abs_of_nonneg_le' (hp_nonneg x' x (μ θ x)) (hp_bdd x' x (μ θ x)))
              (hVn_bdd x') (abs_nonneg _) hb)
          (((hp_x_cont.smul (ih_cont θ hθ)).add
            (hVn_cont.smul (hp'_x_cont.clm_comp_const
              (fderiv ℝ (fun θ'' ↦ μ θ'' x) θ)))).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x' θ' hθ' ↦ ?_) (integrable_const _)
          (Filter.Eventually.of_forall fun x' θ' hθ' ↦
            ((hp_diff x' x (μ θ' x)).hasFDerivAt.comp θ'
              (hμ_diff x θ').hasFDerivAt).mul (ih_fderiv θ' hθ' x'))
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_of_nonneg (hp_nonneg x' x (μ θ' x))]
          exact mul_le_mul (hp_bdd x' x (μ θ' x)) (ih_bdd θ' hθ' x') (norm_nonneg _) hb
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul
            (abs_finiteHorizonValue_le ν hγ₀ hγ₁ hp_cont hr_cont (continuous_at_param hμ_cont θ')
              hp_nonneg hp_mass hp_bdd hr_bdd n x')
            ((ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul (hp_fderiv_bdd x' x (μ θ' x)) (hμ_fderiv_bdd θ' hθ' x)
                (norm_nonneg _) hL))
            (norm_nonneg _) (div_nonneg hb h1γ.le)
      have h_eq_fn : (fun θ' ↦ finiteHorizonValue ν p r γ (μ θ') (n + 1) x) =
          fun θ' ↦ r x (μ θ' x) +
            γ * ∫ x', p x' x (μ θ' x) * finiteHorizonValue ν p r γ (μ θ') n x' ∂ν :=
        funext fun θ' ↦ finiteHorizonValue_succ ν p r γ (μ θ') n x
      rw [h_eq_fn]
      have h_comb := ((hr_diff x (μ θ x)).hasFDerivAt.comp θ (hμ_diff x θ).hasFDerivAt).add
        (h_int_step.const_mul γ)
      have h_eq_deriv : finiteHorizonValueGrad ν p r γ μ (n + 1) θ x =
          (fderiv ℝ (r x) (μ θ x)).comp (fderiv ℝ (fun θ' ↦ μ θ' x) θ) +
            γ • ∫ x', F' θ x' ∂ν := by
        simp only [finiteHorizonValueGrad]
        rw [hQ_fderiv_eq θ x]
        exact clm_comp_add_integral_eq ν (fderiv ℝ (r x) (μ θ x)) (fderiv ℝ (fun θ' ↦ μ θ' x) θ)
          γ (fun x' ↦ p x' x (μ θ x)) (finiteHorizonValue ν p r γ (μ θ) n)
          (fun x' ↦ fderiv ℝ (p x' x) (μ θ x)) (finiteHorizonValueGrad ν p r γ μ n θ)
          (integrable_smul_of_cont_bdd ν (b / (1 - γ)) L hVn_cont hVn_bdd hp'_x_cont
            fun x' ↦ hp_fderiv_bdd x' x (μ θ x))
          (integrable_smul_of_cont_bdd ν b (K / (1 - γ)) hp_x_cont
            (fun x' ↦ abs_of_nonneg_le' (hp_nonneg x' x (μ θ x)) (hp_bdd x' x (μ θ x)))
            (ih_cont θ hθ) (ih_bdd θ hθ))
          (integrable_smul_of_cont_bdd ν (b / (1 - γ)) (L * M) hVn_cont hVn_bdd
            (hp'_x_cont.clm_comp_const _) fun x' ↦ (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul (hp_fderiv_bdd x' x (μ θ x)) (hμ_fderiv_bdd θ hθ x) (norm_nonneg _) hL))
      rw [h_eq_deriv]
      exact h_comb

private theorem norm_stateValueGradSeries_sub_finiteHorizonValueGrad_le
    (ν : Measure X) [IsFiniteMeasure ν]
    {p : X → X → A → ℝ} {r : X → A → ℝ} {μ : Θ → X → A} {γ b L M ε : ℝ} {θ₀ : Θ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2))
    (hr_cont : Continuous (Function.uncurry r)) (hμ_cont : Continuous (Function.uncurry μ))
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (hr_bdd : ∀ x a, |r x a| ≤ b)
    (hp_diff : ∀ x' x, Differentiable ℝ (p x' x))
    (hp_fderiv_cont : Continuous (fun q : X × X × A ↦ fderiv ℝ (p q.1 q.2.1) q.2.2))
    (hp_fderiv_bdd : ∀ x' x a, ‖fderiv ℝ (p x' x) a‖ ≤ L) (hr_diff : ∀ x, Differentiable ℝ (r x))
    (hr_fderiv_cont : Continuous (fun q : X × A ↦ fderiv ℝ (r q.1) q.2))
    (hr_fderiv_bdd : ∀ x a, ‖fderiv ℝ (r x) a‖ ≤ L)
    (hμ_diff : ∀ x, Differentiable ℝ (fun θ ↦ μ θ x))
    (hμ_fderiv_cont : Continuous (fun q : Θ × X ↦ fderiv ℝ (fun θ ↦ μ θ q.2) q.1))
    (hμ_fderiv_bdd : ∀ θ ∈ Metric.ball θ₀ ε, ∀ x, ‖fderiv ℝ (fun θ' ↦ μ θ' x) θ‖ ≤ M)
    (n : ℕ) {θ : Θ} (hθ : θ ∈ Metric.ball θ₀ ε) (x : X) :
    ‖stateValueGradSeries ν p r γ μ θ x - finiteHorizonValueGrad ν p r γ μ n θ x‖ ≤
      ((L + γ * ν.real Set.univ * (b / (1 - γ)) * L) * M / (1 - γ) +
        (n : ℝ) * (b / (1 - γ) * L * ν.real Set.univ * M)) * γ ^ n := by
  set C₀ := (L + γ * ν.real Set.univ * (b / (1 - γ)) * L) * M / (1 - γ)
  set C₁ := b / (1 - γ) * L * ν.real Set.univ * M
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hπ_cont := continuous_at_param hμ_cont θ
  induction n generalizing x with
  | zero =>
    simp only [finiteHorizonValueGrad, sub_zero, Nat.cast_zero, zero_mul, add_zero, pow_zero,
      mul_one]
    exact norm_stateValueGradSeries_le ν hγ₀ hγ₁ hp_cont hr_cont hμ_cont hp_nonneg hp_mass
      hp_bdd hr_bdd hp_diff hp_fderiv_cont hp_fderiv_bdd hr_diff hr_fderiv_cont hr_fderiv_bdd
      hμ_fderiv_cont (hμ_fderiv_bdd θ hθ) x
  | succ n ih =>
    have hb : 0 ≤ b := (abs_nonneg (r x 0)).trans (hr_bdd x 0)
    have hp_x_cont : Continuous (fun x' : X ↦ p x' x (μ θ x)) :=
      hp_cont.comp (continuous_id.prodMk ((continuous_const (y := x)).prodMk continuous_const))
    have hp'_x_cont : Continuous (fun x' : X ↦ fderiv ℝ (p x' x) (μ θ x)) :=
      hp_fderiv_cont.comp (continuous_id.prodMk
        ((continuous_const (y := x)).prodMk continuous_const))
    have hWn := finiteHorizonValueGrad_induction ν hγ₀ hγ₁ hp_cont hr_cont hμ_cont hp_nonneg
      hp_mass hp_bdd hr_bdd hp_diff hp_fderiv_cont hp_fderiv_bdd hr_diff hr_fderiv_cont
      hr_fderiv_bdd hμ_diff hμ_fderiv_cont hμ_fderiv_bdd n
    have hS_cont := stateValueGradSeries_continuous ν hγ₀ hγ₁ hp_cont hr_cont hμ_cont hp_nonneg
      hp_mass hp_bdd hr_bdd hp_diff hp_fderiv_cont hp_fderiv_bdd hr_diff hr_fderiv_cont
      hr_fderiv_bdd hμ_fderiv_cont (hμ_fderiv_bdd θ hθ)
    rw [stateValueGradSeries_bellman_eq ν hγ₀ hγ₁ hp_cont hr_cont hμ_cont hp_nonneg hp_mass
      hp_bdd hr_bdd hp_diff hp_fderiv_cont hp_fderiv_bdd hr_diff hr_fderiv_cont hr_fderiv_bdd
      hμ_fderiv_cont (hμ_fderiv_bdd θ hθ) x]
    simp only [finiteHorizonValueGrad]
    have h_split :
        (stagePolicyGrad ν p r γ μ θ x +
            γ • ∫ x', p x' x (μ θ x) • stateValueGradSeries ν p r γ μ θ x' ∂ν) -
          ((fderiv ℝ (fun a ↦ r x a + γ *
              ∫ x', p x' x a * finiteHorizonValue ν p r γ (μ θ) n x' ∂ν) (μ θ x)).comp
            (fderiv ℝ (fun θ' ↦ μ θ' x) θ) +
            γ • ∫ x', p x' x (μ θ x) • finiteHorizonValueGrad ν p r γ μ n θ x' ∂ν) =
        ((fderiv ℝ (actionValue ν p r γ (μ θ) x) (μ θ x) -
            fderiv ℝ (fun a ↦ r x a + γ *
              ∫ x', p x' x a * finiteHorizonValue ν p r γ (μ θ) n x' ∂ν) (μ θ x)).comp
          (fderiv ℝ (fun θ' ↦ μ θ' x) θ)) +
        γ • (∫ x', p x' x (μ θ x) • stateValueGradSeries ν p r γ μ θ x' ∂ν -
          ∫ x', p x' x (μ θ x) • finiteHorizonValueGrad ν p r γ μ n θ x' ∂ν) := by
      rw [stagePolicyGrad_apply, ContinuousLinearMap.sub_comp, smul_sub]
      abel
    rw [h_split]
    have h1_le :
        ‖(fderiv ℝ (actionValue ν p r γ (μ θ) x) (μ θ x) -
            fderiv ℝ (fun a ↦ r x a + γ *
              ∫ x', p x' x a * finiteHorizonValue ν p r γ (μ θ) n x' ∂ν) (μ θ x)).comp
          (fderiv ℝ (fun θ' ↦ μ θ' x) θ)‖ ≤ C₁ * γ ^ (n + 1) := by
      have hQ_sub :
          fderiv ℝ (actionValue ν p r γ (μ θ) x) (μ θ x) -
            fderiv ℝ (fun a ↦ r x a + γ *
              ∫ x', p x' x a * finiteHorizonValue ν p r γ (μ θ) n x' ∂ν) (μ θ x) =
          γ • ∫ x', (stateValue ν p r γ (μ θ) x' - finiteHorizonValue ν p r γ (μ θ) n x') •
            fderiv ℝ (p x' x) (μ θ x) ∂ν := by
        rw [fderiv_actionValue ν hγ₀ hγ₁ hp_cont hr_cont hπ_cont hp_nonneg hp_mass hp_bdd
            hr_bdd hp_diff hp_fderiv_cont hp_fderiv_bdd hr_diff x (μ θ x),
          (hasFDerivAt_finiteHorizonActionValue ν hp_cont hr_cont hπ_cont hp_nonneg hp_mass
            hp_bdd hr_bdd hp_diff hp_fderiv_cont hp_fderiv_bdd hr_diff n x (μ θ x)).fderiv,
          add_sub_add_left_eq_sub, ← smul_sub,
          ← integral_sub
            (integrable_smul_of_cont_bdd ν (b / (1 - γ)) L
              (stateValue_continuous ν hγ₀ hγ₁ hp_cont hr_cont hπ_cont hp_nonneg hp_mass
                hp_bdd hr_bdd)
              (abs_stateValue_le ν hγ₀ hγ₁ hp_cont hr_cont hπ_cont hp_nonneg hp_mass
                hp_bdd hr_bdd) hp'_x_cont fun x' ↦ hp_fderiv_bdd x' x (μ θ x))
            (integrable_smul_of_cont_bdd ν (b / (1 - γ)) L
              (finiteHorizonValue_continuous ν hp_cont hr_cont hπ_cont hp_nonneg hp_mass
                hp_bdd hr_bdd n)
              (abs_finiteHorizonValue_le ν hγ₀ hγ₁ hp_cont hr_cont hπ_cont hp_nonneg hp_mass
                hp_bdd hr_bdd n) hp'_x_cont fun x' ↦ hp_fderiv_bdd x' x (μ θ x))]
        congr 2 with x'; rw [sub_smul]
      have hQ_sub_norm :
          ‖fderiv ℝ (actionValue ν p r γ (μ θ) x) (μ θ x) -
            fderiv ℝ (fun a ↦ r x a + γ *
              ∫ x', p x' x a * finiteHorizonValue ν p r γ (μ θ) n x' ∂ν) (μ θ x)‖ ≤
          γ * ((b * γ ^ n / (1 - γ) * L) * ν.real Set.univ) := by
        rw [hQ_sub, norm_smul, Real.norm_of_nonneg hγ₀]
        refine mul_le_mul_of_nonneg_left ?_ hγ₀
        exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun x' ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul
            (abs_stateValue_sub_finiteHorizonValue_le ν hγ₀ hγ₁ hp_cont hr_cont hπ_cont
              hp_nonneg hp_mass hp_bdd hr_bdd n x')
            (hp_fderiv_bdd x' x (μ θ x)) (norm_nonneg _)
            (div_nonneg (mul_nonneg hb (pow_nonneg hγ₀ n)) h1γ.le))
      exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hQ_sub_norm (hμ_fderiv_bdd θ hθ x) (norm_nonneg _)
          ((norm_nonneg _).trans hQ_sub_norm))).trans_eq (by simp only [C₁, pow_succ]; ring)
    have h2_le :
        ‖γ • (∫ x', p x' x (μ θ x) • stateValueGradSeries ν p r γ μ θ x' ∂ν -
          ∫ x', p x' x (μ θ x) • finiteHorizonValueGrad ν p r γ μ n θ x' ∂ν)‖ ≤
        γ * ((C₀ + (n : ℝ) * C₁) * γ ^ n) := by
      have hp_x_bdd : ∀ x', |p x' x (μ θ x)| ≤ b :=
        fun x' ↦ abs_of_nonneg_le' (hp_nonneg x' x (μ θ x)) (hp_bdd x' x (μ θ x))
      have hS_bdd := norm_stateValueGradSeries_le ν hγ₀ hγ₁ hp_cont hr_cont hμ_cont hp_nonneg
        hp_mass hp_bdd hr_bdd hp_diff hp_fderiv_cont hp_fderiv_bdd hr_diff hr_fderiv_cont
        hr_fderiv_bdd hμ_fderiv_cont (hμ_fderiv_bdd θ hθ)
      rw [← integral_sub (integrable_smul_of_cont_bdd ν b C₀ hp_x_cont hp_x_bdd hS_cont hS_bdd)
        (integrable_smul_of_cont_bdd ν b C₀ hp_x_cont hp_x_bdd (hWn.1 θ hθ) (hWn.2.1 θ hθ)),
        norm_smul, Real.norm_of_nonneg hγ₀]
      have h_sub_eq : (fun x' ↦ p x' x (μ θ x) • stateValueGradSeries ν p r γ μ θ x' -
            p x' x (μ θ x) • finiteHorizonValueGrad ν p r γ μ n θ x') =
          fun x' ↦ p x' x (μ θ x) •
            (stateValueGradSeries ν p r γ μ θ x' - finiteHorizonValueGrad ν p r γ μ n θ x') :=
        funext fun x' ↦ (smul_sub _ _ _).symm
      rw [h_sub_eq]
      exact mul_le_mul_of_nonneg_left
        (norm_integral_smul_le_of_mass_one ν hp_x_cont (fun x' ↦ hp_nonneg x' x (μ θ x))
          (hp_mass x (μ θ x)) (fun x' ↦ hp_bdd x' x (μ θ x)) (hS_cont.sub (hWn.1 θ hθ)) ih) hγ₀
    exact ((norm_add_le _ _).trans (add_le_add h1_le h2_le)).trans_eq (by push_cast; ring)

/-- Parameter Fréchet derivative of `stateValue ν p r γ (μ θ') x` at every point `θ` in
`Metric.ball θ₀ ε`. -/
theorem hasFDerivAt_stateValue_on_ball (ν : Measure X) [IsFiniteMeasure ν]
    {p : X → X → A → ℝ} {r : X → A → ℝ} {μ : Θ → X → A} {γ b L M ε : ℝ} {θ₀ θ : Θ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2))
    (hr_cont : Continuous (Function.uncurry r)) (hμ_cont : Continuous (Function.uncurry μ))
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (hr_bdd : ∀ x a, |r x a| ≤ b)
    (hp_diff : ∀ x' x, Differentiable ℝ (p x' x))
    (hp_fderiv_cont : Continuous (fun q : X × X × A ↦ fderiv ℝ (p q.1 q.2.1) q.2.2))
    (hp_fderiv_bdd : ∀ x' x a, ‖fderiv ℝ (p x' x) a‖ ≤ L) (hr_diff : ∀ x, Differentiable ℝ (r x))
    (hr_fderiv_cont : Continuous (fun q : X × A ↦ fderiv ℝ (r q.1) q.2))
    (hr_fderiv_bdd : ∀ x a, ‖fderiv ℝ (r x) a‖ ≤ L)
    (hμ_diff : ∀ x, Differentiable ℝ (fun θ' ↦ μ θ' x))
    (hμ_fderiv_cont : Continuous (fun q : Θ × X ↦ fderiv ℝ (fun θ' ↦ μ θ' q.2) q.1))
    (hμ_fderiv_bdd : ∀ θ' ∈ Metric.ball θ₀ ε, ∀ x, ‖fderiv ℝ (fun θ'' ↦ μ θ'' x) θ'‖ ≤ M)
    (hθ : θ ∈ Metric.ball θ₀ ε) (x : X) :
    HasFDerivAt (fun θ' ↦ stateValue ν p r γ (μ θ') x)
      (stateValueGradSeries ν p r γ μ θ x) θ := by
  set C₀ := (L + γ * ν.real Set.univ * (b / (1 - γ)) * L) * M / (1 - γ)
  set C₁ := b / (1 - γ) * L * ν.real Set.univ * M
  have h_unif : TendstoUniformlyOn (fun n θ' ↦ finiteHorizonValueGrad ν p r γ μ n θ' x)
      (fun θ' ↦ stateValueGradSeries ν p r γ μ θ' x) atTop (Metric.ball θ₀ ε) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    have h_lim : Tendsto (fun n : ℕ ↦ (C₀ + (n : ℝ) * C₁) * γ ^ n) atTop (𝓝 0) := by
      have h_eq : (fun n : ℕ ↦ (C₀ + (n : ℝ) * C₁) * γ ^ n) =
          fun n : ℕ ↦ C₀ * γ ^ n + C₁ * ((n : ℝ) * γ ^ n) := funext fun _ ↦ by ring
      have h0 : (0 : ℝ) = C₀ * 0 + C₁ * 0 := by ring
      rw [h_eq, h0]
      exact ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).const_mul C₀).add
        ((tendsto_self_mul_const_pow_of_lt_one hγ₀ hγ₁).const_mul C₁)
    filter_upwards [(tendsto_order.1 h_lim).2 δ hδ] with n hn θ' hθ'
    rw [dist_eq_norm]
    exact (norm_stateValueGradSeries_sub_finiteHorizonValueGrad_le ν hγ₀ hγ₁ hp_cont hr_cont
      hμ_cont hp_nonneg hp_mass hp_bdd hr_bdd hp_diff hp_fderiv_cont hp_fderiv_bdd hr_diff
      hr_fderiv_cont hr_fderiv_bdd hμ_diff hμ_fderiv_cont hμ_fderiv_bdd n hθ' x).trans_lt hn
  refine hasFDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball h_unif
    (fun n θ' hθ' ↦ (finiteHorizonValueGrad_induction ν hγ₀ hγ₁ hp_cont hr_cont hμ_cont
      hp_nonneg hp_mass hp_bdd hr_bdd hp_diff hp_fderiv_cont hp_fderiv_bdd hr_diff
      hr_fderiv_cont hr_fderiv_bdd hμ_diff hμ_fderiv_cont hμ_fderiv_bdd n).2.2 θ' hθ' x)
    (fun θ' _ ↦ ?_) hθ
  have hπ'_cont := continuous_at_param hμ_cont θ'
  simpa only [← finiteHorizonValue_eq_sum ν hp_cont hr_cont hπ'_cont hp_nonneg hp_mass hp_bdd
    hr_bdd, stateValue_apply] using
    (summable_stateValue ν hγ₀ hγ₁ hp_cont hr_cont hπ'_cont hp_nonneg hp_mass hp_bdd
      hr_bdd x).tendsto_sum_tsum_nat

/-- Parameter Fréchet derivative of `stateValue ν p r γ (μ θ) x` at `θ₀` equals
`stateValueGradSeries ν p r γ μ θ₀ x`. -/
theorem hasFDerivAt_stateValue (ν : Measure X) [IsFiniteMeasure ν]
    {p : X → X → A → ℝ} {r : X → A → ℝ} {μ : Θ → X → A} {γ b L M ε : ℝ} {θ₀ : Θ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2))
    (hr_cont : Continuous (Function.uncurry r)) (hμ_cont : Continuous (Function.uncurry μ))
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (hr_bdd : ∀ x a, |r x a| ≤ b)
    (hp_diff : ∀ x' x, Differentiable ℝ (p x' x))
    (hp_fderiv_cont : Continuous (fun q : X × X × A ↦ fderiv ℝ (p q.1 q.2.1) q.2.2))
    (hp_fderiv_bdd : ∀ x' x a, ‖fderiv ℝ (p x' x) a‖ ≤ L) (hr_diff : ∀ x, Differentiable ℝ (r x))
    (hr_fderiv_cont : Continuous (fun q : X × A ↦ fderiv ℝ (r q.1) q.2))
    (hr_fderiv_bdd : ∀ x a, ‖fderiv ℝ (r x) a‖ ≤ L)
    (hμ_diff : ∀ x, Differentiable ℝ (fun θ ↦ μ θ x))
    (hμ_fderiv_cont : Continuous (fun q : Θ × X ↦ fderiv ℝ (fun θ ↦ μ θ q.2) q.1))
    (hε : 0 < ε) (hμ_fderiv_bdd : ∀ θ ∈ Metric.ball θ₀ ε, ∀ x, ‖fderiv ℝ (fun θ' ↦ μ θ' x) θ‖ ≤ M)
    (x : X) :
    HasFDerivAt (fun θ ↦ stateValue ν p r γ (μ θ) x)
      (stateValueGradSeries ν p r γ μ θ₀ x) θ₀ :=
  hasFDerivAt_stateValue_on_ball ν hγ₀ hγ₁ hp_cont hr_cont hμ_cont hp_nonneg hp_mass hp_bdd
    hr_bdd hp_diff hp_fderiv_cont hp_fderiv_bdd hr_diff hr_fderiv_cont hr_fderiv_bdd hμ_diff
    hμ_fderiv_cont hμ_fderiv_bdd (Metric.mem_ball_self hε) x

omit [NormedSpace ℝ A] in
/-- Identity `D_θ V^{μ_θ}(x) = D_θ Q^{μ_θ}(x, μ_θ(x))` at `θ₀` induced by
`V^π(x) = Q^π(x, π(x))`. -/
theorem fderiv_stateValue_eq_actionValue_comp (ν : Measure X) [IsFiniteMeasure ν]
    {p : X → X → A → ℝ} {r : X → A → ℝ} {μ : Θ → X → A} {γ b : ℝ} {θ₀ : Θ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2))
    (hr_cont : Continuous (Function.uncurry r)) (hμ_cont : Continuous (Function.uncurry μ))
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (hr_bdd : ∀ x a, |r x a| ≤ b) (x : X) :
    fderiv ℝ (fun θ ↦ stateValue ν p r γ (μ θ) x) θ₀ =
      fderiv ℝ (fun θ ↦ actionValue ν p r γ (μ θ) x (μ θ x)) θ₀ := by
  congr 1 with θ
  exact stateValue_eq_actionValue ν hγ₀ hγ₁ hp_cont hr_cont (continuous_at_param hμ_cont θ)
    hp_nonneg hp_mass hp_bdd hr_bdd x

/-- Recursive Bellman equation for `fderiv ℝ (fun θ ↦ stateValue ν p r γ (μ θ) x) θ₀`. -/
theorem fderiv_stateValue_bellman_eq (ν : Measure X) [IsFiniteMeasure ν]
    {p : X → X → A → ℝ} {r : X → A → ℝ} {μ : Θ → X → A} {γ b L M ε : ℝ} {θ₀ : Θ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2))
    (hr_cont : Continuous (Function.uncurry r)) (hμ_cont : Continuous (Function.uncurry μ))
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (hr_bdd : ∀ x a, |r x a| ≤ b)
    (hp_diff : ∀ x' x, Differentiable ℝ (p x' x))
    (hp_fderiv_cont : Continuous (fun q : X × X × A ↦ fderiv ℝ (p q.1 q.2.1) q.2.2))
    (hp_fderiv_bdd : ∀ x' x a, ‖fderiv ℝ (p x' x) a‖ ≤ L) (hr_diff : ∀ x, Differentiable ℝ (r x))
    (hr_fderiv_cont : Continuous (fun q : X × A ↦ fderiv ℝ (r q.1) q.2))
    (hr_fderiv_bdd : ∀ x a, ‖fderiv ℝ (r x) a‖ ≤ L)
    (hμ_diff : ∀ x, Differentiable ℝ (fun θ ↦ μ θ x))
    (hμ_fderiv_cont : Continuous (fun q : Θ × X ↦ fderiv ℝ (fun θ ↦ μ θ q.2) q.1))
    (hε : 0 < ε) (hμ_fderiv_bdd : ∀ θ ∈ Metric.ball θ₀ ε, ∀ x, ‖fderiv ℝ (fun θ' ↦ μ θ' x) θ‖ ≤ M)
    (x : X) :
    fderiv ℝ (fun θ ↦ stateValue ν p r γ (μ θ) x) θ₀ =
      stagePolicyGrad ν p r γ μ θ₀ x +
        γ • ∫ x', p x' x (μ θ₀ x) •
          fderiv ℝ (fun θ ↦ stateValue ν p r γ (μ θ) x') θ₀ ∂ν := by
  have h_eq : ∀ y : X,
      fderiv ℝ (fun θ ↦ stateValue ν p r γ (μ θ) y) θ₀ = stateValueGradSeries ν p r γ μ θ₀ y :=
    fun y ↦ (hasFDerivAt_stateValue ν hγ₀ hγ₁ hp_cont hr_cont hμ_cont hp_nonneg hp_mass
      hp_bdd hr_bdd hp_diff hp_fderiv_cont hp_fderiv_bdd hr_diff hr_fderiv_cont hr_fderiv_bdd
      hμ_diff hμ_fderiv_cont hε hμ_fderiv_bdd y).fderiv
  simp_rw [h_eq]
  exact stateValueGradSeries_bellman_eq ν hγ₀ hγ₁ hp_cont hr_cont hμ_cont hp_nonneg hp_mass
    hp_bdd hr_bdd hp_diff hp_fderiv_cont hp_fderiv_bdd hr_diff hr_fderiv_cont hr_fderiv_bdd
    hμ_fderiv_cont (hμ_fderiv_bdd θ₀ (Metric.mem_ball_self hε)) x

/-- Expanded Fréchet chain-rule and Leibniz integral formula for
`fderiv ℝ (fun θ ↦ stateValue ν p r γ (μ θ) x) θ₀`. -/
theorem fderiv_stateValue_chain_rule (ν : Measure X) [IsFiniteMeasure ν]
    {p : X → X → A → ℝ} {r : X → A → ℝ} {μ : Θ → X → A} {γ b L M ε : ℝ} {θ₀ : Θ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2))
    (hr_cont : Continuous (Function.uncurry r)) (hμ_cont : Continuous (Function.uncurry μ))
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (hr_bdd : ∀ x a, |r x a| ≤ b)
    (hp_diff : ∀ x' x, Differentiable ℝ (p x' x))
    (hp_fderiv_cont : Continuous (fun q : X × X × A ↦ fderiv ℝ (p q.1 q.2.1) q.2.2))
    (hp_fderiv_bdd : ∀ x' x a, ‖fderiv ℝ (p x' x) a‖ ≤ L) (hr_diff : ∀ x, Differentiable ℝ (r x))
    (hr_fderiv_cont : Continuous (fun q : X × A ↦ fderiv ℝ (r q.1) q.2))
    (hr_fderiv_bdd : ∀ x a, ‖fderiv ℝ (r x) a‖ ≤ L)
    (hμ_diff : ∀ x, Differentiable ℝ (fun θ ↦ μ θ x))
    (hμ_fderiv_cont : Continuous (fun q : Θ × X ↦ fderiv ℝ (fun θ ↦ μ θ q.2) q.1))
    (hε : 0 < ε) (hμ_fderiv_bdd : ∀ θ ∈ Metric.ball θ₀ ε, ∀ x, ‖fderiv ℝ (fun θ' ↦ μ θ' x) θ‖ ≤ M)
    (x : X) :
    fderiv ℝ (fun θ ↦ stateValue ν p r γ (μ θ) x) θ₀ =
      (fderiv ℝ (r x) (μ θ₀ x)).comp (fderiv ℝ (fun θ ↦ μ θ x) θ₀) +
        γ • ∫ x', (p x' x (μ θ₀ x) • fderiv ℝ (fun θ ↦ stateValue ν p r γ (μ θ) x') θ₀ +
          stateValue ν p r γ (μ θ₀) x' •
            ((fderiv ℝ (p x' x) (μ θ₀ x)).comp (fderiv ℝ (fun θ ↦ μ θ x) θ₀))) ∂ν := by
  set C₀ := (L + γ * ν.real Set.univ * (b / (1 - γ)) * L) * M / (1 - γ)
  have hL : 0 ≤ L := (norm_nonneg _).trans (hr_fderiv_bdd x 0)
  have hπ_cont := continuous_at_param hμ_cont θ₀
  have hθ₀ : θ₀ ∈ Metric.ball θ₀ ε := Metric.mem_ball_self hε
  have hp_x_cont : Continuous (fun x' : X ↦ p x' x (μ θ₀ x)) :=
    hp_cont.comp (continuous_id.prodMk ((continuous_const (y := x)).prodMk continuous_const))
  have hp'_x_cont : Continuous (fun x' : X ↦ fderiv ℝ (p x' x) (μ θ₀ x)) :=
    hp_fderiv_cont.comp (continuous_id.prodMk
      ((continuous_const (y := x)).prodMk continuous_const))
  have hV_cont := stateValue_continuous ν hγ₀ hγ₁ hp_cont hr_cont hπ_cont hp_nonneg hp_mass
    hp_bdd hr_bdd
  have hV_bdd := abs_stateValue_le ν hγ₀ hγ₁ hp_cont hr_cont hπ_cont hp_nonneg hp_mass
    hp_bdd hr_bdd
  have h_eq : ∀ y : X,
      fderiv ℝ (fun θ ↦ stateValue ν p r γ (μ θ) y) θ₀ = stateValueGradSeries ν p r γ μ θ₀ y :=
    fun y ↦ (hasFDerivAt_stateValue ν hγ₀ hγ₁ hp_cont hr_cont hμ_cont hp_nonneg hp_mass
      hp_bdd hr_bdd hp_diff hp_fderiv_cont hp_fderiv_bdd hr_diff hr_fderiv_cont hr_fderiv_bdd
      hμ_diff hμ_fderiv_cont hε hμ_fderiv_bdd y).fderiv
  rw [fderiv_stateValue_bellman_eq ν hγ₀ hγ₁ hp_cont hr_cont hμ_cont hp_nonneg hp_mass
    hp_bdd hr_bdd hp_diff hp_fderiv_cont hp_fderiv_bdd hr_diff hr_fderiv_cont hr_fderiv_bdd
    hμ_diff hμ_fderiv_cont hε hμ_fderiv_bdd x, stagePolicyGrad_apply,
    fderiv_actionValue ν hγ₀ hγ₁ hp_cont hr_cont hπ_cont hp_nonneg hp_mass hp_bdd hr_bdd
      hp_diff hp_fderiv_cont hp_fderiv_bdd hr_diff x (μ θ₀ x)]
  simp_rw [h_eq]
  exact clm_comp_add_integral_eq ν (fderiv ℝ (r x) (μ θ₀ x)) (fderiv ℝ (fun θ ↦ μ θ x) θ₀) γ
    (fun x' ↦ p x' x (μ θ₀ x)) (stateValue ν p r γ (μ θ₀))
    (fun x' ↦ fderiv ℝ (p x' x) (μ θ₀ x)) (stateValueGradSeries ν p r γ μ θ₀)
    (integrable_smul_of_cont_bdd ν (b / (1 - γ)) L hV_cont hV_bdd hp'_x_cont
      fun x' ↦ hp_fderiv_bdd x' x (μ θ₀ x))
    (integrable_smul_of_cont_bdd ν b C₀ hp_x_cont
      (fun x' ↦ abs_of_nonneg_le' (hp_nonneg x' x (μ θ₀ x)) (hp_bdd x' x (μ θ₀ x)))
      (stateValueGradSeries_continuous ν hγ₀ hγ₁ hp_cont hr_cont hμ_cont hp_nonneg hp_mass
        hp_bdd hr_bdd hp_diff hp_fderiv_cont hp_fderiv_bdd hr_diff hr_fderiv_cont hr_fderiv_bdd
        hμ_fderiv_cont (hμ_fderiv_bdd θ₀ hθ₀))
      (norm_stateValueGradSeries_le ν hγ₀ hγ₁ hp_cont hr_cont hμ_cont hp_nonneg hp_mass
        hp_bdd hr_bdd hp_diff hp_fderiv_cont hp_fderiv_bdd hr_diff hr_fderiv_cont hr_fderiv_bdd
        hμ_fderiv_cont (hμ_fderiv_bdd θ₀ hθ₀)))
    (integrable_smul_of_cont_bdd ν (b / (1 - γ)) (L * M) hV_cont hV_bdd
      (hp'_x_cont.clm_comp_const _) fun x' ↦ (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hp_fderiv_bdd x' x (μ θ₀ x)) (hμ_fderiv_bdd θ₀ hθ₀ x) (norm_nonneg _) hL))

end StateValueDerivative

end Papers.arxiv_2510_03360

end
