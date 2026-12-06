module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Younghun Hong, Stephen Pankavich, "The
   non-relativistic limit of scattering states for the Vlasov equation with short-range
   interaction potentials", arXiv:2509.08072, https://arxiv.org/abs/2509.08072. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08072.NonRelativisticForceDiff
public import Papers.arxiv_2509_08072.Scattering

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Non-Relativistic Limit for the Vlasov Equation and Scattering States (`arXiv:2509.08072v1`)

Uniform-in-$c$ ($1 \le c \le \infty$) $O(c^{-2})$ non-relativistic limit estimates for small-data
global classical solutions of the 3D short-range relativistic Vlasov equation ($1 < \alpha < 2$):
wave-operator difference `(5.2)`, force-field convergence `(5.3)`, characteristic flow
convergence, forward-free-flow shifted $L^1$ convergence `(5.1)` (Proposition 5.1), limiting
wave-operator convergence `(5.9)`, $L^1(\mathbb{R}^6)$ convergence of asymptotic scattering
states (Theorem 1.3), and a nontrivial $C^\infty_c$ witness.

## Main declarations

- `nrWaveOpRateConst`, `nrForceRateConst`, `nrDistL1RateConst`, `nrLimitSmallThreshold`:
  explicit non-relativistic convergence constants and small-data bootstrap threshold.
- `nrWaveOpDiff_le_of_fields`, `prop_nrLimit_vlasov_of_fields`, `prop_nrLimit_vlasov`:
  uniform-in-$t \ge 0$ $O(c^{-2})$ convergence of the finite-time wave operators `(5.2)`,
  self-consistent force fields `(5.3)`, characteristic flows, and shifted distributions `(5.1)`
  (Proposition 5.1).
- `nrLimit_limitingWaveOp_sub_le_of_fields`, `nrLimit_scatteringStates_of_fields`,
  `nrLimit_scatteringStates`, `tendsto_nrLimit_scatteringStates_atTop`: limiting wave-operator
  convergence `(5.9)` and $O(c^{-2})$ $L^1(\mathbb{R}^6)$ convergence of scattering states
  $f_c^+ \to f_\infty^+$ (Theorem 1.3).
- `exists_nonzero_compactSupport_nrLimit_witness`: nontrivial $C^\infty_c$ small-data witness.

## Source correspondence

Specification file `relativistic_Vlasov_equation.tex`:
- Section 1.2 (Theorem 1.3), lines 247--252.
- Section 5.1 (Proposition 5.1, `(5.1)`--`(5.3)`).
- Section 5.2 (`(5.9)` and proof of Theorem 1.3).

## Formalization notes

Proposition 5.1 (line 1043) states $t \ge 1$ for
eq. `(5.1)`, whereas the proof establishes `(5.1)`--`(5.3)` uniformly for
all $t \ge 0$ (hence in particular for $t \ge 1$). We formalize Proposition 5.1 for all $t \ge 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_08072

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace NNReal RealInnerProductSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Convergence Constants and Small-Data Threshold -/

section ConstantsAndThreshold

/-- Wave-operator non-relativistic convergence constant
$C_{\mathcal{W}}(\alpha, \eta_0) = 2 C_{\mathrm{prim}}(\alpha, \eta_0) + 1$. -/
@[expose, nolint defsWithUnderscore]
def nrWaveOpRateConst (α η₀ : ℝ) : ℝ := 2 * primWaveOpConst α η₀ + 1

lemma nrWaveOpRateConst_def :
    nrWaveOpRateConst = fun α η₀ ↦ 2 * primWaveOpConst α η₀ + 1 := rfl

@[simp, grind =] lemma nrWaveOpRateConst_apply (α η₀ : ℝ) :
    nrWaveOpRateConst α η₀ = 2 * primWaveOpConst α η₀ + 1 := rfl

/-- Strict positivity `0 < nrWaveOpRateConst α η₀`. -/
lemma nrWaveOpRateConst_pos (α η₀ : ℝ) : 0 < nrWaveOpRateConst α η₀ := by
  rw [nrWaveOpRateConst_apply]
  have := primWaveOpConst_pos α η₀
  linarith

/-- Force-field non-relativistic convergence constant
$C_E(\alpha, C_w, s, \eta_0, \beta) = |\beta|\,C_{\mathrm{force}}(\alpha, C_w, s)
\bigl(1 + C_{\mathcal{W}}(\alpha, \eta_0)\,\eta_0\bigr)$. -/
@[expose, nolint defsWithUnderscore] def nrForceRateConst (α C_w s η₀ β : ℝ) : ℝ :=
  |β| * nrForceDiffConst α C_w s * (1 + nrWaveOpRateConst α η₀ * η₀)

lemma nrForceRateConst_def : nrForceRateConst = fun α C_w s η₀ β ↦
    |β| * nrForceDiffConst α C_w s * (1 + nrWaveOpRateConst α η₀ * η₀) := rfl

@[simp, grind =] lemma nrForceRateConst_apply (α C_w s η₀ β : ℝ) :
    nrForceRateConst α C_w s η₀ β =
      |β| * nrForceDiffConst α C_w s * (1 + nrWaveOpRateConst α η₀ * η₀) := rfl

/-- Nonnegativity `0 ≤ nrForceRateConst α C_w s η₀ β` for `1 < α < 2`, `0 < C_w`, `3 < s`,
`0 ≤ η₀`. -/
lemma nrForceRateConst_nonneg {α C_w s η₀ : ℝ} (hα : 1 < α) (hα2 : α < 2) (hC : 0 < C_w)
    (hs : 3 < s) (hη₀ : 0 ≤ η₀) (β : ℝ) : 0 ≤ nrForceRateConst α C_w s η₀ β := by
  rw [nrForceRateConst_apply]
  have hF := (nrForceDiffConst_pos hα hα2 hC hs).le
  have hW := (nrWaveOpRateConst_pos α η₀).le
  positivity

/-- Phase-space $L^1(\mathbb{R}^6)$ convergence constant
$C_{L^1}(\alpha, \eta_0) = C_{\mathrm{pullback}}(\alpha)\,C_{\mathcal{W}}(\alpha, \eta_0)\,
\eta_0$ governing shifted-distribution and scattering-state convergence. -/
@[expose, nolint defsWithUnderscore] def nrDistL1RateConst (α η₀ : ℝ) : ℝ :=
  wavePullbackDiffL1Const α * nrWaveOpRateConst α η₀ * η₀

lemma nrDistL1RateConst_def : nrDistL1RateConst = fun α η₀ ↦
    wavePullbackDiffL1Const α * nrWaveOpRateConst α η₀ * η₀ := rfl

@[simp, grind =] lemma nrDistL1RateConst_apply (α η₀ : ℝ) :
    nrDistL1RateConst α η₀ = wavePullbackDiffL1Const α * nrWaveOpRateConst α η₀ * η₀ := rfl

/-- Nonnegativity `0 ≤ nrDistL1RateConst α η₀` for `1 < α` and `0 ≤ η₀`. -/
lemma nrDistL1RateConst_nonneg {α η₀ : ℝ} (hα : 1 < α) (hη₀ : 0 ≤ η₀) :
    0 ≤ nrDistL1RateConst α η₀ := by
  rw [nrDistL1RateConst_apply]
  exact mul_nonneg (mul_nonneg (wavePullbackDiffL1Const_pos hα).le
    (nrWaveOpRateConst_pos α η₀).le) hη₀

/-- Explicit small-data threshold $\eta_{\mathrm{NR}}(\alpha, C_w, s, \beta) > 0$ ensuring both
global well-posedness (`globalExistenceThreshold`) and contraction of the $O(c^{-2})$
wave-operator / force-field non-relativistic bootstrap. -/
@[expose, nolint defsWithUnderscore] def nrLimitSmallThreshold (α C_w s β : ℝ) : ℝ :=
  min (globalExistenceThreshold α C_w s β)
    ((α - 1) * min 1 (picardAmplitude α) /
      (2 * primWaveOpConst α (picardAmplitude α) * |β| * nrForceDiffConst α C_w s + 1))

lemma nrLimitSmallThreshold_def : nrLimitSmallThreshold = fun α C_w s β ↦
    min (globalExistenceThreshold α C_w s β)
      ((α - 1) * min 1 (picardAmplitude α) /
        (2 * primWaveOpConst α (picardAmplitude α) * |β| * nrForceDiffConst α C_w s + 1)) := rfl

@[simp, grind =] lemma nrLimitSmallThreshold_apply (α C_w s β : ℝ) :
    nrLimitSmallThreshold α C_w s β =
      min (globalExistenceThreshold α C_w s β)
        ((α - 1) * min 1 (picardAmplitude α) /
          (2 * primWaveOpConst α (picardAmplitude α) * |β| * nrForceDiffConst α C_w s + 1)) := rfl

/-- Strict positivity `0 < nrLimitSmallThreshold α C_w s β` for `1 < α < 2`, `0 < C_w`, `3 < s`. -/
lemma nrLimitSmallThreshold_pos {α C_w s : ℝ} (hα : 1 < α) (hα2 : α < 2) (hC : 0 < C_w)
    (hs : 3 < s) (β : ℝ) : 0 < nrLimitSmallThreshold α C_w s β := by
  rw [nrLimitSmallThreshold_apply]
  have h1 := globalExistenceThreshold_pos (C_w := C_w) (s := s) (β := β) hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hm : 0 < min 1 (picardAmplitude α) := lt_min one_pos (picardAmplitude_pos hα)
  have hP := (primWaveOpConst_pos α (picardAmplitude α)).le
  have hF := (nrForceDiffConst_pos hα hα2 hC hs).le
  have hD : 0 < 2 * primWaveOpConst α (picardAmplitude α) * |β| * nrForceDiffConst α C_w s + 1 := by
    positivity
  exact lt_min h1 (div_pos (mul_pos hα1 hm) hD)

/-- Threshold comparison `nrLimitSmallThreshold α C_w s β ≤ globalExistenceThreshold α C_w s β`. -/
lemma nrLimitSmallThreshold_le_globalExistenceThreshold (α C_w s β : ℝ) :
    nrLimitSmallThreshold α C_w s β ≤ globalExistenceThreshold α C_w s β :=
  min_le_left _ _

/-- Strict separation `nrLimitSmallThreshold α C_w s β < picardAmplitude α` for `1 < α`. -/
lemma nrLimitSmallThreshold_lt_picardAmplitude {α C_w s β : ℝ} (hα : 1 < α) :
    nrLimitSmallThreshold α C_w s β < picardAmplitude α :=
  (nrLimitSmallThreshold_le_globalExistenceThreshold α C_w s β).trans_lt
    (globalExistenceThreshold_lt_picardAmplitude hα)

/-- Bootstrap smallness inequality implied by `η ≤ nrLimitSmallThreshold α C_w s β`. -/
lemma nrLimitSmallThreshold_spec {α C_w s β η : ℝ} (hα : 1 < α) (hα2 : α < 2) (hC : 0 < C_w)
    (hs : 3 < s) (hη : η ≤ nrLimitSmallThreshold α C_w s β) :
    2 * primWaveOpConst α (picardAmplitude α) * |β| * nrForceDiffConst α C_w s * η ≤
      (α - 1) * min 1 (picardAmplitude α) := by
  set D := 2 * primWaveOpConst α (picardAmplitude α) * |β| * nrForceDiffConst α C_w s + 1
  have hP := (primWaveOpConst_pos α (picardAmplitude α)).le
  have hF := (nrForceDiffConst_pos hα hα2 hC hs).le
  have hD_pos : 0 < D := by positivity
  have hα1 : 0 ≤ α - 1 := (sub_pos.mpr hα).le
  have hm : 0 ≤ min 1 (picardAmplitude α) := le_min zero_le_one (picardAmplitude_pos hα).le
  have hη' : η ≤ (α - 1) * min 1 (picardAmplitude α) / D :=
    hη.trans (min_le_right _ _)
  rcases le_total η 0 with hη0 | hη0
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hη0).trans (mul_nonneg hα1 hm)
  · calc 2 * primWaveOpConst α (picardAmplitude α) * |β| * nrForceDiffConst α C_w s * η
        ≤ D * ((α - 1) * min 1 (picardAmplitude α) / D) :=
          mul_le_mul (le_add_of_nonneg_right zero_le_one) hη' hη0 hD_pos.le
      _ = (α - 1) * min 1 (picardAmplitude α) := by field_simp [hD_pos.ne']

end ConstantsAndThreshold

/-! ### 2. Parametric Proposition 5.1 and Theorem 1.3 -/

section ParametricNonRelativisticLimit

private lemma one_le_primWaveOpConst {α : ℝ} (hα : 1 < α) (η₀ : ℝ) :
    1 ≤ primWaveOpConst α η₀ := by
  rw [primWaveOpConst_apply]
  have hexp : 1 ≤ Real.exp (max η₀ 0 / (α - 1)) :=
    Real.one_le_exp (div_nonneg (le_max_right _ _) (sub_pos.mpr hα).le)
  exact one_le_mul_of_one_le_of_one_le hexp (le_max_left _ _)

private lemma integrable_jb_cube_norm_fderiv_of_isSmallInitialData {s η : ℝ} (hs : 3 < s)
    {f₀ : E3 → E3 → ℝ} (hf₀ : IsSmallInitialData s η f₀) :
    Integrable (fun q : E3 × E3 ↦
      TauCeti.PDE.japaneseBracket q.2 ^ 3 * ‖fderiv ℝ (Function.uncurry f₀) q‖) volume := by
  have hη_nn := hf₀.nonneg
  have hprod_jb_int : Integrable (fun q : E3 × E3 ↦
      TauCeti.PDE.japaneseBracket q.1 ^ (-s) * TauCeti.PDE.japaneseBracket q.2 ^ (-5 : ℝ))
      volume := by
    rw [Measure.volume_eq_prod]
    exact Integrable.mul_prod (integrable_jb_neg_rpow_E3 hs)
      (integrable_jb_neg_rpow_E3 (r := 5) (by norm_num))
  refine (hprod_jb_int.const_mul η).mono' ?_ (ae_of_all _ fun q ↦ ?_)
  · exact (((TauCeti.PDE.contDiff_japaneseBracket.continuous.comp continuous_snd).pow 3).mul
      (hf₀.contDiff.continuous_fderiv one_ne_zero).norm).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg
      (pow_nonneg (TauCeti.PDE.japaneseBracket_nonneg _) 3) (norm_nonneg _))]
    have hq2 := TauCeti.PDE.japaneseBracket_pos q.2
    have hp1 := TauCeti.PDE.one_le_japaneseBracket q.2
    have hp39 : TauCeti.PDE.japaneseBracket q.2 ^ 3 *
        TauCeti.PDE.japaneseBracket q.2 ^ (-9 : ℝ) ≤
        TauCeti.PDE.japaneseBracket q.2 ^ (-5 : ℝ) := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_add hq2]
      exact Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
    have hjb1_nn := Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_nonneg q.1) (-s)
    calc TauCeti.PDE.japaneseBracket q.2 ^ 3 * ‖fderiv ℝ (Function.uncurry f₀) q‖
        ≤ TauCeti.PDE.japaneseBracket q.2 ^ 3 * (η * TauCeti.PDE.japaneseBracket q.1 ^ (-s) *
            TauCeti.PDE.japaneseBracket q.2 ^ (-9 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hf₀.norm_fderiv_le q.1 q.2) (pow_nonneg hq2.le 3)
      _ = η * TauCeti.PDE.japaneseBracket q.1 ^ (-s) *
            (TauCeti.PDE.japaneseBracket q.2 ^ 3 * TauCeti.PDE.japaneseBracket q.2 ^ (-9 : ℝ)) := by
          ring
      _ ≤ η * TauCeti.PDE.japaneseBracket q.1 ^ (-s) *
            TauCeti.PDE.japaneseBracket q.2 ^ (-5 : ℝ) :=
          mul_le_mul_of_nonneg_left hp39 (mul_nonneg hη_nn hjb1_nn)
      _ = η * (TauCeti.PDE.japaneseBracket q.1 ^ (-s) *
            TauCeti.PDE.japaneseBracket q.2 ^ (-5 : ℝ)) := by ring

private lemma selfForceField_eq_perturbedFlowDist {c : WithTop ℝ} {β : ℝ} {w : E3 → ℝ}
    {f₀ : E3 → E3 → ℝ} {f : ℝ → E3 → E3 → ℝ} (hf : IsClassicalVlasovSol c β w f₀ f)
    {τ : ℝ} (hτ : 0 ≤ τ) (x : E3) :
    selfForceField β w f τ x =
      selfForceField β w (perturbedFlowDist c (selfForceField β w f) f₀) τ x := by
  simp only [selfForceField_apply, momentumAverage_apply, perturbedFlowDist_apply]
  exact congrArg (β • ·) (integral_congr_ae (ae_of_all _ fun y ↦
    congrArg (· • gradient w (x - y)) (integral_congr_ae (ae_of_all _ fun q ↦
      eq_charFlow_of_isClassicalVlasovSol hf hτ y q))))

/-- Coupled wave-operator non-relativistic difference bound: combining the primitive
wave-operator estimate and force-field difference bound under `hsmall_nr` yields
`nrWaveOpDiff c E_c E_inf t ≤ nrWaveOpRateConst α η₀ * η₀ * invSpeedSq c` for all `t ≥ 0`. -/
theorem nrWaveOpDiff_le_of_fields {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c)
    {α C_w s η η₀ β : ℝ} (hs : 3 < s) (hη₀ : η₀ ≤ α)
    (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2)
    (hsmall_nr : 2 * primWaveOpConst α η₀ * |β| * nrForceDiffConst α C_w s * η ≤
      (α - 1) * min 1 η₀)
    {w : E3 → ℝ} (hw : ShortRangeKernel α C_w (gradient w)) {f₀ : E3 → E3 → ℝ}
    (hf₀ : IsSmallInitialData s η f₀) {f_c f_inf : ℝ → E3 → E3 → ℝ}
    (hfc : IsClassicalVlasovSol c β w f₀ f_c) (hfinf : IsClassicalVlasovSol ⊤ β w f₀ f_inf)
    (hEc : IsDecayingForceField α η₀ (selfForceField β w f_c))
    (hEinf : IsDecayingForceField α η₀ (selfForceField β w f_inf)) {t : ℝ} (ht : 0 ≤ t) :
    nrWaveOpDiff c (selfForceField β w f_c) (selfForceField β w f_inf) t ≤
      nrWaveOpRateConst α η₀ * η₀ * KineticTransport.invSpeedSq c := by
  have hα : 1 < α := hw.1
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hα2 : α < 2 := hw.2.1
  have hC : 0 < C_w := hw.2.2.1
  have hη₀_nn : 0 ≤ η₀ := hEc.nonneg
  have hη_nn : 0 ≤ η := hf₀.nonneg
  have hc_nn : 0 ≤ KineticTransport.invSpeedSq c := KineticTransport.invSpeedSq_nonneg c
  let E_c := selfForceField β w f_c
  let E_inf := selfForceField β w f_inf
  have hE_sup : ∀ τ : ℝ, 0 ≤ τ → forceFieldSupDiff E_c E_inf τ ≤
      |β| * nrForceDiffConst α C_w s * η * (1 + τ) ^ (-(α + 1)) *
        (KineticTransport.invSpeedSq c + nrWaveOpDiff c E_c E_inf τ) := fun τ hτ ↦ by
    refine ciSup_le fun x ↦ ?_
    dsimp only [E_c, E_inf]
    rw [selfForceField_eq_perturbedFlowDist hfc hτ x,
      selfForceField_eq_perturbedFlowDist hfinf hτ x]
    exact norm_selfForceField_sub_top_le hc hw hs hη₀ hsmall hEc hEinf hf₀ hτ x
  let S : Set ℝ := Set.range fun τ : Set.Icc 0 t ↦ nrWaveOpDiff c E_c E_inf τ.1
  have hS_ne : S.Nonempty := ⟨nrWaveOpDiff c E_c E_inf 0, ⟨⟨0, le_rfl, ht⟩, rfl⟩⟩
  have hS_bdd : BddAbove S := ⟨2 * η₀ * (4 / (α - 1) + 1 / α), by
    rintro _ ⟨⟨τ, hτ⟩, rfl⟩
    exact nrWaveOpDiff_le hα hEc hEinf hτ.1⟩
  set M := sSup S
  have hM_nn : 0 ≤ M :=
    le_csSup_of_le hS_bdd ⟨⟨0, le_rfl, ht⟩, rfl⟩ (nrWaveOpDiff_nonneg _ _ _ _)
  have hM_ge : ∀ r ∈ Set.Icc 0 t, nrWaveOpDiff c E_c E_inf r ≤ M := fun r hr ↦
    le_csSup hS_bdd ⟨⟨r, hr⟩, rfl⟩
  set K := primWaveOpConst α η₀ * |β| * nrForceDiffConst α C_w s * η / (α - 1)
  have hK_nn : 0 ≤ K := by
    have := (primWaveOpConst_pos α η₀).le
    have := (nrForceDiffConst_pos hα hα2 hC hs).le
    positivity
  have hK_half : K ≤ 1 / 2 := by
    have h1 : 2 * primWaveOpConst α η₀ * |β| * nrForceDiffConst α C_w s * η ≤ α - 1 :=
      hsmall_nr.trans (mul_le_of_le_one_right hα1.le (min_le_left _ _))
    rw [div_le_iff₀ hα1]; linarith
  have hK_eta : K ≤ (1 / 2) * η₀ := by
    have h1 : 2 * primWaveOpConst α η₀ * |β| * nrForceDiffConst α C_w s * η ≤ (α - 1) * η₀ :=
      hsmall_nr.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hα1.le)
    rw [div_le_iff₀ hα1]; linarith
  have hstep : ∀ r ∈ Set.Icc 0 t, nrWaveOpDiff c E_c E_inf r ≤
      (primWaveOpConst α η₀ + 1 / 2) * η₀ * KineticTransport.invSpeedSq c + (1 / 2) * M :=
    fun r hr ↦ by
      have hprim := norm_finiteWaveOp_sub_top_le_primitive c hα hη₀ hEc hEinf hr.1
      have hF_nn := (nrForceDiffConst_pos hα hα2 hC hs).le
      have hint_rhs : IntervalIntegrable (fun τ : ℝ ↦
          |β| * nrForceDiffConst α C_w s * η * (KineticTransport.invSpeedSq c + M) *
            (1 + τ) ^ (-α)) volume 0 r :=
        (continuousOn_const.mul ((continuousOn_const.add continuousOn_id).rpow_const fun τ hτ ↦
          Or.inl (by dsimp; linarith [hτ.1]))).intervalIntegrable_of_Icc hr.1
      have hint_le : ∫ τ in (0 : ℝ)..r, (1 + τ) * forceFieldSupDiff E_c E_inf τ ≤
          |β| * nrForceDiffConst α C_w s * η * (KineticTransport.invSpeedSq c + M) / (α - 1) := by
        have hmono := intervalIntegral.integral_mono_on hr.1
          (intervalIntegrable_mul_forceFieldSupDiff hEc hEinf hr.1) hint_rhs fun τ hτ ↦ by
            have h1τ : 0 < 1 + τ := by linarith [hτ.1]
            have hpow : (1 + τ) * (1 + τ) ^ (-(α + 1)) = (1 + τ) ^ (-α) := by
              conv_lhs => lhs; rw [← Real.rpow_one (1 + τ)]
              rw [← Real.rpow_add h1τ]; ring_nf
            have hW_τ := hM_ge τ ⟨hτ.1, hτ.2.trans hr.2⟩
            calc (1 + τ) * forceFieldSupDiff E_c E_inf τ
                ≤ (1 + τ) * (|β| * nrForceDiffConst α C_w s * η * (1 + τ) ^ (-(α + 1)) *
                    (KineticTransport.invSpeedSq c + nrWaveOpDiff c E_c E_inf τ)) :=
                  mul_le_mul_of_nonneg_left (hE_sup τ hτ.1) h1τ.le
              _ ≤ (1 + τ) * (|β| * nrForceDiffConst α C_w s * η * (1 + τ) ^ (-(α + 1)) *
                    (KineticTransport.invSpeedSq c + M)) := by gcongr
              _ = |β| * nrForceDiffConst α C_w s * η * (KineticTransport.invSpeedSq c + M) *
                    ((1 + τ) * (1 + τ) ^ (-(α + 1))) := by ring
              _ = _ := by rw [hpow]
        calc ∫ τ in (0 : ℝ)..r, (1 + τ) * forceFieldSupDiff E_c E_inf τ
            ≤ |β| * nrForceDiffConst α C_w s * η * (KineticTransport.invSpeedSq c + M) *
                ∫ τ in (0 : ℝ)..r, (1 + τ) ^ (-α) :=
              hmono.trans_eq (intervalIntegral.integral_const_mul _ _)
          _ ≤ |β| * nrForceDiffConst α C_w s * η * (KineticTransport.invSpeedSq c + M) *
                ((1 + (0 : ℝ)) ^ (-(α - 1)) / (α - 1)) :=
              mul_le_mul_of_nonneg_left (intervalIntegral_one_add_rpow_neg_le hα le_rfl hr.1)
                (by positivity)
          _ = |β| * nrForceDiffConst α C_w s * η * (KineticTransport.invSpeedSq c + M) /
                (α - 1) := by rw [add_zero, Real.one_rpow, one_div, ← div_eq_mul_inv]
      calc nrWaveOpDiff c E_c E_inf r
          ≤ primWaveOpConst α η₀ * (η₀ * KineticTransport.invSpeedSq c +
              |β| * nrForceDiffConst α C_w s * η * (KineticTransport.invSpeedSq c + M) /
                (α - 1)) :=
            hprim.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hint_le)
              (primWaveOpConst_pos α η₀).le)
        _ = primWaveOpConst α η₀ * η₀ * KineticTransport.invSpeedSq c +
              K * KineticTransport.invSpeedSq c + K * M := by dsimp [K]; ring
        _ ≤ primWaveOpConst α η₀ * η₀ * KineticTransport.invSpeedSq c +
              ((1 / 2) * η₀) * KineticTransport.invSpeedSq c + (1 / 2) * M := by gcongr
        _ = (primWaveOpConst α η₀ + 1 / 2) * η₀ * KineticTransport.invSpeedSq c + (1 / 2) * M := by
            ring
  have hM_le : M ≤ (primWaveOpConst α η₀ + 1 / 2) * η₀ * KineticTransport.invSpeedSq c +
      (1 / 2) * M := csSup_le hS_ne (by rintro _ ⟨⟨r, hr⟩, rfl⟩; exact hstep r hr)
  exact (hM_ge t ⟨ht, le_rfl⟩).trans (by rw [nrWaveOpRateConst_apply]; linarith)

/-- Parametric non-relativistic limit bounds under dispersive decay `IsDecayingForceField α η₀`
and `hsmall_nr`, uniformly for all $t \ge 0$ and $1 \le c \le \infty$:
1. weighted wave-operator convergence $\langle p \rangle^{-3} \|\mathcal{W}_c(t)(z) -
   \mathcal{W}_\infty(t)(z)\| \le C_{\mathcal{W}}(\alpha, \eta_0)\,\eta_0\,c^{-2}$,
2. force-field convergence $\|E_c(t, x) - E_\infty(t, x)\| \le
   C_E(\alpha, C_w, s, \eta_0, \beta)\,\eta\,(1 + t)^{-(\alpha + 1)} c^{-2}$ (and the
   corresponding $\eta_0$-scaled bound),
3. forward-free-flow shifted $L^1(\mathbb{R}^6)$ convergence
   $\|g_c(t) - g_\infty(t)\|_{L^1} \le C_{L^1}(\alpha, \eta_0)\,c^{-2}\,
   \|\langle p \rangle^3 D f^0\|_{L^1}$,
4. finite-time characteristic flow $O(c^{-2})$ convergence. -/
theorem prop_nrLimit_vlasov_of_fields {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c)
    {α C_w s η η₀ β : ℝ} (hs : 3 < s) (hη₀ : η₀ ≤ α)
    (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2)
    (hsmall_nr : 2 * primWaveOpConst α η₀ * |β| * nrForceDiffConst α C_w s * η ≤
      (α - 1) * min 1 η₀)
    {w : E3 → ℝ} (hw : ShortRangeKernel α C_w (gradient w)) {f₀ : E3 → E3 → ℝ}
    (hf₀ : IsSmallInitialData s η f₀) {f_c f_inf : ℝ → E3 → E3 → ℝ}
    (hfc : IsClassicalVlasovSol c β w f₀ f_c) (hfinf : IsClassicalVlasovSol ⊤ β w f₀ f_inf)
    (hEc : IsDecayingForceField α η₀ (selfForceField β w f_c))
    (hEinf : IsDecayingForceField α η₀ (selfForceField β w f_inf)) :
    (∀ t : ℝ, 0 ≤ t → ∀ z : E3 × E3,
      TauCeti.PDE.japaneseBracket z.2 ^ (-3 : ℝ) *
          ‖finiteWaveOp c (selfForceField β w f_c) t z -
            finiteWaveOp ⊤ (selfForceField β w f_inf) t z‖ ≤
        nrWaveOpRateConst α η₀ * η₀ * KineticTransport.invSpeedSq c) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x : E3,
      ‖selfForceField β w f_c t x - selfForceField β w f_inf t x‖ ≤
        nrForceRateConst α C_w s η₀ β * η * (1 + t) ^ (-(α + 1)) *
          KineticTransport.invSpeedSq c) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x : E3,
      ‖selfForceField β w f_c t x - selfForceField β w f_inf t x‖ ≤
        ((α - 1) / 2 * (1 + nrWaveOpRateConst α η₀ * η₀)) * η₀ * (1 + t) ^ (-(α + 1)) *
          KineticTransport.invSpeedSq c) ∧
    (∀ t : ℝ, 0 ≤ t →
      Integrable (fun z : E3 × E3 ↦
        |f_c t (z.1 + t • KineticTransport.relativisticVelocity c z.2) z.2 -
          f_inf t (z.1 + t • z.2) z.2|) volume ∧
      ∫ z : E3 × E3,
        |f_c t (z.1 + t • KineticTransport.relativisticVelocity c z.2) z.2 -
          f_inf t (z.1 + t • z.2) z.2| ≤
        nrDistL1RateConst α η₀ * KineticTransport.invSpeedSq c *
          ∫ q : E3 × E3,
            TauCeti.PDE.japaneseBracket q.2 ^ 3 * ‖fderiv ℝ (Function.uncurry f₀) q‖) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x p : E3,
      ‖charFlow c (selfForceField β w f_c) t 0 x p -
          charFlow ⊤ (selfForceField β w f_inf) t 0 x p‖ ≤
        ((1 + t) * (nrWaveOpRateConst α η₀ * η₀) + 8 * t) *
          TauCeti.PDE.japaneseBracket p ^ 3 * KineticTransport.invSpeedSq c) := by
  have hα : 1 < α := hw.1
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hα2 : α < 2 := hw.2.1
  have hC : 0 < C_w := hw.2.2.1
  have hη₀_nn : 0 ≤ η₀ := hEc.nonneg
  have hη_nn : 0 ≤ η := hf₀.nonneg
  have hc_nn : 0 ≤ KineticTransport.invSpeedSq c := KineticTransport.invSpeedSq_nonneg c
  let E_c := selfForceField β w f_c
  let E_inf := selfForceField β w f_inf
  have hW_bound : ∀ t : ℝ, 0 ≤ t → nrWaveOpDiff c E_c E_inf t ≤
      nrWaveOpRateConst α η₀ * η₀ * KineticTransport.invSpeedSq c := fun _ ht ↦
    nrWaveOpDiff_le_of_fields hc hs hη₀ hsmall hsmall_nr hw hf₀ hfc hfinf hEc hEinf ht
  have hF_le_eta0 : |β| * nrForceDiffConst α C_w s * η ≤ ((α - 1) / 2) * η₀ := by
    have hP1 : 1 ≤ primWaveOpConst α η₀ := one_le_primWaveOpConst hα η₀
    have hF := (nrForceDiffConst_pos hα hα2 hC hs).le
    have h1 : 2 * |β| * nrForceDiffConst α C_w s * η ≤
        2 * primWaveOpConst α η₀ * |β| * nrForceDiffConst α C_w s * η := by
      calc 2 * |β| * nrForceDiffConst α C_w s * η
          = 2 * (1 * (|β| * nrForceDiffConst α C_w s * η)) := by ring
        _ ≤ 2 * (primWaveOpConst α η₀ * (|β| * nrForceDiffConst α C_w s * η)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP1 (by positivity)) zero_le_two
        _ = _ := by ring
    have h2 : 2 * primWaveOpConst α η₀ * |β| * nrForceDiffConst α C_w s * η ≤ (α - 1) * η₀ :=
      hsmall_nr.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hα1.le)
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht z
    have h1 := norm_finiteWaveOp_sub_top_le_nrWaveOpDiff (c := c) hα hEc hEinf ht z
    have hp := TauCeti.PDE.japaneseBracket_pos z.2
    have hcancel : TauCeti.PDE.japaneseBracket z.2 ^ (-3 : ℝ) *
        TauCeti.PDE.japaneseBracket z.2 ^ 3 = 1 := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_add hp]; simp
    calc TauCeti.PDE.japaneseBracket z.2 ^ (-3 : ℝ) * ‖finiteWaveOp c E_c t z -
            finiteWaveOp ⊤ E_inf t z‖
        ≤ TauCeti.PDE.japaneseBracket z.2 ^ (-3 : ℝ) *
            (TauCeti.PDE.japaneseBracket z.2 ^ 3 * nrWaveOpDiff c E_c E_inf t) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hp.le _)
      _ = nrWaveOpDiff c E_c E_inf t := by rw [← mul_assoc, hcancel, one_mul]
      _ ≤ nrWaveOpRateConst α η₀ * η₀ * KineticTransport.invSpeedSq c := hW_bound t ht
  · intro t ht x
    have hdiff := norm_selfForceField_sub_top_le (β := β) hc hw hs hη₀ hsmall hEc hEinf hf₀ ht x
    rw [← selfForceField_eq_perturbedFlowDist hfc ht x,
      ← selfForceField_eq_perturbedFlowDist hfinf ht x] at hdiff
    have hsum : KineticTransport.invSpeedSq c + nrWaveOpDiff c E_c E_inf t ≤
        (1 + nrWaveOpRateConst α η₀ * η₀) * KineticTransport.invSpeedSq c := by
      linarith [hW_bound t ht]
    have hF_nn := (nrForceDiffConst_pos hα hα2 hC hs).le
    have hpow_nn : 0 ≤ (1 + t) ^ (-(α + 1)) := Real.rpow_nonneg (by linarith) _
    exact (hdiff.trans (mul_le_mul_of_nonneg_left hsum (by positivity))).trans_eq
      (by rw [nrForceRateConst_apply]; ring)
  · intro t ht x
    have hdiff := norm_selfForceField_sub_top_le (β := β) hc hw hs hη₀ hsmall hEc hEinf hf₀ ht x
    rw [← selfForceField_eq_perturbedFlowDist hfc ht x,
      ← selfForceField_eq_perturbedFlowDist hfinf ht x] at hdiff
    have hsum : KineticTransport.invSpeedSq c + nrWaveOpDiff c E_c E_inf t ≤
        (1 + nrWaveOpRateConst α η₀ * η₀) * KineticTransport.invSpeedSq c := by
      linarith [hW_bound t ht]
    have hF_nn := (nrForceDiffConst_pos hα hα2 hC hs).le
    have hpow_nn : 0 ≤ (1 + t) ^ (-(α + 1)) := Real.rpow_nonneg (by linarith) _
    calc ‖E_c t x - E_inf t x‖
        ≤ |β| * nrForceDiffConst α C_w s * η * (1 + t) ^ (-(α + 1)) *
            ((1 + nrWaveOpRateConst α η₀ * η₀) * KineticTransport.invSpeedSq c) :=
          hdiff.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
      _ = (|β| * nrForceDiffConst α C_w s * η) *
            ((1 + nrWaveOpRateConst α η₀ * η₀) * (1 + t) ^ (-(α + 1)) *
              KineticTransport.invSpeedSq c) := by ring
      _ ≤ (((α - 1) / 2) * η₀) *
            ((1 + nrWaveOpRateConst α η₀ * η₀) * (1 + t) ^ (-(α + 1)) *
              KineticTransport.invSpeedSq c) :=
          mul_le_mul_of_nonneg_right hF_le_eta0
            (mul_nonneg (mul_nonneg (by have := (nrWaveOpRateConst_pos α η₀).le; positivity)
              hpow_nn) hc_nn)
      _ = _ := by ring
  · intro t ht
    have hf₀_grad := integrable_jb_cube_norm_fderiv_of_isSmallInitialData hs hf₀
    obtain ⟨h_int, h_le⟩ := integral_abs_wavePullbackDist_sub_le hc hα hη₀ hsmall
      hEc hEinf hf₀.contDiff hf₀_grad ht
    have h_eq : (fun z : E3 × E3 ↦
        |f_c t (z.1 + t • KineticTransport.relativisticVelocity c z.2) z.2 -
          f_inf t (z.1 + t • z.2) z.2|) =
        fun z : E3 × E3 ↦
          |wavePullbackDist c E_c f₀ t z.1 z.2 - wavePullbackDist ⊤ E_inf f₀ t z.1 z.2| := by
      ext z
      rw [wavePullbackDist_apply, wavePullbackDist_apply, finiteWaveOpInv_apply,
        finiteWaveOpInv_apply, freeFlow_apply, freeFlow_apply,
        KineticTransport.relativisticVelocity_top, ← charX_apply, ← charP_apply, ← charX_apply,
        ← charP_apply, ← eq_charFlow_of_isClassicalVlasovSol hfc ht,
        ← eq_charFlow_of_isClassicalVlasovSol hfinf ht]
    rw [h_eq]
    refine ⟨h_int, h_le.trans ?_⟩
    have hg_nn : 0 ≤ ∫ q : E3 × E3,
        TauCeti.PDE.japaneseBracket q.2 ^ 3 * ‖fderiv ℝ (Function.uncurry f₀) q‖ :=
      integral_nonneg fun q ↦ mul_nonneg (pow_nonneg (TauCeti.PDE.japaneseBracket_nonneg _) 3)
        (norm_nonneg _)
    calc wavePullbackDiffL1Const α * nrWaveOpDiff c E_c E_inf t *
          ∫ q : E3 × E3,
            TauCeti.PDE.japaneseBracket q.2 ^ 3 * ‖fderiv ℝ (Function.uncurry f₀) q‖
        ≤ wavePullbackDiffL1Const α *
            (nrWaveOpRateConst α η₀ * η₀ * KineticTransport.invSpeedSq c) *
            ∫ q : E3 × E3,
              TauCeti.PDE.japaneseBracket q.2 ^ 3 * ‖fderiv ℝ (Function.uncurry f₀) q‖ := by
          gcongr
          · exact (wavePullbackDiffL1Const_pos hα).le
          · exact hW_bound t ht
      _ = _ := by rw [nrDistL1RateConst_apply]; ring
  · intro t ht x p
    have hP_le : ‖charP c E_c t 0 x p - charP ⊤ E_inf t 0 x p‖ ≤
        nrWaveOpRateConst α η₀ * η₀ * TauCeti.PDE.japaneseBracket p ^ 3 *
          KineticTransport.invSpeedSq c := by
      have hW := (norm_finiteWaveOp_sub_top_le_nrWaveOpDiff (c := c) hα hEc hEinf ht
          (x, p)).trans
        (mul_le_mul_of_nonneg_left (hW_bound t ht)
          (pow_nonneg (TauCeti.PDE.japaneseBracket_nonneg p) 3))
      have hsnd : ‖charP c E_c t 0 x p - charP ⊤ E_inf t 0 x p‖ ≤
          ‖finiteWaveOp c E_c t (x, p) - finiteWaveOp ⊤ E_inf t (x, p)‖ := by
        rw [finiteWaveOp_apply, finiteWaveOp_apply, freeFlowInv_apply, freeFlowInv_apply,
          ← charP_apply, ← charP_apply, Prod.mk_sub_mk, Prod.norm_def]
        exact le_max_right _ _
      exact hsnd.trans (hW.trans_eq (by ring))
    have hX_le : ‖charX c E_c t 0 x p - charX ⊤ E_inf t 0 x p‖ ≤
        ((1 + t) * (nrWaveOpRateConst α η₀ * η₀) + 8 * t) *
          TauCeti.PDE.japaneseBracket p ^ 3 * KineticTransport.invSpeedSq c := by
      have h1 : ‖charX c E_c t 0 x p - charX ⊤ E_inf t 0 x p‖ ≤
          (1 + t) * ‖finiteWaveOp c E_c t (x, p) - finiteWaveOp ⊤ E_inf t (x, p)‖ +
            8 * t * TauCeti.PDE.japaneseBracket p ^ 3 * KineticTransport.invSpeedSq c := by
        have hα0 : 0 < α := by linarith
        have hP_jb : TauCeti.PDE.japaneseBracket (finiteWaveOp c E_c t (x, p)).2 ≤
            2 * TauCeti.PDE.japaneseBracket p := by
          simpa [finiteWaveOp_apply, freeFlowInv_apply] using
            (japaneseBracket_charP_le hα hEc c ht le_rfl x p).trans
              (mul_le_mul_of_nonneg_right (by linarith [(div_le_one hα0).mpr hη₀])
                (TauCeti.PDE.japaneseBracket_nonneg p))
        have hv_sub : ‖KineticTransport.relativisticVelocity c (finiteWaveOp c E_c t (x, p)).2 -
            (finiteWaveOp c E_c t (x, p)).2‖ ≤
            8 * TauCeti.PDE.japaneseBracket p ^ 3 * KineticTransport.invSpeedSq c := by
          have h3 : ‖(finiteWaveOp c E_c t (x, p)).2‖ ^ 3 ≤
              (2 * TauCeti.PDE.japaneseBracket p) ^ 3 :=
            pow_le_pow_left₀ (norm_nonneg _)
              ((TauCeti.PDE.norm_le_japaneseBracket _).trans hP_jb) 3
          exact ((KineticTransport.norm_relativisticVelocity_sub_le c _).trans
            (mul_le_mul_of_nonneg_left (min_le_right _ _) (norm_nonneg _))).trans
              ((mul_le_mul_of_nonneg_right h3 hc_nn).trans_eq' (by ring))
              |>.trans_eq (by ring)
        rw [show charX c E_c t 0 x p - charX ⊤ E_inf t 0 x p =
            ((finiteWaveOp c E_c t (x, p)).1 - (finiteWaveOp ⊤ E_inf t (x, p)).1) +
              t • (KineticTransport.relativisticVelocity c (finiteWaveOp c E_c t (x, p)).2 -
                (finiteWaveOp c E_c t (x, p)).2) +
              t • ((finiteWaveOp c E_c t (x, p)).2 - (finiteWaveOp ⊤ E_inf t (x, p)).2) by
            simp [finiteWaveOp_apply, freeFlowInv_apply]; module]
        have ha : ‖(finiteWaveOp c E_c t (x, p)).1 - (finiteWaveOp ⊤ E_inf t (x, p)).1‖ ≤
            ‖finiteWaveOp c E_c t (x, p) - finiteWaveOp ⊤ E_inf t (x, p)‖ := by
          rw [← Prod.fst_sub]; exact norm_fst_le _
        have hb : ‖t • ((finiteWaveOp c E_c t (x, p)).2 -
            (finiteWaveOp ⊤ E_inf t (x, p)).2)‖ ≤
            t * ‖finiteWaveOp c E_c t (x, p) - finiteWaveOp ⊤ E_inf t (x, p)‖ := by
          rw [norm_smul, Real.norm_of_nonneg ht, ← Prod.snd_sub]
          exact mul_le_mul_of_nonneg_left (norm_snd_le _) ht
        have hc' : ‖t • (KineticTransport.relativisticVelocity c (finiteWaveOp c E_c t (x, p)).2 -
            (finiteWaveOp c E_c t (x, p)).2)‖ ≤
            8 * t * TauCeti.PDE.japaneseBracket p ^ 3 * KineticTransport.invSpeedSq c := by
          rw [norm_smul, Real.norm_of_nonneg ht]
          exact (mul_le_mul_of_nonneg_left hv_sub ht).trans_eq (by ring)
        exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)
      have hW := (norm_finiteWaveOp_sub_top_le_nrWaveOpDiff (c := c) hα hEc hEinf ht
          (x, p)).trans
        (mul_le_mul_of_nonneg_left (hW_bound t ht)
          (pow_nonneg (TauCeti.PDE.japaneseBracket_nonneg p) 3))
      calc ‖charX c E_c t 0 x p - charX ⊤ E_inf t 0 x p‖
          ≤ (1 + t) * (TauCeti.PDE.japaneseBracket p ^ 3 *
              (nrWaveOpRateConst α η₀ * η₀ * KineticTransport.invSpeedSq c)) +
              8 * t * TauCeti.PDE.japaneseBracket p ^ 3 * KineticTransport.invSpeedSq c :=
            h1.trans (add_le_add (mul_le_mul_of_nonneg_left hW (by linarith)) le_rfl)
        _ = _ := by ring
    have hP_le' : ‖charP c E_c t 0 x p - charP ⊤ E_inf t 0 x p‖ ≤
        ((1 + t) * (nrWaveOpRateConst α η₀ * η₀) + 8 * t) *
          TauCeti.PDE.japaneseBracket p ^ 3 * KineticTransport.invSpeedSq c := by
      have hW_nn : 0 ≤ nrWaveOpRateConst α η₀ * η₀ :=
        mul_nonneg (nrWaveOpRateConst_pos α η₀).le hη₀_nn
      have hle : nrWaveOpRateConst α η₀ * η₀ ≤
          (1 + t) * (nrWaveOpRateConst α η₀ * η₀) + 8 * t := by nlinarith
      exact hP_le.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hle (pow_nonneg (TauCeti.PDE.japaneseBracket_nonneg p) 3))
        hc_nn)
    rw [Prod.norm_def, Prod.mk_sub_mk]
    exact max_le hX_le hP_le'

/-- Limiting wave-operator $O(c^{-2})$ convergence: passing to $t \to \infty$ in the finite-time
wave-operator bound gives
$\langle p \rangle^{-3} \|\mathcal{W}_c^+(x, p) - \mathcal{W}_\infty^+(x, p)\| \le
C_{\mathcal{W}}(\alpha, \eta_0)\,\eta_0\,c^{-2}$. -/
theorem nrLimit_limitingWaveOp_sub_le_of_fields {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c)
    {α C_w s η η₀ β : ℝ} (hs : 3 < s) (hη₀ : η₀ ≤ α)
    (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2)
    (hsmall_nr : 2 * primWaveOpConst α η₀ * |β| * nrForceDiffConst α C_w s * η ≤
      (α - 1) * min 1 η₀)
    {w : E3 → ℝ} (hw : ShortRangeKernel α C_w (gradient w)) {f₀ : E3 → E3 → ℝ}
    (hf₀ : IsSmallInitialData s η f₀) {f_c f_inf : ℝ → E3 → E3 → ℝ}
    (hfc : IsClassicalVlasovSol c β w f₀ f_c) (hfinf : IsClassicalVlasovSol ⊤ β w f₀ f_inf)
    (hEc : IsDecayingForceField α η₀ (selfForceField β w f_c))
    (hEinf : IsDecayingForceField α η₀ (selfForceField β w f_inf)) (z : E3 × E3) :
    TauCeti.PDE.japaneseBracket z.2 ^ (-3 : ℝ) *
        ‖limitingWaveOp c (selfForceField β w f_c) z -
          limitingWaveOp ⊤ (selfForceField β w f_inf) z‖ ≤
      nrWaveOpRateConst α η₀ * η₀ * KineticTransport.invSpeedSq c := by
  have hα : 1 < α := hw.1
  let E_c := selfForceField β w f_c
  let E_inf := selfForceField β w f_inf
  have h52 :=
    (prop_nrLimit_vlasov_of_fields hc hs hη₀ hsmall hsmall_nr hw hf₀ hfc hfinf hEc hEinf).1
  have htend : Tendsto (fun t : ℝ ↦ TauCeti.PDE.japaneseBracket z.2 ^ (-3 : ℝ) *
        ‖finiteWaveOp c E_c t z - finiteWaveOp ⊤ E_inf t z‖) atTop
      (𝓝 (TauCeti.PDE.japaneseBracket z.2 ^ (-3 : ℝ) *
        ‖limitingWaveOp c E_c z - limitingWaveOp ⊤ E_inf z‖)) :=
    tendsto_const_nhds.mul
      (((tendsto_finiteWaveOp_atTop hα hEc c).tendsto_at z).sub
        ((tendsto_finiteWaveOp_atTop hα hEinf ⊤).tendsto_at z)).norm
  exact le_of_tendsto htend
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact h52 t ht z)

private def limitingWaveOpMeasurableEquiv {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c)
    {α η₀ : ℝ} (hα : 1 < α) (hη₀ : η₀ ≤ α) (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2)
    {E : ℝ → E3 → E3} (hE : IsDecayingForceField α η₀ E) : (E3 × E3) ≃ᵐ (E3 × E3) where
  toFun := limitingWaveOp c E
  invFun := limitingWaveOpInv c E
  left_inv := limitingWaveOpInv_limitingWaveOp hc hα hη₀ hsmall hE
  right_inv := limitingWaveOp_limitingWaveOpInv hc hα hη₀ hsmall hE
  measurable_toFun := (contDiff_limitingWaveOp hc hα hE).continuous.measurable
  measurable_invFun := (contDiff_limitingWaveOpInv hc hα hη₀ hsmall hE).continuous.measurable

/-- Parametric $O(c^{-2})$ $L^1(\mathbb{R}^6)$ convergence of the asymptotic
scattering states `scatteringProfile c E_c f₀ → scatteringProfile ⊤ E_inf f₀`. -/
theorem nrLimit_scatteringStates_of_fields {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c)
    {α C_w s η η₀ β : ℝ} (hs : 3 < s) (hη₀ : η₀ ≤ α)
    (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2)
    (hsmall_nr : 2 * primWaveOpConst α η₀ * |β| * nrForceDiffConst α C_w s * η ≤
      (α - 1) * min 1 η₀)
    {w : E3 → ℝ} (hw : ShortRangeKernel α C_w (gradient w)) {f₀ : E3 → E3 → ℝ}
    (hf₀ : IsSmallInitialData s η f₀) {f_c f_inf : ℝ → E3 → E3 → ℝ}
    (hfc : IsClassicalVlasovSol c β w f₀ f_c) (hfinf : IsClassicalVlasovSol ⊤ β w f₀ f_inf)
    (hEc : IsDecayingForceField α η₀ (selfForceField β w f_c))
    (hEinf : IsDecayingForceField α η₀ (selfForceField β w f_inf)) :
    Integrable (fun z : E3 × E3 ↦
      |scatteringProfile c (selfForceField β w f_c) f₀ z -
        scatteringProfile ⊤ (selfForceField β w f_inf) f₀ z|) volume ∧
    ∫ z : E3 × E3,
      |scatteringProfile c (selfForceField β w f_c) f₀ z -
        scatteringProfile ⊤ (selfForceField β w f_inf) f₀ z| ≤
      nrDistL1RateConst α η₀ * KineticTransport.invSpeedSq c *
        ∫ q : E3 × E3,
          TauCeti.PDE.japaneseBracket q.2 ^ 3 * ‖fderiv ℝ (Function.uncurry f₀) q‖ := by
  have hα : 1 < α := hw.1
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hη₀_nn : 0 ≤ η₀ := hEc.nonneg
  let E_c := selfForceField β w f_c
  let E_inf := selfForceField β w f_inf
  set R : ℝ := η₀ * (4 / (α - 1) + 1 / α)
  have hR_nn : 0 ≤ R := by positivity
  set D : ℝ := nrWaveOpRateConst α η₀ * η₀ * KineticTransport.invSpeedSq c
  have hD_nn : 0 ≤ D :=
    mul_nonneg (mul_nonneg (nrWaveOpRateConst_pos α η₀).le hη₀_nn)
      (KineticTransport.invSpeedSq_nonneg c)
  have hf₀_grad := integrable_jb_cube_norm_fderiv_of_isSmallInitialData hs hf₀
  have hfd_inv_inf : ∀ w : E3 × E3, ‖fderiv ℝ (limitingWaveOpInv ⊤ E_inf) w‖ ≤ 2 := fun w ↦ by
    let Z := E3 × E3
    rw [show fderiv ℝ (limitingWaveOpInv ⊤ E_inf) w = ContinuousLinearMap.id ℝ Z +
        (fderiv ℝ (limitingWaveOpInv ⊤ E_inf) w - ContinuousLinearMap.id ℝ Z) by simp]
    have hsub : ‖fderiv ℝ (limitingWaveOpInv ⊤ E_inf) w - ContinuousLinearMap.id ℝ Z‖ ≤ 1 := by
      calc ‖fderiv ℝ (limitingWaveOpInv ⊤ E_inf) w - ContinuousLinearMap.id ℝ Z‖
          ≤ 2 * waveOpDerivConst α * η₀ :=
            norm_fderiv_limitingWaveOpInv_sub_id_le le_top hα hη₀ hsmall hEinf w
        _ ≤ 2 * (1 / 2) := by linarith
        _ = 1 := by norm_num
    exact (norm_add_le _ _).trans
      ((add_le_add ContinuousLinearMap.norm_id_le hsub).trans (by norm_num))
  obtain ⟨hg_cd, hg_int, hg_bound⟩ := integral_jb_cube_fderiv_comp_le
    (contDiff_limitingWaveOpInv le_top hα hη₀ hsmall hEinf)
    (measurePreserving_limitingWaveOpInv le_top hα hη₀ hsmall hEinf)
    hR_nn (norm_limitingWaveOpInv_sub_le le_top hα hη₀ hsmall hEinf)
    hfd_inv_inf hf₀.contDiff hf₀_grad
  let g : E3 × E3 → ℝ := fun z ↦ Function.uncurry f₀ (limitingWaveOpInv ⊤ E_inf z)
  have hW_diff : ∀ z : E3 × E3, ‖limitingWaveOp ⊤ E_inf z - limitingWaveOp c E_c z‖ ≤
      D * TauCeti.PDE.japaneseBracket z.2 ^ 3 := fun z ↦ by
    have h516 := nrLimit_limitingWaveOp_sub_le_of_fields hc hs hη₀ hsmall hsmall_nr hw hf₀ hfc
      hfinf hEc hEinf z
    have hp := TauCeti.PDE.japaneseBracket_pos z.2
    have hmul := mul_le_mul_of_nonneg_left h516 (pow_nonneg hp.le 3)
    have hcancel : TauCeti.PDE.japaneseBracket z.2 ^ 3 *
        TauCeti.PDE.japaneseBracket z.2 ^ (-3 : ℝ) = 1 := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_add hp]; simp
    rw [norm_sub_rev]
    calc ‖limitingWaveOp c E_c z - limitingWaveOp ⊤ E_inf z‖
        = TauCeti.PDE.japaneseBracket z.2 ^ 3 * (TauCeti.PDE.japaneseBracket z.2 ^ (-3 : ℝ) *
            ‖limitingWaveOp c E_c z - limitingWaveOp ⊤ E_inf z‖) := by
          rw [← mul_assoc, hcancel, one_mul]
      _ ≤ TauCeti.PDE.japaneseBracket z.2 ^ 3 * D := hmul
      _ = D * TauCeti.PDE.japaneseBracket z.2 ^ 3 := by ring
  obtain ⟨hdiff_int, hdiff_le⟩ := integral_abs_comp_sub_comp_le
    (contDiff_limitingWaveOp le_top hα hEinf) (contDiff_limitingWaveOp hc hα hEc)
    hR_nn hD_nn (norm_limitingWaveOp_sub_le hα hEinf ⊤) (norm_limitingWaveOp_sub_le hα hEc c)
    (fun z ↦ (norm_fderiv_limitingWaveOp_sub_id_le le_top hα hη₀ hEinf z).trans hsmall)
    (fun z ↦ (norm_fderiv_limitingWaveOp_sub_id_le hc hα hη₀ hEc z).trans hsmall)
    hW_diff hg_cd hg_int
  let H : E3 × E3 → ℝ := fun z ↦
    |scatteringProfile c E_c f₀ z - scatteringProfile ⊤ E_inf f₀ z|
  have hcomp_eq : (fun w : E3 × E3 ↦ H (limitingWaveOp c E_c w)) =
      fun w : E3 × E3 ↦ |g (limitingWaveOp ⊤ E_inf w) - g (limitingWaveOp c E_c w)| := by
    ext w
    dsimp only [H, g]
    rw [scatteringProfile_apply, scatteringProfile_apply,
      limitingWaveOpInv_limitingWaveOp hc hα hη₀ hsmall hEc w, Function.uncurry_apply_pair,
      limitingWaveOpInv_limitingWaveOp le_top hα hη₀ hsmall hEinf w, Function.uncurry_apply_pair,
      abs_sub_comm]
  have hmp := measurePreserving_limitingWaveOp hc hα hη₀ hsmall hEc
  have hemb := (limitingWaveOpMeasurableEquiv hc hα hη₀ hsmall hEc).measurableEmbedding
  have hH_int : Integrable H volume := by
    rw [← hmp.integrable_comp_emb hemb]
    change Integrable (fun w : E3 × E3 ↦ H (limitingWaveOp c E_c w)) volume
    rw [hcomp_eq]
    exact hdiff_int
  refine ⟨hH_int, ?_⟩
  have hH_eq : ∫ z : E3 × E3, H z =
      ∫ w : E3 × E3, |g (limitingWaveOp ⊤ E_inf w) - g (limitingWaveOp c E_c w)| := by
    rw [← hcomp_eq]
    exact (hmp.integral_comp' (f := limitingWaveOpMeasurableEquiv hc hα hη₀ hsmall hEc) H).symm
  have hR_le : 1 + R ≤ 1 + α * (4 / (α - 1) + 1 / α) := by
    have : 0 ≤ 4 / (α - 1) + 1 / α := by positivity
    dsimp only [R]; gcongr
  have hpow6 : 2 * (720 * 64) * (1 + R) ^ 6 ≤ wavePullbackDiffL1Const α := by
    rw [wavePullbackDiffL1Const_apply]; gcongr
  have hfac_nn : 0 ≤ 720 * 64 * (1 + R) ^ 3 * D := by positivity
  have hgrad_nn : 0 ≤ ∫ q : E3 × E3,
      TauCeti.PDE.japaneseBracket q.2 ^ 3 * ‖fderiv ℝ (Function.uncurry f₀) q‖ :=
    integral_nonneg fun q ↦ mul_nonneg (pow_nonneg (TauCeti.PDE.japaneseBracket_nonneg _) 3)
      (norm_nonneg _)
  calc ∫ z : E3 × E3, H z
      = ∫ w : E3 × E3, |g (limitingWaveOp ⊤ E_inf w) - g (limitingWaveOp c E_c w)| := hH_eq
    _ ≤ 720 * 64 * (1 + R) ^ 3 * D *
          ∫ w : E3 × E3, TauCeti.PDE.japaneseBracket w.2 ^ 3 * ‖fderiv ℝ g w‖ := hdiff_le
    _ ≤ 720 * 64 * (1 + R) ^ 3 * D *
          (2 * (1 + R) ^ 3 * ∫ q : E3 × E3,
            TauCeti.PDE.japaneseBracket q.2 ^ 3 * ‖fderiv ℝ (Function.uncurry f₀) q‖) :=
        mul_le_mul_of_nonneg_left hg_bound hfac_nn
    _ = (2 * (720 * 64) * (1 + R) ^ 6) * D *
          ∫ q : E3 × E3, TauCeti.PDE.japaneseBracket q.2 ^ 3 *
            ‖fderiv ℝ (Function.uncurry f₀) q‖ := by ring
    _ ≤ wavePullbackDiffL1Const α * D *
          ∫ q : E3 × E3, TauCeti.PDE.japaneseBracket q.2 ^ 3 *
            ‖fderiv ℝ (Function.uncurry f₀) q‖ := by gcongr
    _ = nrDistL1RateConst α η₀ * KineticTransport.invSpeedSq c *
          ∫ q : E3 × E3,
            TauCeti.PDE.japaneseBracket q.2 ^ 3 * ‖fderiv ℝ (Function.uncurry f₀) q‖ := by
        rw [nrDistL1RateConst_apply]; dsimp only [D]; ring

end ParametricNonRelativisticLimit

/-! ### 3. Unconditional Proposition 5.1, Theorem 1.3, and $C^\infty_c$ Witness -/

section MainNonRelativisticLimit

private lemma classicalVlasovSol_picardAmplitude {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c)
    {α C_w s η β : ℝ} (hs : 3 < s) {w : E3 → ℝ} (hK : ShortRangeKernel α C_w (gradient w))
    {f₀ : E3 → E3 → ℝ} (hf₀ : IsSmallInitialData s η f₀)
    (hη : η ≤ globalExistenceThreshold α C_w s β) :
    ∃ f_u : ℝ → E3 → E3 → ℝ, IsClassicalVlasovSol c β w f₀ f_u ∧
      IsDecayingForceField α (picardAmplitude α) (selfForceField β w f_u) ∧
      ∀ g : ℝ → E3 → E3 → ℝ, IsClassicalVlasovSol c β w f₀ g →
        ∀ t : ℝ, 0 ≤ t → ∀ x p : E3, g t x p = f_u t x p := by
  have hα : 1 < α := hK.1
  have hCw : 0 < C_w := hK.2.2.1
  set η₀ := picardAmplitude α
  have hη₀_pos : 0 < η₀ := picardAmplitude_pos hα
  have hη₀_le : η₀ ≤ α := picardAmplitude_le_alpha (by linarith)
  have hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2 := waveOpDerivConst_mul_picardAmplitude_le hα
  have hboot : forceBootstrapConst α C_w s * |β| * η ≤ η₀ :=
    forceBootstrapConst_mul_le_picardAmplitude hα hCw hs hη
  let E_lim := picardLimitForceField c β w f₀
  have hE_lim : IsDecayingForceField α η₀ E_lim := isDecayingForceField_picardLimitForceField
    hc hα hs hη₀_pos.le hη₀_le hsmall hK hf₀ hboot
  let E_sol := selfForceField β w (perturbedFlowDist c E_lim f₀)
  let f := perturbedFlowDist c E_sol f₀
  have hE_sol_dec : IsDecayingForceField α η₀ E_sol :=
    (isDecayingForceField_selfForceField_perturbedFlowDist
      hc hα hs hη₀_le hsmall hK hE_lim hf₀ β).mono hboot
  have hE_lim_cb := hE_lim.isCompactBoundedForceField
  have hdec := isDecayingForceField_picardForceField (c := c)
    hc hα hs hη₀_pos.le hη₀_le hsmall hK hf₀ hboot
  have hIcc_bd : ∀ {E' : ℝ → E3 → E3}, IsDecayingForceField α η₀ E' →
      ∀ {T : ℝ}, 0 ≤ T → ∀ τ ∈ Set.Icc 0 T, ∀ z : E3,
        ‖E' τ z‖ ≤ η₀ * max 1 ((1 + T) ^ (-(α + 1))) ∧
          ‖fderiv ℝ (E' τ) z‖ ≤ η₀ * max 1 ((1 + T) ^ (-(α + 2))) := by
    intro E' hE' T _ τ hτ z
    have hpow : ∀ e : ℝ, (1 + τ) ^ e ≤ max 1 ((1 + T) ^ e) := fun e ↦ by
      rcases le_total e 0 with he | he
      · exact (Real.rpow_le_one_of_one_le_of_nonpos
          (by linarith [hτ.1]) he).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow (by linarith [hτ.1]) (by linarith [hτ.2]) he).trans
          (le_max_right _ _)
    exact ⟨(hE'.norm_le hτ.1 z).trans (mul_le_mul_of_nonneg_left (hpow _) hE'.nonneg),
      (hE'.norm_fderiv_le hτ.1 z).trans (mul_le_mul_of_nonneg_left (hpow _) hE'.nonneg)⟩
  have hb_sup : ∀ {E₁ E₂ : ℝ → E3 → E3} (τ M : ℝ), (∀ z : E3, ‖E₁ τ z - E₂ τ z‖ ≤ M) →
      BddAbove (Set.range fun z : E3 ↦ ‖E₁ τ z - E₂ τ z‖) := fun _ M hM ↦
    ⟨M, by rintro _ ⟨z, rfl⟩; exact hM z⟩
  have hsup_nn : ∀ {E₁ E₂ : ℝ → E3 → E3} (τ M : ℝ), (∀ z : E3, ‖E₁ τ z - E₂ τ z‖ ≤ M) →
      0 ≤ fieldSupDiff E₁ E₂ τ := fun τ M hM ↦
    le_csSup_of_le (hb_sup τ M hM) ⟨0, rfl⟩ (norm_nonneg _)
  have hint_sup : ∀ {E₁ E₂ : ℝ → E3 → E3},
      IsCompactBoundedForceField E₁ → IsCompactBoundedForceField E₂ →
      ∀ {T : ℝ}, 0 ≤ T → IntervalIntegrable (fieldSupDiff E₁ E₂) volume 0 T := by
    intro E₁ E₂ hE₁ hE₂ T hT
    obtain ⟨M₁, _, hM₁⟩ := hE₁.exists_bounds hT
    obtain ⟨M₂, _, hM₂⟩ := hE₂.exists_bounds hT
    have hB : ∀ τ ∈ Set.Icc 0 T, ∀ z : E3, ‖E₁ τ z - E₂ τ z‖ ≤ M₁ + M₂ := fun τ hτ z ↦
      (norm_sub_le _ _).trans (add_le_add (hM₁ τ hτ z).1 (hM₂ τ hτ z).1)
    have hmeas : Measurable (Set.indicator (Set.Icc 0 T) (fieldSupDiff E₁ E₂)) := by
      refine measurable_of_Ioi fun a ↦ ?_
      let U : Set ℝ := ⋃ z : E3, {τ : ℝ | a < ‖E₁ (max τ 0) z - E₂ (max τ 0) z‖}
      have hU : IsOpen U := isOpen_iUnion fun z ↦ isOpen_lt continuous_const
        (((hE₁.continuous_clamp.comp (continuous_id.prodMk continuous_const)).sub
          (hE₂.continuous_clamp.comp (continuous_id.prodMk continuous_const))).norm)
      have hmem : ∀ τ ∈ Set.Icc 0 T, a < fieldSupDiff E₁ E₂ τ ↔ τ ∈ U := fun τ hτ ↦ by
        rw [fieldSupDiff_apply, lt_csSup_iff (hb_sup τ (M₁ + M₂) (hB τ hτ))
          (Set.range_nonempty _)]
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_range, exists_exists_eq_and, U,
          max_eq_left hτ.1]
      by_cases ha : a < 0
      · rw [show (Set.indicator (Set.Icc 0 T) (fieldSupDiff E₁ E₂)) ⁻¹' Set.Ioi a = Set.univ by
          ext τ; by_cases hτ : τ ∈ Set.Icc 0 T
          · simpa [Set.indicator_of_mem hτ] using ha.trans_le (hsup_nn τ (M₁ + M₂) (hB τ hτ))
          · simpa [Set.indicator_of_notMem hτ] using ha]
        exact MeasurableSet.univ
      · rw [show (Set.indicator (Set.Icc 0 T) (fieldSupDiff E₁ E₂)) ⁻¹' Set.Ioi a =
            Set.Icc 0 T ∩ U by
          ext τ; by_cases hτ : τ ∈ Set.Icc 0 T
          · simp only [Set.mem_preimage, Set.mem_Ioi, Set.indicator_of_mem hτ, Set.mem_inter_iff,
              hτ, true_and]; exact hmem τ hτ
          · simpa [Set.indicator_of_notMem hτ, hτ] using ha]
        exact measurableSet_Icc.inter hU.measurableSet
    have hint : IntegrableOn (Set.indicator (Set.Icc 0 T) (fieldSupDiff E₁ E₂)) (Set.Icc 0 T)
        volume := IntegrableOn.of_bound measure_Icc_lt_top hmeas.aestronglyMeasurable (M₁ + M₂)
      (ae_restrict_of_forall_mem measurableSet_Icc fun τ hτ ↦ by
        rw [Set.indicator_of_mem hτ, Real.norm_of_nonneg (hsup_nn τ (M₁ + M₂) (hB τ hτ))]
        exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨z, rfl⟩; exact hB τ hτ z))
    have hsub : Set.Ioc 0 T ⊆ Set.Icc 0 T := Set.Ioc_subset_Icc_self
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      ((hint.mono_set hsub).congr_fun (fun τ hτ ↦ Set.indicator_of_mem (hsub hτ) _)
        measurableSet_Ioc)
  have hagree : ∀ t : ℝ, 0 ≤ t → ∀ x : E3, E_sol t x = E_lim t x := fun t ht x ↦ by
    obtain ⟨C_t, _, hbound, _⟩ := tendstoUniformlyOn_picardForceField
      hc hα hs hη₀_pos.le hη₀_le hsmall hK hf₀ hboot ht
    set M := η₀ * max 1 ((1 + t) ^ (-(α + 1)))
    set L := η₀ * max 1 ((1 + t) ^ (-(α + 2)))
    have hM_nn : 0 ≤ M := mul_nonneg hη₀_pos.le (by positivity)
    have hL_nn : 0 ≤ L := mul_nonneg hη₀_pos.le (by positivity)
    set A := bieleckiLipConst α C_w s η β t M L
    have hA_nn : 0 ≤ A := by
      have hα2 : 0 < 2 - α := sub_pos.mpr hK.2.1
      have hI := (integral_japaneseBracket_neg_rpow_pos hs).le
      have hJ := (integral_japaneseBracket_neg_rpow_pos (s := 9) (by norm_num)).le
      have hη_nn := hf₀.nonneg
      dsimp only [A]; rw [bieleckiLipConst_apply]; positivity
    have hdiff : ∀ n : ℕ, ‖picardForceField c β w f₀ (n + 1) t x - E_sol t x‖ ≤
        A * (t * (2 * C_t * (1 / 2 : ℝ) ^ n)) := fun n ↦ by
      rw [picardForceField_succ_def]
      refine (norm_selfForceField_perturbedFlowDist_sub_le hs hK
        (hdec n).isCompactBoundedForceField hE_lim_cb hf₀ ht hM_nn hL_nn
        (fun τ hτ z ↦ hIcc_bd (hdec n) ht τ hτ z)
        (fun τ hτ z ↦ hIcc_bd hE_lim ht τ hτ z) ⟨ht, le_rfl⟩ x).trans
        (mul_le_mul_of_nonneg_left ((intervalIntegral.integral_mono_on ht
          (hint_sup (hdec n).isCompactBoundedForceField hE_lim_cb ht)
          intervalIntegrable_const fun τ hτ ↦
            csSup_le (Set.range_nonempty _) (by rintro _ ⟨z, rfl⟩; exact hbound n τ hτ z)).trans_eq
          (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul])) hA_nn)
    have htend_half : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact tendsto_nhds_unique
      (tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hdiff (by
        simpa only [mul_zero, mul_assoc] using
          (tendsto_const_nhds (x := A * (t * (2 * C_t)))).mul htend_half)))
      (tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ hbound (n + 1) t ⟨ht, le_rfl⟩ x) (by
          simpa only [mul_zero, Function.comp_apply] using
            (tendsto_const_nhds (x := 2 * C_t)).mul (htend_half.comp (tendsto_add_atTop_nat 1)))))
  have hvec_eq : charVecField c E_sol = charVecField c E_lim := by
    funext s z; rw [charVecField_apply, charVecField_apply, hagree (max s 0) (le_max_right s 0) z.1]
  have hflow_eq : charFlow c E_sol = charFlow c E_lim := by
    ext s t x p <;> simp only [charFlow_apply, hvec_eq]
  have hf_eq : f = perturbedFlowDist c E_lim f₀ := by
    ext t x p; simp only [f, perturbedFlowDist_apply, charX_apply, charP_apply, hflow_eq]
  have hf_sol : IsClassicalVlasovSol c β w f₀ f := isClassicalVlasovSol_of_isSmallInitialData hs
    hf₀ hE_sol_dec.isCompactBoundedForceField (by change E_sol = selfForceField β w f; rw [hf_eq])
  refine ⟨f, hf_sol, ?_, fun g hg t ht x p ↦
    (eq_of_isClassicalVlasovSol hs hK hf₀ hf_sol hg ht x p).symm⟩
  rwa [show selfForceField β w f = E_sol by dsimp only [E_sol]; rw [hf_eq]]

private lemma selfForceField_eq_on_nonneg {β : ℝ} {w : E3 → ℝ} {f₁ f₂ : ℝ → E3 → E3 → ℝ}
    (huniq : ∀ t : ℝ, 0 ≤ t → ∀ x p : E3, f₁ t x p = f₂ t x p)
    {t : ℝ} (ht : 0 ≤ t) (x : E3) :
    selfForceField β w f₁ t x = selfForceField β w f₂ t x := by
  simp only [selfForceField_apply, momentumAverage_apply]
  exact congrArg (β • ·) (integral_congr_ae (ae_of_all _ fun y ↦
    congrArg (· • gradient w (x - y)) (integral_congr_ae (ae_of_all _ fun p ↦ huniq t ht y p))))

private lemma charFlow_eq_of_eq_on_nonneg (c : WithTop ℝ) {β : ℝ} {w : E3 → ℝ}
    {f₁ f₂ : ℝ → E3 → E3 → ℝ}
    (huniq : ∀ t : ℝ, 0 ≤ t → ∀ x p : E3, f₁ t x p = f₂ t x p) :
    charFlow c (selfForceField β w f₁) = charFlow c (selfForceField β w f₂) := by
  have hvec : charVecField c (selfForceField β w f₁) = charVecField c (selfForceField β w f₂) := by
    funext s z
    rw [charVecField_apply, charVecField_apply,
      selfForceField_eq_on_nonneg huniq (le_max_right s 0) z.1]
  ext s t x p <;> simp only [charFlow_apply, hvec]

private lemma finiteWaveOp_eq_of_eq_on_nonneg (c : WithTop ℝ) {β : ℝ} {w : E3 → ℝ}
    {f₁ f₂ : ℝ → E3 → E3 → ℝ}
    (huniq : ∀ t : ℝ, 0 ≤ t → ∀ x p : E3, f₁ t x p = f₂ t x p) :
    finiteWaveOp c (selfForceField β w f₁) = finiteWaveOp c (selfForceField β w f₂) := by
  ext t z i <;> simp only [finiteWaveOp_apply, charFlow_eq_of_eq_on_nonneg c huniq]

private lemma limitingWaveOp_eq_of_eq_on_nonneg (c : WithTop ℝ) {β : ℝ} {w : E3 → ℝ}
    {f₁ f₂ : ℝ → E3 → E3 → ℝ}
    (huniq : ∀ t : ℝ, 0 ≤ t → ∀ x p : E3, f₁ t x p = f₂ t x p) :
    limitingWaveOp c (selfForceField β w f₁) = limitingWaveOp c (selfForceField β w f₂) := by
  funext z
  refine Prod.ext ?_ ?_
  · simp only [limitingWaveOp_apply, charX_apply, charP_apply]
    exact congrArg (z.1 - ·) (setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ by
      rw [charFlow_eq_of_eq_on_nonneg c huniq,
        selfForceField_eq_on_nonneg huniq (Set.mem_Ioi.mp hτ).le])
  · simp only [limitingWaveOp_apply, charX_apply]
    exact congrArg (z.2 + ·) (setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ by
      rw [charFlow_eq_of_eq_on_nonneg c huniq,
        selfForceField_eq_on_nonneg huniq (Set.mem_Ioi.mp hτ).le])

private lemma scatteringProfile_eq_of_eq_on_nonneg (c : WithTop ℝ) {β : ℝ} {w : E3 → ℝ}
    {f₀ : E3 → E3 → ℝ} {f₁ f₂ : ℝ → E3 → E3 → ℝ}
    (huniq : ∀ t : ℝ, 0 ≤ t → ∀ x p : E3, f₁ t x p = f₂ t x p) :
    scatteringProfile c (selfForceField β w f₁) f₀ =
      scatteringProfile c (selfForceField β w f₂) f₀ := by
  ext z
  simp only [scatteringProfile_apply, limitingWaveOpInv_apply,
    limitingWaveOp_eq_of_eq_on_nonneg c huniq]

/-- Unconditional non-relativistic limit bounds: assuming only
`IsSmallInitialData s η f₀` with `η ≤ nrLimitSmallThreshold α C_w s β`, for every `1 ≤ c ≤ ∞`
any classical global Vlasov solutions `f_c` and `f_inf` satisfy the uniform-in-$t \ge 0$
$O(c^{-2})$ bounds for finite-time wave operators, self-consistent force fields,
forward-free-flow shifted $L^1(\mathbb{R}^6)$ distributions, and characteristic flows. -/
theorem prop_nrLimit_vlasov {α C_w s η β : ℝ} (hs : 3 < s) {w : E3 → ℝ}
    (hK : ShortRangeKernel α C_w (gradient w)) {f₀ : E3 → E3 → ℝ}
    (hf₀ : IsSmallInitialData s η f₀) (hη : η ≤ nrLimitSmallThreshold α C_w s β)
    {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c) {f_c f_inf : ℝ → E3 → E3 → ℝ}
    (hfc : IsClassicalVlasovSol c β w f₀ f_c) (hfinf : IsClassicalVlasovSol ⊤ β w f₀ f_inf) :
    let η₀ := picardAmplitude α
    (∀ t : ℝ, 0 ≤ t → ∀ z : E3 × E3,
      TauCeti.PDE.japaneseBracket z.2 ^ (-3 : ℝ) *
          ‖finiteWaveOp c (selfForceField β w f_c) t z -
            finiteWaveOp ⊤ (selfForceField β w f_inf) t z‖ ≤
        nrWaveOpRateConst α η₀ * η₀ * KineticTransport.invSpeedSq c) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x : E3,
      ‖selfForceField β w f_c t x - selfForceField β w f_inf t x‖ ≤
        nrForceRateConst α C_w s η₀ β * η * (1 + t) ^ (-(α + 1)) *
          KineticTransport.invSpeedSq c) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x : E3,
      ‖selfForceField β w f_c t x - selfForceField β w f_inf t x‖ ≤
        ((α - 1) / 2 * (1 + nrWaveOpRateConst α η₀ * η₀)) * η₀ * (1 + t) ^ (-(α + 1)) *
          KineticTransport.invSpeedSq c) ∧
    (∀ t : ℝ, 0 ≤ t →
      Integrable (fun z : E3 × E3 ↦
        |f_c t (z.1 + t • KineticTransport.relativisticVelocity c z.2) z.2 -
          f_inf t (z.1 + t • z.2) z.2|) volume ∧
      ∫ z : E3 × E3,
        |f_c t (z.1 + t • KineticTransport.relativisticVelocity c z.2) z.2 -
          f_inf t (z.1 + t • z.2) z.2| ≤
        nrDistL1RateConst α η₀ * KineticTransport.invSpeedSq c *
          ∫ q : E3 × E3,
            TauCeti.PDE.japaneseBracket q.2 ^ 3 * ‖fderiv ℝ (Function.uncurry f₀) q‖) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x p : E3,
      ‖charFlow c (selfForceField β w f_c) t 0 x p -
          charFlow ⊤ (selfForceField β w f_inf) t 0 x p‖ ≤
        ((1 + t) * (nrWaveOpRateConst α η₀ * η₀) + 8 * t) *
          TauCeti.PDE.japaneseBracket p ^ 3 * KineticTransport.invSpeedSq c) := by
  have hα : 1 < α := hK.1
  have hα2 : α < 2 := hK.2.1
  have hC : 0 < C_w := hK.2.2.1
  have hη_ge := hη.trans (nrLimitSmallThreshold_le_globalExistenceThreshold α C_w s β)
  obtain ⟨f_cu, hfc_u, hEc_u, huniq_c⟩ := classicalVlasovSol_picardAmplitude hc hs hK hf₀ hη_ge
  obtain ⟨f_iu, hfi_u, hEi_u, huniq_i⟩ :=
    classicalVlasovSol_picardAmplitude le_top hs hK hf₀ hη_ge
  have hc_u := huniq_c f_c hfc
  have hi_u := huniq_i f_inf hfinf
  obtain ⟨h1, h2, h3, h4, h5⟩ := prop_nrLimit_vlasov_of_fields hc hs
    (picardAmplitude_le_alpha (by linarith)) (waveOpDerivConst_mul_picardAmplitude_le hα)
    (nrLimitSmallThreshold_spec hα hα2 hC hs hη) hK hf₀ hfc_u hfi_u hEc_u hEi_u
  refine ⟨fun t ht z ↦ ?_, fun t ht x ↦ ?_, fun t ht x ↦ ?_, fun t ht ↦ ?_,
    fun t ht x p ↦ ?_⟩
  · simpa only [finiteWaveOp_eq_of_eq_on_nonneg c hc_u,
      finiteWaveOp_eq_of_eq_on_nonneg ⊤ hi_u] using h1 t ht z
  · simpa only [selfForceField_eq_on_nonneg hc_u ht x,
      selfForceField_eq_on_nonneg hi_u ht x] using h2 t ht x
  · simpa only [selfForceField_eq_on_nonneg hc_u ht x,
      selfForceField_eq_on_nonneg hi_u ht x] using h3 t ht x
  · have hfun : (fun z : E3 × E3 ↦
        |f_c t (z.1 + t • KineticTransport.relativisticVelocity c z.2) z.2 -
          f_inf t (z.1 + t • z.2) z.2|) =
        fun z : E3 × E3 ↦
          |f_cu t (z.1 + t • KineticTransport.relativisticVelocity c z.2) z.2 -
            f_iu t (z.1 + t • z.2) z.2| := by
      ext z; rw [hc_u t ht, hi_u t ht]
    simpa only [hfun] using h4 t ht
  · simpa only [charFlow_eq_of_eq_on_nonneg c hc_u,
      charFlow_eq_of_eq_on_nonneg ⊤ hi_u] using h5 t ht x p

/-- Unconditional limiting wave-operator and asymptotic scattering-state convergence: assuming
`IsSmallInitialData s η f₀` with `η ≤ nrLimitSmallThreshold α C_w s β`, for every `1 ≤ c ≤ ∞`
any classical global Vlasov solutions `f_c` and `f_inf` satisfy:
1. $\langle p \rangle^{-3}\|\mathcal{W}_c^+(x, p) - \mathcal{W}_\infty^+(x, p)\| \le
   C_{\mathcal{W}}(\alpha, \eta_0)\,\eta_0\,c^{-2}$,
2. nonnegativity and $L^1(\mathbb{R}^6)$ integrability of the scattering profiles $f_c^+$ and
   $f_\infty^+$,
3. $L^1(\mathbb{R}^6)$ convergence bound
   $\|f_c^+ - f_\infty^+\|_{L^1} \le C_{L^1}(\alpha, \eta_0)\,c^{-2}\,
   \|\langle p \rangle^3 D f^0\|_{L^1}$. -/
theorem nrLimit_scatteringStates {α C_w s η β : ℝ} (hs : 3 < s) {w : E3 → ℝ}
    (hK : ShortRangeKernel α C_w (gradient w)) {f₀ : E3 → E3 → ℝ}
    (hf₀ : IsSmallInitialData s η f₀) (hη : η ≤ nrLimitSmallThreshold α C_w s β)
    {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c) {f_c f_inf : ℝ → E3 → E3 → ℝ}
    (hfc : IsClassicalVlasovSol c β w f₀ f_c) (hfinf : IsClassicalVlasovSol ⊤ β w f₀ f_inf) :
    let η₀ := picardAmplitude α
    (∀ z : E3 × E3, TauCeti.PDE.japaneseBracket z.2 ^ (-3 : ℝ) *
        ‖limitingWaveOp c (selfForceField β w f_c) z -
          limitingWaveOp ⊤ (selfForceField β w f_inf) z‖ ≤
      nrWaveOpRateConst α η₀ * η₀ * KineticTransport.invSpeedSq c) ∧
    (∀ z : E3 × E3, 0 ≤ scatteringProfile c (selfForceField β w f_c) f₀ z) ∧
    Integrable (scatteringProfile c (selfForceField β w f_c) f₀) volume ∧
    (∀ z : E3 × E3, 0 ≤ scatteringProfile ⊤ (selfForceField β w f_inf) f₀ z) ∧
    Integrable (scatteringProfile ⊤ (selfForceField β w f_inf) f₀) volume ∧
    Integrable (fun z : E3 × E3 ↦
      |scatteringProfile c (selfForceField β w f_c) f₀ z -
        scatteringProfile ⊤ (selfForceField β w f_inf) f₀ z|) volume ∧
    ∫ z : E3 × E3,
      |scatteringProfile c (selfForceField β w f_c) f₀ z -
        scatteringProfile ⊤ (selfForceField β w f_inf) f₀ z| ≤
      nrDistL1RateConst α η₀ * KineticTransport.invSpeedSq c *
        ∫ q : E3 × E3,
          TauCeti.PDE.japaneseBracket q.2 ^ 3 * ‖fderiv ℝ (Function.uncurry f₀) q‖ := by
  have hα : 1 < α := hK.1
  have hα2 : α < 2 := hK.2.1
  have hC : 0 < C_w := hK.2.2.1
  have hη₀_le : picardAmplitude α ≤ α := picardAmplitude_le_alpha (by linarith)
  have hsmall := waveOpDerivConst_mul_picardAmplitude_le hα
  have hsmall_nr := nrLimitSmallThreshold_spec hα hα2 hC hs hη
  have hη_ge := hη.trans (nrLimitSmallThreshold_le_globalExistenceThreshold α C_w s β)
  obtain ⟨f_cu, hfc_u, hEc_u, huniq_c⟩ := classicalVlasovSol_picardAmplitude hc hs hK hf₀ hη_ge
  obtain ⟨f_iu, hfi_u, hEi_u, huniq_i⟩ :=
    classicalVlasovSol_picardAmplitude le_top hs hK hf₀ hη_ge
  have hc_u := huniq_c f_c hfc
  have hi_u := huniq_i f_inf hfinf
  have hSc := scattering_of_isSmallInitialData hc hα hs hη₀_le hsmall hf₀ hfc_u hEc_u
  have hSi := scattering_of_isSmallInitialData le_top hα hs hη₀_le hsmall hf₀ hfi_u hEi_u
  obtain ⟨hL1_int, hL1_le⟩ := nrLimit_scatteringStates_of_fields hc hs hη₀_le hsmall hsmall_nr
    hK hf₀ hfc_u hfi_u hEc_u hEi_u
  have h516 := nrLimit_limitingWaveOp_sub_le_of_fields hc hs hη₀_le hsmall hsmall_nr hK hf₀
    hfc_u hfi_u hEc_u hEi_u
  rw [← limitingWaveOp_eq_of_eq_on_nonneg c hc_u, ← limitingWaveOp_eq_of_eq_on_nonneg ⊤ hi_u]
    at h516
  rw [← scatteringProfile_eq_of_eq_on_nonneg c hc_u,
    ← scatteringProfile_eq_of_eq_on_nonneg ⊤ hi_u] at hL1_int hL1_le
  refine ⟨h516, ?_, ?_, ?_, ?_, hL1_int, hL1_le⟩
  · simpa only [← scatteringProfile_eq_of_eq_on_nonneg c hc_u] using hSc.1
  · simpa only [← scatteringProfile_eq_of_eq_on_nonneg c hc_u] using hSc.2.1
  · simpa only [← scatteringProfile_eq_of_eq_on_nonneg ⊤ hi_u] using hSi.1
  · simpa only [← scatteringProfile_eq_of_eq_on_nonneg ⊤ hi_u] using hSi.2.1

/-- Explicit $c \to \infty$ convergence (`Tendsto ... atTop (𝓝 0)`) of the asymptotic scattering
states $\|f_c^+ - f_\infty^+\|_{L^1(\mathbb{R}^6)} \to 0$. -/
theorem tendsto_nrLimit_scatteringStates_atTop {α C_w s η β : ℝ} (hs : 3 < s) {w : E3 → ℝ}
    (hK : ShortRangeKernel α C_w (gradient w)) {f₀ : E3 → E3 → ℝ}
    (hf₀ : IsSmallInitialData s η f₀) (hη : η ≤ nrLimitSmallThreshold α C_w s β)
    {f : ℝ → ℝ → E3 → E3 → ℝ}
    (hf : ∀ c : ℝ, 1 ≤ c → IsClassicalVlasovSol (c : WithTop ℝ) β w f₀ (f c))
    {f_inf : ℝ → E3 → E3 → ℝ} (hfinf : IsClassicalVlasovSol ⊤ β w f₀ f_inf) :
    Tendsto (fun c : ℝ ↦ ∫ z : E3 × E3,
      |scatteringProfile (c : WithTop ℝ) (selfForceField β w (f c)) f₀ z -
        scatteringProfile ⊤ (selfForceField β w f_inf) f₀ z|) atTop (𝓝 0) := by
  have hα : 1 < α := hK.1
  set η₀ := picardAmplitude α
  set G : ℝ := ∫ q : E3 × E3,
    TauCeti.PDE.japaneseBracket q.2 ^ 3 * ‖fderiv ℝ (Function.uncurry f₀) q‖
  have hinv_lim : Tendsto (fun c : ℝ ↦ KineticTransport.invSpeedSq (c : WithTop ℝ)) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun c : ℝ ↦ c⁻¹ ^ 2) atTop (𝓝 0) := by
      simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
        (tendsto_id : Tendsto id (atTop : Filter ℝ) atTop)).pow 2
    simpa only [KineticTransport.invSpeedSq_coe] using h1
  have hlim : Tendsto (fun c : ℝ ↦
      nrDistL1RateConst α η₀ * KineticTransport.invSpeedSq (c : WithTop ℝ) * G) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      ((tendsto_const_nhds (x := nrDistL1RateConst α η₀)).mul hinv_lim).mul_const G
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with c hc
  have hc_wt : (1 : WithTop ℝ) ≤ (c : WithTop ℝ) := by
    rw [← WithTop.coe_one, WithTop.coe_le_coe]; exact hc
  have hbd := (nrLimit_scatteringStates hs hK hf₀ hη hc_wt (hf c hc) hfinf).2.2.2.2.2.2
  simpa only [mul_assoc] using hbd

/-- Non-vacuity witness: for any $1 < \alpha < 2$, $C_w > 0$, $s > 3$, $\beta \in \mathbb{R}$, and
short-range potential $w$, there exists a nontrivial nonnegative $f^0 \in C^\infty_c(\mathbb{R}^6)$
with $f^0(0, 0) > 0$ below `nrLimitSmallThreshold`, admitting unique global solutions for all
$1 \le c \le \infty$ that satisfy the non-relativistic limit estimates and $c \to \infty$
scattering-state convergence. -/
theorem exists_nonzero_compactSupport_nrLimit_witness {α C_w s β : ℝ}
    (hα : 1 < α) (hs : 3 < s) {w : E3 → ℝ} (hw : ShortRangePotential α C_w w) :
    ∃ (f₀ : E3 → E3 → ℝ) (η : ℝ),
      ContDiff ℝ ∞ (Function.uncurry f₀) ∧ HasCompactSupport (Function.uncurry f₀) ∧
      (∀ x p : E3, 0 ≤ f₀ x p) ∧ 0 < f₀ 0 0 ∧
      0 < η ∧ η ≤ nrLimitSmallThreshold α C_w s β ∧ IsSmallInitialData s η f₀ ∧
      ∃ (f : WithTop ℝ → ℝ → E3 → E3 → ℝ),
        (∀ c : WithTop ℝ, (1 : WithTop ℝ) ≤ c → IsClassicalVlasovSol c β w f₀ (f c)) ∧
        (∀ c : WithTop ℝ, (1 : WithTop ℝ) ≤ c →
          (∀ t : ℝ, 0 ≤ t →
            ∫ z : E3 × E3,
              |f c t (z.1 + t • KineticTransport.relativisticVelocity c z.2) z.2 -
                f ⊤ t (z.1 + t • z.2) z.2| ≤
              nrDistL1RateConst α (picardAmplitude α) * KineticTransport.invSpeedSq c *
                ∫ q : E3 × E3,
                  TauCeti.PDE.japaneseBracket q.2 ^ 3 * ‖fderiv ℝ (Function.uncurry f₀) q‖) ∧
          ∫ z : E3 × E3,
            |scatteringProfile c (selfForceField β w (f c)) f₀ z -
              scatteringProfile ⊤ (selfForceField β w (f ⊤)) f₀ z| ≤
            nrDistL1RateConst α (picardAmplitude α) * KineticTransport.invSpeedSq c *
              ∫ q : E3 × E3,
                TauCeti.PDE.japaneseBracket q.2 ^ 3 * ‖fderiv ℝ (Function.uncurry f₀) q‖) := by
  have hα2 : α < 2 := hw.2.1
  have hCw : 0 < C_w := hw.2.2.1
  let b : ContDiffBump (0 : E3) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let g : E3 × E3 → ℝ := fun q ↦ b q.1 * b q.2
  have hg_cd : ContDiff ℝ ∞ g := (b.contDiff.comp contDiff_fst).mul (b.contDiff.comp contDiff_snd)
  have hg_supp_sub : Function.support g ⊆ Metric.closedBall (0 : E3 × E3) 2 := fun q hq ↦ by
    have hq1 : b q.1 ≠ 0 := left_ne_zero_of_mul (Function.mem_support.mp hq)
    have hq2 : b q.2 ≠ 0 := right_ne_zero_of_mul (Function.mem_support.mp hq)
    rw [← Function.mem_support, b.support_eq, Metric.mem_ball, dist_zero_right] at hq1 hq2
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]; exact max_le hq1.le hq2.le
  have hg_tsupp_sub : tsupport g ⊆ Metric.closedBall (0 : E3 × E3) 2 :=
    closure_minimal hg_supp_sub Metric.isClosed_closedBall
  let W : E3 × E3 → ℝ := fun q ↦
    TauCeti.PDE.japaneseBracket q.1 ^ s * TauCeti.PDE.japaneseBracket q.2 ^ 8 * |g q| +
      TauCeti.PDE.japaneseBracket q.1 ^ s * TauCeti.PDE.japaneseBracket q.2 ^ 9 * ‖fderiv ℝ g q‖
  have hjb : Continuous (TauCeti.PDE.japaneseBracket : E3 → ℝ) :=
    TauCeti.PDE.contDiff_japaneseBracket.continuous
  have hjb_pow : ∀ k : ℕ, Continuous (fun q : E3 × E3 ↦
      TauCeti.PDE.japaneseBracket q.1 ^ s * TauCeti.PDE.japaneseBracket q.2 ^ k) := fun k ↦
    ((hjb.comp continuous_fst).rpow_const (fun _ ↦ Or.inl (TauCeti.PDE.japaneseBracket_pos _).ne')
      ).mul ((hjb.comp continuous_snd).pow k)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E3 × E3) 2).exists_bound_of_continuousOn
    (((hjb_pow 8).mul hg_cd.continuous.abs).add
      ((hjb_pow 9).mul (hg_cd.continuous_fderiv (by simp)).norm)).continuousOn
  set M₁ : ℝ := max M 1
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hW_le : ∀ q : E3 × E3, W q ≤ M₁ := fun q ↦ by
    by_cases hq : q ∈ Metric.closedBall (0 : E3 × E3) 2
    · exact (le_abs_self _).trans ((hM q hq).trans (le_max_left _ _))
    · have hg0 : g q = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hq (hg_tsupp_sub h)
      have hfd0 : fderiv ℝ g q = 0 := by
        by_contra hne
        exact hq (hg_tsupp_sub (support_fderiv_subset ℝ (Function.mem_support.mpr hne)))
      simpa [W, hg0, hfd0] using hM₁_pos.le
  set η := nrLimitSmallThreshold α C_w s β
  have hη_pos : 0 < η := nrLimitSmallThreshold_pos hα hα2 hCw hs β
  set ε : ℝ := η / M₁
  have hε_pos : 0 < ε := div_pos hη_pos hM₁_pos
  let f₀ : E3 → E3 → ℝ := fun x p ↦ ε * g (x, p)
  have hf₀_cd : ContDiff ℝ ∞ (Function.uncurry f₀) :=
    show ContDiff ℝ ∞ (fun q ↦ ε * g q) from contDiff_const.mul hg_cd
  have hf₀_csupp : HasCompactSupport (Function.uncurry f₀) :=
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3 × E3) 2)
      hg_supp_sub).comp_left (mul_zero ε)
  have hf₀_nn : ∀ x p : E3, 0 ≤ f₀ x p := fun x p ↦
    mul_nonneg hε_pos.le (mul_nonneg b.nonneg b.nonneg)
  have hf₀_pos : 0 < f₀ 0 0 := by
    have hb0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
    simp [f₀, g, hb0, hε_pos]
  have hf₀_small : IsSmallInitialData s η f₀ := by
    refine ⟨hf₀_cd.of_le (by simp), hf₀_nn, fun x p ↦ ?_⟩
    have hfd : fderiv ℝ (Function.uncurry f₀) (x, p) = ε • fderiv ℝ g (x, p) :=
      ((hg_cd.differentiable (by simp) (x, p)).hasFDerivAt.const_smul ε).fderiv
    rw [hfd, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos,
      show |f₀ x p| = ε * |g (x, p)| by dsimp only [f₀]; rw [abs_mul, abs_of_pos hε_pos]]
    calc TauCeti.PDE.japaneseBracket x ^ s * TauCeti.PDE.japaneseBracket p ^ 8 * (ε * |g (x, p)|) +
          TauCeti.PDE.japaneseBracket x ^ s * TauCeti.PDE.japaneseBracket p ^ 9 *
            (ε * ‖fderiv ℝ g (x, p)‖)
        = ε * W (x, p) := by dsimp only [W]; ring
      _ ≤ ε * M₁ := mul_le_mul_of_nonneg_left (hW_le (x, p)) hε_pos.le
      _ = η := by dsimp [ε]; field_simp [hM₁_pos.ne']
  have hK := hw.shortRangeKernel
  have hη_ge := le_trans le_rfl (nrLimitSmallThreshold_le_globalExistenceThreshold α C_w s β)
  choose f_sol hf_sol using fun c (hc : (1 : WithTop ℝ) ≤ c) ↦
    classicalVlasovSol_picardAmplitude hc hs hK hf₀_small hη_ge
  let f : WithTop ℝ → ℝ → E3 → E3 → ℝ := fun c ↦
    if hc : (1 : WithTop ℝ) ≤ c then f_sol c hc else fun _ _ _ ↦ 0
  have hf_is : ∀ c : WithTop ℝ, (1 : WithTop ℝ) ≤ c → IsClassicalVlasovSol c β w f₀ (f c) :=
    fun c hc ↦ by simp only [f, hc, ↓reduceDIte]; exact (hf_sol c hc).1
  refine ⟨f₀, η, hf₀_cd, hf₀_csupp, hf₀_nn, hf₀_pos, hη_pos, le_rfl, hf₀_small, f, hf_is,
    fun c hc ↦ ?_⟩
  have hfc := hf_is c hc
  have hfinf := hf_is ⊤ le_top
  refine ⟨fun t ht ↦ ((prop_nrLimit_vlasov hs hK hf₀_small le_rfl hc hfc hfinf).2.2.2.1 t ht).2,
    (nrLimit_scatteringStates hs hK hf₀_small le_rfl hc hfc hfinf).2.2.2.2.2.2⟩

end MainNonRelativisticLimit

end Papers.arxiv_2509_08072
