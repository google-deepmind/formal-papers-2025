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

public import PaperLib.Analysis.KineticTransport.RelativisticDispersion
public import Papers.arxiv_2509_08072.GlobalExistence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Non-Relativistic Wave-Operator Difference and Interpolation Estimates (`arXiv:2509.08072v1`)

Uniform-in-$c$ ($1 \le c \le \infty$) $O(c^{-2})$ wave-operator comparison estimates for the
short-range relativistic Vlasov equation ($1 < \alpha < 2$): primitive wave-operator difference
estimate (Lemma 5.2), interpolated wave-operator regularity, bijectivity, Jacobian determinant
lower bound, and weighted change-of-variables estimates (Lemma 5.4).

## Main declarations

- `nrWaveOpDiff`, `forceFieldSupDiff`, `interpNRWaveOp`, `interpLimitingNRWaveOp`: difference
  norms and interpolated wave operators.
- `primWaveOpConst`, `norm_finiteWaveOp_sub_top_le_primitive`: primitive wave-operator difference
  estimate (Lemma 5.2).
- `contDiff_interpNRWaveOp`, `bijective_interpNRWaveOp`, `contDiff_interpLimitingNRWaveOp`,
  `bijective_interpLimitingNRWaveOp`, `integral_jb_cube_comp_interpNRWaveOp_le`,
  `integral_jb_cube_comp_interpLimitingNRWaveOp_le`: interpolated wave-operator estimates
  (Lemma 5.4).
- `integral_abs_comp_sub_comp_le`, `integral_jb_cube_fderiv_comp_le`: $L^1$ difference and
  weighted gradient change-of-variables estimates.

## Source correspondence

Specification file `relativistic_Vlasov_equation.tex`:
- Section 5 (Lemmas 5.2 and 5.4, and `(5.4)`--`(5.5)`).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_08072

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace NNReal RealInnerProductSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Difference Norms and Interpolated Wave Operators -/

section Definitions

section RawDefs
variable (c : WithTop ℝ) (E_c E_inf : ℝ → E3 → E3)

/-- Weighted uniform difference between the relativistic and non-relativistic finite-time wave
operators: $\sup_{(x, p) \in \mathbb{R}^6} \langle p \rangle^{-3}
\|\mathcal{W}_c(t)(x, p) - \mathcal{W}_\infty(t)(x, p)\|$. -/
@[expose, nolint defsWithUnderscore] def nrWaveOpDiff (t : ℝ) : ℝ :=
  ⨆ w : E3 × E3, TauCeti.PDE.japaneseBracket w.2 ^ (-3 : ℝ) *
    ‖finiteWaveOp c E_c t w - finiteWaveOp ⊤ E_inf t w‖

lemma nrWaveOpDiff_def : nrWaveOpDiff c E_c E_inf = fun t ↦
    ⨆ w : E3 × E3, TauCeti.PDE.japaneseBracket w.2 ^ (-3 : ℝ) *
      ‖finiteWaveOp c E_c t w - finiteWaveOp ⊤ E_inf t w‖ := rfl

@[simp, grind =] lemma nrWaveOpDiff_apply (t : ℝ) :
    nrWaveOpDiff c E_c E_inf t =
      ⨆ w : E3 × E3, TauCeti.PDE.japaneseBracket w.2 ^ (-3 : ℝ) *
        ‖finiteWaveOp c E_c t w - finiteWaveOp ⊤ E_inf t w‖ := rfl

/-- Spatial supremum norm of the force-field difference
$\|E_c(\tau) - E_\infty(\tau)\|_{L^\infty_x} = \sup_{x \in \mathbb{R}^3}
\|E_c(\tau, x) - E_\infty(\tau, x)\|$. -/
@[expose, nolint defsWithUnderscore]
def forceFieldSupDiff (τ : ℝ) : ℝ := ⨆ x : E3, ‖E_c τ x - E_inf τ x‖

lemma forceFieldSupDiff_def : forceFieldSupDiff E_c E_inf = fun τ ↦
    ⨆ x : E3, ‖E_c τ x - E_inf τ x‖ := rfl

@[simp, grind =] lemma forceFieldSupDiff_apply (τ : ℝ) :
    forceFieldSupDiff E_c E_inf τ = ⨆ x : E3, ‖E_c τ x - E_inf τ x‖ := rfl

/-- Finite-time interpolated wave operator
$\widetilde{\mathcal{W}}^\theta(t)(z) = \theta \mathcal{W}_c(t)(z) +
(1 - \theta) \mathcal{W}_\infty(t)(z)$. -/
@[expose, nolint defsWithUnderscore] def interpNRWaveOp (t θ : ℝ) (z : E3 × E3) : E3 × E3 :=
  θ • finiteWaveOp c E_c t z + (1 - θ) • finiteWaveOp ⊤ E_inf t z

lemma interpNRWaveOp_def (t θ : ℝ) : interpNRWaveOp c E_c E_inf t θ = fun z ↦
    θ • finiteWaveOp c E_c t z + (1 - θ) • finiteWaveOp ⊤ E_inf t z := rfl

@[simp, grind =] lemma interpNRWaveOp_apply (t θ : ℝ) (z : E3 × E3) :
    interpNRWaveOp c E_c E_inf t θ z =
      θ • finiteWaveOp c E_c t z + (1 - θ) • finiteWaveOp ⊤ E_inf t z := rfl

/-- Limiting interpolated wave operator
$\overline{\mathcal{W}}^\theta(z) = \theta \mathcal{W}_c^+(z) +
(1 - \theta) \mathcal{W}_\infty^+(z)$. -/
@[expose, nolint defsWithUnderscore] def interpLimitingNRWaveOp (θ : ℝ) (z : E3 × E3) : E3 × E3 :=
  θ • limitingWaveOp c E_c z + (1 - θ) • limitingWaveOp ⊤ E_inf z

lemma interpLimitingNRWaveOp_def (θ : ℝ) : interpLimitingNRWaveOp c E_c E_inf θ = fun z ↦
    θ • limitingWaveOp c E_c z + (1 - θ) • limitingWaveOp ⊤ E_inf z := rfl

@[simp, grind =] lemma interpLimitingNRWaveOp_apply (θ : ℝ) (z : E3 × E3) :
    interpLimitingNRWaveOp c E_c E_inf θ z =
      θ • limitingWaveOp c E_c z + (1 - θ) • limitingWaveOp ⊤ E_inf z := rfl
end RawDefs

/-- Nonnegativity of `nrWaveOpDiff c E_c E_inf t`. -/
lemma nrWaveOpDiff_nonneg (c : WithTop ℝ) (E_c E_inf : ℝ → E3 → E3) (t : ℝ) :
    0 ≤ nrWaveOpDiff c E_c E_inf t :=
  Real.iSup_nonneg fun w ↦ mul_nonneg (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_pos w.2).le _)
    (norm_nonneg _)

/-- Vanishing of `nrWaveOpDiff c E_c E_inf 0`. -/
@[grind =] lemma nrWaveOpDiff_zero (c : WithTop ℝ) (E_c E_inf : ℝ → E3 → E3) :
    nrWaveOpDiff c E_c E_inf 0 = 0 := by simp [nrWaveOpDiff_apply]

private lemma nrWaveOpDiff_term_le {c : WithTop ℝ} {α η₀ : ℝ} (hα : 1 < α)
    {E_c E_inf : ℝ → E3 → E3} (hEc : IsDecayingForceField α η₀ E_c)
    (hEinf : IsDecayingForceField α η₀ E_inf) {t : ℝ} (ht : 0 ≤ t) (w : E3 × E3) :
    TauCeti.PDE.japaneseBracket w.2 ^ (-3 : ℝ) *
      ‖finiteWaveOp c E_c t w - finiteWaveOp ⊤ E_inf t w‖ ≤ 2 * η₀ * (4 / (α - 1) + 1 / α) := by
  have hjb : TauCeti.PDE.japaneseBracket w.2 ^ (-3 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (TauCeti.PDE.one_le_japaneseBracket w.2) (by norm_num)
  refine (mul_le_of_le_one_left (norm_nonneg _) hjb).trans ?_
  rw [← sub_sub_sub_cancel_right (finiteWaveOp c E_c t w) (finiteWaveOp ⊤ E_inf t w) w]
  exact (norm_sub_le _ _).trans ((add_le_add (norm_finiteWaveOp_sub_le hα hEc c ht w)
    (norm_finiteWaveOp_sub_le hα hEinf ⊤ ht w)).trans_eq (by ring))

/-- Uniform upper bound of the range defining `nrWaveOpDiff c E_c E_inf t`. -/
lemma bddAbove_nrWaveOpDiff {c : WithTop ℝ} {α η₀ : ℝ} (hα : 1 < α)
    {E_c E_inf : ℝ → E3 → E3} (hEc : IsDecayingForceField α η₀ E_c)
    (hEinf : IsDecayingForceField α η₀ E_inf) {t : ℝ} (ht : 0 ≤ t) :
    BddAbove (Set.range fun w : E3 × E3 ↦ TauCeti.PDE.japaneseBracket w.2 ^ (-3 : ℝ) *
      ‖finiteWaveOp c E_c t w - finiteWaveOp ⊤ E_inf t w‖) :=
  ⟨2 * η₀ * (4 / (α - 1) + 1 / α),
    by rintro _ ⟨w, rfl⟩; exact nrWaveOpDiff_term_le hα hEc hEinf ht w⟩

/-- Global uniform bound `nrWaveOpDiff c E_c E_inf t ≤ 2 * η₀ * (4 / (α - 1) + 1 / α)`. -/
lemma nrWaveOpDiff_le {c : WithTop ℝ} {α η₀ : ℝ} (hα : 1 < α)
    {E_c E_inf : ℝ → E3 → E3} (hEc : IsDecayingForceField α η₀ E_c)
    (hEinf : IsDecayingForceField α η₀ E_inf) {t : ℝ} (ht : 0 ≤ t) :
    nrWaveOpDiff c E_c E_inf t ≤ 2 * η₀ * (4 / (α - 1) + 1 / α) :=
  ciSup_le fun w ↦ nrWaveOpDiff_term_le hα hEc hEinf ht w

/-- Pointwise recovery of `‖finiteWaveOp c E_c t w - finiteWaveOp ⊤ E_inf t w‖` from
`nrWaveOpDiff c E_c E_inf t`. -/
lemma norm_finiteWaveOp_sub_top_le_nrWaveOpDiff {c : WithTop ℝ} {α η₀ : ℝ} (hα : 1 < α)
    {E_c E_inf : ℝ → E3 → E3} (hEc : IsDecayingForceField α η₀ E_c)
    (hEinf : IsDecayingForceField α η₀ E_inf) {t : ℝ} (ht : 0 ≤ t) (w : E3 × E3) :
    ‖finiteWaveOp c E_c t w - finiteWaveOp ⊤ E_inf t w‖ ≤
      TauCeti.PDE.japaneseBracket w.2 ^ 3 * nrWaveOpDiff c E_c E_inf t := by
  have hjb := TauCeti.PDE.japaneseBracket_pos w.2
  have hsup := le_ciSup (bddAbove_nrWaveOpDiff (c := c) hα hEc hEinf ht) w
  have hcancel : TauCeti.PDE.japaneseBracket w.2 ^ 3 *
      TauCeti.PDE.japaneseBracket w.2 ^ (-3 : ℝ) = 1 := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_add hjb]; simp
  calc ‖finiteWaveOp c E_c t w - finiteWaveOp ⊤ E_inf t w‖
      = TauCeti.PDE.japaneseBracket w.2 ^ 3 * (TauCeti.PDE.japaneseBracket w.2 ^ (-3 : ℝ) *
          ‖finiteWaveOp c E_c t w - finiteWaveOp ⊤ E_inf t w‖) := by
        rw [← mul_assoc, hcancel, one_mul]
    _ ≤ TauCeti.PDE.japaneseBracket w.2 ^ 3 * nrWaveOpDiff c E_c E_inf t :=
        mul_le_mul_of_nonneg_left hsup (pow_nonneg hjb.le 3)

private lemma norm_sub_force_le {α η₀ : ℝ} {E_c E_inf : ℝ → E3 → E3}
    (hEc : IsDecayingForceField α η₀ E_c) (hEinf : IsDecayingForceField α η₀ E_inf)
    {τ : ℝ} (hτ : 0 ≤ τ) (x : E3) :
    ‖E_c τ x - E_inf τ x‖ ≤ 2 * η₀ * (1 + τ) ^ (-(α + 1)) :=
  (norm_sub_le _ _).trans ((add_le_add (hEc.norm_le hτ x) (hEinf.norm_le hτ x)).trans_eq (by ring))

/-- Nonnegativity of `forceFieldSupDiff E_c E_inf τ`. -/
lemma forceFieldSupDiff_nonneg (E_c E_inf : ℝ → E3 → E3) (τ : ℝ) :
    0 ≤ forceFieldSupDiff E_c E_inf τ := Real.iSup_nonneg fun _ ↦ norm_nonneg _

/-- Upper bound of the spatial range defining `forceFieldSupDiff E_c E_inf τ`. -/
lemma bddAbove_forceFieldSupDiff {α η₀ : ℝ} {E_c E_inf : ℝ → E3 → E3}
    (hEc : IsDecayingForceField α η₀ E_c) (hEinf : IsDecayingForceField α η₀ E_inf)
    {τ : ℝ} (hτ : 0 ≤ τ) : BddAbove (Set.range fun x : E3 ↦ ‖E_c τ x - E_inf τ x‖) :=
  ⟨2 * η₀ * (1 + τ) ^ (-(α + 1)), by rintro _ ⟨x, rfl⟩; exact norm_sub_force_le hEc hEinf hτ x⟩

/-- Pointwise bound `‖E_c τ x - E_inf τ x‖ ≤ forceFieldSupDiff E_c E_inf τ`. -/
lemma norm_sub_le_forceFieldSupDiff {α η₀ : ℝ} {E_c E_inf : ℝ → E3 → E3}
    (hEc : IsDecayingForceField α η₀ E_c) (hEinf : IsDecayingForceField α η₀ E_inf)
    {τ : ℝ} (hτ : 0 ≤ τ) (x : E3) : ‖E_c τ x - E_inf τ x‖ ≤ forceFieldSupDiff E_c E_inf τ :=
  le_ciSup (bddAbove_forceFieldSupDiff hEc hEinf hτ) x

/-- Decay upper bound `forceFieldSupDiff E_c E_inf τ ≤ 2 * η₀ * (1 + τ) ^ (-(α + 1))`. -/
lemma forceFieldSupDiff_le {α η₀ : ℝ} {E_c E_inf : ℝ → E3 → E3}
    (hEc : IsDecayingForceField α η₀ E_c) (hEinf : IsDecayingForceField α η₀ E_inf)
    {τ : ℝ} (hτ : 0 ≤ τ) : forceFieldSupDiff E_c E_inf τ ≤ 2 * η₀ * (1 + τ) ^ (-(α + 1)) :=
  ciSup_le (norm_sub_force_le hEc hEinf hτ)

/-- Interval integrability of `τ ↦ (1 + τ) * forceFieldSupDiff E_c E_inf τ` on `[0, t]`. -/
lemma intervalIntegrable_mul_forceFieldSupDiff {α η₀ : ℝ} {E_c E_inf : ℝ → E3 → E3}
    (hEc : IsDecayingForceField α η₀ E_c) (hEinf : IsDecayingForceField α η₀ E_inf)
    {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun τ : ℝ ↦ (1 + τ) * forceFieldSupDiff E_c E_inf τ) volume 0 t := by
  let f_enn : ℝ → ENNReal := fun τ ↦ ⨆ x : E3, ‖E_c τ x - E_inf τ x‖ₑ
  have hlsc : LowerSemicontinuous f_enn := lowerSemicontinuous_iSup fun x ↦
    ((hEc.continuous.comp (continuous_id.prodMk continuous_const)).sub
      (hEinf.continuous.comp (continuous_id.prodMk continuous_const))).eNorm.lowerSemicontinuous
  have heq_on : ∀ τ ∈ Set.Ioc (0 : ℝ) t,
      (1 + τ) * (f_enn τ).toReal = (1 + τ) * forceFieldSupDiff E_c E_inf τ := fun τ hτ ↦ by
    congr 1
    have hne : f_enn τ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top <| iSup_le fun x ↦ by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (norm_sub_force_le hEc hEinf hτ.1.le x)
    refine le_antisymm (ENNReal.toReal_le_of_le_ofReal (forceFieldSupDiff_nonneg E_c E_inf τ)
      (iSup_le fun x ↦ by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (norm_sub_le_forceFieldSupDiff hEc hEinf hτ.1.le x)))
      (ciSup_le fun x ↦ by
        have hx := ENNReal.toReal_mono hne (le_iSup (fun y : E3 ↦ ‖E_c τ y - E_inf τ y‖ₑ) x)
        rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at hx)
  have hdom : IntervalIntegrable
      (fun τ : ℝ ↦ 2 * η₀ * (1 + τ) * (1 + τ) ^ (-(α + 1))) volume 0 t :=
    (((continuousOn_const.mul (continuousOn_const.add continuousOn_id)).mul
      ((continuousOn_const.add continuousOn_id).rpow_const fun τ hτ ↦
        Or.inl (by dsimp; linarith [hτ.1]))).intervalIntegrable_of_Icc ht)
  refine hdom.mono_fun' ?_ ?_
  · rw [Set.uIoc_of_le ht]
    exact (((continuous_const.add continuous_id).measurable.mul
      hlsc.measurable.ennreal_toReal).aestronglyMeasurable.restrict).congr
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ; exact heq_on τ hτ)
  · refine ae_restrict_of_forall_mem measurableSet_uIoc fun τ hτ ↦ ?_
    rw [uIoc_of_le ht] at hτ; dsimp only
    rw [Real.norm_of_nonneg (mul_nonneg (by linarith [hτ.1])
      (forceFieldSupDiff_nonneg E_c E_inf τ))]
    exact (mul_le_mul_of_nonneg_left (forceFieldSupDiff_le hEc hEinf hτ.1.le)
      (by linarith [hτ.1])).trans_eq (by ring)

end Definitions

/-! ### 2. Primitive Wave-Operator Difference Estimate (`Lemma 5.2`) -/

section PrimitiveWaveOpDiff

/-- Explicit Grönwall constant $C_{\mathrm{prim}}(\alpha, \eta_0) =
\exp\bigl(\frac{\max(\eta_0, 0)}{\alpha - 1}\bigr) \max\bigl(1, \frac{16}{\alpha - 1}\bigr)$
governing primitive wave-operator comparison. -/
@[expose, nolint defsWithUnderscore] def primWaveOpConst (α η₀ : ℝ) : ℝ :=
  Real.exp (max η₀ 0 / (α - 1)) * max 1 (16 / (α - 1))

lemma primWaveOpConst_def : primWaveOpConst = fun α η₀ ↦
    Real.exp (max η₀ 0 / (α - 1)) * max 1 (16 / (α - 1)) := rfl

@[simp, grind =] lemma primWaveOpConst_apply (α η₀ : ℝ) :
    primWaveOpConst α η₀ = Real.exp (max η₀ 0 / (α - 1)) * max 1 (16 / (α - 1)) := rfl

/-- Strict positivity `0 < primWaveOpConst α η₀`. -/
lemma primWaveOpConst_pos (α η₀ : ℝ) : 0 < primWaveOpConst α η₀ :=
  mul_pos (Real.exp_pos _) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

/-- Monotonicity of `primWaveOpConst α η₀` in the amplitude `η₀` for `1 < α`. -/
lemma primWaveOpConst_mono {α η₀ η₁ : ℝ} (hα : 1 < α) (hη : η₀ ≤ η₁) :
    primWaveOpConst α η₀ ≤ primWaveOpConst α η₁ :=
  mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (max_le_max hη le_rfl) (sub_pos.mpr hα).le))
    (le_trans zero_le_one (le_max_left _ _))

private lemma hasDerivAt_neg_rpow_div {β τ : ℝ} (hβ : 1 < β) (hτ : 0 ≤ τ) :
    HasDerivAt (fun r : ℝ ↦ -((1 + r) ^ (-(β - 1)) / (β - 1))) ((1 + τ) ^ (-β)) τ := by
  have hβ1 : 0 < β - 1 := sub_pos.mpr hβ
  have hd := (Real.hasDerivAt_rpow_const (p := -(β - 1))
    (Or.inl (by linarith : (0 : ℝ) < 1 + τ).ne')).comp τ ((hasDerivAt_id τ).const_add 1)
  refine ((hd.div_const (β - 1)).neg).congr_deriv ?_
  simp only [mul_one, show -(β - 1) - 1 = -β by ring]; field_simp [hβ1.ne']

/-- Uniform tail bound $\int_a^b (1 + \tau)^{-\beta}\,d\tau \le
(1 + a)^{-(\beta - 1)} / (\beta - 1)$ for $\beta > 1$ and $0 \le a \le b$. -/
lemma intervalIntegral_one_add_rpow_neg_le {β a b : ℝ} (hβ : 1 < β) (ha : 0 ≤ a)
    (hab : a ≤ b) : ∫ τ in a..b, (1 + τ) ^ (-β) ≤ (1 + a) ^ (-(β - 1)) / (β - 1) := by
  have hβ1 : 0 < β - 1 := sub_pos.mpr hβ
  have hcont : ContinuousOn (fun τ : ℝ ↦ (1 + τ) ^ (-β)) (Set.Icc a b) :=
    (continuousOn_const.add continuousOn_id).rpow_const fun τ hτ ↦
      Or.inl (by dsimp; linarith [hτ.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ hτ ↦ hasDerivAt_neg_rpow_div hβ (ha.trans (uIcc_of_le hab ▸ hτ).1))
    (hcont.intervalIntegrable_of_Icc hab)]
  linarith [div_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ 1 + b) (-(β - 1))) hβ1.le]

private lemma norm_charX_sub_top_le {c : WithTop ℝ} {α η₀ : ℝ}
    (hα : 1 < α) (hη : η₀ ≤ α) {E_c E_inf : ℝ → E3 → E3}
    (hEc : IsDecayingForceField α η₀ E_c) {τ : ℝ} (hτ : 0 ≤ τ) (z : E3 × E3) :
    ‖charX c E_c τ 0 z.1 z.2 - charX ⊤ E_inf τ 0 z.1 z.2‖ ≤
      (1 + τ) * ‖finiteWaveOp c E_c τ z - finiteWaveOp ⊤ E_inf τ z‖ +
        8 * τ * TauCeti.PDE.japaneseBracket z.2 ^ 3 * KineticTransport.invSpeedSq c := by
  have hα0 : 0 < α := by linarith
  have hP_jb : TauCeti.PDE.japaneseBracket (finiteWaveOp c E_c τ z).2 ≤
      2 * TauCeti.PDE.japaneseBracket z.2 := by
    simpa [finiteWaveOp_apply, freeFlowInv_apply] using
      (japaneseBracket_charP_le hα hEc c hτ le_rfl z.1 z.2).trans
        (mul_le_mul_of_nonneg_right (by linarith [(div_le_one hα0).mpr hη])
          (TauCeti.PDE.japaneseBracket_nonneg z.2))
  have hv_sub : ‖KineticTransport.relativisticVelocity c (finiteWaveOp c E_c τ z).2 -
      (finiteWaveOp c E_c τ z).2‖ ≤
      8 * TauCeti.PDE.japaneseBracket z.2 ^ 3 * KineticTransport.invSpeedSq c := by
    have h3 : ‖(finiteWaveOp c E_c τ z).2‖ ^ 3 ≤ (2 * TauCeti.PDE.japaneseBracket z.2) ^ 3 :=
      pow_le_pow_left₀ (norm_nonneg _) ((TauCeti.PDE.norm_le_japaneseBracket _).trans hP_jb) 3
    exact ((KineticTransport.norm_relativisticVelocity_sub_le c _).trans
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (norm_nonneg _))).trans
        ((mul_le_mul_of_nonneg_right h3 (KineticTransport.invSpeedSq_nonneg c)).trans_eq' (by ring))
        |>.trans_eq (by ring)
  rw [show charX c E_c τ 0 z.1 z.2 - charX ⊤ E_inf τ 0 z.1 z.2 =
      ((finiteWaveOp c E_c τ z).1 - (finiteWaveOp ⊤ E_inf τ z).1) +
        τ • (KineticTransport.relativisticVelocity c (finiteWaveOp c E_c τ z).2 -
          (finiteWaveOp c E_c τ z).2) +
        τ • ((finiteWaveOp c E_c τ z).2 - (finiteWaveOp ⊤ E_inf τ z).2) by
      simp [finiteWaveOp_apply, freeFlowInv_apply]; module]
  have h1 : ‖(finiteWaveOp c E_c τ z).1 - (finiteWaveOp ⊤ E_inf τ z).1‖ ≤
      ‖finiteWaveOp c E_c τ z - finiteWaveOp ⊤ E_inf τ z‖ := by
    rw [← Prod.fst_sub]; exact norm_fst_le _
  have h2 : ‖τ • ((finiteWaveOp c E_c τ z).2 - (finiteWaveOp ⊤ E_inf τ z).2)‖ ≤
      τ * ‖finiteWaveOp c E_c τ z - finiteWaveOp ⊤ E_inf τ z‖ := by
    rw [norm_smul, Real.norm_of_nonneg hτ, ← Prod.snd_sub]
    exact mul_le_mul_of_nonneg_left (norm_snd_le _) hτ
  have h3 : ‖τ • (KineticTransport.relativisticVelocity c (finiteWaveOp c E_c τ z).2 -
      (finiteWaveOp c E_c τ z).2)‖ ≤
      8 * τ * TauCeti.PDE.japaneseBracket z.2 ^ 3 * KineticTransport.invSpeedSq c := by
    rw [norm_smul, Real.norm_of_nonneg hτ]
    exact (mul_le_mul_of_nonneg_left hv_sub hτ).trans_eq (by ring)
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)

/-- Primitive wave-operator difference bound: uniformly for all $t \ge 0$ and
$c \in \mathbb{R} \cup \{\infty\}$,
$$\sup_{(x, p)} \langle p \rangle^{-3} \|\mathcal{W}_c(t)(x, p) - \mathcal{W}_\infty(t)(x, p)\|
\le C_{\mathrm{prim}}(\alpha, \eta_0) \Bigl(\eta_0 c^{-2} + \int_0^t (1 + \tau)
\|E_c(\tau) - E_\infty(\tau)\|_{L^\infty_x}\,d\tau\Bigr).$$ -/
theorem norm_finiteWaveOp_sub_top_le_primitive (c : WithTop ℝ)
    {α η₀ : ℝ} (hα : 1 < α) (hη : η₀ ≤ α) {E_c E_inf : ℝ → E3 → E3}
    (hEc : IsDecayingForceField α η₀ E_c) (hEinf : IsDecayingForceField α η₀ E_inf)
    {t : ℝ} (ht : 0 ≤ t) :
    nrWaveOpDiff c E_c E_inf t ≤
      primWaveOpConst α η₀ *
        (η₀ * KineticTransport.invSpeedSq c +
          ∫ τ in (0 : ℝ)..t, (1 + τ) * forceFieldSupDiff E_c E_inf τ) := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hη_nn : 0 ≤ η₀ := hEc.nonneg
  have hc_nn : 0 ≤ KineticTransport.invSpeedSq c := KineticTransport.invSpeedSq_nonneg c
  have hEc_cb := hEc.isCompactBoundedForceField; have hEinf_cb := hEinf.isCompactBoundedForceField
  have hint_sup := intervalIntegrable_mul_forceFieldSupDiff hEc hEinf ht
  set R_t := ∫ τ in (0 : ℝ)..t, (1 + τ) * forceFieldSupDiff E_c E_inf τ
  have hRt_nn : 0 ≤ R_t := intervalIntegral.integral_nonneg ht fun τ hτ ↦
    mul_nonneg (by linarith [hτ.1]) (forceFieldSupDiff_nonneg E_c E_inf τ)
  rw [nrWaveOpDiff_apply]; refine ciSup_le fun z ↦ ?_
  set jz := TauCeti.PDE.japaneseBracket z.2
  have hjz1 : 1 ≤ jz := TauCeti.PDE.one_le_japaneseBracket z.2
  have hjz_pos : 0 < jz := TauCeti.PDE.japaneseBracket_pos z.2
  have hXc_c : Continuous (fun τ ↦ charX c E_c τ 0 z.1 z.2) :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_charX hEc_cb c τ 0 z.1 z.2).continuousAt
  have hPc_c : Continuous (fun τ ↦ charP c E_c τ 0 z.1 z.2) :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_charP hEc_cb c τ 0 z.1 z.2).continuousAt
  have hXinf_c : Continuous (fun τ ↦ charX ⊤ E_inf τ 0 z.1 z.2) :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_charX hEinf_cb ⊤ τ 0 z.1 z.2).continuousAt
  let g₁ : ℝ → E3 := fun τ ↦ τ • KineticTransport.relativisticJacobian c
    (charP c E_c τ 0 z.1 z.2) (E_c τ (charX c E_c τ 0 z.1 z.2))
  let g₁' : ℝ → E3 := fun τ ↦ τ • E_inf τ (charX ⊤ E_inf τ 0 z.1 z.2)
  let g₂ : ℝ → E3 := fun τ ↦ E_c τ (charX c E_c τ 0 z.1 z.2)
  let g₂' : ℝ → E3 := fun τ ↦ E_inf τ (charX ⊤ E_inf τ 0 z.1 z.2)
  have hg₂_c : Continuous g₂ := hEc.continuous.comp (continuous_id.prodMk hXc_c)
  have hg₂'_c : Continuous g₂' := hEinf.continuous.comp (continuous_id.prodMk hXinf_c)
  have hg₁_c : Continuous g₁ := continuous_id.smul
    (((KineticTransport.contDiff_relativisticJacobian c).continuous.comp hPc_c).clm_apply hg₂_c)
  have hg₁'_c : Continuous g₁' := continuous_id.smul hg₂'_c
  let m : ℝ → ℝ := fun τ ↦ max ‖g₁ τ - g₁' τ‖ ‖g₂ τ - g₂' τ‖
  have hm_c : Continuous m := (hg₁_c.sub hg₁'_c).norm.max (hg₂_c.sub hg₂'_c).norm
  let u : ℝ → ℝ := fun s ↦ jz ^ (-3 : ℝ) * ∫ τ in (0 : ℝ)..s, m τ
  have hu_c : Continuous u := continuous_const.mul
    (intervalIntegral.continuous_primitive (fun a b ↦ hm_c.intervalIntegrable a b) 0)
  have hW_le_u : ∀ {s : ℝ}, 0 ≤ s →
      jz ^ (-3 : ℝ) * ‖finiteWaveOp c E_c s z - finiteWaveOp ⊤ E_inf s z‖ ≤ u s := fun {s} hs ↦ by
    have hfst : ‖(finiteWaveOp c E_c s z).1 - (finiteWaveOp ⊤ E_inf s z).1‖ ≤
        ∫ τ in (0 : ℝ)..s, m τ := by
      rw [finiteWaveOp_fst_eq hEc_cb c hs z, finiteWaveOp_fst_eq hEinf_cb ⊤ hs z]
      simp only [KineticTransport.relativisticJacobian_top, ContinuousLinearMap.id_apply]
      rw [sub_sub_sub_cancel_left, ← norm_neg, neg_sub,
        ← intervalIntegral.integral_sub (hg₁_c.intervalIntegrable 0 s)
          (hg₁'_c.intervalIntegrable 0 s)]
      exact (intervalIntegral.norm_integral_le_integral_norm hs).trans
        (intervalIntegral.integral_mono_on hs ((hg₁_c.sub hg₁'_c).norm.intervalIntegrable 0 s)
          (hm_c.intervalIntegrable 0 s) fun τ _ ↦ le_max_left _ _)
    have hsnd : ‖(finiteWaveOp c E_c s z).2 - (finiteWaveOp ⊤ E_inf s z).2‖ ≤
        ∫ τ in (0 : ℝ)..s, m τ := by
      rw [finiteWaveOp_snd_eq hEc_cb c hs z, finiteWaveOp_snd_eq hEinf_cb ⊤ hs z,
        add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (hg₂_c.intervalIntegrable 0 s)
          (hg₂'_c.intervalIntegrable 0 s)]
      exact (intervalIntegral.norm_integral_le_integral_norm hs).trans
        (intervalIntegral.integral_mono_on hs ((hg₂_c.sub hg₂'_c).norm.intervalIntegrable 0 s)
          (hm_c.intervalIntegrable 0 s) fun τ _ ↦ le_max_right _ _)
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
    exact mul_le_mul_of_nonneg_left (max_le hfst hsnd) (Real.rpow_nonneg hjz_pos.le _)
  have hjz_cancel : jz ^ (-3 : ℝ) * jz ^ 3 = 1 := by
    rw [← Real.rpow_natCast jz 3, ← Real.rpow_add hjz_pos]; simp
  have hm_bound : ∀ {τ : ℝ}, 0 ≤ τ → jz ^ (-3 : ℝ) * m τ ≤
      16 * η₀ * KineticTransport.invSpeedSq c * (1 + τ) ^ (-α) +
        (1 + τ) * forceFieldSupDiff E_c E_inf τ + η₀ * (1 + τ) ^ (-α) * u τ := fun {τ} hτ ↦ by
    have h1τ : 0 < 1 + τ := by linarith
    have hP_jb : TauCeti.PDE.japaneseBracket (charP c E_c τ 0 z.1 z.2) ≤ 2 * jz :=
      (japaneseBracket_charP_le hα hEc c hτ le_rfl z.1 z.2).trans
        (mul_le_mul_of_nonneg_right (by linarith [(div_le_one hα0).mpr hη]) hjz_pos.le)
    have hP_sq : ‖charP c E_c τ 0 z.1 z.2‖ ^ 2 ≤ 4 * jz ^ 3 :=
      (pow_le_pow_left₀ (norm_nonneg _) ((TauCeti.PDE.norm_le_japaneseBracket _).trans hP_jb)
        2).trans ((by ring : (2 * jz) ^ 2 = 4 * jz ^ 2).le.trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hjz1 (by norm_num : 2 ≤ 3)) (by norm_num)))
    have hA_sub : ‖KineticTransport.relativisticJacobian c (charP c E_c τ 0 z.1 z.2) -
        ContinuousLinearMap.id ℝ E3‖ ≤ 8 * jz ^ 3 * KineticTransport.invSpeedSq c :=
      (KineticTransport.norm_relativisticJacobian_sub_id_le c _).trans
        ((mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
          (mul_le_mul_of_nonneg_left hP_sq hc_nn)) zero_le_two).trans_eq (by ring))
    have hlip : ‖E_inf τ (charX c E_c τ 0 z.1 z.2) - E_inf τ (charX ⊤ E_inf τ 0 z.1 z.2)‖ ≤
        η₀ * (1 + τ) ^ (-(α + 2)) * ‖charX c E_c τ 0 z.1 z.2 - charX ⊤ E_inf τ 0 z.1 z.2‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun y _ ↦ (hEinf.contDiff τ).differentiable one_ne_zero y)
        (fun y _ ↦ hEinf.norm_fderiv_le hτ y) (mem_univ _) (mem_univ _)
    have hE_diff : ‖g₂ τ - g₂' τ‖ ≤ forceFieldSupDiff E_c E_inf τ + η₀ * (1 + τ) ^ (-(α + 2)) *
        ((1 + τ) * ‖finiteWaveOp c E_c τ z - finiteWaveOp ⊤ E_inf τ z‖ +
          8 * τ * jz ^ 3 * KineticTransport.invSpeedSq c) :=
      (norm_sub_le_norm_sub_add_norm_sub _ (E_inf τ (charX c E_c τ 0 z.1 z.2)) _).trans
        (add_le_add (norm_sub_le_forceFieldSupDiff hEc hEinf hτ _)
          (hlip.trans (mul_le_mul_of_nonneg_left
            (norm_charX_sub_top_le (c := c) (E_inf := E_inf) hα hη hEc hτ z) (by positivity))))
    have hpow_mul1 : (1 + τ) * (1 + τ) ^ (-(α + 1)) = (1 + τ) ^ (-α) := by
      conv_lhs => lhs; rw [← Real.rpow_one (1 + τ)]
      rw [← Real.rpow_add h1τ]; ring_nf
    have hpow3 : (1 + τ) ^ 2 * (1 + τ) ^ (-(α + 2)) = (1 + τ) ^ (-α) := by
      rw [← Real.rpow_natCast (1 + τ) 2, ← Real.rpow_add h1τ]; ring_nf
    have hpow4 : (1 + τ) * τ * (1 + τ) ^ (-(α + 2)) ≤ (1 + τ) ^ (-α) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith : τ ≤ 1 + τ) h1τ.le)
        (Real.rpow_nonneg h1τ.le _)).trans_eq (by rw [← sq]; exact hpow3)
    have hinv_le1 : jz ^ (-3 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hjz1 (by norm_num)
    have hW_u := hW_le_u hτ
    have hf2_mul : (1 + τ) * (jz ^ (-3 : ℝ) * ‖g₂ τ - g₂' τ‖) ≤
        8 * η₀ * KineticTransport.invSpeedSq c * (1 + τ) ^ (-α) +
          (1 + τ) * forceFieldSupDiff E_c E_inf τ + η₀ * (1 + τ) ^ (-α) * u τ := by
      calc (1 + τ) * (jz ^ (-3 : ℝ) * ‖g₂ τ - g₂' τ‖)
          ≤ jz ^ (-3 : ℝ) * ((1 + τ) * forceFieldSupDiff E_c E_inf τ) +
              η₀ * ((1 + τ) ^ 2 * (1 + τ) ^ (-(α + 2))) *
                (jz ^ (-3 : ℝ) * ‖finiteWaveOp c E_c τ z - finiteWaveOp ⊤ E_inf τ z‖) +
              8 * η₀ * KineticTransport.invSpeedSq c *
                ((1 + τ) * τ * (1 + τ) ^ (-(α + 2))) * (jz ^ (-3 : ℝ) * jz ^ 3) :=
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE_diff
              (Real.rpow_nonneg hjz_pos.le (-3 : ℝ))) h1τ.le).trans_eq (by ring)
        _ ≤ 1 * ((1 + τ) * forceFieldSupDiff E_c E_inf τ) + η₀ * (1 + τ) ^ (-α) * u τ +
              8 * η₀ * KineticTransport.invSpeedSq c * (1 + τ) ^ (-α) * 1 := by
            have := mul_nonneg h1τ.le (forceFieldSupDiff_nonneg E_c E_inf τ)
            rw [hpow3, hjz_cancel]; gcongr
        _ = _ := by ring
    have hf2_b : jz ^ (-3 : ℝ) * ‖g₂ τ - g₂' τ‖ ≤
        16 * η₀ * KineticTransport.invSpeedSq c * (1 + τ) ^ (-α) +
          (1 + τ) * forceFieldSupDiff E_c E_inf τ + η₀ * (1 + τ) ^ (-α) * u τ := by
      have h8nn : 0 ≤ 8 * η₀ * KineticTransport.invSpeedSq c * (1 + τ) ^ (-α) := by positivity
      linarith [le_mul_of_one_le_left (by positivity : 0 ≤ jz ^ (-3 : ℝ) * ‖g₂ τ - g₂' τ‖)
        (by linarith : 1 ≤ 1 + τ)]
    have hf1_b : jz ^ (-3 : ℝ) * ‖g₁ τ - g₁' τ‖ ≤
        16 * η₀ * KineticTransport.invSpeedSq c * (1 + τ) ^ (-α) +
          (1 + τ) * forceFieldSupDiff E_c E_inf τ + η₀ * (1 + τ) ^ (-α) * u τ := by
      have hf1_eq : g₁ τ - g₁' τ = τ • ((KineticTransport.relativisticJacobian c
          (charP c E_c τ 0 z.1 z.2) - ContinuousLinearMap.id ℝ E3) (g₂ τ) + (g₂ τ - g₂' τ)) := by
        simp only [g₁, g₁', g₂, g₂', sub_apply, ContinuousLinearMap.id_apply]
        ext i; simp; ring
      have hterm1 : ‖(KineticTransport.relativisticJacobian c (charP c E_c τ 0 z.1 z.2) -
          ContinuousLinearMap.id ℝ E3) (g₂ τ)‖ ≤
          8 * jz ^ 3 * KineticTransport.invSpeedSq c * (η₀ * (1 + τ) ^ (-(α + 1))) :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul hA_sub (hEc.norm_le hτ _) (norm_nonneg _) (by positivity))
      have hf1_norm : ‖g₁ τ - g₁' τ‖ ≤ (1 + τ) *
          (8 * jz ^ 3 * KineticTransport.invSpeedSq c * (η₀ * (1 + τ) ^ (-(α + 1)))) +
          (1 + τ) * ‖g₂ τ - g₂' τ‖ := by
        rw [hf1_eq, norm_smul, Real.norm_of_nonneg hτ]
        exact (mul_le_mul (by linarith) ((norm_add_le _ _).trans (add_le_add hterm1 le_rfl))
          (norm_nonneg _) h1τ.le).trans_eq (by ring)
      calc jz ^ (-3 : ℝ) * ‖g₁ τ - g₁' τ‖
          ≤ 8 * η₀ * KineticTransport.invSpeedSq c * ((1 + τ) * (1 + τ) ^ (-(α + 1))) *
              (jz ^ (-3 : ℝ) * jz ^ 3) + (1 + τ) * (jz ^ (-3 : ℝ) * ‖g₂ τ - g₂' τ‖) :=
            (mul_le_mul_of_nonneg_left hf1_norm (Real.rpow_nonneg hjz_pos.le _)).trans_eq (by ring)
        _ = 8 * η₀ * KineticTransport.invSpeedSq c * (1 + τ) ^ (-α) +
              (1 + τ) * (jz ^ (-3 : ℝ) * ‖g₂ τ - g₂' τ‖) := by rw [hjz_cancel, hpow_mul1, mul_one]
        _ ≤ _ := by linarith [hf2_mul]
    rw [show jz ^ (-3 : ℝ) * m τ =
      max (jz ^ (-3 : ℝ) * ‖g₁ τ - g₁' τ‖) (jz ^ (-3 : ℝ) * ‖g₂ τ - g₂' τ‖) from
      mul_max_of_nonneg _ _ (Real.rpow_nonneg hjz_pos.le _)]
    exact max_le hf1_b hf2_b
  let k : ℝ → ℝ := fun τ ↦ η₀ * (max (1 + τ) 1) ^ (-α)
  have hk_cont : Continuous k :=
    continuous_const.mul (((continuous_const.add continuous_id).max continuous_const).rpow_const
      fun _ ↦ Or.inl (by positivity))
  let v : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, k τ * u τ
  let K : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, k τ
  have hu_le_v : ∀ s ∈ Set.Icc (0 : ℝ) t,
      u s ≤ (16 / (α - 1)) * η₀ * KineticTransport.invSpeedSq c + R_t + v s := fun s hs ↦ by
    have hr1 : IntervalIntegrable
        (fun τ : ℝ ↦ 16 * η₀ * KineticTransport.invSpeedSq c * (1 + τ) ^ (-α)) volume 0 s :=
      (continuousOn_const.mul ((continuousOn_const.add continuousOn_id).rpow_const fun τ hτ ↦
        Or.inl (by dsimp; linarith [hτ.1]))).intervalIntegrable_of_Icc hs.1
    have hr2 := hint_sup.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.uIcc_of_le ht ▸ hs))
    have hku : IntervalIntegrable (fun τ ↦ k τ * u τ) volume 0 s :=
      (hk_cont.mul hu_c).intervalIntegrable 0 s
    have hmono := intervalIntegral.integral_mono_on hs.1
      ((hm_c.const_mul (jz ^ (-3 : ℝ))).intervalIntegrable 0 s) ((hr1.add hr2).add hku)
      fun τ hτ ↦ by
        simpa [k, max_eq_left (by linarith [hτ.1] : (1 : ℝ) ≤ 1 + τ)] using hm_bound hτ.1
    rw [show u s = ∫ τ in (0 : ℝ)..s, jz ^ (-3 : ℝ) * m τ from
      (intervalIntegral.integral_const_mul _ _).symm]
    refine hmono.trans ?_
    rw [intervalIntegral.integral_add (hr1.add hr2) hku, intervalIntegral.integral_add hr1 hr2,
      intervalIntegral.integral_const_mul]
    have h1 : 16 * η₀ * KineticTransport.invSpeedSq c * ∫ τ in (0 : ℝ)..s, (1 + τ) ^ (-α) ≤
        (16 / (α - 1)) * η₀ * KineticTransport.invSpeedSq c :=
      (mul_le_mul_of_nonneg_left (intervalIntegral_one_add_rpow_neg_le hα le_rfl hs.1)
        (by positivity)).trans_eq (by rw [add_zero, Real.one_rpow]; ring)
    have h2 : ∫ τ in (0 : ℝ)..s, (1 + τ) * forceFieldSupDiff E_c E_inf τ ≤ R_t :=
      intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
        (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦
          mul_nonneg (by linarith [hτ.1]) (forceFieldSupDiff_nonneg E_c E_inf τ)) hint_sup
    linarith
  set A_t := (16 / (α - 1)) * η₀ * KineticTransport.invSpeedSq c + R_t
  let ψ : ℝ → ℝ := fun s ↦ (A_t + v s) * Real.exp (-K s)
  have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ ((k s * u s - k s * (A_t + v s)) * Real.exp (-K s)) s :=
    fun s ↦ (((hasDerivAt_const s A_t).add
      ((hk_cont.mul hu_c).integral_hasStrictDerivAt 0 s).hasDerivAt).mul
      ((hk_cont.integral_hasStrictDerivAt 0 s).hasDerivAt.neg.exp)).congr_deriv
      (by simp only [zero_add, Pi.mul_apply, Pi.add_apply, Pi.neg_apply]; ring)
  have hψ_anti : AntitoneOn ψ (Set.Icc (0 : ℝ) t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      (fun s _ ↦ (hψ_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hψ_deriv s).hasDerivWithinAt) fun s hs ↦
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (mul_le_mul_of_nonneg_left
        (hu_le_v s (interior_subset hs)) (by dsimp [k]; positivity))) (Real.exp_pos _).le
  have hψ_le := hψ_anti (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  simp only [ψ, v, K, intervalIntegral.integral_same, add_zero, neg_zero, Real.exp_zero,
    mul_one] at hψ_le
  have hAt_v : A_t + v t ≤ A_t * Real.exp (K t) := by
    have hmul := mul_le_mul_of_nonneg_right hψ_le (Real.exp_pos (K t)).le
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
  have hKt_le : K t ≤ max η₀ 0 / (α - 1) := by
    have hcongr : K t = η₀ * ∫ τ in (0 : ℝ)..t, (1 + τ) ^ (-α) := by
      dsimp [K]; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [uIcc_of_le ht] at hτ; simp only [k, max_eq_left (by linarith [hτ.1] : (1 : ℝ) ≤ 1 + τ)]
    rw [hcongr]
    exact (mul_le_mul_of_nonneg_left (intervalIntegral_one_add_rpow_neg_le hα le_rfl ht)
      hη_nn).trans ((by rw [add_zero, Real.one_rpow]; ring :
        η₀ * ((1 + (0 : ℝ)) ^ (-(α - 1)) / (α - 1)) = η₀ / (α - 1)).le.trans
        (div_le_div_of_nonneg_right (le_max_left _ _) hα1.le))
  have hAt_le : A_t ≤ max 1 (16 / (α - 1)) * (η₀ * KineticTransport.invSpeedSq c + R_t) := by
    have h1 : (16 / (α - 1)) * (η₀ * KineticTransport.invSpeedSq c) ≤
        max 1 (16 / (α - 1)) * (η₀ * KineticTransport.invSpeedSq c) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have h2 : R_t ≤ max 1 (16 / (α - 1)) * R_t := le_mul_of_one_le_left hRt_nn (le_max_left _ _)
    dsimp [A_t]; nlinarith
  calc jz ^ (-3 : ℝ) * ‖finiteWaveOp c E_c t z - finiteWaveOp ⊤ E_inf t z‖
      ≤ u t := hW_le_u ht
    _ ≤ A_t + v t := hu_le_v t (right_mem_Icc.mpr ht)
    _ ≤ A_t * Real.exp (K t) := hAt_v
    _ ≤ (max 1 (16 / (α - 1)) * (η₀ * KineticTransport.invSpeedSq c + R_t)) *
          Real.exp (max η₀ 0 / (α - 1)) :=
        mul_le_mul hAt_le (Real.exp_le_exp.mpr hKt_le) (Real.exp_pos _).le (by positivity)
    _ = primWaveOpConst α η₀ * (η₀ * KineticTransport.invSpeedSq c + R_t) := by
        rw [primWaveOpConst_apply]; ring

end PrimitiveWaveOpDiff

/-! ### 3. Interpolated Wave-Operator Estimates (`Lemma 5.4`) -/

section InterpNRWaveOp

private lemma jb_le_one_add_norm_sub (q p : E3) :
    TauCeti.PDE.japaneseBracket q ≤ (1 + ‖q - p‖) * TauCeti.PDE.japaneseBracket p := by
  rw [TauCeti.PDE.japaneseBracket_apply,
    Real.sqrt_le_left (mul_nonneg (by positivity) (TauCeti.PDE.japaneseBracket_nonneg p)),
    mul_pow, TauCeti.PDE.japaneseBracket_sq]
  have hsq : ‖q‖ ^ 2 ≤ (‖p‖ + ‖q - p‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
    (by simpa only [add_sub_cancel] using norm_add_le p (q - p)) 2
  nlinarith [norm_nonneg p, norm_nonneg (q - p), sq_nonneg (‖p‖ - 1), sq_nonneg ‖q - p‖,
    sq_nonneg (‖q - p‖ * ‖p‖)]

private lemma contDiff_convexCombo {W₁ W₂ : E3 × E3 → E3 × E3}
    (hcd₁ : ContDiff ℝ 1 W₁) (hcd₂ : ContDiff ℝ 1 W₂) (θ : ℝ) :
    ContDiff ℝ 1 (fun z : E3 × E3 ↦ θ • W₁ z + (1 - θ) • W₂ z) :=
  (hcd₁.const_smul θ).add (hcd₂.const_smul (1 - θ))

private lemma fderiv_convexCombo {W₁ W₂ : E3 × E3 → E3 × E3}
    (hcd₁ : ContDiff ℝ 1 W₁) (hcd₂ : ContDiff ℝ 1 W₂) (θ : ℝ) (z : E3 × E3) :
    fderiv ℝ (fun w : E3 × E3 ↦ θ • W₁ w + (1 - θ) • W₂ w) z =
      θ • fderiv ℝ W₁ z + (1 - θ) • fderiv ℝ W₂ z :=
  (((hcd₁.differentiable one_ne_zero z).hasFDerivAt.const_smul θ).add
    ((hcd₂.differentiable one_ne_zero z).hasFDerivAt.const_smul (1 - θ))).fderiv

private lemma norm_convexCombo_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : V} {R θ : ℝ} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ‖θ • a + (1 - θ) • b‖ ≤ R := by
  calc ‖θ • a + (1 - θ) • b‖
      ≤ ‖θ • a‖ + ‖(1 - θ) • b‖ := norm_add_le _ _
    _ = θ * ‖a‖ + (1 - θ) * ‖b‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hθ0, Real.norm_of_nonneg (sub_nonneg.mpr hθ1)]
    _ ≤ θ * R + (1 - θ) * R := by gcongr
    _ = R := by ring

private lemma norm_convexCombo_sub_le {W₁ W₂ : E3 × E3 → E3 × E3} {R θ : ℝ}
    (h₁ : ∀ z, ‖W₁ z - z‖ ≤ R) (h₂ : ∀ z, ‖W₂ z - z‖ ≤ R) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (z : E3 × E3) : ‖(θ • W₁ z + (1 - θ) • W₂ z) - z‖ ≤ R := by
  rw [show (θ • W₁ z + (1 - θ) • W₂ z) - z = θ • (W₁ z - z) + (1 - θ) • (W₂ z - z) by module]
  exact norm_convexCombo_le (h₁ z) (h₂ z) hθ0 hθ1

private lemma norm_fderiv_convexCombo_sub_id_le {W₁ W₂ : E3 × E3 → E3 × E3}
    (hcd₁ : ContDiff ℝ 1 W₁) (hcd₂ : ContDiff ℝ 1 W₂) {r θ : ℝ}
    (hfd₁ : ∀ z, ‖fderiv ℝ W₁ z - ContinuousLinearMap.id ℝ (E3 × E3)‖ ≤ r)
    (hfd₂ : ∀ z, ‖fderiv ℝ W₂ z - ContinuousLinearMap.id ℝ (E3 × E3)‖ ≤ r)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (z : E3 × E3) :
    ‖fderiv ℝ (fun w : E3 × E3 ↦ θ • W₁ w + (1 - θ) • W₂ w) z -
        ContinuousLinearMap.id ℝ (E3 × E3)‖ ≤ r := by
  rw [show fderiv ℝ (fun w : E3 × E3 ↦ θ • W₁ w + (1 - θ) • W₂ w) z -
      ContinuousLinearMap.id ℝ (E3 × E3) =
      θ • (fderiv ℝ W₁ z - ContinuousLinearMap.id ℝ (E3 × E3)) +
        (1 - θ) • (fderiv ℝ W₂ z - ContinuousLinearMap.id ℝ (E3 × E3)) by
      rw [fderiv_convexCombo hcd₁ hcd₂]; module]
  exact norm_convexCombo_le (hfd₁ z) (hfd₂ z) hθ0 hθ1

private lemma bijective_of_fderiv_sub_id_le_half {Φ : E3 × E3 → E3 × E3} (hcd : ContDiff ℝ 1 Φ)
    (hfd : ∀ z, ‖fderiv ℝ Φ z - ContinuousLinearMap.id ℝ (E3 × E3)‖ ≤ 1 / 2) :
    Function.Bijective Φ := by
  let Z := E3 × E3; let R : Z → Z := fun w ↦ Φ w - w
  have hR_lip : LipschitzWith (1 / 2 : ℝ≥0) R := by
    refine lipschitzWith_of_nnNorm_fderiv_le
      (fun w ↦ (hcd.sub contDiff_id).differentiable one_ne_zero w) fun w ↦ ?_
    have h1 : fderiv ℝ R w = fderiv ℝ Φ w - ContinuousLinearMap.id ℝ Z :=
      ((hcd.differentiable one_ne_zero w).hasFDerivAt.sub (hasFDerivAt_id w)).fderiv
    rw [← NNReal.coe_le_coe, coe_nnNorm, h1]; norm_num; exact hfd w
  refine ⟨fun w₁ w₂ hw ↦ ?_, fun z ↦ ?_⟩
  · have hnorm : ‖w₁ - w₂‖ ≤ (1 / 2 : ℝ) * ‖w₁ - w₂‖ := by
      calc ‖w₁ - w₂‖ = ‖R w₁ - R w₂‖ := by
            rw [show R w₁ - R w₂ = -(w₁ - w₂) by simp [R, hw], norm_neg]
        _ ≤ (1 / 2 : ℝ≥0) * ‖w₁ - w₂‖ := by simpa [dist_eq_norm] using hR_lip.dist_le_mul w₁ w₂
        _ = (1 / 2 : ℝ) * ‖w₁ - w₂‖ := by norm_num
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (w₁ - w₂)]))
  · let T : Z → Z := fun w ↦ z - R w
    have hT_contr : ContractingWith (1 / 2 : ℝ≥0) T :=
      ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ by
        rw [dist_eq_norm, show T w₁ - T w₂ = -(R w₁ - R w₂) by simp only [T]; abel,
          norm_neg, ← dist_eq_norm]; exact hR_lip.dist_le_mul w₁ w₂⟩
    refine ⟨hT_contr.fixedPoint T, ?_⟩
    have hfix : z - (Φ (hT_contr.fixedPoint T) - hT_contr.fixedPoint T) =
        hT_contr.fixedPoint T := hT_contr.fixedPoint_isFixedPt
    calc Φ (hT_contr.fixedPoint T)
        = (hT_contr.fixedPoint T - (z - (Φ (hT_contr.fixedPoint T) -
            hT_contr.fixedPoint T))) + z := by abel
      _ = z := by rw [hfix, sub_self, zero_add]

private lemma abs_det_ge_of_norm_sub_id_le_half {L : (E3 × E3) →L[ℝ] (E3 × E3)}
    (hL : ‖L - ContinuousLinearMap.id ℝ (E3 × E3)‖ ≤ 1 / 2) :
    (720 * 64 : ℝ)⁻¹ ≤
      |LinearMap.det ((L : E3 × E3 →L[ℝ] E3 × E3) : E3 × E3 →ₗ[ℝ] E3 × E3)| := by
  let Z := E3 × E3
  have hv_le : ∀ v : Z, ‖v‖ ≤ 2 * ‖L v‖ := fun v ↦ by
    have h1 := norm_sub_norm_le v (L v)
    have h2 : ‖v - L v‖ ≤ (1 / 2 : ℝ) * ‖v‖ := by
      rw [show v - L v = -(L - ContinuousLinearMap.id ℝ Z) v by simp; abel, norm_neg]
      exact (ContinuousLinearMap.le_opNorm _ v).trans
        (mul_le_mul_of_nonneg_right hL (norm_nonneg v))
    linarith
  have hinj : Function.Injective ((L : Z →L[ℝ] Z) : Z →ₗ[ℝ] Z) := fun v₁ v₂ hv ↦ by
    have h0 : L (v₁ - v₂) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr hv
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa [h0] using hv_le (v₁ - v₂)))
  let e := LinearEquiv.ofBijective ((L : Z →L[ℝ] Z) : Z →ₗ[ℝ] Z)
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let bE := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis; let bZ := bE.prod bE
  let M := LinearMap.toMatrix bZ bZ (e.symm : Z →ₗ[ℝ] Z)
  have hM_entry : ∀ i j : Fin 3 ⊕ Fin 3, |M i j| ≤ 2 := fun i j ↦ by
    have hbZ : ‖bZ j‖ ≤ 1 := by rcases j with k | k <;> simp [bZ, bE, Prod.norm_def]
    have hrep : ∀ w : Z, |bZ.repr w i| ≤ ‖w‖ := fun w ↦ by
      rcases i with k | k
      · change |(bE.prod bE).repr w (Sum.inl k)| ≤ ‖w‖; rw [Module.Basis.prod_repr_inl]
        simpa [bE] using (PiLp.norm_apply_le w.1 k).trans (norm_fst_le w)
      · change |(bE.prod bE).repr w (Sum.inr k)| ≤ ‖w‖; rw [Module.Basis.prod_repr_inr]
        simpa [bE] using (PiLp.norm_apply_le w.2 k).trans (norm_snd_le w)
    have hv_b : ‖e.symm (bZ j)‖ ≤ 2 := by
      have hv := hv_le (e.symm (bZ j))
      rw [show L (e.symm (bZ j)) = bZ j from e.apply_symm_apply (bZ j)] at hv; linarith
    rw [show M i j = bZ.repr (e.symm (bZ j)) i from LinearMap.toMatrix_apply bZ bZ _ i j]
    exact (hrep _).trans hv_b
  have hM_det : |M.det| ≤ 720 * 64 := by
    rw [Matrix.det_apply']
    calc |∑ σ : Equiv.Perm (Fin 3 ⊕ Fin 3),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M (σ i) i|
        ≤ ∑ σ : Equiv.Perm (Fin 3 ⊕ Fin 3),
            |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M (σ i) i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin 3 ⊕ Fin 3), (64 : ℝ) := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          rw [abs_mul, hsign, one_mul, Finset.abs_prod]
          exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
            fun i _ ↦ hM_entry (σ i) i).trans (by simp [Fintype.card_sum]; norm_num)
      _ = 720 * 64 := by simp [Fintype.card_perm, Fintype.card_sum]; norm_num
  have hdet_mul : |LinearMap.det (e.symm : Z →ₗ[ℝ] Z)| *
      |LinearMap.det ((L : Z →L[ℝ] Z) : Z →ₗ[ℝ] Z)| = 1 := by
    rw [← abs_mul, ← LinearMap.det_comp,
      show (e.symm : Z →ₗ[ℝ] Z).comp ((L : Z →L[ℝ] Z) : Z →ₗ[ℝ] Z) = LinearMap.id from
        LinearMap.ext fun v ↦ e.symm_apply_apply v, LinearMap.det_id, abs_one]
  have hdet_pos : 0 < |LinearMap.det ((L : Z →L[ℝ] Z) : Z →ₗ[ℝ] Z)| := by
    by_contra h0
    rw [le_antisymm (not_lt.mp h0) (abs_nonneg _), mul_zero] at hdet_mul; exact zero_ne_one hdet_mul
  rw [inv_le_comm₀ (by positivity) hdet_pos, ← eq_inv_of_mul_eq_one_left hdet_mul]
  rwa [← LinearMap.det_toMatrix bZ]

private lemma integral_jb_cube_comp_le {Φ : E3 × E3 → E3 × E3}
    (hcd : ContDiff ℝ 1 Φ) (hbij : Function.Bijective Φ) {R : ℝ} (hR : 0 ≤ R)
    (hsub : ∀ z, ‖Φ z - z‖ ≤ R)
    (hdet : ∀ z, (720 * 64 : ℝ)⁻¹ ≤
      |LinearMap.det ((fderiv ℝ Φ z : E3 × E3 →L[ℝ] E3 × E3) : E3 × E3 →ₗ[ℝ] E3 × E3)|)
    {H : E3 × E3 → ℝ} (hH_nn : ∀ w, 0 ≤ H w)
    (hH_meas : AEStronglyMeasurable (fun z ↦ H (Φ z)) volume)
    (hH_int : Integrable (fun w : E3 × E3 ↦ TauCeti.PDE.japaneseBracket w.2 ^ 3 * H w) volume) :
    Integrable (fun z : E3 × E3 ↦ TauCeti.PDE.japaneseBracket z.2 ^ 3 * H (Φ z)) volume ∧
      ∫ z : E3 × E3, TauCeti.PDE.japaneseBracket z.2 ^ 3 * H (Φ z) ≤
        720 * 64 * (1 + R) ^ 3 *
          ∫ w : E3 × E3, TauCeti.PDE.japaneseBracket w.2 ^ 3 * H w := by
  let Z := E3 × E3; let F : Z → ℝ := fun w ↦ TauCeti.PDE.japaneseBracket w.2 ^ 3 * H w
  have hf' : ∀ z ∈ (Set.univ : Set Z), HasFDerivWithinAt Φ (fderiv ℝ Φ z) Set.univ z :=
    fun z _ ↦ ((hcd.differentiable one_ne_zero z).hasFDerivAt).hasFDerivWithinAt
  have him : Φ '' Set.univ = Set.univ := Set.image_univ.trans hbij.2.range_eq
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure E3) (volume : Measure E3)
  have hcov_int : Integrable (fun z : Z ↦ |(fderiv ℝ Φ z).det| * F (Φ z)) volume := by
    rw [← integrableOn_univ]
    have hiff := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (μ := volume)
      MeasurableSet.univ hf' hbij.1.injOn F)
    rw [him, integrableOn_univ] at hiff; simpa only [smul_eq_mul] using hiff.mp hH_int
  have hcov_eq : ∫ w : Z, F w = ∫ z : Z, |(fderiv ℝ Φ z).det| * F (Φ z) := by
    have heq := integral_image_eq_integral_abs_det_fderiv_smul (μ := volume)
      MeasurableSet.univ hf' hbij.1.injOn F
    rw [him, setIntegral_univ, setIntegral_univ] at heq; simpa only [smul_eq_mul] using heq
  have hpt : ∀ z : Z, TauCeti.PDE.japaneseBracket z.2 ^ 3 * H (Φ z) ≤
      (720 * 64 * (1 + R) ^ 3) * (|(fderiv ℝ Φ z).det| * F (Φ z)) := fun z ↦ by
    have h1 : 1 ≤ (720 * 64 : ℝ) * |(fderiv ℝ Φ z).det| := by
      have hdz := hdet z; change (720 * 64 : ℝ)⁻¹ ≤ |(fderiv ℝ Φ z).det| at hdz
      rwa [inv_le_iff_one_le_mul₀' (by positivity : (0 : ℝ) < 720 * 64)] at hdz
    have hjb : TauCeti.PDE.japaneseBracket z.2 ≤ (1 + R) * TauCeti.PDE.japaneseBracket (Φ z).2 :=
      (jb_le_one_add_norm_sub z.2 (Φ z).2).trans (mul_le_mul_of_nonneg_right
        (by rw [norm_sub_rev, ← Prod.snd_sub]; linarith [norm_snd_le (Φ z - z), hsub z])
        (TauCeti.PDE.japaneseBracket_nonneg _))
    have hpow := (pow_le_pow_left₀ (TauCeti.PDE.japaneseBracket_nonneg z.2) hjb 3).trans_eq
      (mul_pow _ _ _)
    have hF_nn : 0 ≤ F (Φ z) :=
      mul_nonneg (pow_nonneg (TauCeti.PDE.japaneseBracket_nonneg _) 3) (hH_nn _)
    calc TauCeti.PDE.japaneseBracket z.2 ^ 3 * H (Φ z)
        ≤ (1 + R) ^ 3 * F (Φ z) := (mul_le_mul_of_nonneg_right hpow (hH_nn _)).trans_eq
            (by dsimp [F]; ring)
      _ ≤ (1 + R) ^ 3 * ((720 * 64 * |(fderiv ℝ Φ z).det|) * F (Φ z)) :=
          mul_le_mul_of_nonneg_left ((one_mul _).symm.trans_le
            (mul_le_mul_of_nonneg_right h1 hF_nn)) (by positivity)
      _ = _ := by ring
  have hmeas : AEStronglyMeasurable
      (fun z : Z ↦ TauCeti.PDE.japaneseBracket z.2 ^ 3 * H (Φ z)) volume :=
    ((TauCeti.PDE.contDiff_japaneseBracket.continuous.comp continuous_snd).pow
      3).aestronglyMeasurable.mul hH_meas
  have hdom := hcov_int.const_mul (720 * 64 * (1 + R) ^ 3)
  have hint := hdom.mono' hmeas (ae_of_all _ fun z ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (TauCeti.PDE.japaneseBracket_nonneg z.2) 3)
      (hH_nn _))]; exact hpt z)
  exact ⟨hint, (integral_mono hint hdom hpt).trans_eq (by rw [integral_const_mul, hcov_eq])⟩

section InterpNRWaveOpAPI
variable {c : WithTop ℝ} {α η₀ : ℝ} {E_c E_inf : ℝ → E3 → E3}

/-- Phase-space $C^1$ regularity of `interpNRWaveOp c E_c E_inf t θ`. -/
theorem contDiff_interpNRWaveOp (hEc : IsCompactBoundedForceField E_c)
    (hEinf : IsCompactBoundedForceField E_inf) (c : WithTop ℝ) (t θ : ℝ) :
    ContDiff ℝ 1 (interpNRWaveOp c E_c E_inf t θ) := by
  rw [interpNRWaveOp_def]
  exact contDiff_convexCombo (contDiff_finiteWaveOp hEc c t) (contDiff_finiteWaveOp hEinf ⊤ t) θ

/-- Uniform value perturbation bound for `interpNRWaveOp`:
$\|\widetilde{\mathcal{W}}^\theta(t)(z) - z\| \le \eta_0 (4 / (\alpha - 1) + 1 / \alpha)$. -/
theorem norm_interpNRWaveOp_sub_le (hα : 1 < α) (hEc : IsDecayingForceField α η₀ E_c)
    (hEinf : IsDecayingForceField α η₀ E_inf) (c : WithTop ℝ) {t θ : ℝ} (ht : 0 ≤ t)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (z : E3 × E3) :
    ‖interpNRWaveOp c E_c E_inf t θ z - z‖ ≤ η₀ * (4 / (α - 1) + 1 / α) := by
  rw [interpNRWaveOp_apply]
  exact norm_convexCombo_sub_le (norm_finiteWaveOp_sub_le hα hEc c ht)
    (norm_finiteWaveOp_sub_le hα hEinf ⊤ ht) hθ0 hθ1 z

/-- Uniform Jacobian perturbation bound for `interpNRWaveOp`:
$\|D\widetilde{\mathcal{W}}^\theta(t)(z) - I\| \le C_W(\alpha)\,\eta_0$. -/
theorem norm_fderiv_interpNRWaveOp_sub_id_le (hc : (1 : WithTop ℝ) ≤ c) (hα : 1 < α)
    (hη : η₀ ≤ α) (hEc : IsDecayingForceField α η₀ E_c)
    (hEinf : IsDecayingForceField α η₀ E_inf) {t θ : ℝ} (ht : 0 ≤ t)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (z : E3 × E3) :
    ‖fderiv ℝ (interpNRWaveOp c E_c E_inf t θ) z - ContinuousLinearMap.id ℝ (E3 × E3)‖ ≤
      waveOpDerivConst α * η₀ := by
  rw [interpNRWaveOp_def]
  exact norm_fderiv_convexCombo_sub_id_le (contDiff_finiteWaveOp hEc.isCompactBoundedForceField c t)
    (contDiff_finiteWaveOp hEinf.isCompactBoundedForceField ⊤ t)
    (norm_fderiv_finiteWaveOp_sub_id_le hc hα hη hEc ht)
    (norm_fderiv_finiteWaveOp_sub_id_le le_top hα hη hEinf ht) hθ0 hθ1 z

/-- Global bijectivity of `interpNRWaveOp c E_c E_inf t θ`. -/
theorem bijective_interpNRWaveOp (hc : (1 : WithTop ℝ) ≤ c) (hα : 1 < α) (hη : η₀ ≤ α)
    (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2) (hEc : IsDecayingForceField α η₀ E_c)
    (hEinf : IsDecayingForceField α η₀ E_inf) {t θ : ℝ} (ht : 0 ≤ t)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) : Function.Bijective (interpNRWaveOp c E_c E_inf t θ) :=
  bijective_of_fderiv_sub_id_le_half
    (contDiff_interpNRWaveOp hEc.isCompactBoundedForceField hEinf.isCompactBoundedForceField c t θ)
    fun z ↦ (norm_fderiv_interpNRWaveOp_sub_id_le hc hα hη hEc hEinf ht hθ0 hθ1 z).trans hsmall

/-- Uniform Jacobian determinant lower bound $(720 \cdot 64)^{-1} \le
|\det D\widetilde{\mathcal{W}}^\theta(t)(z)|$. -/
theorem abs_det_fderiv_interpNRWaveOp_ge (hc : (1 : WithTop ℝ) ≤ c) (hα : 1 < α) (hη : η₀ ≤ α)
    (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2) (hEc : IsDecayingForceField α η₀ E_c)
    (hEinf : IsDecayingForceField α η₀ E_inf) {t θ : ℝ} (ht : 0 ≤ t)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (z : E3 × E3) :
    (720 * 64 : ℝ)⁻¹ ≤
      |LinearMap.det ((fderiv ℝ (interpNRWaveOp c E_c E_inf t θ) z : E3 × E3 →L[ℝ] E3 × E3) :
        E3 × E3 →ₗ[ℝ] E3 × E3)| :=
  abs_det_ge_of_norm_sub_id_le_half
    ((norm_fderiv_interpNRWaveOp_sub_id_le hc hα hη hEc hEinf ht hθ0 hθ1 z).trans hsmall)

/-- Weighted change-of-variables estimate for `interpNRWaveOp`. -/
theorem integral_jb_cube_comp_interpNRWaveOp_le (hc : (1 : WithTop ℝ) ≤ c) (hα : 1 < α)
    (hη : η₀ ≤ α) (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2)
    (hEc : IsDecayingForceField α η₀ E_c) (hEinf : IsDecayingForceField α η₀ E_inf)
    {t θ : ℝ} (ht : 0 ≤ t) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {H : E3 × E3 → ℝ}
    (hH_nn : ∀ w, 0 ≤ H w)
    (hH_meas : AEStronglyMeasurable (fun z ↦ H (interpNRWaveOp c E_c E_inf t θ z)) volume)
    (hH_int : Integrable (fun w : E3 × E3 ↦ TauCeti.PDE.japaneseBracket w.2 ^ 3 * H w) volume) :
    Integrable (fun z : E3 × E3 ↦
        TauCeti.PDE.japaneseBracket z.2 ^ 3 * H (interpNRWaveOp c E_c E_inf t θ z)) volume ∧
      ∫ z : E3 × E3, TauCeti.PDE.japaneseBracket z.2 ^ 3 * H (interpNRWaveOp c E_c E_inf t θ z) ≤
        720 * 64 * (1 + η₀ * (4 / (α - 1) + 1 / α)) ^ 3 *
          ∫ w : E3 × E3, TauCeti.PDE.japaneseBracket w.2 ^ 3 * H w := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hη0 : 0 ≤ η₀ := hEc.nonneg
  exact integral_jb_cube_comp_le
    (contDiff_interpNRWaveOp hEc.isCompactBoundedForceField hEinf.isCompactBoundedForceField c t θ)
    (bijective_interpNRWaveOp hc hα hη hsmall hEc hEinf ht hθ0 hθ1) (by positivity)
    (norm_interpNRWaveOp_sub_le hα hEc hEinf c ht hθ0 hθ1)
    (abs_det_fderiv_interpNRWaveOp_ge hc hα hη hsmall hEc hEinf ht hθ0 hθ1) hH_nn hH_meas hH_int

/-- Phase-space $C^1$ regularity of `interpLimitingNRWaveOp c E_c E_inf θ`. -/
theorem contDiff_interpLimitingNRWaveOp (hc : (1 : WithTop ℝ) ≤ c) (hα : 1 < α)
    (hEc : IsDecayingForceField α η₀ E_c) (hEinf : IsDecayingForceField α η₀ E_inf) (θ : ℝ) :
    ContDiff ℝ 1 (interpLimitingNRWaveOp c E_c E_inf θ) := by
  rw [interpLimitingNRWaveOp_def]
  exact contDiff_convexCombo (contDiff_limitingWaveOp hc hα hEc)
    (contDiff_limitingWaveOp le_top hα hEinf) θ

/-- Uniform value perturbation bound for `interpLimitingNRWaveOp`:
$\|\overline{\mathcal{W}}^\theta(z) - z\| \le \eta_0 (4 / (\alpha - 1) + 1 / \alpha)$. -/
theorem norm_interpLimitingNRWaveOp_sub_le (hα : 1 < α) (hEc : IsDecayingForceField α η₀ E_c)
    (hEinf : IsDecayingForceField α η₀ E_inf) (c : WithTop ℝ) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (z : E3 × E3) :
    ‖interpLimitingNRWaveOp c E_c E_inf θ z - z‖ ≤ η₀ * (4 / (α - 1) + 1 / α) := by
  rw [interpLimitingNRWaveOp_apply]
  exact norm_convexCombo_sub_le (norm_limitingWaveOp_sub_le hα hEc c)
    (norm_limitingWaveOp_sub_le hα hEinf ⊤) hθ0 hθ1 z

/-- Uniform Jacobian perturbation bound for `interpLimitingNRWaveOp`:
$\|D\overline{\mathcal{W}}^\theta(z) - I\| \le C_W(\alpha)\,\eta_0$. -/
theorem norm_fderiv_interpLimitingNRWaveOp_sub_id_le (hc : (1 : WithTop ℝ) ≤ c) (hα : 1 < α)
    (hη : η₀ ≤ α) (hEc : IsDecayingForceField α η₀ E_c)
    (hEinf : IsDecayingForceField α η₀ E_inf) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (z : E3 × E3) :
    ‖fderiv ℝ (interpLimitingNRWaveOp c E_c E_inf θ) z - ContinuousLinearMap.id ℝ (E3 × E3)‖ ≤
      waveOpDerivConst α * η₀ := by
  rw [interpLimitingNRWaveOp_def]
  exact norm_fderiv_convexCombo_sub_id_le (contDiff_limitingWaveOp hc hα hEc)
    (contDiff_limitingWaveOp le_top hα hEinf) (norm_fderiv_limitingWaveOp_sub_id_le hc hα hη hEc)
    (norm_fderiv_limitingWaveOp_sub_id_le le_top hα hη hEinf) hθ0 hθ1 z

/-- Global bijectivity of `interpLimitingNRWaveOp c E_c E_inf θ`. -/
theorem bijective_interpLimitingNRWaveOp (hc : (1 : WithTop ℝ) ≤ c) (hα : 1 < α) (hη : η₀ ≤ α)
    (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2) (hEc : IsDecayingForceField α η₀ E_c)
    (hEinf : IsDecayingForceField α η₀ E_inf) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Function.Bijective (interpLimitingNRWaveOp c E_c E_inf θ) :=
  bijective_of_fderiv_sub_id_le_half (contDiff_interpLimitingNRWaveOp hc hα hEc hEinf θ)
    fun z ↦ (norm_fderiv_interpLimitingNRWaveOp_sub_id_le hc hα hη hEc hEinf hθ0 hθ1 z).trans
      hsmall

/-- Uniform Jacobian determinant lower bound $(720 \cdot 64)^{-1} \le
|\det D\overline{\mathcal{W}}^\theta(z)|$. -/
theorem abs_det_fderiv_interpLimitingNRWaveOp_ge (hc : (1 : WithTop ℝ) ≤ c) (hα : 1 < α)
    (hη : η₀ ≤ α) (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2)
    (hEc : IsDecayingForceField α η₀ E_c) (hEinf : IsDecayingForceField α η₀ E_inf)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (z : E3 × E3) :
    (720 * 64 : ℝ)⁻¹ ≤
      |LinearMap.det ((fderiv ℝ (interpLimitingNRWaveOp c E_c E_inf θ) z :
        E3 × E3 →L[ℝ] E3 × E3) : E3 × E3 →ₗ[ℝ] E3 × E3)| :=
  abs_det_ge_of_norm_sub_id_le_half
    ((norm_fderiv_interpLimitingNRWaveOp_sub_id_le hc hα hη hEc hEinf hθ0 hθ1 z).trans hsmall)

/-- Weighted change-of-variables estimate for `interpLimitingNRWaveOp`. -/
theorem integral_jb_cube_comp_interpLimitingNRWaveOp_le (hc : (1 : WithTop ℝ) ≤ c) (hα : 1 < α)
    (hη : η₀ ≤ α) (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2)
    (hEc : IsDecayingForceField α η₀ E_c) (hEinf : IsDecayingForceField α η₀ E_inf)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {H : E3 × E3 → ℝ} (hH_nn : ∀ w, 0 ≤ H w)
    (hH_meas : AEStronglyMeasurable (fun z ↦ H (interpLimitingNRWaveOp c E_c E_inf θ z)) volume)
    (hH_int : Integrable (fun w : E3 × E3 ↦ TauCeti.PDE.japaneseBracket w.2 ^ 3 * H w) volume) :
    Integrable (fun z : E3 × E3 ↦
        TauCeti.PDE.japaneseBracket z.2 ^ 3 * H (interpLimitingNRWaveOp c E_c E_inf θ z)) volume ∧
      ∫ z : E3 × E3,
          TauCeti.PDE.japaneseBracket z.2 ^ 3 * H (interpLimitingNRWaveOp c E_c E_inf θ z) ≤
        720 * 64 * (1 + η₀ * (4 / (α - 1) + 1 / α)) ^ 3 *
          ∫ w : E3 × E3, TauCeti.PDE.japaneseBracket w.2 ^ 3 * H w := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hη0 : 0 ≤ η₀ := hEc.nonneg
  exact integral_jb_cube_comp_le (contDiff_interpLimitingNRWaveOp hc hα hEc hEinf θ)
    (bijective_interpLimitingNRWaveOp hc hα hη hsmall hEc hEinf hθ0 hθ1) (by positivity)
    (norm_interpLimitingNRWaveOp_sub_le hα hEc hEinf c hθ0 hθ1)
    (abs_det_fderiv_interpLimitingNRWaveOp_ge hc hα hη hsmall hEc hEinf hθ0 hθ1) hH_nn hH_meas
    hH_int

end InterpNRWaveOpAPI

/-- $L^1$ comparison $\int |g(W_1 z) - g(W_2 z)|\,dz$ for two $C^1$ close-to-identity maps
satisfying $\|W_i z - z\| \le R$, $\|D W_i(z) - I\| \le 1/2$, and
$\|W_1 z - W_2 z\| \le D \langle p \rangle^3$. -/
lemma integral_abs_comp_sub_comp_le {W₁ W₂ : E3 × E3 → E3 × E3}
    (hcd₁ : ContDiff ℝ 1 W₁) (hcd₂ : ContDiff ℝ 1 W₂) {R D : ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D)
    (hsub₁ : ∀ z, ‖W₁ z - z‖ ≤ R) (hsub₂ : ∀ z, ‖W₂ z - z‖ ≤ R)
    (hfd₁ : ∀ z, ‖fderiv ℝ W₁ z - ContinuousLinearMap.id ℝ (E3 × E3)‖ ≤ 1 / 2)
    (hfd₂ : ∀ z, ‖fderiv ℝ W₂ z - ContinuousLinearMap.id ℝ (E3 × E3)‖ ≤ 1 / 2)
    (hW_diff : ∀ z, ‖W₁ z - W₂ z‖ ≤ D * TauCeti.PDE.japaneseBracket z.2 ^ 3)
    {g : E3 × E3 → ℝ} (hg_cd : ContDiff ℝ 1 g)
    (hg_int : Integrable (fun w : E3 × E3 ↦
      TauCeti.PDE.japaneseBracket w.2 ^ 3 * ‖fderiv ℝ g w‖) volume) :
    Integrable (fun z : E3 × E3 ↦ |g (W₁ z) - g (W₂ z)|) volume ∧
      ∫ z : E3 × E3, |g (W₁ z) - g (W₂ z)| ≤
        720 * 64 * (1 + R) ^ 3 * D *
          ∫ w : E3 × E3, TauCeti.PDE.japaneseBracket w.2 ^ 3 * ‖fderiv ℝ g w‖ := by
  let Z := E3 × E3; let Φ : ℝ → Z → Z := fun θ z ↦ θ • W₁ z + (1 - θ) • W₂ z
  let proj : ℝ → ℝ := fun θ ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one θ : ℝ)
  let P : ℝ × Z → ℝ := fun q ↦
    TauCeti.PDE.japaneseBracket q.2.2 ^ 3 * ‖fderiv ℝ g (Φ (proj q.1) q.2)‖
  have hΦ_c : Continuous (fun q : ℝ × Z ↦ Φ (proj q.1) q.2) :=
    ((continuous_subtype_val.comp continuous_projIcc |>.comp continuous_fst).smul
      (hcd₁.continuous.comp continuous_snd)).add ((continuous_const.sub
        (continuous_subtype_val.comp continuous_projIcc |>.comp continuous_fst)).smul
        (hcd₂.continuous.comp continuous_snd))
  have hP_cont : Continuous P := ((TauCeti.PDE.contDiff_japaneseBracket.continuous.comp
    (continuous_snd.comp continuous_snd)).pow 3).mul
      ((hg_cd.continuous_fderiv one_ne_zero).comp hΦ_c).norm
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have : IsFiniteMeasure μ₀ := ⟨by simp [μ₀]⟩
  let I_g := ∫ w : Z, TauCeti.PDE.japaneseBracket w.2 ^ 3 * ‖fderiv ℝ g w‖
  have hslice : ∀ θ ∈ Set.Ioc (0 : ℝ) 1, Integrable (fun z : Z ↦ P (θ, z)) volume ∧
      ∫ z : Z, P (θ, z) ≤ 720 * 64 * (1 + R) ^ 3 * I_g := fun θ hθ ↦ by
    have hθ_icc := Set.Ioc_subset_Icc_self hθ
    have hP_eq : (fun z : Z ↦ P (θ, z)) =
        fun z ↦ TauCeti.PDE.japaneseBracket z.2 ^ 3 * ‖fderiv ℝ g (Φ θ z)‖ := by
      ext z; dsimp [P]; simp [proj, Set.projIcc_of_mem zero_le_one hθ_icc]
    rw [hP_eq]
    exact integral_jb_cube_comp_le (contDiff_convexCombo hcd₁ hcd₂ θ)
      (bijective_of_fderiv_sub_id_le_half (contDiff_convexCombo hcd₁ hcd₂ θ)
        (norm_fderiv_convexCombo_sub_id_le hcd₁ hcd₂ hfd₁ hfd₂ hθ_icc.1 hθ_icc.2))
      hR (norm_convexCombo_sub_le hsub₁ hsub₂ hθ_icc.1 hθ_icc.2)
      (fun z ↦ abs_det_ge_of_norm_sub_id_le_half
        (norm_fderiv_convexCombo_sub_id_le hcd₁ hcd₂ hfd₁ hfd₂ hθ_icc.1 hθ_icc.2 z))
      (fun _ ↦ norm_nonneg _) ((hg_cd.continuous_fderiv one_ne_zero).comp
        (contDiff_convexCombo hcd₁ hcd₂ θ).continuous).norm.aestronglyMeasurable hg_int
  have hP_prod : Integrable P (μ₀.prod volume) := by
    rw [integrable_prod_iff hP_cont.aestronglyMeasurable]
    refine ⟨(ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun θ hθ ↦ (hslice θ hθ).1), ?_⟩
    refine (integrable_const (720 * 64 * (1 + R) ^ 3 * I_g)).mono'
      (AEStronglyMeasurable.integral_prod_right' hP_cont.aestronglyMeasurable.norm)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun θ hθ ↦ ?_))
    rw [Real.norm_of_nonneg (integral_nonneg fun z ↦ norm_nonneg _)]
    calc ∫ z : Z, ‖P (θ, z)‖ = ∫ z : Z, P (θ, z) := integral_congr_ae (ae_of_all _ fun z ↦
          Real.norm_of_nonneg (mul_nonneg (pow_nonneg (TauCeti.PDE.japaneseBracket_nonneg z.2) 3)
            (norm_nonneg _)))
      _ ≤ 720 * 64 * (1 + R) ^ 3 * I_g := (hslice θ hθ).2
  have hz_int : Integrable (fun z : Z ↦ ∫ θ : ℝ, P (θ, z) ∂μ₀) volume := hP_prod.integral_prod_right
  have hpt : ∀ z : Z, |g (W₁ z) - g (W₂ z)| ≤ D * ∫ θ : ℝ, P (θ, z) ∂μ₀ := fun z ↦ by
    let ψ' : ℝ → ℝ := fun θ ↦ (fderiv ℝ g (Φ θ z)) (W₁ z - W₂ z)
    have hderiv : ∀ θ : ℝ, HasDerivAt (fun r ↦ g (Φ r z)) (ψ' θ) θ := fun θ ↦
      (hg_cd.differentiable one_ne_zero (Φ θ z)).hasFDerivAt.comp_hasDerivAt θ
        (((hasDerivAt_id θ).smul_const (W₁ z)).add (((hasDerivAt_id θ).const_sub 1).smul_const
          (W₂ z)) |>.congr_deriv (by simp; module))
    have hψ'_c : Continuous ψ' := ((hg_cd.continuous_fderiv one_ne_zero).comp
      ((continuous_id.smul continuous_const).add ((continuous_const.sub continuous_id).smul
        continuous_const))).clm_apply continuous_const
    have hdiff_eq : g (W₁ z) - g (W₂ z) = ∫ θ in (0 : ℝ)..1, ψ' θ := by
      simpa [Φ] using (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hderiv θ)
        (hψ'_c.intervalIntegrable 0 1)).symm
    have hP_int_z : IntervalIntegrable (fun θ ↦ P (θ, z)) volume 0 1 :=
      (hP_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1
    calc |g (W₁ z) - g (W₂ z)| = ‖∫ θ in (0 : ℝ)..1, ψ' θ‖ := by rw [hdiff_eq, Real.norm_eq_abs]
      _ ≤ ∫ θ in (0 : ℝ)..1, ‖ψ' θ‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ θ in (0 : ℝ)..1, D * P (θ, z) :=
          intervalIntegral.integral_mono_on zero_le_one (hψ'_c.norm.intervalIntegrable 0 1)
            (hP_int_z.const_mul D) fun θ hθ ↦ by
            have hp : proj θ = θ := by simp [proj, Set.projIcc_of_mem zero_le_one hθ]
            exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
              (hW_diff z) (norm_nonneg _))).trans_eq (by dsimp [P]; rw [hp]; ring)
      _ = D * ∫ θ : ℝ, P (θ, z) ∂μ₀ := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one]
  have hmeas_lhs : AEStronglyMeasurable (fun z : Z ↦ |g (W₁ z) - g (W₂ z)|) volume :=
    ((hg_cd.continuous.comp hcd₁.continuous).sub
      (hg_cd.continuous.comp hcd₂.continuous)).abs.aestronglyMeasurable
  have hlhs_int := (hz_int.const_mul D).mono' hmeas_lhs (ae_of_all _ fun z ↦ by
    rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hpt z)
  refine ⟨hlhs_int, (integral_mono hlhs_int (hz_int.const_mul D) hpt).trans ?_⟩
  calc ∫ z : Z, D * ∫ θ : ℝ, P (θ, z) ∂μ₀
      = D * ∫ θ : ℝ, (∫ z : Z, P (θ, z)) ∂μ₀ := by
        rw [integral_const_mul, ← integral_integral_swap (f := fun θ z ↦ P (θ, z)) hP_prod]
    _ ≤ D * ∫ θ : ℝ, 720 * 64 * (1 + R) ^ 3 * I_g ∂μ₀ :=
        mul_le_mul_of_nonneg_left (integral_mono_ae hP_prod.integral_prod_left
          (integrable_const _)
          ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun θ hθ ↦ (hslice θ hθ).2))) hD
    _ = 720 * 64 * (1 + R) ^ 3 * D * I_g := by rw [integral_const]; simp [μ₀]; ring

/-- Weighted $L^1$ gradient bound $\int \langle p \rangle^3 \|D(f^0 \circ V^{-1})\| \le
2 (1 + R)^3 \int \langle p \rangle^3 \|D f^0\|$ for a measure-preserving diffeomorphism
$V^{-1}$ with $\|V^{-1} w - w\| \le R$ and $\|D V^{-1}\| \le 2$. -/
lemma integral_jb_cube_fderiv_comp_le {V_inv : E3 × E3 → E3 × E3}
    (hcd : ContDiff ℝ 1 V_inv) (hmp : MeasurePreserving V_inv volume volume)
    {R : ℝ} (hR : 0 ≤ R) (hsub : ∀ w, ‖V_inv w - w‖ ≤ R)
    (hfd : ∀ w, ‖fderiv ℝ V_inv w‖ ≤ 2) {f₀ : E3 → E3 → ℝ}
    (hf₀_cd : ContDiff ℝ 1 (Function.uncurry f₀))
    (hf₀_int : Integrable (fun q : E3 × E3 ↦
      TauCeti.PDE.japaneseBracket q.2 ^ 3 * ‖fderiv ℝ (Function.uncurry f₀) q‖) volume) :
    let g : E3 × E3 → ℝ := fun z ↦ Function.uncurry f₀ (V_inv z)
    ContDiff ℝ 1 g ∧
      Integrable (fun w : E3 × E3 ↦
        TauCeti.PDE.japaneseBracket w.2 ^ 3 * ‖fderiv ℝ g w‖) volume ∧
      ∫ w : E3 × E3, TauCeti.PDE.japaneseBracket w.2 ^ 3 * ‖fderiv ℝ g w‖ ≤
        2 * (1 + R) ^ 3 * ∫ q : E3 × E3,
          TauCeti.PDE.japaneseBracket q.2 ^ 3 * ‖fderiv ℝ (Function.uncurry f₀) q‖ := by
  let g : E3 × E3 → ℝ := fun z ↦ Function.uncurry f₀ (V_inv z)
  have hg_cd : ContDiff ℝ 1 g := hf₀_cd.comp hcd
  let F : E3 × E3 → ℝ := fun q ↦
    TauCeti.PDE.japaneseBracket q.2 ^ 3 * ‖fderiv ℝ (Function.uncurry f₀) q‖
  have hF_cont : Continuous F :=
    ((TauCeti.PDE.contDiff_japaneseBracket.continuous.comp continuous_snd).pow 3).mul
      (hf₀_cd.continuous_fderiv one_ne_zero).norm
  have hF_comp_int : Integrable (fun w : E3 × E3 ↦ F (V_inv w)) volume :=
    (hmp.integrable_comp hF_cont.aestronglyMeasurable).mpr hf₀_int
  have hF_comp_eq : ∫ w : E3 × E3, F (V_inv w) = ∫ q : E3 × E3, F q := by
    rw [← integral_map hmp.measurable.aemeasurable
      (hmp.map_eq.symm ▸ hF_cont.aestronglyMeasurable), hmp.map_eq]
  have hpt : ∀ w : E3 × E3, TauCeti.PDE.japaneseBracket w.2 ^ 3 * ‖fderiv ℝ g w‖ ≤
      2 * (1 + R) ^ 3 * F (V_inv w) := fun w ↦ by
    have hjb : TauCeti.PDE.japaneseBracket w.2 ≤
        (1 + R) * TauCeti.PDE.japaneseBracket (V_inv w).2 :=
      (jb_le_one_add_norm_sub w.2 (V_inv w).2).trans (mul_le_mul_of_nonneg_right
        (by rw [norm_sub_rev, ← Prod.snd_sub]; linarith [norm_snd_le (V_inv w - w), hsub w])
        (TauCeti.PDE.japaneseBracket_nonneg _))
    have hpow := (pow_le_pow_left₀ (TauCeti.PDE.japaneseBracket_nonneg w.2) hjb 3).trans_eq
      (mul_pow _ _ _)
    have hder : ‖fderiv ℝ g w‖ ≤ 2 * ‖fderiv ℝ (Function.uncurry f₀) (V_inv w)‖ := by
      have hcomp := fderiv_comp w (hf₀_cd.differentiable one_ne_zero (V_inv w))
        (hcd.differentiable one_ne_zero w)
      change fderiv ℝ g w = _ at hcomp; rw [hcomp]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul_of_nonneg_left (hfd w) (norm_nonneg _)).trans_eq (mul_comm _ _))
    calc TauCeti.PDE.japaneseBracket w.2 ^ 3 * ‖fderiv ℝ g w‖
        ≤ ((1 + R) ^ 3 * TauCeti.PDE.japaneseBracket (V_inv w).2 ^ 3) *
            (2 * ‖fderiv ℝ (Function.uncurry f₀) (V_inv w)‖) :=
          mul_le_mul hpow hder (norm_nonneg _)
            (mul_nonneg (pow_nonneg (by linarith) 3)
              (pow_nonneg (TauCeti.PDE.japaneseBracket_nonneg _) 3))
      _ = 2 * (1 + R) ^ 3 * F (V_inv w) := by dsimp [F]; ring
  have hmeas : AEStronglyMeasurable
      (fun w : E3 × E3 ↦ TauCeti.PDE.japaneseBracket w.2 ^ 3 * ‖fderiv ℝ g w‖) volume :=
    ((TauCeti.PDE.contDiff_japaneseBracket.continuous.comp continuous_snd).pow 3).mul
      (hg_cd.continuous_fderiv one_ne_zero).norm |>.aestronglyMeasurable
  have hint := (hF_comp_int.const_mul (2 * (1 + R) ^ 3)).mono' hmeas (ae_of_all _ fun w ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (TauCeti.PDE.japaneseBracket_nonneg w.2) 3)
      (norm_nonneg _))]; exact hpt w)
  exact ⟨hg_cd, hint, (integral_mono hint (hF_comp_int.const_mul _) hpt).trans_eq
    (by rw [integral_const_mul, hF_comp_eq])⟩

end InterpNRWaveOp

end Papers.arxiv_2509_08072
