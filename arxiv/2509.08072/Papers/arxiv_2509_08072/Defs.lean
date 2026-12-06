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

public import PaperLib.Analysis.KineticTransport.RelativisticVelocity
public import PaperLib.Analysis.KineticTransport.VlasovPoisson
public import PaperLib.Analysis.ODE.NonautonomousFlow
public import PaperLib.Analysis.ParabolicCauchyRegularity.JapaneseBracketHolder
public import Mathlib.Analysis.InnerProductSpace.Calculus

import PaperLib.Analysis.KineticTransport.KernelInterpolation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Core Definitions and Basic Properties for the Short-Range Relativistic Vlasov System

Core definitions and foundational regularity, Lipschitz, and Liouville measure-preservation
properties in Lean with standard axioms for the 3D relativistic and non-relativistic Vlasov
equations with short-range interaction potentials ($1 < \alpha < 2$).

## Main declarations

- `ShortRangePotential`, `ShortRangeKernel`, `ShortRangePotential.shortRangeKernel`: short-range
  potentials ($1 < \alpha < 2$), induced singular force kernels, and smooth potential witness.
- `momentumAverage`, `selfForceField`, `norm_selfForceField_le`,
  `momentumAverage_eq_vlasovMacroscopicDensity`: macroscopic spatial density $\rho_h$ and
  self-consistent interaction force field $E_c(t, x) = \beta (\nabla w * \rho_{f_c})$.
- `IsDecayingForceField`, `IsSmallInitialData`: dispersive force-field decay and weighted $C^1$
  small-data hypotheses.
- `IsClassicalVlasovSol`, `isClassicalVlasovSol_zero`, `IsClassicalVlasovSol.zeroExtend`,
  `IsClassicalVlasovSol.clampExtend`: classical $C^1$ Vlasov solution predicate on
  $[0, \infty) \times \mathbb{R}^6$.
- `charVecField`, `charFlow`, `charX`, `charP`, `continuous_uncurry_charVecField`,
  `contDiff_charVecField`, `lipschitzWith_charVecField`: characteristic ODE vector field and flow.
- `freeFlow`, `freeFlowInv`, `freeFlow_freeFlowInv`, `freeFlowInv_freeFlow`,
  `measurePreserving_freeFlow`, `measurePreserving_freeFlowInv`, `finiteWaveOp`, `finiteWaveOpInv`,
  `limitingWaveOp`, `limitingWaveOpInv`, `scatteringProfile`: free flows and wave operators.

## Source correspondence

Specification file `relativistic_Vlasov_equation.tex`:
eqs. `(1.1)`--`(1.6)`, `(1.8)`, `(2.11)`, and `(3.1)`--`(3.6)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_08072

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace NNReal RealInnerProductSpace

/-! ### 1. Short-Range Potentials and Force Kernels -/

section Potentials

section PotentialDefs
variable (α C_w : ℝ) (w : EuclideanSpace ℝ (Fin 3) → ℝ)
  (K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))

/-- Short-range interaction potential $w : \mathbb{R}^3 \to \mathbb{R}$ with $1 < \alpha < 2$ and
$C_w > 0$: $w \in C^1(\mathbb{R}^3 \setminus \{0\})$ with $|w(x)| \le C_w \|x\|^{-\alpha}$ and
$\|\nabla w(x)\| \le C_w \|x\|^{-(\alpha+1)}$ for $x \ne 0$. -/
@[expose, nolint defsWithUnderscore] def ShortRangePotential : Prop :=
  1 < α ∧ α < 2 ∧ 0 < C_w ∧ ContDiffOn ℝ 1 w {0}ᶜ ∧ ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 →
    |w x| ≤ C_w * ‖x‖ ^ (-α) ∧ ‖gradient w x‖ ≤ C_w * ‖x‖ ^ (-(α + 1))

lemma ShortRangePotential_def : ShortRangePotential α C_w w = (1 < α ∧ α < 2 ∧ 0 < C_w ∧
    ContDiffOn ℝ 1 w {0}ᶜ ∧ ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 →
      |w x| ≤ C_w * ‖x‖ ^ (-α) ∧ ‖gradient w x‖ ≤ C_w * ‖x‖ ^ (-(α + 1))) := rfl

/-- Short-range singular vector kernel $K : \mathbb{R}^3 \to \mathbb{R}^3$ with $1 < \alpha < 2$
and $C_w > 0$: $K$ is measurable and $\|K(x)\| \le C_w \|x\|^{-(\alpha+1)}$ for $x \ne 0$. -/
@[expose, nolint defsWithUnderscore] def ShortRangeKernel : Prop :=
  1 < α ∧ α < 2 ∧ 0 < C_w ∧ Measurable K ∧
    ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 → ‖K x‖ ≤ C_w * ‖x‖ ^ (-(α + 1))

lemma ShortRangeKernel_def : ShortRangeKernel α C_w K = (1 < α ∧ α < 2 ∧ 0 < C_w ∧
    Measurable K ∧ ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 → ‖K x‖ ≤ C_w * ‖x‖ ^ (-(α + 1))) := rfl
end PotentialDefs

variable {α C_w : ℝ} {w : EuclideanSpace ℝ (Fin 3) → ℝ}
  {K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

@[grind =] lemma ShortRangePotential_iff :
    ShortRangePotential α C_w w ↔ 1 < α ∧ α < 2 ∧ 0 < C_w ∧ ContDiffOn ℝ 1 w {0}ᶜ ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 →
        |w x| ≤ C_w * ‖x‖ ^ (-α) ∧ ‖gradient w x‖ ≤ C_w * ‖x‖ ^ (-(α + 1)) := Iff.rfl

@[grind =] lemma ShortRangeKernel_iff :
    ShortRangeKernel α C_w K ↔ 1 < α ∧ α < 2 ∧ 0 < C_w ∧ Measurable K ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 → ‖K x‖ ≤ C_w * ‖x‖ ^ (-(α + 1)) := Iff.rfl

lemma ShortRangePotential.continuousOn_gradient (hw : ShortRangePotential α C_w w) :
    ContinuousOn (gradient w) {0}ᶜ :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.continuous.comp_continuousOn
    ((hw.2.2.2.1.continuousOn_fderivWithin isOpen_compl_singleton.uniqueDiffOn le_rfl).congr
      fun _ hx ↦ (fderivWithin_of_isOpen isOpen_compl_singleton hx).symm)

lemma ShortRangePotential.measurable_gradient (hw : ShortRangePotential α C_w w) :
    Measurable (gradient w) := by
  have hs : IsOpen ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) := isOpen_compl_singleton
  refine measurable_of_isOpen fun U hU ↦ ?_
  rw [show gradient w ⁻¹' U = ({0}ᶜ ∩ gradient w ⁻¹' U) ∪ ({0} ∩ gradient w ⁻¹' U) by
    ext x; by_cases hx : x = 0 <;> simp [hx]]
  refine IsOpen.measurableSet (isOpen_iff_mem_nhds.mpr fun x hx ↦ Filter.inter_mem
    (hs.mem_nhds hx.1) ((hw.continuousOn_gradient x hx.1).continuousAt (hs.mem_nhds hx.1)
      (hU.mem_nhds hx.2))) |>.union ?_
  rcases Set.subset_singleton_iff_eq.mp (Set.inter_subset_left (t := gradient w ⁻¹' U)) with
    h | h <;> rw [h]
  exacts [MeasurableSet.empty, MeasurableSet.singleton 0]

/-- Every `ShortRangePotential` induces a `ShortRangeKernel` via its gradient `gradient w`. -/
theorem ShortRangePotential.shortRangeKernel (hw : ShortRangePotential α C_w w) :
    ShortRangeKernel α C_w (gradient w) :=
  ⟨hw.1, hw.2.1, hw.2.2.1, hw.measurable_gradient, fun x hx ↦ (hw.2.2.2.2 x hx).2⟩

/-- Non-vacuity witness: $w_\alpha(x) = \langle x \rangle^{-\alpha}$ is a
`ShortRangePotential α α` for every $1 < \alpha < 2$. -/
theorem shortRangePotential_japaneseBracket_neg_rpow {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    ShortRangePotential α α (fun x : EuclideanSpace ℝ (Fin 3) ↦
      TauCeti.PDE.japaneseBracket x ^ (-α)) := by
  have hcd : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦
      TauCeti.PDE.japaneseBracket x ^ (-α)) := ContDiff.rpow
    TauCeti.PDE.contDiff_japaneseBracket contDiff_const
    fun x ↦ (TauCeti.PDE.japaneseBracket_pos x).ne'
  refine ⟨hα1, hα2, by linarith, (hcd.of_le (by simp)).contDiffOn, fun x hx ↦ ⟨?_, ?_⟩⟩
  · rw [abs_of_pos (Real.rpow_pos_of_pos (TauCeti.PDE.japaneseBracket_pos x) _)]
    exact (Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hx)
      (TauCeti.PDE.norm_le_japaneseBracket x) (by linarith)).trans <| by
        simpa using mul_le_mul_of_nonneg_right hα1.le (Real.rpow_nonneg (norm_nonneg x) _)
  · rw [(KineticTransport.hasGradientAt_japaneseBracket_neg_rpow α x).gradient]
    exact KineticTransport.norm_smoothPotentialGradKernel_le (by linarith) hx

end Potentials

/-! ### 2. Momentum Average and Self-Consistent Force Field -/

section ForceField

section ForceDefs
variable (h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
  (β : ℝ) (w : EuclideanSpace ℝ (Fin 3) → ℝ)
  (f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)

/-- Macroscopic spatial density $\rho_h(x) = \int_{\mathbb{R}^3} h(x, p)\,dp$. -/
@[expose, nolint defsWithUnderscore] def momentumAverage (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ p : EuclideanSpace ℝ (Fin 3), h x p

lemma momentumAverage_def : momentumAverage h = fun x ↦ ∫ p : EuclideanSpace ℝ (Fin 3), h x p := rfl
@[simp, grind =] lemma momentumAverage_apply (x : EuclideanSpace ℝ (Fin 3)) :
    momentumAverage h x = ∫ p : EuclideanSpace ℝ (Fin 3), h x p := rfl

section
open PaperLib.Analysis

/-- Bridge identifying `momentumAverage (f t)` with the canonical shared
`KineticTransport.vlasovMacroscopicDensity 3 f t`. -/
lemma momentumAverage_eq_vlasovMacroscopicDensity (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    momentumAverage (f t) x = KineticTransport.vlasovMacroscopicDensity 3 f t x := rfl

lemma vlasovMacroscopicDensity_eq_momentumAverage (t : ℝ) :
    KineticTransport.vlasovMacroscopicDensity 3 f t = momentumAverage (f t) := rfl

end

/-- Self-consistent interaction force field
$E(t, x) = \beta \int_{\mathbb{R}^3} \rho_{f(t)}(y) \nabla w(x - y)\,dy$. -/
@[expose, nolint defsWithUnderscore]
def selfForceField (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  β • ∫ y : EuclideanSpace ℝ (Fin 3), momentumAverage (f t) y • gradient w (x - y)

lemma selfForceField_def : selfForceField β w f = fun t x ↦
    β • ∫ y : EuclideanSpace ℝ (Fin 3), momentumAverage (f t) y • gradient w (x - y) := rfl
@[simp, grind =] lemma selfForceField_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    selfForceField β w f t x =
      β • ∫ y : EuclideanSpace ℝ (Fin 3), momentumAverage (f t) y • gradient w (x - y) := rfl
end ForceDefs

@[grind =] lemma momentumAverage_zero (x : EuclideanSpace ℝ (Fin 3)) :
    momentumAverage (fun _ _ ↦ 0) x = 0 := by simp
lemma momentumAverage_nonneg {h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hh : ∀ p, 0 ≤ h x p) : 0 ≤ momentumAverage h x :=
  integral_nonneg hh
@[grind =] lemma selfForceField_zero_coupling (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : selfForceField 0 w f t x = 0 := by simp

/-- $L^1 \cap L^\infty \to L^\infty$ force-field bound via `ShortRangeKernel` interpolation. -/
theorem norm_selfForceField_le {α C_w M_inf : ℝ} (β : ℝ) {w : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hw : ShortRangeKernel α C_w (gradient w))
    {f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ} {t : ℝ}
    (hρ_int : Integrable (momentumAverage (f t)))
    (hρ_bound : ∀ y, |momentumAverage (f t) y| ≤ M_inf) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖selfForceField β w f t x‖ ≤ |β| * (2 * C_w *
        max (3 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) / (2 - α)) 1) *
        (∫ y, |momentumAverage (f t) y|) ^ ((2 - α) / 3) * M_inf ^ ((α + 1) / 3) := by
  rw [selfForceField_apply, norm_smul, Real.norm_eq_abs]
  simpa [mul_assoc] using mul_le_mul_of_nonneg_left
    (KineticTransport.norm_integral_smul_kernel_sub_three_le (by linarith [hw.1] : 0 < α)
      hw.2.1 hw.2.2.1.le hw.2.2.2.1 hw.2.2.2.2 hρ_int hρ_bound x) (abs_nonneg β)

end ForceField

/-! ### 3. Decaying Force Fields and Small Initial Data -/

section Hypotheses

private lemma le_mul_rpow_neg_of_mul_le {a b c s η : ℝ} {n : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a ^ s * b ^ n * c ≤ η) : c ≤ η * a ^ (-s) * b ^ (-(n : ℝ)) := by
  rw [Real.rpow_neg ha.le, Real.rpow_neg hb.le, Real.rpow_natCast, mul_assoc, ← mul_inv,
    le_mul_inv_iff₀ (mul_pos (Real.rpow_pos_of_pos ha s) (pow_pos hb n))]
  simpa [mul_comm] using h

private lemma le_mul_rpow_neg_one {a c e η : ℝ} (ha : 0 < a) (h : a ^ e * c ≤ η) :
    c ≤ η * a ^ (-e) := by
  rw [Real.rpow_neg ha.le, le_mul_inv_iff₀ (Real.rpow_pos_of_pos ha e)]; simpa [mul_comm] using h

section HypDefs
variable (α η₀ : ℝ) (E : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
  (s η : ℝ) (f₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)

/-- Dispersive decay hypothesis for a time-dependent force field $E : \mathbb{R} \times
\mathbb{R}^3 \to \mathbb{R}^3$: continuity of $E$ and $\nabla_x E$, spatial $C^1$ regularity, and
$\sup_{t \ge 0} \bigl((1 + t)^{\alpha+1} \|E(t)\|_{L^\infty_x} +
(1 + t)^{\alpha+2} \|\nabla_x E(t)\|_{L^\infty_x}\bigr) \le \eta_0$. -/
@[expose, nolint defsWithUnderscore] def IsDecayingForceField : Prop :=
  Continuous (Function.uncurry E) ∧ (∀ t : ℝ, ContDiff ℝ 1 (E t)) ∧
    Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ fderiv ℝ (E q.1) q.2) ∧
    ∀ t : ℝ, 0 ≤ t → ∀ x y : EuclideanSpace ℝ (Fin 3),
      (1 + t) ^ (α + 1) * ‖E t x‖ + (1 + t) ^ (α + 2) * ‖fderiv ℝ (E t) y‖ ≤ η₀

lemma IsDecayingForceField_def : IsDecayingForceField α η₀ E =
    (Continuous (Function.uncurry E) ∧ (∀ t : ℝ, ContDiff ℝ 1 (E t)) ∧
      Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ fderiv ℝ (E q.1) q.2) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ x y : EuclideanSpace ℝ (Fin 3),
        (1 + t) ^ (α + 1) * ‖E t x‖ + (1 + t) ^ (α + 2) * ‖fderiv ℝ (E t) y‖ ≤ η₀) := rfl

/-- Weighted $C^1$ smallness condition on initial phase-space data
$f^0 : \mathbb{R}^3 \times \mathbb{R}^3 \to \mathbb{R}$: $f^0 \in C^1$, $f^0 \ge 0$, and
$\langle x \rangle^s \langle p \rangle^8 |f^0(x, p)| +
\langle x \rangle^s \langle p \rangle^9 \|D_{(x, p)} f^0(x, p)\| \le \eta$. -/
@[expose, nolint defsWithUnderscore] def IsSmallInitialData : Prop :=
  ContDiff ℝ 1 (Function.uncurry f₀) ∧ (∀ x p : EuclideanSpace ℝ (Fin 3), 0 ≤ f₀ x p) ∧
    ∀ x p : EuclideanSpace ℝ (Fin 3),
      TauCeti.PDE.japaneseBracket x ^ s * TauCeti.PDE.japaneseBracket p ^ 8 * |f₀ x p| +
        TauCeti.PDE.japaneseBracket x ^ s * TauCeti.PDE.japaneseBracket p ^ 9 *
          ‖fderiv ℝ (Function.uncurry f₀) (x, p)‖ ≤ η

lemma IsSmallInitialData_def : IsSmallInitialData s η f₀ =
    (ContDiff ℝ 1 (Function.uncurry f₀) ∧ (∀ x p : EuclideanSpace ℝ (Fin 3), 0 ≤ f₀ x p) ∧
      ∀ x p : EuclideanSpace ℝ (Fin 3),
        TauCeti.PDE.japaneseBracket x ^ s * TauCeti.PDE.japaneseBracket p ^ 8 * |f₀ x p| +
          TauCeti.PDE.japaneseBracket x ^ s * TauCeti.PDE.japaneseBracket p ^ 9 *
            ‖fderiv ℝ (Function.uncurry f₀) (x, p)‖ ≤ η) := rfl
end HypDefs

section DecayingFieldAPI
variable {α η₀ : ℝ} {E : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

@[grind =] lemma IsDecayingForceField_iff :
    IsDecayingForceField α η₀ E ↔ Continuous (Function.uncurry E) ∧
      (∀ t : ℝ, ContDiff ℝ 1 (E t)) ∧
      Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ fderiv ℝ (E q.1) q.2) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ x y : EuclideanSpace ℝ (Fin 3),
        (1 + t) ^ (α + 1) * ‖E t x‖ + (1 + t) ^ (α + 2) * ‖fderiv ℝ (E t) y‖ ≤ η₀ := Iff.rfl

lemma IsDecayingForceField.continuous (hE : IsDecayingForceField α η₀ E) :
    Continuous (Function.uncurry E) := hE.1
lemma IsDecayingForceField.contDiff (hE : IsDecayingForceField α η₀ E) (t : ℝ) :
    ContDiff ℝ 1 (E t) := hE.2.1 t
lemma IsDecayingForceField.continuous_fderiv (hE : IsDecayingForceField α η₀ E) :
    Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ fderiv ℝ (E q.1) q.2) := hE.2.2.1

lemma IsDecayingForceField.nonneg (hE : IsDecayingForceField α η₀ E) : 0 ≤ η₀ := by
  have h0 := hE.2.2.2 0 le_rfl 0 0; simp only [add_zero, Real.one_rpow, one_mul] at h0
  linarith [norm_nonneg (E 0 0), norm_nonneg (fderiv ℝ (E 0) 0)]

lemma IsDecayingForceField.norm_le (hE : IsDecayingForceField α η₀ E)
    {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin 3)) : ‖E t x‖ ≤ η₀ * (1 + t) ^ (-(α + 1)) :=
  le_mul_rpow_neg_one (by linarith) <| by
    linarith [hE.2.2.2 t ht x 0, mul_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ 1 + t) (α + 2))
      (norm_nonneg (fderiv ℝ (E t) 0))]

lemma IsDecayingForceField.norm_fderiv_le (hE : IsDecayingForceField α η₀ E)
    {t : ℝ} (ht : 0 ≤ t) (y : EuclideanSpace ℝ (Fin 3)) :
    ‖fderiv ℝ (E t) y‖ ≤ η₀ * (1 + t) ^ (-(α + 2)) :=
  le_mul_rpow_neg_one (by linarith) <| by
    linarith [hE.2.2.2 t ht 0 y, mul_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ 1 + t) (α + 1))
      (norm_nonneg (E t 0))]

lemma IsDecayingForceField.lipschitzWith (hα : -2 ≤ α) (hE : IsDecayingForceField α η₀ E)
    {t : ℝ} (ht : 0 ≤ t) : LipschitzWith η₀.toNNReal (E t) := by
  refine lipschitzWith_of_nnNorm_fderiv_le
    (fun y ↦ (hE.2.1 t).differentiable one_ne_zero y) fun y ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hE.nonneg]
  exact (hE.norm_fderiv_le ht y).trans (mul_le_of_le_one_right hE.nonneg
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)))
end DecayingFieldAPI

section SmallDataAPI
variable {s η : ℝ} {f₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}

@[grind =] lemma IsSmallInitialData_iff :
    IsSmallInitialData s η f₀ ↔ ContDiff ℝ 1 (Function.uncurry f₀) ∧
      (∀ x p : EuclideanSpace ℝ (Fin 3), 0 ≤ f₀ x p) ∧ ∀ x p : EuclideanSpace ℝ (Fin 3),
        TauCeti.PDE.japaneseBracket x ^ s * TauCeti.PDE.japaneseBracket p ^ 8 * |f₀ x p| +
          TauCeti.PDE.japaneseBracket x ^ s * TauCeti.PDE.japaneseBracket p ^ 9 *
            ‖fderiv ℝ (Function.uncurry f₀) (x, p)‖ ≤ η := Iff.rfl

lemma IsSmallInitialData.contDiff (hf₀ : IsSmallInitialData s η f₀) :
    ContDiff ℝ 1 (Function.uncurry f₀) := hf₀.1
lemma IsSmallInitialData.init_nonneg (hf₀ : IsSmallInitialData s η f₀)
    (x p : EuclideanSpace ℝ (Fin 3)) : 0 ≤ f₀ x p := hf₀.2.1 x p

lemma IsSmallInitialData.nonneg (hf₀ : IsSmallInitialData s η f₀) : 0 ≤ η := by
  have hjb := TauCeti.PDE.japaneseBracket_nonneg (0 : EuclideanSpace ℝ (Fin 3))
  linarith [hf₀.2.2 0 0,
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hjb s) (pow_nonneg hjb 8)) (abs_nonneg (f₀ 0 0)),
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hjb s) (pow_nonneg hjb 9))
      (norm_nonneg (fderiv ℝ (Function.uncurry f₀) (0, 0)))]

lemma IsSmallInitialData.abs_le (hf₀ : IsSmallInitialData s η f₀)
    (x p : EuclideanSpace ℝ (Fin 3)) : |f₀ x p| ≤
      η * TauCeti.PDE.japaneseBracket x ^ (-s) * TauCeti.PDE.japaneseBracket p ^ (-8 : ℝ) := by
  have hx := TauCeti.PDE.japaneseBracket_pos x; have hp := TauCeti.PDE.japaneseBracket_pos p
  exact_mod_cast le_mul_rpow_neg_of_mul_le (n := 8) hx hp <| by
    linarith [hf₀.2.2 x p, mul_nonneg (mul_nonneg (Real.rpow_nonneg hx.le s)
      (pow_nonneg hp.le 9)) (norm_nonneg (fderiv ℝ (Function.uncurry f₀) (x, p)))]

lemma IsSmallInitialData.norm_fderiv_le (hf₀ : IsSmallInitialData s η f₀)
    (x p : EuclideanSpace ℝ (Fin 3)) : ‖fderiv ℝ (Function.uncurry f₀) (x, p)‖ ≤
      η * TauCeti.PDE.japaneseBracket x ^ (-s) * TauCeti.PDE.japaneseBracket p ^ (-9 : ℝ) := by
  have hx := TauCeti.PDE.japaneseBracket_pos x; have hp := TauCeti.PDE.japaneseBracket_pos p
  exact_mod_cast le_mul_rpow_neg_of_mul_le (n := 9) hx hp <| by
    linarith [hf₀.2.2 x p, mul_nonneg (mul_nonneg (Real.rpow_nonneg hx.le s)
      (pow_nonneg hp.le 8)) (abs_nonneg (f₀ x p))]
end SmallDataAPI

end Hypotheses

/-! ### 4. Classical Solutions of the Relativistic Vlasov Equation -/

section ClassicalSolution

section VlasovDef
variable (c : WithTop ℝ) (β : ℝ) (w : EuclideanSpace ℝ (Fin 3) → ℝ)
  (f₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
  (f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)

/-- Classical $C^1$ global-in-time nonnegative solution $f : [0, \infty) \times \mathbb{R}^3 \times
\mathbb{R}^3 \to [0, \infty)$ to the relativistic ($1 \le c < \infty$) or non-relativistic
($c = \infty$) Vlasov equation with initial data $f^0$, coupling $\beta$, potential $w$, and
compact-time bounded $C^1_b$ self-consistent force field. -/
@[expose, nolint defsWithUnderscore] def IsClassicalVlasovSol : Prop :=
  (∀ x p, f 0 x p = f₀ x p) ∧
  (∀ t : ℝ, 0 ≤ t → ∀ x p : EuclideanSpace ℝ (Fin 3), 0 ≤ f t x p) ∧
  ContDiffOn ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ×
      EuclideanSpace ℝ (Fin 3) ↦ f q.1 q.2.1 q.2.2) (Set.Ici 0 ×ˢ Set.univ) ∧
    (∀ t : ℝ, 0 ≤ t → Integrable (Function.uncurry (f t))) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x, Integrable (f t x)) ∧
    ContinuousOn (Function.uncurry (selfForceField β w f)) (Set.Ici 0 ×ˢ Set.univ) ∧
    (∀ t : ℝ, 0 ≤ t → ContDiff ℝ 1 (selfForceField β w f t)) ∧
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ fderiv ℝ (selfForceField β w f q.1) q.2)
      (Set.Ici 0 ×ˢ Set.univ) ∧
    (∀ T : ℝ, 0 ≤ T → ∃ M L : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin 3),
      ‖selfForceField β w f t x‖ ≤ M ∧ ‖fderiv ℝ (selfForceField β w f t) x‖ ≤ L) ∧
    ∀ t : ℝ, 0 ≤ t → ∀ x p : EuclideanSpace ℝ (Fin 3),
      derivWithin (fun τ ↦ f τ x p) (Set.Ici 0) t +
        fderiv ℝ (fun y ↦ f t y p) x (KineticTransport.relativisticVelocity c p) +
        fderiv ℝ (fun u ↦ f t x u) p (selfForceField β w f t x) = 0

lemma IsClassicalVlasovSol_def : IsClassicalVlasovSol c β w f₀ f = ((∀ x p, f 0 x p = f₀ x p) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x p : EuclideanSpace ℝ (Fin 3), 0 ≤ f t x p) ∧
    ContDiffOn ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      f q.1 q.2.1 q.2.2) (Set.Ici 0 ×ˢ Set.univ) ∧
    (∀ t : ℝ, 0 ≤ t → Integrable (Function.uncurry (f t))) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x, Integrable (f t x)) ∧
    ContinuousOn (Function.uncurry (selfForceField β w f)) (Set.Ici 0 ×ˢ Set.univ) ∧
    (∀ t : ℝ, 0 ≤ t → ContDiff ℝ 1 (selfForceField β w f t)) ∧
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ fderiv ℝ (selfForceField β w f q.1) q.2)
      (Set.Ici 0 ×ˢ Set.univ) ∧
    (∀ T : ℝ, 0 ≤ T → ∃ M L : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin 3),
      ‖selfForceField β w f t x‖ ≤ M ∧ ‖fderiv ℝ (selfForceField β w f t) x‖ ≤ L) ∧
    ∀ t : ℝ, 0 ≤ t → ∀ x p : EuclideanSpace ℝ (Fin 3),
      derivWithin (fun τ ↦ f τ x p) (Set.Ici 0) t +
        fderiv ℝ (fun y ↦ f t y p) x (KineticTransport.relativisticVelocity c p) +
        fderiv ℝ (fun u ↦ f t x u) p (selfForceField β w f t x) = 0) := rfl
end VlasovDef

@[grind =] lemma IsClassicalVlasovSol_iff
    {c : WithTop ℝ} {β : ℝ} {w : EuclideanSpace ℝ (Fin 3) → ℝ}
    {f₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ} :
    IsClassicalVlasovSol c β w f₀ f ↔ (∀ x p, f 0 x p = f₀ x p) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x p : EuclideanSpace ℝ (Fin 3), 0 ≤ f t x p) ∧
      ContDiffOn ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        f q.1 q.2.1 q.2.2) (Set.Ici 0 ×ˢ Set.univ) ∧
      (∀ t : ℝ, 0 ≤ t → Integrable (Function.uncurry (f t))) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x, Integrable (f t x)) ∧
      ContinuousOn (Function.uncurry (selfForceField β w f)) (Set.Ici 0 ×ˢ Set.univ) ∧
      (∀ t : ℝ, 0 ≤ t → ContDiff ℝ 1 (selfForceField β w f t)) ∧
      ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ fderiv ℝ (selfForceField β w f q.1) q.2)
        (Set.Ici 0 ×ˢ Set.univ) ∧
      (∀ T : ℝ, 0 ≤ T → ∃ M L : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin 3),
        ‖selfForceField β w f t x‖ ≤ M ∧ ‖fderiv ℝ (selfForceField β w f t) x‖ ≤ L) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ x p : EuclideanSpace ℝ (Fin 3),
        derivWithin (fun τ ↦ f τ x p) (Set.Ici 0) t +
          fderiv ℝ (fun y ↦ f t y p) x (KineticTransport.relativisticVelocity c p) +
          fderiv ℝ (fun u ↦ f t x u) p (selfForceField β w f t x) = 0 := Iff.rfl

section VlasovAPI
variable {c : WithTop ℝ} {β : ℝ} {w : EuclideanSpace ℝ (Fin 3) → ℝ}
  {f₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
  {f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}

lemma IsClassicalVlasovSol.init_eq (hf : IsClassicalVlasovSol c β w f₀ f)
    (x p : EuclideanSpace ℝ (Fin 3)) : f 0 x p = f₀ x p := hf.1 x p
lemma IsClassicalVlasovSol.nonneg (hf : IsClassicalVlasovSol c β w f₀ f)
    {t : ℝ} (ht : 0 ≤ t) (x p : EuclideanSpace ℝ (Fin 3)) : 0 ≤ f t x p := hf.2.1 t ht x p
lemma IsClassicalVlasovSol.contDiffOn (hf : IsClassicalVlasovSol c β w f₀ f) :
    ContDiffOn ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      f q.1 q.2.1 q.2.2) (Set.Ici 0 ×ˢ Set.univ) := hf.2.2.1
lemma IsClassicalVlasovSol.differentiableWithinAt (hf : IsClassicalVlasovSol c β w f₀ f)
    {t : ℝ} (ht : 0 ≤ t) (x p : EuclideanSpace ℝ (Fin 3)) :
    DifferentiableWithinAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      f q.1 q.2.1 q.2.2) (Set.Ici 0 ×ˢ Set.univ) (t, x, p) :=
  (hf.contDiffOn.differentiableOn one_ne_zero) (t, x, p) ⟨ht, Set.mem_univ _⟩
lemma IsClassicalVlasovSol.integrable_uncurry (hf : IsClassicalVlasovSol c β w f₀ f)
    {t : ℝ} (ht : 0 ≤ t) : Integrable (Function.uncurry (f t)) := hf.2.2.2.1 t ht
lemma IsClassicalVlasovSol.integrable_mom (hf : IsClassicalVlasovSol c β w f₀ f)
    {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin 3)) :
    Integrable (f t x) := hf.2.2.2.2.1 t ht x
lemma IsClassicalVlasovSol.continuousOn_forceField (hf : IsClassicalVlasovSol c β w f₀ f) :
    ContinuousOn (Function.uncurry (selfForceField β w f)) (Set.Ici 0 ×ˢ Set.univ) :=
  hf.2.2.2.2.2.1
lemma IsClassicalVlasovSol.contDiff_forceField (hf : IsClassicalVlasovSol c β w f₀ f)
    {t : ℝ} (ht : 0 ≤ t) : ContDiff ℝ 1 (selfForceField β w f t) := hf.2.2.2.2.2.2.1 t ht
lemma IsClassicalVlasovSol.continuousOn_fderiv_forceField
    (hf : IsClassicalVlasovSol c β w f₀ f) :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ fderiv ℝ (selfForceField β w f q.1) q.2)
      (Set.Ici 0 ×ˢ Set.univ) :=
  hf.2.2.2.2.2.2.2.1
lemma IsClassicalVlasovSol.exists_forceField_bounds (hf : IsClassicalVlasovSol c β w f₀ f)
    {T : ℝ} (hT : 0 ≤ T) : ∃ M L : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin 3),
      ‖selfForceField β w f t x‖ ≤ M ∧ ‖fderiv ℝ (selfForceField β w f t) x‖ ≤ L :=
  hf.2.2.2.2.2.2.2.2.1 T hT
lemma IsClassicalVlasovSol.vlasov_eq (hf : IsClassicalVlasovSol c β w f₀ f)
    {t : ℝ} (ht : 0 ≤ t) (x p : EuclideanSpace ℝ (Fin 3)) :
    derivWithin (fun τ ↦ f τ x p) (Set.Ici 0) t +
      fderiv ℝ (fun y ↦ f t y p) x (KineticTransport.relativisticVelocity c p) +
      fderiv ℝ (fun u ↦ f t x u) p (selfForceField β w f t x) = 0 :=
  hf.2.2.2.2.2.2.2.2.2 t ht x p

private lemma IsClassicalVlasovSol.congr_nonneg
    {g : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : IsClassicalVlasovSol c β w f₀ f) (heq : ∀ t : ℝ, 0 ≤ t → ∀ x p, g t x p = f t x p) :
    IsClassicalVlasovSol c β w f₀ g := by
  have hg_slice : ∀ t : ℝ, 0 ≤ t → g t = f t := fun t ht ↦ funext₂ fun x p ↦ heq t ht x p
  have hg_E : ∀ t : ℝ, 0 ≤ t → selfForceField β w g t = selfForceField β w f t := fun t ht ↦ by
    ext x i; simp [selfForceField_apply, momentumAverage_apply, hg_slice t ht]
  refine ⟨fun x p ↦ by rw [heq 0 le_rfl x p, hf.init_eq],
    fun t ht x p ↦ by rw [heq t ht x p]; exact hf.nonneg ht x p,
    hf.contDiffOn.congr fun q hq ↦ heq q.1 hq.1 q.2.1 q.2.2,
    fun t ht ↦ by rw [hg_slice t ht]; exact hf.integrable_uncurry ht,
    fun t ht x ↦ by rw [hg_slice t ht]; exact hf.integrable_mom ht x,
    hf.continuousOn_forceField.congr fun q hq ↦ by
      simpa [Function.uncurry] using congrFun (hg_E q.1 hq.1) q.2,
    fun t ht ↦ by rw [hg_E t ht]; exact hf.contDiff_forceField ht,
    hf.continuousOn_fderiv_forceField.congr fun q hq ↦ by rw [hg_E q.1 hq.1],
    fun T hT ↦ let ⟨M, L, hML⟩ := hf.exists_forceField_bounds hT
      ⟨M, L, fun t ht x ↦ by rw [hg_E t ht.1]; exact hML t ht x⟩,
    fun t ht x p ↦ ?_⟩
  have hdt : derivWithin (fun τ ↦ g τ x p) (Set.Ici 0) t =
      derivWithin (fun τ ↦ f τ x p) (Set.Ici 0) t :=
    derivWithin_congr (fun τ hτ ↦ heq τ hτ x p) (heq t ht x p)
  rw [hdt, hg_slice t ht, hg_E t ht]
  exact hf.vlasov_eq ht x p

/-- The zero-extension `t ↦ if 0 ≤ t then f t x p else 0` of any classical Vlasov solution on
$[0, \infty)$ remains a classical Vlasov solution. -/
theorem IsClassicalVlasovSol.zeroExtend (hf : IsClassicalVlasovSol c β w f₀ f) :
    IsClassicalVlasovSol c β w f₀ (fun t x p ↦ if 0 ≤ t then f t x p else 0) :=
  hf.congr_nonneg fun _ ht _ _ ↦ by simp [ht]

/-- The clamped extension `t ↦ f (max t 0) x p` of any classical Vlasov solution on $[0, \infty)$
remains a classical Vlasov solution. -/
theorem IsClassicalVlasovSol.clampExtend (hf : IsClassicalVlasovSol c β w f₀ f) :
    IsClassicalVlasovSol c β w f₀ (fun t x p ↦ f (max t 0) x p) :=
  hf.congr_nonneg fun _ ht _ _ ↦ by rw [max_eq_left ht]
end VlasovAPI

/-- Trivial zero solution witness for `IsClassicalVlasovSol`. -/
theorem isClassicalVlasovSol_zero (c : WithTop ℝ) (β : ℝ) (w : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsClassicalVlasovSol c β w (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) := by
  have hE : selfForceField β w (fun _ _ _ ↦ 0) = fun _ _ ↦ 0 := by
    ext t x i; simp [selfForceField_apply, momentumAverage_apply]
  have hfd : (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      fderiv ℝ (selfForceField β w (fun _ _ _ ↦ 0) q.1) q.2) = fun _ ↦ 0 := by
    ext q v; simp [hE]
  exact ⟨fun _ _ ↦ rfl, fun _ _ _ _ ↦ le_rfl, contDiffOn_const,
    fun _ _ ↦ integrable_zero _ _ _, fun _ _ _ ↦ integrable_zero _ _ _,
    hE ▸ continuousOn_const, fun _ _ ↦ hE ▸ contDiff_const,
    hfd ▸ continuousOn_const, fun _ _ ↦ ⟨0, 0, fun _ _ _ ↦ ⟨by simp, by simp [hE]⟩⟩,
    fun _ _ _ _ ↦ by simp⟩

end ClassicalSolution

/-! ### 5. Characteristic Vector Field and Global Characteristic Flow -/

section Characteristics

variable (c : WithTop ℝ) (E : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))

/-- Nonautonomous characteristic ODE vector field on $\mathbb{R}^3 \times \mathbb{R}^3$:
$(s, (x, p)) \mapsto \bigl(v_c(p), E(\max(s, 0), x)\bigr)$. -/
@[expose, nolint defsWithUnderscore]
def charVecField (s : ℝ) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (KineticTransport.relativisticVelocity c z.2, E (max s 0) z.1)

lemma charVecField_def : charVecField c E =
    fun s z ↦ (KineticTransport.relativisticVelocity c z.2, E (max s 0) z.1) := rfl
@[simp, grind =] lemma charVecField_apply (s : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    charVecField c E s z = (KineticTransport.relativisticVelocity c z.2, E (max s 0) z.1) := rfl

/-- Global phase-space characteristic flow $\Xi_c(s, t, x, p)$ evaluated at time $s$ with
initial condition $\Xi_c(t, t, x, p) = (x, p)$. -/
@[expose, nolint defsWithUnderscore] def charFlow (s t : ℝ) (x p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  ODE.nonautFlowGlobal (charVecField c E) t (x, p) s

/-- Spatial component $\mathcal{X}_c(s, t, x, p)$ of the global characteristic flow. -/
@[expose, nolint defsWithUnderscore]
def charX (s t : ℝ) (x p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (charFlow c E s t x p).1

/-- Momentum component $\mathcal{P}_c(s, t, x, p)$ of the global characteristic flow. -/
@[expose, nolint defsWithUnderscore]
def charP (s t : ℝ) (x p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (charFlow c E s t x p).2

section CharAPI
variable (s t : ℝ) (x p : EuclideanSpace ℝ (Fin 3))
lemma charFlow_def :
    charFlow c E s t x p = ODE.nonautFlowGlobal (charVecField c E) t (x, p) s := rfl
lemma charX_def : charX c E s t x p = (charFlow c E s t x p).1 := rfl
lemma charP_def : charP c E s t x p = (charFlow c E s t x p).2 := rfl
@[simp, grind =] lemma charFlow_apply :
    charFlow c E s t x p = ODE.nonautFlowGlobal (charVecField c E) t (x, p) s := rfl
@[simp, grind =] lemma charX_apply : charX c E s t x p = (charFlow c E s t x p).1 := rfl
@[simp, grind =] lemma charP_apply : charP c E s t x p = (charFlow c E s t x p).2 := rfl
@[grind =] lemma charFlow_init :
    charFlow c E t t x p = (x, p) := ODE.nonautFlowGlobal_init (charVecField c E) t (x, p)
@[grind =] lemma charX_init : charX c E t t x p = x := by simp
@[grind =] lemma charP_init : charP c E t t x p = p := by simp
end CharAPI

private lemma norm_relativisticJacobian_le_inv_lorentzFactor
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : WithTop ℝ) (p : E) :
    ‖KineticTransport.relativisticJacobian c p‖ ≤ (KineticTransport.lorentzFactor c p)⁻¹ := by
  set γ := KineticTransport.lorentzFactor c p; set a := KineticTransport.invSpeedSq c
  have hγ_pos : 0 < γ := KineticTransport.lorentzFactor_pos c p
  have ha_nn : 0 ≤ a := KineticTransport.invSpeedSq_nonneg c
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hγ_pos.le) fun h ↦ ?_
  rw [KineticTransport.relativisticJacobian_apply]
  have hsq : ‖γ⁻¹ • h - (a / γ ^ 3 * ⟪p, h⟫) • p‖ ^ 2 ≤ (γ⁻¹ * ‖h‖) ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hγ_pos.le),
      Real.norm_eq_abs, inner_smul_left, inner_smul_right, conj_trivial]
    have hcoeff : 0 ≤ a / γ ^ 6 * (2 + a * ‖p‖ ^ 2) * ⟪h, p⟫ ^ 2 := by positivity
    have hid : (γ⁻¹ * ‖h‖) ^ 2 - 2 * (γ⁻¹ * (a / γ ^ 3 * ⟪p, h⟫ * ⟪h, p⟫)) +
        (|a / γ ^ 3 * ⟪p, h⟫| * ‖p‖) ^ 2 =
        (γ⁻¹ * ‖h‖) ^ 2 - a / γ ^ 6 * (2 + a * ‖p‖ ^ 2) * ⟪h, p⟫ ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs, real_inner_comm h p]; field_simp [hγ_pos.ne']
      linear_combination -2 * a * ⟪h, p⟫ ^ 2 * KineticTransport.lorentzFactor_sq c p
    linarith
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

private lemma lipschitzWith_relativisticVelocity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : WithTop ℝ) :
    LipschitzWith 1 (KineticTransport.relativisticVelocity (E := E) c) := by
  refine lipschitzWith_of_nnNorm_fderiv_le (fun p ↦
    (KineticTransport.contDiff_relativisticVelocity c).differentiable (by simp) p) fun p ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one,
    (KineticTransport.hasFDerivAt_relativisticVelocity c p).fderiv]
  exact (norm_relativisticJacobian_le_inv_lorentzFactor c p).trans
    (inv_le_one_of_one_le₀ (KineticTransport.one_le_lorentzFactor c p))

/-- Joint continuity of `(s, z) ↦ charVecField c E s z` from joint continuity of `E` on
$[0, \infty) \times \mathbb{R}^3$. -/
theorem continuous_uncurry_charVecField
    {E : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hE : ContinuousOn (Function.uncurry E) (Set.Ici 0 ×ˢ Set.univ)) :
    Continuous (Function.uncurry (charVecField c E)) :=
  ((KineticTransport.contDiff_relativisticVelocity c).continuous.comp continuous_snd.snd).prodMk
    (hE.comp_continuous ((continuous_fst.max continuous_const).prodMk continuous_snd.fst)
      fun q ↦ ⟨le_max_right q.1 0, Set.mem_univ _⟩)

/-- Spatial smoothness `ContDiff ℝ n (charVecField c E s)` for every `s : ℝ`. -/
theorem contDiff_charVecField {E : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {n : ℕ∞} (hE : ∀ t : ℝ, 0 ≤ t → ContDiff ℝ n (E t)) (s : ℝ) :
    ContDiff ℝ n (charVecField c E s) :=
  ((KineticTransport.contDiff_relativisticVelocity c).of_le (by simp)).comp contDiff_snd
    |>.prodMk ((hE (max s 0) (le_max_right s 0)).comp contDiff_fst)

/-- Spatial global Lipschitz bound `LipschitzWith (max 1 K) (charVecField c E s)`. -/
theorem lipschitzWith_charVecField {E : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {K : ℝ≥0} (hE : ∀ t : ℝ, 0 ≤ t → LipschitzWith K (E t)) (s : ℝ) :
    LipschitzWith (max 1 K) (charVecField c E s) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [Prod.dist_eq, Prod.dist_eq, max_le_iff]
  exact ⟨(lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_relativisticVelocity c) z₁.2 z₂.2).trans
      (mul_le_mul (by exact_mod_cast le_max_left 1 K) (le_max_right _ _) dist_nonneg
        (NNReal.coe_nonneg _)),
    (lipschitzWith_iff_dist_le_mul.mp (hE (max s 0) (le_max_right s 0)) z₁.1 z₂.1).trans
      (mul_le_mul (by exact_mod_cast le_max_right 1 K) (le_max_left _ _) dist_nonneg
        (NNReal.coe_nonneg _))⟩

lemma IsDecayingForceField.lipschitzWith_charVecField {α η₀ : ℝ} (hα : -2 ≤ α)
    {E : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hE : IsDecayingForceField α η₀ E) (s : ℝ) :
    LipschitzWith (max 1 η₀.toNNReal) (charVecField c E s) :=
  Papers.arxiv_2509_08072.lipschitzWith_charVecField c (fun _ ht ↦ hE.lipschitzWith hα ht) s

end Characteristics

/-! ### 6. Free Flow, Classical Wave Operators, and Scattering Profile -/

section WaveOperators

variable (c : WithTop ℝ)

/-- Forward relativistic free flow $\Phi_c^{\mathrm{free}}(t)(x, p) = (x + t v_c(p), p)$,
defined via `MeasureTheory.kineticFlow`. -/
@[expose, nolint defsWithUnderscore]
def freeFlow (t : ℝ) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  MeasureTheory.kineticFlow (KineticTransport.relativisticVelocity c) t z

/-- Backward relativistic free flow $\Phi_c^{\mathrm{free}}(t)^{-1}(x, p) =
(x - t v_c(p), p)$, defined via `MeasureTheory.kineticFlow` at time `-t`. -/
@[expose, nolint defsWithUnderscore]
def freeFlowInv (t : ℝ) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  MeasureTheory.kineticFlow (KineticTransport.relativisticVelocity c) (-t) z

section FreeFlowAPI
variable (t : ℝ) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
lemma freeFlow_eq_kineticFlow :
    freeFlow c t = MeasureTheory.kineticFlow (KineticTransport.relativisticVelocity c) t := rfl
lemma freeFlowInv_eq_kineticFlow :
    freeFlowInv c t =
      MeasureTheory.kineticFlow (KineticTransport.relativisticVelocity c) (-t) := rfl
lemma freeFlow_def :
    freeFlow c t = fun z ↦ (z.1 + t • KineticTransport.relativisticVelocity c z.2, z.2) := rfl
lemma freeFlowInv_def :
    freeFlowInv c t = fun z ↦ (z.1 - t • KineticTransport.relativisticVelocity c z.2, z.2) := by
  ext ⟨x, p⟩ <;> simp [freeFlowInv, sub_eq_add_neg]
@[simp, grind =] lemma freeFlow_apply :
    freeFlow c t z = (z.1 + t • KineticTransport.relativisticVelocity c z.2, z.2) := rfl
@[simp, grind =] lemma freeFlowInv_apply :
    freeFlowInv c t z = (z.1 - t • KineticTransport.relativisticVelocity c z.2, z.2) := by
  cases z; simp [freeFlowInv, sub_eq_add_neg]
@[grind =] lemma freeFlow_zero : freeFlow c 0 z = z := by ext <;> simp
@[grind =] lemma freeFlowInv_zero : freeFlowInv c 0 z = z := by ext <;> simp
lemma freeFlowInv_eq_freeFlow_neg :
    freeFlowInv c t z = freeFlow c (-t) z := rfl
@[grind =] theorem freeFlow_freeFlowInv :
    freeFlow c t (freeFlowInv c t z) = z := by ext <;> simp
@[grind =] theorem freeFlowInv_freeFlow :
    freeFlowInv c t (freeFlow c t z) = z := by ext <;> simp
end FreeFlowAPI

lemma freeFlow_add (s t : ℝ) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    freeFlow c (s + t) z = freeFlow c s (freeFlow c t z) := by ext <;> simp [add_smul]; abel

/-- Volume preservation (Liouville property) of the forward free flow `freeFlow c t` on
$\mathbb{R}^3 \times \mathbb{R}^3$. -/
theorem measurePreserving_freeFlow (t : ℝ) : MeasurePreserving (freeFlow c t) volume volume := by
  rw [Measure.volume_eq_prod]
  exact MeasureTheory.measurePreserving_kineticFlow
    (KineticTransport.contDiff_relativisticVelocity c).continuous.measurable t

/-- Volume preservation (Liouville property) of the backward free flow `freeFlowInv c t` on
$\mathbb{R}^3 \times \mathbb{R}^3$. -/
theorem measurePreserving_freeFlowInv (t : ℝ) :
    MeasurePreserving (freeFlowInv c t) volume volume :=
  measurePreserving_freeFlow c (-t)

variable (E : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))

/-- Finite-time classical wave operator
$\mathcal{W}_c(t) = \Phi_c^{\mathrm{free}}(t)^{-1} \circ \Phi_c(t)$. -/
@[expose, nolint defsWithUnderscore]
def finiteWaveOp (t : ℝ) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  freeFlowInv c t (charFlow c E t 0 z.1 z.2)

/-- Inverse finite-time classical wave operator
$\mathcal{W}_c(t)^{-1} = \Phi_c(t)^{-1} \circ \Phi_c^{\mathrm{free}}(t)$. -/
@[expose, nolint defsWithUnderscore]
def finiteWaveOpInv (t : ℝ) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  charFlow c E 0 t (freeFlow c t z).1 (freeFlow c t z).2

section FiniteWaveOpAPI
variable (t : ℝ) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
lemma finiteWaveOp_def :
    finiteWaveOp c E t = fun z ↦ freeFlowInv c t (charFlow c E t 0 z.1 z.2) := rfl
lemma finiteWaveOpInv_def : finiteWaveOpInv c E t =
    fun z ↦ charFlow c E 0 t (freeFlow c t z).1 (freeFlow c t z).2 := rfl
@[simp, grind =] lemma finiteWaveOp_apply :
    finiteWaveOp c E t z = freeFlowInv c t (charFlow c E t 0 z.1 z.2) := rfl
@[simp, grind =] lemma finiteWaveOpInv_apply :
    finiteWaveOpInv c E t z = charFlow c E 0 t (freeFlow c t z).1 (freeFlow c t z).2 := rfl
@[grind =] lemma finiteWaveOp_zero : finiteWaveOp c E 0 z = z := by simp
@[grind =] lemma finiteWaveOpInv_zero : finiteWaveOpInv c E 0 z = z := by simp
end FiniteWaveOpAPI

/-- Limiting classical wave operator $\mathcal{W}_c^+(x, p) = (\mathcal{X}_c^+(x, p),
\mathcal{P}_c^+(x, p))$ defined via improper Bochner integrals on $(0, \infty)$. -/
@[expose, nolint defsWithUnderscore]
def limitingWaveOp (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (z.1 - ∫ τ in Set.Ioi (0 : ℝ), τ • KineticTransport.relativisticJacobian c
      (charP c E τ 0 z.1 z.2) (E τ (charX c E τ 0 z.1 z.2)),
   z.2 + ∫ τ in Set.Ioi (0 : ℝ), E τ (charX c E τ 0 z.1 z.2))

/-- Inverse limiting classical wave operator $(\mathcal{W}_c^+)^{-1}$ via `Function.invFun`. -/
@[expose, nolint defsWithUnderscore]
def limitingWaveOpInv : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  Function.invFun (limitingWaveOp c E)

/-- Asymptotic scattering state $f_c^+(x, p) = f^0\bigl((\mathcal{W}_c^+)^{-1}(x, p)\bigr)$. -/
@[expose, nolint defsWithUnderscore]
def scatteringProfile (f₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  f₀ (limitingWaveOpInv c E z).1 (limitingWaveOpInv c E z).2

lemma limitingWaveOp_def : limitingWaveOp c E = fun z ↦
    (z.1 - ∫ τ in Set.Ioi (0 : ℝ), τ • KineticTransport.relativisticJacobian c
        (charP c E τ 0 z.1 z.2) (E τ (charX c E τ 0 z.1 z.2)),
     z.2 + ∫ τ in Set.Ioi (0 : ℝ), E τ (charX c E τ 0 z.1 z.2)) := rfl
lemma limitingWaveOpInv_def : limitingWaveOpInv c E = Function.invFun (limitingWaveOp c E) := rfl

section LimitingWaveOpAPI
variable (f₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
  (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
lemma scatteringProfile_def :
    scatteringProfile c E f₀ = fun z ↦ f₀ (limitingWaveOpInv c E z).1 (limitingWaveOpInv c E z).2 :=
  rfl
@[simp, grind =] lemma limitingWaveOp_apply : limitingWaveOp c E z =
    (z.1 - ∫ τ in Set.Ioi (0 : ℝ), τ • KineticTransport.relativisticJacobian c
        (charP c E τ 0 z.1 z.2) (E τ (charX c E τ 0 z.1 z.2)),
     z.2 + ∫ τ in Set.Ioi (0 : ℝ), E τ (charX c E τ 0 z.1 z.2)) := rfl
@[simp, grind =] lemma limitingWaveOpInv_apply :
    limitingWaveOpInv c E z = Function.invFun (limitingWaveOp c E) z := rfl
@[simp, grind =] lemma scatteringProfile_apply :
    scatteringProfile c E f₀ z = f₀ (limitingWaveOpInv c E z).1 (limitingWaveOpInv c E z).2 := rfl
end LimitingWaveOpAPI

end WaveOperators

end Papers.arxiv_2509_08072
