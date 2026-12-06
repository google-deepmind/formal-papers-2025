module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Paulo Henrique Foganholo Biazetto,
Mirko Fiacchini, Christophe Prieur, and Gustavo Artur de Andrade, "Imitation Learning with
Safety and L2 Stability Certificates for Boundary Control of Reaction-Diffusion PDEs",
arXiv:2511.11997 (v1), https://arxiv.org/abs/2511.11997. Original paper copyright (c) 2025
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
Section 5). Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See
README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.Sets.Opens
public import Papers.arxiv_2511_11997.IntervalSobolev
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Sturm–Liouville Operators, Boundary Lifting, and Modal Truncation

This module formalizes the functional-analytic and PDE foundations for boundary control of
one-dimensional linear reaction–diffusion equations from Sections 2 and 3 of
Paulo Henrique F. Biazetto, Mirko Fiacchini, Christophe Prieur, and Gustavo Artur de Andrade,
*Imitation Learning with Safety and $L^2$ Stability Certificates for Boundary Control of
Reaction–Diffusion PDEs* (`arXiv:2511.11997v1`), proved in Lean under standard Lean axioms.

## Main declarations

- **Hilbert space $L^2(0, 1)$ and Sobolev spaces $H^1(0, 1), H^2(0, 1)$**:
  - `Papers.«arxiv-2511.11997».unitIntervalMeasure`, `Papers.«arxiv-2511.11997».L2UnitInterval`,
    `Papers.«arxiv-2511.11997».inner_toLp_unitIntervalMeasure`.
  - `Papers.«arxiv-2511.11997».IntervalDomain01`, `Papers.«arxiv-2511.11997».IntervalH1`,
    `Papers.«arxiv-2511.11997».IntervalH2`, `h2ValLp`, `h2ValRep`, `h2Deriv`, `h2DerivRep`,
    `h2SecondDeriv`, `h2OfContDiffOn`.
- **Sobolev $H^2(0, 1)$ Sturm–Liouville operators and symmetry**:
  - `Papers.«arxiv-2511.11997».sturmLiouvilleOp`: differential expression $-(p f')'$.
  - `Papers.«arxiv-2511.11997».sturmLiouvilleOpH2`: bounded-on-$H^2(0, 1)$ operator
    $\mathcal{A} : H^2(0, 1) \to L^2(0, 1)$.
  - `Papers.«arxiv-2511.11997».InSturmLiouvilleDomain`: separated homogeneous boundary conditions
    $\cos\theta_0\,f(0) - \sin\theta_0\,f'(0) = 0$ and
    $\cos\theta_1\,f(1) + \sin\theta_1\,f'(1) = 0$ on $H^2(0, 1)$.
  - `Papers.«arxiv-2511.11997».sturmLiouvilleOpH2_inner_symm`,
    `Papers.«arxiv-2511.11997».sturmLiouvilleOpH2_eigenfun_orthogonal`: self-adjointness and
    eigenfunction orthogonality on the $H^2(0, 1)$ domain.
- **Reaction–diffusion PDE and boundary lifting**:
  - `Papers.«arxiv-2511.11997».IsReactionDiffusionSol`: solutions of
    $z_t = (p z_x)_x + q_c z$ for $t \in [0, \infty), x \in [0, 1]$ with $z_x(t, 0) = 0$ and
    $z(t, 1) = u(t)$.
  - `Papers.«arxiv-2511.11997».liftedState`, `liftingForcing`, `IsHomogeneousLiftedSol`,
    `counterexample_remark_b_conditions`, `isHomogeneousLiftedSol_liftedState`.
- **System operator, modal ODEs for all $t \ge 0$, and truncation**:
  - `Papers.«arxiv-2511.11997».InSystemDomain`: Neumann–Dirichlet $H^2(0, 1)$ domain
    $f'(0) = 0,\,f(1) = 0$.
  - `Papers.«arxiv-2511.11997».sturmLiouvilleOpH2_quadForm_eq`,
    `Papers.«arxiv-2511.11997».sturmLiouvilleOpH2_quadForm_nonneg`.
  - `Papers.«arxiv-2511.11997».hasDerivWithinAt_liftedModalCoeff`,
    `Papers.«arxiv-2511.11997».hasDerivWithinAt_modalCoeff_of_isReactionDiffusionSol`:
    modal ODEs for all $t \ge 0$ (including $t = 0$).
  - `Papers.«arxiv-2511.11997».truncStateMatrix`, `truncInputMatrix`,
    `hasDerivWithinAt_truncModalVec`, `hasDerivAt_truncModalVec`.

## Source correspondence

- Section 2 (Def. 1, Eq. (1), lines 195–227): `unitIntervalMeasure`, `L2UnitInterval`,
  `IntervalH2`, `sturmLiouvilleOpH2`, `InSturmLiouvilleDomain`, `sturmLiouvilleOpH2_inner_symm`,
  `sturmLiouvilleOpH2_eigenfun_orthogonal`.
- Section 3.A (Eqs. (2)–(5), Remark 1, lines 272–309): `IsReactionDiffusionSol`, `liftedState`,
  `liftingForcing`, `IsHomogeneousLiftedSol`, `counterexample_remark_b_conditions`,
  `isHomogeneousLiftedSol_liftedState`.
- Section 3.B–3.C (Eqs. (6)–(9), lines 313–509): `InSystemDomain`,
  `inSystemDomain_iff_inSturmLiouvilleDomain`, `sturmLiouvilleOpH2_quadForm_eq`,
  `sturmLiouvilleOpH2_quadForm_nonneg`, `hasDerivWithinAt_liftedModalCoeff`,
  `modalControlCoeff`, `modalControlCoeff_eq_boundary`,
  `hasDerivWithinAt_modalCoeff_of_lifted`, `hasDerivWithinAt_modalCoeff_of_isReactionDiffusionSol`,
  `truncStateMatrix`, `truncInputMatrix`, `hasDerivWithinAt_truncModalVec`.

## Formalization notes

- **Boundary lifting condition at $x = 0$ (Remark 1, `main.tex` lines 306–308 of
  `arXiv:2511.11997v1`)**: Remark 1 states that $b$ should satisfy $b(0) = 0$ and $b(1) = -1$ to
  make the lifted boundary conditions $w_x(t, 0) = 0$ and $w(t, 1) = 0$ homogeneous. Because
  $w_x(t, 0) = z_x(t, 0) + b'(0) u(t)$ with $z_x(t, 0) = 0$, homogeneity at $x = 0$ for nonzero
  control inputs requires the Neumann condition $b'(0) = 0$ rather than $b(0) = 0$ (as satisfied
  by $b(x) = -x^2$ in Section 5). Witnessed by `counterexample_remark_b_conditions` using
  $b(x) = -x$ and repaired in `isHomogeneousLiftedSol_liftedState`.
-/

public section

namespace Papers.arxiv_2511_11997

open MeasureTheory Set intervalIntegral
open scoped Real Interval Matrix ENNReal

/-! ### Sturm–Liouville operator on $H^2(0, 1)$ and formal self-adjointness -/

/-- The Sturm–Liouville differential expression $\mathcal{A}f(x) = -(p(x) f'(x))'$. -/
noncomputable def sturmLiouvilleOp (p f : ℝ → ℝ) : ℝ → ℝ :=
  fun x ↦ -deriv (fun y ↦ p y * deriv f y) x

theorem sturmLiouvilleOp_def (p f : ℝ → ℝ) :
    sturmLiouvilleOp p f = fun x ↦ -deriv (fun y ↦ p y * deriv f y) x := by rfl

@[simp, grind =]
theorem sturmLiouvilleOp_apply (p f : ℝ → ℝ) (x : ℝ) :
    sturmLiouvilleOp p f x = -deriv (fun y ↦ p y * deriv f y) x := by rfl

/-- Pointwise representative of $\mathcal{A}u = -(p u')' = -(p' u' + p u'')$ for
$u \in H^2(0, 1)$. -/
noncomputable def sturmLiouvilleOpH2Fun (p : ℝ → ℝ) (u : IntervalH2) (x : ℝ) : ℝ :=
  -(deriv p x * h2DerivRep u (projIcc 0 1 zero_le_one x) + p x * h2SecondDeriv u x)

theorem memLp_sturmLiouvilleOpH2Fun {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p) (u : IntervalH2) :
    MemLp (sturmLiouvilleOpH2Fun p u) 2 unitIntervalMeasure := by
  have hc1 : Continuous (fun x ↦
      deriv p x * h2DerivRep u (projIcc 0 1 zero_le_one x)) :=
    hp.continuous_deriv_one.mul ((h2DerivRep u).continuous.comp continuous_projIcc)
  have hm1 : MemLp (fun x ↦ deriv p x * h2DerivRep u (projIcc 0 1 zero_le_one x)) 2
      unitIntervalMeasure := by
    rw [unitIntervalMeasure_def, memLp_two_iff_integrable_sq hc1.aestronglyMeasurable]
    exact (hc1.pow 2).integrableOn_Icc
  obtain ⟨Mp, hMp⟩ := isCompact_Icc.bddAbove_image hp.continuous.abs.continuousOn
  have hm2_raw : MemLp (h2SecondDeriv u : ℝ → ℝ) 2 unitIntervalMeasure := by
    rw [unitIntervalMeasure_eq_Ioo]; exact Lp.memLp _
  have hm2 : MemLp (fun x ↦ p x * h2SecondDeriv u x) 2 unitIntervalMeasure := by
    refine hm2_raw.of_le_mul (c := max Mp 0) ?_ ?_
    · exact hp.continuous.aestronglyMeasurable.mul hm2_raw.aestronglyMeasurable
    · rw [unitIntervalMeasure_def, ae_restrict_iff' measurableSet_Icc]
      filter_upwards with x hx
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        ((hMp ⟨x, hx, rfl⟩).trans (le_max_left _ _)) (abs_nonneg _)
  have hsum : sturmLiouvilleOpH2Fun p u =
      -(fun x ↦ deriv p x * h2DerivRep u (projIcc 0 1 zero_le_one x)) -
        (fun x ↦ p x * h2SecondDeriv u x) := by
    ext x; simp [sturmLiouvilleOpH2Fun]; ring
  rw [hsum]
  exact hm1.neg.sub hm2

/-- Sturm–Liouville operator $\mathcal{A} : H^2(0, 1) \to L^2(0, 1)$ sending $u \in H^2(0, 1)$
to $-(p u')' = -(p' u' + p u'') \in L^2(0, 1)$. -/
noncomputable def sturmLiouvilleOpH2 {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p) (u : IntervalH2) :
    L2UnitInterval :=
  (memLp_sturmLiouvilleOpH2Fun hp u).toLp (sturmLiouvilleOpH2Fun p u)

/-- Separated homogeneous Sturm–Liouville domain predicate on the Sobolev space $H^2(0, 1)$
(Definition 1): $\cos\theta_0\,u(0) - \sin\theta_0\,u'(0) = 0$ and
$\cos\theta_1\,u(1) + \sin\theta_1\,u'(1) = 0$. -/
def InSturmLiouvilleDomain (θ₀ θ₁ : ℝ) (u : IntervalH2) : Prop :=
  Real.cos θ₀ * h2Val0 u - Real.sin θ₀ * h2Deriv0 u = 0 ∧
    Real.cos θ₁ * h2Val1 u + Real.sin θ₁ * h2Deriv1 u = 0

theorem inSturmLiouvilleDomain_def (θ₀ θ₁ : ℝ) (u : IntervalH2) :
    InSturmLiouvilleDomain θ₀ θ₁ u =
      (Real.cos θ₀ * h2Val0 u - Real.sin θ₀ * h2Deriv0 u = 0 ∧
        Real.cos θ₁ * h2Val1 u + Real.sin θ₁ * h2Deriv1 u = 0) := by rfl

@[simp, grind =]
theorem inSturmLiouvilleDomain_iff {θ₀ θ₁ : ℝ} {u : IntervalH2} :
    InSturmLiouvilleDomain θ₀ θ₁ u ↔
      Real.cos θ₀ * h2Val0 u - Real.sin θ₀ * h2Deriv0 u = 0 ∧
        Real.cos θ₁ * h2Val1 u + Real.sin θ₁ * h2Deriv1 u = 0 := by rfl

/-- Every function in the Sobolev Sturm–Liouville domain belongs to $L^2(0, 1)$. -/
theorem InSturmLiouvilleDomain.memLp_unitInterval {θ₀ θ₁ : ℝ} {u : IntervalH2}
    (_hu : InSturmLiouvilleDomain θ₀ θ₁ u) :
    MemLp (fun x ↦ h2ValRep u (projIcc 0 1 zero_le_one x)) 2 unitIntervalMeasure :=
  memLp_unitIntervalMeasure_of_continuousOn
    ((h2ValRep u).continuous.comp continuous_projIcc).continuousOn

/-- Domain predicate for the lifted reaction–diffusion Sturm–Liouville system operator
on Sobolev $H^2(0, 1)$ (Eq. (6)): $u'(0) = 0$ and $u(1) = 0$. -/
def InSystemDomain (u : IntervalH2) : Prop :=
  h2Deriv0 u = 0 ∧ h2Val1 u = 0

theorem inSystemDomain_def (u : IntervalH2) :
    InSystemDomain u = (h2Deriv0 u = 0 ∧ h2Val1 u = 0) := by rfl

@[simp, grind =]
theorem inSystemDomain_iff {u : IntervalH2} :
    InSystemDomain u ↔ h2Deriv0 u = 0 ∧ h2Val1 u = 0 := by rfl

/-- Every function in the Sobolev Neumann–Dirichlet system domain belongs to $L^2(0, 1)$. -/
theorem InSystemDomain.memLp_unitInterval {u : IntervalH2} (_hu : InSystemDomain u) :
    MemLp (fun x ↦ h2ValRep u (projIcc 0 1 zero_le_one x)) 2 unitIntervalMeasure :=
  memLp_unitIntervalMeasure_of_continuousOn
    ((h2ValRep u).continuous.comp continuous_projIcc).continuousOn

/-- The Neumann–Dirichlet system domain coincides with `InSturmLiouvilleDomain (π / 2) 0`. -/
theorem inSystemDomain_iff_inSturmLiouvilleDomain {u : IntervalH2} :
    InSystemDomain u ↔ InSturmLiouvilleDomain (Real.pi / 2) 0 u := by
  simp only [inSystemDomain_iff, inSturmLiouvilleDomain_iff, Real.cos_pi_div_two,
    Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero, zero_mul, one_mul, zero_sub, add_zero,
    neg_eq_zero]

private lemma ae_Ioc_of_ae_unitInterval {α : Type*} {f g : ℝ → α}
    (h : f =ᵐ[unitIntervalMeasure] g) : f =ᵐ[volume.restrict (Ioc 0 1)] g := by
  rw [unitIntervalMeasure_def] at h
  exact h.filter_mono (ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))

private lemma contDiffOn_absolutelyContinuousOnInterval {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) : AbsolutelyContinuousOnInterval f 0 1 := by
  refine ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
    (s := ∅) hf.continuous.continuousOn countable_empty ?_
    (hf.continuous_deriv_one.intervalIntegrable 0 1)
  intro t _
  exact (hf.differentiable one_ne_zero t).hasDerivAt

/-- Integration by parts for $\mathcal{A} : H^2(0, 1) \to L^2(0, 1)$ against any $v \in H^1(0, 1)$:
$\langle \mathcal{A}u, v \rangle_{L^2} = -(p(1) u'(1) v(1) - p(0) u'(0) v(0)) +
\int_0^1 p(x) u'(x) v'(x)\,dx$. -/
theorem sturmLiouvilleOpH2_inner_eq {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p)
    (u : IntervalH2) (v : IntervalH1) :
    @inner ℝ L2UnitInterval _ (sturmLiouvilleOpH2 hp u) (h1ToL2 v) =
      -(p 1 * h2Deriv1 u * h1Val1 v - p 0 * h2Deriv0 u * h1Val0 v) +
        ∫ x in (0 : ℝ)..1,
          p x * h2DerivRep u (projIcc 0 1 zero_le_one x) * TauCeti.W1p.gradient v x := by
  let g : ℝ → ℝ := fun x ↦ p x * h2DerivRep u (projIcc 0 1 zero_le_one x)
  let g' : ℝ → ℝ := fun x ↦
    deriv p x * h2DerivRep u (projIcc 0 1 zero_le_one x) + p x * h2SecondDeriv u x
  let vr : ℝ → ℝ := fun x ↦ h1ValRep v (projIcc 0 1 zero_le_one x)
  have hLHS : @inner ℝ L2UnitInterval _ (sturmLiouvilleOpH2 hp u) (h1ToL2 v) =
      ∫ x in (0 : ℝ)..1, (-g' x) * vr x := by
    rw [inner_l2UnitInterval_eq_integral]
    have hae1_u : (sturmLiouvilleOpH2 hp u : ℝ → ℝ) =ᵐ[unitIntervalMeasure]
        sturmLiouvilleOpH2Fun p u :=
      (memLp_sturmLiouvilleOpH2Fun hp u).coeFn_toLp
    have hae2_u : (h1ToL2 v : ℝ → ℝ) =ᵐ[unitIntervalMeasure] vr := h1ToL2_val_ae_eq_rep v
    have hcomb : (fun x ↦ (sturmLiouvilleOpH2 hp u : ℝ → ℝ) x * (h1ToL2 v : ℝ → ℝ) x)
        =ᵐ[volume.restrict (Ioc 0 1)] fun x ↦ (-g' x) * vr x := by
      refine ae_Ioc_of_ae_unitInterval ?_
      filter_upwards [hae1_u, hae2_u] with x hx1 hx2
      simp only [hx1, hx2, sturmLiouvilleOpH2Fun, g', vr]
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    exact integral_congr_ae hcomb
  have hpac : AbsolutelyContinuousOnInterval p 0 1 := contDiffOn_absolutelyContinuousOnInterval hp
  have hu'ac : AbsolutelyContinuousOnInterval
      (fun x ↦ h2DerivRep u (projIcc 0 1 zero_le_one x)) 0 1 := by
    rw [h2DerivRep_apply]; exact absolutelyContinuousOnInterval_h1ValRep (h2Deriv u)
  have hvac : AbsolutelyContinuousOnInterval vr 0 1 :=
    absolutelyContinuousOnInterval_h1ValRep v
  have hgac : AbsolutelyContinuousOnInterval g 0 1 := hpac.fun_mul hu'ac
  have hdg : ∀ᵐ x, x ∈ uIoc (0 : ℝ) 1 → HasDerivAt g (g' x) x := by
    have hae_du := ae_hasDerivAt_h1ValRep (h2Deriv u)
    filter_upwards [hae_du] with x hdx hx
    have hp_d : HasDerivAt p (deriv p x) x := (hp.differentiable one_ne_zero x).hasDerivAt
    have hd_eq : TauCeti.W1p.gradient (h2Deriv u) x = h2SecondDeriv u x := by
      rw [h2SecondDeriv_apply]
    have hdx' : HasDerivAt (fun t ↦ h2DerivRep u (projIcc 0 1 zero_le_one t))
        (h2SecondDeriv u x) x := by
      rw [← hd_eq, h2DerivRep_apply]; exact hdx hx
    exact (hp_d.mul hdx').congr_deriv (by dsimp only [g'])
  have hdv : ∀ᵐ x, x ∈ uIoc (0 : ℝ) 1 → HasDerivAt vr (TauCeti.W1p.gradient v x) x :=
    ae_hasDerivAt_h1ValRep v
  have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    hvac hgac hdv hdg
  have hcomm : (∫ x in (0 : ℝ)..1, (-g' x) * vr x) =
      -(∫ x in (0 : ℝ)..1, vr x * g' x) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ ↦ by ring
  have hcomm2 : (∫ x in (0 : ℝ)..1, TauCeti.W1p.gradient v x * g x) =
      ∫ x in (0 : ℝ)..1, p x * h2DerivRep u (projIcc 0 1 zero_le_one x) *
        TauCeti.W1p.gradient v x :=
    intervalIntegral.integral_congr fun x _ ↦ by dsimp [g]; ring
  rw [hLHS, hcomm, hibp, hcomm2]
  have hvr0 : vr 0 = h1Val0 v := by simp [vr, h1Val0_def, projIcc_left]
  have hvr1 : vr 1 = h1Val1 v := by simp [vr, h1Val1_def, projIcc_right]
  have hg0 : g 0 = p 0 * h2Deriv0 u := by simp [g, h2Deriv0_def, projIcc_left]
  have hg1 : g 1 = p 1 * h2Deriv1 u := by simp [g, h2Deriv1_def, projIcc_right]
  rw [hvr0, hvr1, hg0, hg1]
  ring

private lemma wronskian_eq_zero_of_bc {θ a a' b b' : ℝ}
    (ha : Real.cos θ * a - Real.sin θ * a' = 0)
    (hb : Real.cos θ * b - Real.sin θ * b' = 0) :
    a * b' - a' * b = 0 := by
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  linear_combination
    -(a * b' - a' * b) * hcs + (Real.sin θ * b + Real.cos θ * b') * ha -
      (Real.sin θ * a + Real.cos θ * a') * hb

/-- Formal self-adjointness of $\mathcal{A} : H^2(0, 1) \to L^2(0, 1)$ under separated homogeneous
boundary conditions: $\langle \mathcal{A}u, v \rangle_{L^2} = \langle u, \mathcal{A}v
\rangle_{L^2}$. -/
theorem sturmLiouvilleOpH2_inner_symm {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p)
    {θ₀ θ₁ : ℝ} {u v : IntervalH2}
    (hu : InSturmLiouvilleDomain θ₀ θ₁ u) (hv : InSturmLiouvilleDomain θ₀ θ₁ v) :
    @inner ℝ L2UnitInterval _ (sturmLiouvilleOpH2 hp u) (h2ValLp v) =
      @inner ℝ L2UnitInterval _ (h2ValLp u) (sturmLiouvilleOpH2 hp v) := by
  have huv := sturmLiouvilleOpH2_inner_eq hp u (h2Lower v)
  have hvu : @inner ℝ L2UnitInterval _ (h1ToL2 (h2Lower u)) (sturmLiouvilleOpH2 hp v) =
      -(p 1 * h2Deriv1 v * h1Val1 (h2Lower u) - p 0 * h2Deriv0 v * h1Val0 (h2Lower u)) +
        ∫ x in (0 : ℝ)..1, p x * h2DerivRep v (projIcc 0 1 zero_le_one x) *
          TauCeti.W1p.gradient (h2Lower u) x := by
    rw [real_inner_comm]
    exact sturmLiouvilleOpH2_inner_eq hp v (h2Lower u)
  have hmid_uv : (∫ x in (0 : ℝ)..1,
      p x * h2DerivRep u (projIcc 0 1 zero_le_one x) * TauCeti.W1p.gradient (h2Lower v) x) =
      ∫ x in (0 : ℝ)..1, p x * h2DerivRep u (projIcc 0 1 zero_le_one x) *
        h2DerivRep v (projIcc 0 1 zero_le_one x) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    refine integral_congr_ae ?_
    have hae := h2DerivRep_ae_eq_gradient v
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hae
    filter_upwards [hae] with x hx
    rw [hx]
  have hmid_vu : (∫ x in (0 : ℝ)..1,
      p x * h2DerivRep v (projIcc 0 1 zero_le_one x) * TauCeti.W1p.gradient (h2Lower u) x) =
      ∫ x in (0 : ℝ)..1, p x * h2DerivRep u (projIcc 0 1 zero_le_one x) *
        h2DerivRep v (projIcc 0 1 zero_le_one x) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    refine integral_congr_ae ?_
    have hae := h2DerivRep_ae_eq_gradient u
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hae
    filter_upwards [hae] with x hx
    rw [hx]; ring
  have hw0 : h2Val0 u * h2Deriv0 v - h2Deriv0 u * h2Val0 v = 0 :=
    wronskian_eq_zero_of_bc hu.1 hv.1
  have hw1 : h2Val1 u * h2Deriv1 v - h2Deriv1 u * h2Val1 v = 0 := by
    have h := wronskian_eq_zero_of_bc (θ := θ₁) (a := h2Val1 u) (a' := -h2Deriv1 u)
      (b := h2Val1 v) (b' := -h2Deriv1 v) (by linarith [hu.2]) (by linarith [hv.2])
    linarith
  rw [h2ValLp_apply v, h2ValLp_apply u, huv, hvu, hmid_uv, hmid_vu,
    h1Val0_h2Lower, h1Val1_h2Lower, h1Val0_h2Lower, h1Val1_h2Lower]
  linear_combination p 1 * hw1 - p 0 * hw0

/-- Eigenfunctions of $\mathcal{A} : H^2(0, 1) \to L^2(0, 1)$ corresponding to distinct
eigenvalues are orthogonal in $L^2(0, 1)$. -/
theorem sturmLiouvilleOpH2_eigenfun_orthogonal {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p)
    {θ₀ θ₁ lam₁ lam₂ : ℝ} {u v : IntervalH2}
    (hu : InSturmLiouvilleDomain θ₀ θ₁ u) (hv : InSturmLiouvilleDomain θ₀ θ₁ v)
    (heigu : sturmLiouvilleOpH2 hp u = lam₁ • h2ValLp u)
    (heigv : sturmLiouvilleOpH2 hp v = lam₂ • h2ValLp v) (hne : lam₁ ≠ lam₂) :
    @inner ℝ L2UnitInterval _ (h2ValLp u) (h2ValLp v) = 0 := by
  have hsym := sturmLiouvilleOpH2_inner_symm hp hu hv
  rw [heigu, heigv, real_inner_smul_left, real_inner_smul_right] at hsym
  have hsub : (lam₁ - lam₂) * @inner ℝ L2UnitInterval _ (h2ValLp u) (h2ValLp v) = 0 := by
    linarith
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)

/-- Quadratic form identity on the Sobolev $H^2(0, 1)$ Neumann–Dirichlet domain:
$\langle \mathcal{A}u, u \rangle_{L^2} = \int_0^1 p(x) u'(x)^2\,dx$. -/
theorem sturmLiouvilleOpH2_quadForm_eq {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p)
    {u : IntervalH2} (hu : InSystemDomain u) :
    @inner ℝ L2UnitInterval _ (sturmLiouvilleOpH2 hp u) (h2ValLp u) =
      ∫ x in (0 : ℝ)..1, p x * (h2DerivRep u (projIcc 0 1 zero_le_one x)) ^ 2 := by
  have h := sturmLiouvilleOpH2_inner_eq hp u (h2Lower u)
  rw [h2ValLp_apply u, h, h1Val0_h2Lower, h1Val1_h2Lower, hu.1, hu.2]
  have hmid : (∫ x in (0 : ℝ)..1,
      p x * h2DerivRep u (projIcc 0 1 zero_le_one x) * TauCeti.W1p.gradient (h2Lower u) x) =
      ∫ x in (0 : ℝ)..1, p x * (h2DerivRep u (projIcc 0 1 zero_le_one x)) ^ 2 := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    refine integral_congr_ae ?_
    have hae := h2DerivRep_ae_eq_gradient u
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hae
    filter_upwards [hae] with x hx
    rw [hx]; ring
  rw [hmid]; ring

/-- Nonnegativity of $\langle \mathcal{A}u, u \rangle_{L^2}$ on $D(\mathcal{A}) \subset H^2(0, 1)$
when $p(x) \ge 0$ on $[0, 1]$. -/
theorem sturmLiouvilleOpH2_quadForm_nonneg {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p)
    (hp_nonneg : ∀ x ∈ Icc 0 1, 0 ≤ p x) {u : IntervalH2} (hu : InSystemDomain u) :
    0 ≤ @inner ℝ L2UnitInterval _ (sturmLiouvilleOpH2 hp u) (h2ValLp u) := by
  rw [sturmLiouvilleOpH2_quadForm_eq hp hu]
  exact intervalIntegral.integral_nonneg zero_le_one fun x hx ↦
    mul_nonneg (hp_nonneg x hx) (sq_nonneg _)

/-- Square-integrability of $-(p f')'$ on $[0, 1]$ for $p \in C^1(\mathbb{R})$ and
$f \in C^2([0, 1])$. -/
theorem memLp_sturmLiouvilleOp_contDiffOn_fun {p f : ℝ → ℝ} (hp : ContDiff ℝ 1 p)
    (hf : ContDiffOn ℝ 2 f (Icc 0 1)) :
    MemLp (fun x ↦ -(deriv p x * derivWithin f (Icc 0 1) x +
      p x * derivWithin (derivWithin f (Icc 0 1)) (Icc 0 1) x)) 2 unitIntervalMeasure := by
  have h1 : ContDiffOn ℝ 1 (derivWithin f (Icc 0 1)) (Icc 0 1) :=
    hf.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by norm_num)
  have h2 : ContDiffOn ℝ 0 (derivWithin (derivWithin f (Icc 0 1)) (Icc 0 1)) (Icc 0 1) :=
    h1.derivWithin (uniqueDiffOn_Icc zero_lt_one) (le_rfl : (0 : WithTop ℕ∞) + 1 ≤ 1)
  exact memLp_unitIntervalMeasure_of_continuousOn
    ((hp.continuous_deriv_one.continuousOn.mul h1.continuousOn).add
      (hp.continuous.continuousOn.mul h2.continuousOn)).neg

/-- Every function $f \in C^2([0, 1])$ embeds into `IntervalH2` with matching continuous value
representative, first derivative trace, $L^2(0, 1)$ element, and Sturm–Liouville action. -/
theorem exists_intervalH2_of_contDiffOn {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Icc 0 1)) :
    ∃ u : IntervalH2,
      h2ValLp u = (memLp_unitIntervalMeasure_of_continuousOn hf.continuousOn).toLp f ∧
      (∀ x : Icc (0 : ℝ) 1, h2ValRep u x = f x.1) ∧
      (∀ x : Icc (0 : ℝ) 1, h2DerivRep u x = derivWithin f (Icc 0 1) x.1) ∧
      ∀ {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p),
        sturmLiouvilleOpH2 hp u = (memLp_sturmLiouvilleOp_contDiffOn_fun hp hf).toLp
          (fun x ↦ -(deriv p x * derivWithin f (Icc 0 1) x +
            p x * derivWithin (derivWithin f (Icc 0 1)) (Icc 0 1) x)) := by
  have hf_open : ContDiffOn ℝ 2 f (IntervalDomain01 : Set ℝ) := hf.mono Ioo_subset_Icc_self
  have hmem : ∀ i ≤ 2, MemLp (iteratedFDeriv ℝ i f) (2 : ℝ≥0∞)
      (volume.restrict (IntervalDomain01 : Set ℝ)) := fun i hi ↦ by
    have hcont : ContinuousOn (iteratedFDerivWithin ℝ i f (Icc 0 1)) (Icc 0 1) := by
      have hi' : (i : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hi
      exact hf.continuousOn_iteratedFDerivWithin hi' (uniqueDiffOn_Icc zero_lt_one)
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hcont.norm
    have hfin : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
    have hae_eq : iteratedFDeriv ℝ i f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        iteratedFDerivWithin ℝ i f (Icc 0 1) := by
      change ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
        iteratedFDeriv ℝ i f x = iteratedFDerivWithin ℝ i f (Icc 0 1) x
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards with x hx
      exact (iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc zero_lt_one)
        ((hf.contDiffAt (Icc_mem_nhds hx.1 hx.2)).of_le (by exact_mod_cast hi))
        (Ioo_subset_Icc_self hx)).symm
    refine (MemLp.of_bound ((hcont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
      (max M 0) ?_).ae_eq hae_eq.symm
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards with x hx
    exact (hM ⟨x, Ioo_subset_Icc_self hx, rfl⟩).trans (le_max_left _ _)
  obtain ⟨u, hu⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn
    (mu := volume) (Omega := IntervalDomain01) (p := (2 : ℝ≥0∞)) 2 hf_open hmem
  have hlo : h2Lower u = TauCeti.Wkp.lowerOrder 1 u := h2Lower_apply u
  have hvl : TauCeti.W1p.value (h2Lower u) = TauCeti.Wkp.value 2 u := by
    rw [hlo, TauCeti.Wkp.value_lowerOrder_one u]
  have hu_lp : h2ValLp u = (memLp_unitIntervalMeasure_of_continuousOn hf.continuousOn).toLp f := by
    apply MeasureTheory.Lp.ext
    have h1 : (h2ValLp u : ℝ → ℝ) =ᵐ[unitIntervalMeasure] (TauCeti.Wkp.value 2 u : ℝ → ℝ) := by
      rw [h2ValLp_apply, h1ToL2_apply, hvl]
      exact ae_eq_coeFn_unitIntervalL2EquivIoo (TauCeti.Wkp.value 2 u)
    have h2 : (TauCeti.Wkp.value 2 u : ℝ → ℝ) =ᵐ[unitIntervalMeasure] f := by
      rwa [unitIntervalMeasure_eq_Ioo]
    have h3 : ((memLp_unitIntervalMeasure_of_continuousOn hf.continuousOn).toLp f : ℝ → ℝ)
        =ᵐ[unitIntervalMeasure] f :=
      (memLp_unitIntervalMeasure_of_continuousOn hf.continuousOn).coeFn_toLp
    exact h1.trans (h2.trans h3.symm)
  have hu_rep : ∀ x : Icc (0 : ℝ) 1, h2ValRep u x = f x.1 := by
    have hrep_eq : (TauCeti.W1p.value (h2Lower u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)]
        fun t ↦ f (projIcc 0 1 zero_le_one t) := by
      rw [hvl]; refine hu.trans ?_
      change ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), f t = f (projIcc 0 1 zero_le_one t)
      rw [ae_restrict_iff' measurableSet_Ioo]; filter_upwards with t ht
      rw [congrArg Subtype.val (projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht))]
    have hcm : h2ValRep u = ⟨fun x ↦ f x.1, hf.continuousOn.domRestrict⟩ := by
      rw [h2ValRep_apply]
      exact (h1ValRep_eq_iff (h2Lower u) ⟨fun x ↦ f x.1, hf.continuousOn.domRestrict⟩).mpr hrep_eq
    intro x; rw [hcm]; rfl
  let df : ℝ → ℝ := derivWithin f (Icc 0 1)
  have hdf_cd : ContDiffOn ℝ 1 df (Icc 0 1) :=
    hf.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by norm_num)
  have hchain0 : ∀ x ∈ Ioo (0 : ℝ) 1, TauCeti.iteratedGradientChain f 0 x = df x := fun x hx ↦ by
    have hdw : HasDerivWithinAt f (df x) (Icc 0 1) x :=
      ((hf.contDiffWithinAt (Ioo_subset_Icc_self hx)).differentiableWithinAt
        (by norm_num)).hasDerivWithinAt
    have hd : HasDerivAt f (df x) x := hdw.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    have hdual := (InnerProductSpace.toDual ℝ ℝ).apply_symm_apply (fderiv ℝ f x)
    rw [TauCeti.iteratedGradientChain_zero, gradient]
    have hlin : @inner ℝ ℝ _ ((InnerProductSpace.toDual ℝ ℝ).symm (fderiv ℝ f x)) (1 : ℝ) =
        (InnerProductSpace.toDual ℝ ℝ).symm (fderiv ℝ f x) := by simp
    rw [← hlin, ← InnerProductSpace.toDual_apply_apply, hdual, hd.hasFDerivAt.fderiv]; simp
  have hu_low : (TauCeti.Wkp.value 1 (TauCeti.Wkp.lowerOrder 1 u) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo 0 1)] f := by
    rw [TauCeti.Wkp.value_one, ← hlo, hvl]; exact hu
  have hgrad0 : (TauCeti.W1p.gradient (h2Lower u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)] df := by
    have hg0 := TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 0 (TauCeti.Wkp.lowerOrder 1 u)
      (hf_open.of_le (by norm_num)) hu_low
    rw [TauCeti.Wkp.iteratedGradient_zero, ← hlo] at hg0
    filter_upwards [hg0, ae_restrict_mem measurableSet_Ioo] with x hx hxm
    exact hx.trans (hchain0 x hxm)
  have hu_deriv : ∀ x : Icc (0 : ℝ) 1, h2DerivRep u x = df x.1 := by
    have hrep_eq : (TauCeti.W1p.value (h2Deriv u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)]
        fun t ↦ df (projIcc 0 1 zero_le_one t) := by
      filter_upwards [h2Deriv_value_ae_eq_gradient u, hgrad0,
        ae_restrict_mem measurableSet_Ioo] with t ht1 ht2 htm
      rw [ht1, ht2, congrArg Subtype.val (projIcc_of_mem zero_le_one (Ioo_subset_Icc_self htm))]
    have hcm : h2DerivRep u = ⟨fun x ↦ df x.1, hdf_cd.continuousOn.domRestrict⟩ := by
      rw [h2DerivRep_apply]
      exact (h1ValRep_eq_iff (h2Deriv u) ⟨fun x ↦ df x.1, hdf_cd.continuousOn.domRestrict⟩).mpr
        hrep_eq
    intro x; rw [hcm]; rfl
  let d2f : ℝ → ℝ := derivWithin df (Icc 0 1)
  have hsec_ae : (h2SecondDeriv u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)] d2f := by
    have hw_sec : TauCeti.HasWeakLineDerivOn volume IntervalDomain01
        (TauCeti.W1p.value (h2Deriv u)) (h2SecondDeriv u) (1 : ℝ) := by
      have hw' := (TauCeti.W1p.hasWeakFDerivOn (h2Deriv u)).hasWeakLineDerivOn (1 : ℝ)
      refine hw'.congr_ae_deriv ?_
      filter_upwards with x
      have hgrad_eq : TauCeti.W1p.gradient (h2Deriv u) = h2SecondDeriv u :=
        (h2SecondDeriv_apply u).symm
      simp [hgrad_eq]
    have hgrad_lower :
        (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)]
          TauCeti.W1p.value (h2Deriv u) := by
      rw [← hlo]; exact (h2Deriv_value_ae_eq_gradient u).symm
    have hw_ig1 := (TauCeti.Wkp.hasWeakLineDerivOn_gradient_lowerOrder u).congr_ae hgrad_lower
    have h12 : (h2SecondDeriv u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)]
        fun x ↦ TauCeti.Wkp.iteratedGradient 1 u x 1 := hw_sec.ae_eq hw_ig1
    have hg1 := TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 u hf_open hu
    filter_upwards [h12, hg1, ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hxm
    rw [hx1, hx2, TauCeti.iteratedGradientChain_succ]
    have hdw : HasDerivWithinAt df (d2f x) (Icc 0 1) x :=
      ((hdf_cd.contDiffWithinAt (Ioo_subset_Icc_self hxm)).differentiableWithinAt
        (by norm_num)).hasDerivWithinAt
    have hd' : HasDerivAt (TauCeti.iteratedGradientChain f 0) (d2f x) x :=
      (hdw.hasDerivAt (Icc_mem_nhds hxm.1 hxm.2)).congr_of_eventuallyEq
        (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hxm) fun y hy ↦ hchain0 y hy)
    rw [hd'.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  refine ⟨u, hu_lp, hu_rep, hu_deriv, fun {p} hp ↦ ?_⟩
  apply MeasureTheory.Lp.ext
  have hae1 : (sturmLiouvilleOpH2 hp u : ℝ → ℝ) =ᵐ[unitIntervalMeasure]
      sturmLiouvilleOpH2Fun p u :=
    (memLp_sturmLiouvilleOpH2Fun hp u).coeFn_toLp
  have hae2 : sturmLiouvilleOpH2Fun p u =ᵐ[unitIntervalMeasure]
      fun x ↦ -(deriv p x * df x + p x * d2f x) := by
    rw [unitIntervalMeasure_eq_Ioo]
    filter_upwards [hsec_ae, ae_restrict_mem measurableSet_Ioo] with x hx hxm
    have hpx : (projIcc 0 1 zero_le_one x : ℝ) = x :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hxm))
    have hdx : h2DerivRep u (projIcc 0 1 zero_le_one x) = df x := by
      simpa [hpx] using hu_deriv (projIcc 0 1 zero_le_one x)
    simp only [sturmLiouvilleOpH2Fun, hdx, hx]
  exact hae1.trans (hae2.trans (memLp_sturmLiouvilleOp_contDiffOn_fun hp hf).coeFn_toLp.symm)

/-- Canonical Sobolev $H^2(0, 1)$ lift of any $f \in C^2([0, 1])$. -/
noncomputable def h2OfContDiffOn {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Icc 0 1)) : IntervalH2 :=
  (exists_intervalH2_of_contDiffOn hf).choose

theorem h2ValLp_h2OfContDiffOn {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Icc 0 1)) :
    h2ValLp (h2OfContDiffOn hf) =
      (memLp_unitIntervalMeasure_of_continuousOn hf.continuousOn).toLp f :=
  (exists_intervalH2_of_contDiffOn hf).choose_spec.1

theorem h2ValRep_h2OfContDiffOn {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Icc 0 1))
    (x : Icc (0 : ℝ) 1) : h2ValRep (h2OfContDiffOn hf) x = f x.1 :=
  (exists_intervalH2_of_contDiffOn hf).choose_spec.2.1 x

theorem h2DerivRep_h2OfContDiffOn {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Icc 0 1))
    (x : Icc (0 : ℝ) 1) :
    h2DerivRep (h2OfContDiffOn hf) x = derivWithin f (Icc 0 1) x.1 :=
  (exists_intervalH2_of_contDiffOn hf).choose_spec.2.2.1 x

theorem h2Val0_h2OfContDiffOn {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Icc 0 1)) :
    h2Val0 (h2OfContDiffOn hf) = f 0 := by
  rw [h2Val0_def]; exact h2ValRep_h2OfContDiffOn hf ⟨0, left_mem_Icc.2 zero_le_one⟩

theorem h2Val1_h2OfContDiffOn {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Icc 0 1)) :
    h2Val1 (h2OfContDiffOn hf) = f 1 := by
  rw [h2Val1_def]; exact h2ValRep_h2OfContDiffOn hf ⟨1, right_mem_Icc.2 zero_le_one⟩

theorem h2Deriv0_h2OfContDiffOn {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Icc 0 1)) :
    h2Deriv0 (h2OfContDiffOn hf) = derivWithin f (Icc 0 1) 0 := by
  rw [h2Deriv0_def]; exact h2DerivRep_h2OfContDiffOn hf ⟨0, left_mem_Icc.2 zero_le_one⟩

theorem h2Deriv1_h2OfContDiffOn {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Icc 0 1)) :
    h2Deriv1 (h2OfContDiffOn hf) = derivWithin f (Icc 0 1) 1 := by
  rw [h2Deriv1_def]; exact h2DerivRep_h2OfContDiffOn hf ⟨1, right_mem_Icc.2 zero_le_one⟩

theorem sturmLiouvilleOpH2_h2OfContDiffOn {p f : ℝ → ℝ} (hp : ContDiff ℝ 1 p)
    (hf : ContDiffOn ℝ 2 f (Icc 0 1)) :
    sturmLiouvilleOpH2 hp (h2OfContDiffOn hf) =
      (memLp_sturmLiouvilleOp_contDiffOn_fun hp hf).toLp
        (fun x ↦ -(deriv p x * derivWithin f (Icc 0 1) x +
          p x * derivWithin (derivWithin f (Icc 0 1)) (Icc 0 1) x)) :=
  (exists_intervalH2_of_contDiffOn hf).choose_spec.2.2.2 hp

/-- Any $f \in C^2([0, 1])$ satisfying $f'(0) = 0$ and $f(1) = 0$ lifts to `InSystemDomain`. -/
theorem inSystemDomain_h2OfContDiffOn {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Icc 0 1))
    (hf0 : derivWithin f (Icc 0 1) 0 = 0) (hf1 : f 1 = 0) :
    InSystemDomain (h2OfContDiffOn hf) := by
  rw [inSystemDomain_iff, h2Deriv0_h2OfContDiffOn, h2Val1_h2OfContDiffOn]
  exact ⟨hf0, hf1⟩

private lemma deriv_mul_deriv_eq_on_Icc {p f : ℝ → ℝ} (hp : ContDiff ℝ 1 p)
    (hf : ContDiffOn ℝ 2 f (Icc 0 1)) :
    ∀ x ∈ Icc (0 : ℝ) 1,
      derivWithin (fun y ↦ p y * derivWithin f (Icc 0 1) y) (Icc 0 1) x =
        deriv p x * derivWithin f (Icc 0 1) x +
          p x * derivWithin (derivWithin f (Icc 0 1)) (Icc 0 1) x := by
  intro x hx
  have hdf : ContDiffOn ℝ 1 (derivWithin f (Icc 0 1)) (Icc 0 1) :=
    hf.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by norm_num)
  have h1 : HasDerivWithinAt p (deriv p x) (Icc 0 1) x :=
    ((hp.differentiable one_ne_zero x).hasDerivAt).hasDerivWithinAt
  have h2 : HasDerivWithinAt (derivWithin f (Icc 0 1))
      (derivWithin (derivWithin f (Icc 0 1)) (Icc 0 1) x) (Icc 0 1) x :=
    ((hdf.contDiffWithinAt hx).differentiableWithinAt (by norm_num)).hasDerivWithinAt
  exact (h1.mul h2).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)

theorem memLp_sturmLiouvilleOp_contDiff {p f : ℝ → ℝ} (hp : ContDiff ℝ 1 p) (hf : ContDiff ℝ 2 f) :
    MemLp (sturmLiouvilleOp p f) 2 unitIntervalMeasure := by
  have hc : Continuous (sturmLiouvilleOp p f) := by
    rw [sturmLiouvilleOp_def]
    exact (hp.mul hf.deriv').continuous_deriv_one.neg
  exact memLp_unitIntervalMeasure_of_continuousOn hc.continuousOn

theorem sturmLiouvilleOpH2_h2OfContDiff {p f : ℝ → ℝ} (hp : ContDiff ℝ 1 p) (hf : ContDiff ℝ 2 f) :
    sturmLiouvilleOpH2 hp (h2OfContDiffOn hf.contDiffOn) =
      (memLp_sturmLiouvilleOp_contDiff hp hf).toLp (sturmLiouvilleOp p f) := by
  rw [sturmLiouvilleOpH2_h2OfContDiffOn hp hf.contDiffOn]
  apply MeasureTheory.Lp.ext
  have h1 := (memLp_sturmLiouvilleOp_contDiffOn_fun hp hf.contDiffOn).coeFn_toLp
  have h2 := (memLp_sturmLiouvilleOp_contDiff hp hf).coeFn_toLp
  refine h1.trans (Filter.EventuallyEq.trans ?_ h2.symm)
  change ∀ᵐ x ∂unitIntervalMeasure, _ = _
  rw [unitIntervalMeasure_def, ae_restrict_iff' measurableSet_Icc]
  filter_upwards with x hx
  have h_eqOn : EqOn (fun y ↦ p y * derivWithin f (Icc 0 1) y)
      (fun y ↦ p y * deriv f y) (Icc 0 1) := fun y hy ↦ by
    dsimp only
    rw [((hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable
      one_ne_zero y).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one y hy)]
  have h_derivWithin_eq := derivWithin_congr h_eqOn (h_eqOn hx)
  have hpfd : HasDerivAt (fun y ↦ p y * deriv f y)
      (deriv (fun y ↦ p y * deriv f y) x) x :=
    ((hp.mul hf.deriv').differentiable one_ne_zero x).hasDerivAt
  rw [sturmLiouvilleOp_apply,
    ← hpfd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx), ← h_derivWithin_eq,
    deriv_mul_deriv_eq_on_Icc hp hf.contDiffOn x hx]

/-- Formal self-adjointness of the classical Sturm–Liouville differential expression under
separated homogeneous boundary conditions:
$\int_0^1 (\mathcal{A}f)(x) g(x)\,dx = \int_0^1 f(x) (\mathcal{A}g)(x)\,dx$. -/
theorem sturmLiouvilleOp_integral_symm {p f g : ℝ → ℝ} {θ₀ θ₁ : ℝ}
    (hp : ContDiff ℝ 1 p) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hf_dom : InSturmLiouvilleDomain θ₀ θ₁ (h2OfContDiffOn hf.contDiffOn))
    (hg_dom : InSturmLiouvilleDomain θ₀ θ₁ (h2OfContDiffOn hg.contDiffOn)) :
    ∫ x in (0 : ℝ)..1, sturmLiouvilleOp p f x * g x =
      ∫ x in (0 : ℝ)..1, f x * sturmLiouvilleOp p g x := by
  have hsym := sturmLiouvilleOpH2_inner_symm hp hf_dom hg_dom
  rw [sturmLiouvilleOpH2_h2OfContDiff hp hf, sturmLiouvilleOpH2_h2OfContDiff hp hg,
    h2ValLp_h2OfContDiffOn hf.contDiffOn, h2ValLp_h2OfContDiffOn hg.contDiffOn,
    inner_toLp_unitIntervalMeasure, inner_toLp_unitIntervalMeasure] at hsym
  exact hsym

/-- Eigenfunctions of a classical Sturm–Liouville operator corresponding to distinct eigenvalues
are orthogonal on $[0, 1]$. -/
theorem sturmLiouvilleOp_eigenfun_orthogonal {p f g : ℝ → ℝ} {θ₀ θ₁ lam₁ lam₂ : ℝ}
    (hp : ContDiff ℝ 1 p) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hf_dom : InSturmLiouvilleDomain θ₀ θ₁ (h2OfContDiffOn hf.contDiffOn))
    (hg_dom : InSturmLiouvilleDomain θ₀ θ₁ (h2OfContDiffOn hg.contDiffOn))
    (heigf : ∀ x ∈ Icc 0 1, sturmLiouvilleOp p f x = lam₁ * f x)
    (heigg : ∀ x ∈ Icc 0 1, sturmLiouvilleOp p g x = lam₂ * g x)
    (hne : lam₁ ≠ lam₂) :
    ∫ x in (0 : ℝ)..1, f x * g x = 0 := by
  have hsym := sturmLiouvilleOp_integral_symm hp hf hg hf_dom hg_dom
  have hlhs : (∫ x in (0 : ℝ)..1, sturmLiouvilleOp p f x * g x) =
      lam₁ * ∫ x in (0 : ℝ)..1, f x * g x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    rw [heigf x hx, mul_assoc]
  have hrhs : (∫ x in (0 : ℝ)..1, f x * sturmLiouvilleOp p g x) =
      lam₂ * ∫ x in (0 : ℝ)..1, f x * g x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    rw [heigg x hx]; ring
  have hsub : (lam₁ - lam₂) * ∫ x in (0 : ℝ)..1, f x * g x = 0 := by linarith
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)

/-- Quadratic form identity for the classical Sturm–Liouville operator on the Neumann–Dirichlet
domain: $\int_0^1 (\mathcal{A}f)(x) f(x)\,dx = \int_0^1 p(x) f'(x)^2\,dx$. -/
theorem sturmLiouvilleOp_quadForm_eq {p f : ℝ → ℝ} (hp : ContDiff ℝ 1 p)
    (hf : ContDiff ℝ 2 f) (hf_dom : InSystemDomain (h2OfContDiffOn hf.contDiffOn)) :
    ∫ x in (0 : ℝ)..1, sturmLiouvilleOp p f x * f x =
      ∫ x in (0 : ℝ)..1, p x * (deriv f x) ^ 2 := by
  have hq := sturmLiouvilleOpH2_quadForm_eq hp hf_dom
  rw [sturmLiouvilleOpH2_h2OfContDiff hp hf, h2ValLp_h2OfContDiffOn hf.contDiffOn,
    inner_toLp_unitIntervalMeasure] at hq
  refine hq.trans (intervalIntegral.integral_congr fun x hx ↦ ?_)
  rw [uIcc_of_le zero_le_one] at hx
  have hpx : (projIcc (0 : ℝ) 1 zero_le_one x : ℝ) = x :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one hx)
  have hdx : h2DerivRep (h2OfContDiffOn hf.contDiffOn) (projIcc 0 1 zero_le_one x) =
      deriv f x := by
    rw [h2DerivRep_h2OfContDiffOn, hpx]
    exact ((hf.of_le one_le_two).differentiable
      one_ne_zero x).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
  rw [hdx]

/-- Nonnegativity of the classical Sturm–Liouville quadratic form when $p(x) \ge 0$ on $[0, 1]$. -/
theorem sturmLiouvilleOp_quadForm_nonneg {p f : ℝ → ℝ} (hp : ContDiff ℝ 1 p)
    (hp_nonneg : ∀ x ∈ Icc 0 1, 0 ≤ p x) (hf : ContDiff ℝ 2 f)
    (hf_dom : InSystemDomain (h2OfContDiffOn hf.contDiffOn)) :
    0 ≤ ∫ x in (0 : ℝ)..1, sturmLiouvilleOp p f x * f x := by
  rw [sturmLiouvilleOp_quadForm_eq hp hf hf_dom]
  exact intervalIntegral.integral_nonneg zero_le_one fun x hx ↦
    mul_nonneg (hp_nonneg x hx) (sq_nonneg _)

/-! ### Reaction–diffusion PDE and boundary lifting -/

/-- Classical-in-time, $C^2([0, 1])$-in-space solution predicate on $[0, \infty) \times [0, 1]$ for
$z_t(t, x) = (p(x) z_x(t, x))_x + q_c z(t, x)$ with Neumann boundary condition $z_x(t, 0) = 0$ and
Dirichlet boundary control $z(t, 1) = u(t)$, using the one-sided derivative on $[0, \infty)$ at
$t = 0$. -/
def IsReactionDiffusionSol (p : ℝ → ℝ) (qc : ℝ) (z : ℝ → ℝ → ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ t ≥ 0, ContDiffOn ℝ 2 (z t) (Icc 0 1) ∧ derivWithin (z t) (Icc 0 1) 0 = 0 ∧ z t 1 = u t ∧
    ∀ x ∈ Icc 0 1, HasDerivWithinAt (fun s ↦ z s x)
      (derivWithin (fun y ↦ p y * derivWithin (z t) (Icc 0 1) y) (Icc 0 1) x + qc * z t x)
      (Ici 0) t

theorem isReactionDiffusionSol_def (p : ℝ → ℝ) (qc : ℝ) (z : ℝ → ℝ → ℝ) (u : ℝ → ℝ) :
    IsReactionDiffusionSol p qc z u = (∀ t ≥ 0, ContDiffOn ℝ 2 (z t) (Icc 0 1) ∧
      derivWithin (z t) (Icc 0 1) 0 = 0 ∧ z t 1 = u t ∧
      ∀ x ∈ Icc 0 1, HasDerivWithinAt (fun s ↦ z s x)
        (derivWithin (fun y ↦ p y * derivWithin (z t) (Icc 0 1) y) (Icc 0 1) x + qc * z t x)
        (Ici 0) t) := by rfl

@[simp, grind =]
theorem isReactionDiffusionSol_iff {p : ℝ → ℝ} {qc : ℝ} {z : ℝ → ℝ → ℝ} {u : ℝ → ℝ} :
    IsReactionDiffusionSol p qc z u ↔ ∀ t ≥ 0, ContDiffOn ℝ 2 (z t) (Icc 0 1) ∧
      derivWithin (z t) (Icc 0 1) 0 = 0 ∧ z t 1 = u t ∧
      ∀ x ∈ Icc 0 1, HasDerivWithinAt (fun s ↦ z s x)
        (derivWithin (fun y ↦ p y * derivWithin (z t) (Icc 0 1) y) (Icc 0 1) x + qc * z t x)
        (Ici 0) t := by rfl

/-- Boundary-lifted state $w(t, x) = z(t, x) + b(x) u(t)$. -/
def liftedState (z : ℝ → ℝ → ℝ) (b u : ℝ → ℝ) : ℝ → ℝ → ℝ := fun t x ↦ z t x + b x * u t

theorem liftedState_def (z : ℝ → ℝ → ℝ) (b u : ℝ → ℝ) :
    liftedState z b u = fun t x ↦ z t x + b x * u t := by rfl

@[simp, grind =]
theorem liftedState_apply (z : ℝ → ℝ → ℝ) (b u : ℝ → ℝ) (t x : ℝ) :
    liftedState z b u t x = z t x + b x * u t := by rfl

/-- Spatial forcing profile $a(x) = -(p(x) b'(x))' - q_c b(x)$ on $[0, 1]$ induced by the lifting
profile $b$. -/
noncomputable def liftingForcing (p : ℝ → ℝ) (qc : ℝ) (b : ℝ → ℝ) : ℝ → ℝ :=
  fun x ↦ -derivWithin (fun y ↦ p y * derivWithin b (Icc 0 1) y) (Icc 0 1) x - qc * b x

theorem liftingForcing_def (p : ℝ → ℝ) (qc : ℝ) (b : ℝ → ℝ) :
    liftingForcing p qc b =
      fun x ↦ -derivWithin (fun y ↦ p y * derivWithin b (Icc 0 1) y) (Icc 0 1) x - qc * b x := by
  rfl

@[simp, grind =]
theorem liftingForcing_apply (p : ℝ → ℝ) (qc : ℝ) (b : ℝ → ℝ) (x : ℝ) :
    liftingForcing p qc b x =
      -derivWithin (fun y ↦ p y * derivWithin b (Icc 0 1) y) (Icc 0 1) x - qc * b x := by rfl

/-- Solution predicate for the lifted reaction–diffusion PDE on $[0, \infty) \times [0, 1]$ with
homogeneous boundary conditions $w_x(t, 0) = 0$, $w(t, 1) = 0$ and distributed control inputs
$a(x) u(t) + b(x) u'(t)$. -/
def IsHomogeneousLiftedSol (p : ℝ → ℝ) (qc : ℝ) (a b : ℝ → ℝ) (w : ℝ → ℝ → ℝ)
    (u u' : ℝ → ℝ) : Prop :=
  ∀ t ≥ 0, ContDiffOn ℝ 2 (w t) (Icc 0 1) ∧ derivWithin (w t) (Icc 0 1) 0 = 0 ∧ w t 1 = 0 ∧
    ∀ x ∈ Icc 0 1, HasDerivWithinAt (fun s ↦ w s x)
      (derivWithin (fun y ↦ p y * derivWithin (w t) (Icc 0 1) y) (Icc 0 1) x + qc * w t x +
        a x * u t + b x * u' t) (Ici 0) t

theorem isHomogeneousLiftedSol_def (p : ℝ → ℝ) (qc : ℝ) (a b : ℝ → ℝ) (w : ℝ → ℝ → ℝ)
    (u u' : ℝ → ℝ) :
    IsHomogeneousLiftedSol p qc a b w u u' = (∀ t ≥ 0, ContDiffOn ℝ 2 (w t) (Icc 0 1) ∧
      derivWithin (w t) (Icc 0 1) 0 = 0 ∧ w t 1 = 0 ∧
      ∀ x ∈ Icc 0 1, HasDerivWithinAt (fun s ↦ w s x)
        (derivWithin (fun y ↦ p y * derivWithin (w t) (Icc 0 1) y) (Icc 0 1) x + qc * w t x +
          a x * u t + b x * u' t) (Ici 0) t) := by rfl

@[simp, grind =]
theorem isHomogeneousLiftedSol_iff {p : ℝ → ℝ} {qc : ℝ} {a b : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    {u u' : ℝ → ℝ} :
    IsHomogeneousLiftedSol p qc a b w u u' ↔ ∀ t ≥ 0, ContDiffOn ℝ 2 (w t) (Icc 0 1) ∧
      derivWithin (w t) (Icc 0 1) 0 = 0 ∧ w t 1 = 0 ∧
      ∀ x ∈ Icc 0 1, HasDerivWithinAt (fun s ↦ w s x)
        (derivWithin (fun y ↦ p y * derivWithin (w t) (Icc 0 1) y) (Icc 0 1) x + qc * w t x +
          a x * u t + b x * u' t) (Ici 0) t := by rfl

/-- Smooth counterexample showing that the literal conditions $b(0) = 0$ and $b(1) = -1$ do not
ensure homogeneous Neumann boundary conditions $w_x(t, 0) = 0$ for the lifted state
$w(t, x) = z(t, x) + b(x) u(t)$: with $p \equiv 1$, $q_c = 0$, $z \equiv 1$, $u \equiv 1$, and
$b(x) = -x$, one obtains $w_x(0, 0) = -1 \ne 0$. -/
theorem counterexample_remark_b_conditions :
    ∃ (p : ℝ → ℝ) (qc : ℝ) (z : ℝ → ℝ → ℝ) (u u' b : ℝ → ℝ),
      ContDiff ℝ 1 p ∧ (∀ x, 0 < p x) ∧ (∀ t ≥ 0, HasDerivWithinAt u (u' t) (Ici 0) t) ∧
      IsReactionDiffusionSol p qc z u ∧ ContDiffOn ℝ 2 b (Icc 0 1) ∧ b 0 = 0 ∧ b 1 = -1 ∧
      derivWithin (liftedState z b u 0) (Icc 0 1) 0 = -1 ∧
      ¬ IsHomogeneousLiftedSol p qc (liftingForcing p qc b) b (liftedState z b u) u u' := by
  have hderiv :
      derivWithin (liftedState (fun _ _ ↦ 1) (fun x ↦ -x) (fun _ ↦ 1) 0) (Icc 0 1) 0 = -1 := by
    have hd : HasDerivAt (liftedState (fun _ _ ↦ 1) (fun x ↦ -x) (fun _ ↦ 1) 0) (-1) 0 := by
      rw [liftedState_def]
      exact ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
        ((hasDerivAt_id (0 : ℝ)).neg.mul_const (1 : ℝ))).congr_deriv (by ring)
    exact hd.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.2 zero_le_one))
  refine ⟨fun _ ↦ 1, 0, fun _ _ ↦ 1, fun _ ↦ 1, fun _ ↦ 0, fun x ↦ -x,
    contDiff_const, fun _ ↦ zero_lt_one, fun t _ ↦ hasDerivWithinAt_const t _ 1, ?_,
    contDiff_id.neg.contDiffOn, by norm_num, by norm_num, hderiv,
    fun hsol ↦ by linarith [(hsol 0 le_rfl).2.1]⟩
  intro t _
  refine ⟨contDiff_const.contDiffOn, ?_, rfl, fun x _ ↦ ?_⟩
  · simp
  · have hzero : derivWithin (fun y : ℝ ↦ (1 : ℝ) * derivWithin (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 1) y)
        (Icc 0 1) x + 0 * 1 = 0 := by
      have h0 : (fun y : ℝ ↦ (1 : ℝ) * derivWithin (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 1) y) = 0 := by
        ext y; simp
      rw [h0]; simp
    rw [hzero]
    exact hasDerivWithinAt_const t _ 1

/-- Sharp boundary-lifting theorem: if $p \in C^1$, $b \in C^2([0, 1])$ satisfies $b'(0) = 0$ and
$b(1) = -1$, and $u$ has right/within derivative $u'$ on $[0, \infty)$, then
$w(t, x) = z(t, x) + b(x) u(t)$ transforms any solution of the boundary-actuated reaction–diffusion
PDE into a solution of the homogeneous-boundary PDE with forcing $a(x) u(t) + b(x) u'(t)$. -/
theorem isHomogeneousLiftedSol_liftedState {p b u u' : ℝ → ℝ} {qc : ℝ} {z : ℝ → ℝ → ℝ}
    (hp : ContDiff ℝ 1 p) (hb : ContDiffOn ℝ 2 b (Icc 0 1))
    (hb0 : derivWithin b (Icc 0 1) 0 = 0) (hb1 : b 1 = -1)
    (hu : ∀ t ≥ 0, HasDerivWithinAt u (u' t) (Ici 0) t) (hz : IsReactionDiffusionSol p qc z u) :
    IsHomogeneousLiftedSol p qc (liftingForcing p qc b) b (liftedState z b u) u u' := by
  intro t ht
  obtain ⟨hzt, hz0, hz1, hzpde⟩ := hz t ht
  have hw_cd : ContDiffOn ℝ 2 (liftedState z b u t) (Icc 0 1) := hzt.add (hb.mul contDiffOn_const)
  have hwt_deriv : ∀ y ∈ Icc (0 : ℝ) 1,
      derivWithin (liftedState z b u t) (Icc 0 1) y =
        derivWithin (z t) (Icc 0 1) y + derivWithin b (Icc 0 1) y * u t := by
    intro y hy
    have h1 : HasDerivWithinAt (z t) (derivWithin (z t) (Icc 0 1) y) (Icc 0 1) y :=
      ((hzt.contDiffWithinAt hy).differentiableWithinAt (by norm_num)).hasDerivWithinAt
    have h2 : HasDerivWithinAt (fun r ↦ b r * u t) (derivWithin b (Icc 0 1) y * u t) (Icc 0 1) y :=
      (((hb.contDiffWithinAt hy).differentiableWithinAt (by norm_num)).hasDerivWithinAt).mul_const
        (u t)
    exact (h1.add h2).derivWithin (uniqueDiffOn_Icc zero_lt_one y hy)
  refine ⟨hw_cd, ?_, ?_, ?_⟩
  · rw [hwt_deriv 0 (left_mem_Icc.2 zero_le_one), hz0, hb0, zero_mul, add_zero]
  · simp [hz1, hb1]
  · intro x hx
    have htime := (hzpde x hx).add ((hu t ht).const_mul (b x))
    have hdz : ContDiffOn ℝ 1 (derivWithin (z t) (Icc 0 1)) (Icc 0 1) :=
      hzt.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by norm_num)
    have hdb : ContDiffOn ℝ 1 (derivWithin b (Icc 0 1)) (Icc 0 1) :=
      hb.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by norm_num)
    have hpz_diff : DifferentiableWithinAt ℝ
        (fun y ↦ p y * derivWithin (z t) (Icc 0 1) y) (Icc 0 1) x :=
      ((hp.contDiffOn.mul hdz).contDiffWithinAt hx).differentiableWithinAt (by norm_num)
    have hpb_diff : DifferentiableWithinAt ℝ
        (fun y ↦ p y * derivWithin b (Icc 0 1) y) (Icc 0 1) x :=
      ((hp.contDiffOn.mul hdb).contDiffWithinAt hx).differentiableWithinAt (by norm_num)
    have hpw_eqOn : EqOn (fun y ↦ p y * derivWithin (liftedState z b u t) (Icc 0 1) y)
        (fun y ↦ p y * derivWithin (z t) (Icc 0 1) y +
          (p y * derivWithin b (Icc 0 1) y) * u t) (Icc 0 1) := fun y hy ↦ by
      dsimp only; rw [hwt_deriv y hy]; ring
    have hpw_deriv : derivWithin (fun y ↦ p y * derivWithin (liftedState z b u t) (Icc 0 1) y)
        (Icc 0 1) x =
        derivWithin (fun y ↦ p y * derivWithin (z t) (Icc 0 1) y) (Icc 0 1) x +
          derivWithin (fun y ↦ p y * derivWithin b (Icc 0 1) y) (Icc 0 1) x * u t := by
      rw [derivWithin_congr hpw_eqOn (hpw_eqOn hx)]
      exact ((hpz_diff.hasDerivWithinAt).add
        ((hpb_diff.hasDerivWithinAt).mul_const (u t))).derivWithin
        (uniqueDiffOn_Icc zero_lt_one x hx)
    refine htime.congr_deriv ?_
    rw [hpw_deriv, liftedState_apply, liftingForcing_apply]
    ring

/-! ### Differentiation under the integral on $[0, \infty)$, modal ODEs, and truncation -/

/-- Differentiation under the interval integral $\int_0^1 F(s, x)\,dx$ with respect to $s \in [0,
\infty)$ (including the one-sided derivative at $t = 0$) from pointwise `HasDerivWithinAt` on
`Ici 0` and joint continuity of the derivative on $[0, \infty) \times [0, 1]$. -/
theorem hasDerivWithinAt_intervalIntegral_of_hasDerivWithinAt_Ici
    {F F' : ℝ → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hF_cont : ∀ s ≥ 0, ContinuousOn (F s) (Icc 0 1))
    (hF'_cont : ContinuousOn (fun q : ℝ × ℝ ↦ F' q.1 q.2) (Ici 0 ×ˢ Icc 0 1))
    (hF_deriv : ∀ s ≥ 0, ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun r ↦ F r x) (F' s x) (Ici 0) s) :
    HasDerivWithinAt (fun s ↦ ∫ x in (0 : ℝ)..1, F s x) (∫ x in (0 : ℝ)..1, F' t x) (Ici 0) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  let K : Set (ℝ × ℝ) := Icc 0 (t + 1) ×ˢ Icc 0 1
  have hK_sub : K ⊆ Ici 0 ×ˢ Icc 0 1 :=
    Set.prod_mono (fun s hs ↦ hs.1) Subset.rfl
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image
    ((hF'_cont.mono hK_sub).norm)
  let l : Filter ℝ := nhdsWithin t (Ici 0 \ {t})
  have hmem_l : Ico 0 (t + 1) ∈ nhdsWithin t (Ici 0) :=
    inter_mem_nhdsWithin _ (Iio_mem_nhds (by linarith))
  have hl_mem : ∀ᶠ s in l, s ∈ Ico (0 : ℝ) (t + 1) ∧ s ≠ t :=
    Filter.Eventually.and (nhdsWithin_mono t Set.sdiff_subset hmem_l)
      (Filter.Eventually.mono self_mem_nhdsWithin fun _ hs ↦ hs.2)
  have ht_icc : t ∈ Icc (0 : ℝ) (t + 1) := ⟨ht, by linarith⟩
  have h_meas : ∀ᶠ s in l,
      AEStronglyMeasurable (fun x ↦ (s - t)⁻¹ * (F s x - F t x)) (volume.restrict (Ioc 0 1)) := by
    refine hl_mem.mono fun s hs ↦ ?_
    have hc : ContinuousOn (fun x ↦ (s - t)⁻¹ * (F s x - F t x)) (Ioc 0 1) :=
      (continuousOn_const.mul ((hF_cont s hs.1.1).sub (hF_cont t ht))).mono Ioc_subset_Icc_self
    exact hc.aestronglyMeasurable measurableSet_Ioc
  have h_bound : ∃ C : ℝ, ∀ᶠ s in l,
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ‖(s - t)⁻¹ * (F s x - F t x)‖ ≤ C := by
    refine ⟨max M (0 : ℝ), hl_mem.mono fun s hs ↦ ?_⟩
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with x hx
    have hx_icc : x ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hx
    have hs_icc : s ∈ Icc (0 : ℝ) (t + 1) := ⟨hs.1.1, hs.1.2.le⟩
    have hmvt : ‖F s x - F t x‖ ≤ max M (0 : ℝ) * ‖s - t‖ :=
      (convex_Icc (0 : ℝ) (t + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun (r : ℝ) (hr : r ∈ Icc 0 (t + 1)) ↦
          (hF_deriv r hr.1 x hx_icc).mono (fun (z : ℝ) (hz : z ∈ Icc 0 (t + 1)) ↦ hz.1))
        (fun (r : ℝ) (hr : r ∈ Icc 0 (t + 1)) ↦
          (hM ⟨(r, x), ⟨hr, hx_icc⟩, rfl⟩).trans (le_max_left M (0 : ℝ)))
        ht_icc hs_icc
    have hne : |s - t| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hs.2)
    rw [Real.norm_eq_abs, abs_mul, abs_inv, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
    calc |s - t|⁻¹ * ‖F s x - F t x‖
        ≤ |s - t|⁻¹ * (max M (0 : ℝ) * |s - t|) := by gcongr; simpa [Real.norm_eq_abs] using hmvt
      _ = max M (0 : ℝ) := by rw [← mul_assoc, mul_comm |s - t|⁻¹ (max M (0 : ℝ)), mul_assoc,
          inv_mul_cancel₀ hne, mul_one]
  have h_lim : ∀ᵐ (x : ℝ) ∂volume.restrict (Ioc 0 1),
      Filter.Tendsto (fun s ↦ (s - t)⁻¹ * (F s x - F t x)) l (nhds (F' t x)) := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with x hx
    have hdx : Filter.Tendsto (fun s ↦ slope (fun r ↦ F r x) t s) l (nhds (F' t x)) :=
      (hasDerivWithinAt_iff_tendsto_slope).mp (hF_deriv t ht x (Ioc_subset_Icc_self hx))
    simpa only [slope_def_module, smul_eq_mul] using hdx
  have htend := tendsto_integral_filter_of_norm_le_const h_meas h_bound h_lim
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine htend.congr' ?_
  refine hl_mem.mono fun s hs ↦ ?_
  have hint_s : IntervalIntegrable (F s) volume 0 1 :=
    (hF_cont s hs.1.1).intervalIntegrable_of_Icc zero_le_one
  have hint_t : IntervalIntegrable (F t) volume 0 1 :=
    (hF_cont t ht).intervalIntegrable_of_Icc zero_le_one
  dsimp only
  rw [slope_def_module, smul_eq_mul, ← intervalIntegral.integral_sub hint_s hint_t,
    ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one]

private lemma contOn_derivWithin_mul_derivWithin {p f : ℝ → ℝ} (hp : ContDiff ℝ 1 p)
    (hf : ContDiffOn ℝ 2 f (Icc 0 1)) :
    ContinuousOn
      (fun x ↦ derivWithin (fun y ↦ p y * derivWithin f (Icc 0 1) y) (Icc 0 1) x) (Icc 0 1) := by
  have h1 : ContDiffOn ℝ 1 (derivWithin f (Icc 0 1)) (Icc 0 1) :=
    hf.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by norm_num)
  have h2 : ContDiffOn ℝ 0 (derivWithin (derivWithin f (Icc 0 1)) (Icc 0 1)) (Icc 0 1) :=
    h1.derivWithin (uniqueDiffOn_Icc zero_lt_one) (le_rfl : (0 : WithTop ℕ∞) + 1 ≤ 1)
  exact ((hp.continuous_deriv_one.continuousOn.mul h1.continuousOn).add
    (hp.continuous.continuousOn.mul h2.continuousOn)).congr fun x hx ↦
      deriv_mul_deriv_eq_on_Icc hp hf x hx

theorem h2ValLp_inner_contOn {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (Φ : IntervalH2) :
    @inner ℝ L2UnitInterval _ ((memLp_unitIntervalMeasure_of_continuousOn hf).toLp f)
        (h2ValLp Φ) =
      ∫ x in (0 : ℝ)..1, f x * h2ValRep Φ (projIcc 0 1 zero_le_one x) := by
  rw [inner_l2UnitInterval_eq_integral, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one]
  have hae1 : ((memLp_unitIntervalMeasure_of_continuousOn hf).toLp f : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioc 0 1)] f :=
    ae_Ioc_of_ae_unitInterval (memLp_unitIntervalMeasure_of_continuousOn hf).coeFn_toLp
  have hae2 : (h2ValLp Φ : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 1)]
      fun x ↦ h2ValRep Φ (projIcc 0 1 zero_le_one x) :=
    ae_Ioc_of_ae_unitInterval (h2ValLp_val_ae_eq_rep Φ)
  refine integral_congr_ae ?_
  filter_upwards [hae1, hae2] with x hx1 hx2
  rw [hx1, hx2]

private lemma sturmLiouvilleOpH2_contDiffOn_inner {p f : ℝ → ℝ} (hp : ContDiff ℝ 1 p)
    (hf : ContDiffOn ℝ 2 f (Icc 0 1)) (Φ : IntervalH2) :
    @inner ℝ L2UnitInterval _ (sturmLiouvilleOpH2 hp (h2OfContDiffOn hf)) (h2ValLp Φ) =
      -(∫ x in (0 : ℝ)..1,
        derivWithin (fun y ↦ p y * derivWithin f (Icc 0 1) y) (Icc 0 1) x *
          h2ValRep Φ (projIcc 0 1 zero_le_one x)) := by
  rw [inner_l2UnitInterval_eq_integral, ← intervalIntegral.integral_neg,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  refine integral_congr_ae ?_
  have hm := ae_Ioc_of_ae_unitInterval (memLp_sturmLiouvilleOp_contDiffOn_fun hp hf).coeFn_toLp
  have hae1 : (sturmLiouvilleOpH2 hp (h2OfContDiffOn hf) : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 1)]
      fun x ↦ -derivWithin (fun y ↦ p y * derivWithin f (Icc 0 1) y) (Icc 0 1) x := by
    rw [sturmLiouvilleOpH2_h2OfContDiffOn hp hf]
    filter_upwards [hm, ae_restrict_mem measurableSet_Ioc] with x hx hxm
    rw [hx, deriv_mul_deriv_eq_on_Icc hp hf x (Ioc_subset_Icc_self hxm)]
  have hae2 : (h2ValLp Φ : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 1)]
      fun x ↦ h2ValRep Φ (projIcc 0 1 zero_le_one x) :=
    ae_Ioc_of_ae_unitInterval (h2ValLp_val_ae_eq_rep Φ)
  filter_upwards [hae1, hae2] with x hx1 hx2
  rw [hx1, hx2]; ring

private lemma h2Deriv_grad_eq_integral (p : ℝ → ℝ) (u v : IntervalH2) :
    (∫ x in (0 : ℝ)..1, p x * h2DerivRep u (projIcc 0 1 zero_le_one x) *
        TauCeti.W1p.gradient (h2Lower v) x) =
      ∫ x in (0 : ℝ)..1, p x * h2DerivRep v (projIcc 0 1 zero_le_one x) *
        TauCeti.W1p.gradient (h2Lower u) x := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  refine integral_congr_ae ?_
  have hae1 := h2DerivRep_ae_eq_gradient v
  have hae2 := h2DerivRep_ae_eq_gradient u
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hae1 hae2
  filter_upwards [hae1, hae2] with x h1 h2
  rw [← h1, ← h2]; ring

/-- Spatial projection of the lifted reaction–diffusion right-hand side onto a Sobolev
$H^2(0, 1)$ system eigenfunction $\Phi \in D_{H^2}(\mathcal{A})$ satisfying
$\mathcal{A}\Phi = \lambda\Phi$: integration by parts in $H^2(0, 1)$ reduces the diffusion term
to $-\lambda \langle w, \Phi \rangle$. -/
theorem integral_liftedPdeRhs_mul_eigenfun {p wt a b : ℝ → ℝ} {Φ : IntervalH2} {lam qc ut u't : ℝ}
    (hp : ContDiff ℝ 1 p) (hw : ContDiffOn ℝ 2 wt (Icc 0 1))
    (hw0 : derivWithin wt (Icc 0 1) 0 = 0) (hw1 : wt 1 = 0)
    (hΦ : InSystemDomain Φ) (heig : sturmLiouvilleOpH2 hp Φ = lam • h2ValLp Φ)
    (ha : ContinuousOn a (Icc 0 1)) (hb : ContinuousOn b (Icc 0 1)) :
    ∫ x in (0 : ℝ)..1,
        (derivWithin (fun y ↦ p y * derivWithin wt (Icc 0 1) y) (Icc 0 1) x +
          qc * wt x + a x * ut + b x * u't) * h2ValRep Φ (projIcc 0 1 zero_le_one x) =
      (-lam + qc) * (∫ x in (0 : ℝ)..1, wt x * h2ValRep Φ (projIcc 0 1 zero_le_one x)) +
        (∫ x in (0 : ℝ)..1, a x * h2ValRep Φ (projIcc 0 1 zero_le_one x)) * ut +
        (∫ x in (0 : ℝ)..1, b x * h2ValRep Φ (projIcc 0 1 zero_le_one x)) * u't := by
  let Φr : ℝ → ℝ := fun x ↦ h2ValRep Φ (projIcc 0 1 zero_le_one x)
  have hΦr_cont : Continuous Φr := (h2ValRep Φ).continuous.comp continuous_projIcc
  have hint1 : IntervalIntegrable
      (fun x ↦ derivWithin (fun y ↦ p y * derivWithin wt (Icc 0 1) y) (Icc 0 1) x * Φr x)
      volume 0 1 :=
    ((contOn_derivWithin_mul_derivWithin hp hw).mul hΦr_cont.continuousOn).intervalIntegrable_of_Icc
      zero_le_one
  have hint2 : IntervalIntegrable (fun x ↦ qc * wt x * Φr x) volume 0 1 :=
    ((continuousOn_const.mul hw.continuousOn).mul hΦr_cont.continuousOn).intervalIntegrable_of_Icc
      zero_le_one
  have hint3 : IntervalIntegrable (fun x ↦ a x * ut * Φr x) volume 0 1 :=
    ((ha.mul continuousOn_const).mul hΦr_cont.continuousOn).intervalIntegrable_of_Icc zero_le_one
  have hint4 : IntervalIntegrable (fun x ↦ b x * u't * Φr x) volume 0 1 :=
    ((hb.mul continuousOn_const).mul hΦr_cont.continuousOn).intervalIntegrable_of_Icc zero_le_one
  have hsplit : (∫ x in (0 : ℝ)..1,
        (derivWithin (fun y ↦ p y * derivWithin wt (Icc 0 1) y) (Icc 0 1) x +
          qc * wt x + a x * ut + b x * u't) * Φr x) =
      (∫ x in (0 : ℝ)..1,
          derivWithin (fun y ↦ p y * derivWithin wt (Icc 0 1) y) (Icc 0 1) x * Φr x) +
        (∫ x in (0 : ℝ)..1, qc * wt x * Φr x) + (∫ x in (0 : ℝ)..1, a x * ut * Φr x) +
        (∫ x in (0 : ℝ)..1, b x * u't * Φr x) := by
    have hpt : (fun x ↦ (derivWithin (fun y ↦ p y * derivWithin wt (Icc 0 1) y) (Icc 0 1) x +
          qc * wt x + a x * ut + b x * u't) * Φr x) = fun x ↦
        derivWithin (fun y ↦ p y * derivWithin wt (Icc 0 1) y) (Icc 0 1) x * Φr x +
          qc * wt x * Φr x + a x * ut * Φr x + b x * u't * Φr x := by ext x; ring
    rw [hpt, intervalIntegral.integral_add ((hint1.add hint2).add hint3) hint4,
      intervalIntegral.integral_add (hint1.add hint2) hint3,
      intervalIntegral.integral_add hint1 hint2]
  let wH2 := h2OfContDiffOn hw
  have hsym := sturmLiouvilleOpH2_inner_symm hp
    (inSystemDomain_iff_inSturmLiouvilleDomain.mp (inSystemDomain_h2OfContDiffOn hw hw0 hw1))
    (inSystemDomain_iff_inSturmLiouvilleDomain.mp hΦ)
  rw [heig, real_inner_smul_right, h2ValLp_h2OfContDiffOn hw,
    h2ValLp_inner_contOn hw.continuousOn Φ, sturmLiouvilleOpH2_contDiffOn_inner hp hw Φ] at hsym
  have hsl : (∫ x in (0 : ℝ)..1,
        derivWithin (fun y ↦ p y * derivWithin wt (Icc 0 1) y) (Icc 0 1) x * Φr x) =
      -lam * ∫ x in (0 : ℝ)..1, wt x * Φr x := by linarith [hsym]
  have hqc : (∫ x in (0 : ℝ)..1, qc * wt x * Φr x) = qc * ∫ x in (0 : ℝ)..1, wt x * Φr x := by
    simpa only [mul_assoc] using intervalIntegral.integral_const_mul qc (fun x ↦ wt x * Φr x)
  have ha_int : (∫ x in (0 : ℝ)..1, a x * ut * Φr x) =
      (∫ x in (0 : ℝ)..1, a x * Φr x) * ut := by
    simpa only [mul_assoc, mul_comm, mul_left_comm] using
      intervalIntegral.integral_const_mul ut (fun x ↦ a x * Φr x)
  have hb_int : (∫ x in (0 : ℝ)..1, b x * u't * Φr x) =
      (∫ x in (0 : ℝ)..1, b x * Φr x) * u't := by
    simpa only [mul_assoc, mul_comm, mul_left_comm] using
      intervalIntegral.integral_const_mul u't (fun x ↦ b x * Φr x)
  rw [hsplit, hsl, hqc, ha_int, hb_int]; ring

/-- Lifted modal ODE for all $t \ge 0$ (including $t = 0$): if $w$ solves the homogeneous-boundary
lifted PDE on $[0, \infty) \times [0, 1]$, then for every $t \ge 0$ and Sobolev $H^2(0, 1)$
eigenfunction $\Phi \in D_{H^2}(\mathcal{A})$ with $\mathcal{A}\Phi = \lambda\Phi$,
$w_n(t) = \int_0^1 w(t, x)\Phi(x)\,dx$ satisfies
$\dot w_n(t) = (-\lambda + q_c) w_n(t) + a_n u(t) + b_n u'(t)$ within $[0, \infty)$. -/
theorem hasDerivWithinAt_liftedModalCoeff {p a b u u' : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    {Φ : IntervalH2} {lam qc t : ℝ}
    (hp : ContDiff ℝ 1 p) (hw : IsHomogeneousLiftedSol p qc a b w u u')
    (hw_cont : ContinuousOn (fun q : ℝ × ℝ ↦
      derivWithin (fun y ↦ p y * derivWithin (w q.1) (Icc 0 1) y) (Icc 0 1) q.2 +
        qc * w q.1 q.2 + a q.2 * u q.1 + b q.2 * u' q.1) (Ici 0 ×ˢ Icc 0 1))
    (ht : 0 ≤ t) (hΦ : InSystemDomain Φ) (heig : sturmLiouvilleOpH2 hp Φ = lam • h2ValLp Φ)
    (ha : ContinuousOn a (Icc 0 1)) (hb : ContinuousOn b (Icc 0 1)) :
    HasDerivWithinAt (fun s ↦ ∫ x in (0 : ℝ)..1, w s x * h2ValRep Φ (projIcc 0 1 zero_le_one x))
      ((-lam + qc) * (∫ x in (0 : ℝ)..1, w t x * h2ValRep Φ (projIcc 0 1 zero_le_one x)) +
        (∫ x in (0 : ℝ)..1, a x * h2ValRep Φ (projIcc 0 1 zero_le_one x)) * u t +
        (∫ x in (0 : ℝ)..1, b x * h2ValRep Φ (projIcc 0 1 zero_le_one x)) * u' t) (Ici 0) t := by
  let Φr : ℝ → ℝ := fun x ↦ h2ValRep Φ (projIcc 0 1 zero_le_one x)
  have hΦr_cont : Continuous Φr := (h2ValRep Φ).continuous.comp continuous_projIcc
  let rhs : ℝ → ℝ → ℝ := fun s x ↦
    derivWithin (fun y ↦ p y * derivWithin (w s) (Icc 0 1) y) (Icc 0 1) x +
      qc * w s x + a x * u s + b x * u' s
  have hder := hasDerivWithinAt_intervalIntegral_of_hasDerivWithinAt_Ici ht
    (F := fun s x ↦ w s x * Φr x) (F' := fun s x ↦ rhs s x * Φr x)
    (fun s hs ↦ (hw s hs).1.continuousOn.mul hΦr_cont.continuousOn)
    (hw_cont.mul (hΦr_cont.comp continuous_snd).continuousOn)
    (fun s hs x hx ↦ ((hw s hs).2.2.2 x hx).mul_const (Φr x))
  have hwt := hw t ht
  exact hder.congr_deriv
    (integral_liftedPdeRhs_mul_eigenfun hp hwt.1 hwt.2.1 hwt.2.2.1 hΦ heig ha hb)

/-- Interior ($t > 0$) two-sided lifted modal ODE from `hasDerivWithinAt_liftedModalCoeff`. -/
theorem hasDerivAt_liftedModalCoeff {p a b u u' : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    {Φ : IntervalH2} {lam qc t : ℝ}
    (hp : ContDiff ℝ 1 p) (hw : IsHomogeneousLiftedSol p qc a b w u u')
    (hw_cont : ContinuousOn (fun q : ℝ × ℝ ↦
      derivWithin (fun y ↦ p y * derivWithin (w q.1) (Icc 0 1) y) (Icc 0 1) q.2 +
        qc * w q.1 q.2 + a q.2 * u q.1 + b q.2 * u' q.1) (Ici 0 ×ˢ Icc 0 1))
    (ht : 0 < t) (hΦ : InSystemDomain Φ) (heig : sturmLiouvilleOpH2 hp Φ = lam • h2ValLp Φ)
    (ha : ContinuousOn a (Icc 0 1)) (hb : ContinuousOn b (Icc 0 1)) :
    HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..1, w s x * h2ValRep Φ (projIcc 0 1 zero_le_one x))
      ((-lam + qc) * (∫ x in (0 : ℝ)..1, w t x * h2ValRep Φ (projIcc 0 1 zero_le_one x)) +
        (∫ x in (0 : ℝ)..1, a x * h2ValRep Φ (projIcc 0 1 zero_le_one x)) * u t +
        (∫ x in (0 : ℝ)..1, b x * h2ValRep Φ (projIcc 0 1 zero_le_one x)) * u' t) t :=
  (hasDerivWithinAt_liftedModalCoeff hp hw hw_cont ht.le hΦ heig ha hb).hasDerivAt
    (Ici_mem_nhds ht)

/-- Modal boundary-actuation coefficient $\beta_n = (-\lambda_n + q_c) b_n + a_n$. -/
def modalControlCoeff (lam qc bn an : ℝ) : ℝ := (-lam + qc) * bn + an

theorem modalControlCoeff_def :
    modalControlCoeff = fun lam qc bn an ↦ (-lam + qc) * bn + an := by rfl

@[simp, grind =]
theorem modalControlCoeff_apply (lam qc bn an : ℝ) :
    modalControlCoeff lam qc bn an = (-lam + qc) * bn + an := by rfl

/-- Boundary evaluation formula for the modal control effectiveness coefficient against any Sobolev
$H^2(0, 1)$ eigenfunction $\Phi \in D_{H^2}(\mathcal{A})$ with $\mathcal{A}\Phi = \lambda\Phi$:
for any lifting profile $b \in C^2([0, 1])$ satisfying $b'(0) = 0$ and $b(1) = -1$,
$\beta_n = -p(1) \Phi'(1)$, independent of the interior choice of $b$ and of $q_c$. -/
theorem modalControlCoeff_eq_boundary {p b : ℝ → ℝ} {Φ : IntervalH2} {lam qc : ℝ}
    (hp : ContDiff ℝ 1 p) (hb : ContDiffOn ℝ 2 b (Icc 0 1))
    (hb0 : derivWithin b (Icc 0 1) 0 = 0) (hb1 : b 1 = -1)
    (hΦ : InSystemDomain Φ) (heig : sturmLiouvilleOpH2 hp Φ = lam • h2ValLp Φ) :
    modalControlCoeff lam qc
        (∫ x in (0 : ℝ)..1, b x * h2ValRep Φ (projIcc 0 1 zero_le_one x))
        (∫ x in (0 : ℝ)..1, liftingForcing p qc b x * h2ValRep Φ (projIcc 0 1 zero_le_one x)) =
      -p 1 * h2Deriv1 Φ := by
  let Φr : ℝ → ℝ := fun x ↦ h2ValRep Φ (projIcc 0 1 zero_le_one x)
  let bH2 := h2OfContDiffOn hb
  have h1 := sturmLiouvilleOpH2_inner_eq hp bH2 (h2Lower Φ)
  have h2 := sturmLiouvilleOpH2_inner_eq hp Φ (h2Lower bH2)
  have hb_d0 : h2Deriv0 bH2 = 0 := by rw [h2Deriv0_h2OfContDiffOn hb, hb0]
  have hb_v1 : h2Val1 bH2 = -1 := by rw [h2Val1_h2OfContDiffOn hb, hb1]
  rw [h1Val0_h2Lower, h1Val1_h2Lower, hΦ.2, hb_d0, ← h2ValLp_apply Φ] at h1
  rw [h1Val0_h2Lower, h1Val1_h2Lower, hΦ.1, hb_v1, ← h2ValLp_apply bH2] at h2
  rw [sturmLiouvilleOpH2_contDiffOn_inner hp hb Φ] at h1
  rw [heig, real_inner_smul_left, real_inner_comm (h2ValLp bH2) (h2ValLp Φ),
    h2ValLp_h2OfContDiffOn hb, h2ValLp_inner_contOn hb.continuousOn Φ] at h2
  have hmid := h2Deriv_grad_eq_integral p bH2 Φ
  have hΦr_cont : Continuous Φr := (h2ValRep Φ).continuous.comp continuous_projIcc
  have hint_slb : IntervalIntegrable (fun x ↦
      (-derivWithin (fun y ↦ p y * derivWithin b (Icc 0 1) y) (Icc 0 1) x) * Φr x) volume 0 1 :=
    (((contOn_derivWithin_mul_derivWithin hp hb).neg).mul
      hΦr_cont.continuousOn).intervalIntegrable_of_Icc zero_le_one
  have hint_qcb : IntervalIntegrable (fun x ↦ qc * (b x * Φr x)) volume 0 1 :=
    (continuousOn_const.mul (hb.continuousOn.mul hΦr_cont.continuousOn)).intervalIntegrable_of_Icc
      zero_le_one
  have han : (∫ x in (0 : ℝ)..1, liftingForcing p qc b x * Φr x) =
      (∫ x in (0 : ℝ)..1,
          (-derivWithin (fun y ↦ p y * derivWithin b (Icc 0 1) y) (Icc 0 1) x) * Φr x) -
        qc * ∫ x in (0 : ℝ)..1, b x * Φr x := by
    have hpt : (fun x ↦ liftingForcing p qc b x * Φr x) =
        fun x ↦ (-derivWithin (fun y ↦ p y * derivWithin b (Icc 0 1) y) (Icc 0 1) x) * Φr x -
          qc * (b x * Φr x) := by ext x; simp [liftingForcing_apply]; ring
    rw [hpt, intervalIntegral.integral_sub hint_slb hint_qcb, intervalIntegral.integral_const_mul]
  have hneg_int : (∫ x in (0 : ℝ)..1,
      (-derivWithin (fun y ↦ p y * derivWithin b (Icc 0 1) y) (Icc 0 1) x) * Φr x) =
      -(∫ x in (0 : ℝ)..1,
        derivWithin (fun y ↦ p y * derivWithin b (Icc 0 1) y) (Icc 0 1) x * Φr x) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [modalControlCoeff_apply, han, hneg_int]
  simp only [mul_zero, zero_mul, sub_zero, neg_zero, zero_add] at h1 h2
  linarith [h1, h2, hmid]

private lemma liftedState_pdeRhs_eq {p b u u' : ℝ → ℝ} {qc : ℝ} {z : ℝ → ℝ → ℝ}
    (hp : ContDiff ℝ 1 p) (hb : ContDiffOn ℝ 2 b (Icc 0 1))
    {s : ℝ} (hzs : ContDiffOn ℝ 2 (z s) (Icc 0 1)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    derivWithin (fun y ↦ p y * derivWithin (liftedState z b u s) (Icc 0 1) y) (Icc 0 1) x +
        qc * liftedState z b u s x + liftingForcing p qc b x * u s + b x * u' s =
      (derivWithin (fun y ↦ p y * derivWithin (z s) (Icc 0 1) y) (Icc 0 1) x + qc * z s x) +
        b x * u' s := by
  have hwt_deriv : ∀ y ∈ Icc (0 : ℝ) 1,
      derivWithin (liftedState z b u s) (Icc 0 1) y =
        derivWithin (z s) (Icc 0 1) y + derivWithin b (Icc 0 1) y * u s := fun y hy ↦ by
    have h1 : HasDerivWithinAt (z s) (derivWithin (z s) (Icc 0 1) y) (Icc 0 1) y :=
      ((hzs.contDiffWithinAt hy).differentiableWithinAt (by norm_num)).hasDerivWithinAt
    have h2 : HasDerivWithinAt (fun r ↦ b r * u s) (derivWithin b (Icc 0 1) y * u s) (Icc 0 1) y :=
      (((hb.contDiffWithinAt hy).differentiableWithinAt (by norm_num)).hasDerivWithinAt).mul_const
        (u s)
    exact (h1.add h2).derivWithin (uniqueDiffOn_Icc zero_lt_one y hy)
  have hdz : ContDiffOn ℝ 1 (derivWithin (z s) (Icc 0 1)) (Icc 0 1) :=
    hzs.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by norm_num)
  have hdb : ContDiffOn ℝ 1 (derivWithin b (Icc 0 1)) (Icc 0 1) :=
    hb.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by norm_num)
  have hpz_diff : DifferentiableWithinAt ℝ
      (fun y ↦ p y * derivWithin (z s) (Icc 0 1) y) (Icc 0 1) x :=
    ((hp.contDiffOn.mul hdz).contDiffWithinAt hx).differentiableWithinAt (by norm_num)
  have hpb_diff : DifferentiableWithinAt ℝ
      (fun y ↦ p y * derivWithin b (Icc 0 1) y) (Icc 0 1) x :=
    ((hp.contDiffOn.mul hdb).contDiffWithinAt hx).differentiableWithinAt (by norm_num)
  have hpw_eqOn : EqOn (fun y ↦ p y * derivWithin (liftedState z b u s) (Icc 0 1) y)
      (fun y ↦ p y * derivWithin (z s) (Icc 0 1) y +
        (p y * derivWithin b (Icc 0 1) y) * u s) (Icc 0 1) := fun y hy ↦ by
    dsimp only; rw [hwt_deriv y hy]; ring
  have hpw_deriv : derivWithin (fun y ↦ p y * derivWithin (liftedState z b u s) (Icc 0 1) y)
      (Icc 0 1) x =
      derivWithin (fun y ↦ p y * derivWithin (z s) (Icc 0 1) y) (Icc 0 1) x +
        derivWithin (fun y ↦ p y * derivWithin b (Icc 0 1) y) (Icc 0 1) x * u s := by
    rw [derivWithin_congr hpw_eqOn (hpw_eqOn hx)]
    exact ((hpz_diff.hasDerivWithinAt).add
      ((hpb_diff.hasDerivWithinAt).mul_const (u s))).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
  rw [hpw_deriv, liftedState_apply, liftingForcing_apply]
  ring

/-- Inverse-lifting modal ODE for all $t \ge 0$: if $z$ solves the reaction–diffusion boundary
control PDE with $u \in C^1([0, \infty))$ and lifting profile $b \in C^2([0, 1])$ satisfying
$b'(0) = 0$ and $b(1) = -1$, then for every $t \ge 0$ and Sobolev $H^2(0, 1)$ eigenfunction
$\Phi \in D_{H^2}(\mathcal{A})$ with eigenvalue $\lambda$,
$z_n(t) = \int_0^1 z(t, x)\Phi(x)\,dx$ satisfies
$\dot z_n(t) = (-\lambda + q_c) z_n(t) + \beta_n u(t)$ within $[0, \infty)$. -/
theorem hasDerivWithinAt_modalCoeff_of_lifted {p b u u' : ℝ → ℝ} {z : ℝ → ℝ → ℝ}
    {Φ : IntervalH2} {lam qc t : ℝ}
    (hp : ContDiff ℝ 1 p) (hb : ContDiffOn ℝ 2 b (Icc 0 1))
    (hb0 : derivWithin b (Icc 0 1) 0 = 0) (hb1 : b 1 = -1)
    (hu : ∀ s ≥ 0, HasDerivWithinAt u (u' s) (Ici 0) s) (hu' : ContinuousOn u' (Ici 0))
    (hz : IsReactionDiffusionSol p qc z u)
    (hz_cont : ContinuousOn (fun q : ℝ × ℝ ↦
      derivWithin (fun y ↦ p y * derivWithin (z q.1) (Icc 0 1) y) (Icc 0 1) q.2 +
        qc * z q.1 q.2) (Ici 0 ×ˢ Icc 0 1))
    (ht : 0 ≤ t) (hΦ : InSystemDomain Φ) (heig : sturmLiouvilleOpH2 hp Φ = lam • h2ValLp Φ) :
    HasDerivWithinAt (fun s ↦ ∫ x in (0 : ℝ)..1, z s x * h2ValRep Φ (projIcc 0 1 zero_le_one x))
      ((-lam + qc) * (∫ x in (0 : ℝ)..1, z t x * h2ValRep Φ (projIcc 0 1 zero_le_one x)) +
        modalControlCoeff lam qc
          (∫ x in (0 : ℝ)..1, b x * h2ValRep Φ (projIcc 0 1 zero_le_one x))
          (∫ x in (0 : ℝ)..1, liftingForcing p qc b x * h2ValRep Φ (projIcc 0 1 zero_le_one x)) *
          u t) (Ici 0) t := by
  let Φr : ℝ → ℝ := fun x ↦ h2ValRep Φ (projIcc 0 1 zero_le_one x)
  have hΦr_cont : Continuous Φr := (h2ValRep Φ).continuous.comp continuous_projIcc
  let w := liftedState z b u
  let a := liftingForcing p qc b
  have hw : IsHomogeneousLiftedSol p qc a b w u u' :=
    isHomogeneousLiftedSol_liftedState hp hb hb0 hb1 hu hz
  have hw_cont : ContinuousOn (fun q : ℝ × ℝ ↦
      derivWithin (fun y ↦ p y * derivWithin (w q.1) (Icc 0 1) y) (Icc 0 1) q.2 +
        qc * w q.1 q.2 + a q.2 * u q.1 + b q.2 * u' q.1) (Ici 0 ×ˢ Icc 0 1) :=
    (hz_cont.add ((hb.continuousOn.comp continuousOn_snd Set.mapsTo_snd_prod).mul
      (hu'.comp continuousOn_fst Set.mapsTo_fst_prod))).congr fun q hq ↦
        liftedState_pdeRhs_eq hp hb (hz q.1 hq.1).1 hq.2
  have ha_cont : ContinuousOn a (Icc 0 1) :=
    ((contOn_derivWithin_mul_derivWithin hp hb).neg).sub (continuousOn_const.mul hb.continuousOn)
  have hw_der := hasDerivWithinAt_liftedModalCoeff hp hw hw_cont ht hΦ heig ha_cont hb.continuousOn
  have hw_eq : ∀ s ≥ 0, (∫ x in (0 : ℝ)..1, w s x * Φr x) =
      (∫ x in (0 : ℝ)..1, z s x * Φr x) + (∫ x in (0 : ℝ)..1, b x * Φr x) * u s := fun s hs ↦ by
    have hz_int : IntervalIntegrable (fun x ↦ z s x * Φr x) volume 0 1 :=
      ((hz s hs).1.continuousOn.mul hΦr_cont.continuousOn).intervalIntegrable_of_Icc zero_le_one
    have hbu_int : IntervalIntegrable (fun x ↦ b x * u s * Φr x) volume 0 1 :=
      ((hb.continuousOn.mul continuousOn_const).mul
        hΦr_cont.continuousOn).intervalIntegrable_of_Icc zero_le_one
    have hpt : (fun x ↦ w s x * Φr x) = fun x ↦ z s x * Φr x + b x * u s * Φr x :=
      funext fun x ↦ by simp [w, liftedState_apply]; ring
    rw [hpt, intervalIntegral.integral_add hz_int hbu_int, show
      (∫ x in (0 : ℝ)..1, b x * u s * Φr x) = (∫ x in (0 : ℝ)..1, b x * Φr x) * u s from by
      simpa only [mul_assoc, mul_comm, mul_left_comm] using
        intervalIntegral.integral_const_mul (u s) (fun x ↦ b x * Φr x)]
  have hsub_der : HasDerivWithinAt
      (fun s ↦ (∫ x in (0 : ℝ)..1, w s x * Φr x) - (∫ x in (0 : ℝ)..1, b x * Φr x) * u s)
      ((-lam + qc) * (∫ x in (0 : ℝ)..1, z t x * Φr x) + modalControlCoeff lam qc
        (∫ x in (0 : ℝ)..1, b x * Φr x) (∫ x in (0 : ℝ)..1, a x * Φr x) * u t) (Ici 0) t := by
    refine (hw_der.sub ((hu t ht).const_mul _)).congr_deriv ?_
    rw [hw_eq t ht, modalControlCoeff_apply]; ring
  exact hsub_der.congr (fun s hs ↦ by rw [hw_eq s hs]; ring) (by rw [hw_eq t ht]; ring)

/-- Interior ($t > 0$) two-sided inverse-lifting modal ODE from
`hasDerivWithinAt_modalCoeff_of_lifted`. -/
theorem hasDerivAt_modalCoeff_of_lifted {p b u u' : ℝ → ℝ} {z : ℝ → ℝ → ℝ}
    {Φ : IntervalH2} {lam qc t : ℝ}
    (hp : ContDiff ℝ 1 p) (hb : ContDiffOn ℝ 2 b (Icc 0 1))
    (hb0 : derivWithin b (Icc 0 1) 0 = 0) (hb1 : b 1 = -1)
    (hu : ∀ s ≥ 0, HasDerivWithinAt u (u' s) (Ici 0) s) (hu' : ContinuousOn u' (Ici 0))
    (hz : IsReactionDiffusionSol p qc z u)
    (hz_cont : ContinuousOn (fun q : ℝ × ℝ ↦
      derivWithin (fun y ↦ p y * derivWithin (z q.1) (Icc 0 1) y) (Icc 0 1) q.2 +
        qc * z q.1 q.2) (Ici 0 ×ˢ Icc 0 1))
    (ht : 0 < t) (hΦ : InSystemDomain Φ) (heig : sturmLiouvilleOpH2 hp Φ = lam • h2ValLp Φ) :
    HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..1, z s x * h2ValRep Φ (projIcc 0 1 zero_le_one x))
      ((-lam + qc) * (∫ x in (0 : ℝ)..1, z t x * h2ValRep Φ (projIcc 0 1 zero_le_one x)) +
        modalControlCoeff lam qc
          (∫ x in (0 : ℝ)..1, b x * h2ValRep Φ (projIcc 0 1 zero_le_one x))
          (∫ x in (0 : ℝ)..1, liftingForcing p qc b x * h2ValRep Φ (projIcc 0 1 zero_le_one x)) *
          u t) t :=
  (hasDerivWithinAt_modalCoeff_of_lifted hp hb hb0 hb1 hu hu' hz hz_cont ht.le hΦ heig).hasDerivAt
    (Ici_mem_nhds ht)

/-- Direct modal ODE for all $t \ge 0$ (without auxiliary boundary-lifting differentiability
hypotheses on $u$) against any Sobolev $H^2(0, 1)$ eigenfunction $\Phi \in D_{H^2}(\mathcal{A})$
with $\mathcal{A}\Phi = \lambda\Phi$: integration by parts directly on $z(t, \cdot) \in H^2(0, 1)$
yields $\dot z_n(t) = (-\lambda + q_c) z_n(t) - p(1)\Phi'(1)\,u(t)$ within $[0, \infty)$. -/
theorem hasDerivWithinAt_modalCoeff_of_isReactionDiffusionSol {p u : ℝ → ℝ} {z : ℝ → ℝ → ℝ}
    {Φ : IntervalH2} {lam qc t : ℝ}
    (hp : ContDiff ℝ 1 p) (hz : IsReactionDiffusionSol p qc z u)
    (hz_cont : ContinuousOn (fun q : ℝ × ℝ ↦
      derivWithin (fun y ↦ p y * derivWithin (z q.1) (Icc 0 1) y) (Icc 0 1) q.2 +
        qc * z q.1 q.2) (Ici 0 ×ˢ Icc 0 1))
    (ht : 0 ≤ t) (hΦ : InSystemDomain Φ) (heig : sturmLiouvilleOpH2 hp Φ = lam • h2ValLp Φ) :
    HasDerivWithinAt (fun s ↦ ∫ x in (0 : ℝ)..1, z s x * h2ValRep Φ (projIcc 0 1 zero_le_one x))
      ((-lam + qc) * (∫ x in (0 : ℝ)..1, z t x * h2ValRep Φ (projIcc 0 1 zero_le_one x)) +
        (-p 1 * h2Deriv1 Φ) * u t) (Ici 0) t := by
  let Φr : ℝ → ℝ := fun x ↦ h2ValRep Φ (projIcc 0 1 zero_le_one x)
  have hΦr_cont : Continuous Φr := (h2ValRep Φ).continuous.comp continuous_projIcc
  let rhs : ℝ → ℝ → ℝ := fun s x ↦
    derivWithin (fun y ↦ p y * derivWithin (z s) (Icc 0 1) y) (Icc 0 1) x + qc * z s x
  have hder := hasDerivWithinAt_intervalIntegral_of_hasDerivWithinAt_Ici ht
    (F := fun s x ↦ z s x * Φr x) (F' := fun s x ↦ rhs s x * Φr x)
    (fun s hs ↦ (hz s hs).1.continuousOn.mul hΦr_cont.continuousOn)
    (hz_cont.mul (hΦr_cont.comp continuous_snd).continuousOn)
    (fun s hs x hx ↦ ((hz s hs).2.2.2 x hx).mul_const (Φr x))
  refine hder.congr_deriv ?_
  obtain ⟨hzt, hz0, hz1, -⟩ := hz t ht
  let zH2 := h2OfContDiffOn hzt
  have hint1 : IntervalIntegrable
      (fun x ↦ derivWithin (fun y ↦ p y * derivWithin (z t) (Icc 0 1) y) (Icc 0 1) x * Φr x)
      volume 0 1 :=
    ((contOn_derivWithin_mul_derivWithin hp hzt).mul
      hΦr_cont.continuousOn).intervalIntegrable_of_Icc zero_le_one
  have hint2 : IntervalIntegrable (fun x ↦ qc * z t x * Φr x) volume 0 1 :=
    ((continuousOn_const.mul hzt.continuousOn).mul hΦr_cont.continuousOn).intervalIntegrable_of_Icc
      zero_le_one
  have hsplit : (∫ x in (0 : ℝ)..1, rhs t x * Φr x) =
      (∫ x in (0 : ℝ)..1,
          derivWithin (fun y ↦ p y * derivWithin (z t) (Icc 0 1) y) (Icc 0 1) x * Φr x) +
        (∫ x in (0 : ℝ)..1, qc * z t x * Φr x) := by
    rw [show (fun x ↦ rhs t x * Φr x) = fun x ↦
        derivWithin (fun y ↦ p y * derivWithin (z t) (Icc 0 1) y) (Icc 0 1) x * Φr x +
          qc * z t x * Φr x from funext fun x ↦ by simp [rhs]; ring,
      intervalIntegral.integral_add hint1 hint2]
  have h1 := sturmLiouvilleOpH2_inner_eq hp zH2 (h2Lower Φ)
  have h2 := sturmLiouvilleOpH2_inner_eq hp Φ (h2Lower zH2)
  rw [h1Val0_h2Lower, h1Val1_h2Lower, hΦ.2, h2Deriv0_h2OfContDiffOn hzt, hz0,
    ← h2ValLp_apply Φ] at h1
  rw [h1Val0_h2Lower, h1Val1_h2Lower, hΦ.1, h2Val1_h2OfContDiffOn hzt, hz1,
    ← h2ValLp_apply zH2] at h2
  rw [sturmLiouvilleOpH2_contDiffOn_inner hp hzt Φ] at h1
  rw [heig, real_inner_smul_left, real_inner_comm (h2ValLp zH2) (h2ValLp Φ),
    h2ValLp_h2OfContDiffOn hzt, h2ValLp_inner_contOn hzt.continuousOn Φ] at h2
  have hmid := h2Deriv_grad_eq_integral p zH2 Φ
  have hqc : (∫ x in (0 : ℝ)..1, qc * z t x * Φr x) = qc * ∫ x in (0 : ℝ)..1, z t x * Φr x := by
    simpa only [mul_assoc] using intervalIntegral.integral_const_mul qc (fun x ↦ z t x * Φr x)
  rw [hsplit, hqc]
  simp only [mul_zero, zero_mul, sub_zero, neg_zero, zero_add] at h1 h2
  linarith [h1, h2, hmid]

/-- Interior ($t > 0$) two-sided direct modal ODE from
`hasDerivWithinAt_modalCoeff_of_isReactionDiffusionSol`. -/
theorem hasDerivAt_modalCoeff_of_isReactionDiffusionSol {p u : ℝ → ℝ} {z : ℝ → ℝ → ℝ}
    {Φ : IntervalH2} {lam qc t : ℝ}
    (hp : ContDiff ℝ 1 p) (hz : IsReactionDiffusionSol p qc z u)
    (hz_cont : ContinuousOn (fun q : ℝ × ℝ ↦
      derivWithin (fun y ↦ p y * derivWithin (z q.1) (Icc 0 1) y) (Icc 0 1) q.2 +
        qc * z q.1 q.2) (Ici 0 ×ˢ Icc 0 1))
    (ht : 0 < t) (hΦ : InSystemDomain Φ) (heig : sturmLiouvilleOpH2 hp Φ = lam • h2ValLp Φ) :
    HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..1, z s x * h2ValRep Φ (projIcc 0 1 zero_le_one x))
      ((-lam + qc) * (∫ x in (0 : ℝ)..1, z t x * h2ValRep Φ (projIcc 0 1 zero_le_one x)) +
        (-p 1 * h2Deriv1 Φ) * u t) t :=
  (hasDerivWithinAt_modalCoeff_of_isReactionDiffusionSol hp hz hz_cont ht.le hΦ heig).hasDerivAt
    (Ici_mem_nhds ht)

/-- Truncated $n_0 \times n_0$ diagonal modal state matrix
$A_{n_0} = \mathrm{diag}(-\lambda_0 + q_c, \dots, -\lambda_{n_0 - 1} + q_c)$. -/
def truncStateMatrix (n₀ : ℕ) (lam : ℕ → ℝ) (qc : ℝ) : Matrix (Fin n₀) (Fin n₀) ℝ :=
  Matrix.diagonal fun i ↦ -lam i.val + qc

theorem truncStateMatrix_def (n₀ : ℕ) (lam : ℕ → ℝ) (qc : ℝ) :
    truncStateMatrix n₀ lam qc = Matrix.diagonal fun i ↦ -lam i.val + qc := by rfl
@[simp, grind =] theorem truncStateMatrix_apply (n₀ : ℕ) (lam : ℕ → ℝ) (qc : ℝ) (i j : Fin n₀) :
    truncStateMatrix n₀ lam qc i j = if i = j then -lam i.val + qc else 0 := by
  rw [truncStateMatrix_def, Matrix.diagonal_apply]
/-- Truncated $n_0 \times 1$ modal input matrix
$B_{n_0} = [\beta_0, \dots, \beta_{n_0 - 1}]^{\mathsf{T}}$. -/
def truncInputMatrix (n₀ : ℕ) (β : ℕ → ℝ) : Matrix (Fin n₀) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ β i.val
theorem truncInputMatrix_def (n₀ : ℕ) (β : ℕ → ℝ) :
    truncInputMatrix n₀ β = Matrix.of fun i _ ↦ β i.val := by rfl
@[simp, grind =] theorem truncInputMatrix_apply (n₀ : ℕ) (β : ℕ → ℝ) (i : Fin n₀) (j : Fin 1) :
    truncInputMatrix n₀ β i j = β i.val := by rfl
/-- Assembles the first $n_0$ scalar modal ODEs on a set `s` into the vector state-space ODE
$\dot Z_{n_0}(t) = A_{n_0} Z_{n_0}(t) + B_{n_0} u(t)$. -/
theorem hasDerivWithinAt_truncModalVec {n₀ : ℕ} {lam β : ℕ → ℝ} {qc : ℝ} {z : ℕ → ℝ → ℝ}
    {u : ℝ → ℝ} {s : Set ℝ} {t : ℝ}
    (hz : ∀ i : Fin n₀, HasDerivWithinAt (z i.val)
      ((-lam i.val + qc) * z i.val t + β i.val * u t) s t) :
    HasDerivWithinAt (fun r (i : Fin n₀) ↦ z i.val r)
      (truncStateMatrix n₀ lam qc *ᵥ (fun i ↦ z i.val t) +
        truncInputMatrix n₀ β *ᵥ (fun _ ↦ u t)) s t := by
  rw [hasDerivWithinAt_pi]; intro i; refine (hz i).congr_deriv ?_
  rw [Pi.add_apply, truncStateMatrix_def, Matrix.mulVec_diagonal]; simp [Matrix.mulVec, dotProduct]
/-- Two-sided assembly of the first $n_0$ scalar modal ODEs into the vector state-space ODE
$\dot Z_{n_0}(t) = A_{n_0} Z_{n_0}(t) + B_{n_0} u(t)$. -/
theorem hasDerivAt_truncModalVec {n₀ : ℕ} {lam β : ℕ → ℝ} {qc : ℝ} {z : ℕ → ℝ → ℝ}
    {u : ℝ → ℝ} {t : ℝ}
    (hz : ∀ i : Fin n₀,
      HasDerivAt (z i.val) ((-lam i.val + qc) * z i.val t + β i.val * u t) t) :
    HasDerivAt (fun s (i : Fin n₀) ↦ z i.val s)
      (truncStateMatrix n₀ lam qc *ᵥ (fun i ↦ z i.val t) +
        truncInputMatrix n₀ β *ᵥ (fun _ ↦ u t)) t := by
  rw [hasDerivAt_pi]; intro i; refine (hz i).congr_deriv ?_
  rw [Pi.add_apply, truncStateMatrix_def, Matrix.mulVec_diagonal]; simp [Matrix.mulVec, dotProduct]

end Papers.arxiv_2511_11997
