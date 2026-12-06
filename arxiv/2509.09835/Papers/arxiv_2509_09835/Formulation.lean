module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Gwee, Mihail Zervos, "A
   Risk-Sensitive Ergodic Singular Stochastic Control Problem", arXiv:2509.09835v1,
   https://arxiv.org/abs/2509.09835v1, DOI: https://doi.org/10.1137/24m166557x. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.CagladVariation
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Order.LiminfLimsup
public import TauCeti.Probability.BrownianMotion.Filtered

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Norm
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Measure.Stieltjes
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Problem Formulation, Assumptions, Controlled SDE, and HJB Equation

Lean 4 formalization of Sections 1–3 of Gwee and Zervos,
*A Risk-Sensitive Ergodic Singular Stochastic Control Problem* (`arXiv:2509.09835v1`),
under standard Lean axioms.

## Main declarations

- `Assumption1`: standing $C^1$ and uniform-ellipticity condition on drift `b` and diffusion `σ`
  (Assumption 1).
- `HMinus`, `HPlus`: Hamiltonian-type functions $H_-(x, \theta)$ and $H_+(x, \theta)$ from
  equations (10)–(11).
- `IsHMinusSplit`, `IsHPlusSplit`, `Assumption2`, `alphaMinus`, `alphaPlus`, `betaMinus`,
  `betaPlus`: shape and monotonicity splitting conditions on $H_\mp(\cdot, \theta)$ and canonical
  threshold extractors (Assumption 2).
- `erealLog`: `EReal`-valued logarithm on `ℝ≥0∞` avoiding real-valued integral totalization when
  exponential moments are infinite.
- `IsControlledState`, `IsAdmissibleControl`, `admissibleState`: controlled singular SDE (1) and
  the admissibility class $\mathcal{A}$ (Definition 1).
- `interventionPosCost`, `interventionNegCost`, `pathwiseTotalCost`, `totalCost`,
  `rawPerformanceIndex`, `performanceIndex`: pathwise singular intervention costs (4)–(5),
  finite-horizon cost $I_T$ (3), and risk-sensitive ergodic index $J_x(\theta, \xi)$ (2).
- `IsHJBSolution`: $C^2$ solution $(w, \lambda)$ to the variational HJB equation (15).

## Source correspondence

- `GweeZervos.tex` (`arXiv:2509.09835v1`):
  - Section 1, eqs. (1)–(5): `IsControlledState`, `interventionPosCost`, `interventionNegCost`,
    `pathwiseTotalCost`, `totalCost`, `rawPerformanceIndex`, `performanceIndex`.
  - Section 2, Assumption 1: `Assumption1`.
  - Section 2, Definition 1: `IsAdmissibleControl`, `admissibleState`.
  - Section 2, Assumption 2: `HMinus`, `HPlus`, `IsHMinusSplit`, `IsHPlusSplit`, `Assumption2`,
    `alphaMinus`, `alphaPlus`, `betaMinus`, `betaPlus`.
  - Section 3, eq. (15): `IsHJBSolution`.

## Formalization Notes

None for Sections 1–3 (`0 ≤ h x` in `Assumption2` reflects the paper's nonnegative sense of
"positive" matched by Examples 2–3 where $h(x) = c x^2$).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_09835

/-! ### 1. Standing Regularity & Ellipticity Assumption (Assumption 1) -/

section Assumption1Section

/-- Standing regularity and uniform-ellipticity condition on the drift `b` and diffusion `σ`
(Assumption 1): `b, σ ∈ C¹(ℝ, ℝ)` and `0 < σ(x)^2 < C` uniformly on `ℝ` for some `C > 0`. -/
@[nolint defsWithUnderscore]
def Assumption1 (b σ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 b ∧ ContDiff ℝ 1 σ ∧ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < σ x ^ 2 ∧ σ x ^ 2 < C

theorem assumption1_def (b σ : ℝ → ℝ) :
    Assumption1 b σ =
      (ContDiff ℝ 1 b ∧ ContDiff ℝ 1 σ ∧
        ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < σ x ^ 2 ∧ σ x ^ 2 < C) := by rfl

@[simp, grind =]
theorem assumption1_iff (b σ : ℝ → ℝ) :
    Assumption1 b σ ↔
      ContDiff ℝ 1 b ∧ ContDiff ℝ 1 σ ∧
        ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < σ x ^ 2 ∧ σ x ^ 2 < C := Iff.rfl

theorem Assumption1.contDiff_drift {b σ : ℝ → ℝ} (h : Assumption1 b σ) : ContDiff ℝ 1 b := h.1

theorem Assumption1.contDiff_diff {b σ : ℝ → ℝ} (h : Assumption1 b σ) : ContDiff ℝ 1 σ := h.2.1

theorem Assumption1.continuous_drift {b σ : ℝ → ℝ} (h : Assumption1 b σ) : Continuous b :=
  h.1.continuous

theorem Assumption1.continuous_diff {b σ : ℝ → ℝ} (h : Assumption1 b σ) : Continuous σ :=
  h.2.1.continuous

theorem Assumption1.exists_sq_bound {b σ : ℝ → ℝ} (h : Assumption1 b σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < σ x ^ 2 ∧ σ x ^ 2 < C := h.2.2

theorem Assumption1.sq_diff_pos {b σ : ℝ → ℝ} (h : Assumption1 b σ) (x : ℝ) : 0 < σ x ^ 2 :=
  (h.2.2.choose_spec.2 x).1

theorem Assumption1.diff_ne_zero {b σ : ℝ → ℝ} (h : Assumption1 b σ) (x : ℝ) : σ x ≠ 0 := by
  intro h0
  have hpos := h.sq_diff_pos x
  rw [h0] at hpos
  norm_num at hpos

theorem Assumption1.sq_diff_ne_zero {b σ : ℝ → ℝ} (h : Assumption1 b σ) (x : ℝ) : σ x ^ 2 ≠ 0 :=
  (h.sq_diff_pos x).ne'

/-- Constant drift and nonzero constant diffusion satisfy `Assumption1`. -/
theorem assumption1_const {b0 σ0 : ℝ} (hσ0 : σ0 ≠ 0) :
    Assumption1 (fun _ ↦ b0) (fun _ ↦ σ0) := by
  refine ⟨contDiff_const, contDiff_const, σ0 ^ 2 + 1, by positivity, fun _ ↦ ?_⟩
  exact ⟨sq_pos_of_ne_zero hσ0, lt_add_one _⟩

end Assumption1Section

/-! ### 2. Hamiltonian-Type Functions `HMinus` and `HPlus` -/

section Hamiltonians

/-- Lower Hamiltonian-type function $H_-(x, \theta)$ from eq. (10):
$\frac{1}{2}\theta \sigma(x)^2 k_+(x)^2 - \frac{1}{2}\sigma(x)^2 k_+'(x) - b(x)k_+(x) + h(x)$. -/
@[nolint defsWithUnderscore]
noncomputable def HMinus (b σ h kPos : ℝ → ℝ) (x θ : ℝ) : ℝ :=
  (1 / 2) * θ * σ x ^ 2 * kPos x ^ 2 - (1 / 2) * σ x ^ 2 * deriv kPos x - b x * kPos x + h x

/-- Upper Hamiltonian-type function $H_+(x, \theta)$ from eq. (11):
$\frac{1}{2}\theta \sigma(x)^2 k_-(x)^2 + \frac{1}{2}\sigma(x)^2 k_-'(x) + b(x)k_-(x) + h(x)$. -/
@[nolint defsWithUnderscore]
noncomputable def HPlus (b σ h kNeg : ℝ → ℝ) (x θ : ℝ) : ℝ :=
  (1 / 2) * θ * σ x ^ 2 * kNeg x ^ 2 + (1 / 2) * σ x ^ 2 * deriv kNeg x + b x * kNeg x + h x

theorem HMinus_def (b σ h kPos : ℝ → ℝ) :
    HMinus b σ h kPos = fun x θ ↦
      (1 / 2) * θ * σ x ^ 2 * kPos x ^ 2 - (1 / 2) * σ x ^ 2 * deriv kPos x -
        b x * kPos x + h x := by rfl

@[simp, grind =]
theorem HMinus_apply (b σ h kPos : ℝ → ℝ) (x θ : ℝ) :
    HMinus b σ h kPos x θ =
      (1 / 2) * θ * σ x ^ 2 * kPos x ^ 2 - (1 / 2) * σ x ^ 2 * deriv kPos x -
        b x * kPos x + h x := by rfl

theorem HPlus_def (b σ h kNeg : ℝ → ℝ) :
    HPlus b σ h kNeg = fun x θ ↦
      (1 / 2) * θ * σ x ^ 2 * kNeg x ^ 2 + (1 / 2) * σ x ^ 2 * deriv kNeg x +
        b x * kNeg x + h x := by rfl

@[simp, grind =]
theorem HPlus_apply (b σ h kNeg : ℝ → ℝ) (x θ : ℝ) :
    HPlus b σ h kNeg x θ =
      (1 / 2) * θ * σ x ^ 2 * kNeg x ^ 2 + (1 / 2) * σ x ^ 2 * deriv kNeg x +
        b x * kNeg x + h x := by rfl

/-- Joint $C^1$ regularity of $(x, \theta) \mapsto H_-(x, \theta)$ when $b, \sigma, h \in C^1$
and $k_+ \in C^2$. -/
theorem contDiff_HMinus {b σ h kPos : ℝ → ℝ} (hb : ContDiff ℝ 1 b) (hσ : ContDiff ℝ 1 σ)
    (hh : ContDiff ℝ 1 h) (hk : ContDiff ℝ 2 kPos) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ HMinus b σ h kPos p.1 p.2) := by
  have hk1 : ContDiff ℝ 1 kPos := hk.of_le one_le_two
  have hdk : ContDiff ℝ 1 (deriv kPos) := hk.deriv' (n := 1)
  have h1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦
      (1 / 2 : ℝ) * p.2 * (σ p.1) ^ 2 * (kPos p.1) ^ 2) :=
    (((contDiff_const.mul contDiff_snd).mul ((hσ.comp contDiff_fst).pow 2)).mul
      ((hk1.comp contDiff_fst).pow 2))
  have h2 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦
      (1 / 2 : ℝ) * (σ p.1) ^ 2 * deriv kPos p.1) :=
    (contDiff_const.mul ((hσ.comp contDiff_fst).pow 2)).mul (hdk.comp contDiff_fst)
  have h3 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ b p.1 * kPos p.1) :=
    (hb.comp contDiff_fst).mul (hk1.comp contDiff_fst)
  simpa only [HMinus_apply, Function.comp_apply] using
    ((h1.sub h2).sub h3).add (hh.comp contDiff_fst)

/-- Spatial $C^1$ regularity of $x \mapsto H_-(x, \theta)$ for fixed $\theta$. -/
theorem contDiff_HMinus_fst {b σ h kPos : ℝ → ℝ} (hb : ContDiff ℝ 1 b) (hσ : ContDiff ℝ 1 σ)
    (hh : ContDiff ℝ 1 h) (hk : ContDiff ℝ 2 kPos) (θ : ℝ) :
    ContDiff ℝ 1 (fun x ↦ HMinus b σ h kPos x θ) :=
  (contDiff_HMinus hb hσ hh hk).comp (contDiff_id.prodMk contDiff_const)

/-- Joint continuity of $(x, \theta) \mapsto H_-(x, \theta)$. -/
theorem continuous_HMinus {b σ h kPos : ℝ → ℝ} (hb : ContDiff ℝ 1 b) (hσ : ContDiff ℝ 1 σ)
    (hh : ContDiff ℝ 1 h) (hk : ContDiff ℝ 2 kPos) :
    Continuous (fun p : ℝ × ℝ ↦ HMinus b σ h kPos p.1 p.2) :=
  (contDiff_HMinus hb hσ hh hk).continuous

/-- Spatial continuity of $x \mapsto H_-(x, \theta)$ for fixed $\theta$. -/
theorem continuous_HMinus_fst {b σ h kPos : ℝ → ℝ} (hb : ContDiff ℝ 1 b) (hσ : ContDiff ℝ 1 σ)
    (hh : ContDiff ℝ 1 h) (hk : ContDiff ℝ 2 kPos) (θ : ℝ) :
    Continuous (fun x ↦ HMinus b σ h kPos x θ) :=
  (contDiff_HMinus_fst hb hσ hh hk θ).continuous

/-- Joint $C^1$ regularity of $(x, \theta) \mapsto H_+(x, \theta)$ when $b, \sigma, h \in C^1$
and $k_- \in C^2$. -/
theorem contDiff_HPlus {b σ h kNeg : ℝ → ℝ} (hb : ContDiff ℝ 1 b) (hσ : ContDiff ℝ 1 σ)
    (hh : ContDiff ℝ 1 h) (hk : ContDiff ℝ 2 kNeg) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ HPlus b σ h kNeg p.1 p.2) := by
  have hk1 : ContDiff ℝ 1 kNeg := hk.of_le one_le_two
  have hdk : ContDiff ℝ 1 (deriv kNeg) := hk.deriv' (n := 1)
  have h1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦
      (1 / 2 : ℝ) * p.2 * (σ p.1) ^ 2 * (kNeg p.1) ^ 2) :=
    (((contDiff_const.mul contDiff_snd).mul ((hσ.comp contDiff_fst).pow 2)).mul
      ((hk1.comp contDiff_fst).pow 2))
  have h2 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦
      (1 / 2 : ℝ) * (σ p.1) ^ 2 * deriv kNeg p.1) :=
    (contDiff_const.mul ((hσ.comp contDiff_fst).pow 2)).mul (hdk.comp contDiff_fst)
  have h3 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ b p.1 * kNeg p.1) :=
    (hb.comp contDiff_fst).mul (hk1.comp contDiff_fst)
  simpa only [HPlus_apply, Function.comp_apply] using
    ((h1.add h2).add h3).add (hh.comp contDiff_fst)

/-- Spatial $C^1$ regularity of $x \mapsto H_+(x, \theta)$ for fixed $\theta$. -/
theorem contDiff_HPlus_fst {b σ h kNeg : ℝ → ℝ} (hb : ContDiff ℝ 1 b) (hσ : ContDiff ℝ 1 σ)
    (hh : ContDiff ℝ 1 h) (hk : ContDiff ℝ 2 kNeg) (θ : ℝ) :
    ContDiff ℝ 1 (fun x ↦ HPlus b σ h kNeg x θ) :=
  (contDiff_HPlus hb hσ hh hk).comp (contDiff_id.prodMk contDiff_const)

/-- Joint continuity of $(x, \theta) \mapsto H_+(x, \theta)$. -/
theorem continuous_HPlus {b σ h kNeg : ℝ → ℝ} (hb : ContDiff ℝ 1 b) (hσ : ContDiff ℝ 1 σ)
    (hh : ContDiff ℝ 1 h) (hk : ContDiff ℝ 2 kNeg) :
    Continuous (fun p : ℝ × ℝ ↦ HPlus b σ h kNeg p.1 p.2) :=
  (contDiff_HPlus hb hσ hh hk).continuous

/-- Spatial continuity of $x \mapsto H_+(x, \theta)$ for fixed $\theta$. -/
theorem continuous_HPlus_fst {b σ h kNeg : ℝ → ℝ} (hb : ContDiff ℝ 1 b) (hσ : ContDiff ℝ 1 σ)
    (hh : ContDiff ℝ 1 h) (hk : ContDiff ℝ 2 kNeg) (θ : ℝ) :
    Continuous (fun x ↦ HPlus b σ h kNeg x θ) :=
  (contDiff_HPlus_fst hb hσ hh hk θ).continuous

end Hamiltonians

/-! ### 3. Splitting Structure and Assumption 2 -/

section SplitHelpers

private def IsAbstractSplit (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  a ≤ b ∧
    StrictAntiOn f (Iio a) ∧
    (∀ x < a, 0 < f x) ∧
    (∀ x ∈ Ioo a b, f x < 0) ∧
    StrictMonoOn f (Ioi b) ∧
    (∀ x > b, 0 < f x)

private lemma abstractSplit_left_le {f : ℝ → ℝ} {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : IsAbstractSplit f a₁ b₁) (h₂ : IsAbstractSplit f a₂ b₂) : a₁ ≤ a₂ := by
  by_contra! hlt
  rcases lt_or_ge b₂ a₁ with hb | hb
  · let u : ℝ := (2 * b₂ + a₁) / 3
    let v : ℝ := (b₂ + 2 * a₁) / 3
    have huv : u < v := by dsimp [u, v]; linarith
    have hbu : b₂ < u := by dsimp [u]; linarith
    have hv_lt : v < a₁ := by dsimp [v]; linarith
    have h2 : f u < f v := h₂.2.2.2.2.1 hbu (hbu.trans huv) huv
    have h1 : f v < f u := h₁.2.1 (huv.trans hv_lt) hv_lt huv
    exact absurd (h2.trans h1) (lt_irrefl _)
  · let x : ℝ := (a₂ + a₁) / 2
    have hx2 : a₂ < x := by dsimp [x]; linarith
    have hx1 : x < a₁ := by dsimp [x]; linarith
    have hneg : f x < 0 := h₂.2.2.2.1 x ⟨hx2, hx1.trans_le hb⟩
    have hpos : 0 < f x := h₁.2.2.1 x hx1
    exact absurd (hpos.trans hneg) (lt_irrefl _)

private lemma abstractSplit_right_le {f : ℝ → ℝ} {a b₁ b₂ : ℝ}
    (h₁ : IsAbstractSplit f a b₁) (h₂ : IsAbstractSplit f a b₂) : b₁ ≤ b₂ := by
  by_contra! hlt
  let x : ℝ := (b₂ + b₁) / 2
  have hbx : b₂ < x := by dsimp [x]; linarith
  have hxb : x < b₁ := by dsimp [x]; linarith
  have hpos : 0 < f x := h₂.2.2.2.2.2 x hbx
  have hneg : f x < 0 := h₁.2.2.2.1 x ⟨h₂.1.trans_lt hbx, hxb⟩
  exact absurd (hpos.trans hneg) (lt_irrefl _)

private lemma abstractSplit_unique {f : ℝ → ℝ} {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : IsAbstractSplit f a₁ b₁) (h₂ : IsAbstractSplit f a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have ha : a₁ = a₂ := le_antisymm (abstractSplit_left_le h₁ h₂) (abstractSplit_left_le h₂ h₁)
  refine ⟨ha, ?_⟩
  subst ha
  exact le_antisymm (abstractSplit_right_le h₁ h₂) (abstractSplit_right_le h₂ h₁)

private lemma abstractSplit_nonneg_left {f : ℝ → ℝ} {a b : ℝ} (hf : Continuous f)
    (h : IsAbstractSplit f a b) : 0 ≤ f a := by
  have hlim : Tendsto f (𝓝[<] a) (𝓝 (f a)) :=
    hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x < a)
  exact (h.2.2.1 x hx).le

private lemma abstractSplit_nonneg_right {f : ℝ → ℝ} {a b : ℝ} (hf : Continuous f)
    (h : IsAbstractSplit f a b) : 0 ≤ f b := by
  have hlim : Tendsto f (𝓝[>] b) (𝓝 (f b)) :=
    hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : b < x)
  exact (h.2.2.2.2.2 x hx).le

private lemma abstractSplit_strictAntiOn_Iic {f : ℝ → ℝ} {a b : ℝ} (hf : Continuous f)
    (h : IsAbstractSplit f a b) : StrictAntiOn f (Iic a) := by
  intro x _ y hy hxy
  rcases lt_or_eq_of_le hy with hya | rfl
  · exact h.2.1 (hxy.trans hya) hya hxy
  · let z : ℝ := (x + y) / 2
    have hxz : x < z := by dsimp [z]; linarith
    have hzy : z < y := by dsimp [z]; linarith
    have hfzx : f z < f x := h.2.1 (hxz.trans hzy) hzy hxz
    have hfyz : f y ≤ f z := by
      have hlim : Tendsto f (𝓝[<] y) (𝓝 (f y)) :=
        hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT hzy] with u ⟨hzu, huy⟩
      exact (h.2.1 hzy huy hzu).le
    exact hfyz.trans_lt hfzx

private lemma abstractSplit_strictMonoOn_Ici {f : ℝ → ℝ} {a b : ℝ} (hf : Continuous f)
    (h : IsAbstractSplit f a b) : StrictMonoOn f (Ici b) := by
  intro x hx y _ hxy
  rcases lt_or_eq_of_le hx with hbx | rfl
  · exact h.2.2.2.2.1 hbx (hbx.trans hxy) hxy
  · let z : ℝ := (b + y) / 2
    have hbz : b < z := by dsimp [z]; linarith
    have hzy : z < y := by dsimp [z]; linarith
    have hfz : f z < f y := h.2.2.2.2.1 hbz (hbz.trans hzy) hzy
    have hfbz : f b ≤ f z := by
      have hlim : Tendsto f (𝓝[>] b) (𝓝 (f b)) :=
        hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT hbz] with u ⟨hbu, huz⟩
      exact (h.2.2.2.2.1 hbu hbz huz).le
    exact hfbz.trans_lt hfz

private lemma abstractSplit_eq_zero_of_lt {f : ℝ → ℝ} {a b : ℝ} (hf : Continuous f)
    (h : IsAbstractSplit f a b) (hab : a < b) : f a = 0 ∧ f b = 0 := by
  have ha_le : f a ≤ 0 := by
    have ht : Tendsto (fun n : ℕ ↦ a + (b - a) / ((n : ℝ) + 2)) atTop (𝓝 a) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (b - a) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.add hdiv
    refine le_of_tendsto (hf.continuousAt.tendsto.comp ht) (.of_forall fun n ↦ ?_)
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hn1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    refine (h.2.2.2.1 _ ⟨?_, ?_⟩).le
    · linarith [div_pos (sub_pos.mpr hab) hn]
    · have hlt : (b - a) / ((n : ℝ) + 2) < b - a :=
        (div_lt_iff₀ hn).mpr (by nlinarith [sub_pos.mpr hab])
      linarith
  have hb_le : f b ≤ 0 := by
    have ht : Tendsto (fun n : ℕ ↦ b - (b - a) / ((n : ℝ) + 2)) atTop (𝓝 b) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (b - a) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.sub hdiv
    refine le_of_tendsto (hf.continuousAt.tendsto.comp ht) (.of_forall fun n ↦ ?_)
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hn1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    refine (h.2.2.2.1 _ ⟨?_, ?_⟩).le
    · have hlt : (b - a) / ((n : ℝ) + 2) < b - a :=
        (div_lt_iff₀ hn).mpr (by nlinarith [sub_pos.mpr hab])
      linarith
    · linarith [div_pos (sub_pos.mpr hab) hn]
  exact ⟨le_antisymm ha_le (abstractSplit_nonneg_left hf h),
    le_antisymm hb_le (abstractSplit_nonneg_right hf h)⟩

end SplitHelpers

section Assumption2Section

/-- Splitting property (13) of Assumption 2 for $H_-(\cdot, \theta)$ at thresholds
$\alpha_- \le \alpha_+$. -/
@[nolint defsWithUnderscore]
def IsHMinusSplit (b σ h kPos : ℝ → ℝ) (θ aMinus aPlus : ℝ) : Prop :=
  aMinus ≤ aPlus ∧
    StrictAntiOn (fun x ↦ HMinus b σ h kPos x θ) (Iio aMinus) ∧
    (∀ x < aMinus, 0 < HMinus b σ h kPos x θ) ∧
    (∀ x ∈ Ioo aMinus aPlus, HMinus b σ h kPos x θ < 0) ∧
    StrictMonoOn (fun x ↦ HMinus b σ h kPos x θ) (Ioi aPlus) ∧
    (∀ x > aPlus, 0 < HMinus b σ h kPos x θ)

/-- Splitting property (14) of Assumption 2 for $H_+(\cdot, \theta)$ at thresholds
$\beta_- \le \beta_+$. -/
@[nolint defsWithUnderscore]
def IsHPlusSplit (b σ h kNeg : ℝ → ℝ) (θ bMinus bPlus : ℝ) : Prop :=
  bMinus ≤ bPlus ∧
    StrictAntiOn (fun x ↦ HPlus b σ h kNeg x θ) (Iio bMinus) ∧
    (∀ x < bMinus, 0 < HPlus b σ h kNeg x θ) ∧
    (∀ x ∈ Ioo bMinus bPlus, HPlus b σ h kNeg x θ < 0) ∧
    StrictMonoOn (fun x ↦ HPlus b σ h kNeg x θ) (Ioi bPlus) ∧
    (∀ x > bPlus, 0 < HPlus b σ h kNeg x θ)

theorem isHMinusSplit_def (b σ h kPos : ℝ → ℝ) (θ aMinus aPlus : ℝ) :
    IsHMinusSplit b σ h kPos θ aMinus aPlus =
      (aMinus ≤ aPlus ∧
        StrictAntiOn (fun x ↦ HMinus b σ h kPos x θ) (Iio aMinus) ∧
        (∀ x < aMinus, 0 < HMinus b σ h kPos x θ) ∧
        (∀ x ∈ Ioo aMinus aPlus, HMinus b σ h kPos x θ < 0) ∧
        StrictMonoOn (fun x ↦ HMinus b σ h kPos x θ) (Ioi aPlus) ∧
        (∀ x > aPlus, 0 < HMinus b σ h kPos x θ)) := by rfl

@[simp, grind =]
theorem isHMinusSplit_iff (b σ h kPos : ℝ → ℝ) (θ aMinus aPlus : ℝ) :
    IsHMinusSplit b σ h kPos θ aMinus aPlus ↔
      aMinus ≤ aPlus ∧
        StrictAntiOn (fun x ↦ HMinus b σ h kPos x θ) (Iio aMinus) ∧
        (∀ x < aMinus, 0 < HMinus b σ h kPos x θ) ∧
        (∀ x ∈ Ioo aMinus aPlus, HMinus b σ h kPos x θ < 0) ∧
        StrictMonoOn (fun x ↦ HMinus b σ h kPos x θ) (Ioi aPlus) ∧
        (∀ x > aPlus, 0 < HMinus b σ h kPos x θ) := Iff.rfl

theorem isHPlusSplit_def (b σ h kNeg : ℝ → ℝ) (θ bMinus bPlus : ℝ) :
    IsHPlusSplit b σ h kNeg θ bMinus bPlus =
      (bMinus ≤ bPlus ∧
        StrictAntiOn (fun x ↦ HPlus b σ h kNeg x θ) (Iio bMinus) ∧
        (∀ x < bMinus, 0 < HPlus b σ h kNeg x θ) ∧
        (∀ x ∈ Ioo bMinus bPlus, HPlus b σ h kNeg x θ < 0) ∧
        StrictMonoOn (fun x ↦ HPlus b σ h kNeg x θ) (Ioi bPlus) ∧
        (∀ x > bPlus, 0 < HPlus b σ h kNeg x θ)) := by rfl

@[simp, grind =]
theorem isHPlusSplit_iff (b σ h kNeg : ℝ → ℝ) (θ bMinus bPlus : ℝ) :
    IsHPlusSplit b σ h kNeg θ bMinus bPlus ↔
      bMinus ≤ bPlus ∧
        StrictAntiOn (fun x ↦ HPlus b σ h kNeg x θ) (Iio bMinus) ∧
        (∀ x < bMinus, 0 < HPlus b σ h kNeg x θ) ∧
        (∀ x ∈ Ioo bMinus bPlus, HPlus b σ h kNeg x θ < 0) ∧
        StrictMonoOn (fun x ↦ HPlus b σ h kNeg x θ) (Ioi bPlus) ∧
        (∀ x > bPlus, 0 < HPlus b σ h kNeg x θ) := Iff.rfl

private lemma isHMinusSplit_to_abstract {b σ h kPos : ℝ → ℝ} {θ aMinus aPlus : ℝ}
    (hs : IsHMinusSplit b σ h kPos θ aMinus aPlus) :
    IsAbstractSplit (fun x ↦ HMinus b σ h kPos x θ) aMinus aPlus := hs

private lemma isHPlusSplit_to_abstract {b σ h kNeg : ℝ → ℝ} {θ bMinus bPlus : ℝ}
    (hs : IsHPlusSplit b σ h kNeg θ bMinus bPlus) :
    IsAbstractSplit (fun x ↦ HPlus b σ h kNeg x θ) bMinus bPlus := hs

/-- Uniqueness of the splitting pair $(\alpha_-, \alpha_+)$ for $H_-(\cdot, \theta)$. -/
theorem IsHMinusSplit.unique {b σ h kPos : ℝ → ℝ} {θ a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : IsHMinusSplit b σ h kPos θ a₁ b₁) (h₂ : IsHMinusSplit b σ h kPos θ a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ :=
  abstractSplit_unique (isHMinusSplit_to_abstract h₁) (isHMinusSplit_to_abstract h₂)

/-- Uniqueness of the splitting pair $(\beta_-, \beta_+)$ for $H_+(\cdot, \theta)$. -/
theorem IsHPlusSplit.unique {b σ h kNeg : ℝ → ℝ} {θ a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : IsHPlusSplit b σ h kNeg θ a₁ b₁) (h₂ : IsHPlusSplit b σ h kNeg θ a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ :=
  abstractSplit_unique (isHPlusSplit_to_abstract h₁) (isHPlusSplit_to_abstract h₂)

/-- Under continuity of $H_-(\cdot, \theta)$, strict antitonicity extends to
$(-\infty, \alpha_-]$. -/
theorem IsHMinusSplit.strictAntiOn_Iic {b σ h kPos : ℝ → ℝ} {θ aMinus aPlus : ℝ}
    (hc : Continuous (fun x ↦ HMinus b σ h kPos x θ))
    (hs : IsHMinusSplit b σ h kPos θ aMinus aPlus) :
    StrictAntiOn (fun x ↦ HMinus b σ h kPos x θ) (Iic aMinus) :=
  abstractSplit_strictAntiOn_Iic (f := fun x ↦ HMinus b σ h kPos x θ) hc
    (isHMinusSplit_to_abstract hs)

/-- Under continuity of $H_-(\cdot, \theta)$, strict monotonicity extends to
$[\alpha_+, \infty)$. -/
theorem IsHMinusSplit.strictMonoOn_Ici {b σ h kPos : ℝ → ℝ} {θ aMinus aPlus : ℝ}
    (hc : Continuous (fun x ↦ HMinus b σ h kPos x θ))
    (hs : IsHMinusSplit b σ h kPos θ aMinus aPlus) :
    StrictMonoOn (fun x ↦ HMinus b σ h kPos x θ) (Ici aPlus) :=
  abstractSplit_strictMonoOn_Ici (f := fun x ↦ HMinus b σ h kPos x θ) hc
    (isHMinusSplit_to_abstract hs)

/-- Under continuity of $H_-(\cdot, \theta)$, $H_-(\alpha_-, \theta) \ge 0$. -/
theorem IsHMinusSplit.nonneg_left {b σ h kPos : ℝ → ℝ} {θ aMinus aPlus : ℝ}
    (hc : Continuous (fun x ↦ HMinus b σ h kPos x θ))
    (hs : IsHMinusSplit b σ h kPos θ aMinus aPlus) :
    0 ≤ HMinus b σ h kPos aMinus θ :=
  abstractSplit_nonneg_left (f := fun x ↦ HMinus b σ h kPos x θ) hc
    (isHMinusSplit_to_abstract hs)

/-- Under continuity of $H_-(\cdot, \theta)$, $H_-(\alpha_+, \theta) \ge 0$. -/
theorem IsHMinusSplit.nonneg_right {b σ h kPos : ℝ → ℝ} {θ aMinus aPlus : ℝ}
    (hc : Continuous (fun x ↦ HMinus b σ h kPos x θ))
    (hs : IsHMinusSplit b σ h kPos θ aMinus aPlus) :
    0 ≤ HMinus b σ h kPos aPlus θ :=
  abstractSplit_nonneg_right (f := fun x ↦ HMinus b σ h kPos x θ) hc
    (isHMinusSplit_to_abstract hs)

/-- Under continuity of $H_-(\cdot, \theta)$, if $\alpha_- < \alpha_+$ then $H_-$ vanishes at
both endpoints $\alpha_-$ and $\alpha_+$. -/
theorem IsHMinusSplit.eq_zero_of_lt {b σ h kPos : ℝ → ℝ} {θ aMinus aPlus : ℝ}
    (hc : Continuous (fun x ↦ HMinus b σ h kPos x θ))
    (hs : IsHMinusSplit b σ h kPos θ aMinus aPlus) (hlt : aMinus < aPlus) :
    HMinus b σ h kPos aMinus θ = 0 ∧ HMinus b σ h kPos aPlus θ = 0 :=
  abstractSplit_eq_zero_of_lt (f := fun x ↦ HMinus b σ h kPos x θ) hc
    (isHMinusSplit_to_abstract hs) hlt

/-- Under continuity of $H_+(\cdot, \theta)$, strict antitonicity extends to
$(-\infty, \beta_-]$. -/
theorem IsHPlusSplit.strictAntiOn_Iic {b σ h kNeg : ℝ → ℝ} {θ bMinus bPlus : ℝ}
    (hc : Continuous (fun x ↦ HPlus b σ h kNeg x θ))
    (hs : IsHPlusSplit b σ h kNeg θ bMinus bPlus) :
    StrictAntiOn (fun x ↦ HPlus b σ h kNeg x θ) (Iic bMinus) :=
  abstractSplit_strictAntiOn_Iic (f := fun x ↦ HPlus b σ h kNeg x θ) hc
    (isHPlusSplit_to_abstract hs)

/-- Under continuity of $H_+(\cdot, \theta)$, strict monotonicity extends to
$[\beta_+, \infty)$. -/
theorem IsHPlusSplit.strictMonoOn_Ici {b σ h kNeg : ℝ → ℝ} {θ bMinus bPlus : ℝ}
    (hc : Continuous (fun x ↦ HPlus b σ h kNeg x θ))
    (hs : IsHPlusSplit b σ h kNeg θ bMinus bPlus) :
    StrictMonoOn (fun x ↦ HPlus b σ h kNeg x θ) (Ici bPlus) :=
  abstractSplit_strictMonoOn_Ici (f := fun x ↦ HPlus b σ h kNeg x θ) hc
    (isHPlusSplit_to_abstract hs)

/-- Under continuity of $H_+(\cdot, \theta)$, $H_+(\beta_-, \theta) \ge 0$. -/
theorem IsHPlusSplit.nonneg_left {b σ h kNeg : ℝ → ℝ} {θ bMinus bPlus : ℝ}
    (hc : Continuous (fun x ↦ HPlus b σ h kNeg x θ))
    (hs : IsHPlusSplit b σ h kNeg θ bMinus bPlus) :
    0 ≤ HPlus b σ h kNeg bMinus θ :=
  abstractSplit_nonneg_left (f := fun x ↦ HPlus b σ h kNeg x θ) hc
    (isHPlusSplit_to_abstract hs)

/-- Under continuity of $H_+(\cdot, \theta)$, $H_+(\beta_+, \theta) \ge 0$. -/
theorem IsHPlusSplit.nonneg_right {b σ h kNeg : ℝ → ℝ} {θ bMinus bPlus : ℝ}
    (hc : Continuous (fun x ↦ HPlus b σ h kNeg x θ))
    (hs : IsHPlusSplit b σ h kNeg θ bMinus bPlus) :
    0 ≤ HPlus b σ h kNeg bPlus θ :=
  abstractSplit_nonneg_right (f := fun x ↦ HPlus b σ h kNeg x θ) hc
    (isHPlusSplit_to_abstract hs)

/-- Under continuity of $H_+(\cdot, \theta)$, if $\beta_- < \beta_+$ then $H_+$ vanishes at
both endpoints $\beta_-$ and $\beta_+$. -/
theorem IsHPlusSplit.eq_zero_of_lt {b σ h kNeg : ℝ → ℝ} {θ bMinus bPlus : ℝ}
    (hc : Continuous (fun x ↦ HPlus b σ h kNeg x θ))
    (hs : IsHPlusSplit b σ h kNeg θ bMinus bPlus) (hlt : bMinus < bPlus) :
    HPlus b σ h kNeg bMinus θ = 0 ∧ HPlus b σ h kNeg bPlus θ = 0 :=
  abstractSplit_eq_zero_of_lt (f := fun x ↦ HPlus b σ h kNeg x θ) hc
    (isHPlusSplit_to_abstract hs) hlt

/-- Standing cost-regularity, boundedness, growth, and Hamiltonian-splitting condition
(Assumption 2). Note that `0 ≤ h x` reflects the paper's nonnegative sense of "positive"
matched by Examples 2–3 where $h(x) = c x^2$. -/
@[nolint defsWithUnderscore]
def Assumption2 (b σ h kPos kNeg : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 h ∧
    (∀ x : ℝ, 0 ≤ h x) ∧
    ContDiff ℝ 2 kPos ∧
    ContDiff ℝ 2 kNeg ∧
    (∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 0 < kPos x ∧ kPos x < K ∧ 0 < kNeg x ∧ kNeg x < K) ∧
    ∀ θ : ℝ, 0 < θ →
      Tendsto (fun x ↦ HMinus b σ h kPos x θ) atBot atTop ∧
      Tendsto (fun x ↦ HPlus b σ h kNeg x θ) atTop atTop ∧
      (∃ aMinus aPlus : ℝ, IsHMinusSplit b σ h kPos θ aMinus aPlus) ∧
      (∃ bMinus bPlus : ℝ, IsHPlusSplit b σ h kNeg θ bMinus bPlus)

theorem assumption2_def (b σ h kPos kNeg : ℝ → ℝ) :
    Assumption2 b σ h kPos kNeg =
      (ContDiff ℝ 1 h ∧
        (∀ x : ℝ, 0 ≤ h x) ∧
        ContDiff ℝ 2 kPos ∧
        ContDiff ℝ 2 kNeg ∧
        (∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 0 < kPos x ∧ kPos x < K ∧ 0 < kNeg x ∧ kNeg x < K) ∧
        ∀ θ : ℝ, 0 < θ →
          Tendsto (fun x ↦ HMinus b σ h kPos x θ) atBot atTop ∧
          Tendsto (fun x ↦ HPlus b σ h kNeg x θ) atTop atTop ∧
          (∃ aMinus aPlus : ℝ, IsHMinusSplit b σ h kPos θ aMinus aPlus) ∧
          (∃ bMinus bPlus : ℝ, IsHPlusSplit b σ h kNeg θ bMinus bPlus)) := by rfl

@[simp, grind =]
theorem assumption2_iff (b σ h kPos kNeg : ℝ → ℝ) :
    Assumption2 b σ h kPos kNeg ↔
      ContDiff ℝ 1 h ∧
        (∀ x : ℝ, 0 ≤ h x) ∧
        ContDiff ℝ 2 kPos ∧
        ContDiff ℝ 2 kNeg ∧
        (∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 0 < kPos x ∧ kPos x < K ∧ 0 < kNeg x ∧ kNeg x < K) ∧
        ∀ θ : ℝ, 0 < θ →
          Tendsto (fun x ↦ HMinus b σ h kPos x θ) atBot atTop ∧
          Tendsto (fun x ↦ HPlus b σ h kNeg x θ) atTop atTop ∧
          (∃ aMinus aPlus : ℝ, IsHMinusSplit b σ h kPos θ aMinus aPlus) ∧
          (∃ bMinus bPlus : ℝ, IsHPlusSplit b σ h kNeg θ bMinus bPlus) := Iff.rfl

theorem Assumption2.contDiff_h {b σ h kPos kNeg : ℝ → ℝ}
    (ha : Assumption2 b σ h kPos kNeg) : ContDiff ℝ 1 h := ha.1

theorem Assumption2.continuous_h {b σ h kPos kNeg : ℝ → ℝ}
    (ha : Assumption2 b σ h kPos kNeg) : Continuous h := ha.1.continuous

theorem Assumption2.h_nonneg {b σ h kPos kNeg : ℝ → ℝ}
    (ha : Assumption2 b σ h kPos kNeg) (x : ℝ) : 0 ≤ h x := ha.2.1 x

theorem Assumption2.contDiff_kPos {b σ h kPos kNeg : ℝ → ℝ}
    (ha : Assumption2 b σ h kPos kNeg) : ContDiff ℝ 2 kPos := ha.2.2.1

theorem Assumption2.contDiff_kNeg {b σ h kPos kNeg : ℝ → ℝ}
    (ha : Assumption2 b σ h kPos kNeg) : ContDiff ℝ 2 kNeg := ha.2.2.2.1

theorem Assumption2.continuous_kPos {b σ h kPos kNeg : ℝ → ℝ}
    (ha : Assumption2 b σ h kPos kNeg) : Continuous kPos := ha.2.2.1.continuous

theorem Assumption2.continuous_kNeg {b σ h kPos kNeg : ℝ → ℝ}
    (ha : Assumption2 b σ h kPos kNeg) : Continuous kNeg := ha.2.2.2.1.continuous

theorem Assumption2.exists_k_bound {b σ h kPos kNeg : ℝ → ℝ}
    (ha : Assumption2 b σ h kPos kNeg) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 0 < kPos x ∧ kPos x < K ∧ 0 < kNeg x ∧ kNeg x < K :=
  ha.2.2.2.2.1

theorem Assumption2.kPos_pos {b σ h kPos kNeg : ℝ → ℝ}
    (ha : Assumption2 b σ h kPos kNeg) (x : ℝ) : 0 < kPos x :=
  (ha.2.2.2.2.1.choose_spec.2 x).1

theorem Assumption2.kNeg_pos {b σ h kPos kNeg : ℝ → ℝ}
    (ha : Assumption2 b σ h kPos kNeg) (x : ℝ) : 0 < kNeg x :=
  (ha.2.2.2.2.1.choose_spec.2 x).2.2.1

theorem Assumption2.tendsto_HMinus_atBot {b σ h kPos kNeg : ℝ → ℝ}
    (ha : Assumption2 b σ h kPos kNeg) {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun x ↦ HMinus b σ h kPos x θ) atBot atTop :=
  (ha.2.2.2.2.2 θ hθ).1

theorem Assumption2.tendsto_HPlus_atTop {b σ h kPos kNeg : ℝ → ℝ}
    (ha : Assumption2 b σ h kPos kNeg) {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun x ↦ HPlus b σ h kNeg x θ) atTop atTop :=
  (ha.2.2.2.2.2 θ hθ).2.1

theorem Assumption2.exists_HMinusSplit {b σ h kPos kNeg : ℝ → ℝ}
    (ha : Assumption2 b σ h kPos kNeg) {θ : ℝ} (hθ : 0 < θ) :
    ∃ aMinus aPlus : ℝ, IsHMinusSplit b σ h kPos θ aMinus aPlus :=
  (ha.2.2.2.2.2 θ hθ).2.2.1

theorem Assumption2.exists_HPlusSplit {b σ h kPos kNeg : ℝ → ℝ}
    (ha : Assumption2 b σ h kPos kNeg) {θ : ℝ} (hθ : 0 < θ) :
    ∃ bMinus bPlus : ℝ, IsHPlusSplit b σ h kNeg θ bMinus bPlus :=
  (ha.2.2.2.2.2 θ hθ).2.2.2

theorem Assumption2.contDiff_HMinus {b σ h kPos kNeg : ℝ → ℝ}
    (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ HMinus b σ h kPos p.1 p.2) :=
  _root_.Papers.arxiv_2509_09835.contDiff_HMinus h1.contDiff_drift h1.contDiff_diff
    h2.contDiff_h h2.contDiff_kPos

theorem Assumption2.contDiff_HPlus {b σ h kPos kNeg : ℝ → ℝ}
    (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ HPlus b σ h kNeg p.1 p.2) :=
  _root_.Papers.arxiv_2509_09835.contDiff_HPlus h1.contDiff_drift h1.contDiff_diff
    h2.contDiff_h h2.contDiff_kNeg

theorem Assumption2.continuous_HMinus_fst {b σ h kPos kNeg : ℝ → ℝ}
    (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg) (θ : ℝ) :
    Continuous (fun x ↦ HMinus b σ h kPos x θ) :=
  _root_.Papers.arxiv_2509_09835.continuous_HMinus_fst h1.contDiff_drift h1.contDiff_diff
    h2.contDiff_h h2.contDiff_kPos θ

theorem Assumption2.continuous_HPlus_fst {b σ h kPos kNeg : ℝ → ℝ}
    (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg) (θ : ℝ) :
    Continuous (fun x ↦ HPlus b σ h kNeg x θ) :=
  _root_.Papers.arxiv_2509_09835.continuous_HPlus_fst h1.contDiff_drift h1.contDiff_diff
    h2.contDiff_h h2.contDiff_kNeg θ

/-- Canonical lower threshold $\alpha_-(\theta)$ associated with `IsHMinusSplit`
(defaulting to `0` if no splitting exists). -/
@[nolint defsWithUnderscore]
noncomputable def alphaMinus (b σ h kPos : ℝ → ℝ) (θ : ℝ) : ℝ :=
  @dite _ (∃ aMinus aPlus : ℝ, IsHMinusSplit b σ h kPos θ aMinus aPlus)
    (Classical.propDecidable _) (fun hs ↦ hs.choose) (fun _ ↦ 0)

/-- Canonical upper threshold $\alpha_+(\theta)$ associated with `IsHMinusSplit`
(defaulting to `0` if no splitting exists). -/
@[nolint defsWithUnderscore]
noncomputable def alphaPlus (b σ h kPos : ℝ → ℝ) (θ : ℝ) : ℝ :=
  @dite _ (∃ aMinus aPlus : ℝ, IsHMinusSplit b σ h kPos θ aMinus aPlus)
    (Classical.propDecidable _) (fun hs ↦ hs.choose_spec.choose) (fun _ ↦ 0)

/-- Canonical lower threshold $\beta_-(\theta)$ associated with `IsHPlusSplit`
(defaulting to `0` if no splitting exists). -/
@[nolint defsWithUnderscore]
noncomputable def betaMinus (b σ h kNeg : ℝ → ℝ) (θ : ℝ) : ℝ :=
  @dite _ (∃ bMinus bPlus : ℝ, IsHPlusSplit b σ h kNeg θ bMinus bPlus)
    (Classical.propDecidable _) (fun hs ↦ hs.choose) (fun _ ↦ 0)

/-- Canonical upper threshold $\beta_+(\theta)$ associated with `IsHPlusSplit`
(defaulting to `0` if no splitting exists). -/
@[nolint defsWithUnderscore]
noncomputable def betaPlus (b σ h kNeg : ℝ → ℝ) (θ : ℝ) : ℝ :=
  @dite _ (∃ bMinus bPlus : ℝ, IsHPlusSplit b σ h kNeg θ bMinus bPlus)
    (Classical.propDecidable _) (fun hs ↦ hs.choose_spec.choose) (fun _ ↦ 0)

theorem alphaMinus_def (b σ h kPos : ℝ → ℝ) (θ : ℝ) :
    alphaMinus b σ h kPos θ =
      @dite _ (∃ aMinus aPlus : ℝ, IsHMinusSplit b σ h kPos θ aMinus aPlus)
        (Classical.propDecidable _) (fun hs ↦ hs.choose) (fun _ ↦ 0) := by rfl

theorem alphaPlus_def (b σ h kPos : ℝ → ℝ) (θ : ℝ) :
    alphaPlus b σ h kPos θ =
      @dite _ (∃ aMinus aPlus : ℝ, IsHMinusSplit b σ h kPos θ aMinus aPlus)
        (Classical.propDecidable _) (fun hs ↦ hs.choose_spec.choose) (fun _ ↦ 0) := by rfl

theorem betaMinus_def (b σ h kNeg : ℝ → ℝ) (θ : ℝ) :
    betaMinus b σ h kNeg θ =
      @dite _ (∃ bMinus bPlus : ℝ, IsHPlusSplit b σ h kNeg θ bMinus bPlus)
        (Classical.propDecidable _) (fun hs ↦ hs.choose) (fun _ ↦ 0) := by rfl

theorem betaPlus_def (b σ h kNeg : ℝ → ℝ) (θ : ℝ) :
    betaPlus b σ h kNeg θ =
      @dite _ (∃ bMinus bPlus : ℝ, IsHPlusSplit b σ h kNeg θ bMinus bPlus)
        (Classical.propDecidable _) (fun hs ↦ hs.choose_spec.choose) (fun _ ↦ 0) := by rfl

theorem isHMinusSplit_alpha_of_exists {b σ h kPos : ℝ → ℝ} {θ : ℝ}
    (hs : ∃ aMinus aPlus : ℝ, IsHMinusSplit b σ h kPos θ aMinus aPlus) :
    IsHMinusSplit b σ h kPos θ (alphaMinus b σ h kPos θ) (alphaPlus b σ h kPos θ) := by
  rw [alphaMinus_def, alphaPlus_def,
    @dite_eq_left _ (Classical.propDecidable _) hs,
    @dite_eq_left _ (Classical.propDecidable _) hs]
  exact hs.choose_spec.choose_spec

theorem isHMinusSplit_alpha {b σ h kPos kNeg : ℝ → ℝ}
    (ha : Assumption2 b σ h kPos kNeg) {θ : ℝ} (hθ : 0 < θ) :
    IsHMinusSplit b σ h kPos θ (alphaMinus b σ h kPos θ) (alphaPlus b σ h kPos θ) :=
  isHMinusSplit_alpha_of_exists (ha.exists_HMinusSplit hθ)

theorem alphaMinus_le_alphaPlus {b σ h kPos kNeg : ℝ → ℝ}
    (ha : Assumption2 b σ h kPos kNeg) {θ : ℝ} (hθ : 0 < θ) :
    alphaMinus b σ h kPos θ ≤ alphaPlus b σ h kPos θ :=
  (isHMinusSplit_alpha ha hθ).1

theorem eq_alpha_of_isHMinusSplit {b σ h kPos : ℝ → ℝ} {θ aMinus aPlus : ℝ}
    (hs : IsHMinusSplit b σ h kPos θ aMinus aPlus) :
    alphaMinus b σ h kPos θ = aMinus ∧ alphaPlus b σ h kPos θ = aPlus :=
  (isHMinusSplit_alpha_of_exists ⟨aMinus, aPlus, hs⟩).unique hs

theorem isHPlusSplit_beta_of_exists {b σ h kNeg : ℝ → ℝ} {θ : ℝ}
    (hs : ∃ bMinus bPlus : ℝ, IsHPlusSplit b σ h kNeg θ bMinus bPlus) :
    IsHPlusSplit b σ h kNeg θ (betaMinus b σ h kNeg θ) (betaPlus b σ h kNeg θ) := by
  rw [betaMinus_def, betaPlus_def,
    @dite_eq_left _ (Classical.propDecidable _) hs,
    @dite_eq_left _ (Classical.propDecidable _) hs]
  exact hs.choose_spec.choose_spec

theorem isHPlusSplit_beta {b σ h kPos kNeg : ℝ → ℝ}
    (ha : Assumption2 b σ h kPos kNeg) {θ : ℝ} (hθ : 0 < θ) :
    IsHPlusSplit b σ h kNeg θ (betaMinus b σ h kNeg θ) (betaPlus b σ h kNeg θ) :=
  isHPlusSplit_beta_of_exists (ha.exists_HPlusSplit hθ)

theorem betaMinus_le_betaPlus {b σ h kPos kNeg : ℝ → ℝ}
    (ha : Assumption2 b σ h kPos kNeg) {θ : ℝ} (hθ : 0 < θ) :
    betaMinus b σ h kNeg θ ≤ betaPlus b σ h kNeg θ :=
  (isHPlusSplit_beta ha hθ).1

theorem eq_beta_of_isHPlusSplit {b σ h kNeg : ℝ → ℝ} {θ bMinus bPlus : ℝ}
    (hs : IsHPlusSplit b σ h kNeg θ bMinus bPlus) :
    betaMinus b σ h kNeg θ = bMinus ∧ betaPlus b σ h kNeg θ = bPlus :=
  (isHPlusSplit_beta_of_exists ⟨bMinus, bPlus, hs⟩).unique hs

/-- Example 3 non-vacuity witness: zero drift, unit diffusion, quadratic running cost
$h(x) = x^2$, and unit proportional costs $k_+ = k_- = 1$ jointly satisfy `Assumption1` and
`Assumption2`. -/
theorem assumption1_and_assumption2_quadratic_witness :
    Assumption1 (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) ∧
      Assumption2 (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) (fun x ↦ x ^ 2)
        (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) := by
  refine ⟨assumption1_const one_ne_zero, ?_⟩
  have hh : ContDiff ℝ 1 (fun x : ℝ ↦ x ^ 2) := contDiff_id.pow 2
  refine ⟨hh, fun x ↦ sq_nonneg x, contDiff_const, contDiff_const,
    ⟨2, by norm_num, fun _ ↦ by norm_num⟩, fun θ hθ ↦ ?_⟩
  have hH_eq : ∀ x : ℝ,
      HMinus (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) (fun y ↦ y ^ 2) (fun _ ↦ (1 : ℝ)) x θ =
        (1 / 2 : ℝ) * θ + x ^ 2 := fun x ↦ by
    simp [HMinus_apply, deriv_const']
  have hHp_eq : ∀ x : ℝ,
      HPlus (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) (fun y ↦ y ^ 2) (fun _ ↦ (1 : ℝ)) x θ =
        (1 / 2 : ℝ) * θ + x ^ 2 := fun x ↦ by
    simp [HPlus_apply, deriv_const']
  have hlim_bot : Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) * θ + x ^ 2) atBot atTop := by
    refine Filter.tendsto_atTop.mpr fun M ↦ eventually_atBot.mpr ⟨-(|M| + 1), fun x hx ↦ ?_⟩
    have hsq : |M| + 1 ≤ x ^ 2 := by nlinarith [abs_nonneg M]
    linarith [le_abs_self M]
  have hlim_top : Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) * θ + x ^ 2) atTop atTop := by
    refine Filter.tendsto_atTop.mpr fun M ↦ eventually_atTop.mpr ⟨|M| + 1, fun x hx ↦ ?_⟩
    have hsq : |M| + 1 ≤ x ^ 2 := by nlinarith [abs_nonneg M]
    linarith [le_abs_self M]
  have hsplit : IsHMinusSplit (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) (fun x ↦ x ^ 2)
      (fun _ ↦ (1 : ℝ)) θ 0 0 := by
    refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy hxy
      dsimp only
      rw [hH_eq x, hH_eq y]
      have hsq : y ^ 2 < x ^ 2 := by nlinarith [mem_Iio.mp hx, mem_Iio.mp hy]
      linarith
    · intro x _
      rw [hH_eq x]
      nlinarith [sq_nonneg x]
    · intro x hx
      exfalso
      linarith [hx.1, hx.2]
    · intro x hx y hy hxy
      dsimp only
      rw [hH_eq x, hH_eq y]
      have hsq : x ^ 2 < y ^ 2 := by nlinarith [mem_Ioi.mp hx, mem_Ioi.mp hy]
      linarith
    · intro x _
      rw [hH_eq x]
      nlinarith [sq_nonneg x]
  have hsplitp : IsHPlusSplit (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) (fun x ↦ x ^ 2)
      (fun _ ↦ (1 : ℝ)) θ 0 0 := by
    refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy hxy
      dsimp only
      rw [hHp_eq x, hHp_eq y]
      have hsq : y ^ 2 < x ^ 2 := by nlinarith [mem_Iio.mp hx, mem_Iio.mp hy]
      linarith
    · intro x _
      rw [hHp_eq x]
      nlinarith [sq_nonneg x]
    · intro x hx
      exfalso
      linarith [hx.1, hx.2]
    · intro x hx y hy hxy
      dsimp only
      rw [hHp_eq x, hHp_eq y]
      have hsq : x ^ 2 < y ^ 2 := by nlinarith [mem_Ioi.mp hx, mem_Ioi.mp hy]
      linarith
    · intro x _
      rw [hHp_eq x]
      nlinarith [sq_nonneg x]
  refine ⟨?_, ?_, ⟨0, 0, hsplit⟩, ⟨0, 0, hsplitp⟩⟩
  · simpa only [hH_eq] using hlim_bot
  · simpa only [hHp_eq] using hlim_top

end Assumption2Section

/-! ### 4. Extended-Real Logarithm on `ℝ≥0∞` -/

section ERealLog

/-- `EReal`-valued logarithm on `ℝ≥0∞`, mapping `0 ↦ ⊥`, `⊤ ↦ ⊤`, and positive finite values
`e ↦ (Real.log e.toReal : EReal)`. This avoids Mathlib's `Real.log (∫ ...)` totalization to `0`
when exponential moments are infinite. -/
@[nolint defsWithUnderscore]
noncomputable def erealLog (e : ℝ≥0∞) : EReal :=
  if e = 0 then ⊥ else if e = ⊤ then ⊤ else (Real.log e.toReal : EReal)

theorem erealLog_def (e : ℝ≥0∞) :
    erealLog e = if e = 0 then ⊥ else if e = ⊤ then ⊤ else (Real.log e.toReal : EReal) := by
  rfl

@[simp, grind =]
theorem erealLog_zero : erealLog 0 = ⊥ := by
  simp [erealLog_def]

@[simp, grind =]
theorem erealLog_top : erealLog ⊤ = ⊤ := by
  simp [erealLog_def]

@[simp, grind =]
theorem erealLog_one : erealLog 1 = 0 := by
  simp [erealLog_def]

theorem erealLog_ofReal {r : ℝ} (hr : 0 < r) :
    erealLog (ENNReal.ofReal r) = (Real.log r : EReal) := by
  have hne0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hnet : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [erealLog_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hne0),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hnet), ENNReal.toReal_ofReal hr.le]

theorem erealLog_ofReal_of_nonpos {r : ℝ} (hr : r ≤ 0) :
    erealLog (ENNReal.ofReal r) = ⊥ := by
  rw [ENNReal.ofReal_eq_zero.mpr hr, erealLog_zero]

theorem erealLog_mono : Monotone erealLog := by
  intro a b hab
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [erealLog_zero]; exact bot_le
  rcases eq_or_ne b ⊤ with rfl | hbtop
  · rw [erealLog_top]; exact le_top
  have hatop : a ≠ ⊤ := ne_top_of_le_ne_top hbtop hab
  have hb0 : b ≠ 0 := ne_bot_of_le_ne_bot ha0 hab
  rw [erealLog_def, ite_eq_right_iff.mpr (fun h ↦ absurd h ha0),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hatop), erealLog_def,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hb0), ite_eq_right_iff.mpr (fun h ↦ absurd h hbtop)]
  exact EReal.coe_le_coe_iff.mpr
    (Real.log_le_log (ENNReal.toReal_pos ha0 hatop) (ENNReal.toReal_mono hbtop hab))

theorem erealLog_nonneg_of_one_le {e : ℝ≥0∞} (he : 1 ≤ e) : 0 ≤ erealLog e := by
  simpa only [erealLog_one] using erealLog_mono he

theorem erealLog_rpow {e : ℝ≥0∞} {r : ℝ} (hr : 0 < r) :
    erealLog (e ^ r) = (r : EReal) * erealLog e := by
  rcases eq_or_ne e 0 with rfl | he0
  · rw [ENNReal.zero_rpow_of_pos hr, erealLog_zero, EReal.coe_mul_bot_of_pos hr]
  rcases eq_or_ne e ⊤ with rfl | hetop
  · rw [ENNReal.top_rpow_of_pos hr, erealLog_top, EReal.coe_mul_top_of_pos hr]
  have hpow0 : e ^ r ≠ 0 := by
    simp [he0, hr.le]
  have hpowtop : e ^ r ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hr.le hetop
  rw [erealLog_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hpow0),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hpowtop), erealLog_def,
    ite_eq_right_iff.mpr (fun h ↦ absurd h he0), ite_eq_right_iff.mpr (fun h ↦ absurd h hetop),
    ← ENNReal.toReal_rpow, Real.log_rpow (ENNReal.toReal_pos he0 hetop), EReal.coe_mul]

theorem erealLog_lintegral_ofReal_eq_realLog_integral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : Ω → ℝ} (hf_int : Integrable f P) (hf_nn : 0 ≤ᵐ[P] f)
    (hpos : 0 < ∫ ω, f ω ∂P) :
    erealLog (∫⁻ ω, ENNReal.ofReal (f ω) ∂P) = (Real.log (∫ ω, f ω ∂P) : EReal) := by
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn, erealLog_ofReal hpos]

theorem erealLog_lintegral_ofReal_eq_top_of_not_integrable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : Ω → ℝ} (hf_meas : AEStronglyMeasurable f P) (hf_nn : 0 ≤ᵐ[P] f)
    (hnot : ¬ Integrable f P) :
    erealLog (∫⁻ ω, ENNReal.ofReal (f ω) ∂P) = ⊤ := by
  have htop : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P = ⊤ := by
    by_contra hne
    have hlt : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P < ⊤ := lt_top_iff_ne_top.mpr hne
    have hfin : HasFiniteIntegral f P := by
      refine lt_of_le_of_lt (lintegral_mono_ae ?_) hlt
      filter_upwards [hf_nn] with ω hω
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hω]
    exact hnot ⟨hf_meas, hfin⟩
  rw [htop, erealLog_top]

end ERealLog

/-! ### 5. Controlled Singular SDE, Admissibility Class $\mathcal{A}$, and Costs -/

section ControlProblem

/-- Controlled singular SDE (1): `ξ` is strongly adapted with càglàd finite-variation paths
vanishing at `0`, `Y` is a continuous Brownian Itô process with drift `b(X)` and diffusion `σ(X)`
starting at `Y_0 = x` `P`-a.s., and `X = Y + ξ`. -/
@[nolint defsWithUnderscore]
def IsControlledState {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (_hW : IsFilteredPreBrownianReal ℱ W P)
    (b σ : ℝ → ℝ) (x : ℝ) (ξ Y X : ℝ≥0 → Ω → ℝ) : Prop :=
  StronglyAdapted ℱ ξ ∧
    (∀ ω : Ω, IsCagladBVZero (fun t ↦ ξ t ω)) ∧
    IsItoProcess ℱ W P Y (fun t ω ↦ b (X t ω)) (fun t ω ↦ σ (X t ω)) ∧
    Y 0 =ᵐ[P] (fun _ ↦ x) ∧
    X = Y + ξ

theorem isControlledState_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (b σ : ℝ → ℝ) (x : ℝ) (ξ Y X : ℝ≥0 → Ω → ℝ) :
    IsControlledState hW b σ x ξ Y X =
      (StronglyAdapted ℱ ξ ∧
        (∀ ω : Ω, IsCagladBVZero (fun t ↦ ξ t ω)) ∧
        IsItoProcess ℱ W P Y (fun t ω ↦ b (X t ω)) (fun t ω ↦ σ (X t ω)) ∧
        Y 0 =ᵐ[P] (fun _ ↦ x) ∧
        X = Y + ξ) := by rfl

@[simp, grind =]
theorem isControlledState_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (b σ : ℝ → ℝ) (x : ℝ) (ξ Y X : ℝ≥0 → Ω → ℝ) :
    IsControlledState hW b σ x ξ Y X ↔
      StronglyAdapted ℱ ξ ∧
        (∀ ω : Ω, IsCagladBVZero (fun t ↦ ξ t ω)) ∧
        IsItoProcess ℱ W P Y (fun t ω ↦ b (X t ω)) (fun t ω ↦ σ (X t ω)) ∧
        Y 0 =ᵐ[P] (fun _ ↦ x) ∧
        X = Y + ξ := Iff.rfl

theorem IsControlledState.stronglyAdapted_control {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : IsFilteredPreBrownianReal ℱ W P} {b σ : ℝ → ℝ} {x : ℝ} {ξ Y X : ℝ≥0 → Ω → ℝ}
    (hc : IsControlledState hW b σ x ξ Y X) : StronglyAdapted ℱ ξ := hc.1

theorem IsControlledState.isCagladBVZero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : IsFilteredPreBrownianReal ℱ W P} {b σ : ℝ → ℝ} {x : ℝ} {ξ Y X : ℝ≥0 → Ω → ℝ}
    (hc : IsControlledState hW b σ x ξ Y X) (ω : Ω) : IsCagladBVZero (fun t ↦ ξ t ω) := hc.2.1 ω

theorem IsControlledState.isItoProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : IsFilteredPreBrownianReal ℱ W P} {b σ : ℝ → ℝ} {x : ℝ} {ξ Y X : ℝ≥0 → Ω → ℝ}
    (hc : IsControlledState hW b σ x ξ Y X) :
    IsItoProcess ℱ W P Y (fun t ω ↦ b (X t ω)) (fun t ω ↦ σ (X t ω)) := hc.2.2.1

theorem IsControlledState.init_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : IsFilteredPreBrownianReal ℱ W P} {b σ : ℝ → ℝ} {x : ℝ} {ξ Y X : ℝ≥0 → Ω → ℝ}
    (hc : IsControlledState hW b σ x ξ Y X) : Y 0 =ᵐ[P] (fun _ ↦ x) := hc.2.2.2.1

theorem IsControlledState.eq_add {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : IsFilteredPreBrownianReal ℱ W P} {b σ : ℝ → ℝ} {x : ℝ} {ξ Y X : ℝ≥0 → Ω → ℝ}
    (hc : IsControlledState hW b σ x ξ Y X) : X = Y + ξ := hc.2.2.2.2

theorem IsControlledState.stronglyAdapted_state {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : IsFilteredPreBrownianReal ℱ W P} {b σ : ℝ → ℝ} {x : ℝ} {ξ Y X : ℝ≥0 → Ω → ℝ}
    (hc : IsControlledState hW b σ x ξ Y X) : StronglyAdapted ℱ X := by
  rw [hc.eq_add]
  intro t
  exact (hc.isItoProcess.stronglyAdapted_X t).add (hc.stronglyAdapted_control t)

theorem IsControlledState.ae_isCaglad_state {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : IsFilteredPreBrownianReal ℱ W P} {b σ : ℝ → ℝ} {x : ℝ} {ξ Y X : ℝ≥0 → Ω → ℝ}
    (hc : IsControlledState hW b σ x ξ Y X) :
    ∀ᵐ ω ∂P, IsCaglad (fun t ↦ X t ω) := by
  filter_upwards [hc.isItoProcess.ae_continuous_X] with ω hY
  rw [hc.eq_add]
  exact hY.isCaglad.add (hc.isCagladBVZero ω).isCaglad

/-- Family $\mathcal{A}$ of admissible control strategies (Definition 1):
`ξ` is an adapted càglàd finite-variation control with $\xi_0 = 0$ such that SDE (1) admits a
$P$-indistinguishably unique non-explosive strong solution $X$ satisfying the subexponential growth
condition $\limsup_{T \uparrow \infty} \frac{1}{T} \ln \mathbb{E}[\exp(p |X_T|)] = 0$ for all
$p > 0$. -/
@[nolint defsWithUnderscore]
def IsAdmissibleControl {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (b σ : ℝ → ℝ) (x : ℝ) (ξ : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ X Y : ℝ≥0 → Ω → ℝ,
    IsControlledState hW b σ x ξ Y X ∧
    (∀ X' Y', IsControlledState hW b σ x ξ Y' X' → X' ≡ᵐ[P] X) ∧
    ∀ p : ℝ, 0 < p →
      Filter.limsup
        (fun T : ℝ≥0 ↦
          ((T : ℝ)⁻¹ : EReal) *
            erealLog (∫⁻ ω, ENNReal.ofReal (Real.exp (p * |X T ω|)) ∂P))
        atTop = (0 : EReal)

theorem isAdmissibleControl_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (b σ : ℝ → ℝ) (x : ℝ) (ξ : ℝ≥0 → Ω → ℝ) :
    IsAdmissibleControl hW b σ x ξ =
      (∃ X Y : ℝ≥0 → Ω → ℝ,
        IsControlledState hW b σ x ξ Y X ∧
        (∀ X' Y', IsControlledState hW b σ x ξ Y' X' → X' ≡ᵐ[P] X) ∧
        ∀ p : ℝ, 0 < p →
          Filter.limsup
            (fun T : ℝ≥0 ↦
              ((T : ℝ)⁻¹ : EReal) *
                erealLog (∫⁻ ω, ENNReal.ofReal (Real.exp (p * |X T ω|)) ∂P))
            atTop = (0 : EReal)) := by rfl

@[simp, grind =]
theorem isAdmissibleControl_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (b σ : ℝ → ℝ) (x : ℝ) (ξ : ℝ≥0 → Ω → ℝ) :
    IsAdmissibleControl hW b σ x ξ ↔
      ∃ X Y : ℝ≥0 → Ω → ℝ,
        IsControlledState hW b σ x ξ Y X ∧
        (∀ X' Y', IsControlledState hW b σ x ξ Y' X' → X' ≡ᵐ[P] X) ∧
        ∀ p : ℝ, 0 < p →
          Filter.limsup
            (fun T : ℝ≥0 ↦
              ((T : ℝ)⁻¹ : EReal) *
                erealLog (∫⁻ ω, ENNReal.ofReal (Real.exp (p * |X T ω|)) ∂P))
            atTop = (0 : EReal) := Iff.rfl

/-- Canonical state process $X$ associated with an admissible control $\xi \in \mathcal{A}$. -/
@[nolint defsWithUnderscore]
noncomputable def admissibleState {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : IsFilteredPreBrownianReal ℱ W P} {b σ : ℝ → ℝ} {x : ℝ} {ξ : ℝ≥0 → Ω → ℝ}
    (hξ : IsAdmissibleControl hW b σ x ξ) : ℝ≥0 → Ω → ℝ :=
  ((isAdmissibleControl_iff hW b σ x ξ).mp hξ).choose

theorem admissibleState_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {hW : IsFilteredPreBrownianReal ℱ W P}
    {b σ : ℝ → ℝ} {x : ℝ} {ξ : ℝ≥0 → Ω → ℝ} (hξ : IsAdmissibleControl hW b σ x ξ) :
    admissibleState hξ = ((isAdmissibleControl_iff hW b σ x ξ).mp hξ).choose := by rfl

theorem isControlledState_admissibleState {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : IsFilteredPreBrownianReal ℱ W P} {b σ : ℝ → ℝ} {x : ℝ} {ξ : ℝ≥0 → Ω → ℝ}
    (hξ : IsAdmissibleControl hW b σ x ξ) :
    ∃ Y : ℝ≥0 → Ω → ℝ, IsControlledState hW b σ x ξ Y (admissibleState hξ) := by
  let h := (isAdmissibleControl_iff hW b σ x ξ).mp hξ
  exact ⟨h.choose_spec.choose, h.choose_spec.choose_spec.1⟩

theorem isCagladBVZero_of_isAdmissibleControl {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : IsFilteredPreBrownianReal ℱ W P} {b σ : ℝ → ℝ} {x : ℝ} {ξ : ℝ≥0 → Ω → ℝ}
    (hξ : IsAdmissibleControl hW b σ x ξ) (ω : Ω) :
    IsCagladBVZero (fun t ↦ ξ t ω) :=
  (isControlledState_admissibleState hξ).choose_spec.isCagladBVZero ω

theorem stronglyAdapted_of_isAdmissibleControl {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : IsFilteredPreBrownianReal ℱ W P} {b σ : ℝ → ℝ} {x : ℝ} {ξ : ℝ≥0 → Ω → ℝ}
    (hξ : IsAdmissibleControl hW b σ x ξ) : StronglyAdapted ℱ ξ :=
  (isControlledState_admissibleState hξ).choose_spec.stronglyAdapted_control

theorem admissibleState_indist {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {hW : IsFilteredPreBrownianReal ℱ W P}
    {b σ : ℝ → ℝ} {x : ℝ} {ξ : ℝ≥0 → Ω → ℝ} (hξ : IsAdmissibleControl hW b σ x ξ)
    {X' Y' : ℝ≥0 → Ω → ℝ} (hc : IsControlledState hW b σ x ξ Y' X') :
    X' ≡ᵐ[P] admissibleState hξ :=
  ((isAdmissibleControl_iff hW b σ x ξ).mp hξ).choose_spec.choose_spec.2.1 X' Y' hc

theorem admissibleState_limsup_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : IsFilteredPreBrownianReal ℱ W P} {b σ : ℝ → ℝ} {x : ℝ} {ξ : ℝ≥0 → Ω → ℝ}
    (hξ : IsAdmissibleControl hW b σ x ξ) {p : ℝ} (hp : 0 < p) :
    Filter.limsup
      (fun T : ℝ≥0 ↦
        ((T : ℝ)⁻¹ : EReal) *
          erealLog (∫⁻ ω, ENNReal.ofReal (Real.exp (p * |admissibleState hξ T ω|)) ∂P))
      atTop = (0 : EReal) :=
  ((isAdmissibleControl_iff hW b σ x ξ).mp hξ).choose_spec.choose_spec.2.2 p hp

/-- On any probability space, `exp (p * |X T ω|) ≥ 1` for `0 ≤ p`, so the exponential growth
rate limsup in Definition 1 is nonnegative and therefore equals `0` iff it is `≤ 0`. -/
theorem admissible_limsup_eq_zero_iff_le_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) {p : ℝ} (hp : 0 ≤ p) :
    Filter.limsup
        (fun T : ℝ≥0 ↦
          ((T : ℝ)⁻¹ : EReal) *
            erealLog (∫⁻ ω, ENNReal.ofReal (Real.exp (p * |X T ω|)) ∂P))
        atTop = (0 : EReal) ↔
      Filter.limsup
          (fun T : ℝ≥0 ↦
            ((T : ℝ)⁻¹ : EReal) *
              erealLog (∫⁻ ω, ENNReal.ofReal (Real.exp (p * |X T ω|)) ∂P))
          atTop ≤ (0 : EReal) := by
  refine ⟨fun h ↦ le_of_eq h, fun hle ↦ le_antisymm hle ?_⟩
  refine Filter.le_limsup_of_frequently_le (Filter.Eventually.frequently ?_)
  refine Filter.Eventually.of_forall fun T ↦ ?_
  have hint_ge : 1 ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (p * |X T ω|)) ∂P := by
    calc (1 : ℝ≥0∞)
        = ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P := by simp
      _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (p * |X T ω|)) ∂P := by
          refine lintegral_mono fun ω ↦ ?_
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hp (abs_nonneg _)))
  have hlog : (0 : EReal) ≤ erealLog (∫⁻ ω, ENNReal.ofReal (Real.exp (p * |X T ω|)) ∂P) :=
    erealLog_nonneg_of_one_le hint_ge
  have hinv : (0 : EReal) ≤ ((T : ℝ)⁻¹ : EReal) :=
    EReal.coe_nonneg.mpr (inv_nonneg.mpr T.coe_nonneg)
  exact mul_nonneg hinv hlog

/-- Positive singular-intervention cost $\int_0^T k_+(X_t) \oplus \mathrm{d}\xi_t^+$ from eq. (4):
continuous Stieltjes integral against $(\xi^+)^{\mathrm{c}}$ on $(0, T]$ plus right-jump
integrals over $0 \le t \le T$. -/
@[nolint defsWithUnderscore]
noncomputable def interventionPosCost (kPos : ℝ → ℝ) (ξ : ℝ≥0 → ℝ) (hξ : IsCagladBVZero ξ)
    (X : ℝ≥0 → ℝ) (T : ℝ≥0) : ℝ :=
  (∫ t in Ioc 0 T, kPos (X t) ∂(cagladContPosStieltjes ξ hξ).measure) +
    ∑' t : ℝ≥0, if t ≤ T then ∫ r in (0 : ℝ)..cagladJumpPos ξ t, kPos (X t + r) else 0

theorem interventionPosCost_def (kPos : ℝ → ℝ) (ξ : ℝ≥0 → ℝ) (hξ : IsCagladBVZero ξ)
    (X : ℝ≥0 → ℝ) (T : ℝ≥0) :
    interventionPosCost kPos ξ hξ X T =
      (∫ t in Ioc 0 T, kPos (X t) ∂(cagladContPosStieltjes ξ hξ).measure) +
        ∑' t : ℝ≥0, if t ≤ T then ∫ r in (0 : ℝ)..cagladJumpPos ξ t, kPos (X t + r) else 0 := by
  rfl

@[simp, grind =]
theorem interventionPosCost_apply (kPos : ℝ → ℝ) (ξ : ℝ≥0 → ℝ) (hξ : IsCagladBVZero ξ)
    (X : ℝ≥0 → ℝ) (T : ℝ≥0) :
    interventionPosCost kPos ξ hξ X T =
      (∫ t in Ioc 0 T, kPos (X t) ∂(cagladContPosStieltjes ξ hξ).measure) +
        ∑' t : ℝ≥0, if t ≤ T then ∫ r in (0 : ℝ)..cagladJumpPos ξ t, kPos (X t + r) else 0 := by
  rfl

theorem interventionPosCost_nonneg {kPos : ℝ → ℝ} (hk : ∀ y : ℝ, 0 ≤ kPos y)
    (ξ : ℝ≥0 → ℝ) (hξ : IsCagladBVZero ξ) (X : ℝ≥0 → ℝ) (T : ℝ≥0) :
    0 ≤ interventionPosCost kPos ξ hξ X T := by
  rw [interventionPosCost_apply]
  refine add_nonneg (setIntegral_nonneg measurableSet_Ioc fun t _ ↦ hk (X t)) ?_
  refine tsum_nonneg fun t ↦ ?_
  split_ifs
  · exact intervalIntegral.integral_nonneg (cagladJumpPos_nonneg ξ t) fun r _ ↦ hk (X t + r)
  · exact le_rfl

/-- Negative singular-intervention cost $\int_0^T k_-(X_t) \ominus \mathrm{d}\xi_t^-$ from
eq. (5): continuous Stieltjes integral against $(\xi^-)^{\mathrm{c}}$ on $(0, T]$ plus
right-jump integrals over $0 \le t \le T$. -/
@[nolint defsWithUnderscore]
noncomputable def interventionNegCost (kNeg : ℝ → ℝ) (ξ : ℝ≥0 → ℝ) (hξ : IsCagladBVZero ξ)
    (X : ℝ≥0 → ℝ) (T : ℝ≥0) : ℝ :=
  (∫ t in Ioc 0 T, kNeg (X t) ∂(cagladContNegStieltjes ξ hξ).measure) +
    ∑' t : ℝ≥0, if t ≤ T then ∫ r in (0 : ℝ)..cagladJumpNeg ξ t, kNeg (X t - r) else 0

theorem interventionNegCost_def (kNeg : ℝ → ℝ) (ξ : ℝ≥0 → ℝ) (hξ : IsCagladBVZero ξ)
    (X : ℝ≥0 → ℝ) (T : ℝ≥0) :
    interventionNegCost kNeg ξ hξ X T =
      (∫ t in Ioc 0 T, kNeg (X t) ∂(cagladContNegStieltjes ξ hξ).measure) +
        ∑' t : ℝ≥0, if t ≤ T then ∫ r in (0 : ℝ)..cagladJumpNeg ξ t, kNeg (X t - r) else 0 := by
  rfl

@[simp, grind =]
theorem interventionNegCost_apply (kNeg : ℝ → ℝ) (ξ : ℝ≥0 → ℝ) (hξ : IsCagladBVZero ξ)
    (X : ℝ≥0 → ℝ) (T : ℝ≥0) :
    interventionNegCost kNeg ξ hξ X T =
      (∫ t in Ioc 0 T, kNeg (X t) ∂(cagladContNegStieltjes ξ hξ).measure) +
        ∑' t : ℝ≥0, if t ≤ T then ∫ r in (0 : ℝ)..cagladJumpNeg ξ t, kNeg (X t - r) else 0 := by
  rfl

theorem interventionNegCost_nonneg {kNeg : ℝ → ℝ} (hk : ∀ y : ℝ, 0 ≤ kNeg y)
    (ξ : ℝ≥0 → ℝ) (hξ : IsCagladBVZero ξ) (X : ℝ≥0 → ℝ) (T : ℝ≥0) :
    0 ≤ interventionNegCost kNeg ξ hξ X T := by
  rw [interventionNegCost_apply]
  refine add_nonneg (setIntegral_nonneg measurableSet_Ioc fun t _ ↦ hk (X t)) ?_
  refine tsum_nonneg fun t ↦ ?_
  split_ifs
  · exact intervalIntegral.integral_nonneg (cagladJumpNeg_nonneg ξ t) fun r _ ↦ hk (X t - r)
  · exact le_rfl

/-- Pathwise finite-horizon total cost $I_T(\xi)$ from eq. (3). -/
@[nolint defsWithUnderscore]
noncomputable def pathwiseTotalCost (h kPos kNeg : ℝ → ℝ) (ξ : ℝ≥0 → ℝ)
    (hξ : IsCagladBVZero ξ) (X : ℝ≥0 → ℝ) (T : ℝ≥0) : ℝ :=
  (∫ t in Ioc 0 T, h (X t) ∂nnvolume) +
    interventionPosCost kPos ξ hξ X T +
    interventionNegCost kNeg ξ hξ X T

theorem pathwiseTotalCost_def (h kPos kNeg : ℝ → ℝ) (ξ : ℝ≥0 → ℝ)
    (hξ : IsCagladBVZero ξ) (X : ℝ≥0 → ℝ) (T : ℝ≥0) :
    pathwiseTotalCost h kPos kNeg ξ hξ X T =
      (∫ t in Ioc 0 T, h (X t) ∂nnvolume) +
        interventionPosCost kPos ξ hξ X T +
        interventionNegCost kNeg ξ hξ X T := by rfl

@[simp, grind =]
theorem pathwiseTotalCost_apply (h kPos kNeg : ℝ → ℝ) (ξ : ℝ≥0 → ℝ)
    (hξ : IsCagladBVZero ξ) (X : ℝ≥0 → ℝ) (T : ℝ≥0) :
    pathwiseTotalCost h kPos kNeg ξ hξ X T =
      (∫ t in Ioc 0 T, h (X t) ∂nnvolume) +
        interventionPosCost kPos ξ hξ X T +
        interventionNegCost kNeg ξ hξ X T := by rfl

theorem pathwiseTotalCost_nonneg {h kPos kNeg : ℝ → ℝ} (hh : ∀ y : ℝ, 0 ≤ h y)
    (hkPos : ∀ y : ℝ, 0 ≤ kPos y) (hkNeg : ∀ y : ℝ, 0 ≤ kNeg y)
    (ξ : ℝ≥0 → ℝ) (hξ : IsCagladBVZero ξ) (X : ℝ≥0 → ℝ) (T : ℝ≥0) :
    0 ≤ pathwiseTotalCost h kPos kNeg ξ hξ X T := by
  rw [pathwiseTotalCost_apply]
  exact add_nonneg
    (add_nonneg (setIntegral_nonneg measurableSet_Ioc fun t _ ↦ hh (X t))
      (interventionPosCost_nonneg hkPos ξ hξ X T))
    (interventionNegCost_nonneg hkNeg ξ hξ X T)

/-- Sample-wise finite-horizon total cost process $\omega \mapsto I_T(\xi)(\omega)$. -/
@[nolint defsWithUnderscore]
noncomputable def totalCost {Ω : Type*} (h kPos kNeg : ℝ → ℝ) (ξ : ℝ≥0 → Ω → ℝ)
    (hξ : ∀ ω : Ω, IsCagladBVZero (fun t ↦ ξ t ω)) (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (ω : Ω) : ℝ :=
  pathwiseTotalCost h kPos kNeg (fun t ↦ ξ t ω) (hξ ω) (fun t ↦ X t ω) T

theorem totalCost_def {Ω : Type*} (h kPos kNeg : ℝ → ℝ) (ξ : ℝ≥0 → Ω → ℝ)
    (hξ : ∀ ω : Ω, IsCagladBVZero (fun t ↦ ξ t ω)) (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    totalCost h kPos kNeg ξ hξ X T =
      fun ω ↦ pathwiseTotalCost h kPos kNeg (fun t ↦ ξ t ω) (hξ ω) (fun t ↦ X t ω) T := by rfl

@[simp, grind =]
theorem totalCost_apply {Ω : Type*} (h kPos kNeg : ℝ → ℝ) (ξ : ℝ≥0 → Ω → ℝ)
    (hξ : ∀ ω : Ω, IsCagladBVZero (fun t ↦ ξ t ω)) (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    totalCost h kPos kNeg ξ hξ X T ω =
      pathwiseTotalCost h kPos kNeg (fun t ↦ ξ t ω) (hξ ω) (fun t ↦ X t ω) T := by rfl

theorem totalCost_nonneg {Ω : Type*} {h kPos kNeg : ℝ → ℝ} (hh : ∀ y : ℝ, 0 ≤ h y)
    (hkPos : ∀ y : ℝ, 0 ≤ kPos y) (hkNeg : ∀ y : ℝ, 0 ≤ kNeg y) (ξ : ℝ≥0 → Ω → ℝ)
    (hξ : ∀ ω : Ω, IsCagladBVZero (fun t ↦ ξ t ω)) (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    0 ≤ totalCost h kPos kNeg ξ hξ X T ω :=
  pathwiseTotalCost_nonneg hh hkPos hkNeg _ (hξ ω) _ T

/-- Risk-sensitive long-term average performance index $J_x(\theta, \xi)$ from eq. (2) evaluated
against an explicit state process `X`. -/
@[nolint defsWithUnderscore]
noncomputable def rawPerformanceIndex {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (h kPos kNeg : ℝ → ℝ) (θ : ℝ) (ξ : ℝ≥0 → Ω → ℝ)
    (hξ : ∀ ω : Ω, IsCagladBVZero (fun t ↦ ξ t ω)) (X : ℝ≥0 → Ω → ℝ) : EReal :=
  Filter.limsup
    (fun T : ℝ≥0 ↦
      (((θ * (T : ℝ))⁻¹ : ℝ) : EReal) *
        erealLog (∫⁻ ω, ENNReal.ofReal (Real.exp (θ * totalCost h kPos kNeg ξ hξ X T ω)) ∂P))
    atTop

theorem rawPerformanceIndex_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (h kPos kNeg : ℝ → ℝ) (θ : ℝ) (ξ : ℝ≥0 → Ω → ℝ)
    (hξ : ∀ ω : Ω, IsCagladBVZero (fun t ↦ ξ t ω)) (X : ℝ≥0 → Ω → ℝ) :
    rawPerformanceIndex P h kPos kNeg θ ξ hξ X =
      Filter.limsup
        (fun T : ℝ≥0 ↦
          (((θ * (T : ℝ))⁻¹ : ℝ) : EReal) *
            erealLog (∫⁻ ω,
              ENNReal.ofReal (Real.exp (θ * totalCost h kPos kNeg ξ hξ X T ω)) ∂P))
        atTop := by rfl

@[simp, grind =]
theorem rawPerformanceIndex_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (h kPos kNeg : ℝ → ℝ) (θ : ℝ) (ξ : ℝ≥0 → Ω → ℝ)
    (hξ : ∀ ω : Ω, IsCagladBVZero (fun t ↦ ξ t ω)) (X : ℝ≥0 → Ω → ℝ) :
    rawPerformanceIndex P h kPos kNeg θ ξ hξ X =
      Filter.limsup
        (fun T : ℝ≥0 ↦
          (((θ * (T : ℝ))⁻¹ : ℝ) : EReal) *
            erealLog (∫⁻ ω,
              ENNReal.ofReal (Real.exp (θ * totalCost h kPos kNeg ξ hξ X T ω)) ∂P))
        atTop := by rfl

/-- Risk-sensitive long-term average performance index $J_x(\theta, \xi)$ from eq. (2) for an
admissible control $\xi \in \mathcal{A}$, evaluated along its canonical state process
`admissibleState hξ`. -/
@[nolint defsWithUnderscore]
noncomputable def performanceIndex {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (b σ h kPos kNeg : ℝ → ℝ) (x θ : ℝ)
    (ξ : ℝ≥0 → Ω → ℝ) (hξ : IsAdmissibleControl hW b σ x ξ) : EReal :=
  rawPerformanceIndex P h kPos kNeg θ ξ (isCagladBVZero_of_isAdmissibleControl hξ)
    (admissibleState hξ)

theorem performanceIndex_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (b σ h kPos kNeg : ℝ → ℝ) (x θ : ℝ) (ξ : ℝ≥0 → Ω → ℝ)
    (hξ : IsAdmissibleControl hW b σ x ξ) :
    performanceIndex hW b σ h kPos kNeg x θ ξ hξ =
      rawPerformanceIndex P h kPos kNeg θ ξ (isCagladBVZero_of_isAdmissibleControl hξ)
        (admissibleState hξ) := by rfl

@[simp, grind =]
theorem performanceIndex_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (b σ h kPos kNeg : ℝ → ℝ) (x θ : ℝ) (ξ : ℝ≥0 → Ω → ℝ)
    (hξ : IsAdmissibleControl hW b σ x ξ) :
    performanceIndex hW b σ h kPos kNeg x θ ξ hξ =
      Filter.limsup
        (fun T : ℝ≥0 ↦
          (((θ * (T : ℝ))⁻¹ : ℝ) : EReal) *
            erealLog (∫⁻ ω,
              ENNReal.ofReal (Real.exp (θ * totalCost h kPos kNeg ξ
                (isCagladBVZero_of_isAdmissibleControl hξ)
                (admissibleState hξ) T ω)) ∂P))
        atTop := by rfl

/-- Invariance of `performanceIndex` across $P$-indistinguishable controlled state
representatives. -/
theorem performanceIndex_eq_of_isControlledState {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : IsFilteredPreBrownianReal ℱ W P} {b σ h kPos kNeg : ℝ → ℝ} {x θ : ℝ}
    {ξ : ℝ≥0 → Ω → ℝ} (hξ : IsAdmissibleControl hW b σ x ξ)
    {X Y : ℝ≥0 → Ω → ℝ} (hc : IsControlledState hW b σ x ξ Y X)
    (hξ_bv : ∀ ω : Ω, IsCagladBVZero (fun t ↦ ξ t ω)) :
    performanceIndex hW b σ h kPos kNeg x θ ξ hξ =
      rawPerformanceIndex P h kPos kNeg θ ξ hξ_bv X := by
  have hind := admissibleState_indist hξ hc
  rw [performanceIndex_def, rawPerformanceIndex_def, rawPerformanceIndex_def]
  congr 1 with T
  congr 2
  refine lintegral_congr_ae ?_
  filter_upwards [hind] with ω hω
  have hXeq : (fun t ↦ X t ω) = (fun t ↦ admissibleState hξ t ω) := funext hω
  simp [totalCost_apply, hXeq]

/-- Nonnegativity of `performanceIndex` when `0 < θ` and all running and intervention costs
are pointwise nonnegative. -/
theorem performanceIndex_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : IsFilteredPreBrownianReal ℱ W P} {b σ h kPos kNeg : ℝ → ℝ} {x θ : ℝ}
    (hθ : 0 < θ) (hh : ∀ y : ℝ, 0 ≤ h y) (hkPos : ∀ y : ℝ, 0 ≤ kPos y)
    (hkNeg : ∀ y : ℝ, 0 ≤ kNeg y) {ξ : ℝ≥0 → Ω → ℝ}
    (hξ : IsAdmissibleControl hW b σ x ξ) :
    0 ≤ performanceIndex hW b σ h kPos kNeg x θ ξ hξ := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [performanceIndex_apply]
  refine Filter.le_limsup_of_frequently_le (Filter.Eventually.frequently ?_)
  refine Filter.Eventually.of_forall fun T ↦ ?_
  have hint_ge : 1 ≤ ∫⁻ ω,
      ENNReal.ofReal (Real.exp (θ * totalCost h kPos kNeg ξ
        (isCagladBVZero_of_isAdmissibleControl hξ)
        (admissibleState hξ) T ω)) ∂P := by
    calc (1 : ℝ≥0∞)
        = ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P := by simp
      _ ≤ _ := by
          refine lintegral_mono fun ω ↦ ?_
          rw [← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hθ.le ?_))
          exact totalCost_nonneg hh hkPos hkNeg _ _ _ T ω
  have hlog := erealLog_nonneg_of_one_le hint_ge
  have hinv : (0 : EReal) ≤ (((θ * (T : ℝ))⁻¹ : ℝ) : EReal) :=
    EReal.coe_nonneg.mpr (inv_nonneg.mpr (mul_nonneg hθ.le T.coe_nonneg))
  exact mul_nonneg hinv hlog

end ControlProblem

/-! ### 6. Variational HJB Equation (15) -/

section HJB

private lemma min3_nonneg_of_eq_zero {a b c : ℝ} (h : min a (min b c) = 0) :
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c :=
  ⟨h ▸ min_le_left a (min b c),
   h ▸ (min_le_right a (min b c)).trans (min_le_left b c),
   h ▸ (min_le_right a (min b c)).trans (min_le_right b c)⟩

/-- Classical $C^2$ solution $(w, \lambda)$ to the variational HJB equation (15):
$w \in C^2(\mathbb{R}, \mathbb{R})$ and
$\min\bigl\{\frac{1}{2}\sigma^2 w'' + \frac{1}{2}\theta (\sigma w')^2 + b w' + h - \lambda,\;
k_+ + w',\; k_- - w'\bigr\} = 0$ everywhere on $\mathbb{R}$. -/
@[nolint defsWithUnderscore]
def IsHJBSolution (b σ h kPos kNeg : ℝ → ℝ) (θ : ℝ) (w : ℝ → ℝ) (lam : ℝ) : Prop :=
  ContDiff ℝ 2 w ∧
    ∀ x : ℝ,
      min ((1 / 2) * σ x ^ 2 * deriv (deriv w) x +
            (1 / 2) * θ * (σ x * deriv w x) ^ 2 + b x * deriv w x + h x - lam)
          (min (kPos x + deriv w x) (kNeg x - deriv w x)) = 0

theorem isHJBSolution_def (b σ h kPos kNeg : ℝ → ℝ) (θ : ℝ) (w : ℝ → ℝ) (lam : ℝ) :
    IsHJBSolution b σ h kPos kNeg θ w lam =
      (ContDiff ℝ 2 w ∧
        ∀ x : ℝ,
          min ((1 / 2) * σ x ^ 2 * deriv (deriv w) x +
                (1 / 2) * θ * (σ x * deriv w x) ^ 2 + b x * deriv w x + h x - lam)
              (min (kPos x + deriv w x) (kNeg x - deriv w x)) = 0) := by rfl

@[simp, grind =]
theorem isHJBSolution_iff (b σ h kPos kNeg : ℝ → ℝ) (θ : ℝ) (w : ℝ → ℝ) (lam : ℝ) :
    IsHJBSolution b σ h kPos kNeg θ w lam ↔
      ContDiff ℝ 2 w ∧
        ∀ x : ℝ,
          min ((1 / 2) * σ x ^ 2 * deriv (deriv w) x +
                (1 / 2) * θ * (σ x * deriv w x) ^ 2 + b x * deriv w x + h x - lam)
              (min (kPos x + deriv w x) (kNeg x - deriv w x)) = 0 := Iff.rfl

theorem IsHJBSolution.contDiff {b σ h kPos kNeg : ℝ → ℝ} {θ : ℝ} {w : ℝ → ℝ} {lam : ℝ}
    (hs : IsHJBSolution b σ h kPos kNeg θ w lam) : ContDiff ℝ 2 w := hs.1

theorem IsHJBSolution.pde_nonneg {b σ h kPos kNeg : ℝ → ℝ} {θ : ℝ} {w : ℝ → ℝ} {lam : ℝ}
    (hs : IsHJBSolution b σ h kPos kNeg θ w lam) (x : ℝ) :
    0 ≤ (1 / 2) * σ x ^ 2 * deriv (deriv w) x +
      (1 / 2) * θ * (σ x * deriv w x) ^ 2 + b x * deriv w x + h x - lam :=
  (min3_nonneg_of_eq_zero (hs.2 x)).1

theorem IsHJBSolution.neg_kPos_le_deriv {b σ h kPos kNeg : ℝ → ℝ} {θ : ℝ} {w : ℝ → ℝ}
    {lam : ℝ} (hs : IsHJBSolution b σ h kPos kNeg θ w lam) (x : ℝ) :
    -kPos x ≤ deriv w x := by
  linarith [(min3_nonneg_of_eq_zero (hs.2 x)).2.1]

theorem IsHJBSolution.deriv_le_kNeg {b σ h kPos kNeg : ℝ → ℝ} {θ : ℝ} {w : ℝ → ℝ}
    {lam : ℝ} (hs : IsHJBSolution b σ h kPos kNeg θ w lam) (x : ℝ) :
    deriv w x ≤ kNeg x := by
  linarith [(min3_nonneg_of_eq_zero (hs.2 x)).2.2]

theorem IsHJBSolution.deriv_mem_Icc {b σ h kPos kNeg : ℝ → ℝ} {θ : ℝ} {w : ℝ → ℝ}
    {lam : ℝ} (hs : IsHJBSolution b σ h kPos kNeg θ w lam) (x : ℝ) :
    deriv w x ∈ Icc (-kPos x) (kNeg x) :=
  ⟨hs.neg_kPos_le_deriv x, hs.deriv_le_kNeg x⟩

theorem IsHJBSolution.eq_zero_or {b σ h kPos kNeg : ℝ → ℝ} {θ : ℝ} {w : ℝ → ℝ} {lam : ℝ}
    (hs : IsHJBSolution b σ h kPos kNeg θ w lam) (x : ℝ) :
    ((1 / 2) * σ x ^ 2 * deriv (deriv w) x +
        (1 / 2) * θ * (σ x * deriv w x) ^ 2 + b x * deriv w x + h x - lam = 0) ∨
      kPos x + deriv w x = 0 ∨
      kNeg x - deriv w x = 0 := by
  have h := hs.2 x
  rcases min_eq_iff.mp h with ⟨h1, _⟩ | ⟨h2, _⟩
  · exact Or.inl h1
  · rcases min_eq_iff.mp h2 with ⟨h21, _⟩ | ⟨h22, _⟩
    · exact Or.inr (Or.inl h21)
    · exact Or.inr (Or.inr h22)

/-- Adding a constant to a classical HJB solution preserves `IsHJBSolution`. -/
theorem IsHJBSolution.add_const {b σ h kPos kNeg : ℝ → ℝ} {θ : ℝ} {w : ℝ → ℝ} {lam : ℝ}
    (hs : IsHJBSolution b σ h kPos kNeg θ w lam) (c : ℝ) :
    IsHJBSolution b σ h kPos kNeg θ (fun x ↦ w x + c) lam := by
  refine ⟨hs.1.add contDiff_const, fun x ↦ ?_⟩
  have hd : deriv (fun y ↦ w y + c) = deriv w := by
    ext y
    exact deriv_add_const c
  rw [hd]
  exact hs.2 x

end HJB

end Papers.arxiv_2509_09835
