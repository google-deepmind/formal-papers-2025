module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Biagio Ricceri, "A constrained
   approximation theorem for integral functionals on $L^p$", arXiv:2512.08347,
   https://arxiv.org/abs/2512.08347. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CalculusOfVariations.YoungMeasure
public import PaperLib.Analysis.ODE.DifferentialInclusion
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Core Definitions for Constrained Approximation of Integral Functionals on $L^p$

This module formalizes the foundational objects and function classes from Biagio Ricceri's
*A constrained approximation theorem for integral functionals on $L^p$* (`arXiv:2512.08347`,
`arXiv:2512.08347v2`):

1. **Carathéodory $L^p$-integrable class $\mathcal{A}(T \times E)$ and integral functionals
   $J_g$**: `Papers.«arxiv-2512.08347».caratheodoryIntegrableClass` and
   `Papers.«arxiv-2512.08347».integralFunctional`.
2. **Sub-Lipschitz level family $\mathcal{V}(L^p(T, E))$**:
   `Papers.«arxiv-2512.08347».subLipschitzLevelFamily`, consisting of level sets
   $\{u \in L^p(T, E) : \Psi(u) = J_g(u)\}$ where $\Psi \in (L^p(T, E))^*$ and $J_g$ is Lipschitz
   with constant strictly smaller than $\lVert \Psi \rVert$.
3. **Fiberwise extremum exclusion and solution multifunctions**:
   `Papers.«arxiv-2512.08347».HasNoGlobalExtrema`,
   `Papers.«arxiv-2512.08347».noGlobalExtremaSet`, `Papers.«arxiv-2512.08347».gammaClass`,
   `Papers.«arxiv-2512.08347».lambdaClass`, and
   `Papers.«arxiv-2512.08347».solutionMultifunction`.
4. **Absolutely continuous function norm and Euclidean set neighborhoods**:
   `Papers.«arxiv-2512.08347».acNorm`, `Papers.«arxiv-2512.08347».TendstoInAC`,
   `Papers.«arxiv-2512.08347».openSetNeighborhood`, and
   `Papers.«arxiv-2512.08347».closedSetNeighborhood`.

## Source correspondence

- `approx.tex` (lines 22–41, 58, 134–138, 161–163, 206–208):
  - $\mathcal{A}(T \times E)$: `Papers.«arxiv-2512.08347».caratheodoryIntegrableClass`
  - $J_g(u)$: `Papers.«arxiv-2512.08347».integralFunctional`
  - $\mathcal{V}(L^p(T, E))$: `Papers.«arxiv-2512.08347».subLipschitzLevelFamily`
  - $D = \{t \in T : f(t, \cdot) \text{ has no global extrema}\}$:
    `Papers.«arxiv-2512.08347».noGlobalExtremaSet`
  - $\Gamma, \Lambda, \Phi$: `Papers.«arxiv-2512.08347».gammaClass`,
    `Papers.«arxiv-2512.08347».lambdaClass`,
    `Papers.«arxiv-2512.08347».solutionMultifunction`
  - $\lVert u \rVert_{AC([a, b], E)}$: `Papers.«arxiv-2512.08347».acNorm`,
    `Papers.«arxiv-2512.08347».TendstoInAC`
  - $B(A, r), \bar{B}(A, r)$: `Papers.«arxiv-2512.08347».openSetNeighborhood`,
    `Papers.«arxiv-2512.08347».closedSetNeighborhood`

## Formalization notes

See `Papers/arxiv-2512.08347/README.md` (`## Formalization Notes`) for the Bochner-primitive
specialization of `TendstoInAC` on infinite-dimensional Banach spaces lacking the Radon–Nikodym
property.
-/

@[expose] public section

namespace Papers.arxiv_2512_08347

open Filter MeasureTheory Set
open scoped NNReal Topology

/-! ### Integral Functionals and Sub-Lipschitz Level Sets on $L^p(T, E)$ -/

section IntegralFunctionals

/-- The class $\mathcal{A}(T \times E)$ of Carathéodory integrands $g : T \times E \to \mathbb{R}$
such that $t \mapsto g(t, u(t))$ belongs to $L^1(T, \mu)$ for every $u \in L^p(T, E)$. -/
def caratheodoryIntegrableClass {T : Type*} [MeasurableSpace T] (μ : Measure T) (p : ℝ)
    (E : Type*) [NormedAddCommGroup E] : Set (T → E → ℝ) :=
  {g | IsCaratheodoryIntegrand g ∧
    ∀ u : Lp E (ENNReal.ofReal p) μ, Integrable (fun t ↦ g t (u t)) μ}

/-- Definitional unfolding of `caratheodoryIntegrableClass`. -/
theorem caratheodoryIntegrableClass_def {T : Type*} [MeasurableSpace T] (μ : Measure T) (p : ℝ)
    (E : Type*) [NormedAddCommGroup E] :
    caratheodoryIntegrableClass μ p E = {g | IsCaratheodoryIntegrand g ∧
      ∀ u : Lp E (ENNReal.ofReal p) μ, Integrable (fun t ↦ g t (u t)) μ} := by
  rfl

variable {T E : Type*} [MeasurableSpace T] [NormedAddCommGroup E]

/-- Membership characterization for `caratheodoryIntegrableClass`. -/
@[simp, grind =]
theorem mem_caratheodoryIntegrableClass_iff {μ : Measure T} {p : ℝ} {g : T → E → ℝ} :
    g ∈ caratheodoryIntegrableClass μ p E ↔
      IsCaratheodoryIntegrand g ∧
        ∀ u : Lp E (ENNReal.ofReal p) μ, Integrable (fun t ↦ g t (u t)) μ :=
  Iff.rfl

/-- Every `g ∈ caratheodoryIntegrableClass μ p E` is a Carathéodory integrand. -/
theorem isCaratheodoryIntegrand_of_mem {μ : Measure T} {p : ℝ} {g : T → E → ℝ}
    (hg : g ∈ caratheodoryIntegrableClass μ p E) : IsCaratheodoryIntegrand g :=
  hg.1

/-- Every `g ∈ caratheodoryIntegrableClass μ p E` composes with any $L^p$ function to an
integrable real-valued function. -/
theorem integrable_of_mem_caratheodoryIntegrableClass {μ : Measure T} {p : ℝ} {g : T → E → ℝ}
    (hg : g ∈ caratheodoryIntegrableClass μ p E) (u : Lp E (ENNReal.ofReal p) μ) :
    Integrable (fun t ↦ g t (u t)) μ :=
  hg.2 u

/-- The integral functional $J_g(u) = \int_T g(t, u(t))\,\mathrm{d}\mu$ on $L^p(T, E)$. -/
noncomputable def integralFunctional (μ : Measure T) (p : ℝ) (g : T → E → ℝ) :
    Lp E (ENNReal.ofReal p) μ → ℝ :=
  fun u ↦ ∫ t, g t (u t) ∂μ

/-- Definitional unfolding of `integralFunctional`. -/
theorem integralFunctional_def (μ : Measure T) (p : ℝ) (g : T → E → ℝ) :
    integralFunctional μ p g = fun u : Lp E (ENNReal.ofReal p) μ ↦ ∫ t, g t (u t) ∂μ := by
  rfl

/-- Pointwise evaluation formula for `integralFunctional`. -/
@[simp, grind =]
theorem integralFunctional_apply (μ : Measure T) (p : ℝ) (g : T → E → ℝ)
    (u : Lp E (ENNReal.ofReal p) μ) :
    integralFunctional μ p g u = ∫ t, g t (u t) ∂μ := by
  rfl

/-- Adding a state-independent integrable function `h : T → ℝ` to `g` shifts `integralFunctional`
by `∫ t, h t ∂μ` and preserves membership in `caratheodoryIntegrableClass`. -/
theorem add_fst_mem_caratheodoryIntegrableClass {μ : Measure T} {p : ℝ} {g : T → E → ℝ}
    (hg : g ∈ caratheodoryIntegrableClass μ p E) {h : T → ℝ} (hhm : Measurable h)
    (hhi : Integrable h μ) :
    (fun t x ↦ g t x + h t) ∈ caratheodoryIntegrableClass μ p E :=
  ⟨hg.1.add (isCaratheodoryIntegrand_fst hhm), fun u ↦ (hg.2 u).add hhi⟩

/-- Shifting a Carathéodory integrand by a state-independent integrable function `h` translates
`integralFunctional` by `∫ t, h t ∂μ`. -/
theorem integralFunctional_add_fst {μ : Measure T} {p : ℝ} {g : T → E → ℝ}
    (hg : g ∈ caratheodoryIntegrableClass μ p E) {h : T → ℝ} (hhi : Integrable h μ)
    (u : Lp E (ENNReal.ofReal p) μ) :
    integralFunctional μ p (fun t x ↦ g t x + h t) u =
      integralFunctional μ p g u + ∫ t, h t ∂μ :=
  integral_add (hg.2 u) hhi

end IntegralFunctionals

section SubLipschitzFamily

/-- For any real exponent `1 ≤ p`, `Fact (1 ≤ ENNReal.ofReal p)` holds, enabling the `NormedSpace`
and `StrongDual` instances on `Lp E (ENNReal.ofReal p) μ`. -/
theorem fact_one_le_ennreal_ofReal {p : ℝ} (hp : 1 ≤ p) : Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp⟩

/-- The family $\mathcal{V}(L^p(T, E))$ of sets $V = \{u \in L^p(T, E) : \Psi(u) = J_g(u)\}$
where $\Psi \in (L^p(T, E))^*$, $g \in \mathcal{A}(T \times E)$, and $J_g$ is Lipschitzian on
$L^p(T, E)$ with Lipschitz constant strictly smaller than $\lVert \Psi \rVert$. -/
def subLipschitzLevelFamily {T : Type*} [MeasurableSpace T] (μ : Measure T) (p : ℝ) (hp : 1 ≤ p)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Set (Set (Lp E (ENNReal.ofReal p) μ)) :=
  let _ : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ennreal_ofReal hp
  {V | ∃ (Ψ : StrongDual ℝ (Lp E (ENNReal.ofReal p) μ)) (g : T → E → ℝ) (L : ℝ≥0),
    g ∈ caratheodoryIntegrableClass μ p E ∧ (L : ℝ) < ‖Ψ‖ ∧
    LipschitzWith L (integralFunctional μ p g) ∧
    V = {u | Ψ u = integralFunctional μ p g u}}

/-- Definitional unfolding of `subLipschitzLevelFamily`. -/
theorem subLipschitzLevelFamily_def {T : Type*} [MeasurableSpace T] (μ : Measure T) (p : ℝ)
    (hp : 1 ≤ p) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ennreal_ofReal hp
    subLipschitzLevelFamily μ p hp E =
      {V | ∃ (Ψ : StrongDual ℝ (Lp E (ENNReal.ofReal p) μ)) (g : T → E → ℝ) (L : ℝ≥0),
        g ∈ caratheodoryIntegrableClass μ p E ∧ (L : ℝ) < ‖Ψ‖ ∧
        LipschitzWith L (integralFunctional μ p g) ∧
        V = {u | Ψ u = integralFunctional μ p g u}} := by
  rfl

variable {T E : Type*} [MeasurableSpace T] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Membership characterization for `subLipschitzLevelFamily`. -/
@[simp, grind =]
theorem mem_subLipschitzLevelFamily_iff {μ : Measure T} {p : ℝ} (hp : 1 ≤ p)
    {V : Set (Lp E (ENNReal.ofReal p) μ)} :
    V ∈ subLipschitzLevelFamily μ p hp E ↔
      let _ : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ennreal_ofReal hp
      ∃ (Ψ : StrongDual ℝ (Lp E (ENNReal.ofReal p) μ)) (g : T → E → ℝ) (L : ℝ≥0),
        g ∈ caratheodoryIntegrableClass μ p E ∧ (L : ℝ) < ‖Ψ‖ ∧
        LipschitzWith L (integralFunctional μ p g) ∧
        V = {u | Ψ u = integralFunctional μ p g u} :=
  Iff.rfl

/-- Equivalence between `NNReal` Lipschitz witness `L < ‖Ψ‖` and real Lipschitz constant
`K < ‖Ψ‖` for `integralFunctional μ p g`. -/
theorem exists_nnreal_lipschitzWith_lt_iff_real {μ : Measure T} {p : ℝ} (hp : 1 ≤ p)
    {g : T → E → ℝ} :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ennreal_ofReal hp
    ∀ {Ψ : StrongDual ℝ (Lp E (ENNReal.ofReal p) μ)}, Ψ ≠ 0 →
      ((∃ L : ℝ≥0, (L : ℝ) < ‖Ψ‖ ∧ LipschitzWith L (integralFunctional μ p g)) ↔
        (∃ K : ℝ, K < ‖Ψ‖ ∧
          ∀ u v : Lp E (ENNReal.ofReal p) μ,
            |integralFunctional μ p g u - integralFunctional μ p g v| ≤ K * ‖u - v‖)) := by
  intro _ Ψ hΨ
  refine ⟨fun ⟨L, hL, hLip⟩ ↦ ⟨L, hL, fun u v ↦ ?_⟩, fun ⟨K, hK, hLip⟩ ↦ ?_⟩
  · simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using hLip.dist_le_mul u v
  · by_cases hK0 : 0 ≤ K
    · lift K to ℝ≥0 using hK0
      refine ⟨K, hK, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
      simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using hLip u v
    · have hKneg : K < 0 := lt_of_not_ge hK0
      refine ⟨0, norm_pos_iff.mpr hΨ, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
      have huv : |integralFunctional μ p g u - integralFunctional μ p g v| ≤ 0 :=
        (hLip u v).trans (mul_nonpos_of_nonpos_of_nonneg hKneg.le (norm_nonneg (u - v)))
      have huv0 : |integralFunctional μ p g u - integralFunctional μ p g v| = 0 :=
        le_antisymm huv (abs_nonneg _)
      simp only [dist_eq_norm, Real.norm_eq_abs, NNReal.coe_zero, zero_mul, huv0, le_refl]

/-- Any closed hyperplane `{u | Ψ u = c}` defined by a nonzero functional
`Ψ ∈ (L^p(T, E))^*` belongs to `subLipschitzLevelFamily μ p hp E` whenever `T` admits a
measurable subset `C` of finite positive measure. -/
theorem hyperplane_mem_subLipschitzLevelFamily {μ : Measure T} {p : ℝ} (hp : 1 ≤ p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ennreal_ofReal hp
    ∀ (Ψ : StrongDual ℝ (Lp E (ENNReal.ofReal p) μ)),
      Ψ ≠ 0 → ∀ (c : ℝ) {C : Set T}, MeasurableSet C → 0 < μ C → μ C ≠ ⊤ →
        {u : Lp E (ENNReal.ofReal p) μ | Ψ u = c} ∈ subLipschitzLevelFamily μ p hp E := by
  intro _ Ψ hΨ c C hCm hCpos hCtop
  let h : T → ℝ := C.indicator (fun _ ↦ c / μ.real C)
  have hhm : Measurable h := measurable_const.indicator hCm
  have hhi : Integrable h μ :=
    (integrableOn_const hCtop).integrable_indicator hCm
  have hg_mem : (fun t (_ : E) ↦ h t) ∈ caratheodoryIntegrableClass μ p E :=
    ⟨isCaratheodoryIntegrand_fst hhm, fun _ ↦ hhi⟩
  have hJ : ∀ u : Lp E (ENNReal.ofReal p) μ,
      integralFunctional μ p (fun t (_ : E) ↦ h t) u = c := fun u ↦ by
    rw [integralFunctional_apply, integral_indicator hCm, setIntegral_const, smul_eq_mul]
    have hμreal : μ.real C ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨hCpos.ne', hCtop⟩
    exact mul_div_cancel₀ c hμreal
  refine ⟨Ψ, fun t (_ : E) ↦ h t, 0, hg_mem, norm_pos_iff.mpr hΨ, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    simp
  · ext u
    rw [mem_ofPred_eq, mem_ofPred_eq, hJ u]

end SubLipschitzFamily

/-! ### Fiberwise Extremum Exclusion, Function Classes, and $AC([a, b], E)$ Norm -/

section ClassesAndAC

variable {T E : Type*}

/-- A real-valued function `φ : E → ℝ` has no global extrema on `E` if it attains neither a
global minimum nor a global maximum on `E`. -/
def HasNoGlobalExtrema (φ : E → ℝ) : Prop :=
  (¬ ∃ x₀ : E, IsMinOn φ univ x₀) ∧ (¬ ∃ x₁ : E, IsMaxOn φ univ x₁)

/-- Definitional unfolding of `HasNoGlobalExtrema`. -/
theorem hasNoGlobalExtrema_def (φ : E → ℝ) :
    HasNoGlobalExtrema φ ↔
      (¬ ∃ x₀ : E, IsMinOn φ univ x₀) ∧ (¬ ∃ x₁ : E, IsMaxOn φ univ x₁) :=
  Iff.rfl

/-- Characterization of `HasNoGlobalExtrema φ` by strict lower and upper witnesses at any
reference point `y : E`. -/
@[simp, grind =]
theorem hasNoGlobalExtrema_iff_forall_exists_lt_and_gt (φ : E → ℝ) :
    HasNoGlobalExtrema φ ↔ ∀ y : E, (∃ x₀ : E, φ x₀ < φ y) ∧ (∃ x₁ : E, φ y < φ x₁) := by
  simp only [HasNoGlobalExtrema, isMinOn_univ_iff, isMaxOn_univ_iff, not_exists, not_forall,
    not_le]
  exact ⟨fun ⟨hmin, hmax⟩ y ↦ ⟨hmin y, hmax y⟩, fun h ↦ ⟨fun y ↦ (h y).1, fun y ↦ (h y).2⟩⟩

/-- The set $D = \{t \in T : f(t, \cdot) \text{ has no global extrema}\}$ for
`f : T → E → ℝ`. -/
def noGlobalExtremaSet (f : T → E → ℝ) : Set T :=
  {t | HasNoGlobalExtrema (f t)}

/-- Definitional unfolding of `noGlobalExtremaSet`. -/
theorem noGlobalExtremaSet_def (f : T → E → ℝ) :
    noGlobalExtremaSet f = {t | HasNoGlobalExtrema (f t)} := by
  rfl

/-- Membership characterization for `noGlobalExtremaSet`. -/
@[simp, grind =]
theorem mem_noGlobalExtremaSet_iff {f : T → E → ℝ} {t : T} :
    t ∈ noGlobalExtremaSet f ↔ HasNoGlobalExtrema (f t) :=
  Iff.rfl

/-- The dominated Carathéodory class
$\Gamma = \{f \in \mathcal{A}(T \times E) : |f(t, x)| \le M(t) + c\lVert x \rVert^p\}$. -/
def gammaClass [MeasurableSpace T] (μ : Measure T) (p : ℝ) (M : T → ℝ) (c : ℝ)
    [NormedAddCommGroup E] : Set (T → E → ℝ) :=
  {f | f ∈ caratheodoryIntegrableClass μ p E ∧ ∀ t x, |f t x| ≤ M t + c * ‖x‖ ^ p}

/-- Definitional unfolding of `gammaClass`. -/
theorem gammaClass_def [MeasurableSpace T] (μ : Measure T) (p : ℝ) (M : T → ℝ) (c : ℝ)
    [NormedAddCommGroup E] :
    gammaClass μ p M c =
      {f | f ∈ caratheodoryIntegrableClass μ p E ∧ ∀ t x, |f t x| ≤ M t + c * ‖x‖ ^ p} := by
  rfl

/-- Membership characterization for `gammaClass`. -/
@[simp, grind =]
theorem mem_gammaClass_iff [MeasurableSpace T] {μ : Measure T} {p : ℝ} {M : T → ℝ} {c : ℝ}
    [NormedAddCommGroup E] {f : T → E → ℝ} :
    f ∈ gammaClass μ p M c ↔
      f ∈ caratheodoryIntegrableClass μ p E ∧ ∀ t x, |f t x| ≤ M t + c * ‖x‖ ^ p :=
  Iff.rfl

/-- The uniformly bounded Carathéodory class with positive-measure extremum-free fiber locus:
$\Lambda = \{f \in \mathcal{A}(T \times E) : |f(t, x)| \le M(t) \text{ and }
\mu(D_f) > 0\}$. -/
def lambdaClass [MeasurableSpace T] (μ : Measure T) (p : ℝ) (M : T → ℝ)
    [NormedAddCommGroup E] : Set (T → E → ℝ) :=
  {f | f ∈ caratheodoryIntegrableClass μ p E ∧ (∀ t x, |f t x| ≤ M t) ∧
    0 < μ (noGlobalExtremaSet f)}

/-- Definitional unfolding of `lambdaClass`. -/
theorem lambdaClass_def [MeasurableSpace T] (μ : Measure T) (p : ℝ) (M : T → ℝ)
    [NormedAddCommGroup E] :
    lambdaClass μ p M =
      {f | f ∈ caratheodoryIntegrableClass μ p E ∧ (∀ t x, |f t x| ≤ M t) ∧
        0 < μ (noGlobalExtremaSet f)} := by
  rfl

/-- Membership characterization for `lambdaClass`. -/
@[simp, grind =]
theorem mem_lambdaClass_iff [MeasurableSpace T] {μ : Measure T} {p : ℝ} {M : T → ℝ}
    [NormedAddCommGroup E] {f : T → E → ℝ} :
    f ∈ lambdaClass μ p M ↔
      f ∈ caratheodoryIntegrableClass μ p E ∧ (∀ t x, |f t x| ≤ M t) ∧
        0 < μ (noGlobalExtremaSet f) :=
  Iff.rfl

/-- When `0 ≤ c`, every element of `lambdaClass μ p M` belongs to `gammaClass μ p M c`. -/
theorem lambdaClass_subset_gammaClass [MeasurableSpace T] {μ : Measure T} {p : ℝ} {M : T → ℝ}
    {c : ℝ} (hc : 0 ≤ c) [NormedAddCommGroup E] :
    (lambdaClass μ p M : Set (T → E → ℝ)) ⊆ gammaClass μ p M c := by
  intro f ⟨hfA, hfM, _⟩
  refine ⟨hfA, fun t x ↦ (hfM t x).trans ?_⟩
  exact le_add_of_nonneg_right (mul_nonneg hc (Real.rpow_nonneg (norm_nonneg x) p))

/-- The solution multifunction $\Phi(f) = \{u \in L^p(T, E) : \Psi(u) = J_f(u) + J_g(u)\}$. -/
def solutionMultifunction [MeasurableSpace T] (μ : Measure T) (p : ℝ) [NormedAddCommGroup E]
    (Ψ : Lp E (ENNReal.ofReal p) μ → ℝ) (g : T → E → ℝ) :
    (T → E → ℝ) → Set (Lp E (ENNReal.ofReal p) μ) :=
  fun f ↦ {u | Ψ u = integralFunctional μ p f u + integralFunctional μ p g u}

/-- Definitional unfolding of `solutionMultifunction`. -/
theorem solutionMultifunction_def [MeasurableSpace T] (μ : Measure T) (p : ℝ)
    [NormedAddCommGroup E] (Ψ : Lp E (ENNReal.ofReal p) μ → ℝ) (g : T → E → ℝ) :
    solutionMultifunction μ p Ψ g =
      fun f ↦ {u | Ψ u = integralFunctional μ p f u + integralFunctional μ p g u} := by
  rfl

/-- Membership characterization for `solutionMultifunction`. -/
@[simp, grind =]
theorem mem_solutionMultifunction_iff [MeasurableSpace T] {μ : Measure T} {p : ℝ}
    [NormedAddCommGroup E] {Ψ : Lp E (ENNReal.ofReal p) μ → ℝ} {g f : T → E → ℝ}
    {u : Lp E (ENNReal.ofReal p) μ} :
    u ∈ solutionMultifunction μ p Ψ g f ↔
      Ψ u = integralFunctional μ p f u + integralFunctional μ p g u :=
  Iff.rfl

/-- The norm $\lVert u \rVert_{AC([a, b], E)} = \lVert u(a) \rVert_E +
\int_a^b \lVert u'(t) \rVert_E \,\mathrm{d}t$ on absolutely continuous functions $[a, b] \to E$. -/
noncomputable def acNorm [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : ℝ) (u : ℝ → E) : ℝ :=
  ‖u a‖ + ∫ t in a..b, ‖deriv u t‖

/-- Definitional unfolding of `acNorm`. -/
theorem acNorm_def [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : ℝ) (u : ℝ → E) :
    acNorm a b u = ‖u a‖ + ∫ t in a..b, ‖deriv u t‖ := by
  rfl

/-- Nonnegativity of `acNorm a b u` when `a ≤ b`. -/
theorem acNorm_nonneg [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ} (hab : a ≤ b)
    (u : ℝ → E) : 0 ≤ acNorm a b u :=
  add_nonneg (norm_nonneg (u a))
    (intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _)

/-- Convergence of a sequence `u_seq` to `u` in $AC([a, b], E)$: all functions are Bochner
absolutely continuous (`ODE.IsAbsolutelyContinuousOn`) on $[a, b]$ and
$\lVert u_n - u \rVert_{AC([a, b], E)} \to 0$. -/
def TendstoInAC [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : ℝ) (u_seq : ℕ → ℝ → E)
    (u : ℝ → E) : Prop :=
  ODE.IsAbsolutelyContinuousOn u a b ∧
    (∀ n, ODE.IsAbsolutelyContinuousOn (u_seq n) a b) ∧
    Tendsto (fun n ↦ acNorm a b (fun t ↦ u_seq n t - u t)) atTop (𝓝 0)

/-- Definitional unfolding of `TendstoInAC`. -/
theorem tendstoInAC_def [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : ℝ) (u_seq : ℕ → ℝ → E)
    (u : ℝ → E) :
    TendstoInAC a b u_seq u ↔
      ODE.IsAbsolutelyContinuousOn u a b ∧
        (∀ n, ODE.IsAbsolutelyContinuousOn (u_seq n) a b) ∧
        Tendsto (fun n ↦ acNorm a b (fun t ↦ u_seq n t - u t)) atTop (𝓝 0) :=
  Iff.rfl

/-- Characterization of `TendstoInAC`. -/
@[simp, grind =]
theorem tendstoInAC_iff [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ} {u_seq : ℕ → ℝ → E}
    {u : ℝ → E} :
    TendstoInAC a b u_seq u ↔
      ODE.IsAbsolutelyContinuousOn u a b ∧
        (∀ n, ODE.IsAbsolutelyContinuousOn (u_seq n) a b) ∧
        Tendsto (fun n ↦ acNorm a b (fun t ↦ u_seq n t - u t)) atTop (𝓝 0) :=
  Iff.rfl

/-- The open $r$-neighborhood $B(A, r) = \{y \in \mathbb{R}^k : \mathrm{dist}(y, A) < r\}$
of a subset $A \subseteq \mathbb{R}^k$. -/
def openSetNeighborhood (k : ℕ) (A : Set (EuclideanSpace ℝ (Fin k))) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin k)) :=
  {y | Metric.infDist y A < r}

/-- Definitional unfolding of `openSetNeighborhood`. -/
theorem openSetNeighborhood_def (k : ℕ) (A : Set (EuclideanSpace ℝ (Fin k))) (r : ℝ) :
    openSetNeighborhood k A r = {y | Metric.infDist y A < r} := by
  rfl

/-- Membership characterization for `openSetNeighborhood`. -/
@[simp, grind =]
theorem mem_openSetNeighborhood_iff {k : ℕ} {A : Set (EuclideanSpace ℝ (Fin k))} {r : ℝ}
    {y : EuclideanSpace ℝ (Fin k)} :
    y ∈ openSetNeighborhood k A r ↔ Metric.infDist y A < r :=
  Iff.rfl

/-- On a nonempty set `A`, `openSetNeighborhood k A r` coincides with `Metric.thickening r A`. -/
theorem openSetNeighborhood_eq_thickening {k : ℕ} {A : Set (EuclideanSpace ℝ (Fin k))}
    (hA : A.Nonempty) (r : ℝ) :
    openSetNeighborhood k A r = Metric.thickening r A := by
  ext y
  rw [mem_openSetNeighborhood_iff, Metric.mem_thickening_iff_infDist_lt hA]

/-- The closed $r$-neighborhood
$\bar{B}(A, r) = \{y \in \mathbb{R}^k : \mathrm{dist}(y, A) \le r\}$ of a subset
$A \subseteq \mathbb{R}^k$. -/
def closedSetNeighborhood (k : ℕ) (A : Set (EuclideanSpace ℝ (Fin k))) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin k)) :=
  {y | Metric.infDist y A ≤ r}

/-- Definitional unfolding of `closedSetNeighborhood`. -/
theorem closedSetNeighborhood_def (k : ℕ) (A : Set (EuclideanSpace ℝ (Fin k))) (r : ℝ) :
    closedSetNeighborhood k A r = {y | Metric.infDist y A ≤ r} := by
  rfl

/-- Membership characterization for `closedSetNeighborhood`. -/
@[simp, grind =]
theorem mem_closedSetNeighborhood_iff {k : ℕ} {A : Set (EuclideanSpace ℝ (Fin k))} {r : ℝ}
    {y : EuclideanSpace ℝ (Fin k)} :
    y ∈ closedSetNeighborhood k A r ↔ Metric.infDist y A ≤ r :=
  Iff.rfl

end ClassesAndAC

end Papers.arxiv_2512_08347
