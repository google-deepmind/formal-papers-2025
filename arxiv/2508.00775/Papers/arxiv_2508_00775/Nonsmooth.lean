module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Martin, Ian R. Manchester, Luca
   Furieri, "Learning to optimize with guarantees: a complete characterization of linearly
   convergent algorithms", arXiv:2508.00775 (v2), https://arxiv.org/abs/2508.00775. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import Papers.arxiv_2508_00775.Characterization
public import Papers.arxiv_2508_00775.SmoothClasses

import PaperLib.Optimization.FirstOrder.StrongSmooth
import PaperLib.Optimization.FirstOrder.StronglyConvexAPG
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Nonsmooth Optimization Classes, Proximal Point, and Polyhedral Projected Gradient

This module formalizes the composite and constrained nonsmooth optimization problem formulations,
the nonsmooth convex Polyak–Łojasiewicz class $\mathcal{F}_{\mathrm{cPL}}^{\infty,\mu}$, the
proximal point algorithm characterization and literal-rate counterexample, and the polyhedral
projected gradient descent characterization with guaranteed iterate feasibility from Andrea Martin,
Ian R. Manchester, and Luca Furieri, *Learning to Optimize with Guarantees: A Complete
Characterization of Linearly Convergent Algorithms* (`arXiv:2508.00775v2`), in Lean with standard
axioms.

## Main declarations

* `Papers.«arxiv-2508.00775».indicatorEReal`, `Papers.«arxiv-2508.00775».erealArgminSet`,
  `Papers.«arxiv-2508.00775».iSup_indicatorEReal_eq`, and
  `Papers.«arxiv-2508.00775».mem_erealArgminSet_composite_indicator_iff`: extended-real indicator
  functional $\mathbb{I}_S$, proper/lsc/convex regularity, finite-supremum intersection identity
  $\max_{i \in [1, M]} \mathbb{I}_{\mathcal{X}_i} = \mathbb{I}_{\bigcap_i \mathcal{X}_i}$ for
  $M > 0$, and constrained-to-composite optimizer equivalence.
* `Papers.«arxiv-2508.00775».ConvexPLNonsmoothClass`,
  `Papers.«arxiv-2508.00775».mem_convexPLNonsmoothClass_iff_forall_subgradient`,
  `Papers.«arxiv-2508.00775».coe_mem_convexPLNonsmoothClass_of_mem_convexPLSmoothClass`,
  `Papers.«arxiv-2508.00775».erealCompositeObj_mem_convexPLNonsmoothClass`, and
  `Papers.«arxiv-2508.00775».half_mul_infDist_sq_le_of_mem_convexPLNonsmoothClass`: the nonsmooth
  convex Polyak–Łojasiewicz class $\mathcal{F}_{\mathrm{cPL}}^{\infty,\mu}$, its smooth and
  composite inclusions, and sharp quadratic growth via Moreau–Yosida regularization.
* `Papers.«arxiv-2508.00775».proxPointBaseline`,
  `Papers.«arxiv-2508.00775».lipschitzWith_proxPointBaseline`,
  `Papers.«arxiv-2508.00775».fixedPointSet_proxPointBaseline`,
  `Papers.«arxiv-2508.00775».proxPointBaseline_memExp_combined`,
  `Papers.«arxiv-2508.00775».proxPointBaseline_memExp`,
  `Papers.«arxiv-2508.00775».corollary3_nonsmooth_cpl`, and
  `Papers.«arxiv-2508.00775».counterexample_corollary3_literal_rate`: nonexpansiveness, fixed-point
  identification, monotonic linear convergence, complete characterization, and literal-rate
  counterexample for the proximal point method on $\mathcal{F}_{\mathrm{cPL}}^{\infty,\mu}$.
* `Papers.«arxiv-2508.00775».polyhedralSet`, `Papers.«arxiv-2508.00775».polyhedralProj`,
  `Papers.«arxiv-2508.00775».projGradBaseline`, `Papers.«arxiv-2508.00775».IsFeasiblePolyhedralAug`,
  `Papers.«arxiv-2508.00775».projGradBaseline_memExp`, and
  `Papers.«arxiv-2508.00775».corollary4_polyhedral_constrained`: polyhedral feasible sets,
  scale-invariant proximal/metric projection, projected gradient contraction, and complete
  characterization of feasible linearly convergent algorithms.

## Source correspondence

* Section 2, equations (1)–(2) (`main.tex`, lines 98–111): `indicatorEReal`, `erealArgminSet`,
  `iSup_indicatorEReal_eq`, and `mem_erealArgminSet_composite_indicator_iff`.
* Section 3.2, equation (11), Corollary 3, and composite inclusion remark (`main.tex`,
  lines 277–309): `ConvexPLNonsmoothClass`,
  `coe_mem_convexPLNonsmoothClass_of_mem_convexPLSmoothClass`,
  `erealCompositeObj_mem_convexPLNonsmoothClass`,
  `half_mul_infDist_sq_le_of_mem_convexPLNonsmoothClass`, `proxPointBaseline`,
  `lipschitzWith_proxPointBaseline`, `proxPointBaseline_memExp_combined`,
  `proxPointBaseline_memExp`, `corollary3_nonsmooth_cpl`, and
  `counterexample_corollary3_literal_rate`.
* Section 3.2, Corollary 4 and equations (13)–(15) (`main.tex`, lines 311–355): `polyhedralSet`,
  `polyhedralProj`, `proximalMap_indicatorEReal_polyhedralSet`, `projGradBaseline`,
  `lipschitzWith_projGradBaseline`, `projGradBaseline_memExp`, `IsFeasiblePolyhedralAug`, and
  `corollary4_polyhedral_constrained`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2508_00775

/-! ### Constrained-to-composite problem formulation -/

/-- Extended-real convex indicator functional $\mathbb{I}_S(x)$, equal to `0` on `S` and `⊤`
outside `S`. -/
noncomputable def indicatorEReal {H : Type*} (S : Set H) (x : H) : EReal := by
  classical exact if x ∈ S then 0 else ⊤

/-- Unfolding equation for `indicatorEReal`. -/
theorem indicatorEReal_def {H : Type*} (S : Set H) (x : H) :
    indicatorEReal S x = @ite EReal (x ∈ S) (Classical.propDecidable _) 0 ⊤ := rfl

/-- Evaluation of `indicatorEReal S` inside `S`. -/
@[simp, grind =]
theorem indicatorEReal_of_mem {H : Type*} {S : Set H} {x : H} (hx : x ∈ S) :
    indicatorEReal S x = 0 := by
  classical
  rw [indicatorEReal_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- Evaluation of `indicatorEReal S` outside `S`. -/
@[simp, grind =]
theorem indicatorEReal_of_notMem {H : Type*} {S : Set H} {x : H} (hx : x ∉ S) :
    indicatorEReal S x = ⊤ := by
  classical
  rw [indicatorEReal_def, ite_eq_right_iff.mpr fun h ↦ absurd h hx]

/-- `indicatorEReal S x` never takes the value `⊥`. -/
@[simp]
theorem indicatorEReal_ne_bot {H : Type*} (S : Set H) (x : H) :
    indicatorEReal S x ≠ ⊥ := by
  by_cases hx : x ∈ S <;> simp [hx]

/-- `indicatorEReal S x = ⊤` if and only if `x ∉ S`. -/
@[simp, grind =]
theorem indicatorEReal_eq_top_iff {H : Type*} {S : Set H} {x : H} :
    indicatorEReal S x = ⊤ ↔ x ∉ S := by
  by_cases hx : x ∈ S <;> simp [hx]

/-- `indicatorEReal S x ≠ ⊤` if and only if `x ∈ S`. -/
theorem indicatorEReal_ne_top_iff {H : Type*} {S : Set H} {x : H} :
    indicatorEReal S x ≠ ⊤ ↔ x ∈ S := by
  rw [ne_eq, indicatorEReal_eq_top_iff, not_not]

/-- Real coercion `(indicatorEReal S x).toReal` vanishes everywhere. -/
@[simp, grind =]
theorem toReal_indicatorEReal {H : Type*} (S : Set H) (x : H) :
    (indicatorEReal S x).toReal = 0 := by
  by_cases hx : x ∈ S <;> simp [hx]

/-- For any nonempty set `S`, `indicatorEReal S` is proper. -/
theorem isProper_indicatorEReal {H : Type*} {S : Set H} (hS : S.Nonempty) :
    TauCeti.IsProper (indicatorEReal S) := by
  rcases hS with ⟨x₀, hx₀⟩
  exact TauCeti.isProper_iff.mpr ⟨indicatorEReal_ne_bot S, x₀, by simp [hx₀]⟩

/-- For any closed set `S`, `indicatorEReal S` is lower semicontinuous. -/
theorem lowerSemicontinuous_indicatorEReal {H : Type*} [TopologicalSpace H] {S : Set H}
    (hS : IsClosed S) : LowerSemicontinuous (indicatorEReal S) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  by_cases hy0 : (0 : EReal) ≤ y
  · by_cases hyt : y = ⊤
    · subst hyt
      have heq : indicatorEReal S ⁻¹' Set.Iic (⊤ : EReal) = Set.univ := by
        ext x; simp
      rw [heq]; exact isClosed_univ
    · have heq : indicatorEReal S ⁻¹' Set.Iic y = S := by
        ext x
        by_cases hx : x ∈ S
        · simp [hx, hy0]
        · simp [hx, hyt]
      rw [heq]; exact hS
  · push Not at hy0
    have heq : indicatorEReal S ⁻¹' Set.Iic y = ∅ := by
      ext x
      by_cases hx : x ∈ S
      · simp [hx, not_le.mpr hy0]
      · simp [hx, not_le.mpr (hy0.trans_le le_top)]
    rw [heq]; exact isClosed_empty

/-- For any convex set `S`, `indicatorEReal S` has convex real epigraph. -/
theorem convex_epigraph_indicatorEReal {H : Type*} [AddCommMonoid H] [Module ℝ H] {S : Set H}
    (hS : Convex ℝ S) : Convex ℝ {p : H × ℝ | indicatorEReal S p.1 ≤ p.2} := by
  classical
  have heq : indicatorEReal S = fun x ↦ if x ∈ S then ((0 : ℝ) : EReal) else ⊤ := by
    ext x; by_cases hx : x ∈ S <;> simp [hx]
  rw [heq]
  exact TauCeti.convexOn_iff_convex_epigraph_ite.mp (convexOn_const 0 hS)

/-- For `0 < M` (`Nonempty (Fin M)`), the pointwise supremum of `indicatorEReal (𝒳 i)` over
`i : Fin M` equals the indicator of the intersection `⋂ i : Fin M, 𝒳 i`. -/
theorem iSup_indicatorEReal_eq {H : Type*} {M : ℕ} (hM : 0 < M) (𝒳 : Fin M → Set H) (x : H) :
    (⨆ i : Fin M, indicatorEReal (𝒳 i) x) = indicatorEReal (⋂ i : Fin M, 𝒳 i) x := by
  let i₀ : Fin M := ⟨0, hM⟩
  by_cases hx : x ∈ ⋂ i : Fin M, 𝒳 i
  · rw [indicatorEReal_of_mem hx]
    refine le_antisymm (iSup_le fun i ↦ ?_) ?_
    · rw [indicatorEReal_of_mem (Set.mem_iInter.mp hx i)]
    · calc (0 : EReal) = indicatorEReal (𝒳 i₀) x :=
            (indicatorEReal_of_mem (Set.mem_iInter.mp hx i₀)).symm
        _ ≤ ⨆ i : Fin M, indicatorEReal (𝒳 i) x := le_iSup (fun i ↦ indicatorEReal (𝒳 i) x) i₀
  · rw [indicatorEReal_of_notMem hx]
    rw [Set.mem_iInter, not_forall] at hx
    rcases hx with ⟨i, hi⟩
    exact top_unique <| (indicatorEReal_of_notMem hi).symm.le.trans
      (le_iSup (fun j ↦ indicatorEReal (𝒳 j) x) i)

/-- Global minimizer set $\mathcal{X}^\star = \{x^\star \in \mathrm{dom}(F) : \forall y,\,
F(x^\star) \le F(y)\}$ of an extended-real objective `F : H → EReal`. -/
def erealArgminSet {H : Type*} (F : H → EReal) : Set H :=
  {xStar : H | F xStar ≠ ⊤ ∧ ∀ y : H, F xStar ≤ F y}

/-- Unfolding equation for `erealArgminSet`. -/
theorem erealArgminSet_def {H : Type*} (F : H → EReal) :
    erealArgminSet F = {xStar : H | F xStar ≠ ⊤ ∧ ∀ y : H, F xStar ≤ F y} := rfl

/-- Membership characterization for `erealArgminSet`. -/
@[simp, grind =]
theorem mem_erealArgminSet_iff {H : Type*} {F : H → EReal} {xStar : H} :
    xStar ∈ erealArgminSet F ↔ F xStar ≠ ⊤ ∧ ∀ y : H, F xStar ≤ F y := Iff.rfl

/-- For any proper objective `F`, `erealArgminSet F` coincides with `{x | IsMinOn F Set.univ x}`. -/
theorem mem_erealArgminSet_iff_isMinOn {H : Type*} {F : H → EReal} (hF : TauCeti.IsProper F)
    {xStar : H} : xStar ∈ erealArgminSet F ↔ IsMinOn F Set.univ xStar := by
  rw [mem_erealArgminSet_iff, isMinOn_univ_iff]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rcases hF.exists_ne_top with ⟨x₀, hx₀⟩
  exact ne_top_of_le_ne_top hx₀ (h x₀)

/-- Any two minimizers in `erealArgminSet F` attain the same extended-real and real values. -/
theorem toReal_eq_of_mem_erealArgminSet {H : Type*} {F : H → EReal}
    {x₁ x₂ : H} (hx₁ : x₁ ∈ erealArgminSet F) (hx₂ : x₂ ∈ erealArgminSet F) :
    (F x₁).toReal = (F x₂).toReal :=
  congrArg EReal.toReal (le_antisymm (hx₁.2 x₂) (hx₂.2 x₁))

/-- For any real-valued objective `f : H → ℝ`, `erealArgminSet (fun x ↦ (f x : EReal))` equals
`argminSet f`. -/
theorem erealArgminSet_coe_eq_argminSet {H : Type*} (f : H → ℝ) :
    erealArgminSet (fun x ↦ (f x : EReal)) = argminSet f := by
  ext xStar
  simp [mem_erealArgminSet_iff, mem_argminSet_iff, isMinOn_univ_iff]

/-- Exact equivalence between the inequality-constrained optimization problem
$\min \{f_0(x) : f_i(x) \le 0\;\forall i\}$ and the composite optimization problem
$\min_x (f_0(x) + \mathbb{I}_S(x))$ where $S = \{x : \forall i,\, f_i(x) \le 0\}$. -/
theorem mem_erealArgminSet_composite_indicator_iff {H : Type*} {M : ℕ} (f₀ : H → ℝ)
    (f : Fin M → H → ℝ) (xStar : H) :
    let S : Set H := {x : H | ∀ i : Fin M, f i x ≤ 0}
    xStar ∈ erealArgminSet (TauCeti.erealCompositeObj f₀ (indicatorEReal S)) ↔
      xStar ∈ S ∧ ∀ y ∈ S, f₀ xStar ≤ f₀ y := by
  intro S
  rw [mem_erealArgminSet_iff, ne_eq, TauCeti.erealCompositeObj_eq_top_iff,
    indicatorEReal_eq_top_iff, not_not]
  refine ⟨fun ⟨hxS, hle⟩ ↦ ⟨hxS, fun y hyS ↦ ?_⟩, fun ⟨hxS, hle⟩ ↦ ⟨hxS, fun y ↦ ?_⟩⟩
  · have hy := hle y
    rw [TauCeti.erealCompositeObj_def, TauCeti.erealCompositeObj_def,
      indicatorEReal_of_mem hxS, indicatorEReal_of_mem hyS, add_zero, add_zero,
      EReal.coe_le_coe_iff] at hy
    exact hy
  · by_cases hyS : y ∈ S
    · rw [TauCeti.erealCompositeObj_def, TauCeti.erealCompositeObj_def,
        indicatorEReal_of_mem hxS, indicatorEReal_of_mem hyS, add_zero, add_zero,
        EReal.coe_le_coe_iff]
      exact hle y hyS
    · rw [TauCeti.erealCompositeObj_def f₀ (indicatorEReal S) y,
        indicatorEReal_of_notMem hyS, EReal.coe_add_top]
      exact le_top

/-! ### Nonsmooth convex Polyak–Łojasiewicz class $\mathcal{F}_{\mathrm{cPL}}^{\infty,\mu}$ -/

/-- For a proper lower semicontinuous functional `F : H → EReal`, `erealArgminSet F` is closed. -/
theorem isClosed_erealArgminSet {H : Type*} [TopologicalSpace H] {F : H → EReal}
    (hF : TauCeti.IsProper F) (hlsc : LowerSemicontinuous F) :
    IsClosed (erealArgminSet F) := by
  have heq : erealArgminSet F = ⋂ y : H, {x : H | F x ≤ F y} := by
    ext x
    rw [mem_erealArgminSet_iff_isMinOn hF, isMinOn_univ_iff, Set.mem_iInter]
    rfl
  rw [heq]
  exact isClosed_iInter fun y ↦ (lowerSemicontinuous_iff_isClosed_preimage.mp hlsc) (F y)

/-- For a proper functional `F : H → EReal` with convex real epigraph, `erealArgminSet F` is
convex. -/
theorem convex_erealArgminSet {H : Type*} [AddCommMonoid H] [Module ℝ H] {F : H → EReal}
    (hF : TauCeti.IsProper F) (hconv : Convex ℝ {p : H × ℝ | F p.1 ≤ p.2}) :
    Convex ℝ (erealArgminSet F) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  have hcomb := TauCeti.le_coe_of_convex_epigraph hconv hx₁.1 hx₂.1 ha hb hab
  have heq_val : (F x₂).toReal = (F x₁).toReal := toReal_eq_of_mem_erealArgminSet hx₂ hx₁
  have hlin : a * (F x₁).toReal + b * (F x₂).toReal = (F x₁).toReal := by
    rw [heq_val, ← add_mul, hab, one_mul]
  rw [hlin, EReal.coe_toReal hx₁.1 (hF.ne_bot x₁)] at hcomb
  exact ⟨ne_top_of_le_ne_top hx₁.1 hcomb, fun y ↦ hcomb.trans (hx₁.2 y)⟩

/-- The nonsmooth convex Polyak–Łojasiewicz class $\mathcal{F}_{\mathrm{cPL}}^{\infty,\mu}$ of
proper, lower semicontinuous, convex extended-real functionals on a real Hilbert space `H` with
nonempty global minimizer set satisfying
$(F(x) - F(x^\star)) \le \frac{1}{2 \mu} \mathrm{dist}(0, \partial F(x))^2$ whenever
$\partial F(x) \ne \emptyset$ (`0 < μ`). -/
def ConvexPLNonsmoothClass (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ : ℝ) : Set (H → EReal) :=
  {F : H → EReal | 0 < μ ∧ TauCeti.IsProper F ∧ LowerSemicontinuous F ∧
    Convex ℝ {p : H × ℝ | F p.1 ≤ p.2} ∧ (erealArgminSet F).Nonempty ∧
    ∀ x : H, (TauCeti.subdifferential (innerₗ H) F x).Nonempty →
      ∀ xStar ∈ erealArgminSet F,
        (F x).toReal - (F xStar).toReal ≤
          1 / (2 * μ) * Metric.infDist 0 (TauCeti.subdifferential (innerₗ H) F x) ^ 2}

/-- Unfolding equation for `ConvexPLNonsmoothClass`. -/
theorem convexPLNonsmoothClass_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ : ℝ) :
    ConvexPLNonsmoothClass H μ =
      {F : H → EReal | 0 < μ ∧ TauCeti.IsProper F ∧ LowerSemicontinuous F ∧
        Convex ℝ {p : H × ℝ | F p.1 ≤ p.2} ∧ (erealArgminSet F).Nonempty ∧
        ∀ x : H, (TauCeti.subdifferential (innerₗ H) F x).Nonempty →
          ∀ xStar ∈ erealArgminSet F,
            (F x).toReal - (F xStar).toReal ≤
              1 / (2 * μ) *
                Metric.infDist 0 (TauCeti.subdifferential (innerₗ H) F x) ^ 2} := rfl

/-- Membership characterization for `ConvexPLNonsmoothClass`. -/
@[simp, grind =]
theorem mem_convexPLNonsmoothClass_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ : ℝ} {F : H → EReal} :
    F ∈ ConvexPLNonsmoothClass H μ ↔
      0 < μ ∧ TauCeti.IsProper F ∧ LowerSemicontinuous F ∧
        Convex ℝ {p : H × ℝ | F p.1 ≤ p.2} ∧ (erealArgminSet F).Nonempty ∧
        ∀ x : H, (TauCeti.subdifferential (innerₗ H) F x).Nonempty →
          ∀ xStar ∈ erealArgminSet F,
            (F x).toReal - (F xStar).toReal ≤
              1 / (2 * μ) *
                Metric.infDist 0 (TauCeti.subdifferential (innerₗ H) F x) ^ 2 := Iff.rfl

/-- Pointwise subgradient characterization of `ConvexPLNonsmoothClass`: the `infDist 0 (∂F(x))`
condition is equivalent to `(F x).toReal - (F xStar).toReal ≤ 1 / (2 * μ) * ‖s‖ ^ 2` for every
subgradient `s ∈ ∂F(x)`. -/
theorem mem_convexPLNonsmoothClass_iff_forall_subgradient
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {μ : ℝ} {F : H → EReal} :
    F ∈ ConvexPLNonsmoothClass H μ ↔
      0 < μ ∧ TauCeti.IsProper F ∧ LowerSemicontinuous F ∧
        Convex ℝ {p : H × ℝ | F p.1 ≤ p.2} ∧ (erealArgminSet F).Nonempty ∧
        ∀ x : H, ∀ s ∈ TauCeti.subdifferential (innerₗ H) F x,
          ∀ xStar ∈ erealArgminSet F,
            (F x).toReal - (F xStar).toReal ≤ 1 / (2 * μ) * ‖s‖ ^ 2 := by
  rw [mem_convexPLNonsmoothClass_iff]
  refine and_congr_right fun hμ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h x s hs xStar hxStar ↦ ?_,
      fun h x hne xStar hxStar ↦ ?_⟩
  · have hdist : Metric.infDist (0 : H) (TauCeti.subdifferential (innerₗ H) F x) ≤ ‖s‖ := by
      have h1 := Metric.infDist_le_dist_of_mem (x := (0 : H)) hs
      rwa [dist_zero_left] at h1
    have hsq := pow_le_pow_left₀ Metric.infDist_nonneg hdist 2
    exact (h x ⟨s, hs⟩ xStar hxStar).trans (mul_le_mul_of_nonneg_left hsq (by positivity))
  · by_cases hpos : 0 < (F x).toReal - (F xStar).toReal
    · have hlb : Real.sqrt (2 * μ * ((F x).toReal - (F xStar).toReal)) ≤
          Metric.infDist (0 : H) (TauCeti.subdifferential (innerₗ H) F x) := by
        refine (Metric.le_infDist hne).mpr fun s hs ↦ ?_
        rw [dist_zero_left]
        have hs_ineq := h x s hs xStar hxStar
        have hmul : 2 * μ * ((F x).toReal - (F xStar).toReal) ≤ ‖s‖ ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_left hs_ineq (by positivity : 0 ≤ 2 * μ)
          have h2 : 2 * μ * (1 / (2 * μ) * ‖s‖ ^ 2) = ‖s‖ ^ 2 := by field_simp [hμ.ne']
          rwa [h2] at h1
        exact Real.sqrt_le_iff.mpr ⟨norm_nonneg s, hmul⟩
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hlb 2
      rw [Real.sq_sqrt (by positivity)] at hsq
      have hdiv := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 1 / (2 * μ))
      have hlhs : 1 / (2 * μ) * (2 * μ * ((F x).toReal - (F xStar).toReal)) =
          (F x).toReal - (F xStar).toReal := by field_simp [hμ.ne']
      rwa [hlhs] at hdiv
    · push Not at hpos
      exact hpos.trans (by positivity)

section NonsmoothPLTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem hasFDerivAt_innerSL_iff_hasGradientAt' {F : H → ℝ} {g x : H} :
    HasFDerivAt F (innerSL ℝ g) x ↔ HasGradientAt F g x := by
  have heq : InnerProductSpace.toDual ℝ H g = innerSL ℝ g := by ext; rfl
  rw [hasGradientAt_iff_hasFDerivAt, heq]

/-- Subdifferential of a convex Fréchet-differentiable real function coerced to `EReal`:
`subdifferential (innerₗ H) (fun y ↦ (F y : EReal)) x = {gradient F x}`. -/
theorem subdifferential_coe_eq_singleton_gradient {β : ℝ} {F : H → ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad β F (gradient F)) (hconv : ConvexOn ℝ Set.univ F)
    (x : H) :
    TauCeti.subdifferential (innerₗ H) (fun y ↦ (F y : EReal)) x = {gradient F x} := by
  ext s
  rw [TauCeti.mem_subdifferential_coe_iff, Set.mem_singleton_iff]
  constructor
  · intro hs
    let v : H := s - gradient F x
    have hdiff : ∀ t : ℝ, 0 < t → t * ‖v‖ ^ 2 ≤ (β / 2 * t ^ 2) * ‖v‖ ^ 2 := by
      intro t ht
      have hsub := hs (x + t • v)
      have hub := hsmooth.apply_le_add_inner_add_div_norm_sq x (x + t • v)
      rw [add_sub_cancel_left, innerₗ_apply_apply, real_inner_smul_left,
        real_inner_comm s v] at hsub
      rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht.le,
        mul_pow] at hub
      have hlin : t * (⟪s, v⟫_ℝ - ⟪gradient F x, v⟫_ℝ) ≤ β / 2 * (t ^ 2 * ‖v‖ ^ 2) := by linarith
      rw [← inner_sub_left, show s - gradient F x = v from rfl, real_inner_self_eq_norm_sq] at hlin
      linarith
    by_contra hne
    have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    let t₀ : ℝ := 1 / (β + 1)
    have ht₀ : 0 < t₀ := div_pos one_pos (by linarith [hsmooth.nonneg])
    have hle : t₀ ≤ β / 2 * t₀ ^ 2 := le_of_mul_le_mul_right (hdiff t₀ ht₀) hv_pos
    have hle' : 1 ≤ β / 2 * t₀ := le_of_mul_le_mul_left (by linarith) ht₀
    have hβ_nn : 0 ≤ β := hsmooth.nonneg
    have hlt : β / 2 * t₀ < 1 := by
      dsimp only [t₀]
      rw [mul_one_div, div_lt_one (by positivity)]
      linarith
    linarith
  · rintro rfl y
    rw [innerₗ_apply_apply, real_inner_comm]
    exact hconv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt x) y

/-- Smooth-to-nonsmooth bridge: if `F ∈ ConvexPLSmoothClass H β μ`, then `fun x ↦ (F x : EReal)`
belongs to `ConvexPLNonsmoothClass H μ`. -/
theorem coe_mem_convexPLNonsmoothClass_of_mem_convexPLSmoothClass {β μ : ℝ} {F : H → ℝ}
    (hF : F ∈ ConvexPLSmoothClass H β μ) :
    (fun x ↦ (F x : EReal)) ∈ ConvexPLNonsmoothClass H μ := by
  rcases mem_convexPLSmoothClass_iff.mp hF with ⟨hμ, _, hsmooth, hconv, hne, hpl⟩
  rw [mem_convexPLNonsmoothClass_iff_forall_subgradient]
  have hconv_epi : Convex ℝ {p : H × ℝ | ((F p.1 : EReal) ≤ p.2)} := by
    have heq : {p : H × ℝ | ((F p.1 : EReal) ≤ p.2)} = {p : H × ℝ | p.1 ∈ Set.univ ∧ F p.1 ≤ p.2} :=
      by ext ⟨x, r⟩; simp
    rw [heq]
    exact convexOn_iff_convex_epigraph.mp hconv
  refine ⟨hμ, TauCeti.isProper_coe F,
    (continuous_coe_real_ereal.comp hsmooth.continuous).lowerSemicontinuous, hconv_epi, ?_, ?_⟩
  · rwa [erealArgminSet_coe_eq_argminSet]
  · intro x s hs xStar hxStar
    rw [subdifferential_coe_eq_singleton_gradient hsmooth hconv x, Set.mem_singleton_iff] at hs
    rw [erealArgminSet_coe_eq_argminSet] at hxStar
    subst hs
    simpa using hpl x xStar hxStar

/-- Composite inclusion $\mathcal{F}_{\mathrm{SC}}^{\beta,\mu} + \mathcal{F}_{\mathrm{C}}^\infty
\subseteq \mathcal{F}_{\mathrm{cPL}}^{\infty,\mu}$: if `f ∈ StronglyConvexSmoothClass H β μ` and
`g : H → EReal` is proper, lower semicontinuous, and epigraph-convex, then
`TauCeti.erealCompositeObj f g ∈ ConvexPLNonsmoothClass H μ`. -/
theorem erealCompositeObj_mem_convexPLNonsmoothClass {β μ : ℝ} {f : H → ℝ} {g : H → EReal}
    (hf : f ∈ StronglyConvexSmoothClass H β μ) (hg_prop : TauCeti.IsProper g)
    (hg_lsc : LowerSemicontinuous g) (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) :
    TauCeti.erealCompositeObj f g ∈ ConvexPLNonsmoothClass H μ := by
  rcases mem_stronglyConvexSmoothClass_iff.mp hf with ⟨hμ, _, hsmooth, hsc⟩
  let F : H → EReal := TauCeti.erealCompositeObj f g
  have hF_prop : TauCeti.IsProper F :=
    TauCeti.isProper_iff.mpr ⟨TauCeti.erealCompositeObj_ne_bot hg_prop.ne_bot,
      let ⟨x₀, hx₀⟩ := hg_prop.exists_ne_top
      ⟨x₀, by rwa [ne_eq, TauCeti.erealCompositeObj_eq_top_iff]⟩⟩
  have hF_lsc : LowerSemicontinuous F := by
    intro x r hr
    rcases eq_or_ne r ⊥ with rfl | hr_bot
    · exact Filter.Eventually.of_forall fun y ↦ bot_lt_iff_ne_bot.mpr (hF_prop.ne_bot y)
    rcases eq_or_ne r ⊤ with rfl | hr_top
    · exact absurd hr not_top_lt
    set a : ℝ := r.toReal
    rw [← EReal.coe_toReal hr_top hr_bot] at hr ⊢
    have hstep (c : ℝ) (hc : c < f x) (hgc : ((a - c : ℝ) : EReal) < g x) :
        ∀ᶠ y in nhds x, (a : EReal) < F y := by
      filter_upwards [hsmooth.continuous.continuousAt.eventually (isOpen_Ioi.mem_nhds hc),
        hg_lsc x ((a - c : ℝ) : EReal) hgc] with y hyf hyg
      rcases eq_or_ne (g y) ⊤ with hyt | hyt
      · dsimp only [F]; rw [TauCeti.erealCompositeObj_def, hyt, EReal.coe_add_top]
        exact EReal.coe_lt_top a
      · dsimp only [F]; rw [TauCeti.erealCompositeObj_def,
          show (a : EReal) = (c : EReal) + ((a - c : ℝ) : EReal) by
            rw [← EReal.coe_add]; congr 1; ring]
        exact EReal.add_lt_add_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hyf) hyg.le
          (EReal.coe_ne_bot _) hyt
    rcases eq_or_ne (g x) ⊤ with hxt | hxt
    · exact hstep (f x - 1) (by linarith) (by rw [hxt]; exact EReal.coe_lt_top _)
    · set b : ℝ := (g x).toReal
      have hxb : (b : EReal) = g x := EReal.coe_toReal hxt (hg_prop.ne_bot x)
      dsimp only [F] at hr
      rw [TauCeti.erealCompositeObj_def, ← hxb, ← EReal.coe_add, gt_iff_lt,
        EReal.coe_lt_coe_iff] at hr
      exact hstep (f x - (f x + b - a) / 2) (by linarith)
        (by rw [← hxb, EReal.coe_lt_coe_iff]; linarith)
  have hf_conv : ConvexOn ℝ Set.univ f := strongConvexOn_zero.mp (hsc.mono hμ.le)
  have hF_conv : Convex ℝ {p : H × ℝ | F p.1 ≤ p.2} := by
    classical
    have heq : F = fun x ↦ if x ∈ {z | g z ≠ ⊤} then (TauCeti.compositeObj f g x : EReal) else ⊤ :=
      by
      ext x
      by_cases hx : g x ≠ ⊤
      · simp [F, hx, TauCeti.erealCompositeObj_eq_coe_compositeObj (hg_prop.ne_bot x) hx]
      · simp [F, not_not.mp hx, TauCeti.erealCompositeObj_def]
    rw [heq]
    exact TauCeti.convexOn_iff_convex_epigraph_ite.mp
      (TauCeti.convexOn_compositeObj hf_conv hg_conv hg_prop.ne_bot)
  obtain ⟨xStar, ⟨hxStar_dom, hxStar_min⟩, _⟩ :=
    TauCeti.existsUnique_isMinOn_compositeObj_of_strongConvexOn isClosed_univ (Set.subset_univ _)
      hg_prop hg_lsc hg_conv hμ hsc hsmooth.continuous.continuousOn.lowerSemicontinuousOn
  have hxStar_mem : xStar ∈ erealArgminSet F := by
    refine ⟨by dsimp only [F]; rwa [ne_eq, TauCeti.erealCompositeObj_eq_top_iff], fun y ↦ ?_⟩
    change TauCeti.erealCompositeObj f g xStar ≤ TauCeti.erealCompositeObj f g y
    rcases eq_or_ne (g y) ⊤ with hyt | hyt
    · rw [TauCeti.erealCompositeObj_def f g y, hyt, EReal.coe_add_top]; exact le_top
    · rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hg_prop.ne_bot xStar) hxStar_dom,
        TauCeti.erealCompositeObj_eq_coe_compositeObj (hg_prop.ne_bot y) hyt, EReal.coe_le_coe_iff]
      exact hxStar_min hyt
  rw [mem_convexPLNonsmoothClass_iff_forall_subgradient]
  refine ⟨hμ, hF_prop, hF_lsc, hF_conv, ⟨xStar, hxStar_mem⟩, fun x s hs xS hxS ↦ ?_⟩
  have hx_top : F x ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hs
  have hxg_top : g x ≠ ⊤ := by
    change TauCeti.erealCompositeObj f g x ≠ ⊤ at hx_top
    rwa [ne_eq, TauCeti.erealCompositeObj_eq_top_iff] at hx_top
  have hxSg_top : g xS ≠ ⊤ := by
    have h1 : TauCeti.erealCompositeObj f g xS ≠ ⊤ := hxS.1
    rwa [ne_eq, TauCeti.erealCompositeObj_eq_top_iff] at h1
  have hFx_eq : (F x).toReal = f x + (g x).toReal := by
    dsimp only [F]
    rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hg_prop.ne_bot x) hxg_top,
      EReal.toReal_coe, TauCeti.compositeObj_def]
  have hFxS_eq : (F xS).toReal = f xS + (g xS).toReal := by
    dsimp only [F]
    rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hg_prop.ne_bot xS) hxSg_top,
      EReal.toReal_coe, TauCeti.compositeObj_def]
  have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (F x).toReal - (F xS).toReal ≤
        ⟪s, x - xS⟫_ℝ - (1 - t) * (μ / 2 * ‖x - xS‖ ^ 2) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have ht0 : 0 < t := ht.1
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
    let z : H := (1 - t) • x + t • xS
    have hz_dom : g z ≠ ⊤ := (TauCeti.convex_setOf_ne_top hg_conv) hxg_top hxSg_top h1t ht0.le
      (sub_add_cancel 1 t)
    have hFz_top : F z ≠ ⊤ := by
      dsimp only [F]; rwa [ne_eq, TauCeti.erealCompositeObj_eq_top_iff]
    have hFz_eq : (F z).toReal = f z + (g z).toReal := by
      dsimp only [F]
      rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hg_prop.ne_bot z) hz_dom,
        EReal.toReal_coe, TauCeti.compositeObj_def]
    have hf_sc := hsc.2 (Set.mem_univ x) (Set.mem_univ xS) h1t ht0.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hf_sc
    have hg_cv := (TauCeti.convexOn_toReal hg_conv hg_prop.ne_bot).2 hxg_top hxSg_top h1t ht0.le
      (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hg_cv
    have hsub_z := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hs hFz_top
    have hzx : z - x = -(t • (x - xS)) := by dsimp only [z]; module
    rw [innerₗ_apply_apply, hzx, inner_neg_left, real_inner_smul_left,
      real_inner_comm s (x - xS)] at hsub_z
    change (F x).toReal + -(t * ⟪s, x - xS⟫_ℝ) ≤ (F z).toReal at hsub_z
    have hmul : t * ((F x).toReal - (F xS).toReal) ≤
        t * (⟪s, x - xS⟫_ℝ - (1 - t) * (μ / 2 * ‖x - xS‖ ^ 2)) := by
      dsimp only [z] at hFz_eq hsub_z
      nlinarith
    exact le_of_mul_le_mul_left hmul ht0
  have hcont_rhs : Continuous (fun t : ℝ ↦
      ⟪s, x - xS⟫_ℝ - (1 - t) * (μ / 2 * ‖x - xS‖ ^ 2)) := by fun_prop
  have hlim := ge_of_tendsto hcont_rhs.continuousWithinAt hev
  simp only [sub_zero, one_mul] at hlim
  have hcs : ⟪s, x - xS⟫_ℝ - μ / 2 * ‖x - xS‖ ^ 2 ≤ 1 / (2 * μ) * ‖s‖ ^ 2 := by
    have h1 := real_inner_le_norm s (x - xS)
    have hsq : 0 ≤ (‖s‖ - μ * ‖x - xS‖) ^ 2 := sq_nonneg _
    rw [show 1 / (2 * μ) * ‖s‖ ^ 2 = ‖s‖ ^ 2 / (2 * μ) by ring,
      le_div_iff₀ (by positivity : 0 < 2 * μ)]
    nlinarith
  exact hlim.trans hcs

/-- Moreau–Yosida regularization transfers nonsmooth convex PL to smooth convex PL: for every
`F ∈ ConvexPLNonsmoothClass H μ` and `τ : NNReal` with `0 < τ`, the Moreau envelope
`TauCeti.moreauEnvelope F τ` has `argminSet (TauCeti.moreauEnvelope F τ) = erealArgminSet F` and
belongs to `ConvexPLSmoothClass H (τ : ℝ)⁻¹ (μ / (1 + μ * (τ : ℝ)))`. -/
theorem moreauEnvelope_mem_convexPLSmoothClass {μ : ℝ} {F : H → EReal}
    (hF : F ∈ ConvexPLNonsmoothClass H μ) {τ : NNReal} (hτ : 0 < τ) :
    argminSet (TauCeti.moreauEnvelope F τ) = erealArgminSet F ∧
      TauCeti.moreauEnvelope F τ ∈ ConvexPLSmoothClass H (τ : ℝ)⁻¹ (μ / (1 + μ * (τ : ℝ))) := by
  rcases mem_convexPLNonsmoothClass_iff_forall_subgradient.mp hF with
    ⟨hμ, hprop, hlsc, hconv, hne, hpl⟩
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.mpr hτ
  have hgrad_eq : ∀ x : H,
      gradient (TauCeti.moreauEnvelope F τ) x = (τ : ℝ)⁻¹ • (x - TauCeti.proximalMap F τ x) :=
    TauCeti.gradient_moreauEnvelope hprop hconv hlsc hτ
  have hsmooth : TauCeti.HasLipschitzGrad (τ : ℝ)⁻¹ (TauCeti.moreauEnvelope F τ)
      (gradient (TauCeti.moreauEnvelope F τ)) := by
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨by positivity, fun x ↦ ?_, fun x y ↦ ?_⟩
    · rw [hasFDerivAt_innerSL_iff_hasGradientAt', hgrad_eq x]
      exact TauCeti.hasGradientAt_moreauEnvelope hprop hconv hlsc hτ x
    · have hlip := (TauCeti.lipschitzWith_gradient_moreauEnvelope hprop hconv hlsc hτ).dist_le_mul
        x y
      simpa [dist_eq_norm] using hlip
  have he_conv : ConvexOn ℝ Set.univ (TauCeti.moreauEnvelope F τ) :=
    TauCeti.convexOn_moreauEnvelope hprop hconv hlsc hτ
  have he_val_min : ∀ xStar ∈ erealArgminSet F,
      TauCeti.moreauEnvelope F τ xStar = (F xStar).toReal := by
    intro xStar hxStar
    have hp : TauCeti.proximalMap F τ xStar = xStar :=
      (TauCeti.proximalMap_eq_self_iff_forall_le hprop hconv hlsc hτ xStar).mpr hxStar.2
    rw [TauCeti.moreauEnvelope_eq_toReal_add_div hprop hconv hlsc hτ xStar, hp, sub_self,
      norm_zero, zero_pow two_ne_zero, zero_div, add_zero]
  have hargmin_eq : argminSet (TauCeti.moreauEnvelope F τ) = erealArgminSet F := by
    ext x
    constructor
    · intro hx
      have hg0 : gradient (TauCeti.moreauEnvelope F τ) x = 0 :=
        gradient_eq_zero_of_mem_argminSet hx
      rw [hgrad_eq x, smul_eq_zero, inv_eq_zero, or_iff_right hτ_pos.ne', sub_eq_zero] at hg0
      exact (mem_erealArgminSet_iff_isMinOn hprop).mpr
        ((TauCeti.proximalMap_eq_self_iff_isMinOn hprop hconv hlsc hτ x).mp hg0.symm)
    · intro hx
      refine isMinOn_univ_iff.mpr fun y ↦ ?_
      rw [he_val_min x hx, TauCeti.moreauEnvelope_eq_toReal_add_div hprop hconv hlsc hτ y]
      have hle : (F x).toReal ≤ (F (TauCeti.proximalMap F τ y)).toReal :=
        EReal.toReal_le_toReal (hx.2 _) (hprop.ne_bot x)
          (TauCeti.apply_proximalMap_ne_top hprop hconv hlsc hτ y)
      linarith [(by positivity : 0 ≤ ‖y - TauCeti.proximalMap F τ y‖ ^ 2 / (2 * (τ : ℝ)))]
  refine ⟨hargmin_eq, ?_⟩
  rw [mem_convexPLSmoothClass_iff]
  refine ⟨by positivity, by positivity, hsmooth, he_conv, hargmin_eq ▸ hne, fun x xStar hxStar ↦ ?_⟩
  rw [hargmin_eq] at hxStar
  let u : H := TauCeti.proximalMap F τ x
  let g : H := (τ : ℝ)⁻¹ • (x - u)
  have hg_sub : g ∈ TauCeti.subdifferential (innerₗ H) F u :=
    TauCeti.smul_sub_proximalMap_mem_subdifferential hprop hconv hlsc hτ x
  have hpl_u : (F u).toReal - (F xStar).toReal ≤ 1 / (2 * μ) * ‖g‖ ^ 2 :=
    hpl u g hg_sub xStar hxStar
  have he_x : TauCeti.moreauEnvelope F τ x = (F u).toReal + (τ : ℝ) / 2 * ‖g‖ ^ 2 := by
    rw [TauCeti.moreauEnvelope_eq_toReal_add_div hprop hconv hlsc hτ x]
    have hxu : x - u = (τ : ℝ) • g := (smul_inv_smul₀ hτ_pos.ne' (x - u)).symm
    change (F u).toReal + ‖x - u‖ ^ 2 / (2 * (τ : ℝ)) = (F u).toReal + (τ : ℝ) / 2 * ‖g‖ ^ 2
    rw [hxu, norm_smul, Real.norm_of_nonneg hτ_pos.le, mul_pow]
    field_simp [hτ_pos.ne']
  rw [he_x, he_val_min xStar hxStar, hgrad_eq x]
  change (F u).toReal + (τ : ℝ) / 2 * ‖g‖ ^ 2 - (F xStar).toReal ≤
    1 / (2 * (μ / (1 + μ * (τ : ℝ)))) * ‖g‖ ^ 2
  have hcoef : 1 / (2 * μ) + (τ : ℝ) / 2 = 1 / (2 * (μ / (1 + μ * (τ : ℝ)))) := by
    field_simp [hμ.ne']
  rw [← hcoef, add_mul]
  linarith

/-- **Sharp nonsmooth quadratic growth on $\mathcal{F}_{\mathrm{cPL}}^{\infty,\mu}$**: for every
`F ∈ ConvexPLNonsmoothClass H μ`, `x : H` with `F x ≠ ⊤`, and `xStar ∈ erealArgminSet F`,
`μ / 2 * Metric.infDist x (erealArgminSet F) ^ 2 ≤ (F x).toReal - (F xStar).toReal`. -/
theorem half_mul_infDist_sq_le_of_mem_convexPLNonsmoothClass {μ : ℝ} {F : H → EReal}
    (hF : F ∈ ConvexPLNonsmoothClass H μ) {x : H} (hx : F x ≠ ⊤)
    {xStar : H} (hxStar : xStar ∈ erealArgminSet F) :
    μ / 2 * Metric.infDist x (erealArgminSet F) ^ 2 ≤ (F x).toReal - (F xStar).toReal := by
  rcases mem_convexPLNonsmoothClass_iff.mp hF with ⟨hμ, hprop, hlsc, hconv, _, _⟩
  have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      μ / (2 * (1 + μ * t)) * Metric.infDist x (erealArgminSet F) ^ 2 ≤
        (F x).toReal - (F xStar).toReal := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := ht
    let τ : NNReal := Real.toNNReal t
    have hτ : 0 < τ := Real.toNNReal_pos.mpr ht_pos
    have hτ_coe : (τ : ℝ) = t := Real.coe_toNNReal t ht_pos.le
    rcases moreauEnvelope_mem_convexPLSmoothClass hF hτ with ⟨hargmin_eq, he_cpl⟩
    have he_pl : TauCeti.moreauEnvelope F τ ∈
        PLSmoothClass H (τ : ℝ)⁻¹ (μ / (1 + μ * (τ : ℝ))) :=
      convexPLSmoothClass_subset_plSmoothClass he_cpl
    have hxStar_e : xStar ∈ argminSet (TauCeti.moreauEnvelope F τ) := hargmin_eq.symm ▸ hxStar
    have hqg := half_mul_infDist_sq_le_of_mem_plSmoothClass he_pl x hxStar_e
    have he_le_F : TauCeti.moreauEnvelope F τ x ≤ (F x).toReal := by
      simpa using TauCeti.moreauEnvelope_le_toReal_add_div hprop hconv hlsc hτ x hx
    have he_xStar : TauCeti.moreauEnvelope F τ xStar = (F xStar).toReal := by
      have hp : TauCeti.proximalMap F τ xStar = xStar :=
        (TauCeti.proximalMap_eq_self_iff_forall_le hprop hconv hlsc hτ xStar).mpr hxStar.2
      rw [TauCeti.moreauEnvelope_eq_toReal_add_div hprop hconv hlsc hτ xStar, hp, sub_self,
        norm_zero, zero_pow two_ne_zero, zero_div, add_zero]
    have hdiv_eq : μ / (1 + μ * t) / 2 = μ / (2 * (1 + μ * t)) := by
      have hden : 1 + μ * t ≠ 0 := by positivity
      field_simp
    rw [hargmin_eq, he_xStar, hτ_coe, hdiv_eq] at hqg
    exact hqg.trans (by linarith)
  have hcont : ContinuousAt (fun t : ℝ ↦
      μ / (2 * (1 + μ * t)) * Metric.infDist x (erealArgminSet F) ^ 2) 0 := by
    refine ContinuousAt.mul ?_ continuousAt_const
    exact continuousAt_const.div (by fun_prop) (by positivity)
  have hlim := le_of_tendsto hcont.continuousWithinAt hev
  simpa using hlim

end NonsmoothPLTheory

/-! ### Proximal point algorithm on $\mathcal{F}_{\mathrm{cPL}}^{\infty,\mu}$ -/

section ProxPointAlgorithm

/-- Stationary proximal point baseline operator `π(F, x) = prox_F^c(x)` with step size `c : ℝ`. -/
noncomputable def proxPointBaseline {H : Type*} [NormedAddCommGroup H]
    (c : ℝ) (F : H → EReal) (x : H) : H :=
  TauCeti.proximalMap F (Real.toNNReal c) x

/-- Unfolding equation for `proxPointBaseline`. -/
theorem proxPointBaseline_def {H : Type*} [NormedAddCommGroup H]
    (c : ℝ) (F : H → EReal) (x : H) :
    proxPointBaseline c F x = TauCeti.proximalMap F (Real.toNNReal c) x := rfl

/-- Pointwise evaluation of `proxPointBaseline`. -/
@[simp, grind =]
theorem proxPointBaseline_apply {H : Type*} [NormedAddCommGroup H]
    (c : ℝ) (F : H → EReal) (x : H) :
    proxPointBaseline c F x = TauCeti.proximalMap F (Real.toNNReal c) x := rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Nonexpansiveness (`1`-Lipschitz continuity) of `proxPointBaseline c F` for `0 < c` and proper,
lower semicontinuous, epigraph-convex `F`. -/
theorem lipschitzWith_proxPointBaseline {c : ℝ} {F : H → EReal} (hc : 0 < c)
    (hprop : TauCeti.IsProper F) (hlsc : LowerSemicontinuous F)
    (hconv : Convex ℝ {p : H × ℝ | F p.1 ≤ p.2}) :
    LipschitzWith 1 (proxPointBaseline c F) :=
  TauCeti.lipschitzWith_proximalMap hprop hconv hlsc (Real.toNNReal_pos.mpr hc)

/-- Fixed points of `proxPointBaseline c F` (`0 < c`) coincide with `erealArgminSet F`. -/
theorem fixedPointSet_proxPointBaseline {c : ℝ} {F : H → EReal} (hc : 0 < c)
    (hprop : TauCeti.IsProper F) (hlsc : LowerSemicontinuous F)
    (hconv : Convex ℝ {p : H × ℝ | F p.1 ≤ p.2}) :
    fixedPointSet (proxPointBaseline c) F = erealArgminSet F := by
  have hτ : 0 < Real.toNNReal c := Real.toNNReal_pos.mpr hc
  ext x
  rw [mem_fixedPointSet_iff, proxPointBaseline_apply,
    TauCeti.proximalMap_eq_self_iff_isMinOn hprop hconv hlsc hτ x,
    mem_erealArgminSet_iff_isMinOn hprop]

/-- Sharp combined-rate monotonic linear convergence of `proxPointBaseline c` on
`ConvexPLNonsmoothClass H μ` (`0 < c`, `0 < μ`) with contraction rate
`(1 + c * μ + c ^ 2 * μ ^ 2)⁻¹/²`. -/
theorem proxPointBaseline_memExp_combined {c μ : ℝ} (hc : 0 < c) (hμ : 0 < μ) :
    MemExp (proxPointBaseline c) (ConvexPLNonsmoothClass H μ)
      (1 / Real.sqrt (1 + c * μ + c ^ 2 * μ ^ 2)) (ofBaseline (proxPointBaseline c)) := by
  let r : ℝ := 1 + c * μ + c ^ 2 * μ ^ 2
  have hr_gt : 1 < r := by dsimp only [r]; nlinarith [mul_pos hc hμ]
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt
  have hsqrt_gt : 1 < Real.sqrt r := (Real.lt_sqrt zero_le_one).mpr (by simpa using hr_gt)
  have hsqrt_pos : 0 < Real.sqrt r := zero_lt_one.trans hsqrt_gt
  have hγ_mem : 1 / Real.sqrt r ∈ Set.Ioo 0 1 :=
    ⟨by positivity, (div_lt_one hsqrt_pos).mpr hsqrt_gt⟩
  rw [memExp_ofBaseline_iff]
  refine ⟨hγ_mem, fun F hF ↦ ?_, fun F hF y ↦ ?_⟩
  · rcases mem_convexPLNonsmoothClass_iff.mp hF with ⟨_, hprop, hlsc, hconv, hne, _⟩
    rwa [fixedPointSet_proxPointBaseline hc hprop hlsc hconv]
  · rcases mem_convexPLNonsmoothClass_iff_forall_subgradient.mp hF with
      ⟨_, hprop, hlsc, hconv, hne, hpl⟩
    rw [fixedPointSet_proxPointBaseline hc hprop hlsc hconv]
    let τ : NNReal := Real.toNNReal c
    have hτ : 0 < τ := Real.toNNReal_pos.mpr hc
    have hτ_coe : (τ : ℝ) = c := Real.coe_toNNReal c hc.le
    let v : H := TauCeti.proximalMap F τ y
    let gv : H := (τ : ℝ)⁻¹ • (y - v)
    have hgv_sub : gv ∈ TauCeti.subdifferential (innerₗ H) F v :=
      TauCeti.smul_sub_proximalMap_mem_subdifferential hprop hconv hlsc hτ y
    have hv_top : F v ≠ ⊤ := TauCeti.apply_proximalMap_ne_top hprop hconv hlsc hτ y
    let S : Set H := erealArgminSet F
    have hdist_le_for : ∀ yStar ∈ S, Metric.infDist v S ≤ 1 / Real.sqrt r * dist y yStar := by
      intro yStar hyStar
      have hqg := half_mul_infDist_sq_le_of_mem_convexPLNonsmoothClass hF hv_top hyStar
      have hpl_v := hpl v gv hgv_sub yStar hyStar
      have hgv_sq : μ ^ 2 * Metric.infDist v S ^ 2 ≤ ‖gv‖ ^ 2 := by
        have hcomb : μ / 2 * Metric.infDist v S ^ 2 ≤ 1 / (2 * μ) * ‖gv‖ ^ 2 := hqg.trans hpl_v
        have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 2 * μ)
        have hl : 2 * μ * (μ / 2 * Metric.infDist v S ^ 2) = μ ^ 2 * Metric.infDist v S ^ 2 := by
          ring
        have hr' : 2 * μ * (1 / (2 * μ) * ‖gv‖ ^ 2) = ‖gv‖ ^ 2 := by field_simp [hμ.ne']
        rwa [hl, hr'] at hmul
      have hy_sub_v : y - v = c • gv := by
        rw [← hτ_coe]
        exact (smul_inv_smul₀ (by positivity : (τ : ℝ) ≠ 0) (y - v)).symm
      have hy_norm_sq : c ^ 2 * μ ^ 2 * Metric.infDist v S ^ 2 ≤ ‖y - v‖ ^ 2 := by
        rw [hy_sub_v, norm_smul, Real.norm_of_nonneg hc.le, mul_pow]
        nlinarith
      have hsub_yStar :=
        TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hgv_sub hyStar.1
      rw [innerₗ_apply_apply, show yStar - v = -(v - yStar) by abel, inner_neg_left,
        real_inner_comm gv (v - yStar)] at hsub_yStar
      have hinner_lb : c * μ * Metric.infDist v S ^ 2 ≤ 2 * ⟪y - v, v - yStar⟫_ℝ := by
        rw [hy_sub_v, real_inner_smul_left]
        nlinarith
      have hv_dist_sq : Metric.infDist v S ^ 2 ≤ ‖v - yStar‖ ^ 2 := by
        have hd : Metric.infDist v S ≤ ‖v - yStar‖ := by
          simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem hyStar
        exact pow_le_pow_left₀ Metric.infDist_nonneg hd 2
      have htotal_sq : r * Metric.infDist v S ^ 2 ≤ dist y yStar ^ 2 := by
        rw [dist_eq_norm, show y - yStar = (y - v) + (v - yStar) by abel, norm_add_sq_real]
        dsimp only [r]
        linarith
      have hdiv_sq : Metric.infDist v S ^ 2 ≤ (1 / Real.sqrt r * dist y yStar) ^ 2 := by
        rw [mul_pow, one_div_pow, Real.sq_sqrt hr_pos.le, one_div, inv_mul_eq_div,
          le_div_iff₀' hr_pos]
        exact htotal_sq
      exact le_of_pow_le_pow_left₀ two_ne_zero
        (mul_nonneg (by positivity) dist_nonneg) hdiv_sq
    have hdiv_inf : Real.sqrt r * Metric.infDist v S ≤ Metric.infDist y S := by
      refine (Metric.le_infDist hne).mpr fun yStar hyStar ↦ ?_
      have h1 := mul_le_mul_of_nonneg_left (hdist_le_for yStar hyStar) hsqrt_pos.le
      have h2 : Real.sqrt r * (1 / Real.sqrt r * dist y yStar) = dist y yStar := by
        field_simp [hsqrt_pos.ne']
      rwa [h2] at h1
    change Metric.infDist v S ≤ 1 / Real.sqrt r * Metric.infDist y S
    have hmul := mul_le_mul_of_nonneg_left hdiv_inf (by positivity : 0 ≤ 1 / Real.sqrt r)
    have hl : 1 / Real.sqrt r * (Real.sqrt r * Metric.infDist v S) = Metric.infDist v S := by
      field_simp [hsqrt_pos.ne']
    rwa [hl] at hmul

/-- Repaired Liao–Ding–Zheng minimum-rate monotonic linear convergence of `proxPointBaseline c` on
`ConvexPLNonsmoothClass H μ` (`0 < c`, `0 < μ`) with contraction rate
`min ((1 + c * μ)⁻¹/²) ((1 + c ^ 2 * μ ^ 2)⁻¹/²)`. -/
theorem proxPointBaseline_memExp {c μ : ℝ} (hc : 0 < c) (hμ : 0 < μ) :
    MemExp (proxPointBaseline c) (ConvexPLNonsmoothClass H μ)
      (min (1 / Real.sqrt (1 + c * μ)) (1 / Real.sqrt (1 + c ^ 2 * μ ^ 2)))
      (ofBaseline (proxPointBaseline c)) := by
  let γComb : ℝ := 1 / Real.sqrt (1 + c * μ + c ^ 2 * μ ^ 2)
  let γMin : ℝ := min (1 / Real.sqrt (1 + c * μ)) (1 / Real.sqrt (1 + c ^ 2 * μ ^ 2))
  have hcomb := (memExp_ofBaseline_iff _ _ _).mp (proxPointBaseline_memExp_combined (H := H) hc hμ)
  rcases hcomb with ⟨hγComb, hne, hstep⟩
  have hle_min : γComb ≤ γMin := by
    refine le_min ?_ ?_
    · exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (by nlinarith [sq_pos_of_pos (mul_pos hc hμ)]))
    · exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (by nlinarith [mul_pos hc hμ]))
  have hγMin_lt : γMin < 1 := by
    refine lt_of_le_of_lt (min_le_left _ _) ?_
    have hgt : 1 < Real.sqrt (1 + c * μ) :=
      (Real.lt_sqrt zero_le_one).mpr (by linarith [mul_pos hc hμ])
    exact (div_lt_one (zero_lt_one.trans hgt)).mpr hgt
  rw [memExp_ofBaseline_iff]
  refine ⟨⟨hγComb.1.trans_le hle_min, hγMin_lt⟩, hne, fun F hF y ↦ (hstep F hF y).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hle_min Metric.infDist_nonneg

/-- Automatic update regularity of `proxPointBaseline c` on `ConvexPLNonsmoothClass H μ`. -/
theorem isRegularAlg_proxPointBaseline {c μ : ℝ} (hc : 0 < c) (hμ : 0 < μ) :
    IsRegularAlg 0 (min (1 / Real.sqrt (1 + c * μ)) (1 / Real.sqrt (1 + c ^ 2 * μ ^ 2)))
      (ConvexPLNonsmoothClass H μ) (ofBaseline (proxPointBaseline c)) := by
  refine isRegularAlg_ofBaseline_of_lipschitz
    (proxPointBaseline_memExp (H := H) hc hμ).memPExp_zero fun F hF ↦ ?_
  rcases mem_convexPLNonsmoothClass_iff.mp hF with ⟨_, hprop, hlsc, hconv, _, _⟩
  exact ⟨1, lipschitzWith_proxPointBaseline hc hprop hlsc hconv⟩

/-- **Complete characterization of linearly convergent proximal point augmentations on
$\mathcal{F}_{\mathrm{cPL}}^{\infty,\mu}$** (repaired Corollary 3): at the Liao–Ding–Zheng rate
`γ = min (1 / √(1 + c * μ)) (1 / √(1 + c ^ 2 * μ ^ 2))`, every regular algorithm in
`MemPExp (proxPointBaseline c) (ConvexPLNonsmoothClass H μ) m γ` is an `ExpDecaySeq H m γ`
augmentation of `proxPointBaseline c`, trajectory-decaying augmentations produce `ExpDecaySeq ℝ
(m + 1) γ` fixed-point distances, and initial-distance-scaled augmentations lie uniformly in
`MemPExpHat`. -/
theorem corollary3_nonsmooth_cpl {c μ : ℝ} (hc : 0 < c) (hμ : 0 < μ) :
    let γ : ℝ := min (1 / Real.sqrt (1 + c * μ)) (1 / Real.sqrt (1 + c ^ 2 * μ ^ 2))
    let π := proxPointBaseline (H := H) c
    let ℱ := ConvexPLNonsmoothClass H μ
    (∀ (m : ℕ) (σ : Alg (H → EReal) H), MemPExp π ℱ m γ σ → IsRegularAlg m γ ℱ σ →
      (∀ (F : H → EReal) (ξ₀ : H),
        iterates (augmentedAlg π (matchingAug π σ)) F ξ₀ = iterates σ F ξ₀) ∧
      (∀ F ∈ ℱ, ∀ χ₀ : H,
        (fun t ↦ matchingAug π σ t F
          (iterateHistory (augmentedAlg π (matchingAug π σ)) F χ₀ t)) ∈ ExpDecaySeq H m γ)) ∧
    (∀ (m : ℕ) (v : Alg (H → EReal) H), ∀ F ∈ ℱ, ∀ ξ₀ : H,
      (fun t ↦ v t F (iterateHistory (augmentedAlg π v) F ξ₀ t)) ∈ ExpDecaySeq H m γ →
      (fun t ↦ Metric.infDist (iterates (augmentedAlg π v) F ξ₀ t) (fixedPointSet π F)) ∈
        ExpDecaySeq ℝ (m + 1) γ) ∧
    (∀ (m : ℕ) (pv : Polynomial ℝ) (v : Alg (H → EReal) H), pv ∈ PolyClass m →
      (∀ F ∈ ℱ, ∀ (t : ℕ) (hist : Fin (t + 1) → H),
        ‖v t F hist‖ ≤ pv.eval (t : ℝ) * γ ^ t * Metric.infDist (hist 0) (fixedPointSet π F)) →
      MemPExpHat π ℱ γ (augmentedAlg π v)) := by
  intro γ π ℱ
  refine necessity_completeness (proxPointBaseline_memExp (H := H) hc hμ) fun F hF ↦ ?_
  rcases mem_convexPLNonsmoothClass_iff.mp hF with ⟨_, hprop, hlsc, hconv, _, _⟩
  exact ⟨1, lipschitzWith_proxPointBaseline hc hprop hlsc hconv⟩

end ProxPointAlgorithm

/-- Concrete counterexample on `EuclideanSpace ℝ (Fin d)` (`0 < d`) refuting the literal rate
formula $\min\{(1 + c \mu)^{-1/2}, (1 + c^2 / (\beta \mu))^{-1/2}\}$ in Corollary 3 (`main.tex`,
line 293): for $f(x) = \frac{1}{4} \|x\|^2 \in \mathcal{F}_{\mathrm{SC}}^{1/2, 1/2}$ ($\mu = \beta
= 1/2$) coerced to $F(x) = (f(x) : \overline{\mathbb{R}}) \in
\mathcal{F}_{\mathrm{cPL}}^{\infty, 1/2}$ and proximal step size $c = 4$, we have
$\mathrm{prox}_F^4(x) = \frac{1}{3} x$, whereas the literal formula evaluates to $1 / \sqrt{65} <
1 / 3$, so `ofBaseline (proxPointBaseline 4)` belongs neither to `MemExp` nor to `MemPExpHat` at
that rate. -/
theorem counterexample_corollary3_literal_rate {d : ℕ} (hd : 0 < d) :
    let E := EuclideanSpace ℝ (Fin d)
    let f : E → ℝ := fun x ↦ (1 / 4 : ℝ) * ‖x‖ ^ 2
    let F : E → EReal := fun x ↦ (f x : EReal)
    let γLit : ℝ :=
      min (1 / Real.sqrt (1 + 4 * (1 / 2 : ℝ)))
        (1 / Real.sqrt (1 + 4 ^ 2 / ((1 / 2 : ℝ) * (1 / 2 : ℝ))))
    f ∈ StronglyConvexSmoothClass E (1 / 2) (1 / 2) ∧
      F ∈ ConvexPLNonsmoothClass E (1 / 2) ∧
      (∀ x : E, proxPointBaseline 4 F x = (1 / 3 : ℝ) • x) ∧
      ¬ MemExp (proxPointBaseline 4) (ConvexPLNonsmoothClass E (1 / 2)) γLit
          (ofBaseline (proxPointBaseline 4)) ∧
      ¬ MemPExpHat (proxPointBaseline 4) (ConvexPLNonsmoothClass E (1 / 2)) γLit
          (ofBaseline (proxPointBaseline 4)) := by
  intro E f F γLit
  have hf_sc : f ∈ StronglyConvexSmoothClass E (1 / 2) (1 / 2) := by
    have heq : f = fun x : E ↦ (1 / 2 : ℝ) / 2 * ‖x‖ ^ 2 := by ext x; dsimp [f]; ring
    exact heq ▸ half_mul_norm_sq_mem_stronglyConvexSmoothClass (by norm_num) (by norm_num)
  have hF_cpl : F ∈ ConvexPLNonsmoothClass E (1 / 2) :=
    coe_mem_convexPLNonsmoothClass_of_mem_convexPLSmoothClass
      (stronglyConvexSmoothClass_subset_convexPLSmoothClass hf_sc)
  have hprox : ∀ x : E, proxPointBaseline 4 F x = (1 / 3 : ℝ) • x := by
    intro x
    rcases mem_convexPLNonsmoothClass_iff.mp hF_cpl with ⟨_, hprop, hlsc, hconv, _, _⟩
    have hτ : 0 < Real.toNNReal (4 : ℝ) := by norm_num
    symm
    rw [proxPointBaseline_apply,
      TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hprop hconv hlsc hτ,
      TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hprop hconv hτ]
    have hgrad : gradient f = fun y : E ↦ (1 / 2 : ℝ) • y := by
      ext y i
      have hsmul :=
        ((TauCeti.hasLipschitzGrad_half_norm_sq (E := E)).hasFDerivAt y).const_smul (1 / 2 : ℝ)
      rw [show ((1 / 2 : ℝ) • fun z : E ↦ ‖z‖ ^ 2 / 2) = f by ext z; simp [f]; ring] at hsmul
      have hd' : HasFDerivAt f (innerSL ℝ ((1 / 2 : ℝ) • y)) y :=
        hsmul.congr_fderiv (by ext v; simp)
      rw [(hasFDerivAt_innerSL_iff_hasGradientAt'.mp hd').gradient]
    rcases mem_stronglyConvexSmoothClass_iff.mp hf_sc with ⟨_, _, hsmooth, hsc⟩
    have hconv_f : ConvexOn ℝ Set.univ f := strongConvexOn_zero.mp (hsc.mono (by norm_num))
    rw [subdifferential_coe_eq_singleton_gradient hsmooth hconv_f, Set.mem_singleton_iff,
      Real.coe_toNNReal 4 (by norm_num), hgrad]
    module
  have hfix : fixedPointSet (proxPointBaseline 4) F = ({0} : Set E) := by
    ext x
    rw [mem_fixedPointSet_iff, hprox, Set.mem_singleton_iff]
    constructor
    · intro hx
      have hsub : x - (1 / 3 : ℝ) • x = 0 := sub_eq_zero.mpr hx.symm
      have htwo : (2 / 3 : ℝ) • x = 0 := by
        calc (2 / 3 : ℝ) • x = (1 - (1 / 3 : ℝ)) • x := by norm_num
          _ = (1 : ℝ) • x - (1 / 3 : ℝ) • x := sub_smul 1 (1 / 3 : ℝ) x
          _ = x - (1 / 3 : ℝ) • x := by rw [one_smul]
          _ = 0 := hsub
      rcases smul_eq_zero.mp htwo with h0 | hx0
      · norm_num at h0
      · exact hx0
    · rintro rfl; simp
  have hnot_hat : ¬ MemPExpHat (proxPointBaseline 4) (ConvexPLNonsmoothClass E (1 / 2)) γLit
      (ofBaseline (proxPointBaseline 4)) := by
    rintro ⟨m, p, hcert⟩
    rcases certifiesPExp_iff.mp hcert with ⟨hγ, hp, _, hbound⟩
    let e₀ : E := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
    have he₀_norm : ‖e₀‖ = 1 := by rw [PiLp.norm_single, norm_one]
    have hiter : ∀ t : ℕ, (proxPointBaseline 4 F)^[t] e₀ = ((1 / 3 : ℝ) ^ t) • e₀ := fun t ↦ by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Function.iterate_succ_apply', ih, hprox, smul_smul]
        congr 1; ring
    let seq : ℕ → ℝ := fun t ↦
      Metric.infDist (iterates (ofBaseline (proxPointBaseline 4)) F e₀ t)
        (fixedPointSet (proxPointBaseline 4) F)
    have hmem_exp : seq ∈ ExpDecaySeq ℝ m γLit := by
      rw [mem_expDecaySeq_iff]
      refine ⟨hγ, p, hp, fun t ↦ ?_⟩
      rw [Real.norm_of_nonneg Metric.infDist_nonneg]
      have ht := hbound F hF_cpl e₀ t
      simpa only [seq, hfix, Metric.infDist_singleton, dist_zero_right, he₀_norm, mul_one] using ht
    have hlt_rate : γLit < (1 / 3 : ℝ) := by
      refine lt_of_le_of_lt (min_le_right _ _) ?_
      have h65 : (1 + 4 ^ 2 / ((1 / 2 : ℝ) * (1 / 2 : ℝ))) = 65 := by norm_num
      rw [h65, div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num), one_mul, one_mul]
      exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hnot_exp : seq ∉ ExpDecaySeq ℝ m γLit := by
      refine not_mem_expDecaySeq_of_subseq_ge hγ.1 hlt_rate one_pos zero_lt_one (fun k ↦ ?_) m
      rw [one_mul, one_mul]
      dsimp only [seq]
      rw [iterates_ofBaseline, hiter (k + 1), hfix, Metric.infDist_singleton, dist_zero_right,
        norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)]
    exact hnot_exp hmem_exp
  exact ⟨hf_sc, hF_cpl, hprox, fun hexp ↦ hnot_hat hexp.memPExpHat, hnot_hat⟩

/-! ### Polyhedral feasible sets and projected gradient descent -/

section PolyhedralDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Polyhedral feasible set $\mathcal{X} = \{x \in H : \forall i \in \mathrm{Fin}\, M,\,
\langle a_i, x \rangle \le b_i\}$. -/
def polyhedralSet {M : ℕ} (a : Fin M → H) (b : Fin M → ℝ) : Set H :=
  {x : H | ∀ i : Fin M, ⟪a i, x⟫_ℝ ≤ b i}

/-- Unfolding equation for `polyhedralSet`. -/
theorem polyhedralSet_def {M : ℕ} (a : Fin M → H) (b : Fin M → ℝ) :
    polyhedralSet a b = {x : H | ∀ i : Fin M, ⟪a i, x⟫_ℝ ≤ b i} := rfl

/-- Membership characterization for `polyhedralSet`. -/
@[simp, grind =]
theorem mem_polyhedralSet_iff {M : ℕ} {a : Fin M → H} {b : Fin M → ℝ} {x : H} :
    x ∈ polyhedralSet a b ↔ ∀ i : Fin M, ⟪a i, x⟫_ℝ ≤ b i := Iff.rfl

/-- Every `polyhedralSet a b` is closed. -/
theorem isClosed_polyhedralSet {M : ℕ} (a : Fin M → H) (b : Fin M → ℝ) :
    IsClosed (polyhedralSet a b) := by
  have heq : polyhedralSet a b = ⋂ i : Fin M, {x : H | ⟪a i, x⟫_ℝ ≤ b i} := by ext x; simp
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_le (continuous_const.inner continuous_id) continuous_const

/-- Every `polyhedralSet a b` is convex. -/
theorem convex_polyhedralSet {M : ℕ} (a : Fin M → H) (b : Fin M → ℝ) :
    Convex ℝ (polyhedralSet a b) := by
  intro x hx y hy u v hu hv huv i
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have h1 := mul_le_mul_of_nonneg_left (hx i) hu
  have h2 := mul_le_mul_of_nonneg_left (hy i) hv
  have hsum : u * b i + v * b i = b i := by rw [← add_mul, huv, one_mul]
  linarith

/-- Euclidean metric projection onto a nonempty `polyhedralSet a b`, defined via the unit-step
proximal operator of `indicatorEReal (polyhedralSet a b)`. -/
noncomputable def polyhedralProj {M : ℕ} (a : Fin M → H) (b : Fin M → ℝ) (x : H) : H :=
  TauCeti.proximalMap (indicatorEReal (polyhedralSet a b)) 1 x

/-- Unfolding equation for `polyhedralProj`. -/
theorem polyhedralProj_def {M : ℕ} (a : Fin M → H) (b : Fin M → ℝ) (x : H) :
    polyhedralProj a b x = TauCeti.proximalMap (indicatorEReal (polyhedralSet a b)) 1 x := rfl

end PolyhedralDefs

section PolyhedralConstrained

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Scale invariance: for every `τ : NNReal` with `0 < τ` and nonempty `polyhedralSet a b`,
`TauCeti.proximalMap (indicatorEReal (polyhedralSet a b)) τ x = polyhedralProj a b x`. -/
theorem proximalMap_indicatorEReal_polyhedralSet {M : ℕ} {a : Fin M → H} {b : Fin M → ℝ}
    (hne : (polyhedralSet a b).Nonempty) {τ : NNReal} (hτ : 0 < τ) (x : H) :
    TauCeti.proximalMap (indicatorEReal (polyhedralSet a b)) τ x = polyhedralProj a b x := by
  let S := polyhedralSet a b
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.mpr hτ
  have hprop := isProper_indicatorEReal hne
  have hlsc := lowerSemicontinuous_indicatorEReal (isClosed_polyhedralSet a b)
  have hconv := convex_epigraph_indicatorEReal (convex_polyhedralSet a b)
  let p := polyhedralProj a b x
  have hp_mem_res1 : p ∈ TauCeti.moreauYosidaResolvent (indicatorEReal S) 1 x :=
    TauCeti.proximalMap_mem_moreauYosidaResolvent hprop hconv hlsc zero_lt_one x
  have hp_S : p ∈ S := by
    have hnt := TauCeti.apply_proximalMap_ne_top hprop hconv hlsc zero_lt_one x
    exact indicatorEReal_ne_top_iff.mp hnt
  symm
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hprop hconv hlsc hτ,
    TauCeti.mem_moreauYosidaResolvent_iff]
  refine ⟨edist_ne_top x p, fun z _ ↦ ?_⟩
  by_cases hz : z ∈ S
  · have h1 := (TauCeti.mem_moreauYosidaResolvent_iff.mp hp_mem_res1).2 z (edist_ne_top x z)
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div zero_lt_one,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div zero_lt_one, NNReal.coe_one, mul_one,
      indicatorEReal_of_mem hp_S, indicatorEReal_of_mem hz, zero_add, zero_add,
      EReal.coe_le_coe_iff] at h1
    have hdist_sq : dist x p ^ 2 ≤ dist x z ^ 2 := by linarith
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ,
      indicatorEReal_of_mem hp_S, indicatorEReal_of_mem hz, zero_add, zero_add,
      EReal.coe_le_coe_iff]
    exact div_le_div_of_nonneg_right hdist_sq (by positivity)
  · rw [indicatorEReal_of_notMem hz, EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _)]
    exact le_top

/-- `polyhedralProj a b x` always lies in `polyhedralSet a b` when `polyhedralSet a b` is
nonempty. -/
theorem polyhedralProj_mem {M : ℕ} {a : Fin M → H} {b : Fin M → ℝ}
    (hne : (polyhedralSet a b).Nonempty) (x : H) :
    polyhedralProj a b x ∈ polyhedralSet a b := by
  have hprop := isProper_indicatorEReal hne
  have hlsc := lowerSemicontinuous_indicatorEReal (isClosed_polyhedralSet a b)
  have hconv := convex_epigraph_indicatorEReal (convex_polyhedralSet a b)
  exact indicatorEReal_ne_top_iff.mp
    (TauCeti.apply_proximalMap_ne_top hprop hconv hlsc zero_lt_one x)

/-- Obtuse-angle variational inequality characterization of `polyhedralProj a b`:
`p = polyhedralProj a b x ↔ p ∈ polyhedralSet a b ∧ ∀ y ∈ polyhedralSet a b, ⟪x - p, y - p⟫ ≤ 0`. -/
theorem eq_polyhedralProj_iff {M : ℕ} {a : Fin M → H} {b : Fin M → ℝ}
    (hne : (polyhedralSet a b).Nonempty) {x p : H} :
    p = polyhedralProj a b x ↔
      p ∈ polyhedralSet a b ∧ ∀ y ∈ polyhedralSet a b, ⟪x - p, y - p⟫_ℝ ≤ 0 := by
  let S := polyhedralSet a b
  have hprop := isProper_indicatorEReal hne
  have hlsc := lowerSemicontinuous_indicatorEReal (isClosed_polyhedralSet a b)
  have hconv := convex_epigraph_indicatorEReal (convex_polyhedralSet a b)
  rw [polyhedralProj_def,
    TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hprop hconv hlsc zero_lt_one,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hprop hconv zero_lt_one,
    NNReal.coe_one, inv_one, one_smul, TauCeti.mem_subdifferential_iff]
  constructor
  · rintro ⟨_, htop, hsub⟩
    have hp : p ∈ S := indicatorEReal_ne_top_iff.mp htop
    refine ⟨hp, fun y hy ↦ ?_⟩
    have hy_ineq := hsub y
    rw [indicatorEReal_of_mem hp, indicatorEReal_of_mem hy, zero_add, innerₗ_apply_apply,
      real_inner_comm (x - p) (y - p)] at hy_ineq
    exact EReal.coe_le_coe_iff.mp hy_ineq
  · rintro ⟨hp, hvi⟩
    refine ⟨indicatorEReal_ne_bot S p, indicatorEReal_ne_top_iff.mpr hp, fun y ↦ ?_⟩
    by_cases hy : y ∈ S
    · rw [indicatorEReal_of_mem hp, indicatorEReal_of_mem hy, zero_add, innerₗ_apply_apply,
        real_inner_comm (x - p) (y - p)]
      exact EReal.coe_le_coe_iff.mpr (hvi y hy)
    · rw [indicatorEReal_of_notMem hy]
      exact le_top

/-- Any feasible point `x ∈ polyhedralSet a b` is fixed by `polyhedralProj a b`. -/
theorem polyhedralProj_eq_self {M : ℕ} {a : Fin M → H} {b : Fin M → ℝ}
    (hne : (polyhedralSet a b).Nonempty) {x : H} (hx : x ∈ polyhedralSet a b) :
    polyhedralProj a b x = x :=
  ((eq_polyhedralProj_iff hne).mpr ⟨hx, fun _ _ ↦ by simp⟩).symm

/-- Nonexpansiveness (`1`-Lipschitz continuity) of `polyhedralProj a b`. -/
theorem lipschitzWith_one_polyhedralProj {M : ℕ} {a : Fin M → H} {b : Fin M → ℝ}
    (hne : (polyhedralSet a b).Nonempty) :
    LipschitzWith 1 (polyhedralProj a b) :=
  TauCeti.lipschitzWith_proximalMap (isProper_indicatorEReal hne)
    (convex_epigraph_indicatorEReal (convex_polyhedralSet a b))
    (lowerSemicontinuous_indicatorEReal (isClosed_polyhedralSet a b)) zero_lt_one

/-- Stationary projected gradient descent baseline operator
`π(f₀, x) = proj_𝒳(x - η • gradient f₀ x)`. -/
noncomputable def projGradBaseline {M : ℕ} (η : ℝ) (a : Fin M → H) (b : Fin M → ℝ)
    (f₀ : H → ℝ) (x : H) : H :=
  polyhedralProj a b (x - η • gradient f₀ x)

/-- Unfolding equation for `projGradBaseline`. -/
theorem projGradBaseline_def {M : ℕ} (η : ℝ) (a : Fin M → H) (b : Fin M → ℝ)
    (f₀ : H → ℝ) (x : H) :
    projGradBaseline η a b f₀ x = polyhedralProj a b (x - η • gradient f₀ x) := rfl

/-- Pointwise evaluation of `projGradBaseline`. -/
@[simp, grind =]
theorem projGradBaseline_apply {M : ℕ} (η : ℝ) (a : Fin M → H) (b : Fin M → ℝ)
    (f₀ : H → ℝ) (x : H) :
    projGradBaseline η a b f₀ x = polyhedralProj a b (x - η • gradient f₀ x) := rfl

/-- Identification of `projGradBaseline η a b f₀` (`0 < η`) with the proximal gradient step
`TauCeti.proxGradStep (gradient f₀) (indicatorEReal (polyhedralSet a b)) (Real.toNNReal η)`. -/
theorem projGradBaseline_eq_proxGradStep {M : ℕ} {η : ℝ} {a : Fin M → H} {b : Fin M → ℝ}
    (hne : (polyhedralSet a b).Nonempty) (hη : 0 < η) (f₀ : H → ℝ) (x : H) :
    projGradBaseline η a b f₀ x =
      TauCeti.proxGradStep (gradient f₀) (indicatorEReal (polyhedralSet a b))
        (Real.toNNReal η) x := by
  rw [TauCeti.proxGradStep_def, Real.coe_toNNReal η hη.le,
    proximalMap_indicatorEReal_polyhedralSet hne (Real.toNNReal_pos.mpr hη),
    projGradBaseline_apply]

/-- `(1 + η * β)`-Lipschitz continuity of `projGradBaseline η a b f₀` for `0 ≤ η` and `β`-smooth
`f₀`. -/
theorem lipschitzWith_projGradBaseline {M : ℕ} {η β : ℝ} {a : Fin M → H} {b : Fin M → ℝ}
    {f₀ : H → ℝ} (hne : (polyhedralSet a b).Nonempty) (hη : 0 ≤ η)
    (hsmooth : TauCeti.HasLipschitzGrad β f₀ (gradient f₀)) :
    LipschitzWith (Real.toNNReal (1 + η * β)) (projGradBaseline η a b f₀) := by
  have hcomp := (lipschitzWith_one_polyhedralProj hne).comp
    (lipschitzWith_gradDescentBaseline hη hsmooth)
  have heq : polyhedralProj a b ∘ gradDescentBaseline η f₀ = projGradBaseline η a b f₀ := rfl
  rw [heq, one_mul] at hcomp
  exact hcomp

/-- Fixed points of `projGradBaseline η a b f₀` (`0 < η`, `f₀ ∈ StronglyConvexSmoothClass H β μ`,
nonempty `polyhedralSet a b`) coincide with the composite minimizer set
`erealArgminSet (TauCeti.erealCompositeObj f₀ (indicatorEReal (polyhedralSet a b)))`. -/
theorem fixedPointSet_projGradBaseline {M : ℕ} {η β μ : ℝ} {a : Fin M → H} {b : Fin M → ℝ}
    {f₀ : H → ℝ} (hne : (polyhedralSet a b).Nonempty) (hη : 0 < η)
    (hf₀ : f₀ ∈ StronglyConvexSmoothClass H β μ) :
    fixedPointSet (projGradBaseline η a b) f₀ =
      erealArgminSet (TauCeti.erealCompositeObj f₀ (indicatorEReal (polyhedralSet a b))) := by
  rcases mem_stronglyConvexSmoothClass_iff.mp hf₀ with ⟨hμ, _, hsmooth, hsc⟩
  have hf_conv : ConvexOn ℝ Set.univ f₀ := strongConvexOn_zero.mp (hsc.mono hμ.le)
  let S := polyhedralSet a b
  have hS_conv := convex_polyhedralSet a b
  ext xStar
  rw [mem_fixedPointSet_iff, projGradBaseline_apply, eq_comm, eq_polyhedralProj_iff hne]
  have hmin_iff : xStar ∈ erealArgminSet (TauCeti.erealCompositeObj f₀ (indicatorEReal S)) ↔
      xStar ∈ S ∧ ∀ y ∈ S, f₀ xStar ≤ f₀ y := by
    simpa [S, polyhedralSet_def, sub_nonpos] using
      mem_erealArgminSet_composite_indicator_iff f₀ (fun i x ↦ ⟪a i, x⟫_ℝ - b i) xStar
  rw [hmin_iff]
  refine and_congr_right fun hxS ↦ ⟨fun hvi y hyS ↦ ?_, fun hmin y hyS ↦ ?_⟩
  · have h1 := hvi y hyS
    rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left] at h1
    have hnn : 0 ≤ ⟪gradient f₀ xStar, y - xStar⟫_ℝ := by nlinarith
    have hsupp := hf_conv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt xStar) y
    linarith
  · rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left]
    have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        0 ≤ ⟪gradient f₀ xStar, y - xStar⟫_ℝ + β / 2 * t * ‖y - xStar‖ ^ 2 := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have ht0 : 0 < t := ht.1
      have hz_S : (1 - t) • xStar + t • y ∈ S :=
        hS_conv hxS hyS (sub_nonneg.mpr ht.2.le) ht0.le (sub_add_cancel 1 t)
      have hz_eq : (1 - t) • xStar + t • y = xStar + t • (y - xStar) := by module
      have hlow : f₀ xStar ≤ f₀ (xStar + t • (y - xStar)) := hz_eq ▸ hmin _ hz_S
      have hub := hsmooth.apply_le_add_inner_add_div_norm_sq xStar (xStar + t • (y - xStar))
      rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le,
        mul_pow] at hub
      have hmul : 0 ≤ t * (⟪gradient f₀ xStar, y - xStar⟫_ℝ + β / 2 * t * ‖y - xStar‖ ^ 2) := by
        linarith
      exact nonneg_of_mul_nonneg_right hmul ht0
    have hcont : Continuous (fun t : ℝ ↦
        ⟪gradient f₀ xStar, y - xStar⟫_ℝ + β / 2 * t * ‖y - xStar‖ ^ 2) := by fun_prop
    have hlim := ge_of_tendsto hcont.continuousWithinAt hev
    simp only [mul_zero, zero_mul, add_zero] at hlim
    nlinarith

/-- Monotonic linear convergence `MemExp` of `projGradBaseline η a b` on
`StronglyConvexSmoothClass H β μ` (`0 < μ ≤ β`, `η ∈ (0, 1 / β]`, `η * μ < 1`) with contraction
rate `1 - η * μ`. -/
theorem projGradBaseline_memExp {M : ℕ} {η β μ : ℝ} {a : Fin M → H} {b : Fin M → ℝ}
    (hne : (polyhedralSet a b).Nonempty) (hμ : 0 < μ) (hμβ : μ ≤ β)
    (hη : η ∈ Set.Ioc 0 (1 / β)) (hημ : η * μ < 1) :
    MemExp (projGradBaseline η a b) (StronglyConvexSmoothClass H β μ) (1 - η * μ)
      (ofBaseline (projGradBaseline η a b)) := by
  have hβ : 0 < β := hμ.trans_le hμβ
  have hη0 : 0 < η := hη.1
  have hη_le_two : η ≤ 2 / (μ + β) :=
    hη.2.trans ((div_le_div_iff₀ hβ (by positivity)).mpr (by linarith))
  let S := polyhedralSet a b
  have hprop := isProper_indicatorEReal hne
  have hlsc := lowerSemicontinuous_indicatorEReal (isClosed_polyhedralSet a b)
  have hconv := convex_epigraph_indicatorEReal (convex_polyhedralSet a b)
  have hexists_fp : ∀ f₀ ∈ StronglyConvexSmoothClass H β μ,
      ∃ xStar : H, fixedPointSet (projGradBaseline η a b) f₀ = {xStar} := by
    intro f₀ hf₀
    rcases mem_stronglyConvexSmoothClass_iff.mp hf₀ with ⟨_, _, hsmooth, hsc⟩
    obtain ⟨xStar, ⟨hxStar_dom, hxStar_min⟩, hu⟩ :=
      TauCeti.existsUnique_isMinOn_compositeObj_of_strongConvexOn isClosed_univ (Set.subset_univ _)
        hprop hlsc hconv hμ hsc hsmooth.continuous.continuousOn.lowerSemicontinuousOn
    have hxStar_fp : xStar ∈ fixedPointSet (projGradBaseline η a b) f₀ := by
      rw [fixedPointSet_projGradBaseline hne hη0 hf₀]
      refine ⟨by rwa [ne_eq, TauCeti.erealCompositeObj_eq_top_iff], fun y ↦ ?_⟩
      rcases eq_or_ne (indicatorEReal S y) ⊤ with hyt | hyt
      · rw [TauCeti.erealCompositeObj_def f₀ (indicatorEReal S) y, hyt, EReal.coe_add_top]
        exact le_top
      · rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hprop.ne_bot xStar) hxStar_dom,
          TauCeti.erealCompositeObj_eq_coe_compositeObj (hprop.ne_bot y) hyt, EReal.coe_le_coe_iff]
        exact hxStar_min hyt
    refine ⟨xStar, Set.ext fun z ↦
      ⟨fun hz ↦ ?_, fun hz ↦ (Set.mem_singleton_iff.mp hz) ▸ hxStar_fp⟩⟩
    rw [fixedPointSet_projGradBaseline hne hη0 hf₀] at hz
    have hz_dom : indicatorEReal S z ≠ ⊤ := by
      have h1 := hz.1; rwa [ne_eq, TauCeti.erealCompositeObj_eq_top_iff] at h1
    refine Set.mem_singleton_iff.mpr (hu z ⟨hz_dom, fun y hy ↦ ?_⟩)
    have hle := hz.2 y
    rwa [TauCeti.erealCompositeObj_eq_coe_compositeObj (hprop.ne_bot z) hz_dom,
      TauCeti.erealCompositeObj_eq_coe_compositeObj (hprop.ne_bot y) hy,
      EReal.coe_le_coe_iff] at hle
  rw [memExp_ofBaseline_iff]
  refine ⟨⟨sub_pos.mpr hημ, by linarith [mul_pos hη0 hμ]⟩,
    fun f₀ hf₀ ↦ let ⟨xStar, hx⟩ := hexists_fp f₀ hf₀; hx ▸ Set.singleton_nonempty xStar,
    fun f₀ hf₀ x ↦ ?_⟩
  rcases hexists_fp f₀ hf₀ with ⟨xStar, hfix_sing⟩
  rcases mem_stronglyConvexSmoothClass_iff.mp hf₀ with ⟨_, _, hsmooth, hsc⟩
  have hfp_eq : polyhedralProj a b (xStar - η • gradient f₀ xStar) = xStar := by
    have hxStar : xStar ∈ fixedPointSet (projGradBaseline η a b) f₀ := by
      rw [hfix_sing]; exact Set.mem_singleton xStar
    exact hxStar
  rw [hfix_sing, Metric.infDist_singleton, Metric.infDist_singleton, dist_eq_norm, dist_eq_norm]
  calc ‖projGradBaseline η a b f₀ x - xStar‖
      = dist (polyhedralProj a b (x - η • gradient f₀ x))
          (polyhedralProj a b (xStar - η • gradient f₀ xStar)) := by
        rw [projGradBaseline_apply, hfp_eq, dist_eq_norm]
    _ ≤ (1 : NNReal) * dist (x - η • gradient f₀ x) (xStar - η • gradient f₀ xStar) :=
        (lipschitzWith_one_polyhedralProj hne).dist_le_mul _ _
    _ = ‖(x - η • gradient f₀ x) - (xStar - η • gradient f₀ xStar)‖ := by
        rw [NNReal.coe_one, one_mul, dist_eq_norm]
    _ ≤ (1 - μ * η) * ‖x - xStar‖ :=
        TauCeti.norm_gradStep_sub_le_of_strongConvexOn_of_hasLipschitzGrad hμ hβ hsc hsmooth
          hη0.le hη_le_two (by linarith) x xStar
    _ = (1 - η * μ) * ‖x - xStar‖ := by ring

/-- Specialization of `projGradBaseline_memExp` under strict condition-number separation `μ < β`,
where `η * μ < 1` holds automatically for every `η ∈ Set.Ioc 0 (1 / β)`. -/
theorem projGradBaseline_memExp_of_lt {M : ℕ} {η β μ : ℝ} {a : Fin M → H} {b : Fin M → ℝ}
    (hne : (polyhedralSet a b).Nonempty) (hμ : 0 < μ) (hμβ : μ < β)
    (hη : η ∈ Set.Ioc 0 (1 / β)) :
    MemExp (projGradBaseline η a b) (StronglyConvexSmoothClass H β μ) (1 - η * μ)
      (ofBaseline (projGradBaseline η a b)) := by
  have hβ : 0 < β := hμ.trans hμβ
  have hημ : η * μ < 1 := calc
    η * μ ≤ (1 / β) * μ := mul_le_mul_of_nonneg_right hη.2 hμ.le
    _ = μ / β := one_div_mul_eq_div β μ
    _ < 1 := (div_lt_one hβ).mpr hμβ
  exact projGradBaseline_memExp hne hμ hμβ.le hη hημ

/-- Pointwise polyhedral feasibility constraint on an augmentation `v`: at every `(t, f₀, hist)`,
`∀ i : Fin M, ⟪a i, v t f₀ hist⟫_ℝ ≤ b i - ⟪a i, projGradBaseline η a b f₀ (hist (Fin.last t))⟫_ℝ`.
-/
def IsFeasiblePolyhedralAug {M : ℕ} (η : ℝ) (a : Fin M → H) (b : Fin M → ℝ)
    (ℱ : Set (H → ℝ)) (v : Alg (H → ℝ) H) : Prop :=
  ∀ f₀ ∈ ℱ, ∀ (t : ℕ) (hist : Fin (t + 1) → H) (i : Fin M),
    ⟪a i, v t f₀ hist⟫_ℝ ≤ b i - ⟪a i, projGradBaseline η a b f₀ (hist (Fin.last t))⟫_ℝ

/-- Unfolding equation for `IsFeasiblePolyhedralAug`. -/
theorem isFeasiblePolyhedralAug_def {M : ℕ} (η : ℝ) (a : Fin M → H) (b : Fin M → ℝ)
    (ℱ : Set (H → ℝ)) (v : Alg (H → ℝ) H) :
    IsFeasiblePolyhedralAug η a b ℱ v =
      (∀ f₀ ∈ ℱ, ∀ (t : ℕ) (hist : Fin (t + 1) → H) (i : Fin M),
        ⟪a i, v t f₀ hist⟫_ℝ ≤
          b i - ⟪a i, projGradBaseline η a b f₀ (hist (Fin.last t))⟫_ℝ) := rfl

/-- Characterization of `IsFeasiblePolyhedralAug`. -/
@[simp, grind =]
theorem isFeasiblePolyhedralAug_iff {M : ℕ} {η : ℝ} {a : Fin M → H} {b : Fin M → ℝ}
    {ℱ : Set (H → ℝ)} {v : Alg (H → ℝ) H} :
    IsFeasiblePolyhedralAug η a b ℱ v ↔
      ∀ f₀ ∈ ℱ, ∀ (t : ℕ) (hist : Fin (t + 1) → H) (i : Fin M),
        ⟪a i, v t f₀ hist⟫_ℝ ≤
          b i - ⟪a i, projGradBaseline η a b f₀ (hist (Fin.last t))⟫_ℝ := Iff.rfl

/-- Under `IsFeasiblePolyhedralAug η a b ℱ v`, every post-initial iterate `iterates ... (t + 1)` is
feasible (`∈ polyhedralSet a b`) from any initial point `ξ₀ : H`, and if `ξ₀ ∈ polyhedralSet a b`
then `iterates ... t ∈ polyhedralSet a b` for all `t : ℕ`. -/
theorem iterates_augmentedAlg_mem_polyhedralSet {M : ℕ} {η : ℝ} {a : Fin M → H} {b : Fin M → ℝ}
    {ℱ : Set (H → ℝ)} {v : Alg (H → ℝ) H}
    (hfeas : IsFeasiblePolyhedralAug η a b ℱ v) {f₀ : H → ℝ} (hf₀ : f₀ ∈ ℱ)
    {ξ₀ : H} (hξ₀ : ξ₀ ∈ polyhedralSet a b) :
    ∀ t : ℕ, iterates (augmentedAlg (projGradBaseline η a b) v) f₀ ξ₀ t ∈ polyhedralSet a b
  | 0 => hξ₀
  | t + 1 => by
    rw [iterates_augmentedAlg_succ, mem_polyhedralSet_iff]
    intro i
    rw [inner_add_right]
    have hstep := hfeas f₀ hf₀ t
      (iterateHistory (augmentedAlg (projGradBaseline η a b) v) f₀ ξ₀ t) i
    rw [iterateHistory_apply, Fin.val_last] at hstep
    linarith

/-- If a target algorithm `σ` maps histories to `polyhedralSet a b` along every trajectory, then
`matchingAug (projGradBaseline η a b) σ` satisfies the polyhedral augmentation constraint along
every trajectory. -/
theorem matchingAug_polyhedral_constraint_of_mem {M : ℕ} (η : ℝ) (a : Fin M → H) (b : Fin M → ℝ)
    (σ : Alg (H → ℝ) H) (f₀ : H → ℝ) (χ₀ : H)
    (hσ_feas : ∀ t : ℕ, iterates σ f₀ χ₀ (t + 1) ∈ polyhedralSet a b) (t : ℕ) (i : Fin M) :
    let π := projGradBaseline η a b
    let v := matchingAug π σ
    ⟪a i, v t f₀ (iterateHistory (augmentedAlg π v) f₀ χ₀ t)⟫_ℝ ≤
      b i - ⟪a i, π f₀ (iterates (augmentedAlg π v) f₀ χ₀ t)⟫_ℝ := by
  intro π v
  have hchi := (mem_polyhedralSet_iff.mp (hσ_feas t)) i
  dsimp only [v]
  rw [augmentedAlg_matchingAug, matchingAug_apply, iterateHistory_apply, Fin.val_last,
    ← iterates_succ σ f₀ χ₀ t, inner_add_right, inner_neg_right]
  linarith

/-- **Complete characterization of feasible linearly convergent projected gradient augmentations**
(Corollary 4): for `0 < μ ≤ β`, `η ∈ (0, 1 / β]` with `η * μ < 1`, and nonempty
`polyhedralSet a b`, at rate `γ = 1 - η * μ`:
1. (**Completeness & Feasibility**): Every regular feasible target algorithm `σ` in
   `MemPExp (projGradBaseline η a b) (StronglyConvexSmoothClass H β μ) m γ σ` is reproduced
   identically by `matchingAug`, whose realized trajectory lies in `ExpDecaySeq H m γ` and satisfies
   the polyhedral augmentation inequality at every step.
2. (**Feasible Trajectory-Decay Sufficiency**): Every augmentation `v` satisfying
   `IsFeasiblePolyhedralAug` keeps all iterates in `polyhedralSet a b` (from `ξ₀ ∈ polyhedralSet
   a b`) and maps `ExpDecaySeq H m γ` augmentations to `ExpDecaySeq ℝ (m + 1) γ` fixed-point
   distances.
3. (**Feasible Uniform `MemPExpHat` Sufficiency**): When additionally scaled by initial fixed-point
   distance, `augmentedAlg (projGradBaseline η a b) v` lies uniformly in `MemPExpHat`. -/
theorem corollary4_polyhedral_constrained {M : ℕ} {η β μ : ℝ} {a : Fin M → H} {b : Fin M → ℝ}
    (hne : (polyhedralSet a b).Nonempty) (hμ : 0 < μ) (hμβ : μ ≤ β)
    (hη : η ∈ Set.Ioc 0 (1 / β)) (hημ : η * μ < 1) :
    let γ : ℝ := 1 - η * μ
    let π := projGradBaseline η a b
    let ℱ := StronglyConvexSmoothClass H β μ
    (∀ (m : ℕ) (σ : Alg (H → ℝ) H), MemPExp π ℱ m γ σ → IsRegularAlg m γ ℱ σ →
      (∀ f₀ ∈ ℱ, ∀ χ₀ ∈ polyhedralSet a b, ∀ t : ℕ,
        iterates σ f₀ χ₀ (t + 1) ∈ polyhedralSet a b) →
      (∀ (f₀ : H → ℝ) (ξ₀ : H),
        iterates (augmentedAlg π (matchingAug π σ)) f₀ ξ₀ = iterates σ f₀ ξ₀) ∧
      (∀ f₀ ∈ ℱ, ∀ χ₀ : H,
        (fun t ↦ matchingAug π σ t f₀
          (iterateHistory (augmentedAlg π (matchingAug π σ)) f₀ χ₀ t)) ∈ ExpDecaySeq H m γ) ∧
      (∀ f₀ ∈ ℱ, ∀ χ₀ ∈ polyhedralSet a b, ∀ (t : ℕ) (i : Fin M),
        ⟪a i, matchingAug π σ t f₀
          (iterateHistory (augmentedAlg π (matchingAug π σ)) f₀ χ₀ t)⟫_ℝ ≤
          b i - ⟪a i, π f₀ (iterates (augmentedAlg π (matchingAug π σ)) f₀ χ₀ t)⟫_ℝ)) ∧
    (∀ (m : ℕ) (v : Alg (H → ℝ) H), IsFeasiblePolyhedralAug η a b ℱ v →
      (∀ f₀ ∈ ℱ, ∀ ξ₀ ∈ polyhedralSet a b, ∀ t : ℕ,
        iterates (augmentedAlg π v) f₀ ξ₀ t ∈ polyhedralSet a b) ∧
      (∀ f₀ ∈ ℱ, ∀ ξ₀ : H,
        (fun t ↦ v t f₀ (iterateHistory (augmentedAlg π v) f₀ ξ₀ t)) ∈ ExpDecaySeq H m γ →
        (fun t ↦ Metric.infDist (iterates (augmentedAlg π v) f₀ ξ₀ t) (fixedPointSet π f₀)) ∈
          ExpDecaySeq ℝ (m + 1) γ)) ∧
    (∀ (m : ℕ) (pv : Polynomial ℝ) (v : Alg (H → ℝ) H), pv ∈ PolyClass m →
      IsFeasiblePolyhedralAug η a b ℱ v →
      (∀ f₀ ∈ ℱ, ∀ (t : ℕ) (hist : Fin (t + 1) → H),
        ‖v t f₀ hist‖ ≤ pv.eval (t : ℝ) * γ ^ t * Metric.infDist (hist 0) (fixedPointSet π f₀)) →
      MemPExpHat π ℱ γ (augmentedAlg π v)) := by
  intro γ π ℱ
  have hExp := projGradBaseline_memExp hne hμ hμβ hη hημ
  have hLip : ∀ f₀ ∈ ℱ, ∃ K : NNReal, LipschitzWith K (π f₀) := fun f₀ hf₀ ↦
    ⟨_, lipschitzWith_projGradBaseline hne hη.1.le
      (mem_stronglyConvexSmoothClass_iff.mp hf₀).2.2.1⟩
  rcases necessity_completeness hExp hLip with ⟨hnec, htraj, hhat⟩
  refine ⟨fun m σ hσ hReg hfeas ↦ ?_, fun m v hv_feas ↦ ?_,
    fun m pv v hpv _ hscale ↦ hhat m pv v hpv hscale⟩
  · rcases hnec m σ hσ hReg with ⟨heq, hdec⟩
    exact ⟨heq, hdec, fun f₀ hf₀ χ₀ hχ₀ t i ↦
      matchingAug_polyhedral_constraint_of_mem η a b σ f₀ χ₀ (hfeas f₀ hf₀ χ₀ hχ₀) t i⟩
  · exact ⟨fun f₀ hf₀ ξ₀ hξ₀ t ↦ iterates_augmentedAlg_mem_polyhedralSet hv_feas hf₀ hξ₀ t,
      fun f₀ hf₀ ξ₀ hv ↦ htraj m v f₀ hf₀ ξ₀ hv⟩

end PolyhedralConstrained

end Papers.arxiv_2508_00775
