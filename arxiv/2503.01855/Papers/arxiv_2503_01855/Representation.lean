module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Wheeler, "Function-coherent
   gambles", arXiv:2503.01855 (v2), https://arxiv.org/abs/2503.01855. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import PaperLib.Analysis.LocallyConvex.ConeHalfSpace
public import PaperLib.Probability.Decision.RiskMeasure
public import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.LocallyConvex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Papers.arxiv_2503_01855.Defs

/-!
# Representation Theorem and Risk-Measure Properties for Function-Coherent Gambles

This module formalizes Sections 4 and 5 of Gregory Wheeler, *"Function-coherent gambles"*
(`arXiv:2503.01855v2`), establishing Hahn–Banach separation and half-space representation results
under regularity conditions (R1)–(R2), closure under sequential limits, risk-functional concavity
and Föllmer–Schied convexity under negation, preference-belief decomposition, ordering invariance
up to positive scaling, and the two-dimensional logarithmic risk example.

## Main declarations

- `Papers.arxiv_2503_01855.RegularityConditions`: conditions (R1) `IsClosed (transformedSet u D)`
  and (R2) `(interior (transformedSet u D)).Nonempty`.
- `Papers.arxiv_2503_01855.exists_separating_functional_of_notMem` and
  `Papers.arxiv_2503_01855.mem_iff_forall_supporting_functional`: Hahn–Banach separation and
  half-space intersection representation of `D` in a locally convex real topological vector space.
- `Papers.arxiv_2503_01855.exists_unique_pos_smul_functional_of_halfSpace` and
  `Papers.arxiv_2503_01855.exists_unique_pos_smul_functional_real`: single-functional
  representation `f ∈ D ↔ 0 ≤ l (u f)`, unique up to strictly positive scaling `c > 0` whenever
  `D` is non-universal (`∃ f₀, f₀ ∉ D`), for half-space and scalar-valued utility transformations.
- `Papers.arxiv_2503_01855.not_exists_single_functional_repr_prod_real`: counterexample on
  `X = V = ℝ × ℝ` with `u = id` and `D = [0, ∞) × [0, ∞)` showing why a general multi-dimensional
  locally convex utility space `V` requires a family of functionals unless `U(D)` is a half-space.
- `Papers.arxiv_2503_01855.isClosed_acceptanceSet` and
  `Papers.arxiv_2503_01855.mem_acceptanceSet_of_tendsto`: Closure Under Limits (Theorem 4.2,
  Section 4).
- `riskFunctional`: the risk functional `ρ(f) = l(u(f))`, its monotonicity, concavity, bridge to
  `ProbabilityTheory.IsConvexRiskMeasure`, preference-belief decomposition, ordering invariance,
  and `Papers.arxiv_2503_01855.logRiskFunctional2D` (Example 5.1, Section 5).

## Source correspondence

Corresponds to `wheeler28.tex` (`arXiv:2503.01855v2`), Sections 4–5:

- Regularity conditions (R1)–(R2) (`wheeler28.tex:185-188`): `RegularityConditions`.
- Theorem 4.1 (Representation, `wheeler28.tex:193-197`): `exists_separating_functional_of_notMem`,
  `mem_iff_forall_supporting_functional`, `exists_unique_pos_smul_functional_of_halfSpace`,
  `exists_unique_pos_smul_functional_real`, `not_exists_single_functional_repr_prod_real`.
- Theorem 4.2 (Closure Under Limits, `wheeler28.tex:202-204`): `isClosed_acceptanceSet`,
  `mem_acceptanceSet_of_tendsto`.
- Section 5 (`wheeler28.tex:211-241`): `riskFunctional`, `riskFunctional_mono`,
  `riskFunctional_concaveOn`, `isConvexRiskMeasure_neg_riskFunctional`,
  `exists_ordering_divergence_same_functional`, `riskFunctional_eq_comp`,
  `exists_pos_smul_of_riskFunctional_nonneg_iff`, `riskFunctional_order_invariant_of_pos_smul`.
- Example 5.1 (`wheeler28.tex:243-252`): `logRiskFunctional2D`, `concaveOn_logRiskFunctional2D`,
  `logRiskFunctional2D_order_invariant`.

## Formalization Notes

In Section 4 (`wheeler28.tex:182-197`), Theorem 4.1 is stated for an arbitrary locally convex
Hausdorff topological vector space `V` with a single continuous linear functional `l : V → ℝ`
satisfying `f ∈ D ↔ l(u(f)) ≥ 0`. On `X = V = ℝ × ℝ` with `u = id` and `D = [0, ∞) × [0, ∞)`,
every standing hypothesis (F1)–(F3), (F3a)–(F3b), and (R1)–(R2) holds, yet no single linear
functional represents the quadrant (`not_exists_single_functional_repr_prod_real`). The
representation holds via a separating family of continuous linear functionals in general locally
convex spaces (`mem_iff_forall_supporting_functional`), and via a single functional unique up to
positive scaling in the scalar utility setting `V = ℝ` (`exists_unique_pos_smul_functional_real`) or
whenever `U(D)` is a closed half-space (`exists_unique_pos_smul_functional_of_halfSpace`).
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2503_01855

section RepresentationTheorem

variable {X V : Type*}

/-- Regularity conditions (R1)–(R2) on the `u`-transformed acceptance set `U(D) = u '' D`:
(R1) `U(D)` is closed in `V`, and (R2) `U(D)` has nonempty topological interior in `V`. -/
@[nolint defsWithUnderscore]
def RegularityConditions [TopologicalSpace V] (u : X → V) (D : Set X) : Prop :=
  IsClosed (transformedSet u D) ∧ (interior (transformedSet u D)).Nonempty

/-- Definitional equality for `RegularityConditions`. -/
lemma regularityConditions_def [TopologicalSpace V] (u : X → V) (D : Set X) :
    RegularityConditions u D =
      (IsClosed (transformedSet u D) ∧ (interior (transformedSet u D)).Nonempty) := by rfl

/-- Hahn–Banach separation for function-coherent gambles in a locally convex real topological
vector space: if `D` is nonempty and function-coherent, `u` is admissible, and `U(D)` is closed
(R1), then every unacceptable gamble `f₀ ∉ D` is strictly separated from `D` by a continuous
linear functional `l : V →L[ℝ] ℝ` that is nonnegative on `u '' D`. -/
theorem exists_separating_functional_of_notMem [PartialOrder X] [Zero X] [TopologicalSpace X]
    [AddCommGroup V] [Module ℝ V] [Preorder V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]
    {u : X → V} {D : Set X} (hD : IsFunctionCoherent u D) (hadm : AdmissibleUtility u D)
    (hD_ne : D.Nonempty) (hR1 : IsClosed (transformedSet u D)) {f₀ : X} (hf₀ : f₀ ∉ D) :
    ∃ l : V →L[ℝ] ℝ, (∀ f ∈ D, 0 ≤ l (u f)) ∧ l (u f₀) < 0 := by
  let C : ConvexCone ℝ V := hD.transformedConvexCone hadm.conic_closed_on
  have hC_closed : IsClosed (C : Set V) := by
    rw [hD.coe_transformedConvexCone]
    exact hR1
  have hC_ne : (C : Set V).Nonempty := by
    rw [hD.coe_transformedConvexCone, transformedSet_def]
    exact hD_ne.image u
  have hnot_mem : u f₀ ∉ (C : Set V) := by
    intro hmem
    rw [SetLike.mem_coe, hD.mem_transformedConvexCone_iff, mem_transformedSet_iff] at hmem
    obtain ⟨f, hfD, hfeq⟩ := hmem
    exact hf₀ (hadm.injective hfeq ▸ hfD)
  obtain ⟨l, hl_nonneg, hl_neg⟩ :=
    C.exists_continuousLinearMap_sep_notMem hC_closed hC_ne hnot_mem
  refine ⟨l, fun f hfD ↦ hl_nonneg (u f) ?_, hl_neg⟩
  rw [hD.mem_transformedConvexCone_iff, mem_transformedSet_iff]
  exact ⟨f, hfD, rfl⟩

/-- Multi-functional half-space representation in a locally convex real topological vector space:
under function-coherence, admissibility, nonemptiness, and (R1), a gamble `f` belongs to `D` if
and only if `0 ≤ l (u f)` for every continuous linear functional `l : V →L[ℝ] ℝ` that is
nonnegative on `u '' D`. -/
theorem mem_iff_forall_supporting_functional [PartialOrder X] [Zero X] [TopologicalSpace X]
    [AddCommGroup V] [Module ℝ V] [Preorder V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]
    {u : X → V} {D : Set X} (hD : IsFunctionCoherent u D) (hadm : AdmissibleUtility u D)
    (hD_ne : D.Nonempty) (hR1 : IsClosed (transformedSet u D)) (f : X) :
    f ∈ D ↔ ∀ l : V →L[ℝ] ℝ, (∀ g ∈ D, 0 ≤ l (u g)) → 0 ≤ l (u f) := by
  refine ⟨fun hf l hl ↦ hl f hf, fun hall ↦ ?_⟩
  by_contra hf
  obtain ⟨l, hl_nonneg, hl_neg⟩ :=
    exists_separating_functional_of_notMem hD hadm hD_ne hR1 hf
  exact not_le_of_gt hl_neg (hall l hl_nonneg)

/-- Single-functional half-space representation (Theorem 4.1, half-space case,
`wheeler28.tex:193-197`): when `U(D)` is a closed homogeneous half-space `{y : V | 0 ≤ l₀ y}`
(`l₀ ≠ 0`) and `u` is injective, `f ∈ D` holds if and only if `0 ≤ l₀ (u f)`, and whenever `D` is
non-universal (`∃ f₀, f₀ ∉ D`), any continuous linear functional `l'` representing `D` in the same
way satisfies `l' = c • l₀` for a unique `c > 0`. -/
theorem exists_unique_pos_smul_functional_of_halfSpace [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] {u : X → V} {D : Set X} (hu_inj : Function.Injective u)
    {l₀ : V →L[ℝ] ℝ} (hl₀ : l₀ ≠ 0) (hhalf : transformedSet u D = {y : V | 0 ≤ l₀ y}) :
    ∃ l : V →L[ℝ] ℝ,
      l ≠ 0 ∧
      (∀ f : X, f ∈ D ↔ 0 ≤ l (u f)) ∧
      ((∃ f₀ : X, f₀ ∉ D) → ∀ l' : V →L[ℝ] ℝ,
        (∀ f : X, f ∈ D ↔ 0 ≤ l' (u f)) → ∃ c : ℝ, 0 < c ∧ l' = c • l) := by
  refine ⟨l₀, hl₀, fun f ↦ ?_, fun ⟨f₀, hf₀⟩ l' hl' ↦ ?_⟩
  · constructor
    · intro hf
      have hy : u f ∈ transformedSet u D := mem_transformedSet_iff.mpr ⟨f, hf, rfl⟩
      rw [hhalf] at hy
      exact hy
    · intro hnonneg
      have hy : u f ∈ transformedSet u D := by
        rw [hhalf]
        exact hnonneg
      obtain ⟨g, hgD, hgeq⟩ := mem_transformedSet_iff.mp hy
      exact hu_inj hgeq ▸ hgD
  · obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, l₀ v₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hl₀ (ContinuousLinearMap.ext h)
    let v₁ : V := (l₀ v₀)⁻¹ • v₀
    have hv₁ : l₀ v₁ = 1 := by
      simp [v₁, inv_mul_cancel₀ hv₀]
    have hker : ∀ z : V, l₀ z = 0 → l' z = 0 := by
      intro z hz
      have hpos_z : 0 ≤ l' z := by
        have hz_mem : z ∈ transformedSet u D := by rw [hhalf]; exact hz.ge
        obtain ⟨f₁, hf₁D, hf₁eq⟩ := mem_transformedSet_iff.mp hz_mem
        rw [← hf₁eq]
        exact (hl' f₁).mp hf₁D
      have hneg_z : 0 ≤ l' (-z) := by
        have hnz_mem : -z ∈ transformedSet u D := by
          rw [hhalf]
          change 0 ≤ l₀ (-z)
          simp [hz]
        obtain ⟨f₂, hf₂D, hf₂eq⟩ := mem_transformedSet_iff.mp hnz_mem
        rw [← hf₂eq]
        exact (hl' f₂).mp hf₂D
      rw [map_neg] at hneg_z
      linarith
    let c : ℝ := l' v₁
    have hl'_eq : l' = c • l₀ := by
      ext y
      have hsub : l₀ (y - l₀ y • v₁) = 0 := by
        simp [hv₁]
      have h0 : l' (y - l₀ y • v₁) = 0 := hker _ hsub
      simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h0
      simp only [smul_apply, smul_eq_mul, c]
      linarith
    have hl₀_neg : l₀ (u f₀) < 0 := by
      by_contra hge
      push Not at hge
      have hy : u f₀ ∈ transformedSet u D := by rw [hhalf]; exact hge
      obtain ⟨g, hgD, hgeq⟩ := mem_transformedSet_iff.mp hy
      exact hf₀ (hu_inj hgeq ▸ hgD)
    have hl'_neg : l' (u f₀) < 0 := by
      by_contra hge
      push Not at hge
      exact hf₀ ((hl' f₀).mpr hge)
    have hmul_neg : c * l₀ (u f₀) < 0 := by
      simpa [hl'_eq, smul_eq_mul] using hl'_neg
    have hc : 0 < c := by nlinarith
    exact ⟨c, hc, hl'_eq⟩

/-- Scalar-utility representation theorem (Theorem 4.1, `V = ℝ`, `wheeler28.tex:193-197`):
for any scalar-valued utility `u : X → ℝ`, the canonical functional
`l = ContinuousLinearMap.id ℝ ℝ` satisfies `f ∈ acceptanceSet u ↔ 0 ≤ l (u f)`, and whenever
`u` attains at least one negative value (`∃ f₀, u f₀ < 0`), any continuous linear functional `l'`
representing `acceptanceSet u` differs from `l` by a strictly positive scalar factor `c > 0`. -/
theorem exists_unique_pos_smul_functional_real {u : X → ℝ} :
    ∃ l : ℝ →L[ℝ] ℝ,
      l ≠ 0 ∧
      (∀ f : X, f ∈ acceptanceSet u ↔ 0 ≤ l (u f)) ∧
      ((∃ f₀ : X, u f₀ < 0) → ∀ l' : ℝ →L[ℝ] ℝ,
        (∀ f : X, f ∈ acceptanceSet u ↔ 0 ≤ l' (u f)) → ∃ c : ℝ, 0 < c ∧ l' = c • l) := by
  refine ⟨ContinuousLinearMap.id ℝ ℝ, ?_, fun f ↦ by simp, fun ⟨f₀, hf₀⟩ l' hl' ↦ ?_⟩
  · intro h0
    have h1 : (ContinuousLinearMap.id ℝ ℝ) (1 : ℝ) = (0 : ℝ →L[ℝ] ℝ) (1 : ℝ) := by rw [h0]
    simp at h1
  · let c : ℝ := l' 1
    have hl'_eq : l' = c • ContinuousLinearMap.id ℝ ℝ := by
      ext
      simp [c, smul_eq_mul]
    have hf₀_not : f₀ ∉ acceptanceSet u := by
      rw [mem_acceptanceSet_iff]
      exact not_le_of_gt hf₀
    have hl'_neg : l' (u f₀) < 0 := by
      by_contra hge
      push Not at hge
      exact hf₀_not ((hl' f₀).mpr hge)
    have hmul_neg : c * u f₀ < 0 := by
      simpa [hl'_eq, smul_eq_mul] using hl'_neg
    have hc : 0 < c := by nlinarith
    exact ⟨c, hc, hl'_eq⟩

/-- Counterexample to single-functional representation for multi-dimensional `V`: on `X = ℝ × ℝ`
and `V = ℝ × ℝ` with identity utility `u = id` and
`D = [0, ∞) × [0, ∞)`, all hypotheses (F1)–(F3), (F3a)–(F3b), and (R1)–(R2) hold, yet there exists
no single continuous linear functional `l : (ℝ × ℝ) →L[ℝ] ℝ` satisfying `f ∈ D ↔ 0 ≤ l (u f)`. -/
theorem not_exists_single_functional_repr_prod_real :
    IsFunctionCoherent (id : ℝ × ℝ → ℝ × ℝ) (ConvexCone.positive ℝ (ℝ × ℝ) : Set (ℝ × ℝ)) ∧
    AdmissibleUtility (id : ℝ × ℝ → ℝ × ℝ) (ConvexCone.positive ℝ (ℝ × ℝ) : Set (ℝ × ℝ)) ∧
    RegularityConditions (id : ℝ × ℝ → ℝ × ℝ) (ConvexCone.positive ℝ (ℝ × ℝ) : Set (ℝ × ℝ)) ∧
    ¬ ∃ l : (ℝ × ℝ) →L[ℝ] ℝ,
      ∀ f : ℝ × ℝ, f ∈ (ConvexCone.positive ℝ (ℝ × ℝ) : Set (ℝ × ℝ)) ↔ 0 ≤ l (id f) := by
  have hD_eq : (ConvexCone.positive ℝ (ℝ × ℝ) : Set (ℝ × ℝ)) =
      acceptanceSet (id : ℝ × ℝ → ℝ × ℝ) := by
    ext p
    rw [mem_acceptanceSet_iff]
    rfl
  have hfc : IsFunctionCoherent (id : ℝ × ℝ → ℝ × ℝ)
      (ConvexCone.positive ℝ (ℝ × ℝ) : Set (ℝ × ℝ)) := by
    rw [hD_eq]
    exact isFunctionCoherent_acceptanceSet strictMono_id rfl
  have hadm : AdmissibleUtility (id : ℝ × ℝ → ℝ × ℝ)
      (ConvexCone.positive ℝ (ℝ × ℝ) : Set (ℝ × ℝ)) :=
    ⟨strictMono_id, continuous_id, rfl, Function.injective_id,
      fun f _ g _ a b _ _ ↦ ⟨a • f + b • g, rfl⟩⟩
  have himg : transformedSet (id : ℝ × ℝ → ℝ × ℝ)
      (ConvexCone.positive ℝ (ℝ × ℝ) : Set (ℝ × ℝ)) =
      (ConvexCone.positive ℝ (ℝ × ℝ) : Set (ℝ × ℝ)) := by
    rw [transformedSet_def, image_id]
  have hreg : RegularityConditions (id : ℝ × ℝ → ℝ × ℝ)
      (ConvexCone.positive ℝ (ℝ × ℝ) : Set (ℝ × ℝ)) := by
    rw [regularityConditions_def, himg]
    refine ⟨isClosed_Ici, ⟨(1, 1), ?_⟩⟩
    have hsub : Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ⊆ (ConvexCone.positive ℝ (ℝ × ℝ) : Set (ℝ × ℝ)) := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      exact ⟨hx.le, hy.le⟩
    have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := isOpen_Ioi.prod isOpen_Ioi
    refine interior_mono hsub ?_
    rw [hopen.interior_eq]
    exact ⟨zero_lt_one, zero_lt_one⟩
  exact ⟨hfc, hadm, hreg, ConvexCone.not_eq_nonneg_halfSpace_positive_prod_real⟩

/-- Theorem 4.2 (Closure Under Limits, `wheeler28.tex:202-204`): when `u : X → ℝ` is continuous on
a topological space `X`, the acceptance set `acceptanceSet u = {f | 0 ≤ u f}` is closed. -/
theorem isClosed_acceptanceSet [TopologicalSpace X] {u : X → ℝ} (hu : Continuous u) :
    IsClosed (acceptanceSet u) := by
  rw [acceptanceSet_def]
  exact isClosed_Ici.preimage hu

/-- Theorem 4.2 (Closure Under Limits, sequential form, `wheeler28.tex:202-204`): if `u : X → ℝ`
is continuous and a sequence `f : ℕ → X` in `acceptanceSet u` converges to `f₀`, then
`f₀ ∈ acceptanceSet u`. -/
theorem mem_acceptanceSet_of_tendsto [TopologicalSpace X] {u : X → ℝ} (hu : Continuous u)
    {f : ℕ → X} (hf : ∀ n : ℕ, f n ∈ acceptanceSet u) {f₀ : X}
    (hlim : Tendsto f atTop (𝓝 f₀)) : f₀ ∈ acceptanceSet u :=
  (isClosed_acceptanceSet hu).mem_of_tendsto hlim (Eventually.of_forall hf)

end RepresentationTheorem

section RiskMeasures

variable {X V : Type*}

/-- Risk functional `ρ(f) = l(u(f))` induced by utility `u : X → V` and continuous linear
aggregator `l : V →L[ℝ] ℝ`. -/
@[nolint defsWithUnderscore]
def riskFunctional [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (l : V →L[ℝ] ℝ) (u : X → V) (f : X) : ℝ :=
  l (u f)

/-- Definitional equality for `riskFunctional`. -/
lemma riskFunctional_def [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (l : V →L[ℝ] ℝ) (u : X → V) :
    riskFunctional l u = fun f ↦ l (u f) := by rfl

/-- Pointwise evaluation of `riskFunctional`. -/
@[simp, grind =] lemma riskFunctional_apply [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (l : V →L[ℝ] ℝ) (u : X → V) (f : X) :
    riskFunctional l u f = l (u f) := by rfl

/-- Preference-belief decomposition: `riskFunctional l u = l ∘ u`. -/
theorem riskFunctional_eq_comp [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (l : V →L[ℝ] ℝ) (u : X → V) :
    riskFunctional l u = l ∘ u := by rfl

/-- Monotonicity of `riskFunctional l u` when `u : X → ℝ` is monotone and `l` is nonnegative on
`[0, ∞)` (`0 ≤ l 1`). -/
theorem riskFunctional_mono [Preorder X] {l : ℝ →L[ℝ] ℝ} (hl : 0 ≤ l 1)
    {u : X → ℝ} (hu : Monotone u) :
    Monotone (riskFunctional l u) := by
  intro f g hfg
  have hl_eval : ∀ r : ℝ, l r = r * l 1 := fun r ↦ by
    simpa [smul_eq_mul] using map_smul l r (1 : ℝ)
  dsimp only [riskFunctional]
  rw [hl_eval (u f), hl_eval (u g)]
  exact mul_le_mul_of_nonneg_right (hu hfg) hl

/-- Concavity of `riskFunctional l u` when `u : X → ℝ` is concave on a convex set `s` and
`0 ≤ l 1`, reflecting risk aversion in utility curvature. -/
theorem riskFunctional_concaveOn [AddCommMonoid X] [Module ℝ X] {s : Set X}
    {l : ℝ →L[ℝ] ℝ} (hl : 0 ≤ l 1) {u : X → ℝ} (hu : ConcaveOn ℝ s u) :
    ConcaveOn ℝ s (riskFunctional l u) := by
  have hl_eval : ∀ r : ℝ, l r = r * l 1 := fun r ↦ by
    simpa [smul_eq_mul] using map_smul l r (1 : ℝ)
  refine ⟨hu.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h := hu.2 hx hy ha hb hab
  have hmul : (a * u x + b * u y) * l 1 ≤ u (a • x + b • y) * l 1 :=
    mul_le_mul_of_nonneg_right h hl
  dsimp only [riskFunctional]
  rw [hl_eval (u x), hl_eval (u y), hl_eval (u (a • x + b • y))]
  simp only [smul_eq_mul] at hmul ⊢
  linarith

/-- Connection to Föllmer–Schied convex risk measures (`ProbabilityTheory.IsConvexRiskMeasure`):
when `u : X → ℝ` is monotone, concave on `Set.univ`, and cash-translation equivariant relative to
`e : X`, and `l : ℝ →L[ℝ] ℝ` is normalized (`l 1 = 1`), the loss-convention functional
`L ↦ -riskFunctional l u (-L)` is a convex risk measure. -/
theorem isConvexRiskMeasure_neg_riskFunctional [AddCommGroup X] [Module ℝ X] [PartialOrder X]
    [IsOrderedAddMonoid X] {e : X} {l : ℝ →L[ℝ] ℝ} (hl : l 1 = 1) {u : X → ℝ}
    (hu_mono : Monotone u) (hu_conc : ConcaveOn ℝ Set.univ u)
    (hu_cash : ∀ (f : X) (c : ℝ), u (f + c • e) = u f + c) :
    ProbabilityTheory.IsConvexRiskMeasure e (fun L ↦ -riskFunctional l u (-L)) := by
  rw [ProbabilityTheory.isConvexRiskMeasure_iff, ProbabilityTheory.isMonetaryRiskMeasure_iff]
  refine ⟨⟨fun L₁ L₂ hL ↦ neg_le_neg (riskFunctional_mono (by linarith) hu_mono (neg_le_neg hL)),
    ?_⟩, ?_⟩
  · intro L c
    have hneg : -(L + c • e) = -L + (-c) • e := by
      rw [neg_add, neg_smul]
    simp only [riskFunctional, hneg, hu_cash, map_add, map_neg]
    have hl_eval : l c = c := by
      have := map_smul l c (1 : ℝ)
      simpa [smul_eq_mul, hl] using this
    rw [hl_eval]
    ring
  · refine ⟨convex_univ, fun L₁ hx L₂ hy a b ha hb hab ↦ ?_⟩
    have hneg : -(a • L₁ + b • L₂) = a • (-L₁) + b • (-L₂) := by
      rw [neg_add, smul_neg, smul_neg]
    have h := (riskFunctional_concaveOn (by linarith) hu_conc).2 (mem_univ (-L₁))
      (mem_univ (-L₂)) ha hb hab
    simp only [hneg, smul_eq_mul] at h ⊢
    linarith

/-- Ordering divergence under distinct concave utilities: two componentwise concave utilities
`u₁, u₂ : ℝ × ℝ → ℝ × ℝ` evaluated with the same positive linear functional `l` can induce
opposite preference orderings over two-state positive gambles `f, g ∈ (0, ∞) × (0, ∞)`. -/
theorem exists_ordering_divergence_same_functional :
    ∃ (l : (ℝ × ℝ) →L[ℝ] ℝ) (u₁ u₂ : ℝ × ℝ → ℝ × ℝ) (f g : ℝ × ℝ),
      f ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ∧
      g ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ∧
      (∀ x ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), ∀ y ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
        ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        a • u₁ x + b • u₁ y ≤ u₁ (a • x + b • y)) ∧
      (∀ x ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), ∀ y ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
        ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        a • u₂ x + b • u₂ y ≤ u₂ (a • x + b • y)) ∧
      riskFunctional l u₁ g < riskFunctional l u₁ f ∧
      riskFunctional l u₂ f < riskFunctional l u₂ g := by
  let l : (ℝ × ℝ) →L[ℝ] ℝ :=
    (1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ
  let u₁ : ℝ × ℝ → ℝ × ℝ :=
    fun p ↦ (baselineDiscountedUtility p.1 0, baselineDiscountedUtility p.2 0)
  let u₂ : ℝ × ℝ → ℝ × ℝ :=
    fun p ↦ (baselineDiscountedUtility p.1 (1 / 2), baselineDiscountedUtility p.2 (1 / 2))
  refine ⟨l, u₁, u₂, (1, 9), (9 / 2, 9 / 2),
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    have hc1 := (concaveOn_baselineDiscountedUtility le_rfl zero_lt_one).2 hx.1 hy.1 ha hb hab
    have hc2 := (concaveOn_baselineDiscountedUtility le_rfl zero_lt_one).2 hx.2 hy.2 ha hb hab
    exact ⟨hc1, hc2⟩
  · intro x hx y hy a b ha hb hab
    have hc1 := (concaveOn_baselineDiscountedUtility (α := 1 / 2) (by norm_num) (by norm_num)).2
      hx.1 hy.1 ha hb hab
    have hc2 := (concaveOn_baselineDiscountedUtility (α := 1 / 2) (by norm_num) (by norm_num)).2
      hx.2 hy.2 ha hb hab
    exact ⟨hc1, hc2⟩
  · simp only [riskFunctional, l, u₁, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', baselineDiscountedUtility_zero_param, smul_eq_mul]
    norm_num
  · simp only [riskFunctional, l, u₂, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', baselineDiscountedUtility_def, smul_eq_mul]
    have h1 : (1 : ℝ) ^ (1 - (1 / 2 : ℝ)) = 1 := Real.one_rpow _
    have h9 : (9 : ℝ) ^ (1 - (1 / 2 : ℝ)) = 3 := by
      have : (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [this, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hhalf : (9 / 2 : ℝ) ^ (1 - (1 / 2 : ℝ)) = Real.sqrt (9 / 2) := by
      have : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
      rw [this, ← Real.sqrt_eq_rpow]
    have hsqrt : (2 : ℝ) < Real.sqrt (9 / 2) := by
      have hsq : (2 : ℝ) ^ 2 < (Real.sqrt (9 / 2)) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [Real.sqrt_nonneg (9 / 2)]
    rw [h1, h9, hhalf]
    norm_num at *
    linarith

/-- Ordering Invariance (uniqueness of belief functional up to positive scaling, Section 5): if `u`
is surjective onto `V` and `l₁, l₂ : V →L[ℝ] ℝ` (`l₁ ≠ 0`) agree on nonnegativity of `ρ_i(f)`,
then `l₂ = c • l₁` for some `c > 0`. -/
theorem exists_pos_smul_of_riskFunctional_nonneg_iff [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] {u : X → V} (hu_surj : Function.Surjective u)
    {l₁ l₂ : V →L[ℝ] ℝ} (hl₁ : l₁ ≠ 0)
    (hiff : ∀ f : X, 0 ≤ riskFunctional l₁ u f ↔ 0 ≤ riskFunctional l₂ u f) :
    ∃ c : ℝ, 0 < c ∧ l₂ = c • l₁ := by
  refine l₁.exists_pos_smul_eq_of_nonneg_iff hl₁ fun y ↦ ?_
  obtain ⟨f, rfl⟩ := hu_surj y
  exact hiff f

/-- Ordering Invariance (preservation of gamble ranking, Section 5): rescaling the linear
functional by a positive constant `c > 0` leaves the induced ordering over all gambles invariant. -/
theorem riskFunctional_order_invariant_of_pos_smul [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] (l : V →L[ℝ] ℝ) (u : X → V) {c : ℝ} (hc : 0 < c) (f g : X) :
    riskFunctional (c • l) u f ≤ riskFunctional (c • l) u g ↔
      riskFunctional l u f ≤ riskFunctional l u g := by
  simp only [riskFunctional, smul_apply, smul_eq_mul]
  exact mul_le_mul_iff_of_pos_left hc

/-- Example 5.1 (`wheeler28.tex:243-252`): two-dimensional logarithmic risk functional
`ρ(f₁, f₂) = w₁ log(1 + f₁) + w₂ log(1 + f₂)` on `X = ℝ × ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def logRiskFunctional2D (w₁ w₂ : ℝ) (f : ℝ × ℝ) : ℝ :=
  w₁ * Real.log (1 + f.1) + w₂ * Real.log (1 + f.2)

/-- Definitional equality for `logRiskFunctional2D`. -/
lemma logRiskFunctional2D_def (w₁ w₂ : ℝ) (f : ℝ × ℝ) :
    logRiskFunctional2D w₁ w₂ f = w₁ * Real.log (1 + f.1) + w₂ * Real.log (1 + f.2) := by rfl

/-- Preference-belief decomposition of `logRiskFunctional2D`: it factors as `l (u f)` with
`u(f₁, f₂) = (log(1 + f₁), log(1 + f₂))` and `l(y₁, y₂) = w₁ y₁ + w₂ y₂`. -/
theorem logRiskFunctional2D_eq_comp (w₁ w₂ : ℝ) (f : ℝ × ℝ) :
    logRiskFunctional2D w₁ w₂ f =
      (w₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + w₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (Real.log (1 + f.1), Real.log (1 + f.2)) := by
  simp [logRiskFunctional2D]

/-- Example 5.1, Property 1 (`wheeler28.tex:248`): for `w₁, w₂ ≥ 0`, `logRiskFunctional2D w₁ w₂`
is concave on the admissible domain `{f : ℝ × ℝ | -1 < f.1 ∧ -1 < f.2}`. -/
theorem concaveOn_logRiskFunctional2D {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) :
    ConcaveOn ℝ {f : ℝ × ℝ | -1 < f.1 ∧ -1 < f.2} (logRiskFunctional2D w₁ w₂) := by
  have hconv : Convex ℝ {f : ℝ × ℝ | -1 < f.1 ∧ -1 < f.2} := by
    rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩ ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩ a b ha hb hab
    dsimp only at hx₁ hx₂ hy₁ hy₂
    have hcomb {u v : ℝ} (hu : -1 < u) (hv : -1 < v) : -1 < a * u + b * v := by
      by_cases ha0 : a = 0
      · subst ha0
        simp only [zero_add] at hab
        subst hab
        simpa using hv
      · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have h1 : 0 < a * (u + 1) := mul_pos hapos (by linarith)
        have h2 : 0 ≤ b * (v + 1) := mul_nonneg hb (by linarith)
        linarith
    refine ⟨?_, ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      exact hcomb hx₁ hy₁
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      exact hcomb hx₂ hy₂
  refine ⟨hconv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1 : a * Real.log (1 + x.1) + b * Real.log (1 + y.1) ≤
      Real.log (1 + (a * x.1 + b * y.1)) := by
    have hlog := strictConcaveOn_log_Ioi.concaveOn.2 (show 0 < 1 + x.1 by linarith [hx.1])
      (show 0 < 1 + y.1 by linarith [hy.1]) ha hb hab
    have hlin : a * (1 + x.1) + b * (1 + y.1) = 1 + (a * x.1 + b * y.1) := by
      calc a * (1 + x.1) + b * (1 + y.1) = (a + b) * 1 + (a * x.1 + b * y.1) := by ring
        _ = 1 + (a * x.1 + b * y.1) := by rw [hab, one_mul]
    simpa [smul_eq_mul, hlin] using hlog
  have h2 : a * Real.log (1 + x.2) + b * Real.log (1 + y.2) ≤
      Real.log (1 + (a * x.2 + b * y.2)) := by
    have hlog := strictConcaveOn_log_Ioi.concaveOn.2 (show 0 < 1 + x.2 by linarith [hx.2])
      (show 0 < 1 + y.2 by linarith [hy.2]) ha hb hab
    have hlin : a * (1 + x.2) + b * (1 + y.2) = 1 + (a * x.2 + b * y.2) := by
      calc a * (1 + x.2) + b * (1 + y.2) = (a + b) * 1 + (a * x.2 + b * y.2) := by ring
        _ = 1 + (a * x.2 + b * y.2) := by rw [hab, one_mul]
    simpa [smul_eq_mul, hlin] using hlog
  simp only [logRiskFunctional2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul]
  nlinarith

/-- Example 5.1, Property 3 (`wheeler28.tex:250`): positive rescaling of the belief weights
`(w₁, w₂) ↦ (c * w₁, c * w₂)` (`c > 0`) preserves the preference ordering induced by
`logRiskFunctional2D`. -/
theorem logRiskFunctional2D_order_invariant {c : ℝ} (hc : 0 < c) (w₁ w₂ : ℝ) (f g : ℝ × ℝ) :
    logRiskFunctional2D (c * w₁) (c * w₂) f ≤ logRiskFunctional2D (c * w₁) (c * w₂) g ↔
      logRiskFunctional2D w₁ w₂ f ≤ logRiskFunctional2D w₁ w₂ g := by
  have heq : ∀ h : ℝ × ℝ, logRiskFunctional2D (c * w₁) (c * w₂) h =
      c * logRiskFunctional2D w₁ w₂ h := fun h ↦ by
    simp only [logRiskFunctional2D]
    ring
  rw [heq f, heq g]
  exact mul_le_mul_iff_of_pos_left hc

end RiskMeasures

end Papers.arxiv_2503_01855
