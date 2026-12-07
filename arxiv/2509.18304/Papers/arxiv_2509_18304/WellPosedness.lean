module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khanh-Hung Giang-Tran, Nam Ho-Nguyen, Fatma
   Kılınç-Karzan, Lingqing Shen, "Convergence, Duality and Well-Posedness in Convex Bilevel
   Optimization", arXiv:2509.18304, https://arxiv.org/abs/2509.18304. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2509_18304.DualityEquivalence

import PaperLib.Analysis.Convex.SublevelCoercivity
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Sufficient Conditions for Strong Duality and Well-Posedness in Convex Bilevel Optimization

Formalization of Section 3 of `arXiv:2509.18304v2` (`main.tex`),
establishing strong Lagrange duality, Levitin-Polyak well-posedness equivalences, and quantified
solution-set convergence rates under lower-level proximity and optimal-set compactness:

1. **Lower-level proximity condition**:
   `hasStrongDuality_of_hasProximityCondition`,
   `hasStrongDuality_of_hasProximityCondition_of_hasFDerivAt`,
   `hasStrongDuality_of_hasProximityCondition_of_hasFDerivWithinAt`.
2. **Proximity counterexample**:
   `proximityCounterSet`, `proximityCounterF`, `proximityCounterG`,
   `isBilevelSolvable_proximityCounter`, `hasProximityCondition_proximityCounter`,
   `exists_strongAsymptoticSeq_not_solutionConvergent_proximityCounter`,
   `infDist_proximityCounter_bilevelOptSet`.
3. **Compact optimal set and LP well-posedness**:
   `hasStrongDuality_of_hasCompactOptimalSet`, `compactOptimalSet_equivalence`.
4. **Quantified solution convergence**:
   `quantifiedBoundFn`, `quantified_solution_convergence`.
5. **Joint non-vacuity witness**:
   `wellPosedExampleSet`, `wellPosedExampleF`, `wellPosedExampleG`,
   `exists_wellPosed_bilevel_instance`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2509.18304v2`):

- `\label{prop:dist-g-strong-duality}`: `hasStrongDuality_of_hasProximityCondition`,
  `hasStrongDuality_of_hasProximityCondition_of_hasFDerivAt`,
  `hasStrongDuality_of_hasProximityCondition_of_hasFDerivWithinAt`.
- `\label{ex:counter-dist-g}`: `proximityCounterSet`, `proximityCounterF`, `proximityCounterG`,
  `isBilevelSolvable_proximityCounter`, `hasProximityCondition_proximityCounter`,
  `exists_strongAsymptoticSeq_not_solutionConvergent_proximityCounter`,
  `infDist_proximityCounter_bilevelOptSet`.
- `\label{prop:compact-equivalence}`: `hasStrongDuality_of_hasCompactOptimalSet`,
  `compactOptimalSet_equivalence`.
- `\label{cor:quantified}`: `quantifiedBoundFn`, `quantified_solution_convergence`.
-/

public section

namespace Papers.arxiv_2509_18304

open Filter Topology

section ProximityCondition

private lemma convex_lowerOptSet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Set E} {f g : E → ℝ} (h : IsBilevelSolvable X f g) : Convex ℝ (lowerOptSet X g) := by
  intro x hx y hy a b ha hb hab
  rcases mem_lowerOptSet_iff.mp hx with ⟨hxX, hgx⟩
  rcases mem_lowerOptSet_iff.mp hy with ⟨hyX, hgy⟩
  have hmemX : a • x + b • y ∈ X := h.convex_X hxX hyX ha hb hab
  refine mem_lowerOptSet_iff.mpr ⟨hmemX, le_antisymm ?_ (lowerOptVal_le h.bddBelow_g hmemX)⟩
  calc g (a • x + b • y) ≤ a • g x + b • g y := h.convexOn_g.2 hxX hyX ha hb hab
    _ = (a + b) * lowerOptVal X g := by simp [smul_eq_mul, hgx, hgy]; ring
    _ = lowerOptVal X g := by rw [hab, one_mul]

/-- Lower-level proximity together with a first-order supporting
subgradient at a bilevel solution implies strong Lagrange duality and strong asymptotic
objective convergence. -/
theorem hasStrongDuality_of_hasProximityCondition {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : Set E} {f g : E → ℝ}
    (h : IsBilevelSolvable X f g) (hprox : HasProximityCondition X g)
    (hsub : ∃ xStar ∈ bilevelOptSet X f g, ∃ v : E,
      (∀ x ∈ X, inner ℝ v (x - xStar) ≤ f x - f xStar) ∧
        ∀ y ∈ lowerOptSet X g, 0 ≤ inner ℝ v (y - xStar)) :
    HasStrongDuality X f g ∧
      (∀ x : ℕ → E, IsWeakAsymptoticSeq X f g x → IsStrongAsymptoticSeq X f g x) := by
  rcases exists_dual_value_sequence h with ⟨x, hxX, hgx, hlimsup_d⟩
  rcases hsub with ⟨xStar, hxStar, v, hv_sub, hv_opt⟩
  have hfxStar : f xStar = bilevelOptVal X f g := f_eq_bilevelOptVal_of_mem_bilevelOptSet hxStar
  have hdist_tendsto :
      Filter.Tendsto (fun t ↦ Metric.infDist (x t) (lowerOptSet X g)) atTop (nhds 0) :=
    (hasProximityCondition_def X g).mp hprox x hxX hgx
  have hproj : ∀ t : ℕ, ∃ y ∈ lowerOptSet X g,
      ‖x t - y‖ = Metric.infDist (x t) (lowerOptSet X g) := fun t ↦ by
    rcases exists_norm_eq_iInf_of_complete_convex h.nonempty_lowerOptSet
      h.isClosed_lowerOptSet.isComplete (convex_lowerOptSet h) (x t) with ⟨y, hy, hnorm⟩
    exact ⟨y, hy, by rw [hnorm, Metric.infDist_eq_iInf]; simp only [dist_eq_norm]⟩
  choose y hy_mem hy_norm using hproj
  have hlower_bound : ∀ t : ℕ,
      -(‖v‖ * Metric.infDist (x t) (lowerOptSet X g)) ≤ f (x t) - bilevelOptVal X f g := fun t ↦ by
    have hsplit : inner ℝ v (x t - xStar) = inner ℝ v (x t - y t) + inner ℝ v (y t - xStar) := by
      rw [← inner_add_right, sub_add_sub_cancel]
    have hcs : -(‖v‖ * ‖x t - y t‖) ≤ inner ℝ v (x t - y t) := by
      have habs := abs_real_inner_le_norm v (x t - y t)
      linarith [neg_abs_le (inner ℝ v (x t - y t))]
    have hsub_t := hv_sub (x t) (hxX t); have hopt_t := hv_opt (y t) (hy_mem t)
    rw [hy_norm t] at hcs; linarith
  have hsd : HasStrongDuality X f g := by
    rw [lagrangeDualVal_eq_bilevelOptVal_iff h]
    refine le_trans ?_ ((Filter.liminf_le_limsup).trans hlimsup_d)
    rw [Filter.le_liminf_iff']
    intro a ha
    cases a using EReal.rec with
    | bot => exact Filter.Eventually.of_forall fun _ ↦ bot_le
    | top => exact absurd ha not_top_lt
    | coe c =>
      have heps : 0 < bilevelOptVal X f g - c := sub_pos.mpr (EReal.coe_lt_coe_iff.mp ha)
      have hmul : Filter.Tendsto (fun t ↦ ‖v‖ * Metric.infDist (x t) (lowerOptSet X g))
          atTop (nhds 0) := by simpa using hdist_tendsto.const_mul ‖v‖
      filter_upwards [hmul.eventually (gt_mem_nhds heps)] with t ht
      exact EReal.coe_le_coe_iff.mpr (by linarith [hlower_bound t])
  exact ⟨hsd, (strongDuality_iff_forall_weakAsymptoticSeq_strong h).mpr hsd⟩

/-- Specialization of `hasStrongDuality_of_hasProximityCondition` when `f` is Fréchet
differentiable at a bilevel optimal solution. -/
theorem hasStrongDuality_of_hasProximityCondition_of_hasFDerivAt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Set E} {f g : E → ℝ} (h : IsBilevelSolvable X f g)
    (hprox : HasProximityCondition X g)
    (hf' : ∃ xStar ∈ bilevelOptSet X f g, ∃ f' : E →L[ℝ] ℝ, HasFDerivAt f f' xStar) :
    HasStrongDuality X f g ∧
      (∀ x : ℕ → E, IsWeakAsymptoticSeq X f g x → IsStrongAsymptoticSeq X f g x) := by
  rcases hf' with ⟨xStar, hxStar, f', hf'⟩
  refine hasStrongDuality_of_hasProximityCondition h hprox
    ⟨xStar, hxStar, (InnerProductSpace.toDual ℝ E).symm f', ?_, ?_⟩
  · intro x hx
    rw [InnerProductSpace.toDual_symm_apply]
    have hsupp := h.convexOn_f.add_apply_sub_le_of_hasFDerivAt (bilevelOptSet_subset hxStar) hf' hx
    linarith
  · intro y hy
    rw [InnerProductSpace.toDual_symm_apply]
    let γ : ℝ → E := fun t ↦ xStar + t • (y - xStar)
    have hγ_deriv : HasDerivAt γ (y - xStar) 0 := by
      simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const (y - xStar)).const_add xStar
    have hcomp : HasDerivAt (f ∘ γ) (f' (y - xStar)) 0 :=
      (show HasFDerivAt f f' (γ 0) by simpa [γ] using hf').comp_hasDerivAt 0 hγ_deriv
    have hsl : Filter.Tendsto (slope (f ∘ γ) 0) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (f' (y - xStar))) :=
      (hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left
        (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
    have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 ≤ slope (f ∘ γ) 0 t := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hcomb : γ t = (1 - t) • xStar + t • y := by
        dsimp [γ]
        calc xStar + t • (y - xStar) = (1 - t + t) • xStar + t • (y - xStar) := by
              rw [sub_add_cancel, one_smul]
          _ = (1 - t) • xStar + t • y := by module
      have hmem : γ t ∈ lowerOptSet X g := by
        rw [hcomb]
        exact convex_lowerOptSet h (bilevelOptSet_subset_lowerOptSet hxStar) hy
          (sub_nonneg.mpr (le_of_lt ht.2)) (le_of_lt ht.1) (sub_add_cancel 1 t)
      have hmin : f xStar ≤ f (γ t) := by
        rw [f_eq_bilevelOptVal_of_mem_bilevelOptSet hxStar]
        exact bilevelOptVal_le h.bddBelow_f hmem
      rw [slope_def_field, sub_zero]
      exact div_nonneg (sub_nonneg.mpr (by simpa [γ] using hmin)) (le_of_lt ht.1)
    have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsGT_neBot 0
    exact ge_of_tendsto hsl hev

/-- Specialization of `hasStrongDuality_of_hasProximityCondition` when `f` is Fréchet
differentiable within `X` at a bilevel optimal solution,
covering boundary optima where $\nabla f(x^*)$ is defined relative to $X$. -/
theorem hasStrongDuality_of_hasProximityCondition_of_hasFDerivWithinAt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Set E} {f g : E → ℝ} (h : IsBilevelSolvable X f g)
    (hprox : HasProximityCondition X g)
    (hf' : ∃ xStar ∈ bilevelOptSet X f g, ∃ f' : E →L[ℝ] ℝ, HasFDerivWithinAt f f' X xStar) :
    HasStrongDuality X f g ∧
      (∀ x : ℕ → E, IsWeakAsymptoticSeq X f g x → IsStrongAsymptoticSeq X f g x) := by
  rcases hf' with ⟨xStar, hxStar, f', hf'⟩
  have hcomb : ∀ z : E, ∀ t : ℝ, xStar + t • (z - xStar) = (1 - t) • xStar + t • z := fun z t ↦ by
    calc xStar + t • (z - xStar) = (1 - t + t) • xStar + t • (z - xStar) := by
          rw [sub_add_cancel, one_smul]
      _ = (1 - t) • xStar + t • z := by module
  have hdir : ∀ z ∈ X, Filter.Tendsto (slope (fun t : ℝ ↦ f (xStar + t • (z - xStar))) 0)
      (nhdsWithin 0 (Set.Ioo 0 1)) (nhds (f' (z - xStar))) := fun z hz ↦ by
    have hγ : HasDerivWithinAt (fun t : ℝ ↦ xStar + t • (z - xStar))
        (z - xStar) (Set.Ioo (0 : ℝ) 1) 0 := by
      simpa using
        (((hasDerivAt_id (0 : ℝ)).smul_const (z - xStar)).const_add xStar).hasDerivWithinAt
    have hmaps : Set.MapsTo (fun t : ℝ ↦ xStar + t • (z - xStar)) (Set.Ioo (0 : ℝ) 1) X :=
      fun t ht ↦ by
        dsimp only; rw [hcomb]
        exact h.convex_X (bilevelOptSet_subset hxStar) hz
          (sub_nonneg.mpr (le_of_lt ht.2)) (le_of_lt ht.1) (sub_add_cancel 1 t)
    have hf0 : HasFDerivWithinAt f f' X (xStar + (0 : ℝ) • (z - xStar)) := by simpa using hf'
    have hsl := hasDerivWithinAt_iff_tendsto_slope.mp (hf0.comp_hasDerivWithinAt 0 hγ hmaps)
    have hdiff : Set.Ioo (0 : ℝ) 1 \ {0} = Set.Ioo (0 : ℝ) 1 :=
      Set.sdiff_singleton_eq_self fun h0 ↦ lt_irrefl 0 h0.1
    rwa [hdiff] at hsl
  have : (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]; exact nhdsGT_neBot 0
  refine hasStrongDuality_of_hasProximityCondition h hprox
    ⟨xStar, hxStar, (InnerProductSpace.toDual ℝ E).symm f', ?_, ?_⟩
  · intro x hx
    rw [InnerProductSpace.toDual_symm_apply]
    refine le_of_tendsto (hdir x hx) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hconv := h.convexOn_f.2 (bilevelOptSet_subset hxStar) hx
      (sub_nonneg.mpr (le_of_lt ht.2)) (le_of_lt ht.1) (sub_add_cancel 1 t)
    rw [slope_def_field, sub_zero, zero_smul, add_zero, hcomb]
    simp only [smul_eq_mul] at hconv; rw [div_le_iff₀ ht.1]; nlinarith
  · intro y hy
    rw [InnerProductSpace.toDual_symm_apply]
    refine ge_of_tendsto (hdir y (lowerOptSet_subset hy)) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hmem : xStar + t • (y - xStar) ∈ lowerOptSet X g := by
      rw [hcomb]; exact convex_lowerOptSet h (bilevelOptSet_subset_lowerOptSet hxStar) hy
        (sub_nonneg.mpr (le_of_lt ht.2)) (le_of_lt ht.1) (sub_add_cancel 1 t)
    have hmin : f xStar ≤ f (xStar + t • (y - xStar)) := by
      rw [f_eq_bilevelOptVal_of_mem_bilevelOptSet hxStar]; exact bilevelOptVal_le h.bddBelow_f hmem
    rw [slope_def_field, sub_zero, zero_smul, add_zero]
    exact div_nonneg (sub_nonneg.mpr hmin) (le_of_lt ht.1)

end ProximityCondition

section ProximityCounterexample

private noncomputable def mkVec3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![a, b, c]

@[simp] private lemma mkVec3_zero (a b c : ℝ) : mkVec3 a b c 0 = a := rfl
@[simp] private lemma mkVec3_one (a b c : ℝ) : mkVec3 a b c 1 = b := rfl
@[simp] private lemma mkVec3_two (a b c : ℝ) : mkVec3 a b c 2 = c := rfl

private lemma continuous_coord3 (i : Fin 3) : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x i :=
  PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i

/-- Feasible set $X = \{(x_0, x_1, x_2) \in \mathbb{R}^3 : x_0 \ge 1,\, 0 \le x_1 \le 1\}$
for `\label{ex:counter-dist-g}`. -/
def proximityCounterSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | 1 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}

lemma proximityCounterSet_def :
    proximityCounterSet = {x : EuclideanSpace ℝ (Fin 3) | 1 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1} := by
  unfold proximityCounterSet; rfl

@[simp] lemma mem_proximityCounterSet_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ proximityCounterSet ↔ 1 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 := by
  rw [proximityCounterSet_def]; rfl

/-- Upper-level objective $f(x) = x_1^2 / x_0$ for `\label{ex:counter-dist-g}`. -/
noncomputable def proximityCounterF (x : EuclideanSpace ℝ (Fin 3)) : ℝ := (x 1) ^ 2 / x 0

lemma proximityCounterF_def :
    proximityCounterF = fun x : EuclideanSpace ℝ (Fin 3) ↦ (x 1) ^ 2 / x 0 := by
  unfold proximityCounterF; rfl

@[simp] lemma proximityCounterF_apply (x : EuclideanSpace ℝ (Fin 3)) :
    proximityCounterF x = (x 1) ^ 2 / x 0 := by rw [proximityCounterF_def]

/-- Lower-level objective $g(x) = x_2^2$ for `\label{ex:counter-dist-g}`. -/
def proximityCounterG (x : EuclideanSpace ℝ (Fin 3)) : ℝ := (x 2) ^ 2

lemma proximityCounterG_def :
    proximityCounterG = fun x : EuclideanSpace ℝ (Fin 3) ↦ (x 2) ^ 2 := by
  unfold proximityCounterG; rfl

@[simp] lemma proximityCounterG_apply (x : EuclideanSpace ℝ (Fin 3)) :
    proximityCounterG x = (x 2) ^ 2 := by rw [proximityCounterG_def]

private lemma convex_proximityCounterSet : Convex ℝ proximityCounterSet := by
  intro x hx y hy a b ha hb hab
  rcases mem_proximityCounterSet_iff.mp hx with ⟨hx0, hx1a, hx1b⟩
  rcases mem_proximityCounterSet_iff.mp hy with ⟨hy0, hy1a, hy1b⟩
  rw [mem_proximityCounterSet_iff]
  exact ⟨by change 1 ≤ a * x 0 + b * y 0; nlinarith,
    by change 0 ≤ a * x 1 + b * y 1; nlinarith,
    by change a * x 1 + b * y 1 ≤ 1; nlinarith⟩

private lemma lowerOptVal_proximityCounter :
    lowerOptVal proximityCounterSet proximityCounterG = 0 := by
  rw [lowerOptVal_def]
  exact le_antisymm
    (csInf_le ⟨0, by rintro _ ⟨x, _, rfl⟩; exact sq_nonneg (x 2)⟩ ⟨mkVec3 1 0 0, by simp, by simp⟩)
    (le_csInf ⟨_, ⟨mkVec3 1 0 0, by simp, rfl⟩⟩ (by rintro _ ⟨x, _, rfl⟩; exact sq_nonneg (x 2)))

private lemma mem_lowerOptSet_proximityCounter_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ lowerOptSet proximityCounterSet proximityCounterG ↔
      1 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 2 = 0 := by
  rw [mem_lowerOptSet_iff, lowerOptVal_proximityCounter, mem_proximityCounterSet_iff,
    proximityCounterG_apply, sq_eq_zero_iff, and_assoc, and_assoc]

private lemma bilevelOptVal_proximityCounter :
    bilevelOptVal proximityCounterSet proximityCounterF proximityCounterG = 0 := by
  rw [bilevelOptVal_def]
  have hnn : ∀ r ∈ proximityCounterF '' lowerOptSet proximityCounterSet proximityCounterG,
      0 ≤ r := by
    rintro _ ⟨x, hx, rfl⟩
    rcases mem_lowerOptSet_proximityCounter_iff.mp hx with ⟨hx0, _, _, _⟩
    exact div_nonneg (sq_nonneg (x 1)) (by linarith)
  exact le_antisymm
    (csInf_le ⟨0, hnn⟩ ⟨mkVec3 1 0 0, mem_lowerOptSet_proximityCounter_iff.mpr (by simp), by simp⟩)
    (le_csInf ⟨_, ⟨mkVec3 1 0 0, mem_lowerOptSet_proximityCounter_iff.mpr (by simp), rfl⟩⟩ hnn)

private lemma mem_bilevelOptSet_proximityCounter_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ bilevelOptSet proximityCounterSet proximityCounterF proximityCounterG ↔
      1 ≤ x 0 ∧ x 1 = 0 ∧ x 2 = 0 := by
  rw [mem_bilevelOptSet_iff, bilevelOptVal_proximityCounter, mem_lowerOptSet_proximityCounter_iff,
    proximityCounterF_apply]
  refine ⟨fun ⟨⟨hx0, _, _, hx2⟩, hf⟩ ↦ ⟨hx0, sq_eq_zero_iff.mp
      ((div_eq_zero_iff.mp hf).resolve_right (by linarith)), hx2⟩,
    fun ⟨hx0, hx1, hx2⟩ ↦ ⟨⟨hx0, ?_, ?_, hx2⟩, ?_⟩⟩ <;> simp [hx1]

/-- Standing convexity and solvability (`IsBilevelSolvable`) holds for the proximity
counterexample. -/
theorem isBilevelSolvable_proximityCounter :
    IsBilevelSolvable proximityCounterSet proximityCounterF proximityCounterG where
  isClosed_X := (isClosed_le continuous_const (continuous_coord3 0)).inter
    ((isClosed_le continuous_const (continuous_coord3 1)).inter
      (isClosed_le (continuous_coord3 1) continuous_const))
  convex_X := convex_proximityCounterSet
  convexOn_f := by
    refine ⟨convex_proximityCounterSet, fun x hx y hy a b ha hb hab ↦ ?_⟩
    rcases mem_proximityCounterSet_iff.mp hx with ⟨hx0, _, _⟩
    rcases mem_proximityCounterSet_iff.mp hy with ⟨hy0, _, _⟩
    have hden : 0 < a * x 0 + b * y 0 := by nlinarith
    simp only [proximityCounterF_apply, smul_eq_mul]
    change (a * x 1 + b * y 1) ^ 2 / (a * x 0 + b * y 0) ≤
      a * ((x 1) ^ 2 / x 0) + b * ((y 1) ^ 2 / y 0)
    rw [div_le_iff₀ hden]
    have hdiff : (a * ((x 1) ^ 2 / x 0) + b * ((y 1) ^ 2 / y 0)) * (a * x 0 + b * y 0) -
        (a * x 1 + b * y 1) ^ 2 = a * b * (x 1 * y 0 - y 1 * x 0) ^ 2 / (x 0 * y 0) := by
      field_simp [show x 0 ≠ 0 by linarith, show y 0 ≠ 0 by linarith]; ring
    have hnn : 0 ≤ a * b * (x 1 * y 0 - y 1 * x 0) ^ 2 / (x 0 * y 0) := by positivity
    linarith
  convexOn_g := by
    refine ⟨convex_proximityCounterSet, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [proximityCounterG_apply, smul_eq_mul]
    change (a * x 2 + b * y 2) ^ 2 ≤ a * (x 2) ^ 2 + b * (y 2) ^ 2
    have hdiff : a * (x 2) ^ 2 + b * (y 2) ^ 2 - (a * x 2 + b * y 2) ^ 2 =
        a * b * (x 2 - y 2) ^ 2 := by
      calc a * (x 2) ^ 2 + b * (y 2) ^ 2 - (a * x 2 + b * y 2) ^ 2
          = a * (a + b) * (x 2) ^ 2 + b * (a + b) * (y 2) ^ 2 -
              (a * x 2 + b * y 2) ^ 2 := by rw [hab, mul_one, mul_one]
        _ = a * b * (x 2 - y 2) ^ 2 := by ring
    have hnn : 0 ≤ a * b * (x 2 - y 2) ^ 2 := by positivity
    linarith
  bddBelow_g := ⟨0, by rintro _ ⟨x, _, rfl⟩; exact sq_nonneg (x 2)⟩
  nonempty_lowerOptSet := ⟨mkVec3 1 0 0, mem_lowerOptSet_proximityCounter_iff.mpr (by simp)⟩
  isClosed_lowerOptSet := by
    have hset : lowerOptSet proximityCounterSet proximityCounterG =
        {x : EuclideanSpace ℝ (Fin 3) | 1 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 2 = 0} :=
      Set.ext fun _ ↦ mem_lowerOptSet_proximityCounter_iff
    rw [hset]
    exact (isClosed_le continuous_const (continuous_coord3 0)).inter
      ((isClosed_le continuous_const (continuous_coord3 1)).inter
        ((isClosed_le (continuous_coord3 1) continuous_const).inter
          (isClosed_eq (continuous_coord3 2) continuous_const)))
  bddBelow_f := ⟨0, by
    rintro _ ⟨x, hx, rfl⟩
    rcases mem_lowerOptSet_proximityCounter_iff.mp hx with ⟨hx0, _, _, _⟩
    exact div_nonneg (sq_nonneg (x 1)) (by linarith)⟩
  nonempty_bilevelOptSet := ⟨mkVec3 1 0 0, mem_bilevelOptSet_proximityCounter_iff.mpr (by simp)⟩
  isClosed_bilevelOptSet := by
    have hset : bilevelOptSet proximityCounterSet proximityCounterF proximityCounterG =
        {x : EuclideanSpace ℝ (Fin 3) | 1 ≤ x 0 ∧ x 1 = 0 ∧ x 2 = 0} :=
      Set.ext fun _ ↦ mem_bilevelOptSet_proximityCounter_iff
    rw [hset]
    exact (isClosed_le continuous_const (continuous_coord3 0)).inter
      ((isClosed_eq (continuous_coord3 1) continuous_const).inter
        (isClosed_eq (continuous_coord3 2) continuous_const))

/-- The lower-level proximity condition (`HasProximityCondition`) holds for the counterexample
instance. -/
theorem hasProximityCondition_proximityCounter :
    HasProximityCondition proximityCounterSet proximityCounterG := by
  rw [hasProximityCondition_def, lowerOptVal_proximityCounter]
  intro x hxX hgx
  have hle : ∀ t : ℕ, Metric.infDist (x t) (lowerOptSet proximityCounterSet proximityCounterG) ≤
      Real.sqrt (proximityCounterG (x t)) := fun t ↦ by
    rcases mem_proximityCounterSet_iff.mp (hxX t) with ⟨hx0, hx1a, hx1b⟩
    let y : EuclideanSpace ℝ (Fin 3) := mkVec3 (x t 0) (x t 1) 0
    have hdist : dist (x t) y = |x t 2| := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp [y, Real.sqrt_sq_eq_abs]
    calc Metric.infDist (x t) (lowerOptSet proximityCounterSet proximityCounterG)
        ≤ dist (x t) y := Metric.infDist_le_dist_of_mem
            (mem_lowerOptSet_proximityCounter_iff.mpr ⟨hx0, hx1a, hx1b, rfl⟩)
      _ = |x t 2| := hdist
      _ = Real.sqrt (proximityCounterG (x t)) := (Real.sqrt_sq_eq_abs (x t 2)).symm
  have hsqrt : Filter.Tendsto (fun t ↦ Real.sqrt (proximityCounterG (x t))) atTop (nhds 0) := by
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hgx
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsqrt
    (fun _ ↦ Metric.infDist_nonneg) hle

/-- The sequence $x_t := (t + 1, 1, 0) \in X$ satisfies `IsStrongAsymptoticSeq` with
$f(x_t) = 1/(t+1) \to 0 = f^*$ and $g(x_t) = 0 = g^*$, yet $\mathrm{Dist}(x_t, X^*) \ge 1$
for every $t$, so `IsSolutionConvergentSeq` fails. -/
theorem exists_strongAsymptoticSeq_not_solutionConvergent_proximityCounter :
    ∃ x : ℕ → EuclideanSpace ℝ (Fin 3),
      IsStrongAsymptoticSeq proximityCounterSet proximityCounterF proximityCounterG x ∧
        ¬ IsSolutionConvergentSeq proximityCounterSet proximityCounterF proximityCounterG x := by
  let x : ℕ → EuclideanSpace ℝ (Fin 3) := fun t ↦ mkVec3 ((t : ℝ) + 1) 1 0
  have hfx : Filter.Tendsto (fun t ↦ proximityCounterF (x t)) atTop
      (nhds (bilevelOptVal proximityCounterSet proximityCounterF proximityCounterG)) := by
    rw [bilevelOptVal_proximityCounter, show (fun t ↦ proximityCounterF (x t)) =
      fun t : ℕ ↦ (1 : ℝ) / ((t : ℝ) + 1) by ext t; simp [x]]
    exact tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hgx : Filter.Tendsto (fun t ↦ proximityCounterG (x t)) atTop
      (nhds (lowerOptVal proximityCounterSet proximityCounterG)) := by
    rw [lowerOptVal_proximityCounter,
      show (fun t ↦ proximityCounterG (x t)) = fun _ : ℕ ↦ (0 : ℝ) by ext t; simp [x]]
    exact tendsto_const_nhds
  refine ⟨x, (isStrongAsymptoticSeq_def _ _ _ x).mpr
    ⟨fun t ↦ mem_proximityCounterSet_iff.mpr (by simp [x]), hfx, hgx⟩, fun hconv ↦ ?_⟩
  rcases (isSolutionConvergentSeq_def _ _ _ x).mp hconv with ⟨_, hdist⟩
  have hge1 : ∀ t : ℕ, 1 ≤ Metric.infDist (x t)
      (bilevelOptSet proximityCounterSet proximityCounterF proximityCounterG) := fun t ↦ by
    rw [Metric.infDist_eq_iInf]
    have : Nonempty (bilevelOptSet proximityCounterSet proximityCounterF proximityCounterG) :=
      ⟨⟨mkVec3 1 0 0, mem_bilevelOptSet_proximityCounter_iff.mpr (by simp)⟩⟩
    refine le_ciInf fun z ↦ ?_
    rcases mem_bilevelOptSet_proximityCounter_iff.mp z.2 with ⟨_, hz1, _⟩
    have hcoord := PiLp.norm_apply_le (x t - (z : EuclideanSpace ℝ (Fin 3))) 1
    have hval : (x t - (z : EuclideanSpace ℝ (Fin 3))) 1 = 1 := by
      change (x t) 1 - (z : EuclideanSpace ℝ (Fin 3)) 1 = 1; simp [x, hz1]
    rw [dist_eq_norm]; rw [hval, Real.norm_eq_abs, abs_one] at hcoord; exact hcoord
  linarith [ge_of_tendsto' hdist hge1]

/-- Exact distance $\mathrm{Dist}(x_t, X^*) = 1$ for $x_t = (t + 1, 1, 0)$ in
`\label{ex:counter-dist-g}`. -/
theorem infDist_proximityCounter_bilevelOptSet (t : ℕ) :
    Metric.infDist (WithLp.toLp 2 ![(t : ℝ) + 1, 1, 0])
      (bilevelOptSet proximityCounterSet proximityCounterF proximityCounterG) = 1 := by
  refine le_antisymm ?_ ?_
  · have hz_mem : mkVec3 ((t : ℝ) + 1) 0 0 ∈
        bilevelOptSet proximityCounterSet proximityCounterF proximityCounterG :=
      mem_bilevelOptSet_proximityCounter_iff.mpr (by simp)
    have hdist : dist (WithLp.toLp 2 ![(t : ℝ) + 1, 1, 0]) (mkVec3 ((t : ℝ) + 1) 0 0) = 1 := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp [mkVec3]
    calc Metric.infDist (WithLp.toLp 2 ![(t : ℝ) + 1, 1, 0])
          (bilevelOptSet proximityCounterSet proximityCounterF proximityCounterG)
        ≤ dist (WithLp.toLp 2 ![(t : ℝ) + 1, 1, 0]) (mkVec3 ((t : ℝ) + 1) 0 0) :=
          Metric.infDist_le_dist_of_mem hz_mem
      _ = 1 := hdist
  · rw [Metric.infDist_eq_iInf]
    have : Nonempty (bilevelOptSet proximityCounterSet proximityCounterF proximityCounterG) :=
      ⟨⟨mkVec3 1 0 0, mem_bilevelOptSet_proximityCounter_iff.mpr (by simp)⟩⟩
    refine le_ciInf fun z ↦ ?_
    rcases mem_bilevelOptSet_proximityCounter_iff.mp z.2 with ⟨_, hz1, _⟩
    have hcoord := PiLp.norm_apply_le
      (WithLp.toLp 2 ![(t : ℝ) + 1, 1, 0] - (z : EuclideanSpace ℝ (Fin 3))) 1
    have hval :
        (WithLp.toLp 2 ![(t : ℝ) + 1, 1, 0] - (z : EuclideanSpace ℝ (Fin 3))) 1 = 1 := by
      change (WithLp.toLp 2 ![(t : ℝ) + 1, 1, 0]) 1 - (z : EuclideanSpace ℝ (Fin 3)) 1 = 1
      simp [hz1]
    rw [dist_eq_norm]
    rw [hval, Real.norm_eq_abs, abs_one] at hcoord
    exact hcoord

end ProximityCounterexample

section CompactOptimalSetAndWellPosedness

private lemma isClosed_sublevel_X {E : Type*} [TopologicalSpace E] {X : Set E} {f : E → ℝ}
    (hX : IsClosed X) (hf : LowerSemicontinuousOn f X) (c : ℝ) : IsClosed {x ∈ X | f x ≤ c} := by
  rcases lowerSemicontinuousOn_iff_preimage_Iic.mp hf c with ⟨v, hv, hxv⟩
  rw [show {x ∈ X | f x ≤ c} = X ∩ v by rw [← hxv]; ext x; simp]
  exact hX.inter hv

private lemma isCompact_unitSublevel_of_hasCompactOptimalSet {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : Set E} {f g : E → ℝ}
    (h : IsBilevelSolvable X f g) (hf_lsc : LowerSemicontinuousOn f X)
    (hg_lsc : LowerSemicontinuousOn g X) (hcomp : HasCompactOptimalSet X f g) :
    IsCompact {x ∈ X | f x - bilevelOptVal X f g ≤ 1 ∧ g x - lowerOptVal X g ≤ 1} := by
  set X₁ : Set E := {x ∈ X | f x - bilevelOptVal X f g ≤ 1 ∧ g x - lowerOptVal X g ≤ 1}
  have hX₁_closed : IsClosed X₁ := by
    have heq : X₁ = {x ∈ X | f x ≤ bilevelOptVal X f g + 1} ∩
        {x ∈ X | g x ≤ lowerOptVal X g + 1} := by
      ext x; simp only [X₁, Set.mem_inter_iff]
      exact ⟨fun ⟨hx, hf1, hg1⟩ ↦ ⟨⟨hx, by linarith⟩, ⟨hx, by linarith⟩⟩,
        fun ⟨⟨hx, hf1⟩, ⟨_, hg1⟩⟩ ↦ ⟨hx, by linarith, by linarith⟩⟩
    rw [heq]
    exact (isClosed_sublevel_X h.isClosed_X hf_lsc _).inter
      (isClosed_sublevel_X h.isClosed_X hg_lsc _)
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨hX₁_closed, ?_⟩
  by_contra hunbdd
  rcases h.nonempty_bilevelOptSet with ⟨xStar, hxStar⟩
  have hex : ∀ n : ℕ, ∃ y ∈ X₁, (n : ℝ) + 1 < ‖y - xStar‖ := fun n ↦ by
    rw [Metric.isBounded_iff_subset_closedBall xStar] at hunbdd; push Not at hunbdd
    have hnot := hunbdd ((n : ℝ) + 1); rw [Set.not_subset] at hnot
    rcases hnot with ⟨y, hyX₁, hy_not⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hy_not; push Not at hy_not; exact ⟨y, hyX₁, hy_not⟩
  choose y hyX₁ hy_norm using hex
  have hy_pos : ∀ n : ℕ, 0 < ‖y n - xStar‖ := fun n ↦ lt_trans (by positivity) (hy_norm n)
  let d : ℕ → E := fun n ↦ (‖y n - xStar‖)⁻¹ • (y n - xStar)
  have hd_sphere : ∀ n : ℕ, d n ∈ Metric.sphere (0 : E) 1 := fun n ↦ by
    rw [Metric.mem_sphere, dist_zero_right]; dsimp [d]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt (hy_pos n))),
      inv_mul_cancel₀ (ne_of_gt (hy_pos n))]
  rcases (isCompact_sphere (0 : E) 1).tendsto_subseq hd_sphere with ⟨dBar, hdBar_mem, φ, hφ, hd_lim⟩
  have hinv_tendsto : Filter.Tendsto (fun k : ℕ ↦ (‖y (φ k) - xStar‖)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun k ↦ le_of_lt (hy_norm (φ k)))
      (Filter.tendsto_atTop_add_const_right atTop 1
        (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)))
  have hray : ∀ t : ℝ, 0 ≤ t → xStar + t • dBar ∈ bilevelOptSet X f g := fun t ht ↦ by
    let θ : ℕ → ℝ := fun k ↦ t * (‖y (φ k) - xStar‖)⁻¹
    have hθ_tendsto : Filter.Tendsto θ atTop (nhds 0) := by
      simpa [θ] using hinv_tendsto.const_mul t
    have hθ_nonneg : ∀ k : ℕ, 0 ≤ θ k := fun k ↦
      mul_nonneg ht (inv_nonneg.mpr (le_of_lt (hy_pos (φ k))))
    have hθ_ev : ∀ᶠ k : ℕ in atTop, θ k ≤ 1 := hθ_tendsto.eventually (ge_mem_nhds zero_lt_one)
    let z : ℕ → E := fun k ↦ (1 - θ k) • xStar + θ k • y (φ k)
    have hz_memX : ∀ k : ℕ, θ k ≤ 1 → z k ∈ X := fun k hk ↦
      h.convex_X (bilevelOptSet_subset hxStar) (hyX₁ (φ k)).1
        (sub_nonneg.mpr hk) (hθ_nonneg k) (sub_add_cancel 1 (θ k))
    have hz_lim : Filter.Tendsto z atTop (nhds (xStar + t • dBar)) := by
      rw [show z = fun k ↦ xStar + t • d (φ k) by
        ext k; dsimp [z, θ, d]; rw [smul_smul]; module]
      exact tendsto_const_nhds.add (hd_lim.const_smul t)
    have hptX : xStar + t • dBar ∈ X := h.isClosed_X.mem_of_frequently_of_tendsto
      (hθ_ev.mono hz_memX).frequently hz_lim
    have hfg_eps : ∀ ε : ℝ, 0 < ε →
        f (xStar + t • dBar) ≤ bilevelOptVal X f g + ε ∧
          g (xStar + t • dBar) ≤ lowerOptVal X g + ε := fun ε hε ↦ by
      have hθ_eps : ∀ᶠ k : ℕ in atTop, θ k ≤ ε := hθ_tendsto.eventually (ge_mem_nhds hε)
      have hmem_f : ∀ᶠ k : ℕ in atTop, z k ∈ {w ∈ X | f w ≤ bilevelOptVal X f g + ε} := by
        filter_upwards [hθ_ev, hθ_eps] with k hk1 hkε
        have hconv := h.convexOn_f.2 (bilevelOptSet_subset hxStar) (hyX₁ (φ k)).1
          (sub_nonneg.mpr hk1) (hθ_nonneg k) (sub_add_cancel 1 (θ k))
        have hprod := mul_le_mul_of_nonneg_left
          (by linarith [(hyX₁ (φ k)).2.1] : f (y (φ k)) ≤ bilevelOptVal X f g + 1) (hθ_nonneg k)
        have hfxStar := f_eq_bilevelOptVal_of_mem_bilevelOptSet hxStar
        dsimp only [z]; simp only [smul_eq_mul] at hconv; exact ⟨hz_memX k hk1, by nlinarith⟩
      have hmem_g : ∀ᶠ k : ℕ in atTop, z k ∈ {w ∈ X | g w ≤ lowerOptVal X g + ε} := by
        filter_upwards [hθ_ev, hθ_eps] with k hk1 hkε
        have hconv := h.convexOn_g.2 (bilevelOptSet_subset hxStar) (hyX₁ (φ k)).1
          (sub_nonneg.mpr hk1) (hθ_nonneg k) (sub_add_cancel 1 (θ k))
        have hprod := mul_le_mul_of_nonneg_left
          (by linarith [(hyX₁ (φ k)).2.2] : g (y (φ k)) ≤ lowerOptVal X g + 1) (hθ_nonneg k)
        have hgxStar := g_eq_lowerOptVal_of_mem_bilevelOptSet hxStar
        dsimp only [z]; simp only [smul_eq_mul] at hconv; exact ⟨hz_memX k hk1, by nlinarith⟩
      exact ⟨((isClosed_sublevel_X h.isClosed_X hf_lsc _).mem_of_frequently_of_tendsto
          hmem_f.frequently hz_lim).2,
        ((isClosed_sublevel_X h.isClosed_X hg_lsc _).mem_of_frequently_of_tendsto
          hmem_g.frequently hz_lim).2⟩
    have hpt_g : xStar + t • dBar ∈ lowerOptSet X g := mem_lowerOptSet_iff.mpr ⟨hptX,
      le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ (hfg_eps ε hε).2)
        (lowerOptVal_le h.bddBelow_g hptX)⟩
    exact mem_bilevelOptSet_iff.mpr ⟨hpt_g, le_antisymm
      (le_of_forall_pos_le_add fun ε hε ↦ (hfg_eps ε hε).1) (bilevelOptVal_le h.bddBelow_f hpt_g)⟩
  rcases ((hasCompactOptimalSet_def X f g).mp hcomp).isBounded.exists_norm_le with ⟨R, hR⟩
  let t : ℝ := max R 0 + ‖xStar‖ + 1
  have ht : 0 ≤ t := by positivity
  have hleR : ‖xStar + t • dBar‖ ≤ R := hR (xStar + t • dBar) (hray t ht)
  have hdBar_norm : ‖dBar‖ = 1 := by simpa [Metric.mem_sphere] using hdBar_mem
  have htri : ‖t • dBar‖ ≤ ‖xStar + t • dBar‖ + ‖xStar‖ := by
    simpa [sub_eq_add_neg] using norm_sub_le (xStar + t • dBar) xStar
  rw [norm_smul, Real.norm_of_nonneg ht, hdBar_norm, mul_one] at htri; linarith [le_max_left R 0]

private lemma exists_subseq_tendsto_bilevelOptSet_of_hasCompactOptimalSet {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Set E} {f g : E → ℝ} (h : IsBilevelSolvable X f g)
    (hf_lsc : LowerSemicontinuousOn f X) (hg_lsc : LowerSemicontinuousOn g X)
    (hcomp : HasCompactOptimalSet X f g) {x : ℕ → E} (hxX : ∀ t, x t ∈ X)
    (hf_limsup : Filter.limsup (fun t ↦ (f (x t) : EReal)) atTop ≤ (bilevelOptVal X f g : EReal))
    (hg_lim : Filter.Tendsto (fun t ↦ g (x t)) atTop (nhds (lowerOptVal X g))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ xBar ∈ bilevelOptSet X f g,
      Filter.Tendsto (x ∘ φ) atTop (nhds xBar) := by
  set X₁ : Set E := {z ∈ X | f z - bilevelOptVal X f g ≤ 1 ∧ g z - lowerOptVal X g ≤ 1}
  have hf_ev : ∀ᶠ t : ℕ in atTop, f (x t) - bilevelOptVal X f g ≤ 1 := by
    have hf_lt : Filter.limsup (fun t ↦ (f (x t) : EReal)) atTop <
        ((bilevelOptVal X f g + 1 : ℝ) : EReal) :=
      lt_of_le_of_lt hf_limsup (EReal.coe_lt_coe_iff.mpr (by linarith))
    filter_upwards [eventually_lt_of_limsup_lt hf_lt] with t ht
    linarith [EReal.coe_lt_coe_iff.mp ht]
  have hg_ev : ∀ᶠ t : ℕ in atTop, g (x t) - lowerOptVal X g ≤ 1 :=
    (by simpa using hg_lim.sub_const (lowerOptVal X g) :
      Filter.Tendsto (fun t ↦ g (x t) - lowerOptVal X g) atTop (nhds 0)).eventually
      (ge_mem_nhds zero_lt_one)
  rcases Filter.eventually_atTop.mp (hf_ev.and hg_ev) with ⟨N, hN⟩
  rcases (isCompact_unitSublevel_of_hasCompactOptimalSet h hf_lsc hg_lsc hcomp).tendsto_subseq
    (fun k ↦ ⟨hxX (k + N), (hN (k + N) (Nat.le_add_left N k)).1,
      (hN (k + N) (Nat.le_add_left N k)).2⟩ : ∀ k, x (k + N) ∈ X₁) with
    ⟨xBar, hxBarX₁, ψ, hψ, hxBar_lim⟩
  let φ : ℕ → ℕ := fun k ↦ ψ k + N
  have hφ : StrictMono φ := fun a b hab ↦ Nat.add_lt_add_right (hψ hab) N
  refine ⟨φ, hφ, xBar, ?_, hxBar_lim⟩
  have hxBar_g : xBar ∈ lowerOptSet X g := by
    refine mem_lowerOptSet_iff.mpr
      ⟨hxBarX₁.1, le_antisymm ?_ (lowerOptVal_le h.bddBelow_g hxBarX₁.1)⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hg_sub : Filter.Tendsto (fun k ↦ g (x (φ k)) - lowerOptVal X g) atTop (nhds 0) := by
      simpa using (hg_lim.comp hφ.tendsto_atTop).sub_const (lowerOptVal X g)
    have hev : ∀ᶠ k : ℕ in atTop, x (φ k) ∈ {z ∈ X | g z ≤ lowerOptVal X g + ε} := by
      filter_upwards [hg_sub.eventually (ge_mem_nhds hε)] with k hk; exact ⟨hxX (φ k), by linarith⟩
    exact ((isClosed_sublevel_X h.isClosed_X hg_lsc _).mem_of_frequently_of_tendsto
      hev.frequently hxBar_lim).2
  refine mem_bilevelOptSet_iff.mpr ⟨hxBar_g, le_antisymm ?_ (bilevelOptVal_le h.bddBelow_f hxBar_g)⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hf_ltε : Filter.limsup (fun t ↦ (f (x t) : EReal)) atTop <
      ((bilevelOptVal X f g + ε : ℝ) : EReal) :=
    lt_of_le_of_lt hf_limsup (EReal.coe_lt_coe_iff.mpr (by linarith))
  have hev : ∀ᶠ k : ℕ in atTop, x (φ k) ∈ {z ∈ X | f z ≤ bilevelOptVal X f g + ε} := by
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_lt_of_limsup_lt hf_ltε)] with k hk
    exact ⟨hxX (φ k), le_of_lt (EReal.coe_lt_coe_iff.mp hk)⟩
  exact ((isClosed_sublevel_X h.isClosed_X hf_lsc _).mem_of_frequently_of_tendsto
    hev.frequently hxBar_lim).2

/-- Compactness of the bilevel optimal set implies strong Lagrange
duality. -/
theorem hasStrongDuality_of_hasCompactOptimalSet {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : Set E} {f g : E → ℝ}
    (h : IsBilevelSolvable X f g) (hf_lsc : LowerSemicontinuousOn f X)
    (hg_lsc : LowerSemicontinuousOn g X) (hcomp : HasCompactOptimalSet X f g) :
    HasStrongDuality X f g := by
  rw [lagrangeDualVal_eq_bilevelOptVal_iff h]
  by_contra hlt; push Not at hlt
  rcases exists_dual_value_sequence h with ⟨x, hxX, hgx, hlimsup_d⟩
  rcases exists_subseq_tendsto_bilevelOptSet_of_hasCompactOptimalSet h hf_lsc hg_lsc hcomp hxX
    (hlimsup_d.trans (lagrangeDualVal_le_bilevelOptVal h)) hgx with ⟨φ, hφ, xBar, hxBar, hlim⟩
  rcases EReal.exists_between_coe_real hlt with ⟨c, hdc, hcf⟩
  have hcf' : c < bilevelOptVal X f g := EReal.coe_lt_coe_iff.mp hcf
  have hev : ∀ᶠ k : ℕ in atTop, x (φ k) ∈ {z ∈ X | f z ≤ c} := by
    filter_upwards [hφ.tendsto_atTop.eventually
      (eventually_lt_of_limsup_lt (lt_of_le_of_lt hlimsup_d hdc))] with k hk
    exact ⟨hxX (φ k), le_of_lt (EReal.coe_lt_coe_iff.mp hk)⟩
  have hxBar_le : f xBar ≤ c :=
    ((isClosed_sublevel_X h.isClosed_X hf_lsc c).mem_of_frequently_of_tendsto
      hev.frequently hlim).2
  rw [f_eq_bilevelOptVal_of_mem_bilevelOptSet hxBar] at hxBar_le; linarith

private lemma exists_unbounded_optSeq_of_not_hasCompactOptimalSet {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Set E} {f g : E → ℝ} (h : IsBilevelSolvable X f g)
    (hncomp : ¬ HasCompactOptimalSet X f g) :
    ∃ x : ℕ → E, (∀ t, x t ∈ bilevelOptSet X f g) ∧
      ∀ φ : ℕ → ℕ, StrictMono φ → ∀ xBar : E, ¬ Filter.Tendsto (x ∘ φ) atTop (nhds xBar) := by
  rw [hasCompactOptimalSet_def, Metric.isCompact_iff_isClosed_bounded] at hncomp
  have hunbdd : ¬ Bornology.IsBounded (bilevelOptSet X f g) := fun hb ↦
    hncomp ⟨h.isClosed_bilevelOptSet, hb⟩
  rcases h.nonempty_bilevelOptSet with ⟨xStar, hxStar⟩
  have hex : ∀ t : ℕ, ∃ z ∈ bilevelOptSet X f g, (t : ℝ) < dist z xStar := fun t ↦ by
    rw [Metric.isBounded_iff_subset_closedBall xStar] at hunbdd; push Not at hunbdd
    have hnot := hunbdd (t : ℝ); rw [Set.not_subset] at hnot
    rcases hnot with ⟨z, hz, hz_not⟩
    rw [Metric.mem_closedBall] at hz_not; push Not at hz_not; exact ⟨z, hz, hz_not⟩
  choose x hx hdist using hex
  refine ⟨x, hx, fun φ hφ xBar hlim ↦ ?_⟩
  have hdist_lim : Filter.Tendsto (fun k ↦ dist (x (φ k)) xStar) atTop (nhds (dist xBar xStar)) :=
    (continuous_id.dist continuous_const).continuousAt.tendsto.comp hlim
  rcases Filter.eventually_atTop.mp
    (hdist_lim.eventually (gt_mem_nhds (by linarith : dist xBar xStar < dist xBar xStar + 1)))
    with ⟨N, hN⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (max (N : ℝ) (dist xBar xStar + 1))
  have hkN : N ≤ k := Nat.le_of_lt (Nat.cast_lt.mp (lt_of_le_of_lt (le_max_left _ _) hk))
  have hk_cast : dist xBar xStar + 1 < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
  have hφk : (k : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr (hφ.id_le k)
  linarith [hdist (φ k), hN k hkN]

/-- Equivalence between compactness of the optimal solution set, generalized LP well-posedness,
and strong generalized LP well-posedness. -/
theorem compactOptimalSet_equivalence {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : Set E} {f g : E → ℝ}
    (h : IsBilevelSolvable X f g) (hf_lsc : LowerSemicontinuousOn f X)
    (hg_lsc : LowerSemicontinuousOn g X) :
    (HasCompactOptimalSet X f g ↔ IsGeneralizedLPWellPosed X f g) ∧
      (IsGeneralizedLPWellPosed X f g ↔ IsStrongGeneralizedLPWellPosed X f g) ∧
      (IsLPWellPosed X f g → HasCompactOptimalSet X f g) := by
  have hgen_imp_comp : IsGeneralizedLPWellPosed X f g → HasCompactOptimalSet X f g := by
    intro hgen; by_contra hncomp
    rcases exists_unbounded_optSeq_of_not_hasCompactOptimalSet h hncomp with ⟨x, hx, hno_sub⟩
    rcases (isGeneralizedLPWellPosed_def X f g).mp hgen x ((isStrongAsymptoticSeq_def X f g x).mpr
      ⟨fun t ↦ bilevelOptSet_subset (hx t),
        by rw [show (fun t ↦ f (x t)) = fun _ : ℕ ↦ bilevelOptVal X f g by
          ext t; exact f_eq_bilevelOptVal_of_mem_bilevelOptSet (hx t)]; exact tendsto_const_nhds,
        by rw [show (fun t ↦ g (x t)) = fun _ : ℕ ↦ lowerOptVal X g by
          ext t; exact g_eq_lowerOptVal_of_mem_bilevelOptSet (hx t)]; exact tendsto_const_nhds⟩)
      with ⟨φ, hφ, xBar, _, hlim⟩
    exact hno_sub φ hφ xBar hlim
  have hlp_imp_comp : IsLPWellPosed X f g → HasCompactOptimalSet X f g := by
    intro hlp; by_contra hncomp
    rcases exists_unbounded_optSeq_of_not_hasCompactOptimalSet h hncomp with ⟨x, hx, hno_sub⟩
    rcases (isLPWellPosed_def X f g).mp hlp x (fun t ↦ bilevelOptSet_subset (hx t))
      (by rw [show (fun t ↦ Metric.infDist (x t) (lowerOptSet X g)) = fun _ : ℕ ↦ (0 : ℝ) by
            ext t; exact Metric.infDist_zero_of_mem (bilevelOptSet_subset_lowerOptSet (hx t))]
          exact tendsto_const_nhds)
      (by rw [show (fun t ↦ f (x t)) = fun _ : ℕ ↦ bilevelOptVal X f g by
            ext t; exact f_eq_bilevelOptVal_of_mem_bilevelOptSet (hx t)]
          exact tendsto_const_nhds) with ⟨φ, hφ, xBar, _, hlim⟩
    exact hno_sub φ hφ xBar hlim
  have hcomp_imp_sgen : HasCompactOptimalSet X f g → IsStrongGeneralizedLPWellPosed X f g := by
    intro hcomp
    refine (isStrongGeneralizedLPWellPosed_def X f g).mpr fun x hx ↦ ?_
    rcases (isWeakAsymptoticSeq_def X f g x).mp hx with ⟨hxX, hf_lim, hg_lim⟩
    exact exists_subseq_tendsto_bilevelOptSet_of_hasCompactOptimalSet h hf_lsc hg_lsc hcomp
      hxX hf_lim hg_lim
  exact ⟨⟨fun hcomp ↦ isGeneralizedLPWellPosed_of_isStrongGeneralizedLPWellPosed
        (hcomp_imp_sgen hcomp), hgen_imp_comp⟩,
    ⟨fun hgen ↦ hcomp_imp_sgen (hgen_imp_comp hgen),
      isGeneralizedLPWellPosed_of_isStrongGeneralizedLPWellPosed⟩, hlp_imp_comp⟩

end CompactOptimalSetAndWellPosedness

section QuantifiedConvergence

/-- Quantitative lower-bound modulus $c(\alpha, \beta)$ linking upper-level objective error
$|f(x) - f^*|$ to solution-set distance $\alpha = \mathrm{Dist}(x, X^*)$ and lower-level
suboptimality $\beta = g(x) - g^*$. -/
noncomputable def quantifiedBoundFn {E : Type*} [PseudoMetricSpace E] (X : Set E) (f g : E → ℝ)
    (α β : ℝ) : ℝ :=
  sInf (insert 1 {r : ℝ | ∃ x ∈ X, Metric.infDist x (bilevelOptSet X f g) = α ∧
    g x - lowerOptVal X g = β ∧ r = |f x - bilevelOptVal X f g|})

lemma quantifiedBoundFn_def {E : Type*} [PseudoMetricSpace E] (X : Set E) (f g : E → ℝ)
    (α β : ℝ) :
    quantifiedBoundFn X f g α β =
      sInf (insert 1 {r : ℝ | ∃ x ∈ X, Metric.infDist x (bilevelOptSet X f g) = α ∧
        g x - lowerOptVal X g = β ∧ r = |f x - bilevelOptVal X f g|}) := by
  unfold quantifiedBoundFn; rfl

private lemma bddBelow_quantifiedBoundSet {E : Type*} [PseudoMetricSpace E] (X : Set E)
    (f g : E → ℝ) (α β : ℝ) :
    BddBelow (insert 1 {r : ℝ | ∃ x ∈ X, Metric.infDist x (bilevelOptSet X f g) = α ∧
      g x - lowerOptVal X g = β ∧ r = |f x - bilevelOptVal X f g|}) :=
  ⟨0, by rintro r (rfl | ⟨_, _, _, _, rfl⟩); exacts [zero_le_one, abs_nonneg _]⟩

/-- Quantified convergence to the bilevel optimal solution set: under
`IsBilevelSolvable`, lower semicontinuity of `f` and `g`, and `HasCompactOptimalSet`, the modulus
`quantifiedBoundFn` vanishes at `(0, 0)`, bounds $|f(x) - f^*|$ from below on $X$, forces
$\alpha_t \to 0$ whenever $\beta_t \to 0$ and $c(\alpha_t, \beta_t) \to 0$, and guarantees
`IsSolutionConvergentSeq` for every `IsWeakAsymptoticSeq`. -/
theorem quantified_solution_convergence {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : Set E} {f g : E → ℝ}
    (h : IsBilevelSolvable X f g) (hf_lsc : LowerSemicontinuousOn f X)
    (hg_lsc : LowerSemicontinuousOn g X) (hcomp : HasCompactOptimalSet X f g) :
    (∀ α β, 0 ≤ quantifiedBoundFn X f g α β) ∧
      quantifiedBoundFn X f g 0 0 = 0 ∧
      (∀ x ∈ X, quantifiedBoundFn X f g (Metric.infDist x (bilevelOptSet X f g))
        (g x - lowerOptVal X g) ≤ |f x - bilevelOptVal X f g|) ∧
      (∀ α β : ℕ → ℝ, Filter.Tendsto β atTop (nhds 0) →
        Filter.Tendsto (fun t ↦ quantifiedBoundFn X f g (α t) (β t)) atTop (nhds 0) →
        Filter.Tendsto α atTop (nhds 0)) ∧
      (∀ x : ℕ → E, IsWeakAsymptoticSeq X f g x → IsSolutionConvergentSeq X f g x) := by
  have hnonneg : ∀ α β, 0 ≤ quantifiedBoundFn X f g α β := fun α β ↦ by
    rw [quantifiedBoundFn_def]
    exact le_csInf (Set.insert_nonempty 1 _)
      (by rintro r (rfl | ⟨_, _, _, _, rfl⟩); exacts [zero_le_one, abs_nonneg _])
  have hzero : quantifiedBoundFn X f g 0 0 = 0 := by
    refine le_antisymm ?_ (hnonneg 0 0)
    rcases h.nonempty_bilevelOptSet with ⟨xStar, hxStar⟩
    rw [quantifiedBoundFn_def]
    exact csInf_le (bddBelow_quantifiedBoundSet X f g 0 0) (Or.inr ⟨xStar,
      bilevelOptSet_subset hxStar, Metric.infDist_zero_of_mem hxStar,
      by rw [g_eq_lowerOptVal_of_mem_bilevelOptSet hxStar, sub_self],
      by rw [f_eq_bilevelOptVal_of_mem_bilevelOptSet hxStar, sub_self, abs_zero]⟩)
  have hbound : ∀ x ∈ X, quantifiedBoundFn X f g (Metric.infDist x (bilevelOptSet X f g))
      (g x - lowerOptVal X g) ≤ |f x - bilevelOptVal X f g| := fun x hx ↦ by
    rw [quantifiedBoundFn_def]
    exact csInf_le (bddBelow_quantifiedBoundSet X f g _ _) (Or.inr ⟨x, hx, rfl, rfl, rfl⟩)
  have hrate : ∀ α β : ℕ → ℝ, Filter.Tendsto β atTop (nhds 0) →
      Filter.Tendsto (fun t ↦ quantifiedBoundFn X f g (α t) (β t)) atTop (nhds 0) →
      Filter.Tendsto α atTop (nhds 0) := by
    intro α β hβ hc; by_contra hnot
    rw [Metric.tendsto_nhds] at hnot; push Not at hnot
    rcases hnot with ⟨ε, hε, hfreq⟩
    have hc_half : ∀ᶠ t : ℕ in atTop, quantifiedBoundFn X f g (α t) (β t) < 1 / 2 :=
      hc.eventually (gt_mem_nhds (by norm_num))
    have hinv_half : ∀ᶠ t : ℕ in atTop, (1 : ℝ) / ((t : ℝ) + 2) < 1 / 2 :=
      (tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right atTop 2
        tendsto_natCast_atTop_atTop)).eventually (gt_mem_nhds (by norm_num))
    have hex_ev : ∀ᶠ t : ℕ in atTop, ∃ x ∈ X,
        Metric.infDist x (bilevelOptSet X f g) = α t ∧ g x - lowerOptVal X g = β t ∧
        |f x - bilevelOptVal X f g| ≤ quantifiedBoundFn X f g (α t) (β t) + 1 / ((t : ℝ) + 2) := by
      filter_upwards [hc_half, hinv_half] with t hct hinvt
      have hlt : sInf (insert 1 {r : ℝ | ∃ x ∈ X, Metric.infDist x (bilevelOptSet X f g) = α t ∧
          g x - lowerOptVal X g = β t ∧ r = |f x - bilevelOptVal X f g|}) <
          quantifiedBoundFn X f g (α t) (β t) + 1 / ((t : ℝ) + 2) := by
        rw [← quantifiedBoundFn_def]; linarith [show (0 : ℝ) < 1 / ((t : ℝ) + 2) by positivity]
      rcases exists_lt_of_csInf_lt (Set.insert_nonempty 1 _) hlt with
        ⟨r, rfl | ⟨x, hxX, hαx, hβx, rfl⟩, hr_lt⟩
      · linarith
      · exact ⟨x, hxX, hαx, hβx, le_of_lt hr_lt⟩
    rcases extraction_of_frequently_atTop (hfreq.and_eventually hex_ev) with ⟨φ, hφ, hφ_prop⟩
    have hex_sub : ∀ k : ℕ, ∃ y ∈ X,
        Metric.infDist y (bilevelOptSet X f g) = α (φ k) ∧ g y - lowerOptVal X g = β (φ k) ∧
        |f y - bilevelOptVal X f g| ≤
          quantifiedBoundFn X f g (α (φ k)) (β (φ k)) + 1 / ((φ k : ℝ) + 2) ∧
        ε ≤ dist (α (φ k)) 0 := fun k ↦ by
      rcases (hφ_prop k).2 with ⟨y, hyX, hαy, hβy, hfy⟩
      exact ⟨y, hyX, hαy, hβy, hfy, (hφ_prop k).1⟩
    choose y hyX hαy hβy hfy hdist_ge using hex_sub
    have hgy_lim : Filter.Tendsto (fun k ↦ g (y k)) atTop (nhds (lowerOptVal X g)) := by
      rw [show (fun k ↦ g (y k)) = fun k ↦ lowerOptVal X g + β (φ k) by ext k; linarith [hβy k]]
      simpa using (hβ.comp hφ.tendsto_atTop).const_add (lowerOptVal X g)
    have hfy_lim : Filter.Tendsto (fun k ↦ f (y k)) atTop (nhds (bilevelOptVal X f g)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h1 : Filter.Tendsto (fun k : ℕ ↦ (φ k : ℝ) + 2) atTop atTop :=
        Filter.tendsto_atTop_add_const_right atTop 2
          (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
      have hdiv : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((φ k : ℝ) + 2)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop h1
      have hup : Filter.Tendsto
          (fun k ↦ quantifiedBoundFn X f g (α (φ k)) (β (φ k)) + 1 / ((φ k : ℝ) + 2))
          atTop (nhds 0) := by simpa using (hc.comp hφ.tendsto_atTop).add hdiv
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
        (fun _ ↦ norm_nonneg _) fun k ↦ by simpa [Real.norm_eq_abs] using hfy k
    rcases (isGeneralizedLPWellPosed_def X f g).mp
      (((compactOptimalSet_equivalence h hf_lsc hg_lsc).1).mp hcomp) y
      ((isStrongAsymptoticSeq_def X f g y).mpr ⟨hyX, hfy_lim, hgy_lim⟩) with
      ⟨ψ, hψ, xBar, hxBar, hxBar_lim⟩
    have hα_lim : Filter.Tendsto (fun m ↦ α (φ (ψ m))) atTop (nhds 0) := by
      have hcont := (Metric.continuous_infDist_pt (bilevelOptSet X f g)).continuousAt.tendsto.comp
        hxBar_lim
      rw [Metric.infDist_zero_of_mem hxBar] at hcont
      have heq : ((fun x ↦ Metric.infDist x (bilevelOptSet X f g)) ∘ y ∘ ψ) =
          fun m ↦ α (φ (ψ m)) := funext fun m ↦ hαy (ψ m)
      rwa [heq] at hcont
    have hge_m : ∀ m : ℕ, ε ≤ α (φ (ψ m)) := fun m ↦ by
      have hd := hdist_ge (ψ m)
      have hnn : 0 ≤ α (φ (ψ m)) := by rw [← hαy (ψ m)]; exact Metric.infDist_nonneg
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd; exact hd
    linarith [ge_of_tendsto' hα_lim hge_m]
  refine ⟨hnonneg, hzero, hbound, hrate, fun x hx ↦ ?_⟩
  rcases (isStrongAsymptoticSeq_def X f g x).mp
    (((strongDuality_iff_forall_weakAsymptoticSeq_strong h).mpr
      (hasStrongDuality_of_hasCompactOptimalSet h hf_lsc hg_lsc hcomp)) x hx) with
    ⟨hxX, hfx, hgx⟩
  refine (isSolutionConvergentSeq_def X f g x).mpr ⟨hxX, ?_⟩
  have hβ : Filter.Tendsto (fun t ↦ g (x t) - lowerOptVal X g) atTop (nhds 0) := by
    simpa using hgx.sub_const (lowerOptVal X g)
  have hc : Filter.Tendsto
      (fun t ↦ quantifiedBoundFn X f g (Metric.infDist (x t) (bilevelOptSet X f g))
        (g (x t) - lowerOptVal X g)) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.mp hfx)
      (fun t ↦ hnonneg _ _) (fun t ↦ hbound (x t) (hxX t))
  exact hrate _ _ hβ hc

end QuantifiedConvergence

section JointNonVacuityWitness

private noncomputable def mkVec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a, b]

@[simp] private lemma mkVec2_zero (a b : ℝ) : mkVec2 a b 0 = a := rfl
@[simp] private lemma mkVec2_one (a b : ℝ) : mkVec2 a b 1 = b := rfl

private lemma continuous_coord2 (i : Fin 2) : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x i :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i

/-- Compact box feasible set $X = [1, 3] \times [0, 2] \subset \mathbb{R}^2$ for the joint
non-vacuity witness. -/
def wellPosedExampleSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 1 ≤ x 0 ∧ x 0 ≤ 3 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2}

lemma wellPosedExampleSet_def :
    wellPosedExampleSet =
      {x : EuclideanSpace ℝ (Fin 2) | 1 ≤ x 0 ∧ x 0 ≤ 3 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2} := by
  unfold wellPosedExampleSet; rfl

@[simp] lemma mem_wellPosedExampleSet_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ wellPosedExampleSet ↔ 1 ≤ x 0 ∧ x 0 ≤ 3 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2 := by
  rw [wellPosedExampleSet_def]; rfl

/-- Upper-level convex objective $f(x) = (x_0 - 2)^2 + x_1$ for the joint non-vacuity witness. -/
def wellPosedExampleF (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0 - 2) ^ 2 + x 1

lemma wellPosedExampleF_def :
    wellPosedExampleF = fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 - 2) ^ 2 + x 1 := by
  unfold wellPosedExampleF; rfl

@[simp] lemma wellPosedExampleF_apply (x : EuclideanSpace ℝ (Fin 2)) :
    wellPosedExampleF x = (x 0 - 2) ^ 2 + x 1 := by
  rw [wellPosedExampleF_def]

/-- Lower-level convex objective $g(x) = x_1^2$ for the joint non-vacuity witness. -/
def wellPosedExampleG (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 1) ^ 2

lemma wellPosedExampleG_def :
    wellPosedExampleG = fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 1) ^ 2 := by
  unfold wellPosedExampleG; rfl

@[simp] lemma wellPosedExampleG_apply (x : EuclideanSpace ℝ (Fin 2)) :
    wellPosedExampleG x = (x 1) ^ 2 := by
  rw [wellPosedExampleG_def]

private lemma convex_wellPosedExampleSet : Convex ℝ wellPosedExampleSet := by
  intro x hx y hy a b ha hb hab
  rcases mem_wellPosedExampleSet_iff.mp hx with ⟨hx0a, hx0b, hx1a, hx1b⟩
  rcases mem_wellPosedExampleSet_iff.mp hy with ⟨hy0a, hy0b, hy1a, hy1b⟩
  rw [mem_wellPosedExampleSet_iff]
  exact ⟨by change 1 ≤ a * x 0 + b * y 0; nlinarith, by change a * x 0 + b * y 0 ≤ 3; nlinarith,
    by change 0 ≤ a * x 1 + b * y 1; nlinarith, by change a * x 1 + b * y 1 ≤ 2; nlinarith⟩

private lemma mkVec2_mem_wellPosedExampleSet : mkVec2 2 0 ∈ wellPosedExampleSet := by
  simp only [mem_wellPosedExampleSet_iff, mkVec2_zero, mkVec2_one]; norm_num

private lemma lowerOptVal_wellPosedExample :
    lowerOptVal wellPosedExampleSet wellPosedExampleG = 0 := by
  rw [lowerOptVal_def]
  exact le_antisymm
    (csInf_le ⟨0, by rintro _ ⟨x, _, rfl⟩; exact sq_nonneg (x 1)⟩
      ⟨mkVec2 2 0, mkVec2_mem_wellPosedExampleSet, by simp⟩)
    (le_csInf ⟨_, ⟨mkVec2 2 0, mkVec2_mem_wellPosedExampleSet, rfl⟩⟩
      (by rintro _ ⟨x, _, rfl⟩; exact sq_nonneg (x 1)))

private lemma mem_lowerOptSet_wellPosedExample_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ lowerOptSet wellPosedExampleSet wellPosedExampleG ↔ 1 ≤ x 0 ∧ x 0 ≤ 3 ∧ x 1 = 0 := by
  rw [mem_lowerOptSet_iff, lowerOptVal_wellPosedExample, mem_wellPosedExampleSet_iff,
    wellPosedExampleG_apply, sq_eq_zero_iff]
  exact ⟨fun ⟨⟨hx0a, hx0b, _, _⟩, hx1⟩ ↦ ⟨hx0a, hx0b, hx1⟩,
    fun ⟨hx0a, hx0b, hx1⟩ ↦ ⟨⟨hx0a, hx0b, by simp [hx1], by simp [hx1]⟩, hx1⟩⟩

private lemma bilevelOptVal_wellPosedExample :
    bilevelOptVal wellPosedExampleSet wellPosedExampleF wellPosedExampleG = 0 := by
  rw [bilevelOptVal_def]
  have hmem : mkVec2 2 0 ∈ lowerOptSet wellPosedExampleSet wellPosedExampleG :=
    mem_lowerOptSet_wellPosedExample_iff.mpr (by simp; norm_num)
  have hnn : ∀ r ∈ wellPosedExampleF '' lowerOptSet wellPosedExampleSet wellPosedExampleG,
      0 ≤ r := by
    rintro _ ⟨x, hx, rfl⟩; rcases mem_lowerOptSet_wellPosedExample_iff.mp hx with ⟨_, _, hx1⟩
    simp [hx1, sq_nonneg]
  exact le_antisymm (csInf_le ⟨0, hnn⟩ ⟨mkVec2 2 0, hmem, by simp⟩)
    (le_csInf ⟨_, ⟨mkVec2 2 0, hmem, rfl⟩⟩ hnn)

private lemma mem_bilevelOptSet_wellPosedExample_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ bilevelOptSet wellPosedExampleSet wellPosedExampleF wellPosedExampleG ↔
      x 0 = 2 ∧ x 1 = 0 := by
  rw [mem_bilevelOptSet_iff, bilevelOptVal_wellPosedExample, mem_lowerOptSet_wellPosedExample_iff,
    wellPosedExampleF_apply]
  refine ⟨fun ⟨⟨_, _, hx1⟩, hf⟩ ↦ ?_, fun ⟨hx0, hx1⟩ ↦ ⟨⟨by linarith, by linarith, hx1⟩,
    by simp [hx0, hx1]⟩⟩
  rw [hx1, add_zero, sq_eq_zero_iff, sub_eq_zero] at hf; exact ⟨hf, hx1⟩

private lemma quad_convex_le {u v a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := by
  have hdiff : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
    calc a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2
        = a * (a + b) * u ^ 2 + b * (a + b) * v ^ 2 - (a * u + b * v) ^ 2 := by
            rw [hab, mul_one, mul_one]
      _ = a * b * (u - v) ^ 2 := by ring
  have hnn : 0 ≤ a * b * (u - v) ^ 2 := by positivity
  linarith

private lemma isBilevelSolvable_wellPosedExample :
    IsBilevelSolvable wellPosedExampleSet wellPosedExampleF wellPosedExampleG where
  isClosed_X := (isClosed_le continuous_const (continuous_coord2 0)).inter
    ((isClosed_le (continuous_coord2 0) continuous_const).inter
      ((isClosed_le continuous_const (continuous_coord2 1)).inter
        (isClosed_le (continuous_coord2 1) continuous_const)))
  convex_X := convex_wellPosedExampleSet
  convexOn_f := by
    refine ⟨convex_wellPosedExampleSet, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [wellPosedExampleF_apply, smul_eq_mul]
    change (a * x 0 + b * y 0 - 2) ^ 2 + (a * x 1 + b * y 1) ≤
      a * ((x 0 - 2) ^ 2 + x 1) + b * ((y 0 - 2) ^ 2 + y 1)
    have hlin : a * x 0 + b * y 0 - 2 = a * (x 0 - 2) + b * (y 0 - 2) := by
      calc a * x 0 + b * y 0 - 2 = a * x 0 + b * y 0 - 2 * (a + b) := by rw [hab, mul_one]
        _ = a * (x 0 - 2) + b * (y 0 - 2) := by ring
    have hq := quad_convex_le (u := x 0 - 2) (v := y 0 - 2) ha hb hab
    rw [hlin]; linarith
  convexOn_g := by
    refine ⟨convex_wellPosedExampleSet, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [wellPosedExampleG_apply, smul_eq_mul]
    exact quad_convex_le (u := x 1) (v := y 1) ha hb hab
  bddBelow_g := ⟨0, by rintro _ ⟨x, _, rfl⟩; exact sq_nonneg (x 1)⟩
  nonempty_lowerOptSet :=
    ⟨mkVec2 2 0, mem_lowerOptSet_wellPosedExample_iff.mpr (by simp; norm_num)⟩
  isClosed_lowerOptSet := by
    rw [show lowerOptSet wellPosedExampleSet wellPosedExampleG =
      {x : EuclideanSpace ℝ (Fin 2) | 1 ≤ x 0 ∧ x 0 ≤ 3 ∧ x 1 = 0} from
      Set.ext fun _ ↦ mem_lowerOptSet_wellPosedExample_iff]
    exact (isClosed_le continuous_const (continuous_coord2 0)).inter
      ((isClosed_le (continuous_coord2 0) continuous_const).inter
        (isClosed_eq (continuous_coord2 1) continuous_const))
  bddBelow_f := ⟨0, by
    rintro _ ⟨x, hx, rfl⟩; rcases mem_lowerOptSet_wellPosedExample_iff.mp hx with ⟨_, _, hx1⟩
    simp [hx1, sq_nonneg]⟩
  nonempty_bilevelOptSet := ⟨mkVec2 2 0, mem_bilevelOptSet_wellPosedExample_iff.mpr (by simp)⟩
  isClosed_bilevelOptSet := by
    rw [show bilevelOptSet wellPosedExampleSet wellPosedExampleF wellPosedExampleG =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 = 2 ∧ x 1 = 0} from
      Set.ext fun _ ↦ mem_bilevelOptSet_wellPosedExample_iff]
    exact (isClosed_eq (continuous_coord2 0) continuous_const).inter
      (isClosed_eq (continuous_coord2 1) continuous_const)

/-- Unconditional non-degenerate joint-hypothesis witness on `EuclideanSpace ℝ (Fin 2)`
simultaneously satisfying `IsBilevelSolvable`, `HasProximityCondition`, Fréchet
differentiability (`HasFDerivAt` and `HasFDerivWithinAt`) at a nonzero bilevel optimal
solution $x^* = (2, 0)$, lower semicontinuity, `HasCompactOptimalSet`, `HasStrongDuality`, and
all three Levitin-Polyak well-posedness conditions. -/
theorem exists_wellPosed_bilevel_instance :
    IsBilevelSolvable wellPosedExampleSet wellPosedExampleF wellPosedExampleG ∧
      HasProximityCondition wellPosedExampleSet wellPosedExampleG ∧
      (∃ xStar ∈ bilevelOptSet wellPosedExampleSet wellPosedExampleF wellPosedExampleG,
        xStar ≠ 0 ∧ ∃ f' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
          HasFDerivAt wellPosedExampleF f' xStar ∧
          HasFDerivWithinAt wellPosedExampleF f' wellPosedExampleSet xStar) ∧
      LowerSemicontinuousOn wellPosedExampleF wellPosedExampleSet ∧
      LowerSemicontinuousOn wellPosedExampleG wellPosedExampleSet ∧
      HasCompactOptimalSet wellPosedExampleSet wellPosedExampleF wellPosedExampleG ∧
      HasStrongDuality wellPosedExampleSet wellPosedExampleF wellPosedExampleG ∧
      IsLPWellPosed wellPosedExampleSet wellPosedExampleF wellPosedExampleG ∧
      IsGeneralizedLPWellPosed wellPosedExampleSet wellPosedExampleF wellPosedExampleG ∧
      IsStrongGeneralizedLPWellPosed wellPosedExampleSet wellPosedExampleF wellPosedExampleG := by
  have hsolv := isBilevelSolvable_wellPosedExample
  have hcompX : IsCompact wellPosedExampleSet := by
    refine Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨hsolv.isClosed_X, isBounded_iff_forall_norm_le.mpr ⟨5, fun x hx ↦ ?_⟩⟩
    rcases mem_wellPosedExampleSet_iff.mp hx with ⟨hx0a, hx0b, hx1a, hx1b⟩
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.sqrt_le_iff]
    have ha0 : |x 0| ≤ 3 := abs_le.mpr ⟨by linarith, hx0b⟩
    have ha1 : |x 1| ≤ 2 := abs_le.mpr ⟨by linarith, hx1b⟩
    exact ⟨by norm_num, by nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]⟩
  have hcomp_opt : HasCompactOptimalSet wellPosedExampleSet wellPosedExampleF wellPosedExampleG :=
    (hasCompactOptimalSet_def _ _ _).mpr
      (hcompX.of_isClosed_subset hsolv.isClosed_bilevelOptSet bilevelOptSet_subset)
  have h0_diff : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0).differentiable
  have h1_diff : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1).differentiable
  have hf_diff : Differentiable ℝ wellPosedExampleF := by
    rw [show wellPosedExampleF = fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 - 2) * (x 0 - 2) + x 1
      by ext x; simp [sq]]
    exact ((h0_diff.sub (differentiable_const 2)).mul
      (h0_diff.sub (differentiable_const 2))).add h1_diff
  have hf_lsc : LowerSemicontinuousOn wellPosedExampleF wellPosedExampleSet :=
    hf_diff.continuous.continuousOn.lowerSemicontinuousOn
  have hg_lsc : LowerSemicontinuousOn wellPosedExampleG wellPosedExampleSet :=
    ((continuous_coord2 1).pow 2).continuousOn.lowerSemicontinuousOn
  have hprox : HasProximityCondition wellPosedExampleSet wellPosedExampleG := by
    rw [hasProximityCondition_def, lowerOptVal_wellPosedExample]
    intro x hxX hgx
    have hle : ∀ t : ℕ,
        Metric.infDist (x t) (lowerOptSet wellPosedExampleSet wellPosedExampleG) ≤
          Real.sqrt (wellPosedExampleG (x t)) := fun t ↦ by
      rcases mem_wellPosedExampleSet_iff.mp (hxX t) with ⟨hx0a, hx0b, _, _⟩
      have hdist : dist (x t) (mkVec2 (x t 0) 0) = |x t 1| := by
        rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.sqrt_sq_eq_abs]
      calc Metric.infDist (x t) (lowerOptSet wellPosedExampleSet wellPosedExampleG)
          ≤ dist (x t) (mkVec2 (x t 0) 0) := Metric.infDist_le_dist_of_mem
              (mem_lowerOptSet_wellPosedExample_iff.mpr ⟨hx0a, hx0b, rfl⟩)
        _ = |x t 1| := hdist
        _ = Real.sqrt (wellPosedExampleG (x t)) := (Real.sqrt_sq_eq_abs (x t 1)).symm
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hgx)
      (fun _ ↦ Metric.infDist_nonneg) hle
  have hxStar_ne : mkVec2 2 0 ≠ 0 := fun hzero ↦ by
    have hcoord := congrFun (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z : Fin 2 → ℝ)) hzero) 0
    simp at hcoord
  have hf_at := (hf_diff (mkVec2 2 0)).hasFDerivAt
  have heq_equiv := compactOptimalSet_equivalence hsolv hf_lsc hg_lsc
  have hlp : IsLPWellPosed wellPosedExampleSet wellPosedExampleF wellPosedExampleG := by
    rw [isLPWellPosed_def]
    intro x hxX hdist_g hfx
    rcases hcompX.tendsto_subseq hxX with ⟨xBar, hxBarX, φ, hφ, hxBar_lim⟩
    have hdist_zero :
        Metric.infDist xBar (lowerOptSet wellPosedExampleSet wellPosedExampleG) = 0 :=
      tendsto_nhds_unique ((Metric.continuous_infDist_pt
        (lowerOptSet wellPosedExampleSet wellPosedExampleG)).continuousAt.tendsto.comp hxBar_lim)
        (hdist_g.comp hφ.tendsto_atTop)
    have hfxBar : wellPosedExampleF xBar =
        bilevelOptVal wellPosedExampleSet wellPosedExampleF wellPosedExampleG :=
      tendsto_nhds_unique (hf_diff.continuous.continuousAt.tendsto.comp hxBar_lim)
        (hfx.comp hφ.tendsto_atTop)
    exact ⟨φ, hφ, xBar, mem_bilevelOptSet_iff.mpr
      ⟨(hsolv.isClosed_lowerOptSet.mem_iff_infDist_zero hsolv.nonempty_lowerOptSet).mpr
        hdist_zero, hfxBar⟩, hxBar_lim⟩
  exact ⟨hsolv, hprox, ⟨mkVec2 2 0, mem_bilevelOptSet_wellPosedExample_iff.mpr (by simp),
      hxStar_ne, _, hf_at, hf_at.hasFDerivWithinAt⟩,
    hf_lsc, hg_lsc, hcomp_opt,
    hasStrongDuality_of_hasCompactOptimalSet hsolv hf_lsc hg_lsc hcomp_opt,
    hlp, heq_equiv.1.mp hcomp_opt, heq_equiv.2.1.mp (heq_equiv.1.mp hcomp_opt)⟩

end JointNonVacuityWitness

end Papers.arxiv_2509_18304
