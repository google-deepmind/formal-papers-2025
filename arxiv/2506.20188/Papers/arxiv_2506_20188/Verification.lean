module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew W. Scroggs, Pablo D. Brubeck,
   Joseph P. Dean, Jørgen S. Dokken, India Marsden, "DefElement: an encyclopedia of finite
   element definitions", arXiv:2506.20188, https://arxiv.org/abs/2506.20188. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_20188.ReferenceCells
public import Papers.arxiv_2506_20188.Traces

import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Controlled-Trace Equivalence, Variant Verification, and Faithful Trace Measures

This module formalizes the trace-equivalence lemmas, main element-variant verification criterion,
and concrete faithful `L²` trace measures from `arXiv:2506.20188` under standard Lean axioms:
equivalence between equal uncontrolled traces, equal controlled traces, and equal closure DOF
spans; recovery of closure functional-set equivalence from controlled traces; the main verification
theorem showing that equal uncontrolled trace spaces across all sub-entities imply element
variants; and faithful Dirac and Lebesgue `L²` trace measures on reference cells and sub-entities.

## Main declarations

* `Papers.arxiv_2506_20188.forall_closureDofIndices_eq_zero_iff`,
  `Papers.arxiv_2506_20188.uncontrolledTrace_eq_of_closureDofSpan_eq`: annihilator
  characterization of closure DOF kernels and equality of uncontrolled traces from equal closure
  DOF spans.
* `Papers.arxiv_2506_20188.controlledTrace_eq_of_uncontrolledTrace_eq`,
  `Papers.arxiv_2506_20188.uncontrolledTrace_eq_of_controlledTrace_eq`,
  `Papers.arxiv_2506_20188.closureDofSpan_eq_of_controlledTrace_eq`,
  `Papers.arxiv_2506_20188.areEquivalentSameEntity_closure_of_controlledTrace_eq`: equivalence of
  uncontrolled traces, controlled traces, closure DOF spans, and closure functional sets.
* `Papers.arxiv_2506_20188.exists_finset_eq_zero_of_forall_eval_zero`,
  `Papers.arxiv_2506_20188.isFaithfulTraceMeasure_finsetDirac`,
  `Papers.arxiv_2506_20188.closureDofSpan_eq_of_uncontrolledTrace_eq`,
  `Papers.arxiv_2506_20188.uncontrolledTrace_eq_iff_closureDofSpan_eq`,
  `Papers.arxiv_2506_20188.isVariantDual_of_uncontrolledTrace_eq`,
  `Papers.arxiv_2506_20188.isVariant_of_uncontrolledTrace_eq`: empirical separating Dirac
  measures and the main uncontrolled-trace variant verification theorems.
* `Papers.arxiv_2506_20188.isFaithfulTraceMeasure_dirac_of_forall_eq`,
  `Papers.arxiv_2506_20188.isFaithfulTraceMeasure_dirac_singleton`,
  `Papers.arxiv_2506_20188.isFaithfulTraceMeasure_volume_of_convex_compact`,
  `Papers.arxiv_2506_20188.exists_nontrivial_traces_and_faithful_measures`: concrete faithful
  `L²` trace measures on vertices and compact convex sub-entities with nonempty interior, together
  with a joint non-vacuity witness on `intervalCell`.

## Source correspondence

* `main.tex` (`arXiv:2506.20188`, Section 3):
  * : `isFaithfulTraceMeasure_finsetDirac`,
    `isFaithfulTraceMeasure_dirac_singleton`, `isFaithfulTraceMeasure_volume_of_convex_compact`,
    `exists_nontrivial_traces_and_faithful_measures`
  * : `controlledTrace_eq_of_uncontrolledTrace_eq`,
    `uncontrolledTrace_eq_of_controlledTrace_eq`
  * : `closureDofSpan_eq_of_controlledTrace_eq`,
    `areEquivalentSameEntity_closure_of_controlledTrace_eq`,
    `uncontrolledTrace_eq_of_closureDofSpan_eq`, `uncontrolledTrace_eq_iff_closureDofSpan_eq`
  * : `isVariantDual_of_uncontrolledTrace_eq`,
    `isVariant_of_uncontrolledTrace_eq`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_20188

open MeasureTheory
open scoped InnerProductSpace Matrix

attribute [local instance] PolytopeCell.entityFintype PolytopeCell.entityDecEq
attribute [local instance] EmbeddedPolytopeCell.entityFintype EmbeddedPolytopeCell.entityDecEq
/-! ### 1. Closure DOF Spans and Uncontrolled Traces -/

section ClosureSpanAndUncontrolled

variable {d : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W]
  {cell : PolytopeCell d} {space : Submodule ℝ ((Fin d → ℝ) → W)}

/-- A shape function `p ∈ space` is annihilated by every closure DOF `l_i ∈ L|_{cl(e)}` if and
only if it is annihilated by every linear functional in `L.closureDofSpan e`. -/
theorem forall_closureDofIndices_eq_zero_iff (L : CiarletDualBasis cell space)
    (e : cell.Entity) (p : space) :
    (∀ i ∈ L.closureDofIndices e, L.dofs i p = 0) ↔ ∀ φ ∈ L.closureDofSpan e, φ p = 0 := by
  constructor
  · intro hp φ hφ
    rw [L.closureDofSpan_def e] at hφ
    refine Submodule.span_induction ?_ rfl
      (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun _ _ _ h₁ ↦ by simp [h₁]) hφ
    rintro _ ⟨i, hi, rfl⟩
    exact hp i hi
  · intro hφ i hi
    exact hφ (L.dofs i) (by
      rw [L.closureDofSpan_def e]
      exact Submodule.subset_span ⟨i, hi, rfl⟩)

/-- **Equal closure DOF spans imply equal uncontrolled traces**: if two Ciarlet dual bases `L₁` and
`L₂` on the same reference cell and local function space satisfy
`L₁.closureDofSpan e = L₂.closureDofSpan e`, then
`uncontrolledTrace L₁ e = uncontrolledTrace L₂ e`. -/
theorem uncontrolledTrace_eq_of_closureDofSpan_eq (L₁ L₂ : CiarletDualBasis cell space)
    (e : cell.Entity) (h : L₁.closureDofSpan e = L₂.closureDofSpan e) :
    uncontrolledTrace L₁ e = uncontrolledTrace L₂ e := by
  ext f
  simp only [mem_uncontrolledTrace_iff, forall_closureDofIndices_eq_zero_iff, h]

end ClosureSpanAndUncontrolled

/-! ### 2. Controlled-Trace Equivalence and Variant Verification -/

section Verification

variable {d : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {cell : PolytopeCell d} {space : Submodule ℝ ((Fin d → ℝ) → W)}

/-- **Equal uncontrolled traces imply equal controlled traces**: if
`γ^⊥(V, E, L₁) = γ^⊥(V, E, L₂)`, then `γ^∥(V, E, L₁) = γ^∥(V, E, L₂)`. -/
theorem controlledTrace_eq_of_uncontrolledTrace_eq (L₁ L₂ : CiarletDualBasis cell space)
    (e : cell.Entity) (μ : Measure (cell.entitySet e))
    (h : uncontrolledTrace L₁ e = uncontrolledTrace L₂ e) :
    controlledTrace L₁ e μ = controlledTrace L₂ e μ := by
  ext f
  simp only [mem_controlledTrace_iff, h]

/-- **Converse via `γ^⊥ = [γ^∥]^⊥`**: for a faithful trace measure `μ`,
`γ^∥(V, E, L₁) = γ^∥(V, E, L₂)` implies `γ^⊥(V, E, L₁) = γ^⊥(V, E, L₂)`. -/
theorem uncontrolledTrace_eq_of_controlledTrace_eq (L₁ L₂ : CiarletDualBasis cell space)
    (e : cell.Entity) (μ : Measure (cell.entitySet e))
    [IsFaithfulTraceMeasure (traceSpace space (cell.entitySet e)) μ]
    (h : controlledTrace L₁ e μ = controlledTrace L₂ e μ) :
    uncontrolledTrace L₁ e = uncontrolledTrace L₂ e := by
  ext f
  simp only [mem_uncontrolledTrace_iff_traceInner_eq_zero (μ := μ), h]

private lemma closureDofSpan_le_of_controlledTrace_eq (L₁ L₂ : CiarletDualBasis cell space)
    (e : cell.Entity) (μ : Measure (cell.entitySet e))
    [IsFaithfulTraceMeasure (traceSpace space (cell.entitySet e)) μ]
    (h : controlledTrace L₁ e μ = controlledTrace L₂ e μ) :
    L₁.closureDofSpan e ≤ L₂.closureDofSpan e := by
  have hunc : uncontrolledTrace L₁ e = uncontrolledTrace L₂ e :=
    uncontrolledTrace_eq_of_controlledTrace_eq L₁ L₂ e μ h
  rw [L₁.closureDofSpan_def e, Submodule.span_le]
  rintro _ ⟨j, hj, rfl⟩
  let j₁ : L₁.closureDofIndices e := ⟨j, hj⟩
  let b₂ := controlledTraceBasis L₂ e μ
  let coeff : L₂.closureDofIndices e → ℝ := fun i ↦
    entityClosureDof L₁ e j₁
      ⟨(b₂ i : cell.entitySet e → W), controlledTrace_le_traceSpace L₂ e μ (b₂ i).2⟩
  have hfun : L₁.dofs j = ∑ i : L₂.closureDofIndices e, coeff i • L₂.dofs i.1 := by
    ext v
    let f : traceSpace space (cell.entitySet e) := toTraceSpace space (cell.entitySet e) v
    let fpar₂ : controlledTrace L₂ e μ := traceProj L₂ e μ f
    let fperp₂ : traceSpace space (cell.entitySet e) := f - traceProjVal L₂ e μ f
    have hfperp_unc₂ : fperp₂.1 ∈ uncontrolledTrace L₂ e :=
      sub_traceProj_mem_uncontrolledTrace L₂ e μ f
    have hproj_eq : entityClosureDof L₁ e j₁ f =
        entityClosureDof L₁ e j₁ (traceProjVal L₂ e μ f) := by
      have hz := entityClosureDof_eq_zero_of_mem_uncontrolledTrace L₁ e j₁ (hunc ▸ hfperp_unc₂)
      dsimp only [fperp₂] at hz
      rwa [map_sub, sub_eq_zero] at hz
    have hexp_fpar : fpar₂ = ∑ i : L₂.closureDofIndices e, b₂.repr fpar₂ i • b₂ i :=
      (b₂.sum_repr fpar₂).symm
    have hrepr : ∀ i : L₂.closureDofIndices e, b₂.repr fpar₂ i = L₂.dofs i.1 v := by
      intro i
      have hsum_val : traceProjVal L₂ e μ f =
          ∑ k : L₂.closureDofIndices e,
            b₂.repr fpar₂ k • traceProjVal L₂ e μ (basisFunTrace L₂ e k.1) := by
        ext x
        have hval := congrArg (fun y : controlledTrace L₂ e μ ↦ y.1 x) hexp_fpar
        change (fpar₂ : cell.entitySet e → W) x = _
        rw [hval, Submodule.coe_sum, Submodule.coe_sum]
        simp only [Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, coe_traceProjVal, b₂,
          controlledTraceBasis_apply]
      have hev := congrArg (entityClosureDof L₂ e i) hsum_val
      simp only [map_sum, map_smul, smul_eq_mul, entityClosureDof_traceProj] at hev
      have hev_left : entityClosureDof L₂ e i (traceProjVal L₂ e μ f) = L₂.dofs i.1 v := by
        have hzero₂ := entityClosureDof_eq_zero_of_mem_uncontrolledTrace L₂ e i hfperp_unc₂
        dsimp only [fperp₂] at hzero₂
        rw [map_sub, sub_eq_zero] at hzero₂
        rw [← hzero₂]
        exact entityClosureDof_apply_restrict L₂ e i v
      rw [hev_left, Finset.sum_eq_single i] at hev
      · simpa using hev.symm
      · intro k _ hki; simp [hki.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hval_proj : traceProjVal L₂ e μ f =
        ∑ i : L₂.closureDofIndices e, L₂.dofs i.1 v •
          (⟨(b₂ i : cell.entitySet e → W),
            controlledTrace_le_traceSpace L₂ e μ (b₂ i).2⟩ :
              traceSpace space (cell.entitySet e)) := by
      ext x
      have hval := congrArg (fun y : controlledTrace L₂ e μ ↦ y.1 x) hexp_fpar
      change (fpar₂ : cell.entitySet e → W) x = _
      rw [hval, Submodule.coe_sum, Submodule.coe_sum]
      simp only [Finset.sum_apply, SetLike.val_smul, Pi.smul_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hrepr i]
    calc
      L₁.dofs j v = entityClosureDof L₁ e j₁ f :=
        (entityClosureDof_apply_restrict L₁ e j₁ v).symm
      _ = entityClosureDof L₁ e j₁ (traceProjVal L₂ e μ f) := hproj_eq
      _ = ∑ i : L₂.closureDofIndices e, L₂.dofs i.1 v * coeff i := by
        rw [hval_proj, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
      _ = (∑ i : L₂.closureDofIndices e, coeff i • L₂.dofs i.1) v := by
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hfun, L₂.closureDofSpan_def e]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.1, i.2, rfl⟩)

/-- **Equal controlled traces imply equal closure DOF spans**:
if `γ^∥(V, E, L₁) = γ^∥(V, E, L₂)` for a faithful trace measure `μ`, then
`L₁.closureDofSpan e = L₂.closureDofSpan e`. -/
theorem closureDofSpan_eq_of_controlledTrace_eq (L₁ L₂ : CiarletDualBasis cell space)
    (e : cell.Entity) (μ : Measure (cell.entitySet e))
    [IsFaithfulTraceMeasure (traceSpace space (cell.entitySet e)) μ]
    (h : controlledTrace L₁ e μ = controlledTrace L₂ e μ) :
    L₁.closureDofSpan e = L₂.closureDofSpan e :=
  le_antisymm
    (closureDofSpan_le_of_controlledTrace_eq L₁ L₂ e μ h)
    (closureDofSpan_le_of_controlledTrace_eq L₂ L₁ e μ h.symm)

/-- **Equal controlled traces imply equivalent closure functional sets**:
if `γ^∥(V, E, L₁) = γ^∥(V, E, L₂)` for a faithful trace measure `μ`, then `L₁|_{cl(E)}` and
`L₂|_{cl(E)}` are equivalent sets of functionals. -/
theorem areEquivalentSameEntity_closure_of_controlledTrace_eq
    (L₁ L₂ : CiarletDualBasis cell space)
    (e : cell.Entity) (μ : Measure (cell.entitySet e))
    [IsFaithfulTraceMeasure (traceSpace space (cell.entitySet e)) μ]
    (h : controlledTrace L₁ e μ = controlledTrace L₂ e μ) :
    AreEquivalentSameEntity L₁ L₂ (L₁.closureDofIndices e) (L₂.closureDofIndices e) :=
  areEquivalentSameEntity_of_span_eq L₁ L₂ _ _
    (closureDofSpan_eq_of_controlledTrace_eq L₁ L₂ e μ h)

private lemma exists_finset_eq_zero_of_forall_eval_zero_aux {E V : Type*}
    [AddCommGroup V] [Module ℝ V] :
    ∀ (k : ℕ) (U : Submodule ℝ (E → V)), [Module.Finite ℝ U] → Module.finrank ℝ U ≤ k →
      ∃ S : Finset E, ∀ f ∈ U, (∀ x ∈ S, f x = 0) → f = 0 := by
  intro k
  induction k with
  | zero =>
    intro U _ hfin
    refine ⟨∅, fun f hf _ ↦ ?_⟩
    have h0 : Module.finrank ℝ U = 0 := Nat.eq_zero_of_le_zero hfin
    have hsub : Subsingleton U := (Module.finrank_zero_iff (R := ℝ) (M := U)).mp h0
    exact congrArg Subtype.val (Subsingleton.elim (⟨f, hf⟩ : U) 0)
  | succ k ih =>
    intro U _ hfin
    classical
    by_cases hex : ∃ (x : E) (f : E → V), f ∈ U ∧ f x ≠ 0
    · rcases hex with ⟨x, f₀, hf₀U, hf₀x⟩
      let U' : Submodule ℝ (E → V) := U ⊓ LinearMap.ker (LinearMap.proj x)
      have hU'le : U' ≤ U := inf_le_left
      have hU'lt : U' < U := lt_of_le_of_ne hU'le fun heq ↦ hf₀x (heq ▸ hf₀U).2
      have _ : Module.Finite ℝ U' :=
        Module.Finite.of_injective (Submodule.inclusion hU'le) (Submodule.inclusion_injective hU'le)
      have hlt_rank : Module.finrank ℝ U' < Module.finrank ℝ U :=
        Submodule.finrank_lt_finrank_of_lt hU'lt
      rcases ih U' (by omega) with ⟨S', hS'⟩
      refine ⟨insert x S', fun f hfU hfS ↦ ?_⟩
      exact hS' f ⟨hfU, hfS x (Finset.mem_insert_self x S')⟩
        fun y hy ↦ hfS y (Finset.mem_insert_of_mem hy)
    · push Not at hex
      exact ⟨∅, fun f hf _ ↦ funext fun x ↦ hex x f hf⟩

/-- Any finite-dimensional subspace `U ≤ (E → V)` is separated by finitely many evaluation points
`S : Finset E`. -/
theorem exists_finset_eq_zero_of_forall_eval_zero {E V : Type*}
    [AddCommGroup V] [Module ℝ V] (U : Submodule ℝ (E → V)) [Module.Finite ℝ U] :
    ∃ S : Finset E, ∀ f ∈ U, (∀ x ∈ S, f x = 0) → f = 0 :=
  exists_finset_eq_zero_of_forall_eval_zero_aux (Module.finrank ℝ U) U le_rfl

/-- An empirical Dirac sum `∑ x ∈ S, Measure.dirac x` over a `U`-separating finite subset
`S : Finset E` is a faithful `L²` trace measure on `U`. -/
theorem isFaithfulTraceMeasure_finsetDirac {E : Set (Fin d → ℝ)}
    (U : Submodule ℝ (E → W)) (S : Finset E)
    (hsep : ∀ f ∈ U, (∀ x ∈ S, f x = 0) → f = 0) :
    IsFaithfulTraceMeasure U (∑ x ∈ S, Measure.dirac x) where
  integrable_inner _ _ _ _ :=
    integrable_finsetSum_measure.mpr fun _ _ ↦ integrable_dirac (by simp)
  eq_zero_of_integral_norm_sq_eq_zero f hf hint := by
    have hint_sum : ∑ x ∈ S, ‖f x‖ ^ 2 = 0 := by
      rw [integral_finsetSum_measure (fun _ _ ↦ integrable_dirac (by simp))] at hint
      simpa [integral_dirac] using hint
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hint_sum
    exact hsep f hf fun x hx ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp (hint_sum x hx))

/-- Equal uncontrolled traces on a sub-entity `e` imply equal closure DOF spans on `e` without
requiring an external measure choice. -/
theorem closureDofSpan_eq_of_uncontrolledTrace_eq (L₁ L₂ : CiarletDualBasis cell space)
    (e : cell.Entity) (h : uncontrolledTrace L₁ e = uncontrolledTrace L₂ e) :
    L₁.closureDofSpan e = L₂.closureDofSpan e := by
  have _ : Module.Finite ℝ (traceSpace space (cell.entitySet e)) :=
    finite_traceSpace L₁ (cell.entitySet e)
  obtain ⟨S, hsep⟩ :=
    exists_finset_eq_zero_of_forall_eval_zero (traceSpace space (cell.entitySet e))
  let μ : Measure (cell.entitySet e) := ∑ x ∈ S, Measure.dirac x
  have _ : IsFaithfulTraceMeasure (traceSpace space (cell.entitySet e)) μ :=
    isFaithfulTraceMeasure_finsetDirac (traceSpace space (cell.entitySet e)) S hsep
  exact closureDofSpan_eq_of_controlledTrace_eq L₁ L₂ e μ
    (controlledTrace_eq_of_uncontrolledTrace_eq L₁ L₂ e μ h)

/-- On any sub-entity `e`, `L₁` and `L₂` have equal uncontrolled trace spaces if and only if they
have equal closure DOF spans. -/
theorem uncontrolledTrace_eq_iff_closureDofSpan_eq (L₁ L₂ : CiarletDualBasis cell space)
    (e : cell.Entity) :
    uncontrolledTrace L₁ e = uncontrolledTrace L₂ e ↔
      L₁.closureDofSpan e = L₂.closureDofSpan e :=
  ⟨closureDofSpan_eq_of_uncontrolledTrace_eq L₁ L₂ e,
   uncontrolledTrace_eq_of_closureDofSpan_eq L₁ L₂ e⟩

/-- **Uncontrolled-trace variant verification**: if two Ciarlet dual bases `L₁` and `L₂` of the
same reference cell and local function space have equal uncontrolled trace spaces on every
sub-entity `e`, then `L₁` and `L₂` are variants of each other (`IsVariantDual L₁ L₂`). -/
theorem isVariantDual_of_uncontrolledTrace_eq (L₁ L₂ : CiarletDualBasis cell space)
    (h : ∀ e : cell.Entity, uncontrolledTrace L₁ e = uncontrolledTrace L₂ e) :
    IsVariantDual L₁ L₂ :=
  isVariantDual_of_closureDofSpan_eq L₁ L₂ fun e ↦
    closureDofSpan_eq_of_uncontrolledTrace_eq L₁ L₂ e (h e)

/-- If two Ciarlet finite elements `E₁` and `E₂` share the same reference cell and local function
space and have equal uncontrolled trace spaces on every sub-entity, then `E₂` is a variant of
`E₁`. -/
theorem isVariant_of_uncontrolledTrace_eq {E₁ E₂ : CiarletElement d W}
    (hc : E₁.cell = E₂.cell) (hs : E₁.space = E₂.space)
    (h : ∀ e : E₂.cell.Entity,
      uncontrolledTrace (hc ▸ hs ▸ E₁.dual) e = uncontrolledTrace E₂.dual e) :
    IsVariant E₁ E₂ :=
  ⟨hc, hs, isVariantDual_of_uncontrolledTrace_eq (hc ▸ hs ▸ E₁.dual) E₂.dual h⟩

end Verification

/-! ### 3. Concrete Faithful `L²` Measures and Non-Vacuity Witnesses -/

section ConcreteMeasuresAndWitnesses

variable {d : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- On any sub-entity `E` consisting of a single point `v ∈ E` (`∀ y ∈ E, y = v`), the Dirac
measure at `⟨v, hv⟩` is a faithful `L²` trace measure for every subspace `U ≤ (E → W)`. -/
theorem isFaithfulTraceMeasure_dirac_of_forall_eq {E : Set (Fin d → ℝ)} {v : Fin d → ℝ}
    (hv : v ∈ E) (huniq : ∀ y ∈ E, y = v) (U : Submodule ℝ (E → W)) :
    IsFaithfulTraceMeasure U (Measure.dirac (⟨v, hv⟩ : E)) where
  integrable_inner _ _ _ _ := integrable_dirac (by simp)
  eq_zero_of_integral_norm_sq_eq_zero f _ hint := by
    rw [integral_dirac] at hint
    have hfx : f ⟨v, hv⟩ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hint)
    ext ⟨y, hy⟩
    have hy' : (⟨y, hy⟩ : E) = ⟨v, hv⟩ := Subtype.ext (huniq y hy)
    rw [hy', hfx]
    rfl

/-- On a vertex / singleton sub-entity `{v}`, the Dirac measure at the unique point is a faithful
`L²` trace measure for every subspace `U ≤ ({v} → W)`. -/
theorem isFaithfulTraceMeasure_dirac_singleton {v : Fin d → ℝ}
    (U : Submodule ℝ (({v} : Set (Fin d → ℝ)) → W)) :
    IsFaithfulTraceMeasure U (Measure.dirac (⟨v, rfl⟩ : ({v} : Set (Fin d → ℝ)))) :=
  isFaithfulTraceMeasure_dirac_of_forall_eq rfl (fun _ hy ↦ Set.mem_singleton_iff.mp hy) U

/-- On any compact convex set `E ⊆ ℝ^d` with nonempty interior (such as the DefElement reference
cells `refInterval`, `refTriangle`, `refQuadrilateral`, `refTetrahedron`, `refHexahedron`,
`refPrism`, `refPyramid`), the restricted Lebesgue measure `traceMeasureOfAmbient E volume` is a
faithful `L²` trace measure for any subspace `U` of continuous functions on `E`. -/
theorem isFaithfulTraceMeasure_volume_of_convex_compact {E : Set (Fin d → ℝ)}
    (hK : IsCompact E) (hconv : Convex ℝ E) (hne : (interior E).Nonempty)
    (U : Submodule ℝ (E → W)) (hcont : ∀ f ∈ U, Continuous f) :
    IsFaithfulTraceMeasure U (traceMeasureOfAmbient E (volume : Measure (Fin d → ℝ))) := by
  have hE_closed : IsClosed E := hK.isClosed
  have hE_meas : MeasurableSet E := hE_closed.measurableSet
  have hμ_lt_top : traceMeasureOfAmbient E (volume : Measure (Fin d → ℝ)) Set.univ < ⊤ := by
    rw [traceMeasureOfAmbient_def]
    calc
      Measure.comap Subtype.val (volume : Measure (Fin d → ℝ)) Set.univ ≤
          (volume : Measure (Fin d → ℝ)) (Subtype.val '' Set.univ) :=
        Measure.comap_apply_le Subtype.val (volume : Measure (Fin d → ℝ)) nullMeasurableSet_univ
      _ = volume E := by simp
      _ < ⊤ := hK.measure_lt_top
  have _ : IsFiniteMeasure (traceMeasureOfAmbient E (volume : Measure (Fin d → ℝ))) := ⟨hμ_lt_top⟩
  have hcont_int : ∀ φ : E → ℝ, Continuous φ →
      Integrable φ (traceMeasureOfAmbient E (volume : Measure (Fin d → ℝ))) := fun φ hφ ↦ by
    have _ : CompactSpace E := isCompact_iff_compactSpace.mp hK
    exact hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace φ)
  refine ⟨fun f hf g hg ↦ hcont_int _ ((hcont f hf).inner (hcont g hg)), fun f hf hint ↦ ?_⟩
  by_contra hne_f
  have hne_pt : ∃ x₀ : E, f x₀ ≠ 0 := by
    by_contra h0; push Not at h0; exact hne_f (funext h0)
  rcases hne_pt with ⟨x₀, hx₀⟩
  have hV_open : IsOpen { x : E | f x ≠ 0 } :=
    (hcont f hf).isOpen_preimage {0}ᶜ isClosed_singleton.isOpen_compl
  rw [isOpen_induced_iff] at hV_open
  rcases hV_open with ⟨O, hO_open, hVO⟩
  have hx₀O : x₀.1 ∈ O := show x₀ ∈ Subtype.val ⁻¹' O from hVO ▸ hx₀
  have hx₀_cl : x₀.1 ∈ closure (interior E) := by
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior hne, hE_closed.closure_eq]
    exact x₀.2
  obtain ⟨y, hyO, hy_int⟩ := mem_closure_iff.mp hx₀_cl O hO_open hx₀O
  let U₀ : Set (Fin d → ℝ) := O ∩ interior E
  have hU₀_open : IsOpen U₀ := hO_open.inter isOpen_interior
  have hU₀_sub : U₀ ⊆ E := Set.inter_subset_right.trans interior_subset
  have hvol_pos : 0 < (volume : Measure (Fin d → ℝ)) U₀ :=
    hU₀_open.measure_pos volume ⟨y, hyO, hy_int⟩
  have hμ_pos : 0 < traceMeasureOfAmbient E (volume : Measure (Fin d → ℝ))
      (Subtype.val ⁻¹' U₀) := by
    rw [traceMeasureOfAmbient_def, Measure.comap_apply Subtype.val Subtype.coe_injective
      (fun s hs ↦ (MeasurableEmbedding.subtype_coe hE_meas).measurableSet_image.mpr hs)
      _ (hU₀_open.measurableSet.preimage measurable_subtype_coe)]
    have himg : Subtype.val '' (Subtype.val ⁻¹' U₀ : Set E) = U₀ := by
      ext z
      simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨hU₀_sub hz, hz⟩⟩
    rwa [himg]
  have hae : (fun x : E ↦ ‖f x‖ ^ 2) =ᵐ[traceMeasureOfAmbient E
      (volume : Measure (Fin d → ℝ))] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (hcont_int _ ((hcont f hf).norm.pow 2))).mp hint
  have hsub_zero : Subtype.val ⁻¹' U₀ ⊆ { x : E | ¬ (‖f x‖ ^ 2 = 0) } := fun x hx ↦ by
    have hxO : x ∈ Subtype.val ⁻¹' O := hx.1
    rw [hVO] at hxO
    exact mt (fun h ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp h)) hxO
  have hae_meas : traceMeasureOfAmbient E (volume : Measure (Fin d → ℝ))
      { x : E | ¬ (‖f x‖ ^ 2 = 0) } = 0 := hae
  exact absurd (hμ_pos.trans_le ((measure_mono hsub_zero).trans hae_meas.le)) (lt_irrefl 0)

private noncomputable def constVecSpace :
    Submodule ℝ ((Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℝ
    { fun _ ↦ EuclideanSpace.single 0 (1 : ℝ), fun _ ↦ EuclideanSpace.single 1 (1 : ℝ) }

private lemma constVec_apply (p : constVecSpace) (x y : Fin 1 → ℝ) : p.1 x = p.1 y := by
  refine Submodule.span_induction (p := fun q _ ↦ q x = q y) ?_ rfl
    (fun _ _ _ _ hu hv ↦ by simp [hu, hv]) (fun _ _ _ hu ↦ by simp [hu]) p.2
  rintro _ (rfl | rfl) <;> rfl

private lemma zero_mem_intervalCell_v0 : (![0] : Fin 1 → ℝ) ∈ intervalCell.entitySet .v0 := rfl

private noncomputable def mixedVecDualBasis : CiarletDualBasis intervalCell constVecSpace where
  dim := 2
  dofs
    | 0 => { toFun := fun p ↦ p.1 ![0] 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    | 1 => { toFun := fun p ↦ p.1 ![1 / 2] 1, map_add' := fun _ _ ↦ rfl,
             map_smul' := fun _ _ ↦ rfl }
  evalBijective := by
    constructor
    · intro p q hpq
      ext x i
      have h0 := congrFun hpq 0
      have h1 := congrFun hpq 1
      fin_cases i
      · exact (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (constVec_apply p x ![0])).trans
          (h0.trans (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
            (constVec_apply q x ![0])).symm)
      · exact (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1)
            (constVec_apply p x ![1 / 2])).trans
          (h1.trans (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1)
            (constVec_apply q x ![1 / 2])).symm)
    · intro v
      let f : (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 2) :=
        v 0 • (fun _ ↦ EuclideanSpace.single 0 1) + v 1 • (fun _ ↦ EuclideanSpace.single 1 1)
      have hf : f ∈ constVecSpace := Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))
      refine ⟨⟨f, hf⟩, ?_⟩
      ext i
      fin_cases i
      · change v 0 * (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) 0) +
            v 1 * (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) 0) = v 0
        simp [EuclideanSpace.single]
      · change v 0 * (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) 1) +
            v 1 * (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) 1) = v 1
        simp [EuclideanSpace.single]
  entityOf i := if i = 0 then IntervalEntity.v0 else IntervalEntity.cell
  dof_local i p q hpq := by
    fin_cases i
    · exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hpq zero_mem_intervalCell_v0)
    · have hhalf : (![1 / 2] : Fin 1 → ℝ) ∈ intervalCell.entitySet .cell := by
        change (![1 / 2] : Fin 1 → ℝ) ∈ FiniteElement.refInterval
        simp only [FiniteElement.mem_refInterval_iff, Matrix.cons_val_zero]
        norm_num
      exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (hpq hhalf)

/-- Non-vacuity witness: on `intervalCell` with `EuclideanSpace ℝ (Fin 2)`-valued constant fields
and one vertex DOF at `IntervalEntity.v0` plus one interior cell DOF on `IntervalEntity.cell`, the
vertex `v0` has nontrivial uncontrolled trace, nontrivial controlled trace with respect to the
vertex Dirac measure, and `volume` on the full cell is a faithful `L²` trace measure. -/
theorem exists_nontrivial_traces_and_faithful_measures :
    let e0 : intervalCell.Entity := IntervalEntity.v0
    let ec : intervalCell.Entity := IntervalEntity.cell
    let μ0 : Measure (intervalCell.entitySet e0) := Measure.dirac ⟨![0], rfl⟩
    let μc : Measure (intervalCell.entitySet ec) :=
      traceMeasureOfAmbient (intervalCell.entitySet ec) (volume : Measure (Fin 1 → ℝ))
    ∃ (space : Submodule ℝ ((Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 2)))
      (L : CiarletDualBasis intervalCell space),
      IsFaithfulTraceMeasure (traceSpace space (intervalCell.entitySet e0)) μ0 ∧
      IsFaithfulTraceMeasure (traceSpace space (intervalCell.entitySet ec)) μc ∧
      (uncontrolledTrace L e0 ≠ ⊥) ∧
      (controlledTrace L e0 μ0 ≠ ⊥) ∧
      IsVariantDual L L := by
  let e0 : intervalCell.Entity := IntervalEntity.v0
  let ec : intervalCell.Entity := IntervalEntity.cell
  have hμ0 : IsFaithfulTraceMeasure
      (traceSpace constVecSpace (intervalCell.entitySet e0)) (Measure.dirac ⟨![0], rfl⟩) :=
    isFaithfulTraceMeasure_dirac_of_forall_eq rfl
      (fun y hy ↦ funext fun i ↦ by fin_cases i; exact hy) _
  have hK : IsCompact (intervalCell.entitySet ec) := by
    change IsCompact FiniteElement.refInterval
    have hIcc : FiniteElement.refInterval = Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1 := by
      ext x; simp [FiniteElement.mem_refInterval_iff, Pi.le_def]
    rw [hIcc]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hne : (interior (intervalCell.entitySet ec)).Nonempty := by
    refine ⟨![1 / 2], mem_interior.mpr ⟨Set.pi Set.univ fun _ : Fin 1 ↦ Set.Ioo (0 : ℝ) 1,
      fun x hx ↦ ?_, isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo, ?_⟩⟩
    · simp only [Set.mem_pi, Set.mem_univ, Set.mem_Ioo, true_implies] at hx
      change x ∈ FiniteElement.refInterval
      rw [FiniteElement.mem_refInterval_iff]
      exact ⟨(hx 0).1.le, (hx 0).2.le⟩
    · simp only [Set.mem_pi, Set.mem_univ, Set.mem_Ioo, true_implies]
      norm_num
  have hcont : ∀ f ∈ traceSpace constVecSpace (intervalCell.entitySet ec), Continuous f := by
    intro f hf
    rcases mem_traceSpace_iff.mp hf with ⟨p, rfl⟩
    have hconst : (intervalCell.entitySet ec).domRestrict p.1 = fun _ ↦ p.1 ![0] := by
      ext x i
      exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) (constVec_apply p x.1 ![0])
    rw [hconst]
    exact continuous_const
  have hμc : IsFaithfulTraceMeasure
      (traceSpace constVecSpace (intervalCell.entitySet ec))
      (traceMeasureOfAmbient (intervalCell.entitySet ec) (volume : Measure (Fin 1 → ℝ))) :=
    isFaithfulTraceMeasure_volume_of_convex_compact hK convex_refInterval hne _ hcont
  let f1 : (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single 1 1
  have hunc_ne : uncontrolledTrace mixedVecDualBasis e0 ≠ ⊥ := by
    intro heq
    have hmem : (intervalCell.entitySet e0).domRestrict f1 ∈
        uncontrolledTrace mixedVecDualBasis e0 := by
      rw [mem_uncontrolledTrace_iff]
      refine ⟨⟨f1, Submodule.subset_span (Or.inr rfl)⟩, rfl, fun i hi ↦ ?_⟩
      have hi_ent : mixedVecDualBasis.entityOf i ∈ intervalCell.closureSet e0 :=
        (CiarletDualBasis.mem_closureDofIndices_iff mixedVecDualBasis).mp hi
      rcases i with ⟨_ | k, hk⟩
      · change (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = 0
        simp [EuclideanSpace.single]
      · have hk0 : k = 0 := by
          have hdim : mixedVecDualBasis.dim = 2 := rfl
          omega
        subst hk0
        have hi_ent' : IntervalEntity.cell ∈ intervalCell.closureSet IntervalEntity.v0 := hi_ent
        nomatch hi_ent'
    rw [heq, Submodule.mem_bot] at hmem
    have h01 := congrArg (fun g : intervalCell.entitySet e0 → EuclideanSpace ℝ (Fin 2) ↦
      g ⟨![0], rfl⟩ 1) hmem
    simp [f1, EuclideanSpace.single] at h01
  let f0 : (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single 0 1
  have hctrl_ne : controlledTrace mixedVecDualBasis e0 (Measure.dirac ⟨![0], rfl⟩) ≠ ⊥ := by
    intro heq
    have hmem : (intervalCell.entitySet e0).domRestrict f0 ∈
        controlledTrace mixedVecDualBasis e0 (Measure.dirac ⟨![0], rfl⟩) := by
      rw [mem_controlledTrace_iff_of_faithful]
      refine ⟨mem_traceSpace_iff.mpr ⟨⟨f0, Submodule.subset_span (Or.inl rfl)⟩, rfl⟩,
        fun g hg ↦ ?_⟩
      rcases mem_uncontrolledTrace_iff.mp hg with ⟨p, rfl, hp⟩
      have h0mem : (⟨0, by decide⟩ : Fin mixedVecDualBasis.dim) ∈
          mixedVecDualBasis.closureDofIndices e0 :=
        (CiarletDualBasis.mem_closureDofIndices_iff mixedVecDualBasis).mpr (by decide)
      have h0p : p.1 ![0] 0 = 0 := hp ⟨0, by decide⟩ h0mem
      rw [traceInner_def, integral_dirac]
      simp [f0, EuclideanSpace.inner_single_left, h0p]
    rw [heq, Submodule.mem_bot] at hmem
    have h00 := congrArg (fun g : intervalCell.entitySet e0 → EuclideanSpace ℝ (Fin 2) ↦
      g ⟨![0], rfl⟩ 0) hmem
    simp [f0, EuclideanSpace.single] at h00
  exact ⟨constVecSpace, mixedVecDualBasis, hμ0, hμc, hunc_ne, hctrl_ne,
    IsVariantDual.refl mixedVecDualBasis⟩

end ConcreteMeasuresAndWitnesses

end Papers.arxiv_2506_20188
