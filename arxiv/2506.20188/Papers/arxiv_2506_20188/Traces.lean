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

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2506_20188.Equivalence

/-!
# Controlled and Uncontrolled Trace Spaces on Polytope Sub-Entities

This module formalizes the trace-space decomposition theory from `arXiv:2506.20188` under standard
Lean axioms: restriction (trace) spaces on polytope sub-entities, uncontrolled trace spaces `γ^⊥`,
`L²(E, μ)` trace inner products and faithful trace measures, controlled trace spaces
`γ^∥ = [γ^⊥]^⊥`, the direct-sum decomposition `V|_E = γ^⊥ ⊕ γ^∥`, the orthogonal trace projection
`P_E`, and the biorthogonality and basis theorems for `γ^∥`.

## Main declarations

* `Papers.arxiv_2506_20188.restrictLinearMap`, `Papers.arxiv_2506_20188.traceSpace`,
  `Papers.arxiv_2506_20188.toTraceSpace`, `Papers.arxiv_2506_20188.traceSpace_eq_span_basisFun`,
  `Papers.arxiv_2506_20188.finite_traceSpace`: linear restriction and the trace space `V|_E`.
* `Papers.arxiv_2506_20188.uncontrolledTrace`, `Papers.arxiv_2506_20188.basisFunTrace`,
  `Papers.arxiv_2506_20188.uncontrolledTrace_le_traceSpace`,
  `Papers.arxiv_2506_20188.uncontrolledTrace_eq_span`: the uncontrolled trace space `γ^⊥(V, E, L)`
  and its span characterization by nodal basis functions not associated with `closure(E)`.
* `Papers.arxiv_2506_20188.traceInner`, `Papers.arxiv_2506_20188.traceMeasureOfAmbient`,
  `Papers.arxiv_2506_20188.traceInner_traceMeasureOfAmbient`,
  `Papers.arxiv_2506_20188.IsFaithfulTraceMeasure`, `Papers.arxiv_2506_20188.controlledTrace`,
  `Papers.arxiv_2506_20188.controlledTrace_le_traceSpace`: the `L²(E, μ)` inner product, faithful
  trace measures, and the controlled trace space `γ^∥(V, E, L)`.
* `Papers.arxiv_2506_20188.disjoint_uncontrolledTrace_controlledTrace`,
  `Papers.arxiv_2506_20188.uncontrolledTrace_sup_controlledTrace`,
  `Papers.arxiv_2506_20188.isCompl_uncontrolledTraceSub_controlledTraceSub`,
  `Papers.arxiv_2506_20188.traceProj`, `Papers.arxiv_2506_20188.traceProjVal`,
  `Papers.arxiv_2506_20188.existsUnique_decomp_traceSpace`,
  `Papers.arxiv_2506_20188.mem_uncontrolledTrace_iff_traceInner_eq_zero`: `V|_E = γ^⊥ ⊕ γ^∥`,
  the orthogonal linear projection `P_E : V|_E → γ^∥`, and `γ^⊥ = [γ^∥]^⊥`.
* `Papers.arxiv_2506_20188.controlledTrace_eq_span`, `Papers.arxiv_2506_20188.entityClosureDof`,
  `Papers.arxiv_2506_20188.entityClosureDof_traceProj`,
  `Papers.arxiv_2506_20188.controlledTrace_linearIndependent`,
  `Papers.arxiv_2506_20188.controlledTraceBasis`,
  `Papers.arxiv_2506_20188.finrank_controlledTrace`: spanning, biorthogonality
  `l_i(P_E(φ_j|_E)) = δ_{ij}`, and basis property of `{P_E(φ_i|_E) : l_i ∈ L|_{cl(E)}}`.

## Source correspondence

* `main.tex` (`arXiv:2506.20188`, Section 3):
  * : `traceSpace`, `uncontrolledTrace`, `traceInner`, `controlledTrace`
  * : `disjoint_uncontrolledTrace_controlledTrace`,
    `uncontrolledTrace_sup_controlledTrace`, `isCompl_uncontrolledTraceSub_controlledTraceSub`
  * : `uncontrolledTrace_eq_span`
  * : `traceSpace_eq_span_basisFun`, `traceProj`,
    `existsUnique_decomp_traceSpace`
  * : `controlledTrace_eq_span`
  * : `entityClosureDof`, `entityClosureDof_traceProj`
  * : `controlledTrace_linearIndependent`, `controlledTraceBasis`,
    `finrank_controlledTrace`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_20188

open MeasureTheory
open scoped InnerProductSpace

attribute [local instance] PolytopeCell.entityFintype PolytopeCell.entityDecEq
attribute [local instance] EmbeddedPolytopeCell.entityFintype EmbeddedPolytopeCell.entityDecEq
/-! ### 1. Trace Spaces and Uncontrolled Traces -/

section TraceAndUncontrolled

variable {d : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- Linear restriction map `p ↦ p|_E` from functions on `ℝ^d` to functions on `E ⊆ ℝ^d`. -/
@[expose] def restrictLinearMap (E : Set (Fin d → ℝ)) : ((Fin d → ℝ) → W) →ₗ[ℝ] (E → W) :=
  { toFun := E.domRestrict, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

theorem restrictLinearMap_def (E : Set (Fin d → ℝ)) :
    (restrictLinearMap (W := W) E : ((Fin d → ℝ) → W) →ₗ[ℝ] (E → W)) =
      { toFun := E.domRestrict, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } := rfl

@[simp, grind =] theorem restrictLinearMap_apply (E : Set (Fin d → ℝ))
    (p : (Fin d → ℝ) → W) (x : E) : restrictLinearMap E p x = p x.1 := rfl

/-- The trace (restriction) space `V|_E = { p|_E : p ∈ V }` of `V` onto `E ⊆ ℝ^d`. -/
@[expose] def traceSpace (space : Submodule ℝ ((Fin d → ℝ) → W)) (E : Set (Fin d → ℝ)) :
    Submodule ℝ (E → W) := space.map (restrictLinearMap E)

theorem traceSpace_def (space : Submodule ℝ ((Fin d → ℝ) → W)) (E : Set (Fin d → ℝ)) :
    traceSpace space E = space.map (restrictLinearMap E) := rfl

@[simp, grind =] theorem mem_traceSpace_iff {space : Submodule ℝ ((Fin d → ℝ) → W)}
    {E : Set (Fin d → ℝ)} {f : E → W} :
    f ∈ traceSpace space E ↔ ∃ p : space, E.domRestrict p.1 = f := by
  rw [traceSpace_def, Submodule.mem_map]
  exact ⟨fun ⟨p, hp, hpf⟩ ↦ ⟨⟨p, hp⟩, hpf⟩, fun ⟨⟨p, hp⟩, hpf⟩ ↦ ⟨p, hp, hpf⟩⟩

/-- Restriction of an element of `space` into `traceSpace space E` as a bundled linear map. -/
@[expose] def toTraceSpace (space : Submodule ℝ ((Fin d → ℝ) → W)) (E : Set (Fin d → ℝ)) :
    space →ₗ[ℝ] traceSpace space E :=
  { toFun := fun p ↦ ⟨E.domRestrict p.1, mem_traceSpace_iff.mpr ⟨p, rfl⟩⟩,
    map_add' := fun _ _ ↦ Subtype.ext rfl, map_smul' := fun _ _ ↦ Subtype.ext rfl }

@[simp, grind =] theorem coe_toTraceSpace_apply (space : Submodule ℝ ((Fin d → ℝ) → W))
    (E : Set (Fin d → ℝ)) (p : space) :
    ((toTraceSpace space E p : traceSpace space E) : E → W) = E.domRestrict p.1 := rfl

variable {cell : PolytopeCell d} {space : Submodule ℝ ((Fin d → ℝ) → W)}

/-- The trace space `V|_E` is spanned by the restrictions of the nodal basis functions. -/
theorem traceSpace_eq_span_basisFun (L : CiarletDualBasis cell space) (E : Set (Fin d → ℝ)) :
    traceSpace space E =
      Submodule.span ℝ (Set.range fun i : Fin L.dim ↦ E.domRestrict (L.basisFun i).1) := by
  apply le_antisymm
  · intro f hf; rcases mem_traceSpace_iff.mp hf with ⟨p, rfl⟩
    have hres : E.domRestrict p.1 =
        ∑ i : Fin L.dim, L.dofs i p • E.domRestrict (L.basisFun i).1 := by
      rw [congrArg Subtype.val (L.eq_sum_basisFun p), Submodule.coe_sum]
      ext x; simp [Set.domRestrict_apply, Finset.sum_apply]
    rw [hres]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact mem_traceSpace_iff.mpr ⟨L.basisFun i, rfl⟩

/-- The trace space `V|_E` of a Ciarlet finite element is finite-dimensional over `ℝ`. -/
theorem finite_traceSpace (L : CiarletDualBasis cell space) (E : Set (Fin d → ℝ)) :
    Module.Finite ℝ (traceSpace space E) := by
  have _ : Module.Finite ℝ space := L.finite_space; exact Module.Finite.map space _

/-- The **uncontrolled trace space** `γ^⊥(V, E, L)`: restrictions `p|_E` of functions `p ∈ V`
for which every DOF in the closure of `E` vanishes (`∀ l_i ∈ L|_{cl(E)}, l_i(p) = 0`). -/
@[expose] def uncontrolledTrace (L : CiarletDualBasis cell space) (e : cell.Entity) :
    Submodule ℝ (cell.entitySet e → W) :=
  (⨅ i ∈ L.closureDofIndices e, LinearMap.ker (L.dofs i)).map
    ((restrictLinearMap (cell.entitySet e)).comp space.subtype)

theorem uncontrolledTrace_def (L : CiarletDualBasis cell space) (e : cell.Entity) :
    uncontrolledTrace L e =
      (⨅ i ∈ L.closureDofIndices e, LinearMap.ker (L.dofs i)).map
        ((restrictLinearMap (cell.entitySet e)).comp space.subtype) := rfl

@[simp, grind =] theorem mem_uncontrolledTrace_iff {L : CiarletDualBasis cell space}
    {e : cell.Entity} {f : cell.entitySet e → W} :
    f ∈ uncontrolledTrace L e ↔
      ∃ p : space, (cell.entitySet e).domRestrict p.1 = f ∧
        ∀ i ∈ L.closureDofIndices e, L.dofs i p = 0 := by
  rw [uncontrolledTrace_def, Submodule.mem_map]
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype]
  exact ⟨fun ⟨p, hp, hpf⟩ ↦ ⟨p, hpf, hp⟩, fun ⟨p, hpf, hp⟩ ↦ ⟨p, hp, hpf⟩⟩

/-- Every element of `γ^⊥(V, E, L)` belongs to the trace space `V|_E`. -/
theorem uncontrolledTrace_le_traceSpace (L : CiarletDualBasis cell space) (e : cell.Entity) :
    uncontrolledTrace L e ≤ traceSpace space (cell.entitySet e) := by
  intro f hf
  rcases mem_uncontrolledTrace_iff.mp hf with ⟨p, rfl, _⟩
  exact mem_traceSpace_iff.mpr ⟨p, rfl⟩

/-- The nodal basis function `φ_i` restricted to `E` bundled in `traceSpace space (entitySet e)`. -/
@[expose] noncomputable def basisFunTrace (L : CiarletDualBasis cell space)
    (e : cell.Entity) (i : Fin L.dim) : traceSpace space (cell.entitySet e) :=
  toTraceSpace space (cell.entitySet e) (L.basisFun i)

@[simp, grind =] theorem coe_basisFunTrace (L : CiarletDualBasis cell space)
    (e : cell.Entity) (i : Fin L.dim) :
    ((basisFunTrace L e i : traceSpace space (cell.entitySet e)) : cell.entitySet e → W) =
      (cell.entitySet e).domRestrict (L.basisFun i).1 := rfl

/-- **Span of the uncontrolled trace space**: `γ^⊥(V, E, L)` equals the span of the restricted
nodal basis functions `φ_i|_E` with `l_i ∉ L|_{cl(E)}`. -/
theorem uncontrolledTrace_eq_span (L : CiarletDualBasis cell space) (e : cell.Entity) :
    uncontrolledTrace L e =
      Submodule.span ℝ (Set.range (fun j : {i : Fin L.dim // i ∉ L.closureDofIndices e} ↦
        (cell.entitySet e).domRestrict (L.basisFun j.1).1)) := by
  classical
  apply le_antisymm
  · intro f hf
    rcases mem_uncontrolledTrace_iff.mp hf with ⟨p, rfl, hp⟩
    have hsplit : p.1 = ∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ L.closureDofIndices e),
        L.dofs i p • (L.basisFun i).1 := by
      rw [congrArg Subtype.val (L.eq_sum_basisFun p), Submodule.coe_sum]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
      have hmem : i ∈ L.closureDofIndices e := by simpa using hi
      rw [hp i hmem, zero_smul]
    have hres : (cell.entitySet e).domRestrict p.1 =
        ∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ L.closureDofIndices e),
          L.dofs i p • (cell.entitySet e).domRestrict (L.basisFun i).1 := by
      ext x; simp [Set.domRestrict_apply, hsplit, Finset.sum_apply]
    rw [hres]
    refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, mem_uncontrolledTrace_iff]
    refine ⟨L.basisFun j.1, rfl, fun i hi ↦ ?_⟩
    have hne : i ≠ j.1 := fun h ↦ j.2 (h ▸ hi)
    simp [L.dofs_basisFun, hne]

end TraceAndUncontrolled

/-! ### 2. Trace `L²` Inner Product, Faithful Measures, and Controlled Traces -/

section ControlledTrace

variable {d : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The `L²(E, μ)` inner product `⟨f, g⟩_E = ∫ x : E, ⟪f x, g x⟫_ℝ ∂μ` on `E → W`. -/
@[expose] noncomputable def traceInner {E : Set (Fin d → ℝ)} (μ : Measure E) (f g : E → W) : ℝ :=
  ∫ x : E, ⟪f x, g x⟫_ℝ ∂μ

theorem traceInner_def {E : Set (Fin d → ℝ)} (μ : Measure E) (f g : E → W) :
    traceInner μ f g = ∫ x : E, ⟪f x, g x⟫_ℝ ∂μ := rfl

/-- Symmetry of the real `L²(E, μ)` trace inner product. -/
theorem traceInner_comm {E : Set (Fin d → ℝ)} (μ : Measure E) (f g : E → W) :
    traceInner μ f g = traceInner μ g f := by
  simp only [traceInner_def]
  exact integral_congr_ae (ae_of_all _ fun x ↦ real_inner_comm (g x) (f x))

/-- Convert an ambient Borel measure on `ℝ^d` into a measure on `E` by comap along `Subtype.val`. -/
@[expose] noncomputable def traceMeasureOfAmbient (E : Set (Fin d → ℝ)) (ν : Measure (Fin d → ℝ)) :
    Measure E := Measure.comap Subtype.val ν

theorem traceMeasureOfAmbient_def (E : Set (Fin d → ℝ)) (ν : Measure (Fin d → ℝ)) :
    traceMeasureOfAmbient E ν = Measure.comap Subtype.val ν := rfl

/-- For measurable `E ⊆ ℝ^d`, the comap trace inner product coincides literally with the ambient
set integral `∫ x in E, ⟪p x, q x⟫_ℝ ∂ν`. -/
theorem traceInner_traceMeasureOfAmbient {E : Set (Fin d → ℝ)} (hE : MeasurableSet E)
    (ν : Measure (Fin d → ℝ)) (p q : (Fin d → ℝ) → W) :
    traceInner (traceMeasureOfAmbient E ν) (E.domRestrict p) (E.domRestrict q) =
      ∫ x in E, ⟪p x, q x⟫_ℝ ∂ν := by
  rw [traceInner_def, traceMeasureOfAmbient_def]
  exact integral_subtype_comap hE (fun x ↦ ⟪p x, q x⟫_ℝ)

/-- A measure `μ` on `E` is a **faithful `L²` trace measure** for a subspace `U ≤ (E → W)` if
pointwise inner products of elements of `U` are `μ`-integrable and `L²(E, μ)` vanishing on `U`
forces pointwise vanishing on `E`. -/
class IsFaithfulTraceMeasure {E : Set (Fin d → ℝ)} (U : Submodule ℝ (E → W))
    (μ : Measure E) : Prop where
  /-- Pointwise inner products of functions in `U` are `μ`-integrable. -/
  integrable_inner : ∀ f ∈ U, ∀ g ∈ U, Integrable (fun x : E ↦ ⟪f x, g x⟫_ℝ) μ
  /-- Positive definiteness of the `L²(E, μ)` norm on `U`. -/
  eq_zero_of_integral_norm_sq_eq_zero : ∀ f ∈ U, (∫ x : E, ‖f x‖ ^ 2 ∂μ = 0) → f = 0

variable {cell : PolytopeCell d} {space : Submodule ℝ ((Fin d → ℝ) → W)}

/-- The **controlled trace space** `γ^∥(V, E, L)` with respect to `μ`: the `L²(E, μ)`-orthogonal
complement of `γ^⊥(V, E, L)` inside `V|_E`. -/
@[expose] noncomputable def controlledTrace (L : CiarletDualBasis cell space) (e : cell.Entity)
    (μ : Measure (cell.entitySet e)) : Submodule ℝ (cell.entitySet e → W) where
  carrier :=
    { f | f ∈ traceSpace space (cell.entitySet e) ∧ ∀ g ∈ uncontrolledTrace L e,
        Integrable (fun x : cell.entitySet e ↦ ⟪f x, g x⟫_ℝ) μ ∧ traceInner μ f g = 0 }
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ ↦ ⟨by simp, by simp [traceInner_def]⟩⟩
  add_mem' {f₁ f₂} hf₁ hf₂ := by
    refine ⟨Submodule.add_mem _ hf₁.1 hf₂.1, fun g hg ↦ ?_⟩
    obtain ⟨hi₁, hz₁⟩ := hf₁.2 g hg
    obtain ⟨hi₂, hz₂⟩ := hf₂.2 g hg
    have hfun : (fun x : cell.entitySet e ↦ ⟪(f₁ + f₂) x, g x⟫_ℝ) =
        (fun x ↦ ⟪f₁ x, g x⟫_ℝ + ⟪f₂ x, g x⟫_ℝ) := by ext x; simp [inner_add_left]
    refine ⟨hfun ▸ hi₁.add hi₂, ?_⟩
    rw [traceInner_def, hfun, integral_add hi₁ hi₂, ← traceInner_def, ← traceInner_def,
      hz₁, hz₂, add_zero]
  smul_mem' c {f} hf := by
    refine ⟨Submodule.smul_mem _ c hf.1, fun g hg ↦ ?_⟩
    obtain ⟨hi, hz⟩ := hf.2 g hg
    have hfun : (fun x : cell.entitySet e ↦ ⟪(c • f) x, g x⟫_ℝ) =
        (fun x ↦ c * ⟪f x, g x⟫_ℝ) := by ext x; simp [real_inner_smul_left]
    refine ⟨hfun ▸ hi.const_mul c, ?_⟩
    rw [traceInner_def, hfun, integral_const_mul, ← traceInner_def, hz, mul_zero]

@[simp, grind =] theorem mem_controlledTrace_iff {L : CiarletDualBasis cell space}
    {e : cell.Entity} {μ : Measure (cell.entitySet e)} {f : cell.entitySet e → W} :
    f ∈ controlledTrace L e μ ↔ f ∈ traceSpace space (cell.entitySet e) ∧
      ∀ g ∈ uncontrolledTrace L e,
        Integrable (fun x : cell.entitySet e ↦ ⟪f x, g x⟫_ℝ) μ ∧ traceInner μ f g = 0 := Iff.rfl

/-- Membership characterization of `controlledTrace` when `μ` is a faithful trace measure. -/
theorem mem_controlledTrace_iff_of_faithful {L : CiarletDualBasis cell space}
    {e : cell.Entity} {μ : Measure (cell.entitySet e)}
    [IsFaithfulTraceMeasure (traceSpace space (cell.entitySet e)) μ] {f : cell.entitySet e → W} :
    f ∈ controlledTrace L e μ ↔
      f ∈ traceSpace space (cell.entitySet e) ∧
        ∀ g ∈ uncontrolledTrace L e, traceInner μ f g = 0 := by
  rw [mem_controlledTrace_iff]
  refine ⟨fun ⟨hf, h⟩ ↦ ⟨hf, fun g hg ↦ (h g hg).2⟩, fun ⟨hf, h⟩ ↦ ⟨hf, fun g hg ↦ ⟨?_, h g hg⟩⟩⟩
  exact IsFaithfulTraceMeasure.integrable_inner f hf g (uncontrolledTrace_le_traceSpace L e hg)

/-- Every element of `γ^∥(V, E, L)` belongs to the trace space `V|_E`. -/
theorem controlledTrace_le_traceSpace (L : CiarletDualBasis cell space) (e : cell.Entity)
    (μ : Measure (cell.entitySet e)) :
    controlledTrace L e μ ≤ traceSpace space (cell.entitySet e) :=
  fun _ hf ↦ (mem_controlledTrace_iff (L := L).mp hf).1

/-! ### 3. Direct-Sum Decomposition and Orthogonal Projection -/

private structure TraceL2 {E : Set (Fin d → ℝ)} (U : Submodule ℝ (E → W)) (_μ : Measure E) where
  val : U

private instance {E : Set (Fin d → ℝ)} (U : Submodule ℝ (E → W)) (μ : Measure E) :
    AddCommGroup (TraceL2 U μ) where
  add a b := ⟨a.val + b.val⟩; zero := ⟨0⟩; neg a := ⟨-a.val⟩; sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩; zsmul z a := ⟨z • a.val⟩
  add_assoc a b c := congrArg TraceL2.mk (add_assoc a.val b.val c.val)
  zero_add a := congrArg TraceL2.mk (zero_add a.val)
  add_zero a := congrArg TraceL2.mk (add_zero a.val)
  nsmul_zero a := congrArg TraceL2.mk (zero_smul ℕ a.val)
  nsmul_succ n a := congrArg TraceL2.mk (succ_nsmul a.val n)
  sub_eq_add_neg a b := congrArg TraceL2.mk (sub_eq_add_neg a.val b.val)
  zsmul_zero' a := congrArg TraceL2.mk (zero_zsmul a.val)
  zsmul_succ' n a := congrArg TraceL2.mk (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := congrArg TraceL2.mk (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := congrArg TraceL2.mk (neg_add_cancel a.val)
  add_comm a b := congrArg TraceL2.mk (add_comm a.val b.val)

private instance {E : Set (Fin d → ℝ)} (U : Submodule ℝ (E → W)) (μ : Measure E) :
    Module ℝ (TraceL2 U μ) where
  smul r a := ⟨r • a.val⟩; one_smul a := congrArg TraceL2.mk (one_smul ℝ a.val)
  mul_smul r s a := congrArg TraceL2.mk (mul_smul r s a.val)
  smul_zero r := congrArg TraceL2.mk (smul_zero r)
  smul_add r a b := congrArg TraceL2.mk (smul_add r a.val b.val)
  add_smul r s a := congrArg TraceL2.mk (add_smul r s a.val)
  zero_smul a := congrArg TraceL2.mk (zero_smul ℝ a.val)

private def traceL2Equiv {E : Set (Fin d → ℝ)} (U : Submodule ℝ (E → W)) (μ : Measure E) :
    TraceL2 U μ ≃ₗ[ℝ] U :=
  { toFun := TraceL2.val, invFun := TraceL2.mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[instance_reducible]
private noncomputable instance {E : Set (Fin d → ℝ)} (U : Submodule ℝ (E → W))
    (μ : Measure E) [IsFaithfulTraceMeasure U μ] : InnerProductSpace.Core ℝ (TraceL2 U μ) where
  inner a b := traceInner μ a.val.1 b.val.1
  conj_inner_symm a b := by
    simp only [starRingEnd_apply, star_trivial]; exact traceInner_comm μ b.val.1 a.val.1
  re_inner_nonneg a := by
    simp only [RCLike.re_to_real, traceInner_def]
    exact integral_nonneg fun _ ↦ real_inner_self_nonneg
  add_left a b c := by
    simp only [traceInner_def, show (a + b).val.1 = a.val.1 + b.val.1 from rfl]
    have ha := IsFaithfulTraceMeasure.integrable_inner (U := U) (μ := μ)
      a.val.1 a.val.2 c.val.1 c.val.2
    have hb := IsFaithfulTraceMeasure.integrable_inner (U := U) (μ := μ)
      b.val.1 b.val.2 c.val.1 c.val.2
    simp_rw [Pi.add_apply, inner_add_left]; exact integral_add ha hb
  smul_left a b r := by
    simp only [starRingEnd_apply, star_trivial, traceInner_def,
      show (r • a).val.1 = r • a.val.1 from rfl]
    simp_rw [Pi.smul_apply, real_inner_smul_left]; exact integral_const_mul r _
  definite a ha := by
    rcases a with ⟨⟨f, hf⟩⟩
    have hnorm : ∫ x : E, ‖f x‖ ^ 2 ∂μ = 0 := by
      simpa [traceInner_def, real_inner_self_eq_norm_sq] using ha
    exact congrArg TraceL2.mk (Subtype.ext
      (IsFaithfulTraceMeasure.eq_zero_of_integral_norm_sq_eq_zero (U := U) (μ := μ) f hf hnorm))

@[instance_reducible]
private noncomputable instance {E : Set (Fin d → ℝ)} (U : Submodule ℝ (E → W))
    (μ : Measure E) [IsFaithfulTraceMeasure U μ] : NormedAddCommGroup (TraceL2 U μ) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

@[instance_reducible]
private noncomputable instance {E : Set (Fin d → ℝ)} (U : Submodule ℝ (E → W))
    (μ : Measure E) [IsFaithfulTraceMeasure U μ] : InnerProductSpace ℝ (TraceL2 U μ) :=
  InnerProductSpace.ofCore _

/-- The uncontrolled trace `γ^⊥(V, E, L)` as a submodule of `traceSpace space (entitySet e)`. -/
@[expose] def uncontrolledTraceSub (L : CiarletDualBasis cell space) (e : cell.Entity) :
    Submodule ℝ (traceSpace space (cell.entitySet e)) :=
  (uncontrolledTrace L e).comap (traceSpace space (cell.entitySet e)).subtype

@[simp, grind =] theorem mem_uncontrolledTraceSub_iff (L : CiarletDualBasis cell space)
    {e : cell.Entity} {f : traceSpace space (cell.entitySet e)} :
    f ∈ uncontrolledTraceSub L e ↔ f.1 ∈ uncontrolledTrace L e := Iff.rfl

/-- The controlled trace `γ^∥(V, E, L)` as a submodule of `traceSpace space (entitySet e)`. -/
@[expose] noncomputable def controlledTraceSub (L : CiarletDualBasis cell space) (e : cell.Entity)
    (μ : Measure (cell.entitySet e)) : Submodule ℝ (traceSpace space (cell.entitySet e)) :=
  (controlledTrace L e μ).comap (traceSpace space (cell.entitySet e)).subtype

@[simp, grind =] theorem mem_controlledTraceSub_iff (L : CiarletDualBasis cell space)
    {e : cell.Entity} {μ : Measure (cell.entitySet e)}
    {f : traceSpace space (cell.entitySet e)} :
    f ∈ controlledTraceSub L e μ ↔ f.1 ∈ controlledTrace L e μ := Iff.rfl

private lemma mem_orthogonal_traceL2_iff (L : CiarletDualBasis cell space) (e : cell.Entity)
    (μ : Measure (cell.entitySet e))
    [IsFaithfulTraceMeasure (traceSpace space (cell.entitySet e)) μ]
    (a : TraceL2 (traceSpace space (cell.entitySet e)) μ) :
    a.val.1 ∈ controlledTrace L e μ ↔
      a ∈ ((uncontrolledTraceSub L e).comap
        (traceL2Equiv (traceSpace space (cell.entitySet e)) μ).toLinearMap)ᗮ := by
  rw [mem_controlledTrace_iff_of_faithful, Submodule.mem_orthogonal]
  refine ⟨fun ⟨_, h0⟩ b hb ↦ ?_, fun h0 ↦ ⟨a.val.2, fun g hg ↦ ?_⟩⟩
  · change traceInner μ b.val.1 a.val.1 = 0
    rw [traceInner_comm]; exact h0 b.val.1 hb
  · let b : TraceL2 (traceSpace space (cell.entitySet e)) μ :=
      ⟨⟨g, uncontrolledTrace_le_traceSpace L e hg⟩⟩
    have hbg : traceInner μ g a.val.1 = 0 := h0 b hg
    rwa [traceInner_comm] at hbg

/-- `γ^⊥(V, E, L)` and `γ^∥(V, E, L)` are disjoint (`γ^⊥ ∩ γ^∥ = {0}`). -/
theorem disjoint_uncontrolledTrace_controlledTrace (L : CiarletDualBasis cell space)
    (e : cell.Entity) (μ : Measure (cell.entitySet e))
    [IsFaithfulTraceMeasure (traceSpace space (cell.entitySet e)) μ] :
    Disjoint (uncontrolledTrace L e) (controlledTrace L e μ) := by
  rw [Submodule.disjoint_def]; intro f hfu hfc
  rw [mem_controlledTrace_iff_of_faithful (L := L)] at hfc
  have hnorm : ∫ x : cell.entitySet e, ‖f x‖ ^ 2 ∂μ = 0 := by
    simpa [traceInner_def, real_inner_self_eq_norm_sq] using hfc.2 f hfu
  exact IsFaithfulTraceMeasure.eq_zero_of_integral_norm_sq_eq_zero f hfc.1 hnorm

/-- **Direct-sum span (`V|_E = γ^⊥ ⊕ γ^∥`)**: `uncontrolledTrace L e ⊔ controlledTrace L e μ`
equals `traceSpace space (cell.entitySet e)`. -/
theorem uncontrolledTrace_sup_controlledTrace (L : CiarletDualBasis cell space) (e : cell.Entity)
    (μ : Measure (cell.entitySet e))
    [IsFaithfulTraceMeasure (traceSpace space (cell.entitySet e)) μ] :
    uncontrolledTrace L e ⊔ controlledTrace L e μ = traceSpace space (cell.entitySet e) := by
  apply le_antisymm
  · exact sup_le (uncontrolledTrace_le_traceSpace L e) (controlledTrace_le_traceSpace L e μ)
  · intro f hf
    let U := traceSpace space (cell.entitySet e)
    have _ : Module.Finite ℝ U := finite_traceSpace L (cell.entitySet e)
    have _ : Module.Finite ℝ (TraceL2 U μ) := Module.Finite.equiv (traceL2Equiv U μ).symm
    let Wperp : Submodule ℝ (TraceL2 U μ) :=
      (uncontrolledTraceSub L e).comap (traceL2Equiv U μ).toLinearMap
    have _ : CompleteSpace Wperp := FiniteDimensional.completeSpace ℝ Wperp
    have _ : Wperp.HasOrthogonalProjection :=
      Submodule.HasOrthogonalProjection.ofCompleteSpace Wperp
    obtain ⟨u, hu, z, hz, haz⟩ := Wperp.exists_add_mem_mem_orthogonal (⟨⟨f, hf⟩⟩ : TraceL2 U μ)
    have hf_eq : f = u.val.1 + z.val.1 := congrArg (fun x : TraceL2 U μ ↦ x.val.1) haz
    rw [hf_eq]
    exact Submodule.add_mem_sup hu ((mem_orthogonal_traceL2_iff L e μ z).mpr hz)

/-- `uncontrolledTraceSub L e` and `controlledTraceSub L e μ` are complementary submodules of
`traceSpace space (cell.entitySet e)`. -/
theorem isCompl_uncontrolledTraceSub_controlledTraceSub (L : CiarletDualBasis cell space)
    (e : cell.Entity) (μ : Measure (cell.entitySet e))
    [IsFaithfulTraceMeasure (traceSpace space (cell.entitySet e)) μ] :
    IsCompl (uncontrolledTraceSub L e) (controlledTraceSub L e μ) := by
  constructor
  · rw [Submodule.disjoint_def]; intro f hfu hfc
    exact Subtype.ext
      (Submodule.disjoint_def.mp (disjoint_uncontrolledTrace_controlledTrace L e μ) f.1 hfu hfc)
  · rw [codisjoint_iff, eq_top_iff]; intro f _
    have hf_mem : f.1 ∈ uncontrolledTrace L e ⊔ controlledTrace L e μ := by
      rw [uncontrolledTrace_sup_controlledTrace L e μ]; exact f.2
    rw [Submodule.mem_sup] at hf_mem ⊢
    rcases hf_mem with ⟨u, hu, z, hz, huz⟩
    exact ⟨⟨u, uncontrolledTrace_le_traceSpace L e hu⟩, hu,
      ⟨z, controlledTrace_le_traceSpace L e μ hz⟩, hz, Subtype.ext huz⟩

/-- The **orthogonal trace projection** `P_E : V|_E →ₗ[ℝ] γ^∥(V, E, L)` onto the controlled trace
space along the uncontrolled trace space. -/
@[expose] noncomputable def traceProj (L : CiarletDualBasis cell space) (e : cell.Entity)
    (μ : Measure (cell.entitySet e))
    [IsFaithfulTraceMeasure (traceSpace space (cell.entitySet e)) μ] :
    traceSpace space (cell.entitySet e) →ₗ[ℝ] controlledTrace L e μ where
  toFun f :=
    ⟨((controlledTraceSub L e μ).projectionOnto (uncontrolledTraceSub L e)
      (isCompl_uncontrolledTraceSub_controlledTraceSub L e μ).symm f).1.1,
     ((controlledTraceSub L e μ).projectionOnto (uncontrolledTraceSub L e)
      (isCompl_uncontrolledTraceSub_controlledTraceSub L e μ).symm f).2⟩
  map_add' _ _ := Subtype.ext (by simp)
  map_smul' _ _ := Subtype.ext (by simp)

/-- The trace projection `P_E` viewed as a linear endomorphism `V|_E →ₗ[ℝ] V|_E`. -/
@[expose] noncomputable def traceProjVal (L : CiarletDualBasis cell space) (e : cell.Entity)
    (μ : Measure (cell.entitySet e))
    [IsFaithfulTraceMeasure (traceSpace space (cell.entitySet e)) μ] :
    traceSpace space (cell.entitySet e) →ₗ[ℝ] traceSpace space (cell.entitySet e) :=
  (controlledTraceSub L e μ).projection (uncontrolledTraceSub L e)
    (isCompl_uncontrolledTraceSub_controlledTraceSub L e μ).symm

@[simp, grind =] theorem coe_traceProjVal (L : CiarletDualBasis cell space) (e : cell.Entity)
    (μ : Measure (cell.entitySet e))
    [IsFaithfulTraceMeasure (traceSpace space (cell.entitySet e)) μ]
    (f : traceSpace space (cell.entitySet e)) :
    (traceProjVal L e μ f : cell.entitySet e → W) = (traceProj L e μ f : cell.entitySet e → W) :=
  rfl

/-- `P_E` fixes elements of `γ^∥(V, E, L)`. -/
theorem traceProj_apply_of_mem_controlledTrace (L : CiarletDualBasis cell space) (e : cell.Entity)
    (μ : Measure (cell.entitySet e))
    [IsFaithfulTraceMeasure (traceSpace space (cell.entitySet e)) μ]
    {f : traceSpace space (cell.entitySet e)} (hf : f.1 ∈ controlledTrace L e μ) :
    (traceProj L e μ f : cell.entitySet e → W) = f.1 :=
  congrArg (fun x : controlledTraceSub L e μ ↦ x.1.1)
    (Submodule.projectionOnto_apply_of_mem_left
      (isCompl_uncontrolledTraceSub_controlledTraceSub L e μ).symm hf)

/-- `P_E` annihilates elements of `γ^⊥(V, E, L)`. -/
theorem traceProj_apply_of_mem_uncontrolledTrace (L : CiarletDualBasis cell space) (e : cell.Entity)
    (μ : Measure (cell.entitySet e))
    [IsFaithfulTraceMeasure (traceSpace space (cell.entitySet e)) μ]
    {f : traceSpace space (cell.entitySet e)} (hf : f.1 ∈ uncontrolledTrace L e) :
    traceProj L e μ f = 0 :=
  Subtype.ext (congrArg (fun x : controlledTraceSub L e μ ↦ x.1.1)
    (Submodule.projectionOnto_apply_of_mem_right
      (isCompl_uncontrolledTraceSub_controlledTraceSub L e μ).symm hf))

/-- `P_E` is idempotent on `V|_E`. -/
@[simp] theorem traceProj_idem (L : CiarletDualBasis cell space) (e : cell.Entity)
    (μ : Measure (cell.entitySet e))
    [IsFaithfulTraceMeasure (traceSpace space (cell.entitySet e)) μ]
    (f : traceSpace space (cell.entitySet e)) :
    traceProj L e μ (traceProjVal L e μ f) = traceProj L e μ f :=
  Subtype.ext (traceProj_apply_of_mem_controlledTrace L e μ (traceProj L e μ f).2)

/-- The residual `f - P_E f` lies in `γ^⊥(V, E, L)`. -/
theorem sub_traceProj_mem_uncontrolledTrace (L : CiarletDualBasis cell space) (e : cell.Entity)
    (μ : Measure (cell.entitySet e))
    [IsFaithfulTraceMeasure (traceSpace space (cell.entitySet e)) μ]
    (f : traceSpace space (cell.entitySet e)) :
    f.1 - (traceProj L e μ f : cell.entitySet e → W) ∈ uncontrolledTrace L e := by
  have hcompl := (isCompl_uncontrolledTraceSub_controlledTraceSub L e μ).symm
  have hsub : f - traceProjVal L e μ f =
      (uncontrolledTraceSub L e).projection (controlledTraceSub L e μ) hcompl.symm f :=
    sub_eq_of_eq_add' (Submodule.projection_add_projection_eq_self hcompl f).symm
  have hmem : f - traceProjVal L e μ f ∈ uncontrolledTraceSub L e := by
    rw [hsub]; exact Submodule.projection_apply_mem _ _
  exact hmem

/-- `f - P_E f` is `L²(E, μ)`-orthogonal to every element of `γ^∥(V, E, L)`. -/
theorem traceInner_sub_traceProj_eq_zero (L : CiarletDualBasis cell space) (e : cell.Entity)
    (μ : Measure (cell.entitySet e))
    [IsFaithfulTraceMeasure (traceSpace space (cell.entitySet e)) μ]
    (f : traceSpace space (cell.entitySet e)) {g : cell.entitySet e → W}
    (hg : g ∈ controlledTrace L e μ) :
    traceInner μ (f.1 - (traceProj L e μ f : cell.entitySet e → W)) g = 0 := by
  rw [traceInner_comm]
  exact (mem_controlledTrace_iff_of_faithful.mp hg).2 _
    (sub_traceProj_mem_uncontrolledTrace L e μ f)

/-- **Bipolar characterization `γ^⊥ = [γ^∥]^⊥` on `V|_E`**: for a faithful trace measure `μ`, an
element `f ∈ V|_E` belongs to `γ^⊥(V, E, L)` iff it is `L²(E, μ)`-orthogonal to `γ^∥(V, E, L)`. -/
theorem mem_uncontrolledTrace_iff_traceInner_eq_zero {L : CiarletDualBasis cell space}
    {e : cell.Entity} {μ : Measure (cell.entitySet e)}
    [IsFaithfulTraceMeasure (traceSpace space (cell.entitySet e)) μ] {f : cell.entitySet e → W} :
    f ∈ uncontrolledTrace L e ↔
      f ∈ traceSpace space (cell.entitySet e) ∧
        ∀ g ∈ controlledTrace L e μ, traceInner μ f g = 0 := by
  refine ⟨fun hf ↦ ⟨uncontrolledTrace_le_traceSpace L e hf, fun g hg ↦ ?_⟩, fun ⟨hf, horth⟩ ↦ ?_⟩
  · rw [traceInner_comm]
    exact (mem_controlledTrace_iff_of_faithful.mp hg).2 f hf
  · let ft : traceSpace space (cell.entitySet e) := ⟨f, hf⟩
    let v : controlledTrace L e μ := traceProj L e μ ft
    have hv_tr : v.1 ∈ traceSpace space (cell.entitySet e) :=
      controlledTrace_le_traceSpace L e μ v.2
    have hsub : traceInner μ (f - v.1) v.1 = traceInner μ f v.1 - traceInner μ v.1 v.1 := by
      simp only [traceInner_def, Pi.sub_apply, inner_sub_left]
      exact integral_sub (IsFaithfulTraceMeasure.integrable_inner f hf v.1 hv_tr)
        (IsFaithfulTraceMeasure.integrable_inner v.1 hv_tr v.1 hv_tr)
    have hvv : traceInner μ v.1 v.1 = 0 := by
      linarith [horth v.1 v.2, traceInner_sub_traceProj_eq_zero L e μ ft v.2, hsub]
    have hnorm : ∫ x : cell.entitySet e, ‖v.1 x‖ ^ 2 ∂μ = 0 := by
      simpa [traceInner_def, real_inner_self_eq_norm_sq] using hvv
    have hv0 : v.1 = 0 :=
      IsFaithfulTraceMeasure.eq_zero_of_integral_norm_sq_eq_zero v.1 hv_tr hnorm
    have hu : f - v.1 ∈ uncontrolledTrace L e := sub_traceProj_mem_uncontrolledTrace L e μ ft
    rwa [hv0, sub_zero] at hu

/-- **Unique orthogonal decomposition**: every `f ∈ V|_E` decomposes uniquely as `f = f^⊥ + f^∥`
with `f^⊥ ∈ γ^⊥(V, E, L)` and `f^∥ ∈ γ^∥(V, E, L)`. -/
theorem existsUnique_decomp_traceSpace (L : CiarletDualBasis cell space) (e : cell.Entity)
    (μ : Measure (cell.entitySet e))
    [IsFaithfulTraceMeasure (traceSpace space (cell.entitySet e)) μ]
    (f : traceSpace space (cell.entitySet e)) :
    ∃! pair : uncontrolledTrace L e × controlledTrace L e μ,
      f.1 = pair.1.1 + pair.2.1 := by
  refine ⟨⟨⟨f.1 - (traceProj L e μ f).1, sub_traceProj_mem_uncontrolledTrace L e μ f⟩,
      traceProj L e μ f⟩, (sub_add_cancel _ _).symm, ?_⟩
  rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ hsum
  dsimp only at hsum
  have hdiff : v - (traceProj L e μ f).1 =
      (f.1 - (traceProj L e μ f).1) - u := by
    rw [hsum]; abel
  have hv_unc : v - (traceProj L e μ f).1 ∈ uncontrolledTrace L e := by
    rw [hdiff]
    exact Submodule.sub_mem _ (sub_traceProj_mem_uncontrolledTrace L e μ f) hu
  have hv_ctrl : v - (traceProj L e μ f).1 ∈ controlledTrace L e μ :=
    Submodule.sub_mem _ hv (traceProj L e μ f).2
  have hv0 : v - (traceProj L e μ f).1 = 0 :=
    Submodule.disjoint_def.mp (disjoint_uncontrolledTrace_controlledTrace L e μ) _ hv_unc hv_ctrl
  have hv_eq : v = (traceProj L e μ f).1 := sub_eq_zero.mp hv0
  subst hv_eq
  ext x
  · exact congrFun (eq_sub_of_add_eq hsum.symm) x
  · rfl

end ControlledTrace

/-! ### 4. Basis of the Controlled Trace Space and Biorthogonality -/

section ControlledBasis

variable {d : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {cell : PolytopeCell d} {space : Submodule ℝ ((Fin d → ℝ) → W)}

/-- **Span of the controlled trace space**: `γ^∥(V, E, L)` equals the span of
`{ P_E(φ_i|_E) : l_i ∈ L|_{cl(E)} }`. -/
theorem controlledTrace_eq_span (L : CiarletDualBasis cell space) (e : cell.Entity)
    (μ : Measure (cell.entitySet e))
    [IsFaithfulTraceMeasure (traceSpace space (cell.entitySet e)) μ] :
    controlledTrace L e μ =
      Submodule.span ℝ (Set.range fun j : L.closureDofIndices e ↦
        (traceProj L e μ (basisFunTrace L e j.1) : cell.entitySet e → W)) := by
  classical
  let S : Submodule ℝ (cell.entitySet e → W) :=
    Submodule.span ℝ (Set.range fun j : L.closureDofIndices e ↦
      (traceProj L e μ (basisFunTrace L e j.1) : cell.entitySet e → W))
  have hSle : S ≤ controlledTrace L e μ := by
    rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact (traceProj L e μ (basisFunTrace L e j.1)).2
  apply le_antisymm _ hSle
  intro f hf
  have hsum : traceSpace space (cell.entitySet e) = uncontrolledTrace L e ⊔ S := by
    apply le_antisymm
    · rw [traceSpace_eq_span_basisFun L (cell.entitySet e), Submodule.span_le]
      rintro _ ⟨i, rfl⟩; dsimp only
      by_cases hi : i ∈ L.closureDofIndices e
      · have hdecomp : (cell.entitySet e).domRestrict (L.basisFun i).1 =
            ((basisFunTrace L e i).1 - (traceProj L e μ (basisFunTrace L e i)).1) +
              (traceProj L e μ (basisFunTrace L e i)).1 := by rw [sub_add_cancel]; rfl
        rw [hdecomp]
        exact Submodule.add_mem_sup
          (sub_traceProj_mem_uncontrolledTrace L e μ (basisFunTrace L e i))
          (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
      · refine Submodule.mem_sup_left ?_
        rw [uncontrolledTrace_eq_span L e]; exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    · exact sup_le (uncontrolledTrace_le_traceSpace L e)
        (hSle.trans (controlledTrace_le_traceSpace L e μ))
  have hf_mem : f ∈ uncontrolledTrace L e ⊔ S := hsum ▸ controlledTrace_le_traceSpace L e μ hf
  rcases Submodule.mem_sup.mp hf_mem with ⟨u, hu, s, hs, rfl⟩
  have hu_ctrl : u ∈ controlledTrace L e μ := by
    rw [show u = (u + s) - s by abel]; exact Submodule.sub_mem _ hf (hSle hs)
  have hu_zero : u = 0 :=
    Submodule.disjoint_def.mp (disjoint_uncontrolledTrace_controlledTrace L e μ) u hu hu_ctrl
  simpa [hu_zero] using hs

private lemma eqOn_entityOf_of_domRestrict_eq (L : CiarletDualBasis cell space)
    {e : cell.Entity} {i : L.closureDofIndices e} {p q : space}
    (h : (cell.entitySet e).domRestrict p.1 = (cell.entitySet e).domRestrict q.1) :
    L.dofs i.1 p = L.dofs i.1 q := by
  have hsub := cell.closureSet_subset e (L.entityOf i.1) (L.mem_closureDofIndices_iff.mp i.2)
  exact L.dof_local i.1 p q fun x hx ↦ congrFun h ⟨x, hsub hx⟩

private lemma choose_traceSpace_dof_eq (L : CiarletDualBasis cell space)
    {e : cell.Entity} (i : L.closureDofIndices e)
    (f : traceSpace space (cell.entitySet e)) (p : space)
    (hp : (cell.entitySet e).domRestrict p.1 = f.1) :
    L.dofs i.1 (Classical.choose (mem_traceSpace_iff.mp f.2)) = L.dofs i.1 p :=
  eqOn_entityOf_of_domRestrict_eq L
    ((Classical.choose_spec (mem_traceSpace_iff.mp f.2)).trans hp.symm)

/-- Factor a closure DOF `l_i` (`i ∈ L.closureDofIndices e`) through the trace space `V|_E`.
This is well-defined because `entitySet (L.entityOf i) ⊆ entitySet e` and `L.dof_local` holds. -/
@[expose] noncomputable def entityClosureDof (L : CiarletDualBasis cell space) (e : cell.Entity)
    (i : L.closureDofIndices e) : traceSpace space (cell.entitySet e) →ₗ[ℝ] ℝ where
  toFun f := L.dofs i.1 (Classical.choose (mem_traceSpace_iff.mp f.2))
  map_add' f g := by
    let pf := Classical.choose (mem_traceSpace_iff.mp f.2)
    let pg := Classical.choose (mem_traceSpace_iff.mp g.2)
    have hpf := Classical.choose_spec (mem_traceSpace_iff.mp f.2)
    have hpg := Classical.choose_spec (mem_traceSpace_iff.mp g.2)
    have hdom : (cell.entitySet e).domRestrict (pf + pg).1 = (f + g).1 :=
      funext fun x ↦ congrArg₂ (· + ·) (congrFun hpf x) (congrFun hpg x)
    rw [choose_traceSpace_dof_eq L i (f + g) (pf + pg) hdom, map_add]
  map_smul' c f := by
    let pf := Classical.choose (mem_traceSpace_iff.mp f.2)
    have hpf := Classical.choose_spec (mem_traceSpace_iff.mp f.2)
    have hdom : (cell.entitySet e).domRestrict (c • pf).1 = (c • f).1 :=
      funext fun x ↦ congrArg (c • ·) (congrFun hpf x)
    change L.dofs i.1 _ = c * L.dofs i.1 pf
    rw [choose_traceSpace_dof_eq L i (c • f) (c • pf) hdom, map_smul, smul_eq_mul]

theorem entityClosureDof_def (L : CiarletDualBasis cell space) (e : cell.Entity)
    (i : L.closureDofIndices e) (f : traceSpace space (cell.entitySet e)) :
    entityClosureDof L e i f = L.dofs i.1 (Classical.choose (mem_traceSpace_iff.mp f.2)) := rfl

@[simp, grind =] theorem entityClosureDof_apply_restrict (L : CiarletDualBasis cell space)
    (e : cell.Entity) (i : L.closureDofIndices e) (p : space) :
    entityClosureDof L e i (toTraceSpace space (cell.entitySet e) p) = L.dofs i.1 p :=
  choose_traceSpace_dof_eq L i (toTraceSpace space (cell.entitySet e) p) p rfl

/-- Every closure DOF vanishes on the uncontrolled trace space `γ^⊥(V, E, L)`. -/
theorem entityClosureDof_eq_zero_of_mem_uncontrolledTrace (L : CiarletDualBasis cell space)
    (e : cell.Entity) (i : L.closureDofIndices e)
    {f : traceSpace space (cell.entitySet e)} (hf : f.1 ∈ uncontrolledTrace L e) :
    entityClosureDof L e i f = 0 := by
  rcases mem_uncontrolledTrace_iff.mp hf with ⟨p, hp_res, hp_zero⟩
  rw [show f = toTraceSpace space (cell.entitySet e) p from Subtype.ext hp_res.symm,
    entityClosureDof_apply_restrict]
  exact hp_zero i.1 i.2

/-- **Biorthogonality of projected nodal basis functions**: for all `l_i, l_j ∈ L|_{cl(E)}`,
`l_i(P_E(φ_j|_E)) = δ_{ij}`. -/
theorem entityClosureDof_traceProj (L : CiarletDualBasis cell space) (e : cell.Entity)
    (μ : Measure (cell.entitySet e))
    [IsFaithfulTraceMeasure (traceSpace space (cell.entitySet e)) μ]
    (i j : L.closureDofIndices e) :
    entityClosureDof L e i (traceProjVal L e μ (basisFunTrace L e j.1)) =
      if i = j then 1 else 0 := by
  have hsub_mem : (basisFunTrace L e j.1 - traceProjVal L e μ (basisFunTrace L e j.1)).1 ∈
      uncontrolledTrace L e :=
    sub_traceProj_mem_uncontrolledTrace L e μ (basisFunTrace L e j.1)
  have hzero := entityClosureDof_eq_zero_of_mem_uncontrolledTrace L e i hsub_mem
  rw [map_sub, sub_eq_zero] at hzero; rw [← hzero]
  change entityClosureDof L e i (toTraceSpace space (cell.entitySet e) (L.basisFun j.1)) = _
  rw [entityClosureDof_apply_restrict, L.dofs_basisFun]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, show i.1 ≠ j.1 from fun h ↦ hij (Subtype.ext h)]

/-- **Linear independence of controlled trace basis functions**: the family
`{ P_E(φ_i|_E) : i ∈ L.closureDofIndices e }` is linearly independent in `γ^∥(V, E, L)`. -/
theorem controlledTrace_linearIndependent (L : CiarletDualBasis cell space) (e : cell.Entity)
    (μ : Measure (cell.entitySet e))
    [IsFaithfulTraceMeasure (traceSpace space (cell.entitySet e)) μ] :
    LinearIndependent ℝ
      (fun j : L.closureDofIndices e ↦ traceProj L e μ (basisFunTrace L e j.1)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have hval : (∑ j : L.closureDofIndices e, c j •
      traceProjVal L e μ (basisFunTrace L e j.1)) = 0 := by
    ext x
    simpa [Submodule.coe_sum, SetLike.val_smul] using
      congrArg (fun u : controlledTrace L e μ ↦ u.1 x) hc
  have happ := congrArg (entityClosureDof L e i) hval
  simp only [map_sum, map_smul, smul_eq_mul, map_zero, entityClosureDof_traceProj] at happ
  rw [Finset.sum_eq_single i] at happ
  · simpa using happ
  · intro j _ hji; simp [hji.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- **Basis of `γ^∥(V, E, L)`**: `{ P_E(φ_i|_E) : l_i ∈ L|_{cl(E)} }` forms a `Module.Basis`
of the controlled trace space `γ^∥(V, E, L)`. -/
@[expose] noncomputable def controlledTraceBasis (L : CiarletDualBasis cell space) (e : cell.Entity)
    (μ : Measure (cell.entitySet e))
    [IsFaithfulTraceMeasure (traceSpace space (cell.entitySet e)) μ] :
    Module.Basis (L.closureDofIndices e) ℝ (controlledTrace L e μ) :=
  Module.Basis.mk (controlledTrace_linearIndependent L e μ) (by
    let S : Submodule ℝ (controlledTrace L e μ) :=
      Submodule.span ℝ (Set.range fun j : L.closureDofIndices e ↦
        traceProj L e μ (basisFunTrace L e j.1))
    have hmap : S.map (controlledTrace L e μ).subtype = controlledTrace L e μ := by
      rw [Submodule.map_span, ← Set.range_comp]; exact (controlledTrace_eq_span L e μ).symm
    intro f _
    have hf_map : f.1 ∈ S.map (controlledTrace L e μ).subtype := by rw [hmap]; exact f.2
    rcases Submodule.mem_map.mp hf_map with ⟨g, hg, hgf⟩
    exact Subtype.ext hgf ▸ hg)

@[simp, grind =] theorem controlledTraceBasis_apply (L : CiarletDualBasis cell space)
    (e : cell.Entity) (μ : Measure (cell.entitySet e))
    [IsFaithfulTraceMeasure (traceSpace space (cell.entitySet e)) μ] (j : L.closureDofIndices e) :
    controlledTraceBasis L e μ j = traceProj L e μ (basisFunTrace L e j.1) := by
  simp [controlledTraceBasis]

/-- The dimension of `γ^∥(V, E, L)` equals the number of DOFs associated with `closure(E)`. -/
theorem finrank_controlledTrace (L : CiarletDualBasis cell space) (e : cell.Entity)
    (μ : Measure (cell.entitySet e))
    [IsFaithfulTraceMeasure (traceSpace space (cell.entitySet e)) μ] :
    Module.finrank ℝ (controlledTrace L e μ) = (L.closureDofIndices e).card := by
  rw [Module.finrank_eq_card_basis (controlledTraceBasis L e μ), Fintype.card_coe]

end ControlledBasis

end Papers.arxiv_2506_20188
