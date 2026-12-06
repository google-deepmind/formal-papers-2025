module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolai Erokhovets, Elena Erokhovets, "On
   uniqueness of the equivariant smooth structure on a real moment-angle manifold",
   arXiv:2503.00446, https://arxiv.org/abs/2503.00446. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.ToricTopology.QuadricManifold
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Papers.arxiv_2503_00446.EquivariantPolar
public import TauCeti.Geometry.Manifold.IsManifold.Pi

import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Vertex Chart Atlas for Real and Complex Moment-Angle Manifolds (`arXiv:2503.00446`, Ex. 2.5)

Formalizes Section 2 Example 2.5 (`\label{def:Sv}`, `main.tex` lines 276–358) on canonical
`GeomHPolytope` carriers under standard Lean axioms:
- Vertex submatrix `vertexMatrix`, invertibility `isUnit_vertexMatrix_det`, affine slack
  coefficients `aTilde` / `bTilde`, active-slack domain `vertexSlackDomain`, and homeomorphisms
  `vertexOpen_homeomorph_domain` and `vertexOpen_homeomorph_quadrant` (via radial scaling);
- Complex vertex slice `vertexComplexSlice` (`S_v^P`), openness, `0`-membership,
  `(Fin n → Circle)`-invariance, star-convexity of `nonnegSlice (vertexComplexSlice P hP hv)`
  at `0`, `vertexComplexSlice_homeomorph_complex`, open vertex cover `complexVertexOpen` (`U_v`),
  coordinate characterization, equivariant `C^∞` diffeomorphism `complexVertexOpen_diffeomorph`,
  and overlap transition formulas on `U_v ∩ U_w`;
- Real vertex slice `vertexRealSlice` (`ℝS_v^P`), openness, `0`-membership,
  `(Fin n → ℤˣ)`-invariance, `vertexRealSlice_homeomorph_real`, open vertex cover
  `realVertexOpen` (`W_v`), signed open charts `realSignedChartSet` (`W_{v, ε}`), `C^∞`
  diffeomorphism `realSignedChart_diffeomorph`, intersection criterion
  `nonempty_realSignedChart_inter_iff`, and overlap transition formulas on `W_{v, ε} ∩ W_{w, η}`.

## Formalization notes

None in Example 2.5.
-/

public section
noncomputable section

namespace Papers.arxiv_2503_00446

open GeomHPolytope Set Topology
open scoped ContDiff Manifold Matrix

/-! ### 1. Vertex data, slack domain, and radial quadrant homeomorphism -/

section VertexData

variable {F : Type*} [Fintype F] {n : ℕ}

/-- Vertex submatrix `A_v` with rows `-P.normal (P.vertexActiveEquiv hv s).1`, corresponding to
inward facet normals `a_i` at active facets `i ∈ ω_v` (`y_v = A_v x + b_v`). -/
def vertexMatrix (P : GeomHPolytope F n) {v : Fin n → ℝ} (hv : v ∈ P.vertices) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun s t ↦ -P.normal (P.vertexActiveEquiv hv s).1 t

lemma vertexMatrix_def (P : GeomHPolytope F n) {v : Fin n → ℝ} (hv : v ∈ P.vertices) :
    vertexMatrix P hv = fun s t ↦ -P.normal (P.vertexActiveEquiv hv s).1 t := by rfl

@[simp]
theorem vertexMatrix_apply (P : GeomHPolytope F n) {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (s t : Fin n) : vertexMatrix P hv s t = -P.normal (P.vertexActiveEquiv hv s).1 t := by rfl

/-- Invertibility of `vertexMatrix P hv` for a compact simple polytope. -/
theorem isUnit_vertexMatrix_det {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) : IsUnit (vertexMatrix P hv).det := by
  classical
  obtain ⟨hvP, hvcard⟩ := mem_vertices_iff.mp hv
  obtain ⟨u, hu⟩ := hP.exists_dual_vectors_of_card_eq
    ⟨v, (subset_activeFacets_iff_mem_faceSet hvP).mp Finset.Subset.rfl⟩ hvcard
  let B : Matrix (Fin n) (Fin n) ℝ := fun t s ↦ -u (P.vertexActiveEquiv hv s) t
  refine Matrix.isUnit_det_of_right_inverse (B := B) ?_
  ext s s'; rw [Matrix.mul_apply, Matrix.one_apply,
    show (∑ t : Fin n, vertexMatrix P hv s t * B t s') =
        P.normal (P.vertexActiveEquiv hv s).1 ⬝ᵥ u (P.vertexActiveEquiv hv s') by
      simp only [vertexMatrix_apply, B, dotProduct, neg_mul_neg],
    hu (P.vertexActiveEquiv hv s') (P.vertexActiveEquiv hv s)]
  by_cases hs : s = s' <;> simp [hs, (P.vertexActiveEquiv hv).injective.ne]

private lemma vertexSlackHomeomorph_eq_mulVec_add {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ} (hv : v ∈ P.vertices) (x : Fin n → ℝ) :
    P.vertexSlackHomeomorph hP hv x =
      vertexMatrix P hv *ᵥ x + fun s ↦ P.bound (P.vertexActiveEquiv hv s).1 := by
  ext s; rw [vertexSlackHomeomorph_apply, slack_apply, Pi.add_apply, Matrix.mulVec]
  simp only [vertexMatrix_apply, dotProduct, neg_mul, Finset.sum_neg_distrib]; ring

private lemma vertexSlackHomeomorph_symm_eq_inv_mulVec {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ} (hv : v ∈ P.vertices) (y : Fin n → ℝ) :
    (P.vertexSlackHomeomorph hP hv).symm y =
      (vertexMatrix P hv)⁻¹ *ᵥ (y - fun s ↦ P.bound (P.vertexActiveEquiv hv s).1) := by
  rw [Homeomorph.symm_apply_eq, vertexSlackHomeomorph_eq_mulVec_add, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_vertexMatrix_det hP hv), Matrix.one_mulVec]
  ext s; simp

private lemma vertexSlackHomeomorph_vertex {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ} (hv : v ∈ P.vertices) :
    P.vertexSlackHomeomorph hP hv v = 0 := by
  ext s; dsimp only [Pi.zero_apply]
  rw [vertexSlackHomeomorph_apply, slack_eq_zero_iff_mem_activeFacets]
  exact (P.vertexActiveEquiv hv s).2

/-- Vertex linear coefficient vector `ã^v_j = a_j A_v⁻¹` expressing the slack of facet `j`
in vertex coordinates `y_v`. -/
def aTilde (P : GeomHPolytope F n) (_hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ}
    (hv : v ∈ P.vertices) (j : F) : Fin n → ℝ :=
  (-P.normal j) ᵥ* (vertexMatrix P hv)⁻¹

lemma aTilde_def (P : GeomHPolytope F n) (hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ}
    (hv : v ∈ P.vertices) (j : F) :
    aTilde P hP hv j = (-P.normal j) ᵥ* (vertexMatrix P hv)⁻¹ := by rfl

/-- Vertex constant slack coefficient `b̃^v_j = b_j - ã^v_j ⬝ᵥ b_v` (equal to `P.slack v j`). -/
def bTilde (P : GeomHPolytope F n) (hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ}
    (hv : v ∈ P.vertices) (j : F) : ℝ :=
  P.bound j - aTilde P hP hv j ⬝ᵥ fun s ↦ P.bound (P.vertexActiveEquiv hv s).1

lemma bTilde_def (P : GeomHPolytope F n) (hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ}
    (hv : v ∈ P.vertices) (j : F) :
    bTilde P hP hv j =
      P.bound j - aTilde P hP hv j ⬝ᵥ fun s ↦ P.bound (P.vertexActiveEquiv hv s).1 := by rfl

/-- Exact affine representation of `P.vertexSlackExpr hP hv j y`:
`P.vertexSlackExpr hP hv j y = aTilde P hP hv j ⬝ᵥ y + bTilde P hP hv j`. -/
theorem vertexSlackExpr_eq_dotProduct_add {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (j : F) (y : Fin n → ℝ) :
    P.vertexSlackExpr hP hv j y = aTilde P hP hv j ⬝ᵥ y + bTilde P hP hv j := by
  rw [vertexSlackExpr_def, slack_apply, vertexSlackHomeomorph_symm_eq_inv_mulVec, sub_eq_add_neg,
    ← neg_dotProduct, Matrix.dotProduct_mulVec, ← aTilde_def P hP hv j, dotProduct_sub,
    bTilde_def P hP hv j]
  ring

/-- The constant vertex slack `bTilde P hP hv j` equals `P.slack v j`. -/
theorem bTilde_eq_slack {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) (j : F) : bTilde P hP hv j = P.slack v j := by
  have h := vertexSlackExpr_eq_dotProduct_add hP hv j 0
  rw [dotProduct_zero, zero_add, vertexSlackExpr_def,
    (Homeomorph.symm_apply_eq _).mpr (vertexSlackHomeomorph_vertex hP hv).symm] at h
  exact h.symm

/-- For every inactive facet `j ∉ P.activeFacets v`, `0 < bTilde P hP hv j`. -/
theorem bTilde_pos_of_notMem {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) {j : F} (hj : j ∉ P.activeFacets v) :
    0 < bTilde P hP hv j := by
  rw [bTilde_eq_slack]
  exact (slack_pos_iff_notMem_activeFacets (mem_vertices_iff.mp hv).1).mpr hj

/-- Active-slack open neighborhood in `ℝ^n_≥` corresponding to `P.vertexOpen v`. -/
def vertexSlackDomain (P : GeomHPolytope F n) (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) : Set (Fin n → ℝ) :=
  {y | (∀ s, 0 ≤ y s) ∧ ∀ j, j ∉ P.activeFacets v → 0 < P.vertexSlackExpr hP hv j y}

lemma vertexSlackDomain_def (P : GeomHPolytope F n) (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) :
    vertexSlackDomain P hP hv = {y | (∀ s, 0 ≤ y s) ∧
      ∀ j, j ∉ P.activeFacets v → 0 < P.vertexSlackExpr hP hv j y} := by rfl

@[simp]
theorem mem_vertexSlackDomain_iff {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) {y : Fin n → ℝ} :
    y ∈ vertexSlackDomain P hP hv ↔
      (∀ s, 0 ≤ y s) ∧ ∀ j, j ∉ P.activeFacets v → 0 < P.vertexSlackExpr hP hv j y := by rfl

/-- Homeomorphism between `P.vertexOpen v` and `vertexSlackDomain P hP hv`. -/
def vertexOpen_homeomorph_domain (P : GeomHPolytope F n) (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) :
    P.vertexOpen v ≃ₜ vertexSlackDomain P hP hv where
  toFun x := ⟨P.vertexSlackHomeomorph hP hv x.1.1, (mem_vertexSlackDomain_iff hP hv).mpr
    ⟨fun s ↦ by rw [vertexSlackHomeomorph_apply]; exact slack_nonneg_iff_mem_carrier.mpr x.1.2 _,
     fun j hj ↦ by
      rw [show P.vertexSlackHomeomorph hP hv x.1.1 =
          fun s ↦ P.slack x.1.1 (P.vertexActiveEquiv hv s).1 from
        funext fun s ↦ vertexSlackHomeomorph_apply hP hv x.1.1 s, vertexSlackExpr_slack]
      exact mem_vertexOpen_iff.mp x.2 j hj⟩⟩
  invFun y := ⟨⟨(P.vertexSlackHomeomorph hP hv).symm y.1,
    vertexSlackHomeomorph_symm_mem_carrier hP hv ((mem_vertexSlackDomain_iff hP hv).mp y.2).1
      (fun k ↦ (((mem_vertexSlackDomain_iff hP hv).mp y.2).2 _
        (P.vertexInactiveEquiv hv k).2).le)⟩,
    mem_vertexOpen_iff.mpr fun j hj ↦ by
      simpa only [← vertexSlackExpr_def] using ((mem_vertexSlackDomain_iff hP hv).mp y.2).2 j hj⟩
  left_inv x := Subtype.ext (Subtype.ext ((P.vertexSlackHomeomorph hP hv).symm_apply_apply x.1.1))
  right_inv y := Subtype.ext ((P.vertexSlackHomeomorph hP hv).apply_symm_apply y.1)
  continuous_toFun := ((P.vertexSlackHomeomorph hP hv).continuous.comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := (((P.vertexSlackHomeomorph hP hv).symm.continuous.comp
    continuous_subtype_val).subtype_mk _).subtype_mk _

@[simp]
theorem vertexOpen_homeomorph_domain_apply (P : GeomHPolytope F n)
    (hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (x : P.vertexOpen v) (s : Fin n) :
    (vertexOpen_homeomorph_domain P hP hv x).1 s =
      P.slack x.1.1 (P.vertexActiveEquiv hv s).1 :=
  vertexSlackHomeomorph_apply hP hv x.1.1 s

@[simp]
theorem vertexOpen_homeomorph_domain_symm_apply (P : GeomHPolytope F n)
    (hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (y : vertexSlackDomain P hP hv) :
    ((vertexOpen_homeomorph_domain P hP hv).symm y).1.1 =
      (P.vertexSlackHomeomorph hP hv).symm y.1 := by rfl

/-- Radial scaling from `v` in `Fin n → ℝ` corresponds to scaling active slacks around `0`. -/
theorem vertexSlackHomeomorph_symm_smul {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) (c : ℝ) (x : Fin n → ℝ) :
    (P.vertexSlackHomeomorph hP hv).symm (c • P.vertexSlackHomeomorph hP hv x) =
      v + c • (x - v) := by
  rw [Homeomorph.symm_apply_eq, vertexSlackHomeomorph_eq_mulVec_add,
    vertexSlackHomeomorph_eq_mulVec_add]
  have hv0 : vertexMatrix P hv *ᵥ v + (fun s ↦ P.bound (P.vertexActiveEquiv hv s).1) = 0 := by
    rw [← vertexSlackHomeomorph_eq_mulVec_add]; exact vertexSlackHomeomorph_vertex hP hv
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub]; ext s
  have hb : P.bound (P.vertexActiveEquiv hv s).1 = -(vertexMatrix P hv *ᵥ v) s :=
    eq_neg_of_add_eq_zero_right (congr_fun hv0 s)
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hb]; ring

private lemma mul_finset_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) : c * s.sup' hs f = s.sup' hs (fun i ↦ c * f i) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · refine le_antisymm ?_ (Finset.sup'_le hs _ fun i hi ↦
      mul_le_mul_of_nonneg_left (Finset.le_sup' f hi) hc)
    rw [← le_div_iff₀' hc_pos]
    exact Finset.sup'_le hs _ fun i hi ↦ (le_div_iff₀' hc_pos).mpr
      (Finset.le_sup' (fun j ↦ c * f j) hi)

/-- Positive-homogeneous Minkowski gauge cutting out the inactive strict inequalities of `P_v`:
`vertexConeGauge P hP hv y < 1 ↔ ∀ j ∉ P.activeFacets v, 0 < P.vertexSlackExpr hP hv j y`. -/
def vertexConeGauge (P : GeomHPolytope F n) (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) (y : Fin n → ℝ) : ℝ :=
  (Finset.univ : Finset (Option (Fin (Fintype.card F - n)))).sup' Finset.univ_nonempty
    (Option.elim' 0 fun k ↦
      -(aTilde P hP hv (P.vertexInactiveEquiv hv k).1 ⬝ᵥ y) /
        bTilde P hP hv (P.vertexInactiveEquiv hv k).1)

lemma vertexConeGauge_def (P : GeomHPolytope F n) (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) (y : Fin n → ℝ) :
    vertexConeGauge P hP hv y =
      (Finset.univ : Finset (Option (Fin (Fintype.card F - n)))).sup' Finset.univ_nonempty
        (Option.elim' 0 fun k ↦
          -(aTilde P hP hv (P.vertexInactiveEquiv hv k).1 ⬝ᵥ y) /
            bTilde P hP hv (P.vertexInactiveEquiv hv k).1) := by rfl

lemma vertexConeGauge_nonneg {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) (y : Fin n → ℝ) : 0 ≤ vertexConeGauge P hP hv y :=
  Finset.le_sup' (Option.elim' (0 : ℝ) fun k ↦ -(aTilde P hP hv
    (P.vertexInactiveEquiv hv k).1 ⬝ᵥ y) / bTilde P hP hv (P.vertexInactiveEquiv hv k).1)
    (Finset.mem_univ none)

lemma vertexConeGauge_smul {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) {c : ℝ} (hc : 0 ≤ c) (y : Fin n → ℝ) :
    vertexConeGauge P hP hv (c • y) = c * vertexConeGauge P hP hv y := by
  dsimp only [vertexConeGauge]; rw [mul_finset_sup' _ _ _ hc]; congr 1; ext o
  cases o with
  | none => simp
  | some k => simp only [Option.elim'_some, dotProduct_smul, smul_eq_mul]; ring

lemma continuous_vertexConeGauge {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) : Continuous (vertexConeGauge P hP hv) := by
  let g : Option (Fin (Fintype.card F - n)) → (Fin n → ℝ) → ℝ :=
    Option.elim' (fun _ ↦ 0) fun k y ↦
      -(aTilde P hP hv (P.vertexInactiveEquiv hv k).1 ⬝ᵥ y) /
        bTilde P hP hv (P.vertexInactiveEquiv hv k).1
  rw [show vertexConeGauge P hP hv =
      (Finset.univ : Finset (Option (Fin (Fintype.card F - n)))).sup' Finset.univ_nonempty g by
    ext y; rw [vertexConeGauge_def, Finset.sup'_apply]; congr 1; ext o; cases o <;> rfl]
  refine Continuous.finset_sup' _ fun o _ ↦ ?_
  cases o with
  | none => exact continuous_const
  | some k =>
    let L : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun y ↦ aTilde P hP hv (P.vertexInactiveEquiv hv k).1 ⬝ᵥ y
        map_add' := fun y₁ y₂ ↦ dotProduct_add _ y₁ y₂
        map_smul' := fun c y ↦ by simp [dotProduct_smul] }
    exact L.continuous_of_finiteDimensional.neg.div_const _

lemma vertexConeGauge_lt_one_iff {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) {y : Fin n → ℝ} :
    vertexConeGauge P hP hv y < 1 ↔
      ∀ j, j ∉ P.activeFacets v → 0 < P.vertexSlackExpr hP hv j y := by
  rw [vertexConeGauge, Finset.sup'_lt_iff]; constructor
  · intro h j hj
    let k := (P.vertexInactiveEquiv hv).symm ⟨j, hj⟩
    have hlt := h (some k) (Finset.mem_univ _)
    simp only [Option.elim'_some, show (P.vertexInactiveEquiv hv k).1 = j by simp [k]] at hlt
    rw [div_lt_one (bTilde_pos_of_notMem hP hv hj)] at hlt
    rw [vertexSlackExpr_eq_dotProduct_add]; linarith
  · intro h o _; cases o with
    | none => simp
    | some k =>
      have hk := (P.vertexInactiveEquiv hv k).2
      simp only [Option.elim'_some, div_lt_one (bTilde_pos_of_notMem hP hv hk)]
      have hpos := h _ hk; rw [vertexSlackExpr_eq_dotProduct_add] at hpos; linarith

/-- Radial homeomorphism `{x : E // M x < 1} ≃ₜ E` for a continuous positively homogeneous
nonnegative gauge `M : E → ℝ`. -/
private def radialGaugeHomeomorph {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [Module ℝ E] [ContinuousSMul ℝ E] (M : E → ℝ) (hM_nn : ∀ x, 0 ≤ M x)
    (hM_hom : ∀ (c : ℝ) (x : E), 0 ≤ c → M (c • x) = c * M x) (hM_cont : Continuous M) :
    {x : E // M x < 1} ≃ₜ E where
  toFun x := (1 - M x.1)⁻¹ • x.1
  invFun y := ⟨(1 + M y)⁻¹ • y, by
    have hpos : 0 ≤ (1 + M y)⁻¹ := inv_nonneg.mpr (by linarith [hM_nn y])
    rw [hM_hom _ y hpos, inv_mul_eq_div, div_lt_one (by linarith [hM_nn y])]
    linarith [hM_nn y]⟩
  left_inv x := Subtype.ext <| by
    dsimp only; have h1 : 0 < 1 - M x.1 := sub_pos.mpr x.2
    rw [hM_hom _ x.1 (inv_nonneg.mpr h1.le), show 1 + (1 - M x.1)⁻¹ * M x.1 = (1 - M x.1)⁻¹ by
      field_simp [h1.ne']; ring, inv_inv, smul_smul, mul_inv_cancel₀ h1.ne', one_smul]
  right_inv y := by
    dsimp only; have hpos : 0 < 1 + M y := add_pos_of_pos_of_nonneg one_pos (hM_nn y)
    rw [hM_hom _ y (inv_nonneg.mpr hpos.le), show 1 - (1 + M y)⁻¹ * M y = (1 + M y)⁻¹ by
      field_simp [hpos.ne']; ring, inv_inv, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  continuous_toFun := (((continuous_const : Continuous fun _ : {x : E // M x < 1} ↦
    (1 : ℝ)).sub (hM_cont.comp continuous_subtype_val)).inv₀
    fun x ↦ (sub_pos.mpr x.2).ne').smul continuous_subtype_val
  continuous_invFun := ((((continuous_const : Continuous fun _ : E ↦ (1 : ℝ)).add hM_cont).inv₀
    fun y ↦ (add_pos_of_pos_of_nonneg one_pos (hM_nn y)).ne').smul continuous_id).subtype_mk _

/-- Homeomorphism between `P.vertexOpen v` and `EuclideanQuadrant n` via radial scaling from
vertex `v` inside the vertex cone. -/
def vertexOpen_homeomorph_quadrant (P : GeomHPolytope F n) (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) : P.vertexOpen v ≃ₜ EuclideanQuadrant n :=
  let Φ := radialGaugeHomeomorph (vertexConeGauge P hP hv) (vertexConeGauge_nonneg hP hv)
    (fun _ y hc ↦ vertexConeGauge_smul hP hv hc y) (continuous_vertexConeGauge hP hv)
  let hToCont : Continuous (fun (q : EuclideanQuadrant n) s ↦ q.1 s) := continuous_pi fun s ↦
    (continuous_apply s).comp ((EuclideanSpace.equiv (Fin n) ℝ).continuous.comp
      continuous_subtype_val)
  let hSub : Continuous (fun y : vertexSlackDomain P hP hv ↦
      (⟨y.1, (vertexConeGauge_lt_one_iff hP hv).mpr
        ((mem_vertexSlackDomain_iff hP hv).mp y.2).2⟩ :
        {y : Fin n → ℝ // vertexConeGauge P hP hv y < 1})) :=
    (continuous_subtype_val : Continuous fun y : vertexSlackDomain P hP hv ↦ y.1).subtype_mk _
  let e : vertexSlackDomain P hP hv ≃ₜ EuclideanQuadrant n :=
    { toFun := fun y ↦ ⟨WithLp.toLp 2 (Φ ⟨y.1, (vertexConeGauge_lt_one_iff hP hv).mpr
          ((mem_vertexSlackDomain_iff hP hv).mp y.2).2⟩),
        fun s ↦ mul_nonneg (inv_nonneg.mpr (sub_pos.mpr ((vertexConeGauge_lt_one_iff hP hv).mpr
          ((mem_vertexSlackDomain_iff hP hv).mp y.2).2)).le)
          (((mem_vertexSlackDomain_iff hP hv).mp y.2).1 s)⟩
      invFun := fun q ↦
        let w := Φ.symm (fun s ↦ q.1 s)
        ⟨w.1, (mem_vertexSlackDomain_iff hP hv).mpr ⟨fun s ↦ mul_nonneg (inv_nonneg.mpr
          (add_pos_of_pos_of_nonneg one_pos (vertexConeGauge_nonneg hP hv _)).le) (q.2 s),
          (vertexConeGauge_lt_one_iff hP hv).mp w.2⟩⟩
      left_inv := fun y ↦ Subtype.ext <| by
        change (Φ.symm (Φ ⟨y.1, (vertexConeGauge_lt_one_iff hP hv).mpr
          ((mem_vertexSlackDomain_iff hP hv).mp y.2).2⟩)).1 = y.1
        rw [Φ.symm_apply_apply]
      right_inv := fun q ↦ EuclideanQuadrant.ext _ _
        (by ext s; exact congr_fun (Φ.right_inv (fun t ↦ q.1 t)) s)
      continuous_toFun := ((PiLp.continuous_toLp 2 _).comp (Φ.continuous.comp hSub)).subtype_mk _
      continuous_invFun := ((continuous_subtype_val (p := fun y : Fin n → ℝ ↦
        vertexConeGauge P hP hv y < 1)).comp (Φ.symm.continuous.comp hToCont)).subtype_mk _ }
  (vertexOpen_homeomorph_domain P hP hv).trans e

@[simp]
theorem vertexOpen_homeomorph_quadrant_apply_coord (P : GeomHPolytope F n)
    (hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (x : P.vertexOpen v) (s : Fin n) :
    (vertexOpen_homeomorph_quadrant P hP hv x).1 s =
      (1 - vertexConeGauge P hP hv (fun t ↦ P.slack x.1.1 (P.vertexActiveEquiv hv t).1))⁻¹ *
        P.slack x.1.1 (P.vertexActiveEquiv hv s).1 := by
  simp only [vertexOpen_homeomorph_quadrant, Homeomorph.trans_apply]
  change (1 - vertexConeGauge P hP hv (fun t ↦ (vertexOpen_homeomorph_domain P hP hv x).1 t))⁻¹ *
    (vertexOpen_homeomorph_domain P hP hv x).1 s = _
  simp [vertexOpen_homeomorph_domain_apply]

end VertexData

/-! ### 2. Complex vertex slice `S_v^P` and open cover `U_v` -/

section ComplexVertexSlice

variable {F : Type*} [Fintype F] {n : ℕ}

/-- Complex vertex slice `S_v^P ⊆ ℂ^n` of points with strictly positive inactive facet slacks. -/
def vertexComplexSlice (P : GeomHPolytope F n) (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) : Set (Fin n → ℂ) :=
  {z | ∀ j, j ∉ P.activeFacets v → 0 < P.vertexSlackExpr hP hv j (fun s ↦ ‖z s‖ ^ 2)}

lemma vertexComplexSlice_def (P : GeomHPolytope F n) (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) :
    vertexComplexSlice P hP hv = {z | ∀ j, j ∉ P.activeFacets v →
      0 < P.vertexSlackExpr hP hv j (fun s ↦ ‖z s‖ ^ 2)} := by rfl

@[simp]
theorem mem_vertexComplexSlice_iff {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) {z : Fin n → ℂ} :
    z ∈ vertexComplexSlice P hP hv ↔
      ∀ j, j ∉ P.activeFacets v → 0 < P.vertexSlackExpr hP hv j (fun s ↦ ‖z s‖ ^ 2) := by rfl

private def vertexComplexGauge (P : GeomHPolytope F n) (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) (z : Fin n → ℂ) : ℝ :=
  Real.sqrt (vertexConeGauge P hP hv fun s ↦ ‖z s‖ ^ 2)

private lemma vertexComplexGauge_smul {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) {c : ℝ} (hc : 0 ≤ c) (z : Fin n → ℂ) :
    vertexComplexGauge P hP hv (c • z) = c * vertexComplexGauge P hP hv z := by
  have hsq : (fun s ↦ ‖(c • z) s‖ ^ 2) = (c ^ 2) • (fun s ↦ ‖z s‖ ^ 2) := by
    ext s; rw [Pi.smul_apply, Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hc, mul_pow, Pi.smul_apply, smul_eq_mul]
  dsimp only [vertexComplexGauge]
  rw [hsq, vertexConeGauge_smul hP hv (sq_nonneg c), Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- `S_v^P` is open in `Fin n → ℂ`. -/
theorem isOpen_vertexComplexSlice (P : GeomHPolytope F n) (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) : IsOpen (vertexComplexSlice P hP hv) := by
  classical
  rw [show vertexComplexSlice P hP hv = ⋂ j : {j : F // j ∉ P.activeFacets v},
      {z : Fin n → ℂ | 0 < P.vertexSlackExpr hP hv j.1 (fun s ↦ ‖z s‖ ^ 2)} by ext z; simp]
  exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const <|
    (contDiff_vertexSlackExpr hP hv j.1).continuous.comp
      (continuous_pi fun s ↦ (continuous_norm.comp (continuous_apply s)).pow 2)

/-- Open-set wrapper for `vertexComplexSlice P hP hv`. -/
def vertexComplexSliceOpens (P : GeomHPolytope F n) (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) : TopologicalSpace.Opens (Fin n → ℂ) :=
  ⟨vertexComplexSlice P hP hv, isOpen_vertexComplexSlice P hP hv⟩

@[simp]
theorem coe_vertexComplexSliceOpens (P : GeomHPolytope F n) (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) :
    ((vertexComplexSliceOpens P hP hv : TopologicalSpace.Opens (Fin n → ℂ)) :
      Set (Fin n → ℂ)) = vertexComplexSlice P hP hv := by rfl

@[simp]
theorem mem_vertexComplexSliceOpens_iff {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) {z : Fin n → ℂ} :
    z ∈ vertexComplexSliceOpens P hP hv ↔ z ∈ vertexComplexSlice P hP hv := by rfl

/-- `0 ∈ S_v^P`. -/
theorem zero_mem_vertexComplexSlice (P : GeomHPolytope F n) (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) : (0 : Fin n → ℂ) ∈ vertexComplexSlice P hP hv := by
  intro j hj
  rw [show (fun s ↦ ‖(0 : Fin n → ℂ) s‖ ^ 2) = 0 by ext s; simp,
    vertexSlackExpr_eq_dotProduct_add, dotProduct_zero, zero_add]
  exact bTilde_pos_of_notMem hP hv hj

/-- `(Fin n → Circle)`-invariance of `S_v^P`. -/
theorem vertexComplexSlice_torus_inv (P : GeomHPolytope F n) (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) (t : Fin n → Circle) {z : Fin n → ℂ}
    (hz : z ∈ vertexComplexSlice P hP hv) : torusSmul t z ∈ vertexComplexSlice P hP hv := by
  intro j hj
  rw [show (fun s ↦ ‖torusSmul t z s‖ ^ 2) = fun s ↦ ‖z s‖ ^ 2 by
    ext s; rw [torusSmul_apply, norm_mul, Circle.norm_coe, one_mul]]
  exact hz j hj

/-- Star-convexity of `nonnegSlice (vertexComplexSlice P hP hv)` at `0`. -/
theorem starConvex_vertexComplexSlice_nonnegSlice (P : GeomHPolytope F n)
    (hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ} (hv : v ∈ P.vertices) :
    StarConvex ℝ 0 (nonnegSlice (vertexComplexSlice P hP hv)) := by
  rw [starConvex_zero_iff]; intro R hR a ha0 ha1; rw [mem_nonnegSlice_iff] at hR ⊢
  refine ⟨fun s ↦ mul_nonneg ha0 (hR.1 s), fun j hj ↦ ?_⟩
  rw [show (fun s ↦ ‖complexOfReal (a • R) s‖ ^ 2) =
      (a ^ 2) • (fun s ↦ ‖complexOfReal R s‖ ^ 2) by
    ext s; simp only [Pi.smul_apply, complexOfReal_apply, smul_eq_mul, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, mul_pow],
    vertexSlackExpr_eq_dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hR_expr := hR.2 j hj; rw [vertexSlackExpr_eq_dotProduct_add] at hR_expr
  have hb := bTilde_pos_of_notMem hP hv hj; have ha2_le : a ^ 2 ≤ 1 := by nlinarith
  rw [show a ^ 2 * (aTilde P hP hv j ⬝ᵥ fun s ↦ ‖complexOfReal R s‖ ^ 2) + bTilde P hP hv j =
      (1 - a ^ 2) * bTilde P hP hv j + a ^ 2 * (aTilde P hP hv j ⬝ᵥ
        (fun s ↦ ‖complexOfReal R s‖ ^ 2) + bTilde P hP hv j) by ring]
  rcases eq_or_lt_of_le (sq_nonneg a) with ha2_0 | ha2_pos
  · rw [← ha2_0]; simp [hb]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ha2_le) hb.le)
      (mul_pos ha2_pos hR_expr)

/-- Explicit homeomorphism `S_v^P ≃ₜ (Fin n → ℂ)` via radial scaling. -/
def vertexComplexSlice_homeomorph_complex (P : GeomHPolytope F n)
    (hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ} (hv : v ∈ P.vertices) :
    vertexComplexSlice P hP hv ≃ₜ (Fin n → ℂ) :=
  let hEq : vertexComplexSlice P hP hv = {z | vertexComplexGauge P hP hv z < 1} := by
    ext z; change z ∈ vertexComplexSlice P hP hv ↔ vertexComplexGauge P hP hv z < 1
    rw [mem_vertexComplexSlice_iff, vertexComplexGauge, Real.sqrt_lt' one_pos, one_pow,
      vertexConeGauge_lt_one_iff hP hv]
  (Homeomorph.setCongr hEq).trans (radialGaugeHomeomorph (vertexComplexGauge P hP hv)
    (fun _ ↦ Real.sqrt_nonneg _) (fun _ z hc ↦ vertexComplexGauge_smul hP hv hc z)
    (Real.continuous_sqrt.comp ((continuous_vertexConeGauge hP hv).comp
      (continuous_pi fun s ↦ (continuous_norm.comp (continuous_apply s)).pow 2))))

@[simp]
theorem vertexComplexSlice_homeomorph_complex_apply (P : GeomHPolytope F n)
    (hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (z : vertexComplexSlice P hP hv) :
    vertexComplexSlice_homeomorph_complex P hP hv z =
      (1 - Real.sqrt (vertexConeGauge P hP hv fun s ↦ ‖z.1 s‖ ^ 2))⁻¹ • z.1 := by rfl

/-- Complex open chart domain `U_v = ρ_P⁻¹(P_v) ⊆ 𝒵_P`. -/
def complexVertexOpen (P : GeomHPolytope F n) [hP : Fact P.IsCompactSimpleHPolytope]
    {v : Fin n → ℝ} (_hv : v ∈ P.vertices) : Set P.QuadricComplexMomentAngle :=
  P.complexOrbitProj hP.out ⁻¹' P.vertexOpen v

lemma complexVertexOpen_def (P : GeomHPolytope F n) [hP : Fact P.IsCompactSimpleHPolytope]
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) :
    complexVertexOpen P hv = P.complexOrbitProj hP.out ⁻¹' P.vertexOpen v := by rfl

@[simp]
theorem mem_complexVertexOpen_iff {P : GeomHPolytope F n} {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    [hP : Fact P.IsCompactSimpleHPolytope] {z : P.QuadricComplexMomentAngle} :
    z ∈ complexVertexOpen P hv ↔ P.complexOrbitProj hP.out z ∈ P.vertexOpen v := by rfl

theorem isOpen_complexVertexOpen (P : GeomHPolytope F n) [hP : Fact P.IsCompactSimpleHPolytope]
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) : IsOpen (complexVertexOpen P hv) :=
  (P.isOpen_vertexOpen v).preimage (continuous_complexOrbitProj hP.out)

/-- Open-submanifold wrapper for `complexVertexOpen P hv`. -/
def complexVertexOpens (P : GeomHPolytope F n) [hP : Fact P.IsCompactSimpleHPolytope]
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) :
    TopologicalSpace.Opens P.QuadricComplexMomentAngle :=
  ⟨complexVertexOpen P hv, isOpen_complexVertexOpen P hv⟩

@[simp]
theorem coe_complexVertexOpens (P : GeomHPolytope F n) [hP : Fact P.IsCompactSimpleHPolytope]
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) :
    ((complexVertexOpens P hv : TopologicalSpace.Opens P.QuadricComplexMomentAngle) :
      Set P.QuadricComplexMomentAngle) = complexVertexOpen P hv := by rfl

@[simp]
theorem mem_complexVertexOpens_iff {P : GeomHPolytope F n} {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    [hP : Fact P.IsCompactSimpleHPolytope] {z : P.QuadricComplexMomentAngle} :
    z ∈ complexVertexOpens P hv ↔ z ∈ complexVertexOpen P hv := by rfl

/-- Coordinate characterization `U_v = {z ∈ 𝒵_P | ∀ j ∉ ω_v, z_j ≠ 0}`. -/
theorem complexVertexOpen_eq (P : GeomHPolytope F n) [hP : Fact P.IsCompactSimpleHPolytope]
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) :
    complexVertexOpen P hv =
      {z : P.QuadricComplexMomentAngle | ∀ j, j ∉ P.activeFacets v → (z : F → ℂ) j ≠ 0} := by
  ext z; rw [mem_complexVertexOpen_iff, mem_vertexOpen_iff]
  refine ⟨fun h j hj hz0 ↦ ?_, fun h j hj ↦ ?_⟩
  · have hpos := h j hj; rw [slack_complexOrbitProj hP.out z j, hz0, norm_zero] at hpos
    norm_num at hpos
  · rw [slack_complexOrbitProj hP.out z j]; exact sq_pos_of_pos (norm_pos_iff.mpr (h j hj))

theorem complexVertexOpen_torus_inv (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (t : F → Circle) {z : P.QuadricComplexMomentAngle} (hz : z ∈ complexVertexOpen P hv) :
    t • z ∈ complexVertexOpen P hv := by
  rw [mem_complexVertexOpen_iff, complexOrbitProj_smul]; exact hz

/-- Splitting `(t₁, t₂) : (Fin n → Circle) × (Fin (card F - n) → Circle)` into `F → Circle`
according to active and inactive facets at vertex `v`. -/
def vertexSplitTorus (P : GeomHPolytope F n) {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (t₁ : Fin n → Circle) (t₂ : Fin (Fintype.card F - n) → Circle) : F → Circle :=
  Sum.elim t₁ t₂ ∘ (P.vertexFacetSplitEquiv hv).symm

@[simp]
theorem vertexSplitTorus_active (P : GeomHPolytope F n) {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (t₁ : Fin n → Circle) (t₂ : Fin (Fintype.card F - n) → Circle) (s : Fin n) :
    vertexSplitTorus P hv t₁ t₂ (P.vertexActiveEquiv hv s).1 = t₁ s := by
  rw [vertexSplitTorus, Function.comp_apply, ← P.vertexFacetSplitEquiv_inl hv s,
    Equiv.symm_apply_apply, Sum.elim_inl]

@[simp]
theorem vertexSplitTorus_inactive (P : GeomHPolytope F n) {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (t₁ : Fin n → Circle) (t₂ : Fin (Fintype.card F - n) → Circle)
    (k : Fin (Fintype.card F - n)) :
    vertexSplitTorus P hv t₁ t₂ (P.vertexInactiveEquiv hv k).1 = t₂ k := by
  rw [vertexSplitTorus, Function.comp_apply, ← P.vertexFacetSplitEquiv_inr hv k,
    Equiv.symm_apply_apply, Sum.elim_inr]

private lemma exists_active_eq (P : GeomHPolytope F n) {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    {f : F} (hf : f ∈ P.activeFacets v) : ∃ s : Fin n, (P.vertexActiveEquiv hv s).1 = f :=
  ⟨(P.vertexActiveEquiv hv).symm ⟨f, hf⟩, by simp⟩

private lemma exists_inactive_eq (P : GeomHPolytope F n) {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    {f : F} (hf : f ∉ P.activeFacets v) :
    ∃ k : Fin (Fintype.card F - n), (P.vertexInactiveEquiv hv k).1 = f :=
  ⟨(P.vertexInactiveEquiv hv).symm ⟨f, hf⟩, by simp⟩

private lemma complexVertexOpen_active_mem_slice {P : GeomHPolytope F n}
    [hP : Fact P.IsCompactSimpleHPolytope] {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    {z : P.QuadricComplexMomentAngle} (hz : z ∈ complexVertexOpen P hv) :
    (fun s ↦ (z : F → ℂ) (P.vertexActiveEquiv hv s).1) ∈ vertexComplexSlice P hP.out hv := by
  intro j hj
  rw [show (fun s ↦ ‖(z : F → ℂ) (P.vertexActiveEquiv hv s).1‖ ^ 2) = fun s ↦
      P.slack (P.complexOrbitProj hP.out z).1 (P.vertexActiveEquiv hv s).1 from
    funext fun s ↦ (slack_complexOrbitProj hP.out z _).symm, vertexSlackExpr_slack]
  exact mem_vertexOpen_iff.mp hz j hj

private def complexVertexOpen_invRaw (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (y : Fin n → ℂ) (φ : Fin (Fintype.card F - n) → Circle) : F → ℂ := fun f ↦
  match (P.vertexFacetSplitEquiv hv).symm f with
  | Sum.inl s => y s
  | Sum.inr k => (Real.sqrt (P.vertexSlackExpr hP.out hv (P.vertexInactiveEquiv hv k).1
      (fun s ↦ ‖y s‖ ^ 2)) : ℂ) * (φ k : ℂ)

private lemma complexVertexOpen_invRaw_active (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (y : Fin n → ℂ) (φ : Fin (Fintype.card F - n) → Circle) (s : Fin n) :
    complexVertexOpen_invRaw P hv y φ (P.vertexActiveEquiv hv s).1 = y s := by
  dsimp only [complexVertexOpen_invRaw]
  rw [← P.vertexFacetSplitEquiv_inl hv s, Equiv.symm_apply_apply]

private lemma complexVertexOpen_invRaw_inactive (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (y : Fin n → ℂ) (φ : Fin (Fintype.card F - n) → Circle) (k : Fin (Fintype.card F - n)) :
    complexVertexOpen_invRaw P hv y φ (P.vertexInactiveEquiv hv k).1 =
      (Real.sqrt (P.vertexSlackExpr hP.out hv (P.vertexInactiveEquiv hv k).1
        (fun s ↦ ‖y s‖ ^ 2)) : ℂ) * (φ k : ℂ) := by
  dsimp only [complexVertexOpen_invRaw]
  rw [show (P.vertexFacetSplitEquiv hv).symm (P.vertexInactiveEquiv hv k).1 = Sum.inr k by
    rw [← P.vertexFacetSplitEquiv_inr hv k, Equiv.symm_apply_apply]]

private lemma complexVertexOpen_invRaw_mem (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    {y : Fin n → ℂ} (hy : y ∈ vertexComplexSlice P hP.out hv)
    (φ : Fin (Fintype.card F - n) → Circle) :
    complexVertexOpen_invRaw P hv y φ ∈ P.quadricComplexMomentAngleSet := by
  classical
  refine mem_quadricComplexMomentAngleSet_iff.mpr
    ⟨(P.vertexSlackHomeomorph hP.out hv).symm (fun s ↦ ‖y s‖ ^ 2),
      vertexSlackHomeomorph_symm_mem_carrier hP.out hv (fun _ ↦ sq_nonneg _)
        (fun k ↦ (hy _ (P.vertexInactiveEquiv hv k).2).le), fun f ↦ ?_⟩
  by_cases hf : f ∈ P.activeFacets v
  · obtain ⟨s, rfl⟩ := exists_active_eq P hv hf
    rw [complexVertexOpen_invRaw_active, slack_vertexSlackHomeomorph_symm_active]
  · obtain ⟨k, rfl⟩ := exists_inactive_eq P hv hf
    rw [complexVertexOpen_invRaw_inactive, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (hy _ (P.vertexInactiveEquiv hv k).2).le, vertexSlackExpr_def]

private lemma complexVertexOpen_invRaw_mem_open (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    {y : Fin n → ℂ} (hy : y ∈ vertexComplexSlice P hP.out hv)
    (φ : Fin (Fintype.card F - n) → Circle) :
    (⟨complexVertexOpen_invRaw P hv y φ,
      complexVertexOpen_invRaw_mem P hv hy φ⟩ : P.QuadricComplexMomentAngle) ∈
      complexVertexOpen P hv := by
  rw [complexVertexOpen_eq]; intro j hj; obtain ⟨k, rfl⟩ := exists_inactive_eq P hv hj
  change complexVertexOpen_invRaw P hv y φ (P.vertexInactiveEquiv hv k).1 ≠ 0
  rw [complexVertexOpen_invRaw_inactive]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr
    (hy _ (P.vertexInactiveEquiv hv k).2))) (φ k).coe_ne_zero

private lemma normalizeCircle_mul_circle {w : ℂ} (hw : w ≠ 0) (t : Circle) :
    normalizeCircle ((t : ℂ) * w) = t * normalizeCircle w := by
  apply Circle.ext; rw [Circle.coe_mul, coe_normalizeCircle (mul_ne_zero t.coe_ne_zero hw),
    coe_normalizeCircle hw, norm_mul, Circle.norm_coe, one_mul, mul_div_assoc]

private lemma normalizeCircle_pos_mul_circle {r : ℝ} (hr : 0 < r) (t : Circle) :
    normalizeCircle ((r : ℂ) * (t : ℂ)) = t := by
  apply Circle.ext
  rw [coe_normalizeCircle (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') t.coe_ne_zero),
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, Circle.norm_coe, mul_one,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')]

/-- Relation between `Circle.exp (Complex.arg w)` and `normalizeCircle w` for `w ≠ 0`. -/
lemma circleExp_arg_eq_normalizeCircle {w : ℂ} (hw : w ≠ 0) :
    Circle.exp (Complex.arg w) = normalizeCircle w := by
  apply Circle.ext; rw [Circle.coe_exp, coe_normalizeCircle hw,
    eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)), mul_comm,
    Complex.norm_mul_exp_arg_mul_I]

private lemma contMDiffAt_normalizeCircle {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {w : M → ℂ} {x₀ : M} (hw : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ w x₀) (hw0 : w x₀ ≠ 0) :
    ContMDiffAt I (𝓡 1) ∞ (fun x ↦ normalizeCircle (w x)) x₀ := by
  let ζ : Circle := normalizeCircle (w x₀)
  let g : M → ℂ := fun x ↦ starRingEnd ℂ (ζ : ℂ) * w x
  have hg0 : g x₀ = (‖w x₀‖ : ℂ) := by
    dsimp only [g, ζ]; rw [coe_normalizeCircle hw0, map_div₀, Complex.conj_ofReal,
      div_mul_eq_mul_div, Complex.conj_mul']
    field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw0)]
  have hre0 : 0 < (g x₀).re := by rw [hg0, Complex.ofReal_re]; exact norm_pos_iff.mpr hw0
  have heq : (fun x ↦ normalizeCircle (w x)) =ᶠ[𝓝 x₀]
      fun x ↦ ζ * Circle.exp (Complex.arg (g x)) := by
    filter_upwards [(Complex.continuous_re.continuousAt.comp
      (continuous_const.continuousAt.mul hw.continuousAt)).eventually (isOpen_Ioi.mem_nhds hre0)]
      with x hx_re
    have hgx_ne : g x ≠ 0 := Complex.slitPlane_ne_zero (Or.inl hx_re)
    have hwx_ne : w x ≠ 0 := fun h0 ↦ hgx_ne (by simp [g, h0])
    rw [circleExp_arg_eq_normalizeCircle hgx_ne]; apply Circle.ext
    rw [Circle.coe_mul, coe_normalizeCircle hgx_ne, coe_normalizeCircle hwx_ne,
      show ‖g x‖ = ‖w x‖ by dsimp only [g]; rw [norm_mul, Complex.norm_conj, Circle.norm_coe,
        one_mul], mul_div_assoc', ← mul_assoc, show (ζ : ℂ) * starRingEnd ℂ (ζ : ℂ) = 1 by
        rw [mul_comm, Complex.conj_mul', Circle.norm_coe]; norm_num, one_mul]
  exact (contMDiffAt_mul_left.comp x₀ (contMDiff_circleExp.contMDiffAt.comp x₀
    ((Complex.contDiffAt_arg (Or.inl hre0)).contMDiffAt.comp x₀
      ((contDiff_const.mul contDiff_id).contDiffAt.contMDiffAt.comp x₀
        hw)))).congr_of_eventuallyEq heq

/-- Explicit `C^∞` diffeomorphism `U_v ≃ₘ^∞ (S_v^P × (Fin (card F - n) → Circle))`. -/
def complexVertexOpen_diffeomorph (P : GeomHPolytope F n) [hP : Fact P.IsCompactSimpleHPolytope]
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) :
    complexVertexOpens P hv ≃ₘ^∞⟮
      𝓡 (Fintype.card F + n),
      𝓘(ℝ, Fin n → ℂ).prod (ModelWithCorners.pi fun _ : Fin (Fintype.card F - n) ↦ 𝓡 1)⟯
      vertexComplexSliceOpens P hP.out hv × (Fin (Fintype.card F - n) → Circle) where
  toFun z :=
    (⟨fun s ↦ (z.1 : F → ℂ) (P.vertexActiveEquiv hv s).1, (mem_vertexComplexSliceOpens_iff hP.out
      hv).mpr (complexVertexOpen_active_mem_slice hv ((mem_complexVertexOpens_iff hv).mp z.2))⟩,
     fun k ↦ normalizeCircle ((z.1 : F → ℂ) (P.vertexInactiveEquiv hv k).1))
  invFun p :=
    ⟨⟨complexVertexOpen_invRaw P hv p.1.1 p.2, complexVertexOpen_invRaw_mem P hv
      ((mem_vertexComplexSliceOpens_iff hP.out hv).mp p.1.2) p.2⟩,
      (mem_complexVertexOpens_iff hv).mpr (complexVertexOpen_invRaw_mem_open P hv
        ((mem_vertexComplexSliceOpens_iff hP.out hv).mp p.1.2) p.2)⟩
  left_inv z := Subtype.ext <| QuadricComplexMomentAngle.ext <| by
    classical
    ext f
    by_cases hf : f ∈ P.activeFacets v
    · obtain ⟨s, rfl⟩ := exists_active_eq P hv hf
      exact complexVertexOpen_invRaw_active P hv _ _ s
    · obtain ⟨k, rfl⟩ := exists_inactive_eq P hv hf
      dsimp only; rw [complexVertexOpen_invRaw_inactive,
        show (fun s ↦ ‖(z.1 : F → ℂ) (P.vertexActiveEquiv hv s).1‖ ^ 2) = fun s ↦
            P.slack (P.complexOrbitProj hP.out z.1).1 (P.vertexActiveEquiv hv s).1 from
          funext fun s ↦ (slack_complexOrbitProj hP.out z.1 _).symm,
        vertexSlackExpr_slack, slack_complexOrbitProj, Real.sqrt_sq (norm_nonneg _), mul_comm,
        coe_normalizeCircle_mul_norm (((Set.ext_iff.mp (complexVertexOpen_eq P hv) z.1).mp
          ((mem_complexVertexOpens_iff hv).mp z.2)) _ (P.vertexInactiveEquiv hv k).2)]
  right_inv p := by
    ext1
    · apply Subtype.ext; ext s; exact complexVertexOpen_invRaw_active P hv p.1.1 p.2 s
    · ext k; dsimp only; rw [complexVertexOpen_invRaw_inactive]
      exact congrArg Subtype.val (normalizeCircle_pos_mul_circle (Real.sqrt_pos.mpr
        (((mem_vertexComplexSliceOpens_iff hP.out hv).mp p.1.2) _
          (P.vertexInactiveEquiv hv k).2)) (p.2 k))
  contMDiff_toFun := by
    refine ContMDiff.prodMk ?_ (contMDiff_pi_iff.mpr fun k z₀ ↦ ?_)
    · rw [← ContMDiff.subtypeVal_comp_iff, contMDiff_pi_module_iff]
      intro s z₀
      exact ((contDiff_apply ℝ (fun _ : F ↦ ℂ) (P.vertexActiveEquiv hv s).1).contMDiff.comp
        ((P.isSmoothEmbedding_quadricComplex_val).contMDiff.comp
          contMDiff_subtype_val)).contMDiffAt
    · have hmem := (Set.ext_iff.mp (complexVertexOpen_eq P hv) z₀.1).mp
        ((mem_complexVertexOpens_iff hv).mp z₀.2)
      exact contMDiffAt_normalizeCircle ((contDiff_apply ℝ (fun _ : F ↦ ℂ) _).contMDiff.comp
        ((P.isSmoothEmbedding_quadricComplex_val).contMDiff.comp
          contMDiff_subtype_val)).contMDiffAt (hmem _ (P.vertexInactiveEquiv hv k).2)
  contMDiff_invFun := by
    rw [← ContMDiff.subtypeVal_comp_iff, contMDiff_quadricComplex_iff P le_rfl,
      contMDiff_pi_module_iff]
    intro f p
    change ContMDiffAt (𝓘(ℝ, Fin n → ℂ).prod
        (ModelWithCorners.pi fun _ : Fin (Fintype.card F - n) ↦ 𝓡 1)) 𝓘(ℝ, ℂ) ∞
      (fun q ↦ complexVertexOpen_invRaw P hv q.1.1 q.2 f) p
    dsimp only [complexVertexOpen_invRaw]
    have hp1 : ContMDiff (𝓘(ℝ, Fin n → ℂ).prod (ModelWithCorners.pi fun _ :
        Fin (Fintype.card F - n) ↦ 𝓡 1)) 𝓘(ℝ, Fin n → ℂ) ∞
        (fun q : vertexComplexSliceOpens P hP.out hv × (Fin (Fintype.card F - n) → Circle) ↦
          (q.1 : Fin n → ℂ)) := contMDiff_subtype_val.comp contMDiff_fst
    cases (P.vertexFacetSplitEquiv hv).symm f with
    | inl s => exact ((contDiff_apply ℝ (fun _ : Fin n ↦ ℂ) s).contMDiff.comp hp1).contMDiffAt
    | inr k =>
      have hp_mem := (mem_vertexComplexSliceOpens_iff hP.out hv).mp p.1.2
      have hR : ContDiff ℝ ∞ (fun y : Fin n → ℂ ↦ P.vertexSlackExpr hP.out hv
          (P.vertexInactiveEquiv hv k).1 (fun s ↦ ‖y s‖ ^ 2)) :=
        (contDiff_vertexSlackExpr hP.out hv _).comp (contDiff_pi.mpr fun s ↦
          (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ (fun _ ↦ ℂ) s))
      have h1 := (Complex.ofRealCLM.contDiff.contDiffAt.comp _
        ((Real.contDiffAt_sqrt (hp_mem _ (P.vertexInactiveEquiv hv k).2).ne').comp p.1.1
          hR.contDiffAt)).contMDiffAt.comp p (hp1 p)
      have hproj : ContMDiff (ModelWithCorners.pi fun _ : Fin (Fintype.card F - n) ↦ 𝓡 1)
          (𝓡 1) ∞ (fun φ : Fin (Fintype.card F - n) → Circle ↦ φ k) := contMDiff_apply
      have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun c : Circle ↦ (c : ℂ)) :=
        @contMDiff_coe_sphere ℂ _ _ ∞ 1 finrank_real_complex_fact'
      exact contDiff_mul.contDiffAt.contMDiffAt.comp p
        (h1.prodMk_space ((hcoe.comp hproj).comp contMDiff_snd).contMDiffAt)

@[simp]
theorem complexVertexOpen_diffeomorph_apply_fst (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (z : complexVertexOpens P hv) (s : Fin n) :
    ((complexVertexOpen_diffeomorph P hv z).1 : Fin n → ℂ) s =
      (z.1 : F → ℂ) (P.vertexActiveEquiv hv s).1 := by rfl

@[simp]
theorem complexVertexOpen_diffeomorph_apply_snd (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (z : complexVertexOpens P hv) (k : Fin (Fintype.card F - n)) :
    (complexVertexOpen_diffeomorph P hv z).2 k =
      normalizeCircle ((z.1 : F → ℂ) (P.vertexInactiveEquiv hv k).1) := by rfl

@[simp]
theorem complexVertexOpen_diffeomorph_symm_active (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (p : vertexComplexSliceOpens P hP.out hv × (Fin (Fintype.card F - n) → Circle))
    (s : Fin n) :
    (((complexVertexOpen_diffeomorph P hv).symm p).1 : F → ℂ) (P.vertexActiveEquiv hv s).1 =
      (p.1 : Fin n → ℂ) s :=
  complexVertexOpen_invRaw_active P hv p.1.1 p.2 s

@[simp]
theorem complexVertexOpen_diffeomorph_symm_inactive (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (p : vertexComplexSliceOpens P hP.out hv × (Fin (Fintype.card F - n) → Circle))
    (k : Fin (Fintype.card F - n)) :
    (((complexVertexOpen_diffeomorph P hv).symm p).1 : F → ℂ) (P.vertexInactiveEquiv hv k).1 =
      (Real.sqrt (P.vertexSlackExpr hP.out hv (P.vertexInactiveEquiv hv k).1
        (fun s ↦ ‖(p.1 : Fin n → ℂ) s‖ ^ 2)) : ℂ) * (p.2 k : ℂ) :=
  complexVertexOpen_invRaw_inactive P hv p.1.1 p.2 k

/-- `(Fin n → Circle) × (Fin (card F - n) → Circle)`-equivariance of
`complexVertexOpen_diffeomorph`. -/
theorem complexVertexOpen_diffeomorph_equivariant (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (t₁ : Fin n → Circle) (t₂ : Fin (Fintype.card F - n) → Circle)
    (z : complexVertexOpens P hv) :
    let tz : complexVertexOpens P hv :=
      ⟨vertexSplitTorus P hv t₁ t₂ • z.1,
        (mem_complexVertexOpens_iff hv).mpr (complexVertexOpen_torus_inv P hv
          (vertexSplitTorus P hv t₁ t₂) ((mem_complexVertexOpens_iff hv).mp z.2))⟩
    ((complexVertexOpen_diffeomorph P hv tz).1 : Fin n → ℂ) =
        torusSmul t₁ (complexVertexOpen_diffeomorph P hv z).1.1 ∧
      (complexVertexOpen_diffeomorph P hv tz).2 =
        t₂ * (complexVertexOpen_diffeomorph P hv z).2 := by
  refine ⟨?_, ?_⟩
  · ext s; rw [complexVertexOpen_diffeomorph_apply_fst, torusSmul_apply,
      complexVertexOpen_diffeomorph_apply_fst, smul_quadricComplex_val, vertexSplitTorus_active]
  · funext k; rw [complexVertexOpen_diffeomorph_apply_snd, Pi.mul_apply,
      complexVertexOpen_diffeomorph_apply_snd, smul_quadricComplex_val, vertexSplitTorus_inactive]
    exact normalizeCircle_mul_circle (((Set.ext_iff.mp (complexVertexOpen_eq P hv) z.1).mp
      ((mem_complexVertexOpens_iff hv).mp z.2)) _ (P.vertexInactiveEquiv hv k).2) (t₂ k)

/-- Transition formulas on `U_v ∩ U_w` expressing `w`-chart coordinates in terms of `v`-chart
coordinates `(y_v, φ_v)`. -/
theorem complexVertexOpen_transition [DecidableEq F] (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] {v w : Fin n → ℝ} (hv : v ∈ P.vertices)
    (hw : w ∈ P.vertices) {z : P.QuadricComplexMomentAngle}
    (hzv : z ∈ complexVertexOpen P hv) (hzw : z ∈ complexVertexOpen P hw) :
    let zv : complexVertexOpens P hv := ⟨z, (mem_complexVertexOpens_iff hv).mpr hzv⟩
    let zw : complexVertexOpens P hw := ⟨z, (mem_complexVertexOpens_iff hw).mpr hzw⟩
    let yv := ((complexVertexOpen_diffeomorph P hv zv).1 : Fin n → ℂ)
    let φv := (complexVertexOpen_diffeomorph P hv zv).2
    let yw := ((complexVertexOpen_diffeomorph P hw zw).1 : Fin n → ℂ)
    let φw := (complexVertexOpen_diffeomorph P hw zw).2
    (∀ s : Fin n,
      let js := (P.vertexActiveEquiv hw s).1
      yw s =
        if hmem : js ∈ P.activeFacets v then
          yv ((P.vertexActiveEquiv hv).symm ⟨js, hmem⟩)
        else
          (Real.sqrt (P.vertexSlackExpr hP.out hv js (fun t ↦ ‖yv t‖ ^ 2)) : ℂ) *
            (φv ((P.vertexInactiveEquiv hv).symm ⟨js, hmem⟩) : ℂ)) ∧
    (∀ k : Fin (Fintype.card F - n),
      let j := (P.vertexInactiveEquiv hw k).1
      φw k =
        if hmem : j ∈ P.activeFacets v then
          Circle.exp (Complex.arg (yv ((P.vertexActiveEquiv hv).symm ⟨j, hmem⟩)))
        else
          φv ((P.vertexInactiveEquiv hv).symm ⟨j, hmem⟩)) := by
  dsimp only; constructor
  · intro s; split_ifs with hmem
    · simp
    · set js := (P.vertexActiveEquiv hw s).1
      rw [complexVertexOpen_diffeomorph_apply_fst, complexVertexOpen_diffeomorph_apply_snd,
        show (P.vertexInactiveEquiv hv ((P.vertexInactiveEquiv hv).symm ⟨js, hmem⟩)).1 = js by
          simp,
        show (fun t ↦ ‖((complexVertexOpen_diffeomorph P hv
            ⟨z, (mem_complexVertexOpens_iff hv).mpr hzv⟩).1 : Fin n → ℂ) t‖ ^ 2) =
          fun t ↦ P.slack (P.complexOrbitProj hP.out z).1 (P.vertexActiveEquiv hv t).1 from
        funext fun t ↦ (slack_complexOrbitProj hP.out z _).symm, vertexSlackExpr_slack,
        slack_complexOrbitProj, Real.sqrt_sq (norm_nonneg _), mul_comm,
        coe_normalizeCircle_mul_norm ((Set.ext_iff.mp (complexVertexOpen_eq P hv) z).mp
          hzv js hmem)]
  · intro k; split_ifs with hmem
    · set j := (P.vertexInactiveEquiv hw k).1
      rw [complexVertexOpen_diffeomorph_apply_snd, complexVertexOpen_diffeomorph_apply_fst,
        show (P.vertexActiveEquiv hv ((P.vertexActiveEquiv hv).symm ⟨j, hmem⟩)).1 = j by simp]
      exact (circleExp_arg_eq_normalizeCircle ((Set.ext_iff.mp (complexVertexOpen_eq P hw) z).mp
        hzw j (P.vertexInactiveEquiv hw k).2)).symm
    · simp [complexVertexOpen_diffeomorph_apply_snd]

end ComplexVertexSlice

/-! ### 3. Real vertex slice `ℝS_v^P`, cover `W_v`, and signed charts `W_{v,ε}` -/

section RealVertexSlice

variable {F : Type*} [Fintype F] {n : ℕ}

/-- Real vertex slice `ℝS_v^P ⊆ ℝ^n` of points with strictly positive inactive facet slacks. -/
def vertexRealSlice (P : GeomHPolytope F n) (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) : Set (Fin n → ℝ) :=
  {u | ∀ j, j ∉ P.activeFacets v → 0 < P.vertexSlackExpr hP hv j (fun s ↦ (u s) ^ 2)}

lemma vertexRealSlice_def (P : GeomHPolytope F n) (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) :
    vertexRealSlice P hP hv =
      {u | ∀ j, j ∉ P.activeFacets v →
        0 < P.vertexSlackExpr hP hv j (fun s ↦ (u s) ^ 2)} := by rfl

@[simp]
theorem mem_vertexRealSlice_iff {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) {u : Fin n → ℝ} :
    u ∈ vertexRealSlice P hP hv ↔
      ∀ j, j ∉ P.activeFacets v → 0 < P.vertexSlackExpr hP hv j (fun s ↦ (u s) ^ 2) := by rfl

/-- `ℝS_v^P` coincides with `realSlice S_v^P = S_v^P ∩ ℝ^n`. -/
theorem vertexRealSlice_eq_realSlice (P : GeomHPolytope F n) (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) :
    vertexRealSlice P hP hv = realSlice (vertexComplexSlice P hP hv) := by
  ext u; rw [mem_vertexRealSlice_iff, mem_realSlice_iff, mem_vertexComplexSlice_iff]
  simp only [complexOfReal_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- `ℝS_v^P` is open in `Fin n → ℝ`. -/
theorem isOpen_vertexRealSlice (P : GeomHPolytope F n) (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) : IsOpen (vertexRealSlice P hP hv) := by
  rw [vertexRealSlice_eq_realSlice]; exact isOpen_realSlice (isOpen_vertexComplexSlice P hP hv)

/-- Open-submanifold wrapper for `vertexRealSlice P hP hv`. -/
def vertexRealSliceOpens (P : GeomHPolytope F n) (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) : TopologicalSpace.Opens (Fin n → ℝ) :=
  ⟨vertexRealSlice P hP hv, isOpen_vertexRealSlice P hP hv⟩

@[simp]
theorem coe_vertexRealSliceOpens (P : GeomHPolytope F n) (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) :
    ((vertexRealSliceOpens P hP hv : TopologicalSpace.Opens (Fin n → ℝ)) :
      Set (Fin n → ℝ)) = vertexRealSlice P hP hv := by rfl

@[simp]
theorem mem_vertexRealSliceOpens_iff {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) {u : Fin n → ℝ} :
    u ∈ vertexRealSliceOpens P hP hv ↔ u ∈ vertexRealSlice P hP hv := by rfl

/-- `0 ∈ ℝS_v^P`. -/
theorem zero_mem_vertexRealSlice (P : GeomHPolytope F n) (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) : (0 : Fin n → ℝ) ∈ vertexRealSlice P hP hv := by
  intro j hj
  rw [show (fun s ↦ ((0 : Fin n → ℝ) s) ^ 2) = 0 by ext s; simp,
    vertexSlackExpr_eq_dotProduct_add, dotProduct_zero, zero_add]
  exact bTilde_pos_of_notMem hP hv hj

/-- `(Fin n → ℤˣ)`-invariance of `ℝS_v^P`. -/
theorem vertexRealSlice_sign_inv (P : GeomHPolytope F n) (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) (ε : Fin n → ℤˣ) {u : Fin n → ℝ}
    (hu : u ∈ vertexRealSlice P hP hv) : signSmul ε u ∈ vertexRealSlice P hP hv := by
  intro j hj
  rw [show (fun s ↦ (signSmul ε u s) ^ 2) = fun s ↦ (u s) ^ 2 by
    ext s; rw [signSmul_apply, mul_pow]
    rcases Int.units_eq_one_or (ε s) with h | h <;> simp [h]]
  exact hu j hj

private def vertexRealGauge (P : GeomHPolytope F n) (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) (u : Fin n → ℝ) : ℝ :=
  Real.sqrt (vertexConeGauge P hP hv fun s ↦ (u s) ^ 2)

private lemma vertexRealGauge_smul {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) {c : ℝ} (hc : 0 ≤ c) (u : Fin n → ℝ) :
    vertexRealGauge P hP hv (c • u) = c * vertexRealGauge P hP hv u := by
  dsimp only [vertexRealGauge]
  rw [show (fun s ↦ ((c • u) s) ^ 2) = (c ^ 2) • (fun s ↦ (u s) ^ 2) by
    ext s; rw [Pi.smul_apply, smul_eq_mul, mul_pow, Pi.smul_apply, smul_eq_mul],
    vertexConeGauge_smul hP hv (sq_nonneg c), Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- Explicit homeomorphism `ℝS_v^P ≃ₜ (Fin n → ℝ)` via radial scaling. -/
def vertexRealSlice_homeomorph_real (P : GeomHPolytope F n) (hP : P.IsCompactSimpleHPolytope)
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) : vertexRealSlice P hP hv ≃ₜ (Fin n → ℝ) :=
  let hEq : vertexRealSlice P hP hv = {u | vertexRealGauge P hP hv u < 1} := by
    ext u; change u ∈ vertexRealSlice P hP hv ↔ vertexRealGauge P hP hv u < 1
    rw [mem_vertexRealSlice_iff, vertexRealGauge, Real.sqrt_lt' one_pos, one_pow,
      vertexConeGauge_lt_one_iff hP hv]
  (Homeomorph.setCongr hEq).trans (radialGaugeHomeomorph (vertexRealGauge P hP hv)
    (fun _ ↦ Real.sqrt_nonneg _) (fun _ u hc ↦ vertexRealGauge_smul hP hv hc u)
    (Real.continuous_sqrt.comp ((continuous_vertexConeGauge hP hv).comp
      (continuous_pi fun s ↦ (continuous_apply s).pow 2))))

@[simp]
theorem vertexRealSlice_homeomorph_real_apply (P : GeomHPolytope F n)
    (hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (u : vertexRealSlice P hP hv) :
    vertexRealSlice_homeomorph_real P hP hv u =
      (1 - Real.sqrt (vertexConeGauge P hP hv fun s ↦ (u.1 s) ^ 2))⁻¹ • u.1 := by rfl

/-- Real open vertex cover set `W_v = ρ_P⁻¹(P_v) ⊆ ℝ𝒵_P`. -/
def realVertexOpen (P : GeomHPolytope F n) [hP : Fact P.IsCompactSimpleHPolytope]
    {v : Fin n → ℝ} (_hv : v ∈ P.vertices) : Set P.QuadricRealMomentAngle :=
  P.realOrbitProj hP.out ⁻¹' P.vertexOpen v

lemma realVertexOpen_def (P : GeomHPolytope F n) [hP : Fact P.IsCompactSimpleHPolytope]
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) :
    realVertexOpen P hv = P.realOrbitProj hP.out ⁻¹' P.vertexOpen v := by rfl

@[simp]
theorem mem_realVertexOpen_iff {P : GeomHPolytope F n} {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    [hP : Fact P.IsCompactSimpleHPolytope] {u : P.QuadricRealMomentAngle} :
    u ∈ realVertexOpen P hv ↔ P.realOrbitProj hP.out u ∈ P.vertexOpen v := by rfl

theorem isOpen_realVertexOpen (P : GeomHPolytope F n) [hP : Fact P.IsCompactSimpleHPolytope]
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) : IsOpen (realVertexOpen P hv) :=
  (P.isOpen_vertexOpen v).preimage (continuous_realOrbitProj hP.out)

/-- Coordinate characterization `W_v = {u ∈ ℝ𝒵_P | ∀ j ∉ ω_v, u_j ≠ 0}`. -/
theorem realVertexOpen_eq (P : GeomHPolytope F n) [hP : Fact P.IsCompactSimpleHPolytope]
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) :
    realVertexOpen P hv =
      {u : P.QuadricRealMomentAngle | ∀ j, j ∉ P.activeFacets v → (u : F → ℝ) j ≠ 0} := by
  ext u; rw [mem_realVertexOpen_iff, mem_vertexOpen_iff]
  refine ⟨fun h j hj hu0 ↦ ?_, fun h j hj ↦ ?_⟩
  · have hpos := h j hj; rw [slack_realOrbitProj hP.out u j, hu0] at hpos; norm_num at hpos
  · rw [slack_realOrbitProj hP.out u j]; exact sq_pos_of_ne_zero (h j hj)

/-- Signed open chart domain `W_{v, ε} = W_v ∩ {u | ∀ j ∉ ω_v, sign(u_j) = ε_j}`. -/
def realSignedChartSet (P : GeomHPolytope F n) [hP : Fact P.IsCompactSimpleHPolytope]
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) (ε : F → ℤˣ) : Set P.QuadricRealMomentAngle :=
  {u | u ∈ realVertexOpen P hv ∧
    ∀ j, j ∉ P.activeFacets v → Real.sign ((u : F → ℝ) j) = ((ε j : ℤ) : ℝ)}

lemma realSignedChartSet_def (P : GeomHPolytope F n) [hP : Fact P.IsCompactSimpleHPolytope]
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) (ε : F → ℤˣ) :
    realSignedChartSet P hv ε =
      {u | u ∈ realVertexOpen P hv ∧
        ∀ j, j ∉ P.activeFacets v → Real.sign ((u : F → ℝ) j) = ((ε j : ℤ) : ℝ)} := by rfl

@[simp]
theorem mem_realSignedChartSet_iff {P : GeomHPolytope F n} {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    [hP : Fact P.IsCompactSimpleHPolytope] {ε : F → ℤˣ} {u : P.QuadricRealMomentAngle} :
    u ∈ realSignedChartSet P hv ε ↔
      u ∈ realVertexOpen P hv ∧
        ∀ j, j ∉ P.activeFacets v → Real.sign ((u : F → ℝ) j) = ((ε j : ℤ) : ℝ) := by rfl

private lemma sign_eq_one_iff_pos {x : ℝ} : Real.sign x = 1 ↔ 0 < x := by
  obtain hn | rfl | hp := lt_trichotomy x 0
  · exact ⟨fun h ↦ by rw [Real.sign_of_neg hn] at h; norm_num at h, fun h ↦ absurd h hn.not_gt⟩
  · simp
  · simp [Real.sign_of_pos hp, hp]

private lemma sign_eq_unit_iff_pos_mul {x : ℝ} (hx : x ≠ 0) (s : ℤˣ) :
    Real.sign x = ((s : ℤ) : ℝ) ↔ 0 < ((s : ℤ) : ℝ) * x := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp [sign_eq_one_iff_pos]
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
      neg_pos]
    exact ⟨fun h ↦ lt_of_le_of_ne (not_lt.mp fun hpos ↦ by
      rw [Real.sign_of_pos hpos] at h; linarith) hx, Real.sign_of_neg⟩

theorem mem_realSignedChartSet_iff_pos {P : GeomHPolytope F n} {v : Fin n → ℝ}
    (hv : v ∈ P.vertices) [hP : Fact P.IsCompactSimpleHPolytope] {ε : F → ℤˣ}
    {u : P.QuadricRealMomentAngle} :
    u ∈ realSignedChartSet P hv ε ↔
      u ∈ realVertexOpen P hv ∧
        ∀ j, j ∉ P.activeFacets v → 0 < ((ε j : ℤ) : ℝ) * (u : F → ℝ) j := by
  rw [mem_realSignedChartSet_iff]
  exact and_congr_right fun hu ↦ forall₂_congr fun j hj ↦ sign_eq_unit_iff_pos_mul
    ((Set.ext_iff.mp (realVertexOpen_eq P hv) u).mp hu j hj) (ε j)

theorem isOpen_realSignedChartSet (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (ε : F → ℤˣ) : IsOpen (realSignedChartSet P hv ε) := by
  classical
  rw [show realSignedChartSet P hv ε = realVertexOpen P hv ∩
      ⋂ j : {j : F // j ∉ P.activeFacets v},
        {u : P.QuadricRealMomentAngle | 0 < ((ε j.1 : ℤ) : ℝ) * (u : F → ℝ) j.1} by
    ext u; rw [mem_realSignedChartSet_iff_pos]; simp]
  exact (isOpen_realVertexOpen P hv).inter (isOpen_iInter_of_finite fun j ↦ isOpen_lt
    continuous_const (continuous_const.mul ((continuous_apply j.1).comp
      (continuous_quadricReal_val P))))

/-- Open-submanifold wrapper for `realSignedChartSet P hv ε`. -/
def realSignedChartOpens (P : GeomHPolytope F n) [hP : Fact P.IsCompactSimpleHPolytope]
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) (ε : F → ℤˣ) :
    TopologicalSpace.Opens P.QuadricRealMomentAngle :=
  ⟨realSignedChartSet P hv ε, isOpen_realSignedChartSet P hv ε⟩

@[simp]
theorem coe_realSignedChartOpens (P : GeomHPolytope F n) [hP : Fact P.IsCompactSimpleHPolytope]
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) (ε : F → ℤˣ) :
    ((realSignedChartOpens P hv ε : TopologicalSpace.Opens P.QuadricRealMomentAngle) :
      Set P.QuadricRealMomentAngle) = realSignedChartSet P hv ε := by rfl

@[simp]
theorem mem_realSignedChartOpens_iff {P : GeomHPolytope F n} {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    [hP : Fact P.IsCompactSimpleHPolytope] (ε : F → ℤˣ) {u : P.QuadricRealMomentAngle} :
    u ∈ realSignedChartOpens P hv ε ↔ u ∈ realSignedChartSet P hv ε := by rfl

private lemma realVertexOpen_active_mem_slice {P : GeomHPolytope F n}
    [hP : Fact P.IsCompactSimpleHPolytope] {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    {u : P.QuadricRealMomentAngle} (hu : u ∈ realVertexOpen P hv) :
    (fun s ↦ (u : F → ℝ) (P.vertexActiveEquiv hv s).1) ∈ vertexRealSlice P hP.out hv := by
  intro j hj
  rw [show (fun s ↦ ((u : F → ℝ) (P.vertexActiveEquiv hv s).1) ^ 2) = fun s ↦
      P.slack (P.realOrbitProj hP.out u).1 (P.vertexActiveEquiv hv s).1 from
    funext fun s ↦ (slack_realOrbitProj hP.out u _).symm, vertexSlackExpr_slack]
  exact mem_vertexOpen_iff.mp hu j hj

private def realSplitSigns (P : GeomHPolytope F n) {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (η : Fin (Fintype.card F - n) → ℤˣ) : F → ℤˣ :=
  Sum.elim (fun _ ↦ (1 : ℤˣ)) η ∘ (P.vertexFacetSplitEquiv hv).symm

private lemma realSplitSigns_inactive (P : GeomHPolytope F n) {v : Fin n → ℝ}
    (hv : v ∈ P.vertices) (η : Fin (Fintype.card F - n) → ℤˣ) (k : Fin (Fintype.card F - n)) :
    realSplitSigns P hv η (P.vertexInactiveEquiv hv k).1 = η k := by
  rw [realSplitSigns, Function.comp_apply, ← P.vertexFacetSplitEquiv_inr hv k,
    Equiv.symm_apply_apply, Sum.elim_inr]

private lemma unit_coe_mul_self (s : ℤˣ) : ((s : ℤ) : ℝ) * ((s : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num

private def realSignedChart_invRaw (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (ε : F → ℤˣ) (y : Fin n → ℝ) : F → ℝ := fun f ↦
  match (P.vertexFacetSplitEquiv hv).symm f with
  | Sum.inl s => y s
  | Sum.inr k => ((ε (P.vertexInactiveEquiv hv k).1 : ℤ) : ℝ) *
      Real.sqrt (P.vertexSlackExpr hP.out hv (P.vertexInactiveEquiv hv k).1 (fun s ↦ (y s) ^ 2))

private lemma realSignedChart_invRaw_active (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (ε : F → ℤˣ) (y : Fin n → ℝ) (s : Fin n) :
    realSignedChart_invRaw P hv ε y (P.vertexActiveEquiv hv s).1 = y s := by
  dsimp only [realSignedChart_invRaw]
  rw [← P.vertexFacetSplitEquiv_inl hv s, Equiv.symm_apply_apply]

private lemma realSignedChart_invRaw_inactive (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (ε : F → ℤˣ) (y : Fin n → ℝ) (k : Fin (Fintype.card F - n)) :
    realSignedChart_invRaw P hv ε y (P.vertexInactiveEquiv hv k).1 =
      ((ε (P.vertexInactiveEquiv hv k).1 : ℤ) : ℝ) *
        Real.sqrt (P.vertexSlackExpr hP.out hv (P.vertexInactiveEquiv hv k).1
          (fun s ↦ (y s) ^ 2)) := by
  dsimp only [realSignedChart_invRaw]
  rw [show (P.vertexFacetSplitEquiv hv).symm (P.vertexInactiveEquiv hv k).1 = Sum.inr k by
    rw [← P.vertexFacetSplitEquiv_inr hv k, Equiv.symm_apply_apply]]

private lemma realSignedChart_invRaw_mem (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (ε : F → ℤˣ) {y : Fin n → ℝ} (hy : y ∈ vertexRealSlice P hP.out hv) :
    realSignedChart_invRaw P hv ε y ∈ P.quadricRealMomentAngleSet := by
  classical
  refine mem_quadricRealMomentAngleSet_iff.mpr
    ⟨(P.vertexSlackHomeomorph hP.out hv).symm (fun s ↦ (y s) ^ 2),
      vertexSlackHomeomorph_symm_mem_carrier hP.out hv (fun _ ↦ sq_nonneg _)
        (fun k ↦ (hy _ (P.vertexInactiveEquiv hv k).2).le), fun f ↦ ?_⟩
  by_cases hf : f ∈ P.activeFacets v
  · obtain ⟨s, rfl⟩ := exists_active_eq P hv hf
    rw [realSignedChart_invRaw_active, slack_vertexSlackHomeomorph_symm_active]
  · obtain ⟨k, rfl⟩ := exists_inactive_eq P hv hf
    rw [realSignedChart_invRaw_inactive, mul_pow, sq, unit_coe_mul_self, one_mul,
      Real.sq_sqrt (hy _ (P.vertexInactiveEquiv hv k).2).le, vertexSlackExpr_def]

private lemma realSignedChart_invRaw_mem_open (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (ε : F → ℤˣ) {y : Fin n → ℝ} (hy : y ∈ vertexRealSlice P hP.out hv) :
    (⟨realSignedChart_invRaw P hv ε y,
      realSignedChart_invRaw_mem P hv ε hy⟩ : P.QuadricRealMomentAngle) ∈
      realSignedChartSet P hv ε := by
  let u : P.QuadricRealMomentAngle :=
    ⟨realSignedChart_invRaw P hv ε y, realSignedChart_invRaw_mem P hv ε hy⟩
  change u ∈ realSignedChartSet P hv ε; rw [mem_realSignedChartSet_iff_pos]
  refine ⟨?_, fun j hj ↦ ?_⟩
  · rw [realVertexOpen_eq]; intro j hj; obtain ⟨k, rfl⟩ := exists_inactive_eq P hv hj
    change realSignedChart_invRaw P hv ε y (P.vertexInactiveEquiv hv k).1 ≠ 0
    rw [realSignedChart_invRaw_inactive]
    exact mul_ne_zero (Int.cast_ne_zero.mpr (Units.ne_zero _))
      (Real.sqrt_ne_zero'.mpr (hy _ (P.vertexInactiveEquiv hv k).2))
  · obtain ⟨k, rfl⟩ := exists_inactive_eq P hv hj
    change 0 < ((ε (P.vertexInactiveEquiv hv k).1 : ℤ) : ℝ) *
      realSignedChart_invRaw P hv ε y (P.vertexInactiveEquiv hv k).1
    rw [realSignedChart_invRaw_inactive, ← mul_assoc, unit_coe_mul_self, one_mul]
    exact Real.sqrt_pos.mpr (hy _ (P.vertexInactiveEquiv hv k).2)

private lemma real_mul_abs_eq_of_sign_unit {x : ℝ} (hx : x ≠ 0) {s : ℤˣ}
    (hs : Real.sign x = ((s : ℤ) : ℝ)) : ((s : ℤ) : ℝ) * |x| = x := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp only [Units.val_one, Int.cast_one, one_mul] at hs ⊢
    exact abs_of_pos (sign_eq_one_iff_pos.mp hs)
  · have hneg := (sign_eq_unit_iff_pos_mul hx (-1)).mp hs
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
      neg_pos] at hneg ⊢; rw [abs_of_neg hneg, neg_neg]

private lemma realSignedChart_invRaw_left_inv {P : GeomHPolytope F n}
    [hP : Fact P.IsCompactSimpleHPolytope] {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (ε : F → ℤˣ) {u : P.QuadricRealMomentAngle} (hu : u ∈ realVertexOpen P hv)
    (hsign : ∀ k : Fin (Fintype.card F - n),
      Real.sign ((u : F → ℝ) (P.vertexInactiveEquiv hv k).1) =
        ((ε (P.vertexInactiveEquiv hv k).1 : ℤ) : ℝ)) :
    realSignedChart_invRaw P hv ε (fun s ↦ (u : F → ℝ) (P.vertexActiveEquiv hv s).1) =
      (u : F → ℝ) := by
  classical
  ext f
  by_cases hf : f ∈ P.activeFacets v
  · obtain ⟨s, rfl⟩ := exists_active_eq P hv hf; exact realSignedChart_invRaw_active P hv ε _ s
  · obtain ⟨k, rfl⟩ := exists_inactive_eq P hv hf
    rw [realSignedChart_invRaw_inactive,
      show (fun s ↦ ((u : F → ℝ) (P.vertexActiveEquiv hv s).1) ^ 2) = fun s ↦
          P.slack (P.realOrbitProj hP.out u).1 (P.vertexActiveEquiv hv s).1 from
        funext fun s ↦ (slack_realOrbitProj hP.out u _).symm,
      vertexSlackExpr_slack, slack_realOrbitProj, Real.sqrt_sq_eq_abs]
    exact real_mul_abs_eq_of_sign_unit
      ((Set.ext_iff.mp (realVertexOpen_eq P hv) u).mp hu _ (P.vertexInactiveEquiv hv k).2)
      (hsign k)

/-- Homeomorphism `W_v ≃ₜ ℝS_v^P × (Fin (card F - n) → ℤˣ)`. -/
def realVertexOpen_homeomorph (P : GeomHPolytope F n) [hP : Fact P.IsCompactSimpleHPolytope]
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) :
    realVertexOpen P hv ≃ₜ
      (vertexRealSlice P hP.out hv × (Fin (Fintype.card F - n) → ℤˣ)) where
  toFun u := (⟨fun s ↦ (u.1 : F → ℝ) (P.vertexActiveEquiv hv s).1,
      realVertexOpen_active_mem_slice hv u.2⟩,
    fun k ↦ if 0 < (u.1 : F → ℝ) (P.vertexInactiveEquiv hv k).1 then 1 else -1)
  invFun p := ⟨⟨realSignedChart_invRaw P hv (realSplitSigns P hv p.2) p.1.1,
      realSignedChart_invRaw_mem P hv (realSplitSigns P hv p.2) p.1.2⟩,
    (realSignedChart_invRaw_mem_open P hv (realSplitSigns P hv p.2) p.1.2).1⟩
  left_inv u := Subtype.ext <| QuadricRealMomentAngle.ext <|
    realSignedChart_invRaw_left_inv hv _ u.2 fun k ↦ by
      rw [realSplitSigns_inactive]; dsimp only
      have hnz := (Set.ext_iff.mp (realVertexOpen_eq P hv) u.1).mp u.2 _
        (P.vertexInactiveEquiv hv k).2
      split_ifs with hpos
      · simp [Real.sign_of_pos hpos]
      · simp [Real.sign_of_neg (lt_of_le_of_ne (not_lt.mp hpos) hnz)]
  right_inv p := by
    ext1
    · apply Subtype.ext; ext s; exact realSignedChart_invRaw_active P hv _ p.1.1 s
    · ext k; dsimp only
      have hpos := Real.sqrt_pos.mpr (p.1.2 _ (P.vertexInactiveEquiv hv k).2)
      simp only [realSignedChart_invRaw_inactive, realSplitSigns_inactive]
      rcases Int.units_eq_one_or (p.2 k) with h | h <;> simp [h, hpos, hpos.not_gt]
  continuous_toFun := Continuous.prodMk
    ((continuous_pi fun s ↦ (continuous_apply _).comp
      ((continuous_quadricReal_val P).comp continuous_subtype_val)).subtype_mk _)
    (continuous_pi fun k ↦ continuous_iff_continuousAt.mpr fun u₀ ↦ by
      have hcont : Continuous (fun u : realVertexOpen P hv ↦
          (u.1 : F → ℝ) (P.vertexInactiveEquiv hv k).1) :=
        (continuous_apply _).comp ((continuous_quadricReal_val P).comp continuous_subtype_val)
      rcases lt_or_gt_of_ne ((Set.ext_iff.mp (realVertexOpen_eq P hv) u₀.1).mp u₀.2 _
          (P.vertexInactiveEquiv hv k).2) with hneg | hpos
      · exact (continuousAt_const (y := (-1 : ℤˣ))).congr (Filter.eventually_of_mem
          ((isOpen_lt hcont continuous_const).mem_nhds hneg) fun u hu ↦
            (ite_eq_right_iff.mpr fun h ↦ absurd h hu.not_gt).symm)
      · exact (continuousAt_const (y := (1 : ℤˣ))).congr (Filter.eventually_of_mem
          ((isOpen_lt continuous_const hcont).mem_nhds hpos) fun u hu ↦
            (ite_eq_left_iff.mpr fun h ↦ absurd hu h).symm))
  continuous_invFun := ((continuous_pi fun f ↦ continuous_iff_continuousAt.mpr fun p ↦ by
    refine ContinuousAt.congr (f := fun q : vertexRealSlice P hP.out hv ×
        (Fin (Fintype.card F - n) → ℤˣ) ↦
        realSignedChart_invRaw P hv (realSplitSigns P hv p.2) q.1.1 f) ?_ ?_
    · dsimp only [realSignedChart_invRaw]
      cases (P.vertexFacetSplitEquiv hv).symm f with
      | inl s => exact (((continuous_apply s).comp continuous_subtype_val).comp
          continuous_fst).continuousAt
      | inr k => exact (continuous_const.mul (Real.continuous_sqrt.comp
          ((contDiff_vertexSlackExpr hP.out hv _).continuous.comp (continuous_pi fun s ↦
            (((continuous_apply s).comp continuous_subtype_val).pow 2).comp
              continuous_fst)))).continuousAt
    · filter_upwards [(continuous_snd (X := vertexRealSlice P hP.out hv)
        (Y := Fin (Fintype.card F - n) → ℤˣ)).continuousAt.preimage_mem_nhds
        ((isOpen_discrete {p.2}).mem_nhds rfl)] with q hq
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hq; rw [hq]).subtype_mk _).subtype_mk _

/-- Explicit `C^∞` diffeomorphism `W_{v, ε} ≃ₘ^∞ ℝS_v^P`. -/
def realSignedChart_diffeomorph (P : GeomHPolytope F n) [hP : Fact P.IsCompactSimpleHPolytope]
    {v : Fin n → ℝ} (hv : v ∈ P.vertices) (ε : F → ℤˣ) :
    realSignedChartOpens P hv ε ≃ₘ^∞⟮𝓡 n, 𝓘(ℝ, Fin n → ℝ)⟯
      vertexRealSliceOpens P hP.out hv where
  toFun u := ⟨fun s ↦ (u.1 : F → ℝ) (P.vertexActiveEquiv hv s).1,
    (mem_vertexRealSliceOpens_iff hP.out hv).mpr
      (realVertexOpen_active_mem_slice hv ((mem_realSignedChartOpens_iff hv ε).mp u.2).1)⟩
  invFun y := ⟨⟨realSignedChart_invRaw P hv ε y.1,
      realSignedChart_invRaw_mem P hv ε ((mem_vertexRealSliceOpens_iff hP.out hv).mp y.2)⟩,
    (mem_realSignedChartOpens_iff hv ε).mpr (realSignedChart_invRaw_mem_open P hv ε
      ((mem_vertexRealSliceOpens_iff hP.out hv).mp y.2))⟩
  left_inv u := Subtype.ext <| QuadricRealMomentAngle.ext <| by
    have hu_mem := (mem_realSignedChartOpens_iff hv ε).mp u.2
    exact realSignedChart_invRaw_left_inv hv ε hu_mem.1 fun k ↦
      hu_mem.2 _ (P.vertexInactiveEquiv hv k).2
  right_inv y := Subtype.ext <| by ext s; exact realSignedChart_invRaw_active P hv ε y.1 s
  contMDiff_toFun := by
    rw [← ContMDiff.subtypeVal_comp_iff, contMDiff_pi_module_iff]
    intro s u₀
    exact ((contDiff_apply ℝ (fun _ : F ↦ ℝ) (P.vertexActiveEquiv hv s).1).contMDiff.comp
      ((P.isSmoothEmbedding_quadricReal_val).contMDiff.comp contMDiff_subtype_val)).contMDiffAt
  contMDiff_invFun := by
    rw [← ContMDiff.subtypeVal_comp_iff, contMDiff_quadricReal_iff P le_rfl,
      contMDiff_pi_module_iff]
    intro f y
    change ContMDiffAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) ∞
      (fun q : vertexRealSliceOpens P hP.out hv ↦ realSignedChart_invRaw P hv ε q.1 f) y
    dsimp only [realSignedChart_invRaw]
    cases (P.vertexFacetSplitEquiv hv).symm f with
    | inl s => exact ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) s).contMDiff.comp
        contMDiff_subtype_val).contMDiffAt
    | inr k =>
      have hy_mem := (mem_vertexRealSliceOpens_iff hP.out hv).mp y.2
      have hR : ContDiff ℝ ∞ (fun u : Fin n → ℝ ↦
          P.vertexSlackExpr hP.out hv (P.vertexInactiveEquiv hv k).1 (fun s ↦ (u s) ^ 2)) :=
        (contDiff_vertexSlackExpr hP.out hv _).comp
          (contDiff_pi.mpr fun s ↦ (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) s).pow 2)
      exact (contDiffAt_const.mul ((Real.contDiffAt_sqrt
        (hy_mem _ (P.vertexInactiveEquiv hv k).2).ne').comp y.1
        hR.contDiffAt)).contMDiffAt.comp y contMDiff_subtype_val.contMDiffAt

@[simp]
theorem realSignedChart_diffeomorph_apply (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (ε : F → ℤˣ) (u : realSignedChartOpens P hv ε) (s : Fin n) :
    ((realSignedChart_diffeomorph P hv ε u : vertexRealSliceOpens P hP.out hv) : Fin n → ℝ) s =
      (u.1 : F → ℝ) (P.vertexActiveEquiv hv s).1 := by rfl

@[simp]
theorem realSignedChart_diffeomorph_symm_active (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (ε : F → ℤˣ) (y : vertexRealSliceOpens P hP.out hv) (s : Fin n) :
    (((realSignedChart_diffeomorph P hv ε).symm y).1 : F → ℝ) (P.vertexActiveEquiv hv s).1 =
      (y : Fin n → ℝ) s :=
  realSignedChart_invRaw_active P hv ε y.1 s

@[simp]
theorem realSignedChart_diffeomorph_symm_inactive (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (ε : F → ℤˣ) (y : vertexRealSliceOpens P hP.out hv) (k : Fin (Fintype.card F - n)) :
    (((realSignedChart_diffeomorph P hv ε).symm y).1 : F → ℝ) (P.vertexInactiveEquiv hv k).1 =
      ((ε (P.vertexInactiveEquiv hv k).1 : ℤ) : ℝ) *
        Real.sqrt (P.vertexSlackExpr hP.out hv (P.vertexInactiveEquiv hv k).1
          (fun s ↦ (y : Fin n → ℝ) s ^ 2)) :=
  realSignedChart_invRaw_inactive P hv ε y.1 k

/-- Intersection criterion for signed real charts:
`(W_{v, ε} ∩ W_{w, η}).Nonempty ↔ ∀ j, j ∉ ω_v → j ∉ ω_w → ε j = η j`. -/
theorem nonempty_realSignedChart_inter_iff (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] {v w : Fin n → ℝ} (hv : v ∈ P.vertices)
    (hw : w ∈ P.vertices) (ε η : F → ℤˣ) :
    (realSignedChartSet P hv ε ∩ realSignedChartSet P hw η).Nonempty ↔
      ∀ j, j ∉ P.activeFacets v → j ∉ P.activeFacets w → ε j = η j := by
  classical
  constructor
  · rintro ⟨u, huv, huw⟩ j hjv hjw
    rw [mem_realSignedChartSet_iff] at huv huw
    exact Units.ext (Int.cast_injective ((huv.2 j hjv).symm.trans (huw.2 j hjw)))
  · intro hagree
    obtain ⟨x₀, hx₀⟩ := hP.out.interior_nonempty
    let σ : F → ℤˣ := fun j ↦
      if j ∉ P.activeFacets v then ε j else if j ∉ P.activeFacets w then η j else 1
    let u : P.QuadricRealMomentAngle :=
      σ • P.canonicalSection ⟨x₀, P.strictInterior_subset_carrier hx₀⟩
    have hslack : ∀ j : F, 0 < P.bound j - P.normal j ⬝ᵥ x₀ := fun j ↦
      sub_pos.mpr ((mem_strictInterior_iff.mp hx₀) j)
    have hu_proj : P.realOrbitProj hP.out u = ⟨x₀, P.strictInterior_subset_carrier hx₀⟩ := by
      dsimp only [u]; rw [realOrbitProj_smul, realOrbitProj_canonicalSection]
    have hu_sign : ∀ j : F, Real.sign ((u : F → ℝ) j) = ((σ j : ℤ) : ℝ) := fun j ↦ by
      dsimp only [u]; rw [smul_quadricReal_val, canonicalSection_val]
      have hsq := Real.sqrt_pos.mpr (hslack j)
      rcases Int.units_eq_one_or (σ j) with hs | hs
      · rw [hs]; simp [Real.sign_of_pos hsq]
      · simp [hs, Real.sign_of_neg (neg_lt_zero.mpr hsq)]
    refine ⟨u, (mem_realSignedChartSet_iff hv).mpr ⟨?_, fun j hjv ↦ ?_⟩,
      (mem_realSignedChartSet_iff hw).mpr ⟨?_, fun j hjw ↦ ?_⟩⟩
    · rw [mem_realVertexOpen_iff, hu_proj, mem_vertexOpen_iff]
      intro j _; rw [slack_apply]; exact hslack j
    · rw [hu_sign]; dsimp only [σ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hjv h]
    · rw [mem_realVertexOpen_iff, hu_proj, mem_vertexOpen_iff]
      intro j _; rw [slack_apply]; exact hslack j
    · rw [hu_sign]; dsimp only [σ]; split_ifs with hjv
      · rfl
      · exact congrArg (fun a : ℤˣ ↦ ((a : ℤ) : ℝ)) (hagree j hjv hjw)

/-- Transition formulas on `W_{v, ε} ∩ W_{w, η}` expressing `w`-chart coordinates in terms of
`v`-chart coordinates. -/
theorem realSignedChart_transition [DecidableEq F] (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] {v w : Fin n → ℝ} (hv : v ∈ P.vertices)
    (hw : w ∈ P.vertices) (ε η : F → ℤˣ) {u : P.QuadricRealMomentAngle}
    (huv : u ∈ realSignedChartSet P hv ε) (huw : u ∈ realSignedChartSet P hw η) (s : Fin n) :
    let uv : realSignedChartOpens P hv ε := ⟨u, (mem_realSignedChartOpens_iff hv ε).mpr huv⟩
    let uw : realSignedChartOpens P hw η := ⟨u, (mem_realSignedChartOpens_iff hw η).mpr huw⟩
    let yv := ((realSignedChart_diffeomorph P hv ε uv :
      vertexRealSliceOpens P hP.out hv) : Fin n → ℝ)
    let yw := ((realSignedChart_diffeomorph P hw η uw :
      vertexRealSliceOpens P hP.out hw) : Fin n → ℝ)
    let js := (P.vertexActiveEquiv hw s).1
    yw s = if hmem : js ∈ P.activeFacets v then yv ((P.vertexActiveEquiv hv).symm ⟨js, hmem⟩)
      else ((ε js : ℤ) : ℝ) *
        Real.sqrt (P.vertexSlackExpr hP.out hv js (fun t ↦ (yv t) ^ 2)) := by
  dsimp only; split_ifs with hmem
  · simp [realSignedChart_diffeomorph_apply]
  · set js := (P.vertexActiveEquiv hw s).1; rw [realSignedChart_diffeomorph_apply,
      show (fun t ↦ ((realSignedChart_diffeomorph P hv ε
            ⟨u, (mem_realSignedChartOpens_iff hv ε).mpr huv⟩ :
            vertexRealSliceOpens P hP.out hv) : Fin n → ℝ) t ^ 2) =
          fun t ↦ P.slack (P.realOrbitProj hP.out u).1 (P.vertexActiveEquiv hv t).1 from
        funext fun t ↦ (slack_realOrbitProj hP.out u _).symm,
      vertexSlackExpr_slack, slack_realOrbitProj, Real.sqrt_sq_eq_abs]
    exact (real_mul_abs_eq_of_sign_unit
      ((Set.ext_iff.mp (realVertexOpen_eq P hv) u).mp huv.1 js hmem) (huv.2 js hmem)).symm

end RealVertexSlice

end Papers.arxiv_2503_00446
