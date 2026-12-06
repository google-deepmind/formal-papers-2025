module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Pan-Collantes, "A $\mathcal
   C^\infty$-structure-based approach to traveling wave solutions of the gKdV equation",
   arXiv:2507.07112, https://arxiv.org/abs/2507.07112. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.DifferentialForm.VectorField
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Interior
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Basic
public import TauCeti.Geometry.Manifold.Distribution.FlatChart

import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Geometry.Manifold.Distribution.VectorBundle
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# $\mathcal{C}^\infty$-Structures and Stepwise Pfaffian Integration for $m$-th Order ODEs

This file formalizes Section 2 of Antonio J. Pan-Collantes, *A $\mathcal{C}^\infty$-structures
approach to finding traveling wave solutions of the gKdV equation* (`arXiv:2507.07112`), under
standard Lean axioms.

Given an $m$-th order scalar ordinary differential equation
$y_m = \phi(z, y, y_1, \ldots, y_{m-1})$ on an open subset $U$ of the jet space
$J^{m-1}(\mathbb{R}, \mathbb{R}) \cong \mathbb{R}^{m+1}$ with standard volume form
$\boldsymbol{\Omega} = dz \wedge dy \wedge dy_1 \wedge \cdots \wedge dy_{m-1}$ and total
derivative vector field $Z = \partial_z + y_1 \partial_y + \cdots + \phi \partial_{y_{m-1}}$, a
$\mathcal{C}^\infty$-structure $(X_1, \ldots, X_m)$ is a tuple of smooth vector fields on $U$
such that each prefix distribution $\mathcal{S}(\{Z, X_1, \ldots, X_i\})$ has constant rank $i + 1$
and is involutive on $U$. Contracting $\boldsymbol{\Omega}$ with $Z$ and all $X_j$ ($j \neq i$)
yields $m$ Pfaffian $1$-forms $\omega_1, \ldots, \omega_m$ whose stepwise Frobenius integration
produces nested level-set submanifolds and parametric or implicit general solutions of the ODE.

## Main declarations

* `Papers.arxiv_2507_07112.JetSpace`: the Euclidean jet space `Fin (m + 1) → ℝ`.
* `Papers.arxiv_2507_07112.coordVecField`, `Papers.arxiv_2507_07112.spanDist`,
  `Papers.arxiv_2507_07112.IsSmoothRankDistributionOn`: coordinate vector fields, spanned
  tangent distributions, and smooth constant-rank frames on open subsets of `Fin n → ℝ`.
* `Papers.arxiv_2507_07112.isInvolutiveDistributionOn_iff_lieBracketWithin_mem`: equivalence
  between generator Lie-bracket closure and `TauCeti.IsInvolutiveDistributionOn` on open sets.
* `Papers.arxiv_2507_07112.DiffForm`, `Papers.arxiv_2507_07112.coordOneForm`,
  `Papers.arxiv_2507_07112.dFunc`, `Papers.arxiv_2507_07112.wedgeForm`,
  `Papers.arxiv_2507_07112.interiorForm`, `Papers.arxiv_2507_07112.pullbackForm`,
  `Papers.arxiv_2507_07112.jetVolumeForm`: exterior calculus and determinant volume form on
  Euclidean jet spaces.
* `Papers.arxiv_2507_07112.jetProlong`, `Papers.arxiv_2507_07112.IsODESolutionOn`,
  `Papers.arxiv_2507_07112.odeVectorField`: jet prolongation, $m$-th order ODE solutions, and the
  associated total-derivative vector field $Z$, together with the prolongation–integral-curve
  correspondence.
* `Papers.arxiv_2507_07112.cinfPrefix`, `Papers.arxiv_2507_07112.IsCInfStructureOn`,
  `Papers.arxiv_2507_07112.IsCInfStructureOn.of_lieBracket`: $\mathcal{C}^\infty$-structures and
  their pointwise linear-independence / Lie-bracket constructor.
* `Papers.arxiv_2507_07112.cinfPfaffianForm`: the contracted Pfaffian $1$-forms $\omega_i$,
  their determinant formula, duality with $(Z, X_1, \ldots, X_m)$, and kernel-intersection
  filtrations.

## Source correspondence

* `main_arxiv.tex`, Section 2 (lines 205–291): distributions and involutivity (lines 211–215),
  jet space and volume form (lines 218–221), $m$-th order ODE Eq. (2) and vector field $Z$
  (lines 222–233), Definition 1 (lines 235–241), Pfaffian $1$-forms Eq. (3) and stepwise
  integration algorithm Steps 1–7 (lines 244–288).

## Formalization Notes: None.
-/

public section
noncomputable section

open Set Filter Function Module Bundle VectorField
open scoped Manifold ContDiff Topology

namespace Papers.arxiv_2507_07112

/-! ### 1. Euclidean coordinate spaces, vector fields, and distributions -/

/-- The jet space $J^{m-1}(\mathbb{R}, \mathbb{R}) \cong \mathbb{R}^{m+1}$ of an $m$-th order
scalar ordinary differential equation, with coordinates $(z, y, y_1, \ldots, y_{m-1})$. -/
abbrev JetSpace (m : ℕ) : Type := Fin (m + 1) → ℝ

/-- The $j$-th standard coordinate vector field $\partial_{x_j}$ on $\mathbb{R}^n$. -/
def coordVecField {n : ℕ} (j : Fin n) : (Fin n → ℝ) → (Fin n → ℝ) := fun _ ↦ Pi.single j 1

/-- Unfolding formula for `coordVecField`. -/
theorem coordVecField_def {n : ℕ} (j : Fin n) :
    coordVecField j = fun _ : Fin n → ℝ ↦ Pi.single j (1 : ℝ) := by rfl

/-- Evaluation of `coordVecField j` at `p` gives the standard basis vector `Pi.single j 1`. -/
@[simp, grind =]
theorem coordVecField_apply {n : ℕ} (j : Fin n) (p : Fin n → ℝ) :
    coordVecField j p = Pi.single j 1 := by rfl

/-- Coordinate evaluation of `coordVecField j` at index `k`. -/
theorem coordVecField_apply_coord {n : ℕ} (j k : Fin n) (p : Fin n → ℝ) :
    coordVecField j p k = if k = j then 1 else 0 := by simp [coordVecField, Pi.single_apply]

/-- Every coordinate vector field is smooth on $\mathbb{R}^n$. -/
theorem contDiff_coordVecField {n : ℕ} (j : Fin n) : ContDiff ℝ ∞ (coordVecField j) :=
  contDiff_const
/-- Every coordinate vector field is smooth on any subset $U \subseteq \mathbb{R}^n$. -/
theorem contDiffOn_coordVecField {n : ℕ} (j : Fin n) (U : Set (Fin n → ℝ)) :
    ContDiffOn ℝ ∞ (coordVecField j) U := contDiffOn_const
/-- Coordinate vector fields commute under the Lie bracket on $\mathbb{R}^n$. -/
@[simp, grind =]
theorem lieBracket_coordVecField {n : ℕ} (i j : Fin n) :
    VectorField.lieBracket ℝ (coordVecField i) (coordVecField j) = 0 := by
  ext p k; simp [VectorField.lieBracket, coordVecField_def]
/-- Coordinate vector fields commute under the within-set Lie bracket on $U \subseteq
\mathbb{R}^n$. -/
@[simp, grind =]
theorem lieBracketWithin_coordVecField {n : ℕ} (i j : Fin n) (U : Set (Fin n → ℝ)) :
    VectorField.lieBracketWithin ℝ (coordVecField i) (coordVecField j) U = 0 := by
  ext p k; simp [VectorField.lieBracketWithin, coordVecField_def]

/-- The Lie bracket of $\partial_{x_j}$ with $W$ at $p$ is the $j$-th directional derivative. -/
theorem lieBracket_coordVecField_left {n : ℕ} (j : Fin n) (W : (Fin n → ℝ) → (Fin n → ℝ))
    (p : Fin n → ℝ) :
    VectorField.lieBracket ℝ (coordVecField j) W p = fderiv ℝ W p (Pi.single j 1) := by
  simp [VectorField.lieBracket, coordVecField_def]

/-- Within-set Lie bracket of $\partial_{x_j}$ with $W$ at $p$. -/
theorem lieBracketWithin_coordVecField_left {n : ℕ} (j : Fin n) (W : (Fin n → ℝ) → (Fin n → ℝ))
    (U : Set (Fin n → ℝ)) (p : Fin n → ℝ) :
    VectorField.lieBracketWithin ℝ (coordVecField j) W U p =
      fderivWithin ℝ W U p (Pi.single j 1) := by
  simp [VectorField.lieBracketWithin, coordVecField_def]

/-- The tangent distribution $\mathcal{S}(\{X_i\})$ on $\mathbb{R}^n$ spanned at each point $p$ by
the values $X_i(p)$ of an indexed family of vector fields. -/
def spanDist {n : ℕ} {ι : Type*} (X : ι → (Fin n → ℝ) → (Fin n → ℝ)) (p : Fin n → ℝ) :
    Submodule ℝ (TangentSpace 𝓘(ℝ, Fin n → ℝ) p) :=
  Submodule.span ℝ (Set.range fun i ↦ X i p)

/-- Unfolding formula for `spanDist`. -/
theorem spanDist_def {n : ℕ} {ι : Type*} (X : ι → (Fin n → ℝ) → (Fin n → ℝ)) (p : Fin n → ℝ) :
    spanDist X p = Submodule.span ℝ (Set.range fun i ↦ X i p) := by rfl

/-- Membership of a tangent vector in `spanDist X p`. -/
theorem mem_spanDist_iff {n : ℕ} {ι : Type*} {X : ι → (Fin n → ℝ) → (Fin n → ℝ)}
    {p : Fin n → ℝ} {v : TangentSpace 𝓘(ℝ, Fin n → ℝ) p} :
    v ∈ spanDist X p ↔ v ∈ Submodule.span ℝ (Set.range fun i ↦ X i p) := by rfl

/-- Each generator vector field belongs to `spanDist` at every point. -/
@[simp]
theorem apply_mem_spanDist {n : ℕ} {ι : Type*} (X : ι → (Fin n → ℝ) → (Fin n → ℝ))
    (i : ι) (p : Fin n → ℝ) : X i p ∈ spanDist X p := Submodule.subset_span ⟨i, rfl⟩

/-- A tuple of $r$ vector fields $X_1, \ldots, X_r$ defines a smooth constant-rank-$r$
distribution on $U \subseteq \mathbb{R}^n$ when it forms a $\mathcal{C}^\infty$ distribution frame
of `spanDist X` on $U$. -/
def IsSmoothRankDistributionOn {n r : ℕ} (U : Set (Fin n → ℝ))
    (X : Fin r → (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  TauCeti.IsDistributionFrameOn 𝓘(ℝ, Fin n → ℝ) ∞ (spanDist X) X U

/-- Unfolding formula for `IsSmoothRankDistributionOn`. -/
theorem isSmoothRankDistributionOn_def {n r : ℕ} (U : Set (Fin n → ℝ))
    (X : Fin r → (Fin n → ℝ) → (Fin n → ℝ)) :
    IsSmoothRankDistributionOn U X ↔
      TauCeti.IsDistributionFrameOn 𝓘(ℝ, Fin n → ℝ) ∞ (spanDist X) X U := by rfl

/-- Explicit characterization of `IsSmoothRankDistributionOn` in terms of $\mathcal{C}^\infty$
regularity on $U$ and pointwise linear independence on $U$. -/
theorem isSmoothRankDistributionOn_iff {n r : ℕ} {U : Set (Fin n → ℝ)}
    {X : Fin r → (Fin n → ℝ) → (Fin n → ℝ)} :
    IsSmoothRankDistributionOn U X ↔
      (∀ i : Fin r, ContDiffOn ℝ ∞ (X i) U) ∧
        ∀ p ∈ U, LinearIndependent ℝ (fun i ↦ X i p) := by
  rw [IsSmoothRankDistributionOn]
  refine ⟨fun h ↦ ⟨fun i ↦ contMDiffOn_vectorSpace_iff_contDiffOn.mp (h.contMDiffOn i),
    fun _ hp ↦ h.linearIndependent hp⟩,
    fun ⟨hc, hli⟩ ↦ ⟨fun i ↦ contMDiffOn_vectorSpace_iff_contDiffOn.mpr (hc i),
      fun hp ↦ hli _ hp, fun _ ↦ rfl⟩⟩

/-- Monotonicity of `IsSmoothRankDistributionOn` with respect to shrinking the domain. -/
theorem IsSmoothRankDistributionOn.mono {n r : ℕ} {U U' : Set (Fin n → ℝ)}
    {X : Fin r → (Fin n → ℝ) → (Fin n → ℝ)}
    (hX : IsSmoothRankDistributionOn U X) (hU : U' ⊆ U) : IsSmoothRankDistributionOn U' X :=
  TauCeti.IsDistributionFrameOn.mono hX hU

/-- Each vector field in a smooth constant-rank distribution frame is $\mathcal{C}^\infty$ on $U$.
-/
theorem IsSmoothRankDistributionOn.contDiffOn {n r : ℕ} {U : Set (Fin n → ℝ)}
    {X : Fin r → (Fin n → ℝ) → (Fin n → ℝ)}
    (hX : IsSmoothRankDistributionOn U X) (i : Fin r) : ContDiffOn ℝ ∞ (X i) U :=
  (isSmoothRankDistributionOn_iff.mp hX).1 i

/-- The generators of a smooth constant-rank distribution frame are linearly independent at every
point of $U$. -/
theorem IsSmoothRankDistributionOn.linearIndependent {n r : ℕ} {U : Set (Fin n → ℝ)}
    {X : Fin r → (Fin n → ℝ) → (Fin n → ℝ)}
    (hX : IsSmoothRankDistributionOn U X) {p : Fin n → ℝ} (hp : p ∈ U) :
    LinearIndependent ℝ (fun i ↦ X i p) :=
  (isSmoothRankDistributionOn_iff.mp hX).2 p hp

/-- The fibre dimension of `spanDist X p` at any point $p \in U$ equals $r$. -/
theorem finrank_spanDist_eq {n r : ℕ} {U : Set (Fin n → ℝ)}
    {X : Fin r → (Fin n → ℝ) → (Fin n → ℝ)}
    (hX : IsSmoothRankDistributionOn U X) {p : Fin n → ℝ} (hp : p ∈ U) :
    Module.finrank ℝ (spanDist X p) = r := by simpa using hX.isSubbundleFrameOn.finrank_eq hp

/-- On an open set $U \subseteq \mathbb{R}^n$, a smooth constant-rank distribution frame $X$
generates an involutive distribution in the sense of `TauCeti.IsInvolutiveDistributionOn` if and
only if the pairwise Lie brackets $[X_i, X_j]$ within $U$ lie in `spanDist X` at every point of
$U$. -/
theorem isInvolutiveDistributionOn_iff_lieBracketWithin_mem {n r : ℕ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) {X : Fin r → (Fin n → ℝ) → (Fin n → ℝ)}
    (hX : IsSmoothRankDistributionOn U X) :
    TauCeti.IsInvolutiveDistributionOn 𝓘(ℝ, Fin n → ℝ) (spanDist X) U ↔
      ∀ i j : Fin r, ∀ p ∈ U,
        VectorField.lieBracketWithin ℝ (X i) (X j) U p ∈ spanDist X p := by
  let I := 𝓘(ℝ, Fin n → ℝ)
  let X' : Fin r → Π q : Fin n → ℝ, TangentSpace I q := fun i q ↦ X i q
  have hXframe : TauCeti.IsDistributionFrameOn I ∞ (spanDist X) X' U := hX
  have hloc {p : Fin n → ℝ} (hp : p ∈ U) (V W : (Fin n → ℝ) → (Fin n → ℝ)) :
      VectorField.lieBracketWithin ℝ V W U p = VectorField.lieBracket ℝ V W p := by
    simp [VectorField.lieBracketWithin, VectorField.lieBracket, fderivWithin_of_isOpen hU hp]
  refine ⟨fun hinv i j p hp ↦ ?_, fun hbr ↦ ?_⟩
  · have hXi := (hXframe.contMDiffOn i).mdifferentiableOn (by simp)
    have hXj := (hXframe.contMDiffOn j).mdifferentiableOn (by simp)
    have hmem := hinv.mlieBracket_mem hU Subset.rfl hXi hXj
      (fun q _ ↦ apply_mem_spanDist X i q) (fun q _ ↦ apply_mem_spanDist X j q) hp
    rwa [VectorField.mlieBracket_eq_lieBracket, ← hloc hp] at hmem
  · rw [TauCeti.isInvolutiveDistributionOn_iff]
    intro W hW hWU V₁ V₂ hV₁ hV₂ hV₁D hV₂D p hp
    have hpU : p ∈ U := hWU hp
    have hWp : W ∈ 𝓝 p := hW.mem_nhds hp
    have hUp : U ∈ 𝓝 p := hU.mem_nhds hpU
    obtain ⟨c₁, hc₁, hV₁c⟩ := TauCeti.IsDistributionFrameOn.exists_mdifferentiableAt_coeff
      hXframe (by simp) hUp ((hV₁ p hp).mdifferentiableAt hWp) (eventually_of_mem hWp hV₁D)
    obtain ⟨c₂, hc₂, hV₂c⟩ := TauCeti.IsDistributionFrameOn.exists_mdifferentiableAt_coeff
      hXframe (by simp) hUp ((hV₂ p hp).mdifferentiableAt hWp) (eventually_of_mem hWp hV₂D)
    have hV₁eq : V₁ =ᶠ[𝓝 p] ∑ i : Fin r, c₁ i • X' i :=
      hV₁c.mono fun q hq ↦ hq.trans (Finset.sum_apply q Finset.univ fun i ↦ c₁ i • X' i).symm
    have hV₂eq : V₂ =ᶠ[𝓝 p] ∑ j : Fin r, c₂ j • X' j :=
      hV₂c.mono fun q hq ↦ hq.trans (Finset.sum_apply q Finset.univ fun j ↦ c₂ j • X' j).symm
    rw [hV₁eq.mlieBracket_vectorField_eq hV₂eq]
    refine TauCeti.mlieBracket_sum_smul_mem
      (fun i _ ↦ ((hXframe.contMDiffOn i).contMDiffAt hUp).mdifferentiableAt (by simp))
      (fun i _ ↦ apply_mem_spanDist X i p) (fun i _ j _ ↦ ?_)
      (fun i _ ↦ hc₁ i) (fun j _ ↦ hc₂ j)
    rw [VectorField.mlieBracket_eq_lieBracket, ← hloc hpU]
    exact hbr i j p hpU

/-! ### 2. Differential forms and determinant volume form on Euclidean spaces -/

/-- Real-valued differential $k$-forms on $\mathbb{R}^n$: maps from $\mathbb{R}^n$ into continuous
alternating $k$-forms on $\mathbb{R}^n$, which are definitionally `TauCeti.RoughForm` on
`𝓘(ℝ, Fin n → ℝ)`. -/
abbrev DiffForm (n k : ℕ) : Type := (Fin n → ℝ) → (Fin n → ℝ) [⋀^Fin k]→L[ℝ] ℝ

/-- The $j$-th coordinate $1$-form $dx_j$ on $\mathbb{R}^n$. -/
def coordOneForm {n : ℕ} (j : Fin n) : DiffForm n 1 :=
  fun _ ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (Fin n → ℝ) ℝ (0 : Fin 1)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j)

/-- Unfolding formula for `coordOneForm`. -/
theorem coordOneForm_def {n : ℕ} (j : Fin n) :
    coordOneForm j = fun _ : Fin n → ℝ ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ (Fin n → ℝ) ℝ (0 : Fin 1)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) := by rfl

/-- Evaluation of `coordOneForm j` at $p$ on a tangent vector tuple $v$. -/
@[simp, grind =]
theorem coordOneForm_apply {n : ℕ} (j : Fin n) (p : Fin n → ℝ) (v : Fin 1 → (Fin n → ℝ)) :
    coordOneForm j p v = v 0 j := by
  rw [coordOneForm_def, ContinuousAlternatingMap.ofSubsingleton_apply_apply]; rfl

/-- Every coordinate $1$-form is smooth on $\mathbb{R}^n$. -/
theorem contDiff_coordOneForm {n : ℕ} (j : Fin n) : ContDiff ℝ ∞ (coordOneForm j) := by
  rw [coordOneForm_def]; exact contDiff_const

/-- The $0$-form associated to a scalar function $f : \mathbb{R}^n \to \mathbb{R}$. -/
def funcZeroForm {n : ℕ} (f : (Fin n → ℝ) → ℝ) : DiffForm n 0 :=
  fun p ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin n → ℝ) (Fin 0) (f p)

/-- Unfolding formula for `funcZeroForm`. -/
theorem funcZeroForm_def {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    funcZeroForm f =
      fun p : Fin n → ℝ ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin n → ℝ) (Fin 0) (f p) := by
  rfl

/-- `funcZeroForm f` agrees with `TauCeti.RoughForm.ofFunction` on `𝓘(ℝ, Fin n → ℝ)`. -/
theorem funcZeroForm_eq_ofFunction {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    (funcZeroForm f : TauCeti.RoughForm 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ) ℝ 0) =
      TauCeti.RoughForm.ofFunction 𝓘(ℝ, Fin n → ℝ) f :=
  funext fun p ↦ (TauCeti.RoughForm.ofFunction_apply_eq_constOfIsEmpty f p).symm

/-- Evaluation of `funcZeroForm f` at $p$ gives $f(p)$. -/
@[simp, grind =]
theorem funcZeroForm_apply {n : ℕ} (f : (Fin n → ℝ) → ℝ) (p : Fin n → ℝ)
    (v : Fin 0 → (Fin n → ℝ)) : funcZeroForm f p v = f p := by
  rw [funcZeroForm_def, ContinuousAlternatingMap.constOfIsEmpty_apply]

/-- The exterior derivative $df$ of a scalar function $f$ within $U \subseteq \mathbb{R}^n$,
represented as a $1$-form via `fderivWithin ℝ f U`. -/
def dFunc {n : ℕ} (f : (Fin n → ℝ) → ℝ) (U : Set (Fin n → ℝ)) : DiffForm n 1 :=
  fun p ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (Fin n → ℝ) ℝ (0 : Fin 1)
    (fderivWithin ℝ f U p)

/-- Unfolding formula for `dFunc`. -/
theorem dFunc_def {n : ℕ} (f : (Fin n → ℝ) → ℝ) (U : Set (Fin n → ℝ)) :
    dFunc f U = fun p : Fin n → ℝ ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ (Fin n → ℝ) ℝ (0 : Fin 1)
        (fderivWithin ℝ f U p) := by rfl

/-- Evaluation of `dFunc f U` at $p$ on a tangent vector tuple $v$. -/
@[simp, grind =]
theorem dFunc_apply {n : ℕ} (f : (Fin n → ℝ) → ℝ) (U : Set (Fin n → ℝ)) (p : Fin n → ℝ)
    (v : Fin 1 → (Fin n → ℝ)) : dFunc f U p v = fderivWithin ℝ f U p (v 0) := by
  rw [dFunc_def, ContinuousAlternatingMap.ofSubsingleton_apply_apply]

/-- On an open set $U$, `dFunc f U` evaluates at $p \in U$ via `fderiv ℝ f p`. -/
theorem dFunc_apply_of_isOpen {n : ℕ} (f : (Fin n → ℝ) → ℝ) {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) {p : Fin n → ℝ} (hp : p ∈ U) (v : Fin 1 → (Fin n → ℝ)) :
    dFunc f U p v = fderiv ℝ f p (v 0) := by
  rw [dFunc_apply, fderivWithin_of_isOpen hU hp]

/-- When $U$ has unique derivatives at $p$, `dFunc f U p` agrees with
`extDerivWithin (funcZeroForm f) U p`. -/
theorem dFunc_eq_extDerivWithin {n : ℕ} (f : (Fin n → ℝ) → ℝ) {U : Set (Fin n → ℝ)}
    {p : Fin n → ℝ} (hU : UniqueDiffWithinAt ℝ U p) :
    dFunc f U p = extDerivWithin (funcZeroForm f) U p := by
  rw [funcZeroForm_def, extDerivWithin_constOfIsEmpty f hU, dFunc_def]

/-- On `Set.univ`, `dFunc f Set.univ` equals `extDeriv (funcZeroForm f)`. -/
@[simp]
theorem dFunc_univ_eq_extDeriv {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    dFunc f Set.univ = extDeriv (funcZeroForm f) :=
  funext fun p ↦ by rw [dFunc_eq_extDerivWithin f uniqueDiffWithinAt_univ, extDerivWithin_univ]

/-- The exterior derivative `dFunc` of the $j$-th coordinate projection on `Set.univ` is
`coordOneForm j`. -/
theorem dFunc_proj_univ {n : ℕ} (j : Fin n) :
    dFunc (fun p : Fin n → ℝ ↦ p j) Set.univ = coordOneForm j := by
  funext p; ext v
  rw [dFunc_apply, fderivWithin_univ, coordOneForm_apply]
  exact DFunLike.congr_fun
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).fderiv) (v 0)

/-- The wedge product of differential forms on $\mathbb{R}^n$, defined pointwise via
`ContinuousAlternatingMap.pairedWedge` with `ContinuousLinearMap.mul ℝ ℝ`. -/
def wedgeForm {n k l : ℕ} (α : DiffForm n k) (β : DiffForm n l) : DiffForm n (k + l) :=
  fun p ↦ ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (α p) (β p)

/-- Unfolding formula for `wedgeForm` via `ContinuousAlternatingMap.pairedWedge`. -/
theorem wedgeForm_def {n k l : ℕ} (α : DiffForm n k) (β : DiffForm n l) (p : Fin n → ℝ) :
    wedgeForm α β p =
      ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (α p) (β p) := by rfl

/-- `wedgeForm` agrees with `TauCeti.RoughForm.wedge` on `𝓘(ℝ, Fin n → ℝ)`. -/
theorem wedgeForm_eq_roughFormWedge {n k l : ℕ} (α : DiffForm n k) (β : DiffForm n l) :
    (wedgeForm α β : TauCeti.RoughForm 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ) ℝ (k + l)) =
      TauCeti.RoughForm.wedge (I := 𝓘(ℝ, Fin n → ℝ))
        (α : TauCeti.RoughForm 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ) ℝ k)
        (β : TauCeti.RoughForm 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ) ℝ l) := by
  let α' : TauCeti.RoughForm 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ) ℝ k := α
  let β' : TauCeti.RoughForm 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ) ℝ l := β
  funext p
  rw [wedgeForm_def, TauCeti.RoughForm.wedge_def α' β']
  exact (TauCeti.RoughForm.wedgeWith_apply' (ContinuousLinearMap.mul ℝ ℝ) α' β' p).symm

/-- Wedge with zero on the left vanishes. -/
@[simp, grind =]
theorem wedgeForm_zero_left {n k l : ℕ} (β : DiffForm n l) : wedgeForm (0 : DiffForm n k) β = 0 :=
  funext fun p ↦ ContinuousAlternatingMap.pairedWedge_zero_left (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (β p)

/-- Wedge with zero on the right vanishes. -/
@[simp, grind =]
theorem wedgeForm_zero_right {n k l : ℕ} (α : DiffForm n k) : wedgeForm α (0 : DiffForm n l) = 0 :=
  funext fun p ↦ ContinuousAlternatingMap.pairedWedge_zero_right (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (α p)

/-- Wedge product is additive in the left argument. -/
@[simp]
theorem wedgeForm_add_left {n k l : ℕ} (α₁ α₂ : DiffForm n k) (β : DiffForm n l) :
    wedgeForm (α₁ + α₂) β = wedgeForm α₁ β + wedgeForm α₂ β :=
  funext fun p ↦ ContinuousAlternatingMap.pairedWedge_add_left (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (α₁ p) (α₂ p) (β p)

/-- Wedge product is additive in the right argument. -/
@[simp]
theorem wedgeForm_add_right {n k l : ℕ} (α : DiffForm n k) (β₁ β₂ : DiffForm n l) :
    wedgeForm α (β₁ + β₂) = wedgeForm α β₁ + wedgeForm α β₂ :=
  funext fun p ↦ ContinuousAlternatingMap.pairedWedge_add_right (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (α p) (β₁ p) (β₂ p)

/-- Wedge product respects scalar multiplication on the left. -/
@[simp]
theorem wedgeForm_smul_left {n k l : ℕ} (c : ℝ) (α : DiffForm n k) (β : DiffForm n l) :
    wedgeForm (c • α) β = c • wedgeForm α β :=
  funext fun p ↦ ContinuousAlternatingMap.pairedWedge_smul_left (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.mul ℝ ℝ).continuous₂ c (α p) (β p)

/-- Wedge product respects scalar multiplication on the right. -/
@[simp]
theorem wedgeForm_smul_right {n k l : ℕ} (c : ℝ) (α : DiffForm n k) (β : DiffForm n l) :
    wedgeForm α (c • β) = c • wedgeForm α β :=
  funext fun p ↦ ContinuousAlternatingMap.pairedWedge_smul_right (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.mul ℝ ℝ).continuous₂ c (α p) (β p)

/-- Evaluation of the wedge product of two $1$-forms on a pair of tangent vectors. -/
@[simp, grind =]
theorem wedgeForm_apply_one_one {n : ℕ} (α β : DiffForm n 1) (p : Fin n → ℝ)
    (v w : Fin n → ℝ) :
    wedgeForm α β p ![v, w] = α p ![v] * β p ![w] - α p ![w] * β p ![v] := by
  rw [wedgeForm_def, ContinuousAlternatingMap.pairedWedge_apply_one_one]; rfl

/-- Evaluation of the wedge product of a $1$-form and a $2$-form on three tangent vectors:
$(\alpha \wedge \beta)(u, v, w) = \alpha(u)\beta(v, w) - \alpha(v)\beta(u, w) +
\alpha(w)\beta(u, v)$. -/
@[simp, grind =]
theorem wedgeForm_apply_one_two {n : ℕ} (α : DiffForm n 1) (β : DiffForm n 2) (p : Fin n → ℝ)
    (u v w : Fin n → ℝ) :
    wedgeForm α β p ![u, v, w] =
      α p ![u] * β p ![v, w] - α p ![v] * β p ![u, w] + α p ![w] * β p ![u, v] := by
  have hcur := ContinuousAlternatingMap.curryLeftTopological_pairedWedge
    (k := 0) (l := 1) (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
    (α p) (β p) u ![v, w]
  rw [ContinuousAlternatingMap.curryLeftTopological_apply_apply] at hcur
  have hcur_eq : (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (α p) (β p))
      (Matrix.vecCons u ![v, w]) = wedgeForm α β p ![u, v, w] := rfl
  rw [hcur_eq, ContinuousAlternatingMap.pairedWedge_apply_zero_left] at hcur
  have hαu : ContinuousAlternatingMap.curryLeftTopological (n := 0) (α p) u 0 = α p ![u] := by
    rw [ContinuousAlternatingMap.curryLeftTopological_apply_apply]
    congr 1; ext i; fin_cases i; rfl
  have hsecond : ContinuousAlternatingMap.pairedWedge (k := 1) (l := 1)
      (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
      (α p) (ContinuousAlternatingMap.curryLeftTopological (n := 1) (β p) u) ![v, w] =
      α p ![v] * β p ![u, w] - α p ![w] * β p ![u, v] := by
    rw [ContinuousAlternatingMap.pairedWedge_apply_one_one]
    simp only [ContinuousAlternatingMap.curryLeftTopological_apply_apply,
      ContinuousLinearMap.mul_apply']
  rw [hcur, hαu, hsecond]
  have hβvw : (![v, w] ∘ Fin.cast (show 0 + 2 = 0 + 1 + 1 by omega)) ∘
      Fin.cast (Nat.zero_add 2).symm = ![v, w] := by
    ext i; fin_cases i <;> rfl
  rw [hβvw]
  simp only [ContinuousLinearMap.mul_apply']
  ring

/-- The interior product $X \lrcorner \eta$ of a vector field $X$ with a $(k + 1)$-form $\eta$
on $\mathbb{R}^n$, inserting $X$ into the first slot via `ContinuousAlternatingMap.curryLeft`. -/
def interiorForm {n k : ℕ} (X : (Fin n → ℝ) → (Fin n → ℝ)) (η : DiffForm n (k + 1)) :
    DiffForm n k := fun p ↦ (η p).curryLeft (X p)

/-- Unfolding formula for `interiorForm`. -/
theorem interiorForm_def {n k : ℕ} (X : (Fin n → ℝ) → (Fin n → ℝ)) (η : DiffForm n (k + 1))
    (p : Fin n → ℝ) : interiorForm X η p = (η p).curryLeft (X p) := by rfl

/-- `interiorForm` agrees with `TauCeti.RoughForm.interior` on `𝓘(ℝ, Fin n → ℝ)`. -/
theorem interiorForm_eq_roughFormInterior {n k : ℕ} (X : (Fin n → ℝ) → (Fin n → ℝ))
    (η : DiffForm n (k + 1)) :
    (interiorForm X η : TauCeti.RoughForm 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ) ℝ k) =
      TauCeti.RoughForm.interior (I := 𝓘(ℝ, Fin n → ℝ))
        (fun p ↦ (X p : TangentSpace 𝓘(ℝ, Fin n → ℝ) p))
        (η : TauCeti.RoughForm 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ) ℝ (k + 1)) := by
  let X' : (p : Fin n → ℝ) → TangentSpace 𝓘(ℝ, Fin n → ℝ) p := fun p ↦ X p
  let η' : TauCeti.RoughForm 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ) ℝ (k + 1) := η
  funext p; ext v; exact (TauCeti.RoughForm.interior_apply X' η' p v).symm

/-- Evaluation of `interiorForm X η` inserts `X p` at the head of the tangent-vector tuple. -/
@[simp, grind =]
theorem interiorForm_apply {n k : ℕ} (X : (Fin n → ℝ) → (Fin n → ℝ)) (η : DiffForm n (k + 1))
    (p : Fin n → ℝ) (v : Fin k → (Fin n → ℝ)) :
    interiorForm X η p v = η p (Matrix.vecCons (X p) v) := by
  rw [interiorForm_def, ContinuousAlternatingMap.curryLeft_apply_apply]

/-- Inserting the same vector field twice yields zero. -/
@[simp, grind =]
theorem interiorForm_self {n k : ℕ} (X : (Fin n → ℝ) → (Fin n → ℝ)) (η : DiffForm n (k + 2)) :
    interiorForm X (interiorForm X η) = 0 :=
  funext fun p ↦ ContinuousAlternatingMap.curryLeft_same (η p) (X p)

/-- Interior products by two vector fields anticommute. -/
theorem interiorForm_swap {n k : ℕ} (X Y : (Fin n → ℝ) → (Fin n → ℝ)) (η : DiffForm n (k + 2)) :
    interiorForm X (interiorForm Y η) = -interiorForm Y (interiorForm X η) := by
  funext p; ext v
  simp only [interiorForm_apply, Pi.neg_apply, ContinuousAlternatingMap.neg_apply]
  have hswap := (η p).map_swap (Matrix.vecCons (X p) (Matrix.vecCons (Y p) v))
    (i := 0) (j := 1) Fin.zero_ne_one
  have heq : Matrix.vecCons (X p) (Matrix.vecCons (Y p) v) ∘ ⇑(Equiv.swap (0 : Fin (k + 2)) 1) =
      Matrix.vecCons (Y p) (Matrix.vecCons (X p) v) := by
    ext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    · simp
    · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
      · simp
      · simp [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (Fin.succ_succ_ne_one _)]
  simpa [heq] using hswap

/-- Within-set pullback $f^* \eta$ of a differential $k$-form along $f : \mathbb{R}^m \to
\mathbb{R}^n$ within $s \subseteq \mathbb{R}^m$. -/
def pullbackFormWithin {m n k : ℕ} (f : (Fin m → ℝ) → (Fin n → ℝ)) (s : Set (Fin m → ℝ))
    (η : DiffForm n k) : DiffForm m k :=
  fun q ↦ (η (f q)).compContinuousLinearMap (fderivWithin ℝ f s q)

/-- Unrestricted pullback $f^* \eta$ of a differential $k$-form along $f : \mathbb{R}^m \to
\mathbb{R}^n$. -/
def pullbackForm {m n k : ℕ} (f : (Fin m → ℝ) → (Fin n → ℝ)) (η : DiffForm n k) : DiffForm m k :=
  fun q ↦ (η (f q)).compContinuousLinearMap (fderiv ℝ f q)

/-- Unfolding formula for `pullbackFormWithin`. -/
theorem pullbackFormWithin_def {m n k : ℕ} (f : (Fin m → ℝ) → (Fin n → ℝ)) (s : Set (Fin m → ℝ))
    (η : DiffForm n k) (q : Fin m → ℝ) :
    pullbackFormWithin f s η q = (η (f q)).compContinuousLinearMap (fderivWithin ℝ f s q) := by rfl

/-- `pullbackFormWithin` agrees with `TauCeti.mpullbackWithin` on model spaces. -/
theorem pullbackFormWithin_eq_mpullbackWithin {m n k : ℕ} (f : (Fin m → ℝ) → (Fin n → ℝ))
    (s : Set (Fin m → ℝ)) (η : DiffForm n k) :
    (pullbackFormWithin f s η : TauCeti.RoughForm 𝓘(ℝ, Fin m → ℝ) (Fin m → ℝ) ℝ k) =
      TauCeti.mpullbackWithin 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin n → ℝ) f s
        (η : TauCeti.RoughForm 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ) ℝ k) :=
  (TauCeti.mpullbackWithin_eq_flat f s η).symm

/-- Unfolding formula for `pullbackForm`. -/
theorem pullbackForm_def {m n k : ℕ} (f : (Fin m → ℝ) → (Fin n → ℝ)) (η : DiffForm n k)
    (q : Fin m → ℝ) :
    pullbackForm f η q = (η (f q)).compContinuousLinearMap (fderiv ℝ f q) := by rfl

/-- `pullbackForm` agrees with `TauCeti.mpullback` on model spaces. -/
theorem pullbackForm_eq_mpullback {m n k : ℕ} (f : (Fin m → ℝ) → (Fin n → ℝ)) (η : DiffForm n k) :
    (pullbackForm f η : TauCeti.RoughForm 𝓘(ℝ, Fin m → ℝ) (Fin m → ℝ) ℝ k) =
      TauCeti.mpullback 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin n → ℝ) f
        (η : TauCeti.RoughForm 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ) ℝ k) :=
  (TauCeti.mpullback_eq_flat f η).symm

/-- Evaluation of `pullbackFormWithin` via `fderivWithin`. -/
@[simp, grind =]
theorem pullbackFormWithin_apply {m n k : ℕ} (f : (Fin m → ℝ) → (Fin n → ℝ))
    (s : Set (Fin m → ℝ)) (η : DiffForm n k) (q : Fin m → ℝ) (v : Fin k → (Fin m → ℝ)) :
    pullbackFormWithin f s η q v = η (f q) (fun i ↦ fderivWithin ℝ f s q (v i)) := by
  rw [pullbackFormWithin_def, ContinuousAlternatingMap.compContinuousLinearMap_apply]; rfl

/-- Evaluation of `pullbackForm` via `fderiv`. -/
@[simp, grind =]
theorem pullbackForm_apply {m n k : ℕ} (f : (Fin m → ℝ) → (Fin n → ℝ)) (η : DiffForm n k)
    (q : Fin m → ℝ) (v : Fin k → (Fin m → ℝ)) :
    pullbackForm f η q v = η (f q) (fun i ↦ fderiv ℝ f q (v i)) := by
  rw [pullbackForm_def, ContinuousAlternatingMap.compContinuousLinearMap_apply]; rfl

/-- Pullback within `Set.univ` agrees with unrestricted `pullbackForm`. -/
@[simp, grind =]
theorem pullbackFormWithin_univ {m n k : ℕ} (f : (Fin m → ℝ) → (Fin n → ℝ)) (η : DiffForm n k) :
    pullbackFormWithin f Set.univ η = pullbackForm f η := by
  funext q; ext v; simp [fderivWithin_univ]

/-- On an open set $s$, `pullbackFormWithin f s η q` agrees with `pullbackForm f η q` at $q \in s$.
-/
theorem pullbackFormWithin_eq_pullbackForm_of_isOpen {m n k : ℕ} (f : (Fin m → ℝ) → (Fin n → ℝ))
    {s : Set (Fin m → ℝ)} (hs : IsOpen s) {q : Fin m → ℝ} (hq : q ∈ s) (η : DiffForm n k) :
    pullbackFormWithin f s η q = pullbackForm f η q := by
  ext v; simp [fderivWithin_of_isOpen hs hq]

/-- Pullback of the zero form is zero. -/
@[simp, grind =]
theorem pullbackForm_zero {m n k : ℕ} (f : (Fin m → ℝ) → (Fin n → ℝ)) :
    pullbackForm f (0 : DiffForm n k) = 0 := by funext q; ext v; simp

/-- Pullback distributes over addition of forms. -/
@[simp]
theorem pullbackForm_add {m n k : ℕ} (f : (Fin m → ℝ) → (Fin n → ℝ)) (η₁ η₂ : DiffForm n k) :
    pullbackForm f (η₁ + η₂) = pullbackForm f η₁ + pullbackForm f η₂ := by funext q; ext v; simp

/-- Pullback commutes with pointwise scalar multiplication of forms. -/
@[simp]
theorem pullbackForm_fun_smul {m n k : ℕ} (f : (Fin m → ℝ) → (Fin n → ℝ))
    (c : (Fin n → ℝ) → ℝ) (η : DiffForm n k) :
    pullbackForm f (fun p ↦ c p • η p) = fun q ↦ c (f q) • pullbackForm f η q := by
  funext q; ext v; simp [ContinuousAlternatingMap.smul_apply]

/-- Pullback commutes with wedge products. -/
theorem pullbackForm_wedgeForm {m n k l : ℕ} (f : (Fin m → ℝ) → (Fin n → ℝ))
    (α : DiffForm n k) (β : DiffForm n l) :
    pullbackForm f (wedgeForm α β) = wedgeForm (pullbackForm f α) (pullbackForm f β) := by
  funext q
  rw [pullbackForm_def, wedgeForm_def, wedgeForm_def, pullbackForm_def, pullbackForm_def,
    ContinuousAlternatingMap.pairedWedge_compContinuousLinearMap]

/-- Within-set pullback commutes with wedge products. -/
theorem pullbackFormWithin_wedgeForm {m n k l : ℕ} (f : (Fin m → ℝ) → (Fin n → ℝ))
    (s : Set (Fin m → ℝ)) (α : DiffForm n k) (β : DiffForm n l) :
    pullbackFormWithin f s (wedgeForm α β) =
      wedgeForm (pullbackFormWithin f s α) (pullbackFormWithin f s β) := by
  funext q
  rw [pullbackFormWithin_def, wedgeForm_def, wedgeForm_def, pullbackFormWithin_def,
    pullbackFormWithin_def, ContinuousAlternatingMap.pairedWedge_compContinuousLinearMap]

/-- Pullback reverses composition at points of differentiability. -/
theorem pullbackForm_comp_at {l m n k : ℕ} {f : (Fin l → ℝ) → (Fin m → ℝ)}
    {g : (Fin m → ℝ) → (Fin n → ℝ)} {q : Fin l → ℝ}
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g (f q)) (η : DiffForm n k) :
    pullbackForm (g ∘ f) η q = pullbackForm f (pullbackForm g η) q := by
  ext v; simp [fderiv_comp q hg hf]

/-- Pulling back $dx_j$ along a differentiable map $\iota$ at $q$ yields `dFunc (fun r ↦ ι r j)
Set.univ q`. -/
theorem pullbackForm_coordOneForm_at {m n : ℕ} {ι : (Fin m → ℝ) → (Fin n → ℝ)} {q : Fin m → ℝ}
    (hι : DifferentiableAt ℝ ι q) (j : Fin n) :
    pullbackForm ι (coordOneForm j) q = dFunc (fun r ↦ ι r j) Set.univ q := by
  ext v
  rw [pullbackForm_apply, coordOneForm_apply, dFunc_apply, fderivWithin_univ]
  have hcomp := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
    j).hasFDerivAt).comp q hι.hasFDerivAt).fderiv
  simpa [Function.comp_def] using (DFunLike.congr_fun hcomp (v 0)).symm

/-- Pulling back $dx_j$ along a globally differentiable map $\iota$ yields
`dFunc (fun r ↦ ι r j) Set.univ`. -/
theorem pullbackForm_coordOneForm {m n : ℕ} {ι : (Fin m → ℝ) → (Fin n → ℝ)}
    (hι : Differentiable ℝ ι) (j : Fin n) :
    pullbackForm ι (coordOneForm j) = dFunc (fun r ↦ ι r j) Set.univ :=
  funext fun q ↦ pullbackForm_coordOneForm_at (hι q) j

/-- Within-set pullback of $dx_j$ along $\iota$ differentiable within $s$ at $q$ yields
`dFunc (fun r ↦ ι r j) s q`. -/
theorem pullbackFormWithin_coordOneForm_at {m n : ℕ} {ι : (Fin m → ℝ) → (Fin n → ℝ)}
    {s : Set (Fin m → ℝ)} {q : Fin m → ℝ}
    (hs : UniqueDiffWithinAt ℝ s q) (hι : DifferentiableWithinAt ℝ ι s q) (j : Fin n) :
    pullbackFormWithin ι s (coordOneForm j) q = dFunc (fun r ↦ ι r j) s q := by
  ext v
  rw [pullbackFormWithin_apply, coordOneForm_apply, dFunc_apply]
  have hcomp := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
    j).hasFDerivAt).comp_hasFDerivWithinAt q hι.hasFDerivWithinAt).fderivWithin hs
  simpa [Function.comp_def] using (DFunLike.congr_fun hcomp (v 0)).symm

/-- Continuous alternating determinant map on $\mathbb{R}^{m+1}$, obtained by promoting
`Matrix.detRowAlternating`. -/
private def detAlternatingCLM (m : ℕ) : (Fin (m + 1) → ℝ) [⋀^Fin (m + 1)]→L[ℝ] ℝ :=
  { (Matrix.detRowAlternating : (Fin (m + 1) → ℝ) [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ) with
    cont := by
      change Continuous (Matrix.det : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ → ℝ)
      rw [funext Matrix.det_apply']; fun_prop }

/-- Standard volume form $\boldsymbol{\Omega} = dz \wedge dy \wedge dy_1 \wedge \cdots \wedge
dy_{m-1}$ on the jet space `JetSpace m = Fin (m + 1) → ℝ`, defined via the determinant alternating
map. -/
def jetVolumeForm (m : ℕ) : DiffForm (m + 1) (m + 1) := fun _ ↦ detAlternatingCLM m

/-- Unfolding formula for `jetVolumeForm` at a point and tangent-vector matrix. -/
@[simp, grind =]
theorem jetVolumeForm_apply (m : ℕ) (p : JetSpace m) (v : Fin (m + 1) → JetSpace m) :
    jetVolumeForm m p v = Matrix.det v := by rfl

/-- The standard volume form `jetVolumeForm m` is constant, hence $\mathcal{C}^\infty$ on
`JetSpace m`. -/
theorem contDiff_jetVolumeForm (m : ℕ) : ContDiff ℝ ∞ (jetVolumeForm m) := by
  rw [show jetVolumeForm m = fun _ : JetSpace m ↦ detAlternatingCLM m from rfl]
  exact contDiff_const

/-- On $J^2(\mathbb{R}, \mathbb{R}) \cong \mathbb{R}^4$ ($m = 3$), `jetVolumeForm 3` agrees with
the iterated wedge product $dz \wedge dy \wedge dy_1 \wedge dy_2$. -/
theorem jetVolumeForm_three_eq_wedge :
    jetVolumeForm 3 =
      wedgeForm (coordOneForm 0)
        (wedgeForm (coordOneForm 1) (wedgeForm (coordOneForm 2) (coordOneForm 3))) := by
  funext p
  let b : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ) := Pi.basisFun ℝ (Fin 4)
  ext v
  rw [ContinuousAlternatingMap.apply_eq_det_mul (jetVolumeForm 3 p) b v,
    ContinuousAlternatingMap.apply_eq_det_mul
      (wedgeForm (coordOneForm 0)
        (wedgeForm (coordOneForm 1) (wedgeForm (coordOneForm 2) (coordOneForm 3))) p) b v]
  congr 1
  have hbdet : jetVolumeForm 3 p b = 1 := by
    rw [jetVolumeForm_apply]
    have hb1 : (b : Fin 4 → Fin 4 → ℝ) = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
      ext i j; simp [b, Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [hb1, Matrix.det_one]
  rw [hbdet]
  have hb0 : Matrix.vecCons (b 0) ![b 1, b 2, b 3] ∘ Fin.cast (Nat.add_comm 1 3) = b := by
    ext i; fin_cases i <;> rfl
  have h1 := ContinuousAlternatingMap.pairedWedge_apply_vecCons_of_forall
    (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
    (coordOneForm 0 p)
    (wedgeForm (coordOneForm 1) (wedgeForm (coordOneForm 2) (coordOneForm 3)) p)
    (b 0) ![b 1, b 2, b 3] (fun i ↦ by fin_cases i <;> simp [b, Pi.basisFun_apply])
  rw [hb0] at h1
  rw [wedgeForm_def, h1]
  simp [b, Pi.basisFun_apply, wedgeForm_apply_one_two, wedgeForm_apply_one_one]

/-! ### 3. $m$-th order ODEs, jet prolongation, and associated vector field $Z$ -/

/-- The $(m - 1)$-st order jet prolongation $j^{m-1} y : \mathbb{R} \to J^{m-1}(\mathbb{R},
\mathbb{R})$ of $y : \mathbb{R} \to \mathbb{R}$ within $J \subseteq \mathbb{R}$: at $z$, its
coordinates are $(z, y(z), y'(z), \ldots, y^{(m-1)}(z))$ computed via `iteratedDerivWithin`. -/
def jetProlong (m : ℕ) (y : ℝ → ℝ) (J : Set ℝ) (z : ℝ) : JetSpace m :=
  Fin.cases (motive := fun _ ↦ ℝ) z (fun k : Fin m ↦ iteratedDerivWithin k.val y J z)

/-- Unfolding formula for `jetProlong`. -/
theorem jetProlong_def (m : ℕ) (y : ℝ → ℝ) (J : Set ℝ) (z : ℝ) :
    jetProlong m y J z =
      Fin.cases (motive := fun _ ↦ ℝ) z (fun k : Fin m ↦ iteratedDerivWithin k.val y J z) := by
  rfl

/-- The $0$-th coordinate of `jetProlong m y J z` is $z$. -/
@[simp, grind =]
theorem jetProlong_zero (m : ℕ) (y : ℝ → ℝ) (J : Set ℝ) (z : ℝ) : jetProlong m y J z 0 = z :=
  Fin.cases_zero (motive := fun _ ↦ ℝ)

/-- For $k : \mathrm{Fin}\, m$, the $(k + 1)$-st coordinate of `jetProlong m y J z` is
$y^{(k)}(z)$ within $J$. -/
@[simp, grind =]
theorem jetProlong_succ (m : ℕ) (y : ℝ → ℝ) (J : Set ℝ) (z : ℝ) (k : Fin m) :
    jetProlong m y J z k.succ = iteratedDerivWithin k.val y J z :=
  Fin.cases_succ (motive := fun _ ↦ ℝ) k

/-- When $m \ge 1$, coordinate $1$ of `jetProlong (m' + 1) y J z` is $y(z)$. -/
@[simp]
theorem jetProlong_one (m' : ℕ) (y : ℝ → ℝ) (J : Set ℝ) (z : ℝ) :
    jetProlong (m' + 1) y J z 1 = y z := by
  have h1 : (1 : Fin (m' + 2)) = (0 : Fin (m' + 1)).succ := rfl
  rw [h1, jetProlong_succ]
  simp

/-- On an open set $J \subseteq \mathbb{R}$, `jetProlong m y J z` agrees with `jetProlong m y
Set.univ z` at every $z \in J$. -/
theorem jetProlong_eq_univ_of_isOpen {m : ℕ} (y : ℝ → ℝ) {J : Set ℝ} (hJ : IsOpen J)
    {z : ℝ} (hz : z ∈ J) : jetProlong m y J z = jetProlong m y Set.univ z := by
  ext j
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
  · simp
  · simp only [jetProlong_succ, iteratedDerivWithin_univ]
    rw [iteratedDerivWithin, iteratedDeriv, iteratedFDerivWithin_of_isOpen k.val hJ hz]

/-- Classical solution on $J \subseteq \mathbb{R}$ of the $m$-th order scalar ODE
$y_m = \phi(z, y, y_1, \ldots, y_{m-1})$ on $U \subseteq J^{m-1}(\mathbb{R}, \mathbb{R})$:
$y$ is $\mathcal{C}^m$ on $J$, $j^{m-1} y(J) \subseteq U$, and $y^{(m)}(z) = \phi(j^{m-1} y(z))$
for all $z \in J$. -/
def IsODESolutionOn {m : ℕ} (φ : JetSpace m → ℝ) (U : Set (JetSpace m))
    (y : ℝ → ℝ) (J : Set ℝ) : Prop :=
  ContDiffOn ℝ m y J ∧
    (∀ z ∈ J, jetProlong m y J z ∈ U) ∧
    ∀ z ∈ J, iteratedDerivWithin m y J z = φ (jetProlong m y J z)

/-- Unfolding characterization of `IsODESolutionOn`. -/
theorem isODESolutionOn_iff {m : ℕ} {φ : JetSpace m → ℝ} {U : Set (JetSpace m)}
    {y : ℝ → ℝ} {J : Set ℝ} :
    IsODESolutionOn φ U y J ↔
      ContDiffOn ℝ m y J ∧
        (∀ z ∈ J, jetProlong m y J z ∈ U) ∧
        ∀ z ∈ J, iteratedDerivWithin m y J z = φ (jetProlong m y J z) := by rfl

/-- Total-derivative vector field $Z = \partial_z + y_1 \partial_y + y_2 \partial_{y_1} + \cdots +
\phi \partial_{y_{m-1}}$ associated to $y_m = \phi(z, y, y_1, \ldots, y_{m-1})$. -/
def odeVectorField {m : ℕ} (φ : JetSpace m → ℝ) (p : JetSpace m) : JetSpace m :=
  Fin.cases (motive := fun _ ↦ ℝ) 1 (fun k : Fin m ↦
    if hk : k.val + 1 < m then p ⟨k.val + 2, Nat.add_lt_add_right hk 1⟩ else φ p)

/-- Unfolding formula for `odeVectorField`. -/
theorem odeVectorField_def {m : ℕ} (φ : JetSpace m → ℝ) (p : JetSpace m) :
    odeVectorField φ p = Fin.cases (motive := fun _ ↦ ℝ) 1 (fun k : Fin m ↦
      if hk : k.val + 1 < m then p ⟨k.val + 2, Nat.add_lt_add_right hk 1⟩ else φ p) := by rfl

/-- The $0$-th ($\partial_z$) component of `odeVectorField φ p` is $1$. -/
@[simp, grind =]
theorem odeVectorField_zero {m : ℕ} (φ : JetSpace m → ℝ) (p : JetSpace m) :
    odeVectorField φ p 0 = 1 :=
  Fin.cases_zero (motive := fun _ ↦ ℝ)

/-- For $k : \mathrm{Fin}\, m$ with $k + 1 < m$, component $k + 1$ of `odeVectorField φ p` is
$p_{k + 2}$. -/
theorem odeVectorField_succ_of_lt {m : ℕ} (φ : JetSpace m → ℝ) (p : JetSpace m)
    (k : Fin m) (hk : k.val + 1 < m) :
    odeVectorField φ p k.succ = p ⟨k.val + 2, Nat.add_lt_add_right hk 1⟩ := by
  change Fin.cases (motive := fun _ ↦ ℝ) 1
    (fun k : Fin m ↦ if hk : k.val + 1 < m then p ⟨k.val + 2, Nat.add_lt_add_right hk 1⟩ else φ p)
    k.succ = _
  rw [Fin.cases_succ, dite_eq_left hk]

/-- For $k : \mathrm{Fin}\, m$ with $\neg(k + 1 < m)$, component $k + 1$ of `odeVectorField φ p`
is $\phi(p)$. -/
theorem odeVectorField_succ_of_not_lt {m : ℕ} (φ : JetSpace m → ℝ) (p : JetSpace m)
    (k : Fin m) (hk : ¬ k.val + 1 < m) :
    odeVectorField φ p k.succ = φ p := by
  change Fin.cases (motive := fun _ ↦ ℝ) 1
    (fun k : Fin m ↦ if hk : k.val + 1 < m then p ⟨k.val + 2, Nat.add_lt_add_right hk 1⟩ else φ p)
    k.succ = _
  rw [Fin.cases_succ, dite_eq_right hk]

/-- At the top jet coordinate $m = m' + 1$, component $m' + 1$ of `odeVectorField φ p` is
$\phi(p)$. -/
@[simp, grind =]
theorem odeVectorField_last {m' : ℕ} (φ : JetSpace (m' + 1) → ℝ) (p : JetSpace (m' + 1)) :
    odeVectorField φ p (Fin.last (m' + 1)) = φ p := by
  have hlast : (Fin.last (m' + 1) : Fin (m' + 2)) = (Fin.last m').succ := by ext; simp
  rw [hlast]
  exact odeVectorField_succ_of_not_lt φ p (Fin.last m') (by simp)

/-- Explicit tuple formula for `odeVectorField` when $m = 3$: $Z(p) = (1, p_2, p_3, \phi(p))$. -/
theorem odeVectorField_three (φ : JetSpace 3 → ℝ) (p : JetSpace 3) :
    odeVectorField φ p = ![1, p 2, p 3, φ p] := by
  ext j
  fin_cases j
  · simp
  · exact odeVectorField_succ_of_lt φ p 0 (by decide)
  · exact odeVectorField_succ_of_lt φ p 1 (by decide)
  · exact odeVectorField_succ_of_not_lt φ p 2 (by decide)

/-- `odeVectorField φ` is nowhere zero on `JetSpace m`. -/
theorem odeVectorField_ne_zero {m : ℕ} (φ : JetSpace m → ℝ) (p : JetSpace m) :
    odeVectorField φ p ≠ 0 := fun h ↦ by simpa using congrFun h 0

/-- If $\phi$ is $\mathcal{C}^r$ on $U$, then `odeVectorField φ` is $\mathcal{C}^r$ on $U$. -/
theorem contDiffOn_odeVectorField {m : ℕ} {r : ℕ∞ω} {φ : JetSpace m → ℝ} {U : Set (JetSpace m)}
    (hφ : ContDiffOn ℝ r φ U) : ContDiffOn ℝ r (odeVectorField φ) U := by
  rw [contDiffOn_pi]
  intro j
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
  · simpa [odeVectorField_zero] using (contDiffOn_const (c := (1 : ℝ)))
  · by_cases hk : k.val + 1 < m
    · rw [funext fun p ↦ odeVectorField_succ_of_lt φ p k hk]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) ↦ ℝ)
        ⟨k.val + 2, Nat.add_lt_add_right hk 1⟩).contDiff.contDiffOn
    · rw [funext fun p ↦ odeVectorField_succ_of_not_lt φ p k hk]
      exact hφ

/-- Derivative of `jetProlong m y J` on $J$ when $y$ is $\mathcal{C}^m$ on $J$. -/
theorem hasDerivWithinAt_jetProlong {m : ℕ} {y : ℝ → ℝ} {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    (hy : ContDiffOn ℝ m y J) {z : ℝ} (hz : z ∈ J) :
    HasDerivWithinAt (jetProlong m y J)
      (Fin.cases (motive := fun _ ↦ ℝ) 1
        (fun k : Fin m ↦ iteratedDerivWithin (k.val + 1) y J z)) J z := by
  rw [hasDerivWithinAt_pi]
  intro j
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
  · rw [Fin.cases_zero]
    exact hasDerivWithinAt_id z J
  · simp only [jetProlong_succ, Fin.cases_succ, iteratedDerivWithin_succ]
    exact (hy.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr k.isLt) hJ z
      hz).hasDerivWithinAt

/-- **Prolongation–integral-curve correspondence (forward)**: if $y$ solves
$y_m = \phi(z, y, y_1, \ldots, y_{m-1})$ on $J$, then $j^{m-1} y$ is an integral curve of $Z$ on
$J$. -/
theorem IsODESolutionOn.hasDerivWithinAt_jetProlong {m : ℕ} {φ : JetSpace m → ℝ}
    {U : Set (JetSpace m)} {y : ℝ → ℝ} {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    (hsol : IsODESolutionOn φ U y J) {z : ℝ} (hz : z ∈ J) :
    HasDerivWithinAt (jetProlong m y J) (odeVectorField φ (jetProlong m y J z)) J z := by
  convert Papers.arxiv_2507_07112.hasDerivWithinAt_jetProlong hJ hsol.1 hz using 1
  ext j
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
  · simp [Fin.cases_zero]
  · simp only [Fin.cases_succ]
    by_cases hk : k.val + 1 < m
    · rw [odeVectorField_succ_of_lt φ _ k hk]
      have hidx : (⟨k.val + 2, Nat.add_lt_add_right hk 1⟩ : Fin (m + 1)) =
          (⟨k.val + 1, hk⟩ : Fin m).succ := by ext; simp
      rw [hidx, jetProlong_succ]
    · have hkm : k.val + 1 = m := by omega
      rw [odeVectorField_succ_of_not_lt φ _ k hk, ← hsol.2.2 z hz, hkm]

/-- **Integral-curve–prolongation correspondence (converse)**: any curve $\gamma : \mathbb{R} \to
J^{m-1}(\mathbb{R}, \mathbb{R})$ on an open set $J \subseteq \mathbb{R}$ mapping $J$ into $U$ with
$\gamma(z)_0 = z$ and $\gamma'(z) = Z(\gamma(z))$ for all $z \in J$, where $\phi$ is continuous on
$U$ and $m \ge 1$, satisfies $\gamma(z) = j^{m-1}(\gamma_1)(z)$ and $y(z) = \gamma(z)_1$ solves
the $m$-th order ODE on $J$. -/
theorem isODESolutionOn_of_integralCurve {m' : ℕ} {φ : JetSpace (m' + 1) → ℝ}
    {U : Set (JetSpace (m' + 1))} (hφ : ContinuousOn φ U) {γ : ℝ → JetSpace (m' + 1)}
    {J : Set ℝ} (hJ : IsOpen J) (hγU : ∀ z ∈ J, γ z ∈ U) (hγ0 : ∀ z ∈ J, γ z 0 = z)
    (hγ' : ∀ z ∈ J, HasDerivWithinAt γ (odeVectorField φ (γ z)) J z) :
    (∀ z ∈ J, jetProlong (m' + 1) (fun t ↦ γ t 1) J z = γ z) ∧
      IsODESolutionOn φ U (fun t ↦ γ t 1) J := by
  have huniq : UniqueDiffOn ℝ J := hJ.uniqueDiffOn
  have hcomp : ∀ (k : ℕ) (hk : k < m' + 1),
      (∀ z ∈ J, iteratedDerivWithin k (fun t ↦ γ t 1) J z = γ z ⟨k + 1, by omega⟩) ∧
        DifferentiableOn ℝ (fun t ↦ γ t ⟨k + 1, by omega⟩) J := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨fun _ _ ↦ by simp, fun z hz ↦ ((hasDerivWithinAt_pi.mp (hγ' z hz))
        1).differentiableWithinAt⟩
    | succ k ih =>
      obtain ⟨ih_eq, _⟩ := ih (by omega)
      refine ⟨fun z hz ↦ ?_, fun z hz ↦
        ((hasDerivWithinAt_pi.mp (hγ' z hz)) (⟨k + 1, hk⟩ : Fin (m' + 1)).succ
          ).differentiableWithinAt⟩
      rw [iteratedDerivWithin_succ, derivWithin_congr ih_eq (ih_eq z hz)]
      have hd := (hasDerivWithinAt_pi.mp (hγ' z hz)) (⟨k, by omega⟩ : Fin (m' + 1)).succ
      rw [odeVectorField_succ_of_lt φ (γ z) ⟨k, by omega⟩ hk] at hd
      exact hd.derivWithin (huniq z hz)
  have hprolong : ∀ z ∈ J, jetProlong (m' + 1) (fun t ↦ γ t 1) J z = γ z := by
    intro z hz; ext j
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    · simp [hγ0 z hz]
    · rw [jetProlong_succ, (hcomp k.val k.isLt).1 z hz]
      rfl
  have htop_eq : ∀ z ∈ J, iteratedDerivWithin (m' + 1) (fun t ↦ γ t 1) J z = φ (γ z) := by
    intro z hz
    have hlast_eq := (hcomp m' (Nat.lt_succ_self m')).1
    rw [iteratedDerivWithin_succ, derivWithin_congr hlast_eq (hlast_eq z hz)]
    have hd := (hasDerivWithinAt_pi.mp (hγ' z hz)) (Fin.last (m' + 1))
    rw [odeVectorField_last] at hd
    exact hd.derivWithin (huniq z hz)
  have hcont_γ : ContinuousOn γ J := fun z hz ↦ (hγ' z hz).continuousWithinAt
  have hcd : ContDiffOn ℝ (m' + 1 : ℕ) (fun t ↦ γ t 1) J := by
    rw [contDiffOn_nat_iff_continuousOn_differentiableOn_deriv huniq]
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ (hcomp k hk).2.congr fun z hz ↦ (hcomp k hk).1 z hz⟩
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · exact (hφ.comp hcont_γ hγU).congr fun z hz ↦ htop_eq z hz
    · exact ((hcomp k hlt).2.continuousOn).congr fun z hz ↦ (hcomp k hlt).1 z hz
  exact ⟨hprolong, hcd, fun z hz ↦ (hprolong z hz).symm ▸ hγU z hz,
    fun z hz ↦ (hprolong z hz).symm ▸ htop_eq z hz⟩

/-! ### 4. $\mathcal{C}^\infty$-structures (Definition 1) -/

/-- The $i$-th prefix tuple $(Z, X_1, \ldots, X_i)$ of vector fields associated to an ODE right-hand
side $\phi$ and an $m$-tuple $X = (X_1, \ldots, X_m)$ on `JetSpace m`, for $i : \mathrm{Fin}\,
(m + 1)$. -/
def cinfPrefix {m : ℕ} (φ : JetSpace m → ℝ) (X : Fin m → JetSpace m → JetSpace m)
    (i : Fin (m + 1)) (r : Fin (i.val + 1)) : JetSpace m → JetSpace m :=
  Fin.cases (motive := fun _ ↦ JetSpace m → JetSpace m) (odeVectorField φ)
    (fun j : Fin i.val ↦ X ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ i.isLt)⟩) r

/-- Unfolding formula for `cinfPrefix`. -/
theorem cinfPrefix_def {m : ℕ} (φ : JetSpace m → ℝ) (X : Fin m → JetSpace m → JetSpace m)
    (i : Fin (m + 1)) (r : Fin (i.val + 1)) :
    cinfPrefix φ X i r =
      Fin.cases (motive := fun _ ↦ JetSpace m → JetSpace m) (odeVectorField φ)
        (fun j : Fin i.val ↦ X ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ i.isLt)⟩) r := by
  rfl

/-- At index $0$, `cinfPrefix φ X i 0` is `odeVectorField φ`. -/
@[simp, grind =]
theorem cinfPrefix_zero {m : ℕ} (φ : JetSpace m → ℝ) (X : Fin m → JetSpace m → JetSpace m)
    (i : Fin (m + 1)) : cinfPrefix φ X i 0 = odeVectorField φ :=
  Fin.cases_zero (motive := fun _ ↦ JetSpace m → JetSpace m)

/-- At index $j + 1$ ($j : \mathrm{Fin}\, i$), `cinfPrefix φ X i j.succ` is $X_j$. -/
@[simp, grind =]
theorem cinfPrefix_succ {m : ℕ} (φ : JetSpace m → ℝ) (X : Fin m → JetSpace m → JetSpace m)
    (i : Fin (m + 1)) (j : Fin i.val) :
    cinfPrefix φ X i j.succ = X ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ i.isLt)⟩ :=
  Fin.cases_succ (motive := fun _ ↦ JetSpace m → JetSpace m) j

/-- The full frame $(Z, X_1, \ldots, X_m)$ is `cinfPrefix φ X (Fin.last m)`. -/
abbrev cinfFullFrame {m : ℕ} (φ : JetSpace m → ℝ) (X : Fin m → JetSpace m → JetSpace m) :
    Fin (m + 1) → JetSpace m → JetSpace m := cinfPrefix φ X (Fin.last m)

/-- At index $j + 1$ ($j : \mathrm{Fin}\, m$), `cinfFullFrame φ X j.succ` is $X_j$. -/
theorem cinfFullFrame_succ {m : ℕ} (φ : JetSpace m → ℝ) (X : Fin m → JetSpace m → JetSpace m)
    (j : Fin m) : cinfFullFrame φ X j.succ = X j := by
  change cinfPrefix φ X (Fin.last m) (⟨j.val, by simp⟩ : Fin (Fin.last m).val).succ = X j; simp

/-- Inclusion of prefix distributions for $i \le k$. -/
theorem spanDist_cinfPrefix_mono {m : ℕ} (φ : JetSpace m → ℝ)
    (X : Fin m → JetSpace m → JetSpace m) {i k : Fin (m + 1)} (hik : i ≤ k) (p : JetSpace m) :
    spanDist (cinfPrefix φ X i) p ≤ spanDist (cinfPrefix φ X k) p := by
  intro u hu
  refine Submodule.span_induction (fun x hx ↦ ?_) (Submodule.zero_mem _)
    (fun _ _ _ _ ↦ Submodule.add_mem _) (fun c _ _ ↦ Submodule.smul_mem _ c) hu
  obtain ⟨r, rfl⟩ := hx
  rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨j, rfl⟩
  · change (cinfPrefix φ X i 0 p : TangentSpace 𝓘(ℝ, JetSpace m) p) ∈ spanDist (cinfPrefix φ X k) p
    rw [cinfPrefix_zero, ← cinfPrefix_zero φ X k]
    exact apply_mem_spanDist (cinfPrefix φ X k) 0 p
  · have hjk : j.val < k.val := lt_of_lt_of_le j.isLt hik
    change (cinfPrefix φ X i j.succ p : TangentSpace 𝓘(ℝ, JetSpace m) p) ∈
      spanDist (cinfPrefix φ X k) p
    rw [cinfPrefix_succ, ← cinfPrefix_succ φ X k ⟨j.val, hjk⟩]
    exact apply_mem_spanDist (cinfPrefix φ X k) (⟨j.val, hjk⟩ : Fin k.val).succ p

/-- **Definition 1 ($\mathcal{C}^\infty$-structure)**: an ordered family of $m$ vector fields
$(X_1, \ldots, X_m)$ on an open set $U \subseteq J^{m-1}(\mathbb{R}, \mathbb{R})$ is a
$\mathcal{C}^\infty$-structure for $y_m = \phi(z, y, y_1, \ldots, y_{m-1})$ on $U$ if $\phi$ is
smooth on $U$ and, for every $1 \le i \le m$, $(Z, X_1, \ldots, X_i)$ is a smooth
constant-rank-$(i + 1)$ distribution frame on $U$ whose spanned distribution is involutive on
$U$. -/
structure IsCInfStructureOn {m : ℕ} (φ : JetSpace m → ℝ)
    (X : Fin m → JetSpace m → JetSpace m) (U : Set (JetSpace m)) : Prop where
  /-- Smoothness of the ODE right-hand side $\phi$ on $U$. -/
  contDiffOn_rhs : ContDiffOn ℝ ∞ φ U
  /-- For every $r : \mathrm{Fin}\, m$, $(Z, X_1, \ldots, X_{r+1})$ is a smooth constant-rank-$(r +
  2)$ frame on $U$. -/
  smoothRank_prefix : ∀ r : Fin m, IsSmoothRankDistributionOn U (cinfPrefix φ X r.succ)
  /-- For every $r : \mathrm{Fin}\, m$, $\mathcal{S}(\{Z, X_1, \ldots, X_{r+1}\})$ is involutive on
  $U$. -/
  involutive_prefix : ∀ r : Fin m,
    TauCeti.IsInvolutiveDistributionOn 𝓘(ℝ, JetSpace m)
      (spanDist (cinfPrefix φ X r.succ)) U

/-- Monotonicity of `IsCInfStructureOn` when restricting to $U' \subseteq U$. -/
theorem IsCInfStructureOn.mono {m : ℕ} {φ : JetSpace m → ℝ}
    {X : Fin m → JetSpace m → JetSpace m} {U U' : Set (JetSpace m)}
    (hC : IsCInfStructureOn φ X U) (hU : U' ⊆ U) : IsCInfStructureOn φ X U' where
  contDiffOn_rhs := hC.contDiffOn_rhs.mono hU
  smoothRank_prefix r := (hC.smoothRank_prefix r).mono hU
  involutive_prefix r := (hC.involutive_prefix r).mono hU

/-- Every vector field $X_j$ in a $\mathcal{C}^\infty$-structure is $\mathcal{C}^\infty$ on $U$. -/
theorem IsCInfStructureOn.contDiffOn_vecField {m : ℕ} {φ : JetSpace m → ℝ}
    {X : Fin m → JetSpace m → JetSpace m} {U : Set (JetSpace m)}
    (hC : IsCInfStructureOn φ X U) (j : Fin m) : ContDiffOn ℝ ∞ (X j) U := by
  let idx : Fin j.succ.val := ⟨j.val, Nat.lt_succ_self j.val⟩
  have h := (hC.smoothRank_prefix j).contDiffOn idx.succ
  rwa [cinfPrefix_succ] at h

/-- When $m \ge 1$, the full frame $(Z, X_1, \ldots, X_m)$ is a smooth constant-rank-$(m + 1)$
frame on $U$. -/
theorem IsCInfStructureOn.smoothRank_fullFrame {m : ℕ} [NeZero m] {φ : JetSpace m → ℝ}
    {X : Fin m → JetSpace m → JetSpace m} {U : Set (JetSpace m)}
    (hC : IsCInfStructureOn φ X U) : IsSmoothRankDistributionOn U (cinfFullFrame φ X) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  exact hC.smoothRank_prefix (Fin.last m')

/-- When $m \ge 1$, $(Z(p), X_1(p), \ldots, X_m(p))$ are linearly independent at every $p \in U$.
-/
theorem IsCInfStructureOn.linearIndependent_fullFrame {m : ℕ} [NeZero m] {φ : JetSpace m → ℝ}
    {X : Fin m → JetSpace m → JetSpace m} {U : Set (JetSpace m)}
    (hC : IsCInfStructureOn φ X U) {p : JetSpace m} (hp : p ∈ U) :
    LinearIndependent ℝ (fun j : Fin (m + 1) ↦ cinfFullFrame φ X j p) :=
  hC.smoothRank_fullFrame.linearIndependent hp

/-- Pointwise constructor for `IsCInfStructureOn` on an open set $U$ from smoothness of $\phi$ and
$X_j$, linear independence of $(Z, X_1, \ldots, X_m)$, and the Lie-bracket closure conditions
$[X_i, Z] \in \mathcal{S}(\{Z, X_1, \ldots, X_i\})$ and $[X_i, X_j] \in \mathcal{S}(\{Z, X_1,
\ldots, X_j\})$ for $i < j$. -/
theorem IsCInfStructureOn.of_lieBracket {m : ℕ} {φ : JetSpace m → ℝ}
    {X : Fin m → JetSpace m → JetSpace m} {U : Set (JetSpace m)} (hU : IsOpen U)
    (hφ : ContDiffOn ℝ ∞ φ U) (hX : ∀ j : Fin m, ContDiffOn ℝ ∞ (X j) U)
    (hli : ∀ p ∈ U, LinearIndependent ℝ (fun j : Fin (m + 1) ↦ cinfFullFrame φ X j p))
    (hXZ : ∀ r : Fin m, ∀ p ∈ U,
      VectorField.lieBracketWithin ℝ (X r) (odeVectorField φ) U p ∈
        spanDist (cinfPrefix φ X r.succ) p)
    (hXX : ∀ i j : Fin m, i < j → ∀ p ∈ U,
      VectorField.lieBracketWithin ℝ (X i) (X j) U p ∈
        spanDist (cinfPrefix φ X j.succ) p) :
    IsCInfStructureOn φ X U := by
  have hZ : ContDiffOn ℝ ∞ (odeVectorField φ) U := contDiffOn_odeVectorField hφ
  have hrank : ∀ r : Fin m, IsSmoothRankDistributionOn U (cinfPrefix φ X r.succ) := by
    intro r; rw [isSmoothRankDistributionOn_iff]
    refine ⟨fun a ↦ ?_, fun p hp ↦ ?_⟩
    · rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨j, rfl⟩
      · simpa using hZ
      · simpa using hX ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ r.succ.isLt)⟩
    · let emb : Fin (r.succ.val + 1) → Fin (m + 1) := Fin.castLE (Nat.succ_le_of_lt r.succ.isLt)
      have hcomp : (fun i : Fin (r.succ.val + 1) ↦ cinfPrefix φ X r.succ i p) =
          (fun j : Fin (m + 1) ↦ cinfFullFrame φ X j p) ∘ emb := by
        ext a k
        rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨j, rfl⟩
        · simp [emb]
        · have hj : j.val < m := lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ r.succ.isLt)
          have hemb_succ : emb j.succ = (⟨j.val, hj⟩ : Fin m).succ := by ext; simp [emb]
          rw [Function.comp_apply, hemb_succ, cinfFullFrame_succ, cinfPrefix_succ]
      rw [hcomp]; exact (hli p hp).comp emb (Fin.castLE_injective (Nat.succ_le_of_lt r.succ.isLt))
  refine ⟨hφ, hrank, fun r ↦ ?_⟩
  rw [isInvolutiveDistributionOn_iff_lieBracketWithin_mem hU (hrank r)]
  intro a b p hp
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨ia, rfl⟩
  · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨ib, rfl⟩
    · simp only [VectorField.lieBracketWithin_self, Pi.zero_apply]; exact Submodule.zero_mem _
    · simp only [cinfPrefix_zero, cinfPrefix_succ]
      have hib : ib.val < r.val + 1 := ib.isLt
      rw [VectorField.lieBracketWithin_swap, Pi.neg_apply]
      exact Submodule.neg_mem _ (spanDist_cinfPrefix_mono φ X
        (Fin.le_iff_val_le_val.mpr (by simp; omega)) p (hXZ ⟨ib.val, by omega⟩ p hp))
  · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨ib, rfl⟩
    · simp only [cinfPrefix_succ, cinfPrefix_zero]
      have hia : ia.val < r.val + 1 := ia.isLt
      exact spanDist_cinfPrefix_mono φ X
        (Fin.le_iff_val_le_val.mpr (by simp; omega)) p (hXZ ⟨ia.val, by omega⟩ p hp)
    · simp only [cinfPrefix_succ]
      have hia : ia.val < r.val + 1 := ia.isLt
      have hib : ib.val < r.val + 1 := ib.isLt
      rcases lt_trichotomy ia.val ib.val with hlt | heq | hgt
      · exact spanDist_cinfPrefix_mono φ X
          (Fin.le_iff_val_le_val.mpr (by simp; omega)) p
          (hXX ⟨ia.val, by omega⟩ ⟨ib.val, by omega⟩ hlt p hp)
      · have hsame : (⟨ia.val, by omega⟩ : Fin m) = ⟨ib.val, by omega⟩ := Fin.ext heq
        rw [hsame, VectorField.lieBracketWithin_self, Pi.zero_apply]; exact Submodule.zero_mem _
      · rw [VectorField.lieBracketWithin_swap, Pi.neg_apply]
        exact Submodule.neg_mem _ (spanDist_cinfPrefix_mono φ X
          (Fin.le_iff_val_le_val.mpr (by simp; omega)) p
          (hXX ⟨ib.val, by omega⟩ ⟨ia.val, by omega⟩ hgt p hp))

/-! ### 5. Contracted Pfaffian $1$-forms $\omega_1, \ldots, \omega_m$ -/

/-- Auxiliary cast-free iterated interior product along a `List` of vector fields. -/
def iteratedInteriorList {n l : ℕ} :
    ∀ (ys : List ((Fin n → ℝ) → (Fin n → ℝ))), DiffForm n (l + ys.length) → DiffForm n l
  | [], η => η
  | y :: ys, η => iteratedInteriorList ys (interiorForm y η)

/-- Evaluation of `iteratedInteriorList [Y_0, …, Y_{k-1}] η` at $p$ on $v$. -/
theorem iteratedInteriorList_apply {n l : ℕ}
    (ys : List ((Fin n → ℝ) → (Fin n → ℝ))) (η : DiffForm n (l + ys.length))
    (p : Fin n → ℝ) (v : Fin l → (Fin n → ℝ)) :
    iteratedInteriorList ys η p v =
      η p (fun r : Fin (l + ys.length) ↦
        if hr : r.val < ys.length then ys[r.val] p
        else v ⟨r.val - ys.length, by omega⟩) := by
  induction ys with
  | nil =>
    simp only [iteratedInteriorList, List.length_nil, not_lt_zero, dite_false, Nat.sub_zero]
    congr 1
  | cons y ys ih =>
    simp only [iteratedInteriorList]
    rw [ih (interiorForm y η), interiorForm_apply]
    congr 1; ext r j
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
    · rfl
    · simp only [Matrix.cons_val_succ, Fin.val_succ, List.length_cons, Nat.add_lt_add_iff_right]
      split_ifs with hr
      · rfl
      · have hidx : (⟨r'.val - ys.length, by omega⟩ : Fin l) =
            ⟨r'.val + 1 - (ys.length + 1), by omega⟩ := Fin.ext (by simp)
        rw [hidx]

/-- Smoothness of `interiorForm Y η` on $U$ when $Y$ and $\eta$ are $\mathcal{C}^r$ on $U$. -/
theorem contDiffOn_interiorForm {n k : ℕ} {r : ℕ∞ω} {U : Set (Fin n → ℝ)}
    {Y : (Fin n → ℝ) → (Fin n → ℝ)} {η : DiffForm n (k + 1)}
    (hY : ContDiffOn ℝ r Y U) (hη : ContDiffOn ℝ r η U) :
    ContDiffOn ℝ r (interiorForm Y η) U :=
  (((ContinuousAlternatingMap.curryLeftLI
    (𝕜 := ℝ) (E := Fin n → ℝ) (F := ℝ) (n := k)).toContinuousLinearMap
    ).contDiff.comp_contDiffOn hη).clm_apply hY

/-- Smoothness of `iteratedInteriorList ys η` on $U$. -/
theorem contDiffOn_iteratedInteriorList {n l : ℕ} {r : ℕ∞ω} {U : Set (Fin n → ℝ)}
    (ys : List ((Fin n → ℝ) → (Fin n → ℝ))) {η : DiffForm n (l + ys.length)}
    (hys : ∀ Y ∈ ys, ContDiffOn ℝ r Y U) (hη : ContDiffOn ℝ r η U) :
    ContDiffOn ℝ r (iteratedInteriorList ys η) U := by
  induction ys with
  | nil => exact hη
  | cons y ys ih =>
    exact ih (fun Y hY ↦ hys Y (List.mem_cons_of_mem y hY))
      (contDiffOn_interiorForm (hys y List.mem_cons_self) hη)

/-- Tuple $(Z, X_1, \ldots, \widehat{X_{i+1}}, \ldots, X_m)$ omitting $X_i$ from the full frame. -/
def cinfContractFields {m : ℕ} (φ : JetSpace m → ℝ) (X : Fin m → JetSpace m → JetSpace m)
    (i : Fin m) : Fin m → JetSpace m → JetSpace m :=
  fun k ↦ cinfFullFrame φ X (i.succ.succAbove k)

/-- At index $0$ ($m \ge 1$), `cinfContractFields φ X i 0` is `odeVectorField φ`. -/
@[simp]
theorem cinfContractFields_zero {m' : ℕ} (φ : JetSpace (m' + 1) → ℝ)
    (X : Fin (m' + 1) → JetSpace (m' + 1) → JetSpace (m' + 1)) (i : Fin (m' + 1)) :
    cinfContractFields φ X i 0 = odeVectorField φ := by simp [cinfContractFields]

/-- At index $k + 1$, `cinfContractFields φ X i k.succ` is $X_{i.\mathrm{succAbove}(k)}$. -/
@[simp]
theorem cinfContractFields_succ {m' : ℕ} (φ : JetSpace (m' + 1) → ℝ)
    (X : Fin (m' + 1) → JetSpace (m' + 1) → JetSpace (m' + 1))
    (i : Fin (m' + 1)) (k : Fin m') :
    cinfContractFields φ X i k.succ = X (i.succAbove k) := by
  rw [cinfContractFields, Fin.succ_succAbove_succ, cinfFullFrame_succ]

/-- Reindex a continuous alternating map along an equivalence of finite index types. -/
private def reindexAlt {n a b : ℕ} (e : Fin a ≃ Fin b)
    (α : (Fin n → ℝ) [⋀^Fin a]→L[ℝ] ℝ) : (Fin n → ℝ) [⋀^Fin b]→L[ℝ] ℝ :=
  { α.toAlternatingMap.domDomCongr e with
    toContinuousMultilinearMap := α.toContinuousMultilinearMap.domDomCongr e }

/-- **Pfaffian $1$-forms $\omega_1, \ldots, \omega_m$ of a $\mathcal{C}^\infty$-structure**,
defined by iterated interior contraction of $\boldsymbol{\Omega}$ with $Z$ and all $X_j$
($j \neq i$): $\omega_i = X_m \lrcorner \cdots \lrcorner \widehat{X_i} \lrcorner \cdots \lrcorner
X_1 \lrcorner Z \lrcorner \boldsymbol{\Omega}$. -/
def cinfPfaffianForm {m : ℕ} (φ : JetSpace m → ℝ) (X : Fin m → JetSpace m → JetSpace m)
    (i : Fin m) : DiffForm (m + 1) 1 :=
  let ys : List (JetSpace m → JetSpace m) := List.ofFn (cinfContractFields φ X i)
  have hlen : m + 1 = 1 + ys.length := by simp [ys]; omega
  iteratedInteriorList ys (fun _ ↦ reindexAlt (finCongr hlen) (detAlternatingCLM m))

/-- Matrix of vectors $(Z(p), X_1(p), \ldots, \widehat{X_i(p)}, \ldots, X_m(p), v)$ entering the
determinant evaluation of $\omega_i(p)(v)$. -/
def cinfPfaffianMatrix {m : ℕ} (φ : JetSpace m → ℝ) (X : Fin m → JetSpace m → JetSpace m)
    (i : Fin m) (p v : JetSpace m) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  fun r ↦ if hr : r.val < m then cinfContractFields φ X i ⟨r.val, hr⟩ p else v

/-- Determinant evaluation formula for `cinfPfaffianForm`:
$\omega_i(p)(v) = \det(Z(p), X_1(p), \ldots, \widehat{X_i(p)}, \ldots, X_m(p), v)$. -/
@[simp, grind =]
theorem cinfPfaffianForm_apply {m : ℕ} (φ : JetSpace m → ℝ)
    (X : Fin m → JetSpace m → JetSpace m) (i : Fin m) (p : JetSpace m)
    (v : Fin 1 → JetSpace m) :
    cinfPfaffianForm φ X i p v = Matrix.det (cinfPfaffianMatrix φ X i p (v 0)) := by
  dsimp only [cinfPfaffianForm]
  rw [iteratedInteriorList_apply]
  change Matrix.det _ = Matrix.det (cinfPfaffianMatrix φ X i p (v 0))
  congr 1; ext r c
  have hys_len : (List.ofFn (cinfContractFields φ X i)).length = m := List.length_ofFn
  simp only [finCongr_apply, Fin.val_cast, cinfPfaffianMatrix]
  split_ifs with hr₁ hr₂ hr₂
  · rw [List.getElem_ofFn]; simp
  · omega
  · omega
  · rw [Subsingleton.elim (⟨r.val - (List.ofFn (cinfContractFields φ X i)).length, by omega⟩ :
      Fin 1) 0]

/-- Smoothness of each Pfaffian $1$-form $\omega_i$ on $U$ for a $\mathcal{C}^\infty$-structure. -/
theorem IsCInfStructureOn.contDiffOn_cinfPfaffianForm {m : ℕ} {φ : JetSpace m → ℝ}
    {X : Fin m → JetSpace m → JetSpace m} {U : Set (JetSpace m)}
    (hC : IsCInfStructureOn φ X U) (i : Fin m) :
    ContDiffOn ℝ ∞ (cinfPfaffianForm φ X i) U := by
  dsimp only [cinfPfaffianForm]
  refine contDiffOn_iteratedInteriorList _ (fun Y hY ↦ ?_) contDiffOn_const
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hY
  dsimp only [cinfContractFields]
  rcases Fin.eq_zero_or_eq_succ (i.succ.succAbove k) with h0 | ⟨j, hj⟩
  · rw [h0, cinfFullFrame, cinfPrefix_zero]; exact contDiffOn_odeVectorField hC.contDiffOn_rhs
  · rw [hj, cinfFullFrame_succ]; exact hC.contDiffOn_vecField j

/-- Explicit contraction formula for $\omega_1$ when $m = 3$:
$\omega_1 = X_3 \lrcorner X_2 \lrcorner Z \lrcorner \boldsymbol{\Omega}$. -/
theorem cinfPfaffianForm_three_zero (φ : JetSpace 3 → ℝ) (X : Fin 3 → JetSpace 3 → JetSpace 3) :
    cinfPfaffianForm φ X 0 =
      interiorForm (X 2) (interiorForm (X 1) (interiorForm (odeVectorField φ) (jetVolumeForm 3))) :=
  by
  funext p; ext v; simp only [cinfPfaffianForm_apply, interiorForm_apply, jetVolumeForm_apply]
  congr 1; ext r c; fin_cases r <;> rfl

/-- Explicit contraction formula for $\omega_2$ when $m = 3$:
$\omega_2 = X_3 \lrcorner X_1 \lrcorner Z \lrcorner \boldsymbol{\Omega}$. -/
theorem cinfPfaffianForm_three_one (φ : JetSpace 3 → ℝ) (X : Fin 3 → JetSpace 3 → JetSpace 3) :
    cinfPfaffianForm φ X 1 =
      interiorForm (X 2) (interiorForm (X 0) (interiorForm (odeVectorField φ) (jetVolumeForm 3))) :=
  by
  funext p; ext v; simp only [cinfPfaffianForm_apply, interiorForm_apply, jetVolumeForm_apply]
  congr 1; ext r c; fin_cases r <;> rfl

/-- Explicit contraction formula for $\omega_3$ when $m = 3$:
$\omega_3 = X_2 \lrcorner X_1 \lrcorner Z \lrcorner \boldsymbol{\Omega}$. -/
theorem cinfPfaffianForm_three_two (φ : JetSpace 3 → ℝ) (X : Fin 3 → JetSpace 3 → JetSpace 3) :
    cinfPfaffianForm φ X 2 =
      interiorForm (X 1) (interiorForm (X 0) (interiorForm (odeVectorField φ) (jetVolumeForm 3))) :=
  by
  funext p; ext v; simp only [cinfPfaffianForm_apply, interiorForm_apply, jetVolumeForm_apply]
  congr 1; ext r c; fin_cases r <;> rfl

/-- Every Pfaffian $1$-form $\omega_i$ annihilates the ODE vector field $Z$. -/
@[grind =]
theorem cinfPfaffianForm_apply_odeVectorField {m : ℕ} (φ : JetSpace m → ℝ)
    (X : Fin m → JetSpace m → JetSpace m) (i : Fin m) (p : JetSpace m) :
    cinfPfaffianForm φ X i p ![odeVectorField φ p] = 0 := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
  rw [cinfPfaffianForm_apply]
  refine Matrix.det_zero_of_row_eq (i := (0 : Fin (m' + 2))) (j := Fin.last (m' + 1))
    (fun h ↦ by simpa using congrArg Fin.val h) ?_
  ext c; simp [cinfPfaffianMatrix]

/-- For $j \neq i$, the Pfaffian $1$-form $\omega_i$ annihilates $X_j$. -/
theorem cinfPfaffianForm_apply_vecField_of_ne {m : ℕ} (φ : JetSpace m → ℝ)
    (X : Fin m → JetSpace m → JetSpace m) {i j : Fin m} (hij : j ≠ i) (p : JetSpace m) :
    cinfPfaffianForm φ X i p ![X j p] = 0 := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
  have hj_mem : j ∈ Set.range i.succAbove := by rw [Fin.range_succAbove]; exact hij
  obtain ⟨k, rfl⟩ := hj_mem
  rw [cinfPfaffianForm_apply]
  let r₀ : Fin (m' + 2) := ⟨k.val + 1, by omega⟩
  refine Matrix.det_zero_of_row_eq (i := r₀) (j := Fin.last (m' + 1))
    (fun h ↦ by
      have hval : k.val + 1 = m' + 1 := by simpa [r₀] using congrArg Fin.val h
      exact k.isLt.ne (Nat.succ.inj hval)) ?_
  ext c
  have hr₀ : r₀.val < m' + 1 := Nat.succ_lt_succ k.isLt
  have hk_eq : (⟨r₀.val, hr₀⟩ : Fin (m' + 1)) = k.succ := by ext; simp [r₀]
  simp [cinfPfaffianMatrix, hr₀, hk_eq]

/-- On $X_i(p)$, $\omega_i(p)(X_i(p)) = (-1)^{m - 1 - i} \det(Z(p), X_1(p), \ldots, X_m(p))$. -/
theorem cinfPfaffianForm_apply_vecField_self {m : ℕ} (φ : JetSpace m → ℝ)
    (X : Fin m → JetSpace m → JetSpace m) (i : Fin m) (p : JetSpace m) :
    cinfPfaffianForm φ X i p ![X i p] =
      (-1 : ℝ) ^ (m - 1 - i.val) * Matrix.det (fun r : Fin (m + 1) ↦ cinfFullFrame φ X r p) := by
  rw [cinfPfaffianForm_apply, Matrix.cons_val_zero]
  let detAlt : (JetSpace m) [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ := Matrix.detRowAlternating
  have hfull : (fun r : Fin (m + 1) ↦ cinfFullFrame φ X r p) =
      i.succ.insertNth (X i p) (fun k : Fin m ↦ cinfContractFields φ X i k p) := by
    ext r c; rcases eq_or_ne r i.succ with rfl | hr
    · simp
    · have hmem : r ∈ Set.range i.succ.succAbove := by rw [Fin.range_succAbove]; exact hr
      obtain ⟨k, rfl⟩ := hmem
      rw [Fin.insertNth_apply_succAbove]; rfl
  have hmat : cinfPfaffianMatrix φ X i p (X i p) =
      (Fin.last m).insertNth (X i p) (fun k : Fin m ↦ cinfContractFields φ X i k p) := by
    ext r c; rcases eq_or_ne r (Fin.last m) with rfl | hr
    · simp [cinfPfaffianMatrix]
    · have hlt : r.val < m := Nat.lt_of_le_of_ne (Fin.le_last r) (Fin.val_ne_of_ne hr)
      have hsucc : (Fin.last m).succAbove ⟨r.val, hlt⟩ = r := by ext; simp [Fin.succAbove_last]
      conv_rhs => rw [← hsucc, Fin.insertNth_apply_succAbove]
      simp [cinfPfaffianMatrix, hlt]
  have h1 : Matrix.det (fun r : Fin (m + 1) ↦ cinfFullFrame φ X r p) =
      (-1 : ℤ) ^ i.succ.val •
        detAlt.curryLeft (X i p) (fun k : Fin m ↦ cinfContractFields φ X i k p) := by
    change detAlt (fun r : Fin (m + 1) ↦ cinfFullFrame φ X r p) = _
    rw [hfull]
    exact AlternatingMap.map_insertNth detAlt i.succ (X i p)
      (fun k : Fin m ↦ cinfContractFields φ X i k p)
  have h2 : Matrix.det (cinfPfaffianMatrix φ X i p (X i p)) =
      (-1 : ℤ) ^ (Fin.last m).val •
        detAlt.curryLeft (X i p) (fun k : Fin m ↦ cinfContractFields φ X i k p) := by
    change detAlt (cinfPfaffianMatrix φ X i p (X i p)) = _
    rw [hmat]
    exact AlternatingMap.map_insertNth detAlt (Fin.last m) (X i p)
      (fun k : Fin m ↦ cinfContractFields φ X i k p)
  rw [h1, h2]
  simp only [Fin.val_succ, Fin.val_last, ← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one]
  set d := detAlt.curryLeft (X i p) (fun k : Fin m ↦ cinfContractFields φ X i k p)
  have hpow : (-1 : ℝ) ^ m = (-1 : ℝ) ^ (m - 1 - i.val) * (-1 : ℝ) ^ (i.val + 1) := by
    rw [← pow_add, show m - 1 - i.val + (i.val + 1) = m by omega]
  calc ((-1 : ℝ) ^ m * d) = ((-1 : ℝ) ^ (m - 1 - i.val) * (-1 : ℝ) ^ (i.val + 1)) * d := by
        rw [hpow]
    _ = (-1 : ℝ) ^ (m - 1 - i.val) * ((-1 : ℝ) ^ (i.val + 1) * d) := mul_assoc _ _ _

/-- For a $\mathcal{C}^\infty$-structure on $U$, at every $p \in U$, $\omega_i(p)(X_i(p)) \neq 0$.
-/
theorem IsCInfStructureOn.cinfPfaffianForm_apply_vecField_self_ne_zero {m : ℕ}
    {φ : JetSpace m → ℝ} {X : Fin m → JetSpace m → JetSpace m} {U : Set (JetSpace m)}
    (hC : IsCInfStructureOn φ X U) (i : Fin m) {p : JetSpace m} (hp : p ∈ U) :
    cinfPfaffianForm φ X i p ![X i p] ≠ 0 := by
  have : NeZero m := ⟨(Fin.pos i).ne'⟩
  rw [cinfPfaffianForm_apply_vecField_self]
  apply mul_ne_zero (pow_ne_zero _ (by norm_num))
  have hli := hC.linearIndependent_fullFrame hp
  have hcard : Fintype.card (Fin (m + 1)) = Module.finrank ℝ (JetSpace m) := by simp
  let B := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hspan : Submodule.span ℝ (Set.range fun r : Fin (m + 1) ↦ cinfFullFrame φ X r p) = ⊤ := by
    simpa [B] using B.span_eq
  let b : Module.Basis (Fin (m + 1)) ℝ (JetSpace m) := Pi.basisFun ℝ (Fin (m + 1))
  have hunit : IsUnit (b.det (fun r : Fin (m + 1) ↦ cinfFullFrame φ X r p)) :=
    (b.is_basis_iff_det).mp ⟨hli, hspan⟩
  have hbdet : b.det (fun r : Fin (m + 1) ↦ cinfFullFrame φ X r p) =
      Matrix.det (fun r : Fin (m + 1) ↦ cinfFullFrame φ X r p) := by
    change Matrix.det (b.toMatrix (fun r : Fin (m + 1) ↦ cinfFullFrame φ X r p)) = _
    rw [Module.Basis.coePiBasisFun.toMatrix_eq_transpose]
    exact Matrix.det_transpose (fun r c ↦ cinfFullFrame φ X r p c)
  rw [← hbdet]
  exact hunit.ne_zero

/-- For a $\mathcal{C}^\infty$-structure on $U$, every Pfaffian $1$-form $\omega_i$ is nowhere
vanishing on $U$. -/
theorem IsCInfStructureOn.cinfPfaffianForm_ne_zero {m : ℕ}
    {φ : JetSpace m → ℝ} {X : Fin m → JetSpace m → JetSpace m} {U : Set (JetSpace m)}
    (hC : IsCInfStructureOn φ X U) (i : Fin m) {p : JetSpace m} (hp : p ∈ U) :
    cinfPfaffianForm φ X i p ≠ 0 :=
  fun h0 ↦ hC.cinfPfaffianForm_apply_vecField_self_ne_zero i hp (by simp [h0])

/-- The continuous linear functional on `Fin n → ℝ` associated to a $1$-form at $p$. -/
def oneFormToCLM {n : ℕ} (α : DiffForm n 1) (p : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  (α p).toContinuousLinearMap 0 0

/-- Evaluation of `oneFormToCLM α p` on $v$ equals $\alpha(p)(![v])$. -/
@[simp, grind =]
theorem oneFormToCLM_apply {n : ℕ} (α : DiffForm n 1) (p v : Fin n → ℝ) :
    oneFormToCLM α p v = α p ![v] := by
  rw [oneFormToCLM, ContinuousAlternatingMap.toContinuousLinearMap_apply]
  congr 1; ext k; fin_cases k; rfl

/-- Pointwise kernel of a $1$-form $\alpha$ at $p \in \mathbb{R}^n$. -/
def oneFormKer {n : ℕ} (α : DiffForm n 1) (p : Fin n → ℝ) :
    Submodule ℝ (TangentSpace 𝓘(ℝ, Fin n → ℝ) p) where
  carrier := {v : TangentSpace 𝓘(ℝ, Fin n → ℝ) p | α p ![v] = 0}
  zero_mem' := by
    change α p ![0] = 0
    rw [← oneFormToCLM_apply, map_zero]
  add_mem' {u w} hu hw := by
    let u' : Fin n → ℝ := u
    let w' : Fin n → ℝ := w
    change α p ![u' + w'] = 0
    have hu' : oneFormToCLM α p u' = 0 := by rw [oneFormToCLM_apply]; exact hu
    have hw' : oneFormToCLM α p w' = 0 := by rw [oneFormToCLM_apply]; exact hw
    rw [← oneFormToCLM_apply, map_add, hu', hw', add_zero]
  smul_mem' c {u} hu := by
    let u' : Fin n → ℝ := u
    change α p ![c • u'] = 0
    have hu' : oneFormToCLM α p u' = 0 := by rw [oneFormToCLM_apply]; exact hu
    rw [← oneFormToCLM_apply, map_smul, hu', smul_zero]

/-- Membership in `oneFormKer α p` is vanishing of $\alpha(p)(![v])$. -/
@[simp, grind =]
theorem mem_oneFormKer_iff {n : ℕ} {α : DiffForm n 1} {p : Fin n → ℝ}
    {v : TangentSpace 𝓘(ℝ, Fin n → ℝ) p} : v ∈ oneFormKer α p ↔ α p ![v] = 0 := Iff.rfl

/-- **Kernel filtration of the Pfaffian $1$-forms**: for a $\mathcal{C}^\infty$-structure on $U$
at $p \in U$, $v \in \mathcal{S}(\{Z(p), X_1(p), \ldots, X_k(p)\})$ iff $\omega_i(p)(v) = 0$ for
all $k \le i < m$. -/
theorem IsCInfStructureOn.mem_spanDist_cinfPrefix_iff_forall_cinfPfaffianForm_eq_zero {m : ℕ}
    [NeZero m] {φ : JetSpace m → ℝ} {X : Fin m → JetSpace m → JetSpace m}
    {U : Set (JetSpace m)} (hC : IsCInfStructureOn φ X U) {p : JetSpace m} (hp : p ∈ U)
    (k : Fin (m + 1)) (v : TangentSpace 𝓘(ℝ, JetSpace m) p) :
    v ∈ spanDist (cinfPrefix φ X k) p ↔
      ∀ i : Fin m, k.val ≤ i.val → cinfPfaffianForm φ X i p ![v] = 0 := by
  refine ⟨fun hv i hki ↦ ?_, fun hv ↦ ?_⟩
  · have hle : spanDist (cinfPrefix φ X k) p ≤ oneFormKer (cinfPfaffianForm φ X i) p := by
      intro u hu
      refine Submodule.span_induction (fun x hx ↦ ?_) (Submodule.zero_mem _)
        (fun _ _ _ _ ↦ Submodule.add_mem _) (fun c _ _ ↦ Submodule.smul_mem _ c) hu
      obtain ⟨r, rfl⟩ := hx
      change cinfPfaffianForm φ X i p ![cinfPrefix φ X k r p] = 0
      rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨j, rfl⟩
      · exact cinfPfaffianForm_apply_odeVectorField φ X i p
      · rw [cinfPrefix_succ]
        have hlt : j.val < i.val := lt_of_lt_of_le j.isLt hki
        exact cinfPfaffianForm_apply_vecField_of_ne φ X
          (Fin.ne_of_lt (Fin.lt_def.mpr hlt)) p
    exact mem_oneFormKer_iff.mp (hle hv)
  · have hli := hC.linearIndependent_fullFrame hp
    have hcard : Fintype.card (Fin (m + 1)) = Module.finrank ℝ (JetSpace m) := by simp
    let B : Module.Basis (Fin (m + 1)) ℝ (JetSpace m) :=
      basisOfLinearIndependentOfCardEqFinrank hli hcard
    let w : JetSpace m := v
    have hw_sum : w = ∑ r : Fin (m + 1), B.repr w r • cinfFullFrame φ X r p := by
      simpa [B] using (B.sum_repr w).symm
    have hcoeff_zero : ∀ i : Fin m, k.val ≤ i.val → B.repr w i.succ = 0 := by
      intro i hki
      have hval : oneFormToCLM (cinfPfaffianForm φ X i) p w = 0 := by
        rw [oneFormToCLM_apply]; exact hv i hki
      rw [hw_sum, map_sum] at hval
      have hsum_eq : (∑ r : Fin (m + 1), B.repr w r * oneFormToCLM (cinfPfaffianForm φ X i) p
          (cinfFullFrame φ X r p)) =
          B.repr w i.succ * cinfPfaffianForm φ X i p ![X i p] := by
        rw [Finset.sum_eq_single i.succ]
        · rw [oneFormToCLM_apply, cinfFullFrame_succ]
        · intro r _ hne
          rw [oneFormToCLM_apply]
          rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨j, rfl⟩
          · rw [cinfFullFrame, cinfPrefix_zero, cinfPfaffianForm_apply_odeVectorField, mul_zero]
          · rw [cinfFullFrame_succ,
              cinfPfaffianForm_apply_vecField_of_ne φ X (fun heq ↦ hne (congrArg Fin.succ heq)) p,
              mul_zero]
        · exact fun hmem ↦ absurd (Finset.mem_univ i.succ) hmem
      simp only [map_smul, smul_eq_mul] at hval
      rw [hsum_eq] at hval
      exact (mul_eq_zero.mp hval).resolve_right
        (hC.cinfPfaffianForm_apply_vecField_self_ne_zero i hp)
    change w ∈ Submodule.span ℝ (Set.range fun r ↦ cinfPrefix φ X k r p)
    rw [hw_sum]
    refine Submodule.sum_mem _ fun r _ ↦ ?_
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨j, rfl⟩
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp⟩)
    · by_cases hjk : j.val < k.val
      · refine Submodule.smul_mem _ _
          (Submodule.subset_span ⟨(⟨j.val, hjk⟩ : Fin k.val).succ, ?_⟩)
        change cinfPrefix φ X k (⟨j.val, hjk⟩ : Fin k.val).succ p = cinfFullFrame φ X j.succ p
        rw [cinfPrefix_succ, cinfFullFrame_succ]
      · rw [hcoeff_zero j (Nat.le_of_not_lt hjk), zero_smul]; exact Submodule.zero_mem _

/-- At every $p \in U$, $\ker \omega_m(p) = \mathcal{S}(\{Z(p), X_1(p), \ldots, X_{m-1}(p)\})$. -/
theorem IsCInfStructureOn.ker_cinfPfaffianForm_last_eq {m' : ℕ}
    {φ : JetSpace (m' + 1) → ℝ} {X : Fin (m' + 1) → JetSpace (m' + 1) → JetSpace (m' + 1)}
    {U : Set (JetSpace (m' + 1))} (hC : IsCInfStructureOn φ X U)
    {p : JetSpace (m' + 1)} (hp : p ∈ U) :
    oneFormKer (cinfPfaffianForm φ X (Fin.last m')) p =
      spanDist (cinfPrefix φ X ⟨m', by omega⟩) p := by
  ext v
  rw [mem_oneFormKer_iff,
    hC.mem_spanDist_cinfPrefix_iff_forall_cinfPfaffianForm_eq_zero hp ⟨m', by omega⟩ v]
  refine ⟨fun hv i hi ↦ ?_, fun hv ↦ hv (Fin.last m') (by simp)⟩
  have hilast : i = Fin.last m' := Fin.ext (by simp at hi ⊢; omega)
  rwa [hilast]

/-- Common kernel of all $m$ Pfaffian $1$-forms $\omega_1(p), \ldots, \omega_m(p)$ at $p \in U$ is
the line $\mathbb{R} \cdot Z(p)$ spanned by the ODE vector field. -/
theorem IsCInfStructureOn.iInf_ker_cinfPfaffianForm_eq_span_odeVectorField {m : ℕ} [NeZero m]
    {φ : JetSpace m → ℝ} {X : Fin m → JetSpace m → JetSpace m} {U : Set (JetSpace m)}
    (hC : IsCInfStructureOn φ X U) {p : JetSpace m} (hp : p ∈ U) :
    (⨅ i : Fin m, oneFormKer (cinfPfaffianForm φ X i) p) =
      Submodule.span ℝ ({odeVectorField φ p} : Set (TangentSpace 𝓘(ℝ, JetSpace m) p)) := by
  ext v
  simp only [Submodule.mem_iInf, mem_oneFormKer_iff]
  have hiff := hC.mem_spanDist_cinfPrefix_iff_forall_cinfPfaffianForm_eq_zero hp 0 v
  simp only [Fin.val_zero, Nat.zero_le, forall_const] at hiff
  rw [← hiff]
  change (v : JetSpace m) ∈ Submodule.span ℝ (Set.range fun r : Fin 1 ↦ cinfPrefix φ X 0 r p) ↔ _
  have hrange : (Set.range fun r : Fin 1 ↦ cinfPrefix φ X 0 r p) = {odeVectorField φ p} := by
    ext w; simp only [Set.mem_range, Set.mem_singleton_iff]
    refine ⟨?_, fun hw ↦ ⟨0, ?_⟩⟩
    · rintro ⟨r, rfl⟩; fin_cases r; exact congrFun (cinfPrefix_zero φ X 0) p
    · rw [hw]; exact congrFun (cinfPrefix_zero φ X 0) p
  rw [hrange]; rfl

attribute [nolint defsWithUnderscore] JetSpace coordVecField spanDist
  IsSmoothRankDistributionOn DiffForm coordOneForm funcZeroForm dFunc wedgeForm interiorForm
  pullbackFormWithin pullbackForm jetVolumeForm jetProlong IsODESolutionOn odeVectorField
  cinfPrefix cinfFullFrame iteratedInteriorList cinfContractFields cinfPfaffianForm
  cinfPfaffianMatrix oneFormToCLM oneFormKer

end Papers.arxiv_2507_07112
