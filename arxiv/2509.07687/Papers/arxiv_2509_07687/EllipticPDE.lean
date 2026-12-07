module

/- Source paper attribution (adapted work):
   Adapted from: Sebastian Schaffer and Lukas Exl, "Physics-informed low-rank neural
   operators with application to parametric elliptic PDEs", arXiv:2509.07687 (v1),
   https://arxiv.org/abs/2509.07687v1. Copyright (c) 2025 Sebastian Schaffer and Lukas Exl;
   "For the purpose of Open Access, the authors have applied a CC BY public copyright
   license to any Author Accepted Manuscript (AAM) version arising from this submission."
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Analysis.PDE.IncompressibleFluid
public import TauCeti.Analysis.PDE.DirichletProblem

import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.ClassicalSolution
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Parametric Elliptic PDE Operators, Sobolev Solution Operators, and Analytical Benchmarks

This module formalizes the elliptic PDE operators, Sobolev $H^1_0((-1/2, 1/2)^2)$ solution
operators, screening $L^2$-damping bounds, classical–weak uniqueness theorems, and analytical
eigenfunction and structured Darcy benchmarks from Section 4 of Sebastian Schaffer and Lukas Exl,
*Physics-informed low-rank neural operators with application to parametric elliptic PDEs*
(`arXiv:2509.07687v1`).

## Main declarations

* `Papers.arxiv_2509_07687.openUnitBox2D`, `Papers.arxiv_2509_07687.closedUnitBox2D`,
  `Papers.arxiv_2509_07687.boundaryUnitBox2D`: the open domain $(-1/2, 1/2)^2 \subseteq
  \mathbb{R}^2$, its compact unit-area closure $[-1/2, 1/2]^2$, and its boundary $\partial\Omega$.
* `Papers.arxiv_2509_07687.poissonOp`, `Papers.arxiv_2509_07687.screenedPoissonOp`,
  `Papers.arxiv_2509_07687.darcyOp`: classical Poisson ($-\Delta u$), screened Poisson
  ($-\Delta u + s u$), and Darcy ($-\nabla \cdot (c \nabla u)$) operators on $\mathbb{R}^d$.
* `Papers.arxiv_2509_07687.IsClassicalPoissonDirichlet`,
  `Papers.arxiv_2509_07687.IsClassicalScreenedPoissonDirichlet`,
  `Papers.arxiv_2509_07687.IsClassicalDarcyDirichlet`: classical homogeneous Dirichlet
  predicates on open Euclidean domains.
* `Papers.arxiv_2509_07687.poissonSolutionOp`,
  `Papers.arxiv_2509_07687.screenedPoissonSolutionOp`,
  `Papers.arxiv_2509_07687.darcySolutionOp`: Lax–Milgram $H^1_0(\Omega)$ solution operators,
  energy stability bounds, screening $L^2$-damping (`setIntegral_screenedPoissonSolutionOp_sq_le`),
  and structured Darcy benchmark solvability (`darcyStructuredSource`, `darcyAffineConductivity`).
* `Papers.arxiv_2509_07687.sinModalSource`, `Papers.arxiv_2509_07687.sinPoissonSol`,
  `Papers.arxiv_2509_07687.sinScreenedPoissonSol`: analytical sinusoidal eigenmodes, sharp
  even-$k$ boundary vanishing equivalence, odd-$k$ boundary non-vanishing witness, pointwise
  classical uniqueness on `closedUnitBox2D`, and a.e. agreement with `poissonSolutionOp`.

## Source correspondence

* Section 4 (`main_arxiv.tex`, line 286): `openUnitBox2D`, `closedUnitBox2D`, `boundaryUnitBox2D`,
  `closure_openUnitBox2D`, `frontier_closedUnitBox2D_eq`, `mem_boundaryUnitBox2D_iff`,
  `volume_openUnitBox2D`, `volume_closedUnitBox2D`, `volumeReal_closedUnitBox2D`.
* Subsection 4.2 (`main_arxiv.tex`, lines 333–384): `poissonOp`,
  `IsClassicalPoissonDirichlet`, `poissonSolutionOp`, `existsUnique_weakPoisson_openUnitBox2D`,
  `sinModalSource`, `sinPoissonSol`, `laplacian_sinModalSource`, `poissonOp_sinPoissonSol`,
  `forall_mem_boundaryUnitBox2D_sinPoissonSol_eq_zero_iff`,
  `isClassicalPoissonDirichlet_sinPoissonSol`, `isClassicalPoissonDirichlet_sinPoissonSol_of_mem`,
  `eqOn_closedUnitBox2D_of_isClassicalPoissonDirichlet`, `poissonSolutionOp_sinModalSource_ae_eq`.
* Subsection 4.3 (`main_arxiv.tex`, lines 393–414): `screenedPoissonOp`, `screenedPoissonOp_zero`,
  `IsClassicalScreenedPoissonDirichlet`, `screenedPoissonSolutionOp`,
  `existsUnique_weakScreenedPoisson_openUnitBox2D`, `screenedPoissonSolutionOp_zero`,
  `mul_setIntegral_screenedPoissonSolutionOp_sq_le`, `setIntegral_screenedPoissonSolutionOp_sq_le`,
  `sinScreenedPoissonSol`, `screenedPoissonOp_sinScreenedPoissonSol`,
  `isClassicalScreenedPoissonDirichlet_sinScreenedPoissonSol`,
  `eqOn_closedUnitBox2D_of_isClassicalScreenedPoissonDirichlet`,
  `screenedPoissonSolutionOp_sinModalSource_ae_eq`.
* Subsection 4.4 (`main_arxiv.tex`, lines 416–455): `darcyOp`, `darcyOp_const`, `darcyOp_one`,
  `darcyOp_eq_neg_inner_sub`, `IsClassicalDarcyDirichlet`, `isClassicalDarcyDirichlet_const_iff`,
  `uniformlyEllipticOn_darcyConductivity`, `darcySolutionOp`,
  `existsUnique_weakDarcy_openUnitBox2D`, `norm_darcySolutionOp_le`, `darcyStructuredCenter`,
  `darcyStructuredSource`, `darcyAffineConductivity`, `darcyAffineConductivity_mem_Icc`,
  `existsUnique_weakDarcy_structuredBenchmark`.

## Formalization notes

* Section 4 (`main_arxiv.tex`, line 286) writes $\Omega = [-0.5, 0.5]^2$ while posing interior PDEs
  on $\Omega$ and boundary conditions on $\partial\Omega$; we distinguish the open domain
  `openUnitBox2D` $= (-1/2, 1/2)^2$ from its closure `closedUnitBox2D` $= [-1/2, 1/2]^2$ and
  frontier `boundaryUnitBox2D`. Subsection 4.3 introduces screening with $s > 0$ (line 398) and
  evaluates $s \in [0, 30]$ including $s = 0$ (line 400); weak solvability holds for all $s \ge 0$,
  while the $(1 / s^2)$ $L^2$-damping bound requires $s > 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_07687

open InnerProductSpace Laplacian _root_.MeasureTheory Metric Set Filter TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace Topology

/-! ### Computational domain $\Omega = (-1/2, 1/2)^2$, closure $[-1/2, 1/2]^2$, and boundary -/

section Domain

/-- The open planar computational domain $(-1/2, 1/2)^2 \subseteq \mathbb{R}^2$. -/
def openUnitBox2D : Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := {x : EuclideanSpace ℝ (Fin 2) | ∀ j : Fin 2, x j ∈ Ioo (-1 / 2 : ℝ) (1 / 2)}
  is_open' := by
    have h_eq : {x : EuclideanSpace ℝ (Fin 2) | ∀ j : Fin 2, x j ∈ Ioo (-1 / 2 : ℝ) (1 / 2)} =
        ⋂ j : Fin 2, (fun x : EuclideanSpace ℝ (Fin 2) ↦ x j) ⁻¹' Ioo (-1 / 2 : ℝ) (1 / 2) := by
      ext x; simp
    rw [h_eq]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ j)
theorem coe_openUnitBox2D :
    (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2))) =
      {x | ∀ j : Fin 2, x j ∈ Ioo (-1 / 2 : ℝ) (1 / 2)}  := by rfl
@[simp, grind =] theorem mem_openUnitBox2D_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ openUnitBox2D ↔ ∀ j : Fin 2, x j ∈ Ioo (-1 / 2 : ℝ) (1 / 2)  := by exact Iff.rfl
/-- The closed planar computational box $[-1/2, 1/2]^2 \subseteq \mathbb{R}^2$. -/
def closedUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x : EuclideanSpace ℝ (Fin 2) | ∀ j : Fin 2, x j ∈ Icc (-1 / 2 : ℝ) (1 / 2)}
theorem closedUnitBox2D_def :
    closedUnitBox2D = {x | ∀ j : Fin 2, x j ∈ Icc (-1 / 2 : ℝ) (1 / 2)}  := by rfl
@[simp, grind =] theorem mem_closedUnitBox2D_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ closedUnitBox2D ↔ ∀ j : Fin 2, x j ∈ Icc (-1 / 2 : ℝ) (1 / 2)  := by exact Iff.rfl
/-- The closed computational box `closedUnitBox2D` is a closed subset of $\mathbb{R}^2$. -/
theorem isClosed_closedUnitBox2D : IsClosed closedUnitBox2D := by
  have h_eq : closedUnitBox2D =
      ⋂ j : Fin 2, (fun x : EuclideanSpace ℝ (Fin 2) ↦ x j) ⁻¹' Icc (-1 / 2 : ℝ) (1 / 2) := by
    ext x; simp [closedUnitBox2D]
  rw [h_eq]; exact isClosed_iInter fun j ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ j)
/-- Every point of `openUnitBox2D` belongs to `closedUnitBox2D`. -/
theorem openUnitBox2D_subset_closedUnitBox2D :
    (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2))) ⊆ closedUnitBox2D :=
  fun _ hx j ↦ Ioo_subset_Icc_self (hx j)
/-- The boundary $\partial\Omega$ of the computational domain `openUnitBox2D`. -/
def boundaryUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  frontier (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)))
theorem boundaryUnitBox2D_def :
    boundaryUnitBox2D = frontier (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)))  := by rfl
/-- The closure of the open box `(-1/2, 1/2)^2` equals the closed box `[-1/2, 1/2]^2`. -/
theorem closure_openUnitBox2D :
    closure (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2))) = closedUnitBox2D := by
  refine Subset.antisymm
    (closure_minimal openUnitBox2D_subset_closedUnitBox2D isClosed_closedUnitBox2D) fun x hx ↦ ?_
  rw [Metric.mem_closure_iff]; intro ε hε
  set t : ℝ := min (1 / 2) (ε / (2 * (‖x‖ + 1)))
  have ht_pos : 0 < t := by positivity
  have ht_lt_one : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨(1 - t) • x, fun j ↦ ?_, ?_⟩
  · simp only [PiLp.smul_apply, smul_eq_mul, mem_Ioo]
    constructor <;> nlinarith [(hx j).1, (hx j).2]
  · have h_sub : x - (1 - t) • x = t • x := by
      ext j; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [dist_eq_norm, h_sub, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hden_pos : 0 < 2 * (‖x‖ + 1) := by positivity
    calc
      t * ‖x‖ ≤ (ε / (2 * (‖x‖ + 1))) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg x)
      _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]; nlinarith [norm_nonneg x]
private theorem norm_unitBasisVec (j : Fin 2) :
    ‖(WithLp.toLp 2 (Pi.single j (1 : ℝ)) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 (Pi.single j (1 : ℝ)) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; fin_cases j <;> simp
  nlinarith [norm_nonneg (WithLp.toLp 2 (Pi.single j (1 : ℝ)) : EuclideanSpace ℝ (Fin 2))]
private theorem interior_closedUnitBox2D :
    interior closedUnitBox2D = (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine Subset.antisymm ?_
    (interior_maximal openUnitBox2D_subset_closedUnitBox2D openUnitBox2D.isOpen)
  intro x hx j
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let e : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Pi.single j (1 : ℝ))
  have hej : e j = 1 := by simp [e]
  have h_step : ∀ s : ℝ, |s| = 1 → x + (s * (r / 2)) • e ∈ closedUnitBox2D := fun s hs ↦ by
    refine hball ?_
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_unitBasisVec, mul_one,
      Real.norm_eq_abs, abs_mul, hs, one_mul, abs_of_pos (half_pos hr)]; linarith
  have h_up := (h_step 1 (by norm_num) j).2
  have h_lo := (h_step (-1) (by norm_num) j).1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hej, mul_one] at h_up h_lo
  exact ⟨by linarith, by linarith⟩
/-- The topological frontier of `closedUnitBox2D` coincides with `boundaryUnitBox2D`. -/
theorem frontier_closedUnitBox2D_eq : frontier closedUnitBox2D = boundaryUnitBox2D := by
  rw [boundaryUnitBox2D_def, frontier, frontier, closure_openUnitBox2D,
    isClosed_closedUnitBox2D.closure_eq, interior_closedUnitBox2D, openUnitBox2D.isOpen.interior_eq]
/-- Coordinate characterization of `boundaryUnitBox2D`: a point lies on $\partial\Omega$ if and
only if it lies in `[-1/2, 1/2]^2` and at least one coordinate has absolute value `1/2`. -/
@[simp, grind =] theorem mem_boundaryUnitBox2D_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ boundaryUnitBox2D ↔ x ∈ closedUnitBox2D ∧ (|x 0| = 1 / 2 ∨ |x 1| = 1 / 2) := by
  rw [boundaryUnitBox2D_def, frontier, closure_openUnitBox2D, openUnitBox2D.isOpen.interior_eq,
    Set.mem_sdiff]
  refine and_congr_right fun hx ↦ ?_
  rw [SetLike.mem_coe, mem_openUnitBox2D_iff, Fin.forall_fin_two]
  have h_coord : ∀ j : Fin 2, ¬ (x j ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) ↔ |x j| = 1 / 2 := fun j ↦ by
    rw [mem_Ioo, abs_eq (by positivity : (0 : ℝ) ≤ 1 / 2)]
    refine ⟨fun hnot ↦ ?_, fun h ↦ by rcases h with hpos | hneg <;> rintro ⟨hl, hr⟩ <;> linarith⟩
    rcases le_or_gt (x j) (-1 / 2) with hle | hgt
    · right; linarith [(hx j).1]
    · left; linarith [(hx j).2, not_lt.mp fun hlt ↦ hnot ⟨hgt, hlt⟩]
  rw [not_and_or, h_coord 0, h_coord 1]
private theorem closedUnitBox2D_subset_ball :
    closedUnitBox2D ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  intro x hx; rw [mem_ball_zero_iff]
  have hsq : ‖x‖ ^ 2 < 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [(hx 0).1, (hx 0).2, (hx 1).1, (hx 1).2]
  nlinarith [norm_nonneg x]
/-- The open domain `openUnitBox2D` is contained in the open unit Euclidean ball $B(0, 1)$. -/
theorem openUnitBox2D_subset_ball :
    (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  openUnitBox2D_subset_closedUnitBox2D.trans closedUnitBox2D_subset_ball
/-- The open computational domain `openUnitBox2D` is bounded. -/
theorem isBounded_openUnitBox2D :
    Bornology.IsBounded (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2))) :=
  isBounded_ball.subset openUnitBox2D_subset_ball
/-- The closed computational box `closedUnitBox2D` is compact. -/
theorem isCompact_closedUnitBox2D : IsCompact closedUnitBox2D :=
  Metric.isCompact_of_isClosed_isBounded isClosed_closedUnitBox2D
    (isBounded_ball.subset closedUnitBox2D_subset_ball)
/-- Exact two-dimensional Lebesgue measure of `openUnitBox2D`: $|\Omega| = 1$. -/
theorem volume_openUnitBox2D : volume (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2))) = 1 := by
  have hpre : (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2))) =
      WithLp.ofLp ⁻¹' Set.pi univ (fun _ : Fin 2 ↦ Ioo (-1 / 2 : ℝ) (1 / 2)) := by
    ext x; simp [openUnitBox2D]
  have hmeas : MeasurableSet (Set.pi univ fun _ : Fin 2 ↦ Ioo (-1 / 2 : ℝ) (1 / 2)) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hmeas.nullMeasurableSet,
    volume_pi_pi]; simp [Real.volume_Ioo]; norm_num
/-- Exact two-dimensional Lebesgue measure of `closedUnitBox2D`: $|\overline{\Omega}| = 1$. -/
theorem volume_closedUnitBox2D : volume closedUnitBox2D = 1 := by
  have hpre : closedUnitBox2D =
      WithLp.ofLp ⁻¹' Set.pi univ (fun _ : Fin 2 ↦ Icc (-1 / 2 : ℝ) (1 / 2)) := by
    ext x; simp only [closedUnitBox2D, mem_ofPred_eq, mem_preimage, mem_univ_pi]
  have hmeas : MeasurableSet (Set.pi univ fun _ : Fin 2 ↦ Icc (-1 / 2 : ℝ) (1 / 2)) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hmeas.nullMeasurableSet,
    volume_pi_pi]; simp [Real.volume_Icc]; norm_num
/-- Real-valued Lebesgue measure of `closedUnitBox2D`. -/
theorem volumeReal_closedUnitBox2D : volume.real closedUnitBox2D = 1 := by
  simp [Measure.real, volume_closedUnitBox2D]
end Domain

/-! ### Classical elliptic differential operators and Dirichlet predicates -/

section Operators
/-- Classical Poisson differential operator $u \mapsto -\Delta u$ on $\mathbb{R}^d$. -/
def poissonOp {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -Δ u x
theorem poissonOp_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    poissonOp u = fun x ↦ -Δ u x := by rfl
@[simp, grind =] theorem poissonOp_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : poissonOp u x = -Δ u x  := by rfl
/-- Classical screened Poisson operator $u \mapsto -\Delta u + s u$ on $\mathbb{R}^d$. -/
def screenedPoissonOp {d : ℕ} (s : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := -Δ u x + s * u x
theorem screenedPoissonOp_def {d : ℕ} (s : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    screenedPoissonOp s u = fun x ↦ -Δ u x + s * u x  := by rfl
@[simp, grind =] theorem screenedPoissonOp_apply {d : ℕ} (s : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : screenedPoissonOp s u x = -Δ u x + s * u x  := by rfl
/-- Divergence-form Darcy operator $u \mapsto -\nabla \cdot (c \nabla u)$ on $\mathbb{R}^d$. -/
def darcyOp {d : ℕ} (c u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -TauCeti.PDE.pointwiseDiv (fun y ↦ c y • ∇ u y) x
theorem darcyOp_def {d : ℕ} (c u : EuclideanSpace ℝ (Fin d) → ℝ) :
    darcyOp c u = fun x ↦ -TauCeti.PDE.pointwiseDiv (fun y ↦ c y • ∇ u y) x  := by rfl
@[simp, grind =] theorem darcyOp_apply {d : ℕ} (c u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    darcyOp c u x = -TauCeti.PDE.pointwiseDiv (fun y ↦ c y • ∇ u y) x  := by rfl
/-- At zero screening parameter $s = 0$, `screenedPoissonOp` reduces identically to `poissonOp`. -/
@[simp] theorem screenedPoissonOp_zero {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    screenedPoissonOp 0 u = poissonOp u := by ext x; simp
/-- Pointwise divergence of the Euclidean gradient equals the Laplacian $\Delta u(x)$. -/
theorem pointwiseDiv_gradient {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : TauCeti.PDE.pointwiseDiv (∇ u) x = Δ u x := by
  have hgrad : ∇ u = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ∘ fderiv ℝ u :=
    rfl
  rw [TauCeti.PDE.pointwiseDiv_apply, hgrad,
    ← LinearIsometryEquiv.coe_toContinuousLinearEquiv
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm,
    ContinuousLinearEquiv.comp_fderiv,
    LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))),
    TauCeti.laplacian_eq_traceL, TauCeti.traceL_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
  change ⟪_, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm _⟫_ℝ = _
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
/-- For a constant conductivity $c \equiv c_0$, `darcyOp` equals $-c_0 \Delta u$. -/
theorem darcyOp_const {d : ℕ} (c₀ : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : darcyOp (fun _ ↦ c₀) u x = -c₀ * Δ u x := by
  have hsmul : (fun y : EuclideanSpace ℝ (Fin d) ↦ c₀ • ∇ u y) = c₀ • ∇ u := rfl
  rw [darcyOp_apply, TauCeti.PDE.pointwiseDiv_apply, hsmul, fderiv_const_smul_field,
    Pi.smul_apply, ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul,
    ← TauCeti.PDE.pointwiseDiv_apply, pointwiseDiv_gradient]; ring
/-- Unit constant conductivity $c \equiv 1$ recovers the classical Poisson operator `poissonOp`. -/
@[simp] theorem darcyOp_one {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    darcyOp (fun _ ↦ 1) u = poissonOp u := by
  ext x; rw [darcyOp_const, neg_one_mul, poissonOp_apply]
/-- **Leibniz divergence expansion for `darcyOp`.** When $c$ and $\nabla u$ are Fréchet
differentiable at $x$, $-\nabla \cdot (c \nabla u)(x) = -\langle \nabla c(x), \nabla u(x) \rangle
- c(x) \Delta u(x)$. -/
theorem darcyOp_eq_neg_inner_sub {d : ℕ} {c u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hc : DifferentiableAt ℝ c x)
    (hu : DifferentiableAt ℝ (∇ u) x) : darcyOp c u x = -⟪∇ c x, ∇ u x⟫_ℝ - c x * Δ u x := by
  have hsr : (((fderiv ℝ c x).smulRight (∇ u x) :
          EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      (fderiv ℝ c x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ).smulRight (∇ u x) := by ext w; rfl
  rw [darcyOp_apply, TauCeti.PDE.pointwiseDiv_apply, fderiv_fun_smul hc hu,
    ContinuousLinearMap.toLinearMap_add, map_add, ContinuousLinearMap.toLinearMap_smul, map_smul,
    smul_eq_mul, hsr, LinearMap.trace_smulRight, ContinuousLinearMap.coe_coe,
    ← inner_gradient_left, ← TauCeti.PDE.pointwiseDiv_apply, pointwiseDiv_gradient]; ring
/-- **Leibniz divergence expansion for $C^2$ potentials.** -/
theorem darcyOp_eq_neg_inner_sub_of_contDiffAt {d : ℕ} {c u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hc : DifferentiableAt ℝ c x) (hu : ContDiffAt ℝ 2 u x) :
    darcyOp c u x = -⟪∇ c x, ∇ u x⟫_ℝ - c x * Δ u x :=
  darcyOp_eq_neg_inner_sub hc ((hu.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero)
/-- Classical solution predicate for the homogeneous Dirichlet Poisson problem. -/
def IsClassicalPoissonDirichlet {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (f u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiffOn ℝ 2 u Ω ∧ ContinuousOn u (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
    (∀ x ∈ Ω, poissonOp u x = f x) ∧ ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), u x = 0
@[simp, grind =] theorem isClassicalPoissonDirichlet_iff {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {f u : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsClassicalPoissonDirichlet Ω f u ↔
      ContDiffOn ℝ 2 u Ω ∧ ContinuousOn u (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
        (∀ x ∈ Ω, poissonOp u x = f x) ∧
        ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), u x = 0  := by exact Iff.rfl
/-- Classical solution predicate for the homogeneous Dirichlet screened Poisson problem. -/
def IsClassicalScreenedPoissonDirichlet {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (s : ℝ) (f u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiffOn ℝ 2 u Ω ∧ ContinuousOn u (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
    (∀ x ∈ Ω, screenedPoissonOp s u x = f x) ∧
    ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), u x = 0
@[simp, grind =] theorem isClassicalScreenedPoissonDirichlet_iff {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {s : ℝ} {f u : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsClassicalScreenedPoissonDirichlet Ω s f u ↔
      ContDiffOn ℝ 2 u Ω ∧ ContinuousOn u (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
        (∀ x ∈ Ω, screenedPoissonOp s u x = f x) ∧
        ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), u x = 0  := by exact Iff.rfl
/-- At $s = 0$, screened Poisson classical solutions coincide with Poisson classical solutions. -/
theorem isClassicalScreenedPoissonDirichlet_zero_iff {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {f u : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsClassicalScreenedPoissonDirichlet Ω 0 f u ↔ IsClassicalPoissonDirichlet Ω f u := by
  simp [isClassicalScreenedPoissonDirichlet_iff, isClassicalPoissonDirichlet_iff]
/-- Classical solution predicate for the homogeneous Dirichlet Darcy problem. -/
def IsClassicalDarcyDirichlet {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (c f u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  DifferentiableOn ℝ c Ω ∧ ContDiffOn ℝ 2 u Ω ∧
    ContinuousOn u (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
    (∀ x ∈ Ω, darcyOp c u x = f x) ∧ ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), u x = 0
@[simp, grind =] theorem isClassicalDarcyDirichlet_iff {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {c f u : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsClassicalDarcyDirichlet Ω c f u ↔
      DifferentiableOn ℝ c Ω ∧ ContDiffOn ℝ 2 u Ω ∧
        ContinuousOn u (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
        (∀ x ∈ Ω, darcyOp c u x = f x) ∧
        ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), u x = 0  := by exact Iff.rfl
/-- Unit conductivity $c \equiv 1$ identifies Darcy and Poisson classical Dirichlet solutions. -/
theorem isClassicalDarcyDirichlet_one_iff {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {f u : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsClassicalDarcyDirichlet Ω (fun _ ↦ 1) f u ↔ IsClassicalPoissonDirichlet Ω f u := by
  rw [isClassicalDarcyDirichlet_iff, isClassicalPoissonDirichlet_iff, darcyOp_one]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨differentiableOn_const 1, h⟩⟩
/-- Constant positive conductivity $c \equiv c_0 > 0$ reduces classical Darcy solutions to
classical Poisson solutions with rescaled source $c_0^{-1} f$. -/
theorem isClassicalDarcyDirichlet_const_iff {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {c₀ : ℝ} (hc₀ : 0 < c₀) {f u : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsClassicalDarcyDirichlet Ω (fun _ ↦ c₀) f u ↔
      IsClassicalPoissonDirichlet Ω (fun x ↦ c₀⁻¹ * f x) u := by
  rw [isClassicalDarcyDirichlet_iff, isClassicalPoissonDirichlet_iff]
  refine ⟨fun ⟨_, hcd, hcont, hpde, hbdry⟩ ↦ ⟨hcd, hcont, fun x hx ↦ ?_, hbdry⟩,
    fun ⟨hcd, hcont, hpde, hbdry⟩ ↦ ⟨differentiableOn_const c₀, hcd, hcont, fun x hx ↦ ?_, hbdry⟩⟩
  · have h := hpde x hx; rw [darcyOp_const] at h
    rw [poissonOp_apply]; field_simp [hc₀.ne']; linarith
  · have h := hpde x hx; rw [poissonOp_apply] at h
    rw [darcyOp_const]; field_simp [hc₀.ne'] at h; linarith
end Operators

/-! ### Genuine Sobolev $H^1_0(\Omega)$ solution operators and screening $L^2$-damping -/

section SobolevOperators

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace
/-- Essential boundedness of the $-\Delta + s$ energy integrand on `openUnitBox2D` ($s \ge 0$). -/
theorem memLp_screenedPoisson_openUnitBox2D {s : ℝ} (hs : 0 ≤ s) :
    MemLp (fun x ↦ TauCeti.PDE.energyIntegrand
      ((fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) x)
      ((0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x)
      ((fun _ : EuclideanSpace ℝ (Fin 2) ↦ s) x)) ⊤
      (volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have h1 := TauCeti.PDE.uniformlyEllipticOn_const_one_one
    (n := Fin 2) (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)))
  exact TauCeti.PDE.memLp_energyIntegrand_of_bounds (mu := volume) (b := 0) (c := fun _ ↦ s)
    (beta := 0) (gamma := s) h1.upper_nonneg aestronglyMeasurable_const aestronglyMeasurable_const
    aestronglyMeasurable_const (fun _x hx eta xi ↦ h1.upper_bound hx eta xi) (fun _ _ ↦ by simp)
    (fun _ _ ↦ by simp [Real.norm_eq_abs, abs_of_nonneg hs])
/-- Coercivity of the energy form of $-\Delta + s$ on $H^1_0((-1/2, 1/2)^2)$ for $s \ge 0$. -/
theorem isCoercive_screenedPoisson_openUnitBox2D {s : ℝ} (hs : 0 ≤ s) :
    IsCoercive (TauCeti.PDE.energyFormH1L0 (memLp_screenedPoisson_openUnitBox2D hs)) := by
  have h1 := TauCeti.PDE.uniformlyEllipticOn_const_one_one
    (n := Fin 2) (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)))
  exact h1.isCoercive_energyFormH1L0_of_subset_ball (n := 1) aestronglyMeasurable_const
    aestronglyMeasurable_const aestronglyMeasurable_const (beta := 0) (fun _ _ ↦ by simp)
    (gamma := s) (fun _ _ ↦ by simp [Real.norm_eq_abs, abs_of_nonneg hs]) (fun _ _ ↦ hs)
    openUnitBox2D_subset_ball (by simp) (memLp_screenedPoisson_openUnitBox2D hs)
/-- **Poisson solution operator on $\Omega = (-1/2, 1/2)^2$.** -/
def poissonSolutionOp
    (f : Lp ℝ 2 (volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2))))) :
    TauCeti.W1p0 volume openUnitBox2D 2 :=
  TauCeti.PDE.weakSolutionDirichlet (memLp_screenedPoisson_openUnitBox2D le_rfl)
    (isCoercive_screenedPoisson_openUnitBox2D le_rfl) f
/-- `poissonSolutionOp f` solves the homogeneous Dirichlet Poisson problem weakly. -/
theorem isWeakSolutionDirichlet_poissonSolutionOp
    (f : Lp ℝ 2 (volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2))))) :
    TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f (poissonSolutionOp f) :=
  TauCeti.PDE.isWeakSolutionDirichlet_weakSolutionDirichlet
    (memLp_screenedPoisson_openUnitBox2D le_rfl) (isCoercive_screenedPoisson_openUnitBox2D le_rfl) f
/-- Every weak solution in $H^1_0(\Omega)$ of $-\Delta u = f$ equals `poissonSolutionOp f`. -/
theorem eq_poissonSolutionOp
    {f : Lp ℝ 2 (volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2))))}
    {u : TauCeti.W1p0 volume openUnitBox2D 2}
    (hu : TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u) : u = poissonSolutionOp f :=
  TauCeti.PDE.eq_weakSolutionDirichlet (memLp_screenedPoisson_openUnitBox2D le_rfl)
    (isCoercive_screenedPoisson_openUnitBox2D le_rfl) hu
/-- **Existence and uniqueness of weak Poisson solutions on `openUnitBox2D`.** -/
theorem existsUnique_weakPoisson_openUnitBox2D
    (f : Lp ℝ 2 (volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2))))) :
    ∃! u : TauCeti.W1p0 volume openUnitBox2D 2,
      TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u :=
  ⟨poissonSolutionOp f, isWeakSolutionDirichlet_poissonSolutionOp f,
    fun _ hu ↦ eq_poissonSolutionOp hu⟩
/-- **Screened Poisson solution operator family on $\Omega = (-1/2, 1/2)^2$ ($s \ge 0$).** -/
def screenedPoissonSolutionOp (s : ℝ) (hs : 0 ≤ s)
    (f : Lp ℝ 2 (volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2))))) :
    TauCeti.W1p0 volume openUnitBox2D 2 :=
  TauCeti.PDE.weakSolutionDirichlet (memLp_screenedPoisson_openUnitBox2D hs)
    (isCoercive_screenedPoisson_openUnitBox2D hs) f
/-- `screenedPoissonSolutionOp s hs f` solves $-\Delta u + s u = f$ weakly in $H^1_0(\Omega)$. -/
theorem isWeakSolutionDirichlet_screenedPoissonSolutionOp (s : ℝ) (hs : 0 ≤ s)
    (f : Lp ℝ 2 (volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2))))) :
    TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 (fun _ ↦ s) f
      (screenedPoissonSolutionOp s hs f) :=
  TauCeti.PDE.isWeakSolutionDirichlet_weakSolutionDirichlet
    (memLp_screenedPoisson_openUnitBox2D hs) (isCoercive_screenedPoisson_openUnitBox2D hs) f
/-- **Existence and uniqueness of weak screened Poisson solutions on `openUnitBox2D`.** -/
theorem existsUnique_weakScreenedPoisson_openUnitBox2D {s : ℝ} (hs : 0 ≤ s)
    (f : Lp ℝ 2 (volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2))))) :
    ∃! u : TauCeti.W1p0 volume openUnitBox2D 2,
      TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 (fun _ ↦ s) f u :=
  ⟨screenedPoissonSolutionOp s hs f, isWeakSolutionDirichlet_screenedPoissonSolutionOp s hs f,
    fun _ hu ↦ TauCeti.PDE.eq_weakSolutionDirichlet (memLp_screenedPoisson_openUnitBox2D hs)
      (isCoercive_screenedPoisson_openUnitBox2D hs) hu⟩
/-- At $s = 0$, `screenedPoissonSolutionOp` coincides with `poissonSolutionOp`. -/
theorem screenedPoissonSolutionOp_zero
    (f : Lp ℝ 2 (volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2))))) :
    screenedPoissonSolutionOp 0 le_rfl f = poissonSolutionOp f :=
  eq_poissonSolutionOp (isWeakSolutionDirichlet_screenedPoissonSolutionOp 0 le_rfl f)
/-- **Screening energy-damping inequality.** For $s > 0$, the weak solution
$u = \mathrm{screenedPoissonSolutionOp}\,s\,hs.le\,f$ satisfies
$s \int_\Omega u(x)^2 \, dx \le \int_\Omega f(x) u(x) \, dx$. -/
theorem mul_setIntegral_screenedPoissonSolutionOp_sq_le {s : ℝ} (hs : 0 < s)
    (f : Lp ℝ 2 (volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2))))) :
    s * ∫ x in (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2))),
        (TauCeti.W1p.value
          (screenedPoissonSolutionOp s hs.le f : TauCeti.W1p volume openUnitBox2D 2) x) ^ 2 ≤
      ∫ x in (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2))),
        f x * TauCeti.W1p.value
          (screenedPoissonSolutionOp s hs.le f : TauCeti.W1p volume openUnitBox2D 2) x := by
  let u := screenedPoissonSolutionOp s hs.le f
  let U : TauCeti.W1p volume openUnitBox2D 2 := u
  have hweak := (TauCeti.PDE.isWeakSolutionDirichlet_iff f u).mp
    (isWeakSolutionDirichlet_screenedPoissonSolutionOp s hs.le f) u
  have hsplit := TauCeti.PDE.energyFormH1_mass_sub_const
    (memLp_screenedPoisson_openUnitBox2D hs.le) s U U
  have hzero : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ s - s) = 0 := by ext x; simp
  rw [hzero, TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, ← TauCeti.W1p.integral_value_sq_eq_norm_value_sq U] at hsplit
  linarith [sq_nonneg ‖TauCeti.W1p.gradient U‖]
/-- **Explicit $L^2$-damping bound for `screenedPoissonSolutionOp`.** For $s > 0$,
$\int_\Omega u(x)^2 \, dx \le \frac{1}{s^2} \int_\Omega f(x)^2 \, dx$. -/
theorem setIntegral_screenedPoissonSolutionOp_sq_le {s : ℝ} (hs : 0 < s)
    (f : Lp ℝ 2 (volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2))))) :
    ∫ x in (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2))),
        (TauCeti.W1p.value
          (screenedPoissonSolutionOp s hs.le f : TauCeti.W1p volume openUnitBox2D 2) x) ^ 2 ≤
      (1 / s ^ 2) * ∫ x in (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2))), (f x) ^ 2 := by
  let u := screenedPoissonSolutionOp s hs.le f
  let V := TauCeti.W1p.value (u : TauCeti.W1p volume openUnitBox2D 2)
  have h_energy : s * ∫ x in (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2))), (V x) ^ 2 ≤
      ∫ x in (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2))), f x * V x :=
    mul_setIntegral_screenedPoissonSolutionOp_sq_le hs f
  have hV_sq : ∫ x in (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2))), (V x) ^ 2 = ‖V‖ ^ 2 :=
    TauCeti.W1p.integral_value_sq_eq_norm_value_sq (u : TauCeti.W1p volume openUnitBox2D 2)
  have hf_sq : ∫ x in (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2))), (f x) ^ 2 = ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [sq])
  have h_cs : ∫ x in (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2))), f x * V x ≤ ‖f‖ * ‖V‖ := by
    rw [← TauCeti.PDE.dirichletForcing_apply_eq_setIntegral f u, TauCeti.PDE.dirichletForcing_apply]
    exact real_inner_le_norm f V
  rw [hV_sq] at h_energy ⊢; rw [hf_sq]
  have h_mul : s * ‖V‖ ^ 2 ≤ ‖f‖ * ‖V‖ := h_energy.trans h_cs
  rcases eq_or_lt_of_le (norm_nonneg V) with hV0 | hVpos
  · rw [← hV0, zero_pow two_ne_zero]; positivity
  · have h_lin : ‖V‖ ≤ (1 / s) * ‖f‖ := by
      rw [one_div_mul_eq_div, le_div_iff₀ hs, mul_comm]; nlinarith
    calc
      ‖V‖ ^ 2 = ‖V‖ * ‖V‖ := sq ‖V‖
      _ ≤ ((1 / s) * ‖f‖) * ((1 / s) * ‖f‖) := mul_self_le_mul_self (norm_nonneg V) h_lin
      _ = (1 / s ^ 2) * ‖f‖ ^ 2 := by ring

section Darcy

variable {c : EuclideanSpace ℝ (Fin 2) → ℝ} {c_min c_max : ℝ}
/-- **Uniform ellipticity of isotropic Darcy conductivity on `openUnitBox2D`.** -/
theorem uniformlyEllipticOn_darcyConductivity (hc_min : 0 < c_min) (hc_le : c_min ≤ c_max)
    (hc_bound : ∀ x ∈ openUnitBox2D, c x ∈ Icc c_min c_max) :
    TauCeti.PDE.UniformlyEllipticOn (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ c x • (1 : Matrix (Fin 2) (Fin 2) ℝ)) c_min c_max :=
  TauCeti.PDE.uniformlyEllipticOn_smul_one
    (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2))) c hc_min hc_le fun {_} hx ↦ hc_bound _ hx
/-- Essential boundedness of the Darcy energy integrand on `openUnitBox2D`. -/
theorem memLp_darcy_openUnitBox2D (hc_meas : AEStronglyMeasurable c
      (volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)))))
    (hc_min : 0 < c_min) (hc_le : c_min ≤ c_max)
    (hc_bound : ∀ x ∈ openUnitBox2D, c x ∈ Icc c_min c_max) :
    MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (c x • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      ((0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x)
      ((0 : EuclideanSpace ℝ (Fin 2) → ℝ) x)) ⊤
      (volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hell := uniformlyEllipticOn_darcyConductivity hc_min hc_le hc_bound
  exact TauCeti.PDE.memLp_energyIntegrand_of_bounds (mu := volume) (b := 0) (c := 0) (beta := 0)
    (gamma := 0) hell.upper_nonneg (hc_meas.smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ))
    aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _x hx eta xi ↦ hell.upper_bound hx eta xi) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
/-- Coercivity of the Darcy energy form on $H^1_0((-1/2, 1/2)^2)$. -/
theorem isCoercive_darcy_openUnitBox2D (hc_meas : AEStronglyMeasurable c
      (volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)))))
    (hc_min : 0 < c_min) (hc_le : c_min ≤ c_max)
    (hc_bound : ∀ x ∈ openUnitBox2D, c x ∈ Icc c_min c_max) :
    IsCoercive (TauCeti.PDE.energyFormH1L0
      (memLp_darcy_openUnitBox2D hc_meas hc_min hc_le hc_bound)) := by
  have hell := uniformlyEllipticOn_darcyConductivity hc_min hc_le hc_bound
  exact hell.isCoercive_energyFormH1L0_of_subset_ball (n := 1)
    (hc_meas.smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)) aestronglyMeasurable_const
    aestronglyMeasurable_const (beta := 0) (fun _ _ ↦ by simp) (gamma := 0) (fun _ _ ↦ by simp)
    (fun _ _ ↦ le_rfl) openUnitBox2D_subset_ball (by simpa using hc_min)
    (memLp_darcy_openUnitBox2D hc_meas hc_min hc_le hc_bound)
/-- **Parametric Darcy flow solution operator on $\Omega = (-1/2, 1/2)^2$.** -/
def darcySolutionOp (hc_meas : AEStronglyMeasurable c
      (volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)))))
    (hc_min : 0 < c_min) (hc_le : c_min ≤ c_max)
    (hc_bound : ∀ x ∈ openUnitBox2D, c x ∈ Icc c_min c_max)
    (f : Lp ℝ 2 (volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2))))) :
    TauCeti.W1p0 volume openUnitBox2D 2 :=
  TauCeti.PDE.weakSolutionDirichlet (memLp_darcy_openUnitBox2D hc_meas hc_min hc_le hc_bound)
    (isCoercive_darcy_openUnitBox2D hc_meas hc_min hc_le hc_bound) f
/-- `darcySolutionOp` produces a weak solution of the homogeneous Dirichlet Darcy problem. -/
theorem isWeakSolutionDirichlet_darcySolutionOp (hc_meas : AEStronglyMeasurable c
      (volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)))))
    (hc_min : 0 < c_min) (hc_le : c_min ≤ c_max)
    (hc_bound : ∀ x ∈ openUnitBox2D, c x ∈ Icc c_min c_max)
    (f : Lp ℝ 2 (volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2))))) :
    TauCeti.PDE.IsWeakSolutionDirichlet (fun x ↦ c x • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 f
      (darcySolutionOp hc_meas hc_min hc_le hc_bound f) :=
  TauCeti.PDE.isWeakSolutionDirichlet_weakSolutionDirichlet
    (memLp_darcy_openUnitBox2D hc_meas hc_min hc_le hc_bound)
    (isCoercive_darcy_openUnitBox2D hc_meas hc_min hc_le hc_bound) f
/-- **Existence and uniqueness of weak Darcy solutions on `openUnitBox2D`.** -/
theorem existsUnique_weakDarcy_openUnitBox2D (hc_meas : AEStronglyMeasurable c
      (volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)))))
    (hc_min : 0 < c_min) (hc_le : c_min ≤ c_max)
    (hc_bound : ∀ x ∈ openUnitBox2D, c x ∈ Icc c_min c_max)
    (f : Lp ℝ 2 (volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2))))) :
    ∃! u : TauCeti.W1p0 volume openUnitBox2D 2,
      TauCeti.PDE.IsWeakSolutionDirichlet
        (fun x ↦ c x • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 f u :=
  ⟨darcySolutionOp hc_meas hc_min hc_le hc_bound f,
    isWeakSolutionDirichlet_darcySolutionOp hc_meas hc_min hc_le hc_bound f,
    fun _ hu ↦ TauCeti.PDE.eq_weakSolutionDirichlet
      (memLp_darcy_openUnitBox2D hc_meas hc_min hc_le hc_bound)
      (isCoercive_darcy_openUnitBox2D hc_meas hc_min hc_le hc_bound) hu⟩
/-- **Explicit $H^1_0(\Omega)$ energy stability bound for parametric Darcy flow:**
$\|u\|_{H^1(\Omega)} \le \frac{2}{c_{\min}} \|f\|_{L^2(\Omega)}$. -/
theorem norm_darcySolutionOp_le (hc_meas : AEStronglyMeasurable c
      (volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)))))
    (hc_min : 0 < c_min) (hc_le : c_min ≤ c_max)
    (hc_bound : ∀ x ∈ openUnitBox2D, c x ∈ Icc c_min c_max)
    (f : Lp ℝ 2 (volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2))))) :
    ‖darcySolutionOp hc_meas hc_min hc_le hc_bound f‖ ≤ 2 * ‖f‖ / c_min := by
  have hell := uniformlyEllipticOn_darcyConductivity hc_min hc_le hc_bound
  have hslab : ∀ x ∈ (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2))),
      x 0 ∈ Icc (-1 / 2 : ℝ) (1 / 2) := fun x hx ↦ Ioo_subset_Icc_self (hx 0)
  have hlower : ∀ w : TauCeti.W1p0 volume openUnitBox2D 2, (c_min / 2) * ‖w‖ ^ 2 ≤
      TauCeti.PDE.energyFormH1 (fun x ↦ c x • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
        (w : TauCeti.W1p volume openUnitBox2D 2) (w : TauCeti.W1p volume openUnitBox2D 2) := by
    intro w
    have hpoinc := TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_slab (n := 1) hslab w.2
    have hdiv := hell.div_mul_norm_sq_le_energyFormH1_self_of_zero_drift (b := 0) (c := 0)
      (gamma := 0) (hc_meas.smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ))
      aestronglyMeasurable_const (fun _ _ ↦ rfl) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) hpoinc
    have hcoef : c_min / ((1 / 2 - (-1 / 2) : ℝ) ^ 2 + 1) = c_min / 2 := by ring
    rwa [Submodule.norm_coe w, hcoef] at hdiv
  have hbound := TauCeti.PDE.norm_le_of_isWeakSolutionDirichlet (half_pos hc_min) hlower
    (isWeakSolutionDirichlet_darcySolutionOp hc_meas hc_min hc_le hc_bound f)
  have h_eq : ‖f‖ / (c_min / 2) = 2 * ‖f‖ / c_min := by ring
  rwa [h_eq] at hbound
end Darcy
/-- Explicit $H^1_0(\Omega)$ stability bound $\|u\|_{H^1(\Omega)} \le 2 \|f\|_{L^2(\Omega)}$ for
`poissonSolutionOp`. -/
theorem norm_poissonSolutionOp_le
    (f : Lp ℝ 2 (volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2))))) :
    ‖poissonSolutionOp f‖ ≤ 2 * ‖f‖ := by
  have h1 : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      fun _ ↦ 1 := funext fun _ ↦ one_smul _ _
  have hsol := isWeakSolutionDirichlet_darcySolutionOp (c := fun _ ↦ 1) (c_min := 1) (c_max := 1)
    aestronglyMeasurable_const one_pos le_rfl (fun _ _ ↦ left_mem_Icc.mpr le_rfl) f
  rw [h1] at hsol
  have hbd := norm_darcySolutionOp_le (c := fun _ ↦ 1) (c_min := 1) (c_max := 1)
    aestronglyMeasurable_const one_pos le_rfl (fun _ _ ↦ left_mem_Icc.mpr le_rfl) f
  rw [← eq_poissonSolutionOp hsol]; linarith
/-- Center point $(0.7, 0)^T \in \mathbb{R}^2$ of the structured Darcy Gaussian source. -/
def darcyStructuredCenter : EuclideanSpace ℝ (Fin 2) := !₂[(7 / 10 : ℝ), 0]
theorem darcyStructuredCenter_def : darcyStructuredCenter = !₂[(7 / 10 : ℝ), 0]  := by rfl
/-- Structured Darcy Gaussian source $f(x) = \exp(-2 \|x - (0.7, 0)^T\|^2)$ on $\mathbb{R}^2$. -/
def darcyStructuredSource (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-2 * ‖x - darcyStructuredCenter‖ ^ 2)
theorem darcyStructuredSource_def :
    darcyStructuredSource = fun x ↦ Real.exp (-2 * ‖x - darcyStructuredCenter‖ ^ 2)  := by rfl
@[simp, grind =] theorem darcyStructuredSource_apply (x : EuclideanSpace ℝ (Fin 2)) :
    darcyStructuredSource x = Real.exp (-2 * ‖x - darcyStructuredCenter‖ ^ 2)  := by rfl
/-- Structured affine Darcy conductivity $c(x) = 0.6 x_0 + 0.6$ on $\mathbb{R}^2$. -/
def darcyAffineConductivity (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (3 / 5 : ℝ) * x 0 + (3 / 5 : ℝ)
theorem darcyAffineConductivity_def :
    darcyAffineConductivity = fun x ↦ (3 / 5 : ℝ) * x 0 + (3 / 5 : ℝ)  := by rfl
@[simp, grind =] theorem darcyAffineConductivity_apply (x : EuclideanSpace ℝ (Fin 2)) :
    darcyAffineConductivity x = (3 / 5 : ℝ) * x 0 + (3 / 5 : ℝ)  := by rfl
/-- The structured Gaussian source `darcyStructuredSource` is $C^\infty$ on $\mathbb{R}^2$. -/
theorem contDiff_darcyStructuredSource : ContDiff ℝ ⊤ darcyStructuredSource :=
  Real.contDiff_exp.comp (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ))
/-- The structured affine conductivity `darcyAffineConductivity` is $C^\infty$ on $\mathbb{R}^2$. -/
theorem contDiff_darcyAffineConductivity : ContDiff ℝ ⊤ darcyAffineConductivity :=
  (contDiff_const.mul (ContinuousLinearMap.contDiff
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))).add contDiff_const
/-- The structured Gaussian source `darcyStructuredSource` is strictly positive everywhere. -/
theorem darcyStructuredSource_pos (x : EuclideanSpace ℝ (Fin 2)) : 0 < darcyStructuredSource x :=
  Real.exp_pos _
/-- On `closedUnitBox2D`, `darcyAffineConductivity` takes values in $[3/10, 9/10]$. -/
theorem darcyAffineConductivity_mem_Icc {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ closedUnitBox2D) : darcyAffineConductivity x ∈ Icc (3 / 10 : ℝ) (9 / 10) := by
  rw [darcyAffineConductivity_apply, mem_Icc]; constructor <;> linarith [(hx 0).1, (hx 0).2]
/-- `darcyStructuredSource` belongs to $L^2(\Omega)$ on `openUnitBox2D`. -/
theorem memLp_darcyStructuredSource : MemLp darcyStructuredSource 2
    (volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have : IsFiniteMeasure (volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict.mpr isBounded_openUnitBox2D.measure_lt_top.ne
  refine MemLp.of_bound contDiff_darcyStructuredSource.continuous.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [darcyStructuredSource_apply, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  nlinarith [sq_nonneg ‖x - darcyStructuredCenter‖]
/-- **Unique weak solvability of the structured Darcy benchmark on `openUnitBox2D`.** -/
theorem existsUnique_weakDarcy_structuredBenchmark :
    ∃! u : TauCeti.W1p0 volume openUnitBox2D 2,
      TauCeti.PDE.IsWeakSolutionDirichlet
        (fun x ↦ darcyAffineConductivity x • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
        (memLp_darcyStructuredSource.toLp darcyStructuredSource) u :=
  existsUnique_weakDarcy_openUnitBox2D
    contDiff_darcyAffineConductivity.continuous.aestronglyMeasurable
    (by norm_num : (0 : ℝ) < 3 / 10) (by norm_num : (3 / 10 : ℝ) ≤ 9 / 10)
    (fun _ hx ↦ darcyAffineConductivity_mem_Icc (openUnitBox2D_subset_closedUnitBox2D hx))
    (memLp_darcyStructuredSource.toLp darcyStructuredSource)
end SobolevOperators

/-! ### Exact analytical eigenfunction solutions and classical–weak uniqueness -/

section Eigenfunctions
/-- Tensor-product sinusoidal source $f_k(x_0, x_1) = \sin(k \pi x_0) \sin(k \pi x_1)$ on
$\mathbb{R}^2$ (`Section 4.2`, `main_arxiv.tex:378`). -/
def sinModalSource (k : ℤ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin ((k : ℝ) * Real.pi * x 0) * Real.sin ((k : ℝ) * Real.pi * x 1)
theorem sinModalSource_def (k : ℤ) :
    sinModalSource k =
      fun x ↦ Real.sin ((k : ℝ) * Real.pi * x 0) * Real.sin ((k : ℝ) * Real.pi * x 1)  := by rfl
@[simp, grind =] theorem sinModalSource_apply (k : ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    sinModalSource k x =
      Real.sin ((k : ℝ) * Real.pi * x 0) * Real.sin ((k : ℝ) * Real.pi * x 1)  := by rfl
/-- Exact analytical Poisson solution
$u_k(x_0, x_1) = \frac{1}{2 k^2 \pi^2} \sin(k \pi x_0) \sin(k \pi x_1)$ on $\mathbb{R}^2$. -/
def sinPoissonSol (k : ℤ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / (2 * (k : ℝ) ^ 2 * Real.pi ^ 2)) * sinModalSource k x
theorem sinPoissonSol_def (k : ℤ) :
    sinPoissonSol k = fun x ↦ (1 / (2 * (k : ℝ) ^ 2 * Real.pi ^ 2)) * sinModalSource k x  := by rfl
@[simp, grind =] theorem sinPoissonSol_apply (k : ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    sinPoissonSol k x = (1 / (2 * (k : ℝ) ^ 2 * Real.pi ^ 2)) * sinModalSource k x  := by rfl
/-- Exact analytical screened Poisson solution
$u_{k, s}(x_0, x_1) = \frac{1}{2 k^2 \pi^2 + s} \sin(k \pi x_0) \sin(k \pi x_1)$ on
$\mathbb{R}^2$. -/
def sinScreenedPoissonSol (k : ℤ) (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / (2 * (k : ℝ) ^ 2 * Real.pi ^ 2 + s)) * sinModalSource k x
theorem sinScreenedPoissonSol_def (k : ℤ) (s : ℝ) :
    sinScreenedPoissonSol k s =
      fun x ↦ (1 / (2 * (k : ℝ) ^ 2 * Real.pi ^ 2 + s)) * sinModalSource k x  := by rfl
@[simp, grind =] theorem sinScreenedPoissonSol_apply (k : ℤ) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    sinScreenedPoissonSol k s x =
      (1 / (2 * (k : ℝ) ^ 2 * Real.pi ^ 2 + s)) * sinModalSource k x  := by rfl
/-- At $s = 0$, `sinScreenedPoissonSol k 0` coincides with `sinPoissonSol k`. -/
@[simp] theorem sinScreenedPoissonSol_zero (k : ℤ) :
    sinScreenedPoissonSol k 0 = sinPoissonSol k := by ext x; simp
private theorem contDiff_sin_coord (freq : ℝ) (j : Fin 2) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (freq * x j)) :=
  Real.contDiff_sin.comp (contDiff_const.mul (ContinuousLinearMap.contDiff
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)))
/-- `sinModalSource k` is $C^\infty$ on $\mathbb{R}^2$ for every $k \in \mathbb{Z}$. -/
theorem contDiff_sinModalSource (k : ℤ) : ContDiff ℝ ⊤ (sinModalSource k) :=
  (contDiff_sin_coord ((k : ℝ) * Real.pi) 0).mul (contDiff_sin_coord ((k : ℝ) * Real.pi) 1)
/-- `sinPoissonSol k` is $C^\infty$ on $\mathbb{R}^2$ for every $k \in \mathbb{Z}$. -/
theorem contDiff_sinPoissonSol (k : ℤ) : ContDiff ℝ ⊤ (sinPoissonSol k) :=
  contDiff_const.mul (contDiff_sinModalSource k)
/-- `sinScreenedPoissonSol k s` is $C^\infty$ on $\mathbb{R}^2$ for all $k \in \mathbb{Z}$ and
$s \in \mathbb{R}$. -/
theorem contDiff_sinScreenedPoissonSol (k : ℤ) (s : ℝ) :
    ContDiff ℝ ⊤ (sinScreenedPoissonSol k s) := contDiff_const.mul (contDiff_sinModalSource k)
private theorem hasGradientAt_proj (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (⇑(EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
      (EuclideanSpace.single j 1) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.congr_fderiv ?_
  ext v; simp [EuclideanSpace.inner_single_left]
private theorem gradient_sin_coord (freq : ℝ) (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (freq * y j)) x =
      (freq * Real.cos (freq * x j)) • EuclideanSpace.single j 1 := by
  let π : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (freq * t)) (freq * Real.cos (freq * x j)) (π x) :=
    (((hasDerivAt_id (π x)).const_mul freq).sin).congr_deriv
      (by change Real.cos (freq * x j) * (freq * 1) = freq * Real.cos (freq * x j); ring)
  exact (hsin.comp_hasGradientAt (hasGradientAt_proj j x)).gradient
private theorem laplacian_sin_coord (freq : ℝ) (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (freq * y j)) x =
      -(freq ^ 2) * Real.sin (freq * x j) := by
  let g : ℝ → ℝ := fun t ↦ Real.sin (freq * t)
  let π : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hg_smooth : ContDiff ℝ ⊤ g := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hg1 : deriv g = fun t ↦ freq * Real.cos (freq * t) := funext fun t ↦
    ((((hasDerivAt_id t).const_mul freq).sin).congr_deriv (by dsimp only [id]; ring)).deriv
  have hg2 : deriv (deriv g) (π x) = -(freq ^ 2) * Real.sin (freq * π x) := by
    rw [hg1]; exact (((((hasDerivAt_id (π x)).const_mul freq).cos).const_mul freq).congr_deriv
      (by dsimp only [id]; ring)).deriv
  have hπ_lap : Δ (⇑π) x = 0 := by
    have hf1 : fderiv ℝ (⇑π) = fun _ ↦ π := by ext y v; simp
    rw [TauCeti.laplacian_eq_traceL, hf1, fderiv_const_apply, map_zero]
  have hnorm : ‖(EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp
  have hcomp : (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (freq * y j)) = g ∘ π := rfl
  rw [hcomp, ((hg_smooth.of_le le_top).contDiffAt).laplacian_comp
    ((π.contDiff.of_le le_top).contDiffAt), hg2, (hasGradientAt_proj j x).gradient, hπ_lap, hnorm]
  simp [π]
/-- **Exact Laplacian eigenvalue identity on $\mathbb{R}^2$.** For every $k \in \mathbb{Z}$ and
$x \in \mathbb{R}^2$, $\Delta (\sin(k\pi x_0)\sin(k\pi x_1)) = -2 k^2 \pi^2 \sin(k\pi x_0)
\sin(k\pi x_1)$. -/
theorem laplacian_sinModalSource (k : ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (sinModalSource k) x = -(2 * (k : ℝ) ^ 2 * Real.pi ^ 2) * sinModalSource k x := by
  set freq : ℝ := (k : ℝ) * Real.pi
  let φ0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ Real.sin (freq * y 0)
  let φ1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ Real.sin (freq * y 1)
  have hmul : sinModalSource k = fun y ↦ φ0 y * φ1 y := rfl
  have h0 : ContDiffAt ℝ 2 φ0 x := ((contDiff_sin_coord freq 0).of_le le_top).contDiffAt
  have h1 : ContDiffAt ℝ 2 φ1 x := ((contDiff_sin_coord freq 1).of_le le_top).contDiffAt
  have horth : ⟪∇ φ0 x, ∇ φ1 x⟫_ℝ = 0 := by
    rw [gradient_sin_coord freq 0 x, gradient_sin_coord freq 1 x, real_inner_smul_left,
      real_inner_smul_right, EuclideanSpace.inner_single_left]; simp
  rw [hmul, h0.laplacian_fun_mul h1, laplacian_sin_coord freq 1 x, laplacian_sin_coord freq 0 x,
    horth]; simp only [φ0, φ1, freq]; ring
/-- For $k \ne 0$, `sinPoissonSol k` solves $-\Delta u = f_k$ pointwise on $\mathbb{R}^2$. -/
theorem poissonOp_sinPoissonSol {k : ℤ} (hk : k ≠ 0) (x : EuclideanSpace ℝ (Fin 2)) :
    poissonOp (sinPoissonSol k) x = sinModalSource k x := by
  have hsmul : sinPoissonSol k = (1 / (2 * (k : ℝ) ^ 2 * Real.pi ^ 2)) • sinModalSource k := rfl
  have hcd : ContDiffAt ℝ 2 (sinModalSource k) x :=
    ((contDiff_sinModalSource k).of_le le_top).contDiffAt
  have hden : 2 * (k : ℝ) ^ 2 * Real.pi ^ 2 ≠ 0 := by
    have hk_pos : 0 < (k : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hk)
    have hpi_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    positivity
  rw [poissonOp_apply, hsmul, InnerProductSpace.laplacian_smul _ hcd, smul_eq_mul,
    laplacian_sinModalSource]; field_simp [hden]
/-- For $k \ne 0$ and $s \ge 0$, `sinScreenedPoissonSol k s` solves $-\Delta u + s u = f_k$ on
$\mathbb{R}^2$. -/
theorem screenedPoissonOp_sinScreenedPoissonSol {k : ℤ} (hk : k ≠ 0) {s : ℝ} (hs : 0 ≤ s)
    (x : EuclideanSpace ℝ (Fin 2)) :
    screenedPoissonOp s (sinScreenedPoissonSol k s) x = sinModalSource k x := by
  have hsmul : sinScreenedPoissonSol k s =
      (1 / (2 * (k : ℝ) ^ 2 * Real.pi ^ 2 + s)) • sinModalSource k  := by rfl
  have hcd : ContDiffAt ℝ 2 (sinModalSource k) x :=
    ((contDiff_sinModalSource k).of_le le_top).contDiffAt
  have hden_pos : 0 < 2 * (k : ℝ) ^ 2 * Real.pi ^ 2 + s := by
    have hk_pos : 0 < (k : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hk)
    have hpi_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    nlinarith
  rw [screenedPoissonOp_apply, hsmul, InnerProductSpace.laplacian_smul _ hcd, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, laplacian_sinModalSource]; field_simp [hden_pos.ne']
/-- The top-right corner $(1/2, 1/2)$ lies on `boundaryUnitBox2D`. -/
theorem cornerHalfPoint_mem_boundaryUnitBox2D :
    (!₂[(1 / 2 : ℝ), (1 / 2 : ℝ)] : EuclideanSpace ℝ (Fin 2)) ∈ boundaryUnitBox2D := by
  rw [mem_boundaryUnitBox2D_iff]; refine ⟨?_, Or.inl (by norm_num)⟩
  rw [mem_closedUnitBox2D_iff, Fin.forall_fin_two]; norm_num
/-- **Sharp boundary vanishing characterization for `sinModalSource`.** On `boundaryUnitBox2D`,
$\sin(k\pi x_0)\sin(k\pi x_1)$ vanishes identically if and only if $k$ is even. -/
theorem forall_mem_boundaryUnitBox2D_sinModalSource_eq_zero_iff (k : ℤ) :
    (∀ x ∈ boundaryUnitBox2D, sinModalSource k x = 0) ↔ Even k := by
  refine ⟨fun hzero ↦ ?_, ?_⟩
  · have hcorner := hzero !₂[(1 / 2 : ℝ), (1 / 2 : ℝ)] cornerHalfPoint_mem_boundaryUnitBox2D
    simp only [sinModalSource_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hcorner
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp ((mul_eq_zero.mp hcorner).elim id id)
    have hpi_eq : ((2 * n : ℤ) : ℝ) * Real.pi = (k : ℝ) * Real.pi := by push_cast; linarith
    have hk_eq : (k : ℝ) = ((n + n : ℤ) : ℝ) := by
      have hcancel := mul_right_cancel₀ Real.pi_ne_zero hpi_eq; push_cast at hcancel ⊢; linarith
    exact ⟨n, Int.cast_injective hk_eq⟩
  · rintro ⟨m, rfl⟩ x hx
    obtain ⟨-, hcoord⟩ := mem_boundaryUnitBox2D_iff.mp hx
    have h_vanish : ∀ j : Fin 2, |x j| = 1 / 2 →
        Real.sin (((m + m : ℤ) : ℝ) * Real.pi * x j) = 0 := fun j hj ↦ by
      rcases (abs_eq (by positivity : (0 : ℝ) ≤ 1 / 2)).mp hj with hpos | hneg
      · have harg : ((m + m : ℤ) : ℝ) * Real.pi * x j = (m : ℝ) * Real.pi := by
          rw [hpos]; push_cast; ring
        rw [harg]; exact Real.sin_int_mul_pi m
      · have harg : ((m + m : ℤ) : ℝ) * Real.pi * x j = ((-m : ℤ) : ℝ) * Real.pi := by
          rw [hneg]; push_cast; ring
        rw [harg]; exact Real.sin_int_mul_pi (-m)
    rw [sinModalSource_apply]
    rcases hcoord with h0 | h1
    · rw [h_vanish 0 h0, zero_mul]
    · rw [h_vanish 1 h1, mul_zero]
/-- **Sharp boundary vanishing characterization for `sinPoissonSol`.** For $k \ne 0$,
`sinPoissonSol k` vanishes on `boundaryUnitBox2D` if and only if $k$ is even. -/
theorem forall_mem_boundaryUnitBox2D_sinPoissonSol_eq_zero_iff {k : ℤ} (hk : k ≠ 0) :
    (∀ x ∈ boundaryUnitBox2D, sinPoissonSol k x = 0) ↔ Even k := by
  have hcoef_ne : (1 / (2 * (k : ℝ) ^ 2 * Real.pi ^ 2)) ≠ 0 := by
    have hk_pos : 0 < (k : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hk)
    have hpi_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    positivity
  rw [← forall_mem_boundaryUnitBox2D_sinModalSource_eq_zero_iff k]
  refine forall₂_congr fun x _ ↦ ?_
  rw [sinPoissonSol_apply, mul_eq_zero]; exact ⟨fun h ↦ h.resolve_left hcoef_ne, Or.inr⟩
/-- Odd-frequency boundary witness: `sinPoissonSol 1` at $(1/2, 1/2)$ equals $1 / (2 \pi^2)$. -/
theorem sinPoissonSol_one_cornerHalfPoint :
    sinPoissonSol 1 !₂[(1 / 2 : ℝ), (1 / 2 : ℝ)] = 1 / (2 * Real.pi ^ 2) := by
  rw [sinPoissonSol_apply, sinModalSource_apply]
  have h0 : (!₂[(1 / 2 : ℝ), (1 / 2 : ℝ)] : EuclideanSpace ℝ (Fin 2)) 0 = 1 / 2 := rfl
  have h1 : (!₂[(1 / 2 : ℝ), (1 / 2 : ℝ)] : EuclideanSpace ℝ (Fin 2)) 1 = 1 / 2 := rfl
  have harg : ((1 : ℤ) : ℝ) * Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by push_cast; ring
  rw [h0, h1, harg, Real.sin_pi_div_two]; ring
/-- At odd frequency $k = 1$, `sinPoissonSol 1` is nonzero at $(1/2, 1/2) \in \partial\Omega$. -/
theorem sinPoissonSol_one_cornerHalfPoint_ne_zero :
    sinPoissonSol 1 !₂[(1 / 2 : ℝ), (1 / 2 : ℝ)] ≠ 0 := by
  rw [sinPoissonSol_one_cornerHalfPoint]; have hpi := sq_pos_of_pos Real.pi_pos; positivity
/-- **Classical Dirichlet solvability for all nonzero even modes.** -/
theorem isClassicalPoissonDirichlet_sinPoissonSol {k : ℤ} (hk_even : Even k) (hk_ne : k ≠ 0) :
    IsClassicalPoissonDirichlet openUnitBox2D (sinModalSource k) (sinPoissonSol k) := by
  refine ⟨((contDiff_sinPoissonSol k).of_le le_top).contDiffOn,
    (contDiff_sinPoissonSol k).continuous.continuousOn,
    fun x _ ↦ poissonOp_sinPoissonSol hk_ne x, ?_⟩
  rw [← boundaryUnitBox2D_def]
  exact (forall_mem_boundaryUnitBox2D_sinPoissonSol_eq_zero_iff hk_ne).mpr hk_even
/-- Explicit verification of `IsClassicalPoissonDirichlet` for $k \in \{2, 4, 6\}$. -/
theorem isClassicalPoissonDirichlet_sinPoissonSol_of_mem {k : ℤ}
    (hk : k ∈ ({2, 4, 6} : Finset ℤ)) :
    IsClassicalPoissonDirichlet openUnitBox2D (sinModalSource k) (sinPoissonSol k) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact isClassicalPoissonDirichlet_sinPoissonSol ⟨1, rfl⟩ (by decide)
  · exact isClassicalPoissonDirichlet_sinPoissonSol ⟨2, rfl⟩ (by decide)
  · exact isClassicalPoissonDirichlet_sinPoissonSol ⟨3, rfl⟩ (by decide)
/-- **Classical Dirichlet solvability for screened Poisson eigenmodes ($k$ even, $k \ne 0$,
$s \ge 0$).** -/
theorem isClassicalScreenedPoissonDirichlet_sinScreenedPoissonSol {k : ℤ}
    (hk_even : Even k) (hk_ne : k ≠ 0) {s : ℝ} (hs : 0 ≤ s) :
    IsClassicalScreenedPoissonDirichlet openUnitBox2D s
      (sinModalSource k) (sinScreenedPoissonSol k s) := by
  refine ⟨((contDiff_sinScreenedPoissonSol k s).of_le le_top).contDiffOn,
    (contDiff_sinScreenedPoissonSol k s).continuous.continuousOn,
    fun x _ ↦ screenedPoissonOp_sinScreenedPoissonSol hk_ne hs x, ?_⟩
  rw [← boundaryUnitBox2D_def]; intro x hx
  rw [sinScreenedPoissonSol_apply,
    (forall_mem_boundaryUnitBox2D_sinModalSource_eq_zero_iff k).mpr hk_even x hx, mul_zero]
private theorem memLp_laplacian_of_isClassicalScreenedPoisson {s : ℝ}
    {f u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : MemLp f 2 (volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)))))
    (hu : IsClassicalScreenedPoissonDirichlet openUnitBox2D s f u) :
    MemLp (Δ u) 2 (volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)))) := by
  obtain ⟨hcd, hcont, hpde, -⟩ := hu
  have hOm := openUnitBox2D.isOpen.measurableSet
  have : IsFiniteMeasure (volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict.mpr isBounded_openUnitBox2D.measure_lt_top.ne
  obtain ⟨C, hC⟩ := isBounded_openUnitBox2D.isCompact_closure.exists_bound_of_continuousOn hcont
  have hu_lp : MemLp u 2 (volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)))) :=
    MemLp.of_bound (hcd.continuousOn.aestronglyMeasurable hOm) C ((ae_restrict_iff' hOm).2
      (Filter.Eventually.of_forall fun x hx ↦ by
        rw [Real.norm_eq_abs]; exact hC x (subset_closure hx)))
  have hΔae : Δ u =ᵐ[volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ s * u x - f x := by
    filter_upwards [ae_restrict_mem hOm] with x hx
    have h := hpde x hx; rw [screenedPoissonOp_apply] at h; linarith
  exact ((hu_lp.const_mul s).sub hf).ae_eq hΔae.symm
private theorem isWeakSolutionDirichlet_screened_of_laplacian {s : ℝ} (hs : 0 ≤ s)
    {f u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : MemLp f 2 (volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)))))
    (hpde : ∀ x ∈ openUnitBox2D, screenedPoissonOp s u x = f x)
    (hΔ : MemLp (Δ u) 2 (volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)))))
    {v : TauCeti.W1p0 volume openUnitBox2D 2}
    (hvu : TauCeti.W1p.value (v : TauCeti.W1p volume openUnitBox2D 2)
      =ᵐ[volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)))] u)
    (hv : TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 (hΔ.neg.toLp _) v) :
    TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 (fun _ ↦ s) (hf.toLp f) v := by
  rw [TauCeti.PDE.isWeakSolutionDirichlet_iff]; intro φ
  let V : TauCeti.W1p volume openUnitBox2D 2 := v; let Φ : TauCeti.W1p volume openUnitBox2D 2 := φ
  have hsplit := TauCeti.PDE.energyFormH1_mass_sub_const
    (memLp_screenedPoisson_openUnitBox2D hs) s V Φ
  have hzero : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ s - s) = 0 := by ext x; simp
  have hv0 : TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 V Φ =
      ∫ x in (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2))),
        (hΔ.neg.toLp _) x * TauCeti.W1p.value Φ x :=
    (TauCeti.PDE.isWeakSolutionDirichlet_iff _ v).mp hv φ
  rw [hzero] at hsplit
  have hmass : s * ⟪TauCeti.W1p.value V, TauCeti.W1p.value Φ⟫_ℝ =
      ∫ x in (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2))),
        s * (TauCeti.W1p.value V x * TauCeti.W1p.value Φ x) := by
    rw [TauCeti.W1p.inner_value_eq_setIntegral, ← integral_const_mul]
  have hi1 : IntegrableOn (fun x ↦ (hΔ.neg.toLp _) x * TauCeti.W1p.value Φ x)
      (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2))) volume :=
    (Lp.memLp (hΔ.neg.toLp _)).integrable_mul (Lp.memLp (TauCeti.W1p.value Φ))
  have hi2 : IntegrableOn (fun x ↦ s * (TauCeti.W1p.value V x * TauCeti.W1p.value Φ x))
      (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2))) volume :=
    ((Lp.memLp (TauCeti.W1p.value V)).integrable_mul (Lp.memLp (TauCeti.W1p.value Φ))).const_mul s
  have hsum : TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 (fun _ ↦ s) V Φ =
      ∫ x in (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2))),
        ((hΔ.neg.toLp _) x * TauCeti.W1p.value Φ x +
          s * (TauCeti.W1p.value V x * TauCeti.W1p.value Φ x)) := by
    rw [integral_add hi1 hi2, ← hv0, ← hmass]; linarith
  rw [hsum]; refine integral_congr_ae ?_
  filter_upwards [hΔ.neg.coeFn_toLp, hvu, hf.coeFn_toLp,
    ae_restrict_mem openUnitBox2D.isOpen.measurableSet] with x h1 h2 h3 hx
  rw [h1, Pi.neg_apply, h2, h3, ← hpde x hx, screenedPoissonOp_apply]; ring
private theorem screenedPoissonSolutionOp_ae_eq_of_isClassical {s : ℝ} (hs : 0 ≤ s)
    {f u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : MemLp f 2 (volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)))))
    (hu : IsClassicalScreenedPoissonDirichlet openUnitBox2D s f u) :
    TauCeti.W1p.value
      (screenedPoissonSolutionOp s hs (hf.toLp f) : TauCeti.W1p volume openUnitBox2D 2)
      =ᵐ[volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)))] u := by
  have hΔ := memLp_laplacian_of_isClassicalScreenedPoisson hf hu
  obtain ⟨hcd, hcont, hpde, hbdry⟩ := hu
  obtain ⟨v, hvu, hv⟩ := TauCeti.PDE.exists_isWeakSolutionDirichlet_laplacian_of_contDiffOn
    isBounded_openUnitBox2D hcd hcont hbdry hΔ
  have heq : v = screenedPoissonSolutionOp s hs (hf.toLp f) :=
    (existsUnique_weakScreenedPoisson_openUnitBox2D hs (hf.toLp f)).unique
      (isWeakSolutionDirichlet_screened_of_laplacian hs hf hpde hΔ hvu hv)
      (isWeakSolutionDirichlet_screenedPoissonSolutionOp s hs (hf.toLp f))
  rwa [← heq]

/-- **Classical–weak identification and pointwise uniqueness for screened Poisson on
`closedUnitBox2D`.** For $s \ge 0$ and $f \in L^2(\Omega)$, any two classical solutions $u_1, u_2$
of $-\Delta u + s u = f$ with $u = 0$ on $\partial\Omega$ agree everywhere on $[-1/2, 1/2]^2$. -/
theorem eqOn_closedUnitBox2D_of_isClassicalScreenedPoissonDirichlet {s : ℝ} (hs : 0 ≤ s)
    {f u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : MemLp f 2 (volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)))))
    (hu₁ : IsClassicalScreenedPoissonDirichlet openUnitBox2D s f u₁)
    (hu₂ : IsClassicalScreenedPoissonDirichlet openUnitBox2D s f u₂) :
    ∀ x ∈ closedUnitBox2D, u₁ x = u₂ x := by
  have hae₁ := screenedPoissonSolutionOp_ae_eq_of_isClassical hs hf hu₁
  have hae₂ := screenedPoissonSolutionOp_ae_eq_of_isClassical hs hf hu₂
  obtain ⟨_, hcont₁, _, hbdry₁⟩ := hu₁; obtain ⟨_, hcont₂, _, hbdry₂⟩ := hu₂
  have hae_univ := (ae_restrict_iff' openUnitBox2D.isOpen.measurableSet).mp (hae₁.symm.trans hae₂)
  intro x hx
  by_cases hx_open : x ∈ (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)))
  · by_contra hne
    have hVo : IsOpen ((openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2))) ∩
        (fun y ↦ u₁ y - u₂ y) ⁻¹' {0}ᶜ) :=
      ((hcont₁.mono subset_closure).sub (hcont₂.mono subset_closure)).isOpen_inter_preimage
        openUnitBox2D.isOpen isOpen_compl_singleton
    have hpos := hVo.measure_pos volume ⟨x, hx_open, sub_ne_zero.mpr hne⟩
    have hzero : volume ((openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2))) ∩
        (fun y ↦ u₁ y - u₂ y) ⁻¹' {0}ᶜ) = 0 := by
      refine measure_mono_null ?_ (mem_ae_iff.mp hae_univ)
      intro y hy h_eq; exact hy.2 (sub_eq_zero.mpr (h_eq hy.1))
    exact hpos.ne' hzero
  · have hx_fr : x ∈ frontier (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [frontier, closure_openUnitBox2D, openUnitBox2D.isOpen.interior_eq]; exact ⟨hx, hx_open⟩
    rw [hbdry₁ x hx_fr, hbdry₂ x hx_fr]
/-- **Classical–weak identification and pointwise uniqueness on `closedUnitBox2D`.** Any two
classical solutions $u_1, u_2$ of the Poisson Dirichlet problem on `openUnitBox2D` with
$f \in L^2(\Omega)$ agree at every point of $[-1/2, 1/2]^2$. -/
theorem eqOn_closedUnitBox2D_of_isClassicalPoissonDirichlet
    {f u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : MemLp f 2 (volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)))))
    (hu₁ : IsClassicalPoissonDirichlet openUnitBox2D f u₁)
    (hu₂ : IsClassicalPoissonDirichlet openUnitBox2D f u₂) :
    ∀ x ∈ closedUnitBox2D, u₁ x = u₂ x :=
  eqOn_closedUnitBox2D_of_isClassicalScreenedPoissonDirichlet le_rfl hf
    (isClassicalScreenedPoissonDirichlet_zero_iff.mpr hu₁)
    (isClassicalScreenedPoissonDirichlet_zero_iff.mpr hu₂)
/-- `sinModalSource k` belongs to $L^2(\Omega)$ on `openUnitBox2D` for every $k \in \mathbb{Z}$. -/
theorem memLp_sinModalSource (k : ℤ) : MemLp (sinModalSource k) 2
    (volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have : IsFiniteMeasure (volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict.mpr isBounded_openUnitBox2D.measure_lt_top.ne
  refine MemLp.of_bound (contDiff_sinModalSource k).continuous.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [sinModalSource_apply, Real.norm_eq_abs, abs_mul]
  simpa only [one_mul] using
    mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
/-- **Sobolev–analytical identification for sinusoidal modes.** For every nonzero even integer
$k \ne 0$, `poissonSolutionOp` for `sinModalSource k` agrees a.e. on `openUnitBox2D` with
`sinPoissonSol k`. -/
theorem poissonSolutionOp_sinModalSource_ae_eq {k : ℤ} (hk_even : Even k) (hk_ne : k ≠ 0) :
    TauCeti.W1p.value
      (poissonSolutionOp ((memLp_sinModalSource k).toLp (sinModalSource k)) :
        TauCeti.W1p volume openUnitBox2D 2)
      =ᵐ[volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)))] sinPoissonSol k := by
  rw [← screenedPoissonSolutionOp_zero]
  exact screenedPoissonSolutionOp_ae_eq_of_isClassical le_rfl (memLp_sinModalSource k)
    (isClassicalScreenedPoissonDirichlet_zero_iff.mpr
      (isClassicalPoissonDirichlet_sinPoissonSol hk_even hk_ne))
/-- **Sobolev–analytical identification for screened Poisson sinusoidal modes.** For every nonzero
even integer $k \ne 0$ and $s \ge 0$, `screenedPoissonSolutionOp s hs` for `sinModalSource k`
agrees a.e. on `openUnitBox2D` with `sinScreenedPoissonSol k s`. -/
theorem screenedPoissonSolutionOp_sinModalSource_ae_eq {k : ℤ} (hk_even : Even k) (hk_ne : k ≠ 0)
    {s : ℝ} (hs : 0 ≤ s) :
    TauCeti.W1p.value
      (screenedPoissonSolutionOp s hs ((memLp_sinModalSource k).toLp (sinModalSource k)) :
        TauCeti.W1p volume openUnitBox2D 2)
      =ᵐ[volume.restrict (openUnitBox2D : Set (EuclideanSpace ℝ (Fin 2)))]
        sinScreenedPoissonSol k s :=
  screenedPoissonSolutionOp_ae_eq_of_isClassical hs (memLp_sinModalSource k)
    (isClassicalScreenedPoissonDirichlet_sinScreenedPoissonSol hk_even hk_ne hs)
end Eigenfunctions
end Papers.arxiv_2509_07687
