module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kangyu Lin, Toshiyuki Ohtsuka, "A Gap
   Penalty Reformulation for Mathematical Programming with Complementarity Constraints:
   Convergence Analysis", arXiv:2503.05181, https://arxiv.org/abs/2503.05181. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Complementarity.Basic
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Definitions for Gap Penalty Reformulation of MPCCs

Core definitions for Kangyu Lin and Toshiyuki Ohtsuka, *"A Gap Penalty Reformulation for
Mathematical Programming with Complementarity Constraints: Convergence Analysis"*
(`arXiv:2503.05181v2`):

1. **MPCC formulation & index sets**: `MPCCPoint`, coordinate projections `projLamCoord`,
   `projEtaCoord`, `MPCCProblem`, `IsComplementarity`, `MPCCProblem.IsFeasible`,
   `activeLambda`, `activeEta`, and `biactiveSet`.
2. **MPCC-tailored stationarity, LICQ & ULSC**: `IsWeaklyStationary`, `IsClarkeStationary`,
   `IsStronglyStationary`, `HasMPCCLICQ`, and `HasULSC`.
3. **D-gap function & gap penalty reformulation**: `phiElement`, `dGap`, `scalarDGap`,
   `MPCCProblem.gapPenaltyNLP`, and `MPCCProblem.IsGapStationary`.
4. **Directional derivatives & $LC^1$/$LC^2$ regularity**: `HasFirstDirDeriv`, `firstDirDeriv`,
   `HasSecondDirDeriv`, `secondDirDeriv`, `criticalCone`, `IsLC1`, and `IsLC2`.

## Main declarations

- `Papers.arxiv_2503_05181.MPCCPoint`, `MPCCProblem`, `IsComplementarity`,
  `MPCCProblem.IsFeasible`, `activeLambda`, `activeEta`, `biactiveSet`.
- `MPCCProblem.IsWeaklyStationary`, `MPCCProblem.IsClarkeStationary`,
  `MPCCProblem.IsStronglyStationary`, `MPCCProblem.HasMPCCLICQ`, `MPCCProblem.HasULSC`.
- `phiElement`, `dGap`, `scalarDGap`, `MPCCProblem.gapPenaltyNLP`, `MPCCProblem.IsGapStationary`.
- `HasFirstDirDeriv`, `firstDirDeriv`, `HasSecondDirDeriv`, `secondDirDeriv`,
  `criticalCone`, `IsLC1`, `IsLC2`.

## Source correspondence

- `root.tex`, eq. `(1)` (`root.tex:123-129`): `MPCCPoint`, `MPCCProblem`,
  `IsComplementarity`, `MPCCProblem.IsFeasible`.
- `root.tex`, eq. `(2)` (`root.tex:137-143`): `activeLambda`, `activeEta`, `biactiveSet`.
- `root.tex`, Definition 1 (`root.tex:145-160`, eq. `(3)`): `MPCCProblem.IsWeaklyStationary`,
  `MPCCProblem.IsClarkeStationary`, `MPCCProblem.IsStronglyStationary`.
- `root.tex`, Definition 2 (`root.tex:162-164`): `MPCCProblem.HasMPCCLICQ`.
- `root.tex`, Definition 3 (`root.tex:166-168`): `MPCCProblem.HasULSC`.
- `root.tex`, Definition 4 (`root.tex:179-196`, eqs. `(4)`–`(5)`) and eq. `(8)`
  (`root.tex:231-236`): `phiElement`, `dGap`, `scalarDGap`.
- `root.tex`, eq. `(9)` (`root.tex:241-245`): `MPCCProblem.gapPenaltyNLP`,
  `MPCCProblem.IsGapStationary`.
- `root.tex`, Definition 5 (`root.tex:262-277`, eqs. `(10)`–`(11)`) and eq. `(18)` (`root.tex:337`):
  `HasFirstDirDeriv`, `firstDirDeriv`, `HasSecondDirDeriv`, `secondDirDeriv`, `criticalCone`,
  `IsLC1`, `IsLC2`.
-/

public section

open Filter Set
open scoped Topology BigOperators NNReal

namespace Papers.arxiv_2503_05181

/-! ### 1. Decision Space, Coordinate Projections, and MPCC Problem -/

/-- The collected decision space `ℝ^{n_x} × ℝ^{n_λ} × ℝ^{n_λ}` for `z = (x, λ, η)`. -/
abbrev MPCCPoint (nx nLam : ℕ) : Type :=
  EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nLam) × EuclideanSpace ℝ (Fin nLam)

section Projections
variable {nx nLam : ℕ}

/-- Continuous linear projection onto the `x` block of `MPCCPoint nx nLam`. -/
@[expose] noncomputable def projX : MPCCPoint nx nLam →L[ℝ] EuclideanSpace ℝ (Fin nx) :=
  ContinuousLinearMap.fst ℝ _ _

/-- Continuous linear projection onto the `λ` block of `MPCCPoint nx nLam`. -/
@[expose] noncomputable def projLam : MPCCPoint nx nLam →L[ℝ] EuclideanSpace ℝ (Fin nLam) :=
  (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)

/-- Continuous linear projection onto the `η` block of `MPCCPoint nx nLam`. -/
@[expose] noncomputable def projEta : MPCCPoint nx nLam →L[ℝ] EuclideanSpace ℝ (Fin nLam) :=
  (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)

/-- Continuous linear functional extracting `λ_i` from `z = (x, λ, η)`. -/
@[expose] noncomputable def projLamCoord (i : Fin nLam) : StrongDual ℝ (MPCCPoint nx nLam) :=
  (EuclideanSpace.proj i).comp projLam

/-- Continuous linear functional extracting `η_i` from `z = (x, λ, η)`. -/
@[expose] noncomputable def projEtaCoord (i : Fin nLam) : StrongDual ℝ (MPCCPoint nx nLam) :=
  (EuclideanSpace.proj i).comp projEta

@[simp, grind =] theorem projX_apply (z : MPCCPoint nx nLam) : projX z = z.1 := rfl

@[simp, grind =] theorem projLam_apply (z : MPCCPoint nx nLam) : projLam z = z.2.1 := rfl

@[simp, grind =] theorem projEta_apply (z : MPCCPoint nx nLam) : projEta z = z.2.2 := rfl

@[simp, grind =] theorem projLamCoord_apply (i : Fin nLam) (z : MPCCPoint nx nLam) :
    projLamCoord i z = z.2.1 i := rfl

@[simp, grind =] theorem projEtaCoord_apply (i : Fin nLam) (z : MPCCPoint nx nLam) :
    projEtaCoord i z = z.2.2 i := rfl

/-- Basis perturbation in the `x` block. -/
@[expose]
noncomputable def singleX (dx : EuclideanSpace ℝ (Fin nx)) : MPCCPoint nx nLam := (dx, 0, 0)

/-- Basis perturbation in the `i`-th `λ` coordinate. -/
@[expose] noncomputable def singleLam (i : Fin nLam) : MPCCPoint nx nLam :=
  (0, EuclideanSpace.single i (1 : ℝ), 0)

/-- Basis perturbation in the `i`-th `η` coordinate. -/
@[expose] noncomputable def singleEta (i : Fin nLam) : MPCCPoint nx nLam :=
  (0, 0, EuclideanSpace.single i (1 : ℝ))

@[simp] theorem singleX_fst (dx : EuclideanSpace ℝ (Fin nx)) :
    (singleX (nLam := nLam) dx).1 = dx := rfl

@[simp] theorem singleX_lam (dx : EuclideanSpace ℝ (Fin nx)) :
    (singleX (nLam := nLam) dx).2.1 = 0 := rfl

@[simp] theorem singleX_eta (dx : EuclideanSpace ℝ (Fin nx)) :
    (singleX (nLam := nLam) dx).2.2 = 0 := rfl

@[simp] theorem singleLam_fst (i : Fin nLam) : (singleLam (nx := nx) i).1 = 0 := rfl

@[simp] theorem singleLam_lam (i : Fin nLam) :
    (singleLam (nx := nx) i).2.1 = EuclideanSpace.single i (1 : ℝ) := rfl

@[simp] theorem singleLam_eta (i : Fin nLam) : (singleLam (nx := nx) i).2.2 = 0 := rfl

@[simp] theorem singleEta_fst (i : Fin nLam) : (singleEta (nx := nx) i).1 = 0 := rfl

@[simp] theorem singleEta_lam (i : Fin nLam) : (singleEta (nx := nx) i).2.1 = 0 := rfl

@[simp] theorem singleEta_eta (i : Fin nLam) :
    (singleEta (nx := nx) i).2.2 = EuclideanSpace.single i (1 : ℝ) := rfl

end Projections

/-- Complementarity condition `0 ≤ λ ⊥ η ≥ 0` between `λ, η ∈ ℝ^{n_λ}`. -/
@[expose] def IsComplementarity {nLam : ℕ} (lam eta : EuclideanSpace ℝ (Fin nLam)) : Prop :=
  ∀ i : Fin nLam, 0 ≤ lam i ∧ 0 ≤ eta i ∧ lam i * eta i = 0

/-- Definitional unfolding of `IsComplementarity`. -/
theorem isComplementarity_def {nLam : ℕ} (lam eta : EuclideanSpace ℝ (Fin nLam)) :
    IsComplementarity lam eta = ∀ i : Fin nLam, 0 ≤ lam i ∧ 0 ≤ eta i ∧ lam i * eta i = 0 := rfl

@[simp, grind =] theorem isComplementarity_iff {nLam : ℕ} (lam eta : EuclideanSpace ℝ (Fin nLam)) :
    IsComplementarity lam eta ↔ ∀ i : Fin nLam, 0 ≤ lam i ∧ 0 ≤ eta i ∧ lam i * eta i = 0 :=
  Iff.rfl

/-- Equivalence between `IsComplementarity` and `Complementarity.IsNCPSolution`. -/
theorem isComplementarity_iff_isNCPSolution {nLam : ℕ} (lam eta : EuclideanSpace ℝ (Fin nLam)) :
    IsComplementarity lam eta ↔ Complementarity.IsNCPSolution (fun _ ↦ eta.ofLp) lam.ofLp := by
  rw [Complementarity.isNCPSolution_iff, isComplementarity_iff]
  exact ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2.1, fun i ↦ (h i).2.2⟩,
    fun ⟨h1, h2, h3⟩ i ↦ ⟨h1 i, h2 i, h3 i⟩⟩

/-- Mathematical programming with complementarity constraints (MPCC): minimize `J(x, λ, η)`
subject to `h(x, λ, η) = 0` and `0 ≤ λ ⊥ η ≥ 0`. -/
@[ext]
structure MPCCProblem (nx nLam nh : ℕ) where
  /-- Objective function `J(x, λ, η)`. -/
  J : MPCCPoint nx nLam → ℝ
  /-- Equality constraint function `h(x, λ, η)`. -/
  h : MPCCPoint nx nLam → EuclideanSpace ℝ (Fin nh)

namespace MPCCProblem

section Feasibility
variable {nx nLam nh : ℕ}

/-- A point `z = (x, λ, η)` is feasible for `P` if `h(z) = 0` and `0 ≤ λ ⊥ η ≥ 0`. -/
@[expose] def IsFeasible (P : MPCCProblem nx nLam nh) (z : MPCCPoint nx nLam) : Prop :=
  P.h z = 0 ∧ IsComplementarity z.2.1 z.2.2

/-- Definitional unfolding of `MPCCProblem.IsFeasible`. -/
theorem isFeasible_def (P : MPCCProblem nx nLam nh) (z : MPCCPoint nx nLam) :
    P.IsFeasible z = (P.h z = 0 ∧ IsComplementarity z.2.1 z.2.2) := rfl

@[simp, grind =] theorem isFeasible_iff (P : MPCCProblem nx nLam nh) (z : MPCCPoint nx nLam) :
    P.IsFeasible z ↔ P.h z = 0 ∧ IsComplementarity z.2.1 z.2.2 := Iff.rfl

/-- The feasible set `{z | P.IsFeasible z}` of `P`. -/
@[expose]
def feasibleSet (P : MPCCProblem nx nLam nh) : Set (MPCCPoint nx nLam) := {z | P.IsFeasible z}

@[simp, grind =] theorem mem_feasibleSet_iff (P : MPCCProblem nx nLam nh) {z : MPCCPoint nx nLam} :
    z ∈ P.feasibleSet ↔ P.IsFeasible z := Iff.rfl

end Feasibility

end MPCCProblem

/-! ### 2. Active Index Sets, MPCC Stationarity, LICQ, and ULSC -/

section IndexSets
variable {nx nLam : ℕ}

/-- Index set `I_λ(z) = {i | λ_i = 0, η_i > 0}`. -/
@[expose] noncomputable def activeLambda (z : MPCCPoint nx nLam) : Finset (Fin nLam) :=
  Finset.univ.filter fun i ↦ z.2.1 i = 0 ∧ 0 < z.2.2 i

/-- Index set `I_η(z) = {i | λ_i > 0, η_i = 0}`. -/
@[expose] noncomputable def activeEta (z : MPCCPoint nx nLam) : Finset (Fin nLam) :=
  Finset.univ.filter fun i ↦ 0 < z.2.1 i ∧ z.2.2 i = 0

/-- Biactive index set `I_{λη}(z) = {i | λ_i = 0, η_i = 0}`. -/
@[expose] noncomputable def biactiveSet (z : MPCCPoint nx nLam) : Finset (Fin nLam) :=
  Finset.univ.filter fun i ↦ z.2.1 i = 0 ∧ z.2.2 i = 0

@[simp, grind =] theorem mem_activeLambda_iff (z : MPCCPoint nx nLam) (i : Fin nLam) :
    i ∈ activeLambda z ↔ z.2.1 i = 0 ∧ 0 < z.2.2 i := by
  simp [activeLambda]

@[simp, grind =] theorem mem_activeEta_iff (z : MPCCPoint nx nLam) (i : Fin nLam) :
    i ∈ activeEta z ↔ 0 < z.2.1 i ∧ z.2.2 i = 0 := by
  simp [activeEta]

@[simp, grind =] theorem mem_biactiveSet_iff (z : MPCCPoint nx nLam) (i : Fin nLam) :
    i ∈ biactiveSet z ↔ z.2.1 i = 0 ∧ z.2.2 i = 0 := by
  simp [biactiveSet]

/-- At a complementarity-feasible point, every index belongs to `I_λ`, `I_η`, or `I_{λη}`. -/
theorem IsComplementarity.mem_active_or_biactive {z : MPCCPoint nx nLam}
    (hc : IsComplementarity z.2.1 z.2.2) (i : Fin nLam) :
    i ∈ activeLambda z ∨ i ∈ activeEta z ∨ i ∈ biactiveSet z := by
  rcases hc i with ⟨hlam, heta, hmul⟩
  rcases mul_eq_zero.mp hmul with h1 | h2
  · rcases eq_or_lt_of_le heta with h2 | h2
    · exact Or.inr (Or.inr (by simp [h1, h2.symm]))
    · exact Or.inl (by simp [h1, h2])
  · rcases eq_or_lt_of_le hlam with h1 | h1
    · exact Or.inr (Or.inr (by simp [h1.symm, h2]))
    · exact Or.inr (Or.inl (by simp [h1, h2]))

/-- Characterization of `i ∈ activeLambda z ∪ biactiveSet z` at a feasible point. -/
theorem IsComplementarity.mem_activeLambda_union_biactive_iff {z : MPCCPoint nx nLam}
    (hc : IsComplementarity z.2.1 z.2.2) (i : Fin nLam) :
    i ∈ activeLambda z ∪ biactiveSet z ↔ z.2.1 i = 0 := by
  simp only [Finset.mem_union, mem_activeLambda_iff, mem_biactiveSet_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h
    rcases eq_or_lt_of_le (hc i).2.1 with h0 | hpos
    · exact Or.inr ⟨h, h0.symm⟩
    · exact Or.inl ⟨h, hpos⟩

/-- Characterization of `i ∈ activeEta z ∪ biactiveSet z` at a feasible point. -/
theorem IsComplementarity.mem_activeEta_union_biactive_iff {z : MPCCPoint nx nLam}
    (hc : IsComplementarity z.2.1 z.2.2) (i : Fin nLam) :
    i ∈ activeEta z ∪ biactiveSet z ↔ z.2.2 i = 0 := by
  simp only [Finset.mem_union, mem_activeEta_iff, mem_biactiveSet_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
  · intro h
    rcases eq_or_lt_of_le (hc i).1 with h0 | hpos
    · exact Or.inr ⟨h0.symm, h⟩
    · exact Or.inl ⟨hpos, h⟩

end IndexSets

namespace MPCCProblem

section Stationarity
variable {nx nLam nh : ℕ}

/-- Weak stationarity of a feasible point `z` for `P`: existence of multipliers `(u, v, w)`
satisfying `∇_z J(z) + u^T ∇_z h(z) - v^T ∇_z λ - w^T ∇_z η = 0` with `w_i = 0` on `I_λ(z)` and
`v_i = 0` on `I_η(z)`. -/
@[expose] def IsWeaklyStationary (P : MPCCProblem nx nLam nh) (z : MPCCPoint nx nLam) : Prop :=
  P.IsFeasible z ∧
    DifferentiableAt ℝ P.J z ∧
    (∀ j : Fin nh, DifferentiableAt ℝ (fun y ↦ P.h y j) z) ∧
    ∃ (u : EuclideanSpace ℝ (Fin nh)) (v w : EuclideanSpace ℝ (Fin nLam)),
      fderiv ℝ P.J z + (∑ j : Fin nh, u j • fderiv ℝ (fun y ↦ P.h y j) z) -
        (∑ i : Fin nLam, v i • projLamCoord i) - (∑ i : Fin nLam, w i • projEtaCoord i) = 0 ∧
      (∀ i ∈ activeLambda z, w i = 0) ∧
      (∀ i ∈ activeEta z, v i = 0)

/-- Clarke stationarity of `z` for `P`: weak stationarity with `v_i w_i ≥ 0` on `I_{λη}(z)`. -/
@[expose] def IsClarkeStationary (P : MPCCProblem nx nLam nh) (z : MPCCPoint nx nLam) : Prop :=
  P.IsFeasible z ∧
    DifferentiableAt ℝ P.J z ∧
    (∀ j : Fin nh, DifferentiableAt ℝ (fun y ↦ P.h y j) z) ∧
    ∃ (u : EuclideanSpace ℝ (Fin nh)) (v w : EuclideanSpace ℝ (Fin nLam)),
      fderiv ℝ P.J z + (∑ j : Fin nh, u j • fderiv ℝ (fun y ↦ P.h y j) z) -
        (∑ i : Fin nLam, v i • projLamCoord i) - (∑ i : Fin nLam, w i • projEtaCoord i) = 0 ∧
      (∀ i ∈ activeLambda z, w i = 0) ∧
      (∀ i ∈ activeEta z, v i = 0) ∧
      (∀ i ∈ biactiveSet z, 0 ≤ v i * w i)

/-- Strong stationarity of `z` for `P`: weak stationarity with `v_i ≥ 0` and `w_i ≥ 0` on
`I_{λη}(z)`. -/
@[expose] def IsStronglyStationary (P : MPCCProblem nx nLam nh) (z : MPCCPoint nx nLam) : Prop :=
  P.IsFeasible z ∧
    DifferentiableAt ℝ P.J z ∧
    (∀ j : Fin nh, DifferentiableAt ℝ (fun y ↦ P.h y j) z) ∧
    ∃ (u : EuclideanSpace ℝ (Fin nh)) (v w : EuclideanSpace ℝ (Fin nLam)),
      fderiv ℝ P.J z + (∑ j : Fin nh, u j • fderiv ℝ (fun y ↦ P.h y j) z) -
        (∑ i : Fin nLam, v i • projLamCoord i) - (∑ i : Fin nLam, w i • projEtaCoord i) = 0 ∧
      (∀ i ∈ activeLambda z, w i = 0) ∧
      (∀ i ∈ activeEta z, v i = 0) ∧
      (∀ i ∈ biactiveSet z, 0 ≤ v i ∧ 0 ≤ w i)

/-- Upper-level strict complementarity (ULSC) at `z`: existence of weak-stationarity multipliers
with `v_i w_i ≠ 0` for all `i ∈ I_{λη}(z)`. -/
@[expose] def HasULSC (P : MPCCProblem nx nLam nh) (z : MPCCPoint nx nLam) : Prop :=
  P.IsFeasible z ∧
    DifferentiableAt ℝ P.J z ∧
    (∀ j : Fin nh, DifferentiableAt ℝ (fun y ↦ P.h y j) z) ∧
    ∃ (u : EuclideanSpace ℝ (Fin nh)) (v w : EuclideanSpace ℝ (Fin nLam)),
      fderiv ℝ P.J z + (∑ j : Fin nh, u j • fderiv ℝ (fun y ↦ P.h y j) z) -
        (∑ i : Fin nLam, v i • projLamCoord i) - (∑ i : Fin nLam, w i • projEtaCoord i) = 0 ∧
      (∀ i ∈ activeLambda z, w i = 0) ∧
      (∀ i ∈ activeEta z, v i = 0) ∧
      (∀ i ∈ biactiveSet z, v i * w i ≠ 0)

/-- MPCC linear independence constraint qualification (MPCC-LICQ) at `z`. -/
@[expose] def HasMPCCLICQ (P : MPCCProblem nx nLam nh) (z : MPCCPoint nx nLam) : Prop :=
  LinearIndependent ℝ
    (Sum.elim (fun j : Fin nh ↦ fderiv ℝ (fun y ↦ P.h y j) z)
      (Sum.elim
        (fun i : {i : Fin nLam // i ∈ activeLambda z ∪ biactiveSet z} ↦
          (projLamCoord i.1 : StrongDual ℝ (MPCCPoint nx nLam)))
        (fun i : {i : Fin nLam // i ∈ activeEta z ∪ biactiveSet z} ↦
          (projEtaCoord i.1 : StrongDual ℝ (MPCCPoint nx nLam)))))

theorem isWeaklyStationary_def (P : MPCCProblem nx nLam nh) (z : MPCCPoint nx nLam) :
    P.IsWeaklyStationary z = (P.IsFeasible z ∧
      DifferentiableAt ℝ P.J z ∧
      (∀ j : Fin nh, DifferentiableAt ℝ (fun y ↦ P.h y j) z) ∧
      ∃ (u : EuclideanSpace ℝ (Fin nh)) (v w : EuclideanSpace ℝ (Fin nLam)),
        fderiv ℝ P.J z + (∑ j : Fin nh, u j • fderiv ℝ (fun y ↦ P.h y j) z) -
          (∑ i : Fin nLam, v i • projLamCoord i) - (∑ i : Fin nLam, w i • projEtaCoord i) = 0 ∧
        (∀ i ∈ activeLambda z, w i = 0) ∧
        (∀ i ∈ activeEta z, v i = 0)) := rfl

theorem isClarkeStationary_def (P : MPCCProblem nx nLam nh) (z : MPCCPoint nx nLam) :
    P.IsClarkeStationary z = (P.IsFeasible z ∧
      DifferentiableAt ℝ P.J z ∧
      (∀ j : Fin nh, DifferentiableAt ℝ (fun y ↦ P.h y j) z) ∧
      ∃ (u : EuclideanSpace ℝ (Fin nh)) (v w : EuclideanSpace ℝ (Fin nLam)),
        fderiv ℝ P.J z + (∑ j : Fin nh, u j • fderiv ℝ (fun y ↦ P.h y j) z) -
          (∑ i : Fin nLam, v i • projLamCoord i) - (∑ i : Fin nLam, w i • projEtaCoord i) = 0 ∧
        (∀ i ∈ activeLambda z, w i = 0) ∧
        (∀ i ∈ activeEta z, v i = 0) ∧
        (∀ i ∈ biactiveSet z, 0 ≤ v i * w i)) := rfl

theorem isStronglyStationary_def (P : MPCCProblem nx nLam nh) (z : MPCCPoint nx nLam) :
    P.IsStronglyStationary z = (P.IsFeasible z ∧
      DifferentiableAt ℝ P.J z ∧
      (∀ j : Fin nh, DifferentiableAt ℝ (fun y ↦ P.h y j) z) ∧
      ∃ (u : EuclideanSpace ℝ (Fin nh)) (v w : EuclideanSpace ℝ (Fin nLam)),
        fderiv ℝ P.J z + (∑ j : Fin nh, u j • fderiv ℝ (fun y ↦ P.h y j) z) -
          (∑ i : Fin nLam, v i • projLamCoord i) - (∑ i : Fin nLam, w i • projEtaCoord i) = 0 ∧
        (∀ i ∈ activeLambda z, w i = 0) ∧
        (∀ i ∈ activeEta z, v i = 0) ∧
        (∀ i ∈ biactiveSet z, 0 ≤ v i ∧ 0 ≤ w i)) := rfl

theorem hasULSC_def (P : MPCCProblem nx nLam nh) (z : MPCCPoint nx nLam) :
    P.HasULSC z = (P.IsFeasible z ∧
      DifferentiableAt ℝ P.J z ∧
      (∀ j : Fin nh, DifferentiableAt ℝ (fun y ↦ P.h y j) z) ∧
      ∃ (u : EuclideanSpace ℝ (Fin nh)) (v w : EuclideanSpace ℝ (Fin nLam)),
        fderiv ℝ P.J z + (∑ j : Fin nh, u j • fderiv ℝ (fun y ↦ P.h y j) z) -
          (∑ i : Fin nLam, v i • projLamCoord i) - (∑ i : Fin nLam, w i • projEtaCoord i) = 0 ∧
        (∀ i ∈ activeLambda z, w i = 0) ∧
        (∀ i ∈ activeEta z, v i = 0) ∧
        (∀ i ∈ biactiveSet z, v i * w i ≠ 0)) := rfl

theorem hasMPCCLICQ_def (P : MPCCProblem nx nLam nh) (z : MPCCPoint nx nLam) :
    P.HasMPCCLICQ z = LinearIndependent ℝ
      (Sum.elim (fun j : Fin nh ↦ fderiv ℝ (fun y ↦ P.h y j) z)
        (Sum.elim
          (fun i : {i : Fin nLam // i ∈ activeLambda z ∪ biactiveSet z} ↦
            (projLamCoord i.1 : StrongDual ℝ (MPCCPoint nx nLam)))
          (fun i : {i : Fin nLam // i ∈ activeEta z ∪ biactiveSet z} ↦
            (projEtaCoord i.1 : StrongDual ℝ (MPCCPoint nx nLam))))) := rfl

/-- Strong stationarity implies Clarke stationarity. -/
theorem IsStronglyStationary.isClarkeStationary {P : MPCCProblem nx nLam nh} {z : MPCCPoint nx nLam}
    (hs : P.IsStronglyStationary z) : P.IsClarkeStationary z := by
  rcases hs with ⟨hf, hJ, hh, u, v, w, hstat, hw, hv, hbi⟩
  exact ⟨hf, hJ, hh, u, v, w, hstat, hw, hv, fun i hi ↦ mul_nonneg (hbi i hi).1 (hbi i hi).2⟩

/-- Clarke stationarity implies weak stationarity. -/
theorem IsClarkeStationary.isWeaklyStationary {P : MPCCProblem nx nLam nh} {z : MPCCPoint nx nLam}
    (hc : P.IsClarkeStationary z) : P.IsWeaklyStationary z := by
  rcases hc with ⟨hf, hJ, hh, u, v, w, hstat, hw, hv, _⟩
  exact ⟨hf, hJ, hh, u, v, w, hstat, hw, hv⟩

/-- Under MPCC-LICQ, weak-stationarity multipliers `(u, v, w)` are unique. -/
theorem HasMPCCLICQ.unique_multipliers {P : MPCCProblem nx nLam nh} {z : MPCCPoint nx nLam}
    (hf : P.IsFeasible z) (hlicq : P.HasMPCCLICQ z)
    {u₁ u₂ : EuclideanSpace ℝ (Fin nh)} {v₁ v₂ w₁ w₂ : EuclideanSpace ℝ (Fin nLam)}
    (hstat₁ : fderiv ℝ P.J z + (∑ j : Fin nh, u₁ j • fderiv ℝ (fun y ↦ P.h y j) z) -
      (∑ i : Fin nLam, v₁ i • projLamCoord i) - (∑ i : Fin nLam, w₁ i • projEtaCoord i) = 0)
    (hw₁ : ∀ i ∈ activeLambda z, w₁ i = 0) (hv₁ : ∀ i ∈ activeEta z, v₁ i = 0)
    (hstat₂ : fderiv ℝ P.J z + (∑ j : Fin nh, u₂ j • fderiv ℝ (fun y ↦ P.h y j) z) -
      (∑ i : Fin nLam, v₂ i • projLamCoord i) - (∑ i : Fin nLam, w₂ i • projEtaCoord i) = 0)
    (hw₂ : ∀ i ∈ activeLambda z, w₂ i = 0) (hv₂ : ∀ i ∈ activeEta z, v₂ i = 0) :
    u₁ = u₂ ∧ v₁ = v₂ ∧ w₁ = w₂ := by
  classical
  have hdiff : (∑ j : Fin nh, (u₁ j - u₂ j) • fderiv ℝ (fun y ↦ P.h y j) z) +
      (∑ i : Fin nLam, (v₂ i - v₁ i) • projLamCoord i) +
      (∑ i : Fin nLam, (w₂ i - w₁ i) • projEtaCoord i) = 0 := by
    have hsub := congrArg₂ (· - ·) hstat₁ hstat₂
    simp only [sub_self, sub_smul, Finset.sum_sub_distrib] at hsub ⊢
    abel_nf at hsub ⊢
    exact hsub
  have hv_act : ∀ i : Fin nLam, i ∉ activeLambda z ∪ biactiveSet z → v₂ i - v₁ i = 0 := by
    intro i hi
    rcases hf.2.mem_active_or_biactive i with h1 | h2 | h3
    · exact absurd (Finset.mem_union_left _ h1) hi
    · simp [hv₁ i h2, hv₂ i h2]
    · exact absurd (Finset.mem_union_right _ h3) hi
  have hw_act : ∀ i : Fin nLam, i ∉ activeEta z ∪ biactiveSet z → w₂ i - w₁ i = 0 := by
    intro i hi
    rcases hf.2.mem_active_or_biactive i with h1 | h2 | h3
    · simp [hw₁ i h1, hw₂ i h1]
    · exact absurd (Finset.mem_union_left _ h2) hi
    · exact absurd (Finset.mem_union_right _ h3) hi
  let c : Fin nh ⊕
      ({i : Fin nLam // i ∈ activeLambda z ∪ biactiveSet z} ⊕
        {i : Fin nLam // i ∈ activeEta z ∪ biactiveSet z}) → ℝ :=
    Sum.elim (fun j ↦ u₁ j - u₂ j)
      (Sum.elim (fun i ↦ v₂ i.1 - v₁ i.1) (fun i ↦ w₂ i.1 - w₁ i.1))
  have hsum_zero : ∑ k, c k •
      (Sum.elim (fun j : Fin nh ↦ fderiv ℝ (fun y ↦ P.h y j) z)
        (Sum.elim
          (fun i : {i : Fin nLam // i ∈ activeLambda z ∪ biactiveSet z} ↦
            (projLamCoord i.1 : StrongDual ℝ (MPCCPoint nx nLam)))
          (fun i : {i : Fin nLam // i ∈ activeEta z ∪ biactiveSet z} ↦
            (projEtaCoord i.1 : StrongDual ℝ (MPCCPoint nx nLam))))) k = 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [c, Sum.elim_inl, Sum.elim_inr]
    have hv_sub : (∑ i : {i : Fin nLam // i ∈ activeLambda z ∪ biactiveSet z},
        (v₂ i.1 - v₁ i.1) • (projLamCoord i.1 : StrongDual ℝ (MPCCPoint nx nLam))) =
        ∑ i : Fin nLam, (v₂ i - v₁ i) • projLamCoord i := by
      rw [Finset.sum_coe_sort (activeLambda z ∪ biactiveSet z)
        (fun i ↦ (v₂ i - v₁ i) • projLamCoord i)]
      exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by rw [hv_act i hi, zero_smul]
    have hw_sub : (∑ i : {i : Fin nLam // i ∈ activeEta z ∪ biactiveSet z},
        (w₂ i.1 - w₁ i.1) • (projEtaCoord i.1 : StrongDual ℝ (MPCCPoint nx nLam))) =
        ∑ i : Fin nLam, (w₂ i - w₁ i) • projEtaCoord i := by
      rw [Finset.sum_coe_sort (activeEta z ∪ biactiveSet z)
        (fun i ↦ (w₂ i - w₁ i) • projEtaCoord i)]
      exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by rw [hw_act i hi, zero_smul]
    rw [hv_sub, hw_sub, ← add_assoc]
    exact hdiff
  have hc_zero := Fintype.linearIndependent_iff.mp hlicq c hsum_zero
  refine ⟨?_, ?_, ?_⟩
  · ext j
    have h0 : c (Sum.inl j) = 0 := hc_zero (Sum.inl j)
    exact sub_eq_zero.mp h0
  · ext i
    by_cases hi : i ∈ activeLambda z ∪ biactiveSet z
    · have h0 : c (Sum.inr (Sum.inl ⟨i, hi⟩)) = 0 := hc_zero (Sum.inr (Sum.inl ⟨i, hi⟩))
      exact (sub_eq_zero.mp h0).symm
    · exact (sub_eq_zero.mp (hv_act i hi)).symm
  · ext i
    by_cases hi : i ∈ activeEta z ∪ biactiveSet z
    · have h0 : c (Sum.inr (Sum.inr ⟨i, hi⟩)) = 0 := hc_zero (Sum.inr (Sum.inr ⟨i, hi⟩))
      exact (sub_eq_zero.mp h0).symm
    · exact (sub_eq_zero.mp (hw_act i hi)).symm

end Stationarity

end MPCCProblem

/-! ### 3. D-Gap Function and Gap Penalty Reformulation -/

/-- The building-block function `φ^c(λ, η) = (1 / (2c)) (‖η‖² - ‖max(0, η - cλ)‖²)`. -/
@[expose]
noncomputable def phiElement {nLam : ℕ} (c : ℝ) (lam eta : EuclideanSpace ℝ (Fin nLam)) : ℝ :=
  (1 / (2 * c)) * (‖eta‖ ^ 2 - ∑ i : Fin nLam, (max (0 : ℝ) (eta i - c * lam i)) ^ 2)

/-- The D-gap function `φ^{ab}(λ, η) = φ^a(λ, η) - φ^b(λ, η)` for `0 < a < b`. -/
@[expose] noncomputable def dGap {nLam : ℕ} (a b : ℝ) (lam eta : EuclideanSpace ℝ (Fin nLam)) : ℝ :=
  phiElement a lam eta - phiElement b lam eta

/-- The scalar D-gap function `δ^{ab}(λ_i, η_i)`. -/
@[expose] noncomputable def scalarDGap (a b x y : ℝ) : ℝ :=
  ((b - a) / (2 * a * b)) * y ^ 2 - (1 / (2 * a)) * (max (0 : ℝ) (y - a * x)) ^ 2 +
    (1 / (2 * b)) * (max (0 : ℝ) (y - b * x)) ^ 2

theorem phiElement_def {nLam : ℕ} (c : ℝ) (lam eta : EuclideanSpace ℝ (Fin nLam)) :
    phiElement c lam eta =
      (1 / (2 * c)) * (‖eta‖ ^ 2 - ∑ i : Fin nLam, (max (0 : ℝ) (eta i - c * lam i)) ^ 2) := rfl

theorem dGap_def {nLam : ℕ} (a b : ℝ) (lam eta : EuclideanSpace ℝ (Fin nLam)) :
    dGap a b lam eta = phiElement a lam eta - phiElement b lam eta := rfl

theorem scalarDGap_def (a b x y : ℝ) :
    scalarDGap a b x y =
      ((b - a) / (2 * a * b)) * y ^ 2 - (1 / (2 * a)) * (max (0 : ℝ) (y - a * x)) ^ 2 +
        (1 / (2 * b)) * (max (0 : ℝ) (y - b * x)) ^ 2 := rfl

namespace MPCCProblem

section GapPenalty
variable {nx nLam nh : ℕ}

/-- The parameterized nonlinear program `P_{gap}(μ)` minimizing `J(z) + μ φ^{ab}(λ, η)`
subject to `h(z) = 0`. -/
@[expose] noncomputable def gapPenaltyNLP (P : MPCCProblem nx nLam nh) (a b μ : ℝ) :
    Optimization.NonlinearProgram (MPCCPoint nx nLam) (Fin nh) Empty where
  obj := fun z ↦ P.J z + μ * dGap a b z.2.1 z.2.2
  eqCon := fun j z ↦ P.h z j
  ineqCon := Empty.elim

theorem gapPenaltyNLP_def (P : MPCCProblem nx nLam nh) (a b μ : ℝ) :
    P.gapPenaltyNLP a b μ =
      { obj := fun z ↦ P.J z + μ * dGap a b z.2.1 z.2.2
        eqCon := fun j z ↦ P.h z j
        ineqCon := Empty.elim } := rfl

@[simp, grind =] theorem gapPenaltyNLP_obj (P : MPCCProblem nx nLam nh) (a b μ : ℝ)
    (z : MPCCPoint nx nLam) :
    (P.gapPenaltyNLP a b μ).obj z = P.J z + μ * dGap a b z.2.1 z.2.2 := rfl

@[simp, grind =] theorem gapPenaltyNLP_eqCon (P : MPCCProblem nx nLam nh) (a b μ : ℝ)
    (j : Fin nh) (z : MPCCPoint nx nLam) :
    (P.gapPenaltyNLP a b μ).eqCon j z = P.h z j := rfl

/-- `z` is a stationary point of `P_{gap}(μ)` if it is the primal part of a KKT point of
`P.gapPenaltyNLP a b μ`. -/
@[expose]
def IsGapStationary (P : MPCCProblem nx nLam nh) (a b μ : ℝ) (z : MPCCPoint nx nLam) : Prop :=
  DifferentiableAt ℝ (fun y ↦ P.J y + μ * dGap a b y.2.1 y.2.2) z ∧
  (∀ j : Fin nh, DifferentiableAt ℝ (fun y ↦ P.h y j) z) ∧
  ∃ u : Fin nh → ℝ, (P.gapPenaltyNLP a b μ).IsKKTPoint z u Empty.elim

theorem isGapStationary_def (P : MPCCProblem nx nLam nh) (a b μ : ℝ) (z : MPCCPoint nx nLam) :
    P.IsGapStationary a b μ z =
      (DifferentiableAt ℝ (fun y ↦ P.J y + μ * dGap a b y.2.1 y.2.2) z ∧
      (∀ j : Fin nh, DifferentiableAt ℝ (fun y ↦ P.h y j) z) ∧
      ∃ u : Fin nh → ℝ, (P.gapPenaltyNLP a b μ).IsKKTPoint z u Empty.elim) := rfl

/-- Characterization of `IsGapStationary` using the paper's positive-multiplier convention
`∇_z J(z) + u^T ∇_z h(z) + μ ∇_z φ^{ab}(z) = 0`. -/
theorem isGapStationary_iff_fderiv (P : MPCCProblem nx nLam nh) (a b μ : ℝ)
    (z : MPCCPoint nx nLam) :
    P.IsGapStationary a b μ z ↔ P.h z = 0 ∧
      DifferentiableAt ℝ (fun y ↦ P.J y + μ * dGap a b y.2.1 y.2.2) z ∧
      (∀ j : Fin nh, DifferentiableAt ℝ (fun y ↦ P.h y j) z) ∧
      ∃ u : EuclideanSpace ℝ (Fin nh),
        fderiv ℝ (fun y ↦ P.J y + μ * dGap a b y.2.1 y.2.2) z +
          (∑ j : Fin nh, u j • fderiv ℝ (fun y ↦ P.h y j) z) = 0 := by
  have hobj : (P.gapPenaltyNLP a b μ).obj = fun y ↦ P.J y + μ * dGap a b y.2.1 y.2.2 := rfl
  have heq : ∀ j, (P.gapPenaltyNLP a b μ).eqCon j = fun y ↦ P.h y j := fun _ ↦ rfl
  constructor
  · rintro ⟨hobjd, hhd, u₀, hfeas, _, _, hstat⟩
    rw [hobj] at hstat
    simp only [heq, Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at hstat
    refine ⟨?_, hobjd, hhd, WithLp.toLp 2 (-u₀), ?_⟩
    · ext j; exact hfeas.1 j
    · simpa [sub_eq_add_neg, neg_smul, Finset.sum_neg_distrib] using hstat
  · rintro ⟨hh, hobjd, hhd, u, hstat⟩
    refine ⟨hobjd, hhd, -u.ofLp,
      ⟨fun j ↦ by simpa using congr_fun (congrArg WithLp.ofLp hh) j,
        fun j ↦ j.elim⟩, fun j ↦ j.elim, fun j ↦ j.elim, ?_⟩
    rw [hobj]
    simp only [heq, Finset.univ_eq_empty, Finset.sum_empty, sub_zero, Pi.neg_apply]
    simpa [sub_eq_add_neg, neg_smul, Finset.sum_neg_distrib] using hstat

end GapPenalty

end MPCCProblem

/-! ### 4. First- and Second-Order Directional Derivatives and Regularity Classes -/

section DirectionalDerivatives
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `v` is the first-order one-sided directional derivative
`D(f(x); d) = lim_{t ↓ 0} (f(x+td)-f(x))/t`. -/
@[expose] def HasFirstDirDeriv (f : E → ℝ) (x d : E) (v : ℝ) : Prop :=
  Tendsto (fun t : ℝ ↦ (f (x + t • d) - f x) / t) (𝓝[>] 0) (𝓝 v)

/-- Value of the first-order directional derivative `D(f(x); d)` when it exists. -/
@[expose] noncomputable def firstDirDeriv (f : E → ℝ) (x d : E) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun t : ℝ ↦ (f (x + t • d) - f x) / t)

/-- `w` is the second-order parabolic directional derivative
`D^2(f(x); d, p) = lim_{t ↓ 0} (f(x + td + t^2 p) - f(x) - t D(f(x); d)) / t^2`. -/
@[expose] def HasSecondDirDeriv (f : E → ℝ) (x d p : E) (w : ℝ) : Prop :=
  ∃ v : ℝ, HasFirstDirDeriv f x d v ∧
    Tendsto (fun t : ℝ ↦ (f (x + t • d + (t ^ 2) • p) - f x - t * v) / t ^ 2) (𝓝[>] 0) (𝓝 w)

/-- Value of the second-order parabolic directional derivative `D^2(f(x); d, p)` when it exists. -/
@[expose] noncomputable def secondDirDeriv (f : E → ℝ) (x d p : E) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ))
    (fun t : ℝ ↦ (f (x + t • d + (t ^ 2) • p) - f x - t * firstDirDeriv f x d) / t ^ 2)

theorem hasFirstDirDeriv_def (f : E → ℝ) (x d : E) (v : ℝ) :
    HasFirstDirDeriv f x d v =
      Tendsto (fun t : ℝ ↦ (f (x + t • d) - f x) / t) (𝓝[>] 0) (𝓝 v) := rfl

theorem firstDirDeriv_def (f : E → ℝ) (x d : E) :
    firstDirDeriv f x d =
      limUnder (𝓝[>] (0 : ℝ)) (fun t : ℝ ↦ (f (x + t • d) - f x) / t) := rfl

theorem hasSecondDirDeriv_def (f : E → ℝ) (x d p : E) (w : ℝ) :
    HasSecondDirDeriv f x d p w = (∃ v : ℝ, HasFirstDirDeriv f x d v ∧
      Tendsto (fun t : ℝ ↦ (f (x + t • d + (t ^ 2) • p) - f x - t * v) / t ^ 2)
        (𝓝[>] 0) (𝓝 w)) := rfl

theorem secondDirDeriv_def (f : E → ℝ) (x d p : E) :
    secondDirDeriv f x d p = limUnder (𝓝[>] (0 : ℝ))
      (fun t : ℝ ↦ (f (x + t • d + (t ^ 2) • p) - f x - t * firstDirDeriv f x d) / t ^ 2) := rfl

theorem HasFirstDirDeriv.firstDirDeriv_eq {f : E → ℝ} {x d : E} {v : ℝ}
    (h : HasFirstDirDeriv f x d v) : firstDirDeriv f x d = v :=
  h.limUnder_eq

theorem HasFirstDirDeriv.unique {f : E → ℝ} {x d : E} {v₁ v₂ : ℝ}
    (h₁ : HasFirstDirDeriv f x d v₁) (h₂ : HasFirstDirDeriv f x d v₂) : v₁ = v₂ :=
  tendsto_nhds_unique h₁ h₂

theorem HasSecondDirDeriv.secondDirDeriv_eq {f : E → ℝ} {x d p : E} {w : ℝ}
    (h : HasSecondDirDeriv f x d p w) : secondDirDeriv f x d p = w := by
  rcases h with ⟨v, hv, hw⟩
  rw [secondDirDeriv, hv.firstDirDeriv_eq]
  exact hw.limUnder_eq

theorem HasSecondDirDeriv.unique {f : E → ℝ} {x d p : E} {w₁ w₂ : ℝ}
    (h₁ : HasSecondDirDeriv f x d p w₁) (h₂ : HasSecondDirDeriv f x d p w₂) : w₁ = w₂ :=
  h₁.secondDirDeriv_eq.symm.trans h₂.secondDirDeriv_eq

/-- Critical cone `C(x) = {d | ∇_x h(x) d = 0}` for an equality-constrained program. -/
@[expose]
noncomputable def criticalCone {m : ℕ} (h : E → EuclideanSpace ℝ (Fin m)) (x : E) : Set E :=
  {d | DifferentiableAt ℝ h x ∧ fderiv ℝ h x d = 0}

theorem criticalCone_def {m : ℕ} (h : E → EuclideanSpace ℝ (Fin m)) (x : E) :
    criticalCone h x = {d | DifferentiableAt ℝ h x ∧ fderiv ℝ h x d = 0} := rfl

@[simp, grind =] theorem mem_criticalCone_iff {m : ℕ} (h : E → EuclideanSpace ℝ (Fin m))
    (x d : E) : d ∈ criticalCone h x ↔ DifferentiableAt ℝ h x ∧ fderiv ℝ h x d = 0 := Iff.rfl

/-- `IsLC1 f`: `f` is Fréchet differentiable everywhere with locally Lipschitz Fréchet
derivative. -/
@[expose] def IsLC1 (f : E → F) : Prop :=
  Differentiable ℝ f ∧ LocallyLipschitz (fderiv ℝ f)

/-- `IsLC2 f`: `f` is `C^2` with locally Lipschitz second Fréchet derivative. -/
@[expose] def IsLC2 (f : E → F) : Prop :=
  ContDiff ℝ 2 f ∧ LocallyLipschitz (fderiv ℝ (fderiv ℝ f))

theorem isLC1_def (f : E → F) :
    IsLC1 f = (Differentiable ℝ f ∧ LocallyLipschitz (fderiv ℝ f)) := rfl

theorem isLC2_def (f : E → F) :
    IsLC2 f = (ContDiff ℝ 2 f ∧ LocallyLipschitz (fderiv ℝ (fderiv ℝ f))) := rfl

/-- Globally Lipschitz Fréchet derivative implies `IsLC1`. -/
theorem IsLC1.of_lipschitzWith {f : E → F} (hdiff : Differentiable ℝ f) {L : ℝ≥0}
    (hlip : LipschitzWith L (fderiv ℝ f)) : IsLC1 f :=
  ⟨hdiff, hlip.locallyLipschitz⟩

/-- Every `IsLC2` function is `IsLC1`. -/
theorem IsLC2.isLC1 {f : E → F} (hf : IsLC2 f) : IsLC1 f := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.1.fderiv_right (m := 1) le_rfl
  exact ⟨hf.1.differentiable (by decide), ContDiff.locallyLipschitz h1⟩

end DirectionalDerivatives

end Papers.arxiv_2503_05181
