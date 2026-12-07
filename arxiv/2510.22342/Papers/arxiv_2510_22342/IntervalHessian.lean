module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishan Kumar, Ashutosh Sharma, Gauransh
   Dingwani, Nikhil Gupta, Vaishnavi Gupta, Ishan Bajaj, "INTHOP: A Second-Order Globally
   Convergent Method for Nonconvex Optimization", arXiv:2510.22342 (v4),
   https://arxiv.org/abs/2510.22342. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.IntervalArithmetic.IntervalMatrix.EigenvalueBounds
public import PaperLib.Optimization.NonlinearProgramming.AlphaBB.Basic
public import PaperLib.Optimization.NonlinearProgramming.AlphaBB.RegularizedNewton

import PaperLib.LinearAlgebra.Matrix.SymmetricPerron
import PaperLib.Optimization.NonlinearProgramming.AlphaBB.Convexity
import TauCeti.Analysis.Calculus.Gradient

/-!
# Interval Hessian Enclosures and Spectral Lower-Bound Methods for INTHOP

Interval-matrix enclosures of Euclidean Hessians on closed hyperboxes, the tight united interval
Hessian obtained by entrywise box minimization and maximization, spectral eigenvalue lower-bound
estimators (approximate Gershgorin, Deif–Rohn modified-midpoint `E`-matrix, and Mori–Kokame) for
computing the `αBB` convexification shift `α`, uniform convexity and regularized-Newton positive
definiteness guarantees, compact-set boundedness of `α`, and the complete two-variable Beale
illustrative example. All proofs rely only on standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_22342.IsIntervalHessianOn`,
  `Papers.arxiv_2510_22342.unitedIntervalHessian`:
  interval Hessian enclosure predicate on `Optimization.closedBox l u` and tight entrywise
  infimum/supremum interval Hessian for `C²` objectives, with symmetry, minimality among all
  interval enclosures, and uniform entry bounds over compact supersets.
- `Papers.arxiv_2510_22342.alphaFromLowerBound`,
  `Papers.arxiv_2510_22342.ggnEigenLowerBound`,
  `Papers.arxiv_2510_22342.emEigenLowerBound`,
  `Papers.arxiv_2510_22342.emDiagEigenLowerBound`,
  `Papers.arxiv_2510_22342.emRadEigenLowerBound`,
  `Papers.arxiv_2510_22342.mkEigenLowerBound`:
  the shift formula `max 0 (-λ_min / 2)` and the GGN, general/diagonal/full-radius `E`-matrix, and
  Mori–Kokame interval eigenvalue lower bounds.
- `Papers.arxiv_2510_22342.AlphaMethod`,
  `Papers.arxiv_2510_22342.computeIntervalEigenLower`,
  `Papers.arxiv_2510_22342.computeIntervalAlpha`,
  `Papers.arxiv_2510_22342.computeIntervalEigenLower_le_minEigenvalue`,
  `Papers.arxiv_2510_22342.convexOn_alphaBBUniform_of_computeIntervalAlpha`,
  `Papers.arxiv_2510_22342.posDef_alphaBBRegHessian_of_computeIntervalAlpha`,
  `Papers.arxiv_2510_22342.computeIntervalAlpha_le_of_entry_bound`:
  unified method dispatch and universal spectral lower-bound, underestimator convexity, damped
  Hessian positive definiteness, and linear-in-`M` growth bounds.
- `Papers.arxiv_2510_22342.bealeObj`,
  `Papers.arxiv_2510_22342.bealeGaolIntHess`,
  `Papers.arxiv_2510_22342.bealeExactIntHess`,
  `Papers.arxiv_2510_22342.unitedIntervalHessian_bealeObj`:
  Beale's two-variable test function, its exact second partial derivatives, certified enclosures on
  `[0, 2]²`, exactness of `bealeExactIntHess` as the united interval Hessian, and tight certified
  numerical intervals for GGN (`-860`), EM (`E = diag(ΔA)` and `E = ΔA`), and MK.

## Source correspondence

From `Version1.tex` (`arXiv:2510.22342v4`, L292–393):
- `Section 3.2` (L292–335): interval Hessian enclosures (`IsIntervalHessianOn`),
  entrywise global min/max united interval Hessian (`unitedIntervalHessian`), Beale's objective
  `Eq. (3.16)` (`bealeObj`) and exact second partials (L309–311), Gaol enclosure
  `Eq. (3.17)` (`bealeGaolIntHess`), exact enclosure `Eq. (3.18)`
  (`bealeExactIntHess`, `unitedIntervalHessian_bealeObj`), and shift formula `Eq. (3.19)`
  (`alphaFromLowerBound`).
- `Section 3.3` (L336–393): GGN lower bound `Eq. (3.20)` (`ggnEigenLowerBound`),
  Deif–Rohn `E`-matrix lower bound `Eq. (3.21)` (`emEigenLowerBound`,
  `emDiagEigenLowerBound`, `emRadEigenLowerBound`), Mori–Kokame lower bound
  `Eq. (3.22)` (`mkEigenLowerBound`), and Beale numerical evaluations (L344, L384, L393).

## Formalization Notes

In `Version1.tex` L384, the text states that `E` is taken equal to the full
radius matrix `ΔA` (`emRadEigenLowerBound`), which evaluates to approximately `-2058.15` on
`Eq. (3.17)` and `-2002.48` on `Eq. (3.18)`, whereas the printed values
`-1332.92` and `-1331.88` correspond to the diagonal-radius choice `E = diag(ΔA)`
(`emDiagEigenLowerBound`, where `Ã_M + E = A_M` and `Δ̃A + |E| = ΔA`). Both specializations are
certified sound eigenvalue lower bounds and both sets of numerical values are proved here.
-/

public section

namespace Papers.arxiv_2510_22342

open Filter InnerProductSpace Matrix NumericalAnalysis Optimization Set Topology
open scoped ContDiff NNReal RealInnerProductSpace

/-! ### 1. Interval Hessian Enclosures and the United Interval Hessian -/

section UnitedIntervalHessian

variable {n : ℕ}

/-- An interval matrix `A` is an interval Hessian enclosure of `f` on `Optimization.closedBox l u`
if `Optimization.hessianMatrix f x ∈ A` for every `x ∈ Optimization.closedBox l u`. -/
@[nolint defsWithUnderscore]
def IsIntervalHessianOn (A : IntervalMatrix (Fin n) (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (l u : Fin n → ℝ) : Prop :=
  ∀ x ∈ closedBox l u, A.mem (hessianMatrix f x)

/-- Definitional expansion of `IsIntervalHessianOn`. -/
theorem isIntervalHessianOn_def (A : IntervalMatrix (Fin n) (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (l u : Fin n → ℝ) :
    IsIntervalHessianOn A f l u = ∀ x ∈ closedBox l u, A.mem (hessianMatrix f x) := by rfl

/-- Pointwise characterization of `IsIntervalHessianOn`. -/
@[simp, grind =]
theorem isIntervalHessianOn_iff {A : IntervalMatrix (Fin n) (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {l u : Fin n → ℝ} :
    IsIntervalHessianOn A f l u ↔ ∀ x ∈ closedBox l u, A.mem (hessianMatrix f x) := Iff.rfl

/-- Interval widening preserves `IsIntervalHessianOn`. -/
theorem IsIntervalHessianOn.mono {A B : IntervalMatrix (Fin n) (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {l u : Fin n → ℝ}
    (hlo : ∀ i j, B.lo i j ≤ A.lo i j) (hhi : ∀ i j, A.hi i j ≤ B.hi i j)
    (hA : IsIntervalHessianOn A f l u) : IsIntervalHessianOn B f l u :=
  fun x hx ↦ A.mem_of_le hlo hhi (hA x hx)

/-- Restricting to a sub-box preserves `IsIntervalHessianOn`. -/
theorem IsIntervalHessianOn.mono_box {A : IntervalMatrix (Fin n) (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {l u l' u' : Fin n → ℝ}
    (hsub : closedBox l' u' ⊆ closedBox l u) (hA : IsIntervalHessianOn A f l u) :
    IsIntervalHessianOn A f l' u' :=
  fun x hx ↦ hA x (hsub hx)

private lemma continuous_hessianEntry {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (i j : Fin n) :
    Continuous (fun x ↦ hessianMatrix f x i j) := by
  have hcont : Continuous (hessianMatrix f) :=
    continuous_iff_continuousAt.mpr fun x ↦ continuousAt_hessianMatrix hf.contDiffAt
  exact ((continuous_apply j).comp (continuous_apply i)).comp hcont

private lemma isCompact_image_hessianEntry {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (l u : Fin n → ℝ) (hf : ContDiff ℝ 2 f) (i j : Fin n) :
    IsCompact ((fun x ↦ hessianMatrix f x i j) '' closedBox l u) :=
  (isCompact_closedBox l u).image (continuous_hessianEntry hf i j)

/-- The tight united interval Hessian of a `C²` objective `f` on a nonempty hyperbox
`closedBox l u`, whose `(i, j)` interval endpoints are the exact minimum and maximum of
`x ↦ hessianMatrix f x i j` over `closedBox l u`. -/
@[nolint defsWithUnderscore]
noncomputable def unitedIntervalHessian (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (l u : Fin n → ℝ) (hlu : ∀ i, l i ≤ u i) (hf : ContDiff ℝ 2 f) :
    IntervalMatrix (Fin n) (Fin n) :=
  ⟨Matrix.of fun i j ↦ sInf ((fun x ↦ hessianMatrix f x i j) '' closedBox l u),
    Matrix.of fun i j ↦ sSup ((fun x ↦ hessianMatrix f x i j) '' closedBox l u),
    fun i j ↦ by
      obtain ⟨x₀, hx₀⟩ := nonempty_closedBox hlu
      exact (csInf_le (isCompact_image_hessianEntry l u hf i j).bddBelow ⟨x₀, hx₀, rfl⟩).trans
        (le_csSup (isCompact_image_hessianEntry l u hf i j).bddAbove ⟨x₀, hx₀, rfl⟩)⟩

/-- Lower-endpoint matrix formula for `unitedIntervalHessian`. -/
theorem unitedIntervalHessian_lo_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (l u : Fin n → ℝ) (hlu : ∀ i, l i ≤ u i) (hf : ContDiff ℝ 2 f) :
    (unitedIntervalHessian f l u hlu hf).lo =
      Matrix.of fun i j ↦ sInf ((fun x ↦ hessianMatrix f x i j) '' closedBox l u) := by rfl

/-- Upper-endpoint matrix formula for `unitedIntervalHessian`. -/
theorem unitedIntervalHessian_hi_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (l u : Fin n → ℝ) (hlu : ∀ i, l i ≤ u i) (hf : ContDiff ℝ 2 f) :
    (unitedIntervalHessian f l u hlu hf).hi =
      Matrix.of fun i j ↦ sSup ((fun x ↦ hessianMatrix f x i j) '' closedBox l u) := by rfl

/-- Entrywise lower endpoint of `unitedIntervalHessian`. -/
@[simp, grind =]
theorem unitedIntervalHessian_lo_apply (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (l u : Fin n → ℝ) (hlu : ∀ i, l i ≤ u i) (hf : ContDiff ℝ 2 f) (i j : Fin n) :
    (unitedIntervalHessian f l u hlu hf).lo i j =
      sInf ((fun x ↦ hessianMatrix f x i j) '' closedBox l u) := by rfl

/-- Entrywise upper endpoint of `unitedIntervalHessian`. -/
@[simp, grind =]
theorem unitedIntervalHessian_hi_apply (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (l u : Fin n → ℝ) (hlu : ∀ i, l i ≤ u i) (hf : ContDiff ℝ 2 f) (i j : Fin n) :
    (unitedIntervalHessian f l u hlu hf).hi i j =
      sSup ((fun x ↦ hessianMatrix f x i j) '' closedBox l u) := by rfl

/-- The united interval Hessian is a valid interval Hessian enclosure on `closedBox l u`. -/
theorem unitedIntervalHessian_isIntervalHessianOn (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (l u : Fin n → ℝ) (hlu : ∀ i, l i ≤ u i) (hf : ContDiff ℝ 2 f) :
    IsIntervalHessianOn (unitedIntervalHessian f l u hlu hf) f l u := by
  intro x hx
  rw [IntervalMatrix.mem_def]
  intro i j
  exact ⟨csInf_le (isCompact_image_hessianEntry l u hf i j).bddBelow ⟨x, hx, rfl⟩,
    le_csSup (isCompact_image_hessianEntry l u hf i j).bddAbove ⟨x, hx, rfl⟩⟩

/-- The united interval Hessian of any `C²` function is symmetric. -/
theorem unitedIntervalHessian_isSymmetric (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (l u : Fin n → ℝ) (hlu : ∀ i, l i ≤ u i) (hf : ContDiff ℝ 2 f) :
    (unitedIntervalHessian f l u hlu hf).IsSymmetric := by
  have hfn : ∀ i j : Fin n,
      (fun x ↦ hessianMatrix f x j i) = (fun x ↦ hessianMatrix f x i j) := fun i j ↦ by
    ext x
    have hsym : (hessianMatrix f x).IsSymm :=
      Matrix.isHermitian_iff_isSymm.mp (isHermitian_hessianMatrix hf.contDiffAt)
    exact congrFun (congrFun hsym i) j
  rw [IntervalMatrix.isSymmetric_iff]
  refine ⟨?_, ?_⟩ <;>
  · ext i j
    simp only [Matrix.transpose_apply, unitedIntervalHessian_lo_apply,
      unitedIntervalHessian_hi_apply, hfn i j]

/-- Minimality of `unitedIntervalHessian`: every interval Hessian enclosure `B` on `closedBox l u`
entrywise contains `unitedIntervalHessian f l u hlu hf`. -/
theorem unitedIntervalHessian_le_of_isIntervalHessianOn
    {B : IntervalMatrix (Fin n) (Fin n)} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {l u : Fin n → ℝ} (hlu : ∀ i, l i ≤ u i) (hf : ContDiff ℝ 2 f)
    (hB : IsIntervalHessianOn B f l u) (i j : Fin n) :
    B.lo i j ≤ (unitedIntervalHessian f l u hlu hf).lo i j ∧
      (unitedIntervalHessian f l u hlu hf).hi i j ≤ B.hi i j := by
  have hne := (nonempty_closedBox hlu).image (fun x ↦ hessianMatrix f x i j)
  refine ⟨le_csInf hne ?_, csSup_le hne ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ((IntervalMatrix.mem_def B _).mp (hB x hx) i j).1
  · rintro _ ⟨x, hx, rfl⟩
    exact ((IntervalMatrix.mem_def B _).mp (hB x hx) i j).2

/-- Uniform entrywise boundedness of `unitedIntervalHessian` across all nonempty closed hyperboxes
contained in a fixed compact set `K`. -/
theorem exists_entry_bound_unitedIntervalHessian_of_isCompact
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) :
    ∃ M ≥ 0, ∀ (l u : Fin n → ℝ) (hlu : ∀ i, l i ≤ u i),
      closedBox l u ⊆ K → ∀ i j,
        -M ≤ (unitedIntervalHessian f l u hlu hf).lo i j ∧
          (unitedIntervalHessian f l u hlu hf).hi i j ≤ M := by
  let φ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ ∑ i : Fin n, ∑ j : Fin n, |hessianMatrix f x i j|
  have hcont_abs : ∀ i j : Fin n, Continuous (fun x ↦ |hessianMatrix f x i j|) :=
    fun i j ↦ (continuous_hessianEntry hf i j).abs
  have hφ_cont : Continuous φ := by dsimp [φ]; fun_prop
  obtain ⟨C, hC⟩ := (hK.image hφ_cont).bddAbove
  refine ⟨max 0 C, le_max_left 0 C, fun l u hlu hsub i j ↦ ?_⟩
  have hpt : ∀ x ∈ closedBox l u, |hessianMatrix f x i j| ≤ max 0 C := fun x hx ↦ by
    have hij_le : |hessianMatrix f x i j| ≤ φ x := by
      have h1 : |hessianMatrix f x i j| ≤ ∑ j' : Fin n, |hessianMatrix f x i j'| :=
        Finset.single_le_sum (f := fun j' ↦ |hessianMatrix f x i j'|)
          (fun j' _ ↦ abs_nonneg _) (Finset.mem_univ j)
      have h2 : ∑ j' : Fin n, |hessianMatrix f x i j'| ≤ φ x :=
        Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin n, |hessianMatrix f x i' j'|)
          (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ abs_nonneg _) (Finset.mem_univ i)
      exact h1.trans h2
    exact hij_le.trans ((hC ⟨x, hsub hx, rfl⟩).trans (le_max_right 0 C))
  have hne := (nonempty_closedBox hlu).image (fun x ↦ hessianMatrix f x i j)
  refine ⟨le_csInf hne ?_, csSup_le hne ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (abs_le.mp (hpt x hx)).1
  · rintro _ ⟨x, hx, rfl⟩
    exact (abs_le.mp (hpt x hx)).2

end UnitedIntervalHessian

/-! ### 2. Interval Eigenvalue Lower Bounds and `α` Calculation Methods -/

section AlphaMethods

/-- Uniform `αBB` convexification parameter `max 0 (-lamMin / 2)` computed from a certified lower
bound `lamMin` on the minimum Hessian eigenvalue. -/
@[nolint defsWithUnderscore]
noncomputable def alphaFromLowerBound (lamMin : ℝ) : ℝ :=
  max 0 (-lamMin / 2)

/-- Unapplied definitional form of `alphaFromLowerBound`. -/
theorem alphaFromLowerBound_def :
    alphaFromLowerBound = fun lamMin ↦ max 0 (-lamMin / 2) := by rfl

/-- Evaluation formula for `alphaFromLowerBound`. -/
@[simp, grind =]
theorem alphaFromLowerBound_apply (lamMin : ℝ) :
    alphaFromLowerBound lamMin = max 0 (-lamMin / 2) := by rfl

/-- `alphaFromLowerBound` is always nonnegative. -/
theorem alphaFromLowerBound_nonneg (lamMin : ℝ) : 0 ≤ alphaFromLowerBound lamMin :=
  le_max_left 0 (-lamMin / 2)

/-- `alphaFromLowerBound lamMin` dominates `-lamMin / 2`. -/
theorem neg_div_two_le_alphaFromLowerBound (lamMin : ℝ) :
    -lamMin / 2 ≤ alphaFromLowerBound lamMin :=
  le_max_right 0 (-lamMin / 2)

/-- Tighter (larger) eigenvalue lower bounds produce smaller `α` shifts. -/
theorem alphaFromLowerBound_anti {a b : ℝ} (hab : a ≤ b) :
    alphaFromLowerBound b ≤ alphaFromLowerBound a :=
  max_le_max le_rfl (by linarith)

variable {n : ℕ}

/-- Approximate Gershgorin (GGN) minimum-eigenvalue lower bound on an interval matrix. -/
@[nolint defsWithUnderscore]
noncomputable def ggnEigenLowerBound [NeZero n] (A : IntervalMatrix (Fin n) (Fin n)) : ℝ :=
  A.gershgorinLowerBound

/-- Definitional expansion of `ggnEigenLowerBound`. -/
theorem ggnEigenLowerBound_def [NeZero n] (A : IntervalMatrix (Fin n) (Fin n)) :
    ggnEigenLowerBound A = A.gershgorinLowerBound := by rfl

/-- General Deif–Rohn modified-midpoint `E`-matrix lower bound on a symmetric interval matrix `A`
for an arbitrary Hermitian shift matrix `E`. -/
@[nolint defsWithUnderscore]
noncomputable def emEigenLowerBound [NeZero n] (A : IntervalMatrix (Fin n) (Fin n))
    (hsym : A.IsSymmetric) (E : Matrix (Fin n) (Fin n) ℝ) (hE : E.IsHermitian) : ℝ :=
  (hsym.isHermitian_modMid.add hE).minEigenvalue - (A.modRad + E.map abs).realSpectralRadius

/-- Definitional expansion of `emEigenLowerBound`. -/
theorem emEigenLowerBound_def [NeZero n] (A : IntervalMatrix (Fin n) (Fin n))
    (hsym : A.IsSymmetric) (E : Matrix (Fin n) (Fin n) ℝ) (hE : E.IsHermitian) :
    emEigenLowerBound A hsym E hE =
      (hsym.isHermitian_modMid.add hE).minEigenvalue -
        (A.modRad + E.map abs).realSpectralRadius := by rfl

/-- Diagonal-radius `E`-matrix lower bound (`E = diag(A.rad)`), simplifying to
`λ_min(A.mid) - ρ(A.rad)`. -/
@[nolint defsWithUnderscore]
noncomputable def emDiagEigenLowerBound [NeZero n] (A : IntervalMatrix (Fin n) (Fin n))
    (hsym : A.IsSymmetric) : ℝ :=
  hsym.isHermitian_mid.minEigenvalue - A.rad.realSpectralRadius

/-- Definitional expansion of `emDiagEigenLowerBound`. -/
theorem emDiagEigenLowerBound_def [NeZero n] (A : IntervalMatrix (Fin n) (Fin n))
    (hsym : A.IsSymmetric) :
    emDiagEigenLowerBound A hsym =
      hsym.isHermitian_mid.minEigenvalue - A.rad.realSpectralRadius := by rfl

/-- Full-radius `E`-matrix lower bound (`E = A.rad`). -/
@[nolint defsWithUnderscore]
noncomputable def emRadEigenLowerBound [NeZero n] (A : IntervalMatrix (Fin n) (Fin n))
    (hsym : A.IsSymmetric) : ℝ :=
  (hsym.isHermitian_modMid.add hsym.isHermitian_rad).minEigenvalue -
    (A.modRad + A.rad).realSpectralRadius

/-- Definitional expansion of `emRadEigenLowerBound`. -/
theorem emRadEigenLowerBound_def [NeZero n] (A : IntervalMatrix (Fin n) (Fin n))
    (hsym : A.IsSymmetric) :
    emRadEigenLowerBound A hsym =
      (hsym.isHermitian_modMid.add hsym.isHermitian_rad).minEigenvalue -
        (A.modRad + A.rad).realSpectralRadius := by rfl

/-- Mori–Kokame (MK) minimum-eigenvalue lower bound `λ_min(A.lo) - ρ(A.hi - A.lo)`. -/
@[nolint defsWithUnderscore]
noncomputable def mkEigenLowerBound [NeZero n] (A : IntervalMatrix (Fin n) (Fin n))
    (hsym : A.IsSymmetric) : ℝ :=
  hsym.isHermitian_lo.minEigenvalue - (A.hi - A.lo).realSpectralRadius

/-- Definitional expansion of `mkEigenLowerBound`. -/
theorem mkEigenLowerBound_def [NeZero n] (A : IntervalMatrix (Fin n) (Fin n))
    (hsym : A.IsSymmetric) :
    mkEigenLowerBound A hsym =
      hsym.isHermitian_lo.minEigenvalue - (A.hi - A.lo).realSpectralRadius := by rfl

/-- Specializing `emEigenLowerBound` to `E = Matrix.diagonal (fun i ↦ A.rad i i)` recovers
`emDiagEigenLowerBound`. -/
theorem emEigenLowerBound_diagonal_rad_eq [NeZero n] (A : IntervalMatrix (Fin n) (Fin n))
    (hsym : A.IsSymmetric) :
    emEigenLowerBound A hsym (Matrix.diagonal fun i ↦ A.rad i i)
        (Matrix.isHermitian_diagonal _) = emDiagEigenLowerBound A hsym := by
  rw [emEigenLowerBound_def, emDiagEigenLowerBound_def,
    (hsym.isHermitian_modMid.add (Matrix.isHermitian_diagonal _)).minEigenvalue_congr
      A.modMid_add_diagonal_rad hsym.isHermitian_mid,
    A.modRad_add_map_abs_diagonal_rad]

/-- Specializing `emEigenLowerBound` to `E = A.rad` recovers `emRadEigenLowerBound`. -/
theorem emEigenLowerBound_rad_eq [NeZero n] (A : IntervalMatrix (Fin n) (Fin n))
    (hsym : A.IsSymmetric) :
    emEigenLowerBound A hsym A.rad hsym.isHermitian_rad = emRadEigenLowerBound A hsym := by
  rw [emEigenLowerBound_def, emRadEigenLowerBound_def, A.map_abs_rad]

/-- Soundness of the general `E`-matrix lower bound `emEigenLowerBound` for every Hermitian matrix
`S ∈ A`. -/
theorem emEigenLowerBound_le_minEigenvalue [NeZero n] {A : IntervalMatrix (Fin n) (Fin n)}
    (hsym : A.IsSymmetric) (E : Matrix (Fin n) (Fin n) ℝ) (hE : E.IsHermitian)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) (hmem : A.mem S) :
    emEigenLowerBound A hsym E hE ≤ Matrix.minEigenvalue S := by
  rw [emEigenLowerBound_def, Matrix.minEigenvalue_eq_isHermitian_minEigenvalue hS]
  exact A.minEigenvalue_ge_deifRohn hsym hE hS hmem

/-- Enumeration of the interval eigenvalue lower-bound rules used by INTHOP to compute `α`. -/
inductive AlphaMethod where
  /-- Approximate Gershgorin lower bound. -/
  | ggn
  /-- Deif–Rohn `E`-matrix method with diagonal radius shift `E = diag(A.rad)`. -/
  | emDiag
  /-- Deif–Rohn `E`-matrix method with full radius shift `E = A.rad`. -/
  | emRad
  /-- Mori–Kokame lower-endpoint and width spectral-radius bound. -/
  | mk
  deriving DecidableEq, Repr

attribute [nolint defsWithUnderscore]
  instDecidableEqAlphaMethod instReprAlphaMethod instReprAlphaMethod.repr

/-- Dispatches an `AlphaMethod` to its interval minimum-eigenvalue lower bound on `A`. -/
@[nolint defsWithUnderscore]
noncomputable def computeIntervalEigenLower [NeZero n] (m : AlphaMethod)
    (A : IntervalMatrix (Fin n) (Fin n)) (hsym : A.IsSymmetric) : ℝ :=
  match m with
  | .ggn => ggnEigenLowerBound A
  | .emDiag => emDiagEigenLowerBound A hsym
  | .emRad => emRadEigenLowerBound A hsym
  | .mk => mkEigenLowerBound A hsym

/-- `computeIntervalEigenLower` on `AlphaMethod.ggn`. -/
@[simp, grind =]
theorem computeIntervalEigenLower_ggn [NeZero n] (A : IntervalMatrix (Fin n) (Fin n))
    (hsym : A.IsSymmetric) :
    computeIntervalEigenLower .ggn A hsym = ggnEigenLowerBound A := by rfl

/-- `computeIntervalEigenLower` on `AlphaMethod.emDiag`. -/
@[simp, grind =]
theorem computeIntervalEigenLower_emDiag [NeZero n] (A : IntervalMatrix (Fin n) (Fin n))
    (hsym : A.IsSymmetric) :
    computeIntervalEigenLower .emDiag A hsym = emDiagEigenLowerBound A hsym := by rfl

/-- `computeIntervalEigenLower` on `AlphaMethod.emRad`. -/
@[simp, grind =]
theorem computeIntervalEigenLower_emRad [NeZero n] (A : IntervalMatrix (Fin n) (Fin n))
    (hsym : A.IsSymmetric) :
    computeIntervalEigenLower .emRad A hsym = emRadEigenLowerBound A hsym := by rfl

/-- `computeIntervalEigenLower` on `AlphaMethod.mk`. -/
@[simp, grind =]
theorem computeIntervalEigenLower_mk [NeZero n] (A : IntervalMatrix (Fin n) (Fin n))
    (hsym : A.IsSymmetric) :
    computeIntervalEigenLower .mk A hsym = mkEigenLowerBound A hsym := by rfl

/-- Computes the `αBB` shift `max 0 (-λ_min([A]) / 2)` from a selected `AlphaMethod`. -/
@[nolint defsWithUnderscore]
noncomputable def computeIntervalAlpha [NeZero n] (m : AlphaMethod)
    (A : IntervalMatrix (Fin n) (Fin n)) (hsym : A.IsSymmetric) : ℝ :=
  alphaFromLowerBound (computeIntervalEigenLower m A hsym)

/-- Definitional expansion of `computeIntervalAlpha`. -/
theorem computeIntervalAlpha_def [NeZero n] (m : AlphaMethod)
    (A : IntervalMatrix (Fin n) (Fin n)) (hsym : A.IsSymmetric) :
    computeIntervalAlpha m A hsym =
      alphaFromLowerBound (computeIntervalEigenLower m A hsym) := by rfl

/-- `computeIntervalAlpha` on `AlphaMethod.ggn`. -/
@[simp, grind =]
theorem computeIntervalAlpha_ggn [NeZero n] (A : IntervalMatrix (Fin n) (Fin n))
    (hsym : A.IsSymmetric) :
    computeIntervalAlpha .ggn A hsym = alphaFromLowerBound (ggnEigenLowerBound A) := by rfl

/-- `computeIntervalAlpha` on `AlphaMethod.emDiag`. -/
@[simp, grind =]
theorem computeIntervalAlpha_emDiag [NeZero n] (A : IntervalMatrix (Fin n) (Fin n))
    (hsym : A.IsSymmetric) :
    computeIntervalAlpha .emDiag A hsym =
      alphaFromLowerBound (emDiagEigenLowerBound A hsym) := by rfl

/-- `computeIntervalAlpha` on `AlphaMethod.emRad`. -/
@[simp, grind =]
theorem computeIntervalAlpha_emRad [NeZero n] (A : IntervalMatrix (Fin n) (Fin n))
    (hsym : A.IsSymmetric) :
    computeIntervalAlpha .emRad A hsym =
      alphaFromLowerBound (emRadEigenLowerBound A hsym) := by rfl

/-- `computeIntervalAlpha` on `AlphaMethod.mk`. -/
@[simp, grind =]
theorem computeIntervalAlpha_mk [NeZero n] (A : IntervalMatrix (Fin n) (Fin n))
    (hsym : A.IsSymmetric) :
    computeIntervalAlpha .mk A hsym = alphaFromLowerBound (mkEigenLowerBound A hsym) := by rfl

/-- `computeIntervalAlpha` is always nonnegative. -/
theorem computeIntervalAlpha_nonneg [NeZero n] (m : AlphaMethod)
    (A : IntervalMatrix (Fin n) (Fin n)) (hsym : A.IsSymmetric) :
    0 ≤ computeIntervalAlpha m A hsym :=
  alphaFromLowerBound_nonneg _

/-- **Universal eigenvalue lower-bound soundness**: for every `m : AlphaMethod` and every Hermitian
matrix `S ∈ A`, `computeIntervalEigenLower m A hsym ≤ Matrix.minEigenvalue S`. -/
theorem computeIntervalEigenLower_le_minEigenvalue [NeZero n] (m : AlphaMethod)
    {A : IntervalMatrix (Fin n) (Fin n)} (hsym : A.IsSymmetric)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) (hmem : A.mem S) :
    computeIntervalEigenLower m A hsym ≤ Matrix.minEigenvalue S := by
  rw [Matrix.minEigenvalue_eq_isHermitian_minEigenvalue hS]
  cases m with
  | ggn => exact A.gershgorinLowerBound_le_minEigenvalue hS hmem
  | emDiag => exact A.minEigenvalue_ge_deifRohn_diag hsym hS hmem
  | emRad => exact A.minEigenvalue_ge_deifRohn_rad hsym hS hmem
  | mk => exact A.minEigenvalue_ge_moriKokame hsym hS hmem

/-- Symmetric-matrix variant of `computeIntervalEigenLower_le_minEigenvalue`. -/
theorem computeIntervalEigenLower_le_minEigenvalue_of_isSymm [NeZero n] (m : AlphaMethod)
    {A : IntervalMatrix (Fin n) (Fin n)} (hsym : A.IsSymmetric)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) (hmem : A.mem S) :
    computeIntervalEigenLower m A hsym ≤ Matrix.minEigenvalue S :=
  computeIntervalEigenLower_le_minEigenvalue m hsym (Matrix.isHermitian_iff_isSymm.mpr hS) hmem

/-- **Interval Hessian convexification theorem**: for any `C²` objective `f`, symmetric interval
Hessian enclosure `A` on `closedBox l u`, method `m : AlphaMethod`, and shift
`computeIntervalAlpha m A hsym ≤ α`, the uniform `αBB` underestimator `alphaBBUniform f l u α` is
convex on `closedBox l u` and `hessianMatrix f x + (2 * α) • 1` is positive semidefinite at every
`x ∈ closedBox l u`. -/
theorem convexOn_alphaBBUniform_of_computeIntervalAlpha [NeZero n] (m : AlphaMethod)
    {A : IntervalMatrix (Fin n) (Fin n)} (hsym : A.IsSymmetric)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    {l u : Fin n → ℝ} (hA : IsIntervalHessianOn A f l u)
    {α : ℝ} (hα : computeIntervalAlpha m A hsym ≤ α) :
    ConvexOn ℝ (closedBox l u) (alphaBBUniform f l u α) ∧
      ∀ x ∈ closedBox l u,
        (hessianMatrix f x + (2 * α) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  have hshift : ∀ x ∈ closedBox l u, -Matrix.minEigenvalue (hessianMatrix f x) / 2 ≤ α := by
    intro x hx
    have hH : (hessianMatrix f x).IsHermitian := isHermitian_hessianMatrix hf.contDiffAt
    have hlow := computeIntervalEigenLower_le_minEigenvalue m hsym hH (hA x hx)
    exact (neg_div_two_le_alphaFromLowerBound _).trans
      ((alphaFromLowerBound_anti hlow).trans hα)
  have hdiff : ∀ x ∈ closedBox l u,
      (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) ∧ DifferentiableAt ℝ (gradient f) x := fun x _ ↦
    ⟨(((hf.contDiffAt (x := x)).of_le one_le_two).eventually (by simp)).mono
        fun _ hy ↦ hy.differentiableAt one_ne_zero,
      ((hf.contDiffAt (x := x)).gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero⟩
  refine ⟨convexOn_alphaBBUniform_of_minEigenvalue hdiff hshift, fun x hx ↦ ?_⟩
  have hsym_add : (hessianMatrix f x + (2 * α) • (1 : Matrix (Fin n) (Fin n) ℝ)).IsSymm :=
    (Matrix.isHermitian_iff_isSymm.mp (isHermitian_hessianMatrix hf.contDiffAt)).add
      (Matrix.isSymm_one.smul (2 * α))
  rw [← Matrix.minEigenvalue_nonneg_iff_posSemidef hsym_add, Matrix.minEigenvalue_add_smul_one]
  linarith [hshift x hx]

/-- **Interval Hessian regularized-Newton positive definiteness**: under the hypotheses of
`convexOn_alphaBBUniform_of_computeIntervalAlpha` with damping `0 < r`, the modified Hessian
`alphaBBRegHessian (hessianMatrix f x) α r` is positive definite throughout `closedBox l u`. -/
theorem posDef_alphaBBRegHessian_of_computeIntervalAlpha [NeZero n] (m : AlphaMethod)
    {A : IntervalMatrix (Fin n) (Fin n)} (hsym : A.IsSymmetric)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    {l u : Fin n → ℝ} (hA : IsIntervalHessianOn A f l u)
    {α r : ℝ} (hα : computeIntervalAlpha m A hsym ≤ α) (hr : 0 < r) :
    ∀ x ∈ closedBox l u, (alphaBBRegHessian (hessianMatrix f x) α r).PosDef :=
  fun x hx ↦ posDef_alphaBBRegHessian
    ((convexOn_alphaBBUniform_of_computeIntervalAlpha m hsym hf hA hα).2 x hx) hr

private lemma linftyOpNorm_pow_le_pow {B : Matrix (Fin n) (Fin n) ℝ} {k : ℕ} (hk : 1 ≤ k) :
    (B ^ k).linftyOpNorm ≤ B.linftyOpNorm ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => simp
  | succ m ih =>
    have hm1 : 1 ≤ 1 + m := Nat.le_add_right 1 m
    calc
      (B ^ (1 + (m + 1))).linftyOpNorm
        = (B ^ (1 + m) * B).linftyOpNorm := by rw [← Nat.add_assoc, pow_succ]
      _ ≤ (B ^ (1 + m)).linftyOpNorm * B.linftyOpNorm := Matrix.linftyOpNorm_mul_le _ _
      _ ≤ B.linftyOpNorm ^ (1 + m) * B.linftyOpNorm :=
          mul_le_mul_of_nonneg_right (ih hm1) (Matrix.linftyOpNorm_nonneg B)
      _ = B.linftyOpNorm ^ (1 + (m + 1)) := by rw [← Nat.add_assoc, pow_succ]

private lemma realSpectralRadius_le_linftyOpNorm (B : Matrix (Fin n) (Fin n) ℝ) :
    B.realSpectralRadius ≤ B.linftyOpNorm := by
  have hev : ∀ᶠ k : ℕ in atTop,
      ((B ^ k).linftyOpNorm) ^ (1 / (k : ℝ)) ≤ B.linftyOpNorm := by
    refine Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk
    calc
      ((B ^ k).linftyOpNorm) ^ (1 / (k : ℝ))
        ≤ (B.linftyOpNorm ^ k) ^ (1 / (k : ℝ)) :=
          Real.rpow_le_rpow (Matrix.linftyOpNorm_nonneg _) (linftyOpNorm_pow_le_pow hk)
            (by positivity)
      _ = B.linftyOpNorm := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Matrix.linftyOpNorm_nonneg B),
            mul_one_div_cancel hk_pos.ne', Real.rpow_one]
  exact le_of_tendsto (Matrix.tendsto_linftyOpNorm_pow_one_div_realSpectralRadius B) hev

private lemma realSpectralRadius_le_card_mul_of_abs_le {B : Matrix (Fin n) (Fin n) ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hB : ∀ i j, |B i j| ≤ K) :
    B.realSpectralRadius ≤ (n : ℝ) * K := by
  refine (realSpectralRadius_le_linftyOpNorm B).trans ?_
  rw [Matrix.linftyOpNorm_def]
  let Knn : ℝ≥0 := ⟨K, hK⟩
  have hsup : ((Finset.univ : Finset (Fin n)).sup fun i : Fin n ↦ ∑ j : Fin n, ‖B i j‖₊) ≤
      (Finset.univ : Finset (Fin n)).card • Knn := by
    refine Finset.sup_le fun i _ ↦ ?_
    calc
      ∑ j : Fin n, ‖B i j‖₊ ≤ ∑ _ : Fin n, Knn :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
          exact hB i j
      _ = (Finset.univ : Finset (Fin n)).card • Knn := Finset.sum_const Knn
  have hcoe : (((Finset.univ : Finset (Fin n)).card • Knn : ℝ≥0) : ℝ) = (n : ℝ) * K := by
    rw [nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, Finset.card_fin]; rfl
  exact hcoe ▸ NNReal.coe_le_coe.mpr hsup

private lemma neg_card_mul_le_minEigenvalue_of_abs_le [NeZero n]
    {B : Matrix (Fin n) (Fin n) ℝ} (hB_herm : B.IsHermitian) {K : ℝ} (hK : 0 ≤ K)
    (hB : ∀ i j, |B i j| ≤ K) :
    -((n : ℝ) * K) ≤ hB_herm.minEigenvalue :=
  (neg_le_neg (realSpectralRadius_le_card_mul_of_abs_le hK hB)).trans
    hB_herm.neg_realSpectralRadius_le_minEigenvalue

/-- **Uniform entry-bound growth estimate for `computeIntervalAlpha`**: if every entry of a
symmetric interval matrix `A` lies in `[-M, M]` (`0 ≤ M`), then
`computeIntervalAlpha m A hsym ≤ 2 * (n : ℝ) * M` for all four methods `m : AlphaMethod`. -/
theorem computeIntervalAlpha_le_of_entry_bound [NeZero n] (m : AlphaMethod)
    {A : IntervalMatrix (Fin n) (Fin n)} (hsym : A.IsSymmetric)
    {M : ℝ} (hM : 0 ≤ M) (hA : ∀ i j, -M ≤ A.lo i j ∧ A.hi i j ≤ M) :
    computeIntervalAlpha m A hsym ≤ 2 * (n : ℝ) * M := by
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have habs_lo : ∀ i j, |A.lo i j| ≤ M := fun i j ↦
    abs_le.mpr ⟨(hA i j).1, (A.le i j).trans (hA i j).2⟩
  have habs_hi : ∀ i j, |A.hi i j| ≤ M := fun i j ↦
    abs_le.mpr ⟨(hA i j).1.trans (A.le i j), (hA i j).2⟩
  have habs_mid : ∀ i j, |A.mid i j| ≤ M := fun i j ↦ by
    rw [A.mid_apply, abs_le]
    exact ⟨by linarith [(hA i j).1, A.le i j], by linarith [(hA i j).2, A.le i j]⟩
  have habs_rad : ∀ i j, |A.rad i j| ≤ M := fun i j ↦ by
    rw [abs_of_nonneg (A.rad_nonneg i j), A.rad_apply]
    linarith [(hA i j).1, (hA i j).2]
  have heig : -(4 * (n : ℝ) * M) ≤ computeIntervalEigenLower m A hsym := by
    cases m with
    | ggn =>
      rw [computeIntervalEigenLower_ggn, ggnEigenLowerBound_def,
        IntervalMatrix.gershgorinLowerBound_def]
      refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
      rw [IntervalMatrix.gershgorinRowLower_def]
      have hsum : ∑ j ∈ Finset.univ.erase i, Max.max |A.lo i j| |A.hi i j| ≤ (n : ℝ) * M := by
        calc
          ∑ j ∈ Finset.univ.erase i, Max.max |A.lo i j| |A.hi i j|
            ≤ ∑ _ ∈ Finset.univ.erase i, M :=
              Finset.sum_le_sum fun j _ ↦ max_le (habs_lo i j) (habs_hi i j)
          _ ≤ ∑ _ ∈ (Finset.univ : Finset (Fin n)), M :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.erase_subset i (Finset.univ : Finset (Fin n))) fun _ _ _ ↦ hM
          _ = (n : ℝ) * M := by simp
      nlinarith [(hA i i).1, hn_one, hM]
    | emDiag =>
      rw [computeIntervalEigenLower_emDiag, emDiagEigenLowerBound_def]
      have h1 := neg_card_mul_le_minEigenvalue_of_abs_le hsym.isHermitian_mid hM habs_mid
      have h2 := realSpectralRadius_le_card_mul_of_abs_le hM habs_rad
      nlinarith [hn_one, hM]
    | emRad =>
      rw [computeIntervalEigenLower_emRad, emRadEigenLowerBound_def]
      have h1 : -((n : ℝ) * (2 * M)) ≤
          (hsym.isHermitian_modMid.add hsym.isHermitian_rad).minEigenvalue := by
        refine neg_card_mul_le_minEigenvalue_of_abs_le _ (by positivity) fun i j ↦ ?_
        rw [Matrix.add_apply]
        refine (abs_add_le _ _).trans ?_
        have hmod : |A.modMid i j| ≤ M := by
          by_cases hij : i = j
          · subst hij; simpa using habs_lo i i
          · rw [A.modMid_apply_of_ne hij]; exact habs_mid i j
        linarith [habs_rad i j]
      have h2 : (A.modRad + A.rad).realSpectralRadius ≤ (n : ℝ) * (2 * M) := by
        refine realSpectralRadius_le_card_mul_of_abs_le (by positivity) fun i j ↦ ?_
        rw [Matrix.add_apply]
        refine (abs_add_le _ _).trans ?_
        have hmod : |A.modRad i j| ≤ M := by
          by_cases hij : i = j
          · subst hij; simp [hM]
          · rw [A.modRad_apply_of_ne hij]; exact habs_rad i j
        linarith [habs_rad i j]
      linarith
    | mk =>
      rw [computeIntervalEigenLower_mk, mkEigenLowerBound_def]
      have h1 := neg_card_mul_le_minEigenvalue_of_abs_le hsym.isHermitian_lo hM habs_lo
      have h2 : (A.hi - A.lo).realSpectralRadius ≤ (n : ℝ) * (2 * M) := by
        refine realSpectralRadius_le_card_mul_of_abs_le (by positivity) fun i j ↦ ?_
        rw [Matrix.sub_apply]
        exact (abs_sub _ _).trans (by linarith [habs_hi i j, habs_lo i j])
      nlinarith [hn_one, hM]
  rw [computeIntervalAlpha_def, alphaFromLowerBound_apply]
  exact max_le (by positivity) (by linarith)

end AlphaMethods

/-! ### 3. Two-Variable Beale Illustrative Example and Certified Bounds -/

section BealeExample

/-- Beale's two-variable nonconvex objective function on `EuclideanSpace ℝ (Fin 2)`. -/
@[nolint defsWithUnderscore]
noncomputable def bealeObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (3 / 2 - x 0 * (1 - x 1)) ^ 2 + (9 / 4 - x 0 * (1 - (x 1) ^ 2)) ^ 2 +
    (21 / 8 - x 0 * (1 - (x 1) ^ 3)) ^ 2

/-- Unapplied definitional form of `bealeObj`. -/
theorem bealeObj_def :
    bealeObj = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (3 / 2 - x 0 * (1 - x 1)) ^ 2 + (9 / 4 - x 0 * (1 - (x 1) ^ 2)) ^ 2 +
        (21 / 8 - x 0 * (1 - (x 1) ^ 3)) ^ 2 := by rfl

/-- Evaluation formula for `bealeObj`. -/
@[simp, grind =]
theorem bealeObj_apply (x : EuclideanSpace ℝ (Fin 2)) :
    bealeObj x = (3 / 2 - x 0 * (1 - x 1)) ^ 2 + (9 / 4 - x 0 * (1 - (x 1) ^ 2)) ^ 2 +
      (21 / 8 - x 0 * (1 - (x 1) ^ 3)) ^ 2 := by rfl

/-- `bealeObj` is smooth of class `C²` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_bealeObj : ContDiff ℝ 2 bealeObj := by
  have hp0 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have hp1 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have ht1 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ (3 / 2 - x 0 * (1 - x 1)) ^ 2) :=
    (contDiff_const.sub (hp0.mul (contDiff_const.sub hp1))).pow 2
  have ht2 : ContDiff ℝ 2
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (9 / 4 - x 0 * (1 - (x 1) ^ 2)) ^ 2) :=
    (contDiff_const.sub (hp0.mul (contDiff_const.sub (hp1.pow 2)))).pow 2
  have ht3 : ContDiff ℝ 2
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (21 / 8 - x 0 * (1 - (x 1) ^ 3)) ^ 2) :=
    (contDiff_const.sub (hp0.mul (contDiff_const.sub (hp1.pow 3)))).pow 2
  exact (ht1.add ht2).add ht3

private noncomputable def bealeGrad0 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -2 * (1 - x 1) * (3 / 2 - x 0 * (1 - x 1)) -
    2 * (1 - (x 1) ^ 2) * (9 / 4 - x 0 * (1 - (x 1) ^ 2)) -
    2 * (1 - (x 1) ^ 3) * (21 / 8 - x 0 * (1 - (x 1) ^ 3))

private noncomputable def bealeGrad1 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * x 0 * (3 / 2 - x 0 * (1 - x 1)) +
    4 * x 0 * x 1 * (9 / 4 - x 0 * (1 - (x 1) ^ 2)) +
    6 * x 0 * (x 1) ^ 2 * (21 / 8 - x 0 * (1 - (x 1) ^ 3))

private noncomputable def bealeHessFormula (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![2 * (1 - x 1) ^ 2 + 2 * (1 - (x 1) ^ 2) ^ 2 + 2 * (1 - (x 1) ^ 3) ^ 2,
      12 * x 0 * (x 1) ^ 5 + 8 * x 0 * (x 1) ^ 3 - 12 * x 0 * (x 1) ^ 2 -
        4 * x 0 * x 1 - 4 * x 0 + (63 / 4) * (x 1) ^ 2 + 9 * x 1 + 3],
    ![12 * x 0 * (x 1) ^ 5 + 8 * x 0 * (x 1) ^ 3 - 12 * x 0 * (x 1) ^ 2 -
        4 * x 0 * x 1 - 4 * x 0 + (63 / 4) * (x 1) ^ 2 + 9 * x 1 + 3,
      x 0 * (30 * x 0 * (x 1) ^ 4 + 12 * x 0 * (x 1) ^ 2 - 12 * x 0 * x 1 -
        2 * x 0 + (63 / 2) * x 1 + 9)]]

private lemma hasGradientAt_bealeObj (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt bealeObj (WithLp.toLp 2 ![bealeGrad0 x, bealeGrad1 x]) x := by
  rw [hasGradientAt_iff_hasFDerivAt (𝕜 := ℝ)]
  have hd0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (x := x)
  have hd1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (x := x)
  have hr1 := ((hasFDerivAt_const (3 / 2 : ℝ) x).sub
    (hd0.mul ((hasFDerivAt_const (1 : ℝ) x).sub hd1))).pow 2
  have hr2 := ((hasFDerivAt_const (9 / 4 : ℝ) x).sub
    (hd0.mul ((hasFDerivAt_const (1 : ℝ) x).sub (hd1.pow 2)))).pow 2
  have hr3 := ((hasFDerivAt_const (21 / 8 : ℝ) x).sub
    (hd0.mul ((hasFDerivAt_const (1 : ℝ) x).sub (hd1.pow 3)))).pow 2
  have hsum : HasFDerivAt bealeObj _ x := (hr1.add hr2).add hr3
  refine hsum.congr_fderiv ?_
  ext v
  simp [bealeGrad0, bealeGrad1, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
    Fin.sum_univ_two]
  ring

private lemma hessianMatrix_bealeObj_eq (x : EuclideanSpace ℝ (Fin 2)) :
    hessianMatrix bealeObj x = bealeHessFormula x := by
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hgrad : gradient bealeObj = fun y ↦ bealeGrad0 y • e0 + bealeGrad1 y • e1 := by
    ext y i
    rw [(hasGradientAt_bealeObj y).gradient]
    fin_cases i <;> simp [e0, e1]
  have hd0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (x := x)
  have hd1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (x := x)
  have hg0 : HasFDerivAt bealeGrad0 _ x :=
    ((((hasFDerivAt_const (-2 : ℝ) x).mul ((hasFDerivAt_const (1 : ℝ) x).sub hd1)).mul
        ((hasFDerivAt_const (3 / 2 : ℝ) x).sub
          (hd0.mul ((hasFDerivAt_const (1 : ℝ) x).sub hd1)))).sub
      (((hasFDerivAt_const (2 : ℝ) x).mul ((hasFDerivAt_const (1 : ℝ) x).sub (hd1.pow 2))).mul
        ((hasFDerivAt_const (9 / 4 : ℝ) x).sub
          (hd0.mul ((hasFDerivAt_const (1 : ℝ) x).sub (hd1.pow 2)))))).sub
      (((hasFDerivAt_const (2 : ℝ) x).mul ((hasFDerivAt_const (1 : ℝ) x).sub (hd1.pow 3))).mul
        ((hasFDerivAt_const (21 / 8 : ℝ) x).sub
          (hd0.mul ((hasFDerivAt_const (1 : ℝ) x).sub (hd1.pow 3)))))
  have hg1 : HasFDerivAt bealeGrad1 _ x :=
    ((((hasFDerivAt_const (2 : ℝ) x).mul hd0).mul
        ((hasFDerivAt_const (3 / 2 : ℝ) x).sub
          (hd0.mul ((hasFDerivAt_const (1 : ℝ) x).sub hd1)))).add
      ((((hasFDerivAt_const (4 : ℝ) x).mul hd0).mul hd1).mul
        ((hasFDerivAt_const (9 / 4 : ℝ) x).sub
          (hd0.mul ((hasFDerivAt_const (1 : ℝ) x).sub (hd1.pow 2)))))).add
      ((((hasFDerivAt_const (6 : ℝ) x).mul hd0).mul (hd1.pow 2)).mul
        ((hasFDerivAt_const (21 / 8 : ℝ) x).sub
          (hd0.mul ((hasFDerivAt_const (1 : ℝ) x).sub (hd1.pow 3)))))
  have hg_fderiv : HasFDerivAt (gradient bealeObj)
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (bealeHessFormula x)) x := by
    rw [hgrad]
    refine ((hg0.smul_const e0).add (hg1.smul_const e1)).congr_fderiv ?_
    ext v i
    have hcoord := congrArg (fun z : Fin 2 → ℝ ↦ z i)
      (Matrix.ofLp_toEuclideanCLM (n := Fin 2) (bealeHessFormula x) v)
    change _ = (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (bealeHessFormula x) v).ofLp i
    rw [hcoord]
    fin_cases i <;> simp [e0, e1, bealeHessFormula, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      ring
  have hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ bealeObj y :=
    Filter.Eventually.of_forall fun y ↦ (hasGradientAt_bealeObj y).differentiableAt
  have hH : TauCeti.hessianOperator bealeObj x =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (bealeHessFormula x) := by
    rw [← TauCeti.fderiv_gradient, hg_fderiv.fderiv]
  apply EquivLike.injective (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ))
  rw [toEuclideanCLM_hessianMatrix hf hg_fderiv.differentiableAt, hH]

/-- Exact `(0, 0)` second partial derivative of `bealeObj`. -/
theorem hessianMatrix_bealeObj_zero_zero (x : EuclideanSpace ℝ (Fin 2)) :
    hessianMatrix bealeObj x 0 0 =
      2 * (1 - x 1) ^ 2 + 2 * (1 - (x 1) ^ 2) ^ 2 + 2 * (1 - (x 1) ^ 3) ^ 2 := by
  rw [hessianMatrix_bealeObj_eq]
  simp [bealeHessFormula]

/-- Exact `(1, 1)` second partial derivative of `bealeObj`. -/
theorem hessianMatrix_bealeObj_one_one (x : EuclideanSpace ℝ (Fin 2)) :
    hessianMatrix bealeObj x 1 1 =
      x 0 * (30 * x 0 * (x 1) ^ 4 + 12 * x 0 * (x 1) ^ 2 - 12 * x 0 * x 1 - 2 * x 0 +
        (63 / 2) * x 1 + 9) := by
  rw [hessianMatrix_bealeObj_eq]
  simp [bealeHessFormula]

/-- Exact `(0, 1)` mixed second partial derivative of `bealeObj`. -/
theorem hessianMatrix_bealeObj_zero_one (x : EuclideanSpace ℝ (Fin 2)) :
    hessianMatrix bealeObj x 0 1 =
      12 * x 0 * (x 1) ^ 5 + 8 * x 0 * (x 1) ^ 3 - 12 * x 0 * (x 1) ^ 2 - 4 * x 0 * x 1 -
        4 * x 0 + (63 / 4) * (x 1) ^ 2 + 9 * x 1 + 3 := by
  rw [hessianMatrix_bealeObj_eq]
  simp [bealeHessFormula]

/-- Symmetry of the mixed second partial derivatives of `bealeObj`. -/
theorem hessianMatrix_bealeObj_one_zero (x : EuclideanSpace ℝ (Fin 2)) :
    hessianMatrix bealeObj x 1 0 = hessianMatrix bealeObj x 0 1 := by
  rw [hessianMatrix_bealeObj_eq]
  simp [bealeHessFormula]

/-- Interval-arithmetic Hessian enclosure for `bealeObj` on `[0, 2]²` obtained by Gaol. -/
@[nolint defsWithUnderscore]
def bealeGaolIntHess : IntervalMatrix (Fin 2) (Fin 2) :=
  ⟨Matrix.of ![![0, -69], ![-69, 0]],
    Matrix.of ![![118, 860], ![860, 2152]],
    fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num⟩

/-- Lower-endpoint matrix of `bealeGaolIntHess`. -/
@[simp, grind =]
theorem bealeGaolIntHess_lo :
    bealeGaolIntHess.lo = Matrix.of ![![0, -69], ![-69, 0]] := by rfl

/-- Upper-endpoint matrix of `bealeGaolIntHess`. -/
@[simp, grind =]
theorem bealeGaolIntHess_hi :
    bealeGaolIntHess.hi = Matrix.of ![![118, 860], ![860, 2152]] := by rfl

/-- `bealeGaolIntHess` is a symmetric interval matrix. -/
theorem bealeGaolIntHess_isSymmetric : bealeGaolIntHess.IsSymmetric := by
  rw [IntervalMatrix.isSymmetric_iff]
  refine ⟨?_, ?_⟩ <;> (ext i j; fin_cases i <;> fin_cases j <;> simp)

/-- Exact entrywise-optimal interval Hessian of `bealeObj` on `[0, 2]²`. -/
@[nolint defsWithUnderscore]
def bealeExactIntHess : IntervalMatrix (Fin 2) (Fin 2) :=
  ⟨Matrix.of ![![0, -5], ![-5, 0]],
    Matrix.of ![![118, 860], ![860, 2152]],
    fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num⟩

/-- Lower-endpoint matrix of `bealeExactIntHess`. -/
@[simp, grind =]
theorem bealeExactIntHess_lo :
    bealeExactIntHess.lo = Matrix.of ![![0, -5], ![-5, 0]] := by rfl

/-- Upper-endpoint matrix of `bealeExactIntHess`. -/
@[simp, grind =]
theorem bealeExactIntHess_hi :
    bealeExactIntHess.hi = Matrix.of ![![118, 860], ![860, 2152]] := by rfl

/-- `bealeExactIntHess` is a symmetric interval matrix. -/
theorem bealeExactIntHess_isSymmetric : bealeExactIntHess.IsSymmetric := by
  rw [IntervalMatrix.isSymmetric_iff]
  refine ⟨?_, ?_⟩ <;> (ext i j; fin_cases i <;> fin_cases j <;> simp)

private lemma beale_d00_bounds {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ closedBox ![0, 0] ![2, 2]) :
    0 ≤ hessianMatrix bealeObj x 0 0 ∧ hessianMatrix bealeObj x 0 0 ≤ 118 := by
  have ht := (mem_closedBox_iff.mp hx) 1
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, mem_Icc] at ht
  obtain ⟨ht0, ht2⟩ := ht
  rw [hessianMatrix_bealeObj_zero_zero]
  refine ⟨by positivity, ?_⟩
  have h1 : (1 - x 1) ^ 2 ≤ 1 := by nlinarith
  have h2 : (1 - (x 1) ^ 2) ^ 2 ≤ 9 := by
    have hsq0 : 0 ≤ (x 1) ^ 2 := sq_nonneg (x 1)
    have hsq4 : (x 1) ^ 2 ≤ 4 := by nlinarith
    nlinarith
  have h3 : (1 - (x 1) ^ 3) ^ 2 ≤ 49 := by
    have hcube0 : 0 ≤ (x 1) ^ 3 := by positivity
    have hcube8 : (x 1) ^ 3 ≤ 8 := by
      have : 8 - (x 1) ^ 3 = (2 - x 1) * ((x 1) ^ 2 + 2 * x 1 + 4) := by ring
      nlinarith [sq_nonneg (x 1 + 1)]
    nlinarith
  linarith

private lemma beale_d11_bounds {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ closedBox ![0, 0] ![2, 2]) :
    0 ≤ hessianMatrix bealeObj x 1 1 ∧ hessianMatrix bealeObj x 1 1 ≤ 2152 := by
  have hs := (mem_closedBox_iff.mp hx) 0
  have ht := (mem_closedBox_iff.mp hx) 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mem_Icc] at hs ht
  obtain ⟨hs0, hs2_le⟩ := hs
  obtain ⟨ht0, ht2_le⟩ := ht
  rw [hessianMatrix_bealeObj_one_one]
  refine ⟨?_, ?_⟩
  · have hfac : 30 * x 0 * (x 1) ^ 4 + 12 * x 0 * (x 1) ^ 2 - 12 * x 0 * x 1 - 2 * x 0 +
        (63 / 2) * x 1 + 9 =
      30 * x 0 * (x 1) ^ 4 + 12 * x 0 * (x 1) ^ 2 + (63 / 2 - 12 * x 0) * x 1 +
        (9 - 2 * x 0) := by ring
    rw [hfac]
    have hc1 : 0 ≤ 63 / 2 - 12 * x 0 := by linarith
    have hc2 : 0 ≤ 9 - 2 * x 0 := by linarith
    positivity
  · by_cases ht1 : x 1 ≤ 1
    · have ht4 : (x 1) ^ 4 ≤ 1 := by
        have hsq : (x 1) ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg (x 1)]
      have hquad : (x 1) ^ 2 - x 1 ≤ 0 := by nlinarith
      have hrew : x 0 * (30 * x 0 * (x 1) ^ 4 + 12 * x 0 * (x 1) ^ 2 - 12 * x 0 * x 1 -
          2 * x 0 + (63 / 2) * x 1 + 9) =
        30 * (x 0) ^ 2 * (x 1) ^ 4 + 12 * (x 0) ^ 2 * ((x 1) ^ 2 - x 1) - 2 * (x 0) ^ 2 +
          x 0 * ((63 / 2) * x 1 + 9) := by ring
      rw [hrew]
      have hs2 : (x 0) ^ 2 ≤ 4 := by nlinarith
      nlinarith [sq_nonneg (x 0)]
    · push Not at ht1
      have hpoly_nn : 0 ≤ 30 * (x 1) ^ 4 + 12 * (x 1) ^ 2 - 12 * x 1 - 2 := by
        have hsq1 : 1 ≤ (x 1) ^ 2 := by nlinarith
        have h4 : 1 ≤ (x 1) ^ 4 := by nlinarith
        nlinarith
      have hpoly_le : 30 * (x 1) ^ 4 + 12 * (x 1) ^ 2 - 12 * x 1 - 2 ≤ 502 := by
        have hrem : 502 - (30 * (x 1) ^ 4 + 12 * (x 1) ^ 2 - 12 * x 1 - 2) =
            (2 - x 1) * (30 * (x 1) ^ 3 + 60 * (x 1) ^ 2 + 132 * x 1 + 252) := by ring
        have hpos_fac : 0 ≤ 30 * (x 1) ^ 3 + 60 * (x 1) ^ 2 + 132 * x 1 + 252 := by positivity
        nlinarith
      have hs2 : (x 0) ^ 2 ≤ 4 := by nlinarith
      have hrew : x 0 * (30 * x 0 * (x 1) ^ 4 + 12 * x 0 * (x 1) ^ 2 - 12 * x 0 * x 1 -
          2 * x 0 + (63 / 2) * x 1 + 9) =
        (x 0) ^ 2 * (30 * (x 1) ^ 4 + 12 * (x 1) ^ 2 - 12 * x 1 - 2) +
          x 0 * ((63 / 2) * x 1 + 9) := by ring
      rw [hrew]
      nlinarith [sq_nonneg (x 0)]

private lemma beale_d01_bounds {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ closedBox ![0, 0] ![2, 2]) :
    -5 ≤ hessianMatrix bealeObj x 0 1 ∧ hessianMatrix bealeObj x 0 1 ≤ 860 := by
  have hs := (mem_closedBox_iff.mp hx) 0
  have ht := (mem_closedBox_iff.mp hx) 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mem_Icc] at hs ht
  obtain ⟨hs0, hs2_le⟩ := hs
  obtain ⟨ht0, ht2_le⟩ := ht
  rw [hessianMatrix_bealeObj_zero_one]
  let p0 : ℝ := (63 / 4) * (x 1) ^ 2 + 9 * x 1 + 3
  let p2 : ℝ := 24 * (x 1) ^ 5 + 16 * (x 1) ^ 3 - 24 * (x 1) ^ 2 - 8 * x 1 - 8 + p0
  have hconv : 12 * x 0 * (x 1) ^ 5 + 8 * x 0 * (x 1) ^ 3 - 12 * x 0 * (x 1) ^ 2 -
      4 * x 0 * x 1 - 4 * x 0 + (63 / 4) * (x 1) ^ 2 + 9 * x 1 + 3 =
      (1 - x 0 / 2) * p0 + (x 0 / 2) * p2 := by
    dsimp [p0, p2]; ring
  have hp0_lo : -5 ≤ p0 := by
    dsimp [p0]; nlinarith [sq_nonneg (x 1)]
  have hp0_hi : p0 ≤ 860 := by
    have ht2 : (x 1) ^ 2 ≤ 4 := by nlinarith
    dsimp [p0]; linarith
  have hp2_lo : -5 ≤ p2 := by
    have hsos : p2 - (-5) = x 1 * (6 * (x 1 - 1 / 4) ^ 2 * (2 * x 1 + 1 / 2) ^ 2 +
        19 * (x 1 - 33 / 152) ^ 2 + 13 / 1216) := by
      dsimp [p2, p0]; ring
    have hnn : 0 ≤ x 1 * (6 * (x 1 - 1 / 4) ^ 2 * (2 * x 1 + 1 / 2) ^ 2 +
        19 * (x 1 - 33 / 152) ^ 2 + 13 / 1216) := by positivity
    linarith
  have hp2_hi : p2 ≤ 860 := by
    have hrem : 860 - p2 = (2 - x 1) / 4 *
        (96 * (x 1) ^ 4 + 192 * (x 1) ^ 3 + 448 * (x 1) ^ 2 + 863 * x 1 + 1730) := by
      dsimp [p2, p0]; ring
    have hfac1 : 0 ≤ (2 - x 1) / 4 := by linarith
    have hfac2 : 0 ≤ 96 * (x 1) ^ 4 + 192 * (x 1) ^ 3 + 448 * (x 1) ^ 2 + 863 * x 1 + 1730 := by
      positivity
    nlinarith
  rw [hconv]
  have hw1 : 0 ≤ 1 - x 0 / 2 := by linarith
  have hw2 : 0 ≤ x 0 / 2 := by linarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- `bealeExactIntHess` is a certified interval Hessian enclosure of `bealeObj` on `[0, 2]²`. -/
theorem bealeExactIntHess_isIntervalHessianOn :
    IsIntervalHessianOn bealeExactIntHess bealeObj ![0, 0] ![2, 2] := by
  intro x hx
  rw [IntervalMatrix.mem_def]
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one] <;>
    simp only [bealeExactIntHess_lo, bealeExactIntHess_hi, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact beale_d00_bounds hx
  · exact beale_d01_bounds hx
  · rw [hessianMatrix_bealeObj_one_zero]; exact beale_d01_bounds hx
  · exact beale_d11_bounds hx

/-- `bealeGaolIntHess` is a certified interval Hessian enclosure of `bealeObj` on `[0, 2]²`. -/
theorem bealeGaolIntHess_isIntervalHessianOn :
    IsIntervalHessianOn bealeGaolIntHess bealeObj ![0, 0] ![2, 2] := by
  refine bealeExactIntHess_isIntervalHessianOn.mono (fun i j ↦ ?_) (fun i j ↦ ?_) <;>
    (fin_cases i <;> fin_cases j <;> norm_num)

private lemma csInf_image_eq_of_bounds {X : Type*} {S : Set X} {g : X → ℝ} {v : ℝ}
    (hge : ∀ x ∈ S, v ≤ g x) {x₀ : X} (hx₀ : x₀ ∈ S) (heq : g x₀ = v) :
    sInf (g '' S) = v :=
  le_antisymm
    (csInf_le ⟨v, by rintro _ ⟨x, hx, rfl⟩; exact hge x hx⟩ ⟨x₀, hx₀, heq⟩)
    (le_csInf ⟨g x₀, x₀, hx₀, rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hge x hx))

private lemma csSup_image_eq_of_bounds {X : Type*} {S : Set X} {g : X → ℝ} {v : ℝ}
    (hle : ∀ x ∈ S, g x ≤ v) {x₀ : X} (hx₀ : x₀ ∈ S) (heq : g x₀ = v) :
    sSup (g '' S) = v :=
  le_antisymm
    (csSup_le ⟨g x₀, x₀, hx₀, rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hle x hx))
    (le_csSup ⟨v, by rintro _ ⟨x, hx, rfl⟩; exact hle x hx⟩ ⟨x₀, hx₀, heq⟩)

private lemma mem_closedBox_two (a b : ℝ) (ha : 0 ≤ a ∧ a ≤ 2) (hb : 0 ≤ b ∧ b ≤ 2) :
    WithLp.toLp 2 ![a, b] ∈ closedBox ![0, 0] ![2, 2] := by
  rw [mem_closedBox_iff]
  intro i
  fin_cases i <;> simpa using ‹_›

/-- **Exactness of `bealeExactIntHess`**: the united interval Hessian of `bealeObj` on `[0, 2]²`
equals `bealeExactIntHess`. -/
theorem unitedIntervalHessian_bealeObj (hlu : ∀ i : Fin 2, (![0, 0] : Fin 2 → ℝ) i ≤ ![2, 2] i) :
    unitedIntervalHessian bealeObj ![0, 0] ![2, 2] hlu contDiff_bealeObj =
      bealeExactIntHess := by
  have hmem00 := mem_closedBox_two 0 0 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hmem01 := mem_closedBox_two 0 1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hmem02 := mem_closedBox_two 0 2 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hmem20 := mem_closedBox_two 2 0 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hmem22 := mem_closedBox_two 2 2 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  refine IntervalMatrix.ext_entry fun i j ↦ ?_
  apply RealInterval.ext <;> simp only [IntervalMatrix.entry_lo, IntervalMatrix.entry_hi,
    unitedIntervalHessian_lo_apply, unitedIntervalHessian_hi_apply, bealeExactIntHess_lo,
    bealeExactIntHess_hi]
  · fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one] <;>
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact csInf_image_eq_of_bounds (fun x hx ↦ (beale_d00_bounds hx).1) hmem01
        (by rw [hessianMatrix_bealeObj_zero_zero]; norm_num)
    · exact csInf_image_eq_of_bounds (fun x hx ↦ (beale_d01_bounds hx).1) hmem20
        (by rw [hessianMatrix_bealeObj_zero_one]; norm_num)
    · exact csInf_image_eq_of_bounds
        (fun x hx ↦ hessianMatrix_bealeObj_one_zero x ▸ (beale_d01_bounds hx).1) hmem20
        (by rw [hessianMatrix_bealeObj_one_zero, hessianMatrix_bealeObj_zero_one]; norm_num)
    · exact csInf_image_eq_of_bounds (fun x hx ↦ (beale_d11_bounds hx).1) hmem00
        (by rw [hessianMatrix_bealeObj_one_one]; norm_num)
  · fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one] <;>
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact csSup_image_eq_of_bounds (fun x hx ↦ (beale_d00_bounds hx).2) hmem02
        (by rw [hessianMatrix_bealeObj_zero_zero]; norm_num)
    · exact csSup_image_eq_of_bounds (fun x hx ↦ (beale_d01_bounds hx).2) hmem22
        (by rw [hessianMatrix_bealeObj_zero_one]; norm_num)
    · exact csSup_image_eq_of_bounds
        (fun x hx ↦ hessianMatrix_bealeObj_one_zero x ▸ (beale_d01_bounds hx).2) hmem22
        (by rw [hessianMatrix_bealeObj_one_zero, hessianMatrix_bealeObj_zero_one]; norm_num)
    · exact csSup_image_eq_of_bounds (fun x hx ↦ (beale_d11_bounds hx).2) hmem22
        (by rw [hessianMatrix_bealeObj_one_one]; norm_num)

private lemma finTwo_inf'_eq (g : Fin 2 → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty g = min (g 0) (g 1) := by
  refine le_antisymm
    (le_min (Finset.inf'_le g (Finset.mem_univ 0)) (Finset.inf'_le g (Finset.mem_univ 1)))
    (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_)
  fin_cases i
  · exact min_le_left _ _
  · exact min_le_right _ _

private lemma finTwo_erase_zero :
    (Finset.univ.erase (0 : Fin 2)) = {1} := by decide

private lemma finTwo_erase_one :
    (Finset.univ.erase (1 : Fin 2)) = {0} := by decide

/-- Exact GGN eigenvalue lower bound `-860` on `bealeGaolIntHess`. -/
theorem ggnEigenLowerBound_bealeGaolIntHess :
    ggnEigenLowerBound bealeGaolIntHess = -860 := by
  rw [ggnEigenLowerBound_def, IntervalMatrix.gershgorinLowerBound_def, finTwo_inf'_eq,
    IntervalMatrix.gershgorinRowLower_def, IntervalMatrix.gershgorinRowLower_def,
    finTwo_erase_zero, finTwo_erase_one]
  norm_num

/-- Exact GGN eigenvalue lower bound `-860` on `bealeExactIntHess`. -/
theorem ggnEigenLowerBound_bealeExactIntHess :
    ggnEigenLowerBound bealeExactIntHess = -860 := by
  rw [ggnEigenLowerBound_def, IntervalMatrix.gershgorinLowerBound_def, finTwo_inf'_eq,
    IntervalMatrix.gershgorinRowLower_def, IntervalMatrix.gershgorinRowLower_def,
    finTwo_erase_zero, finTwo_erase_one]
  norm_num

private lemma isHermitian_minEigenvalue_fin_two_eq {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsHermitian) :
    hM.minEigenvalue =
      (M 0 0 + M 1 1 - Real.sqrt ((M 0 0 - M 1 1) ^ 2 + 4 * (M 0 1) ^ 2)) / 2 := by
  have hsym : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM
  have h10 : M 1 0 = M 0 1 := congrFun (congrFun hsym 0) 1
  rw [hM.minEigenvalue_fin_two]
  simp only [RCLike.re_to_real, Matrix.trace_fin_two, Matrix.det_fin_two, h10]
  congr 2
  ring_nf

private lemma realSpectralRadius_fin_two_of_symm_nonneg {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsHermitian) (hnn : ∀ i j : Fin 2, 0 ≤ M i j) :
    M.realSpectralRadius =
      (M 0 0 + M 1 1 + Real.sqrt ((M 0 0 - M 1 1) ^ 2 + 4 * (M 0 1) ^ 2)) / 2 := by
  have hsym : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM
  have h10 : M 1 0 = M 0 1 := congrFun (congrFun hsym 0) 1
  rw [Matrix.realSpectralRadius_eq_perronRoot, ← hM.eigenvalues₀_zero_eq_perronRoot hnn,
    ← Matrix.IsHermitian.maxEigenvalue_def, hM.maxEigenvalue_fin_two]
  simp only [RCLike.re_to_real, Matrix.trace_fin_two, Matrix.det_fin_two, h10]
  congr 2
  ring_nf

private lemma sqrt_1659970_bounds :
    (1288398 / 1000 : ℝ) < Real.sqrt 1659970 ∧ Real.sqrt 1659970 < 1288399 / 1000 :=
  ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num),
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

private lemma sqrt_1897330_bounds :
    (1377436 / 1000 : ℝ) < Real.sqrt 1897330 ∧ Real.sqrt 1897330 < 1377437 / 1000 :=
  ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num),
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

private lemma sqrt_1765314_bounds :
    (1328651 / 1000 : ℝ) < Real.sqrt 1765314 ∧ Real.sqrt 1765314 < 1328652 / 1000 :=
  ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num),
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

private lemma sqrt_1782514_bounds :
    (1335108 / 1000 : ℝ) < Real.sqrt 1782514 ∧ Real.sqrt 1782514 < 1335109 / 1000 :=
  ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num),
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

private lemma sqrt_3992689_bounds :
    (1998171 / 1000 : ℝ) < Real.sqrt 3992689 ∧ Real.sqrt 3992689 < 1998172 / 1000 :=
  ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num),
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

private lemma sqrt_4486453_bounds :
    (2118124 / 1000 : ℝ) < Real.sqrt 4486453 ∧ Real.sqrt 4486453 < 2118125 / 1000 :=
  ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num),
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

private lemma sqrt_4027189_bounds :
    (2006785 / 1000 : ℝ) < Real.sqrt 4027189 ∧ Real.sqrt 4027189 < 2006786 / 1000 :=
  ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num),
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

/-- Certified numerical enclosure `(-1332.925, -1332.915)` for the diagonal-radius `E`-matrix
eigenvalue lower bound on `bealeGaolIntHess` (matching `-1332.92`). -/
theorem emDiagEigenLowerBound_bealeGaolIntHess (hsym : bealeGaolIntHess.IsSymmetric) :
    emDiagEigenLowerBound bealeGaolIntHess hsym ∈ Set.Ioo (-1332.925) (-1332.915) := by
  rw [emDiagEigenLowerBound_def, isHermitian_minEigenvalue_fin_two_eq,
    realSpectralRadius_fin_two_of_symm_nonneg hsym.isHermitian_rad bealeGaolIntHess.rad_nonneg]
  have hval : (bealeGaolIntHess.mid 0 0 + bealeGaolIntHess.mid 1 1 -
        Real.sqrt ((bealeGaolIntHess.mid 0 0 - bealeGaolIntHess.mid 1 1) ^ 2 +
          4 * (bealeGaolIntHess.mid 0 1) ^ 2)) / 2 -
      (bealeGaolIntHess.rad 0 0 + bealeGaolIntHess.rad 1 1 +
        Real.sqrt ((bealeGaolIntHess.rad 0 0 - bealeGaolIntHess.rad 1 1) ^ 2 +
          4 * (bealeGaolIntHess.rad 0 1) ^ 2)) / 2 =
      -(Real.sqrt 1659970 + Real.sqrt 1897330) / 2 := by
    simp [IntervalMatrix.mid_apply, IntervalMatrix.rad_apply]
    norm_num
    ring
  rw [hval, mem_Ioo]
  have h1 := sqrt_1659970_bounds
  have h2 := sqrt_1897330_bounds
  exact ⟨by linarith, by linarith⟩

/-- Certified numerical enclosure `(-1331.885, -1331.875)` for the diagonal-radius `E`-matrix
eigenvalue lower bound on `bealeExactIntHess` (matching `-1331.88`). -/
theorem emDiagEigenLowerBound_bealeExactIntHess (hsym : bealeExactIntHess.IsSymmetric) :
    emDiagEigenLowerBound bealeExactIntHess hsym ∈ Set.Ioo (-1331.885) (-1331.875) := by
  rw [emDiagEigenLowerBound_def, isHermitian_minEigenvalue_fin_two_eq,
    realSpectralRadius_fin_two_of_symm_nonneg hsym.isHermitian_rad bealeExactIntHess.rad_nonneg]
  have hval : (bealeExactIntHess.mid 0 0 + bealeExactIntHess.mid 1 1 -
        Real.sqrt ((bealeExactIntHess.mid 0 0 - bealeExactIntHess.mid 1 1) ^ 2 +
          4 * (bealeExactIntHess.mid 0 1) ^ 2)) / 2 -
      (bealeExactIntHess.rad 0 0 + bealeExactIntHess.rad 1 1 +
        Real.sqrt ((bealeExactIntHess.rad 0 0 - bealeExactIntHess.rad 1 1) ^ 2 +
          4 * (bealeExactIntHess.rad 0 1) ^ 2)) / 2 =
      -(Real.sqrt 1765314 + Real.sqrt 1782514) / 2 := by
    simp [IntervalMatrix.mid_apply, IntervalMatrix.rad_apply]
    norm_num
    ring
  rw [hval, mem_Ioo]
  have h1 := sqrt_1765314_bounds
  have h2 := sqrt_1782514_bounds
  exact ⟨by linarith, by linarith⟩

/-- Certified numerical enclosure `(-2058.155, -2058.145)` for the full-radius `E`-matrix
eigenvalue lower bound (`E = A.rad`) on `bealeGaolIntHess`. -/
theorem emRadEigenLowerBound_bealeGaolIntHess (hsym : bealeGaolIntHess.IsSymmetric) :
    emRadEigenLowerBound bealeGaolIntHess hsym ∈ Set.Ioo (-2058.155) (-2058.145) := by
  have hnn : ∀ i j : Fin 2, 0 ≤ (bealeGaolIntHess.modRad + bealeGaolIntHess.rad) i j :=
    fun i j ↦ add_nonneg (bealeGaolIntHess.modRad_nonneg i j) (bealeGaolIntHess.rad_nonneg i j)
  rw [emRadEigenLowerBound_def, isHermitian_minEigenvalue_fin_two_eq,
    realSpectralRadius_fin_two_of_symm_nonneg
      (hsym.isHermitian_modRad.add hsym.isHermitian_rad) hnn]
  have hval : ((bealeGaolIntHess.modMid + bealeGaolIntHess.rad) 0 0 +
          (bealeGaolIntHess.modMid + bealeGaolIntHess.rad) 1 1 -
        Real.sqrt (((bealeGaolIntHess.modMid + bealeGaolIntHess.rad) 0 0 -
            (bealeGaolIntHess.modMid + bealeGaolIntHess.rad) 1 1) ^ 2 +
          4 * ((bealeGaolIntHess.modMid + bealeGaolIntHess.rad) 0 1) ^ 2)) / 2 -
      ((bealeGaolIntHess.modRad + bealeGaolIntHess.rad) 0 0 +
          (bealeGaolIntHess.modRad + bealeGaolIntHess.rad) 1 1 +
        Real.sqrt (((bealeGaolIntHess.modRad + bealeGaolIntHess.rad) 0 0 -
            (bealeGaolIntHess.modRad + bealeGaolIntHess.rad) 1 1) ^ 2 +
          4 * ((bealeGaolIntHess.modRad + bealeGaolIntHess.rad) 0 1) ^ 2)) / 2 =
      -(Real.sqrt 3992689 + Real.sqrt 4486453) / 2 := by
    simp [IntervalMatrix.modMid_apply, IntervalMatrix.modRad_apply,
      IntervalMatrix.mid_apply, IntervalMatrix.rad_apply]
    norm_num
    ring
  rw [hval, mem_Ioo]
  have h1 := sqrt_3992689_bounds
  have h2 := sqrt_4486453_bounds
  exact ⟨by linarith, by linarith⟩

/-- Certified numerical enclosure `(-2002.485, -2002.475)` for the full-radius `E`-matrix
eigenvalue lower bound (`E = A.rad`) on `bealeExactIntHess`. -/
theorem emRadEigenLowerBound_bealeExactIntHess (hsym : bealeExactIntHess.IsSymmetric) :
    emRadEigenLowerBound bealeExactIntHess hsym ∈ Set.Ioo (-2002.485) (-2002.475) := by
  have hnn : ∀ i j : Fin 2, 0 ≤ (bealeExactIntHess.modRad + bealeExactIntHess.rad) i j :=
    fun i j ↦ add_nonneg (bealeExactIntHess.modRad_nonneg i j) (bealeExactIntHess.rad_nonneg i j)
  rw [emRadEigenLowerBound_def, isHermitian_minEigenvalue_fin_two_eq,
    realSpectralRadius_fin_two_of_symm_nonneg
      (hsym.isHermitian_modRad.add hsym.isHermitian_rad) hnn]
  have hval : ((bealeExactIntHess.modMid + bealeExactIntHess.rad) 0 0 +
          (bealeExactIntHess.modMid + bealeExactIntHess.rad) 1 1 -
        Real.sqrt (((bealeExactIntHess.modMid + bealeExactIntHess.rad) 0 0 -
            (bealeExactIntHess.modMid + bealeExactIntHess.rad) 1 1) ^ 2 +
          4 * ((bealeExactIntHess.modMid + bealeExactIntHess.rad) 0 1) ^ 2)) / 2 -
      ((bealeExactIntHess.modRad + bealeExactIntHess.rad) 0 0 +
          (bealeExactIntHess.modRad + bealeExactIntHess.rad) 1 1 +
        Real.sqrt (((bealeExactIntHess.modRad + bealeExactIntHess.rad) 0 0 -
            (bealeExactIntHess.modRad + bealeExactIntHess.rad) 1 1) ^ 2 +
          4 * ((bealeExactIntHess.modRad + bealeExactIntHess.rad) 0 1) ^ 2)) / 2 =
      -(Real.sqrt 3992689 + Real.sqrt 4027189) / 2 := by
    simp [IntervalMatrix.modMid_apply, IntervalMatrix.modRad_apply,
      IntervalMatrix.mid_apply, IntervalMatrix.rad_apply]
    norm_num
    ring
  rw [hval, mem_Ioo]
  have h1 := sqrt_3992689_bounds
  have h2 := sqrt_4027189_bounds
  exact ⟨by linarith, by linarith⟩

/-- Certified numerical enclosure `(-2581.445, -2581.435)` for the Mori–Kokame eigenvalue lower
bound on `bealeGaolIntHess` (matching `-2581.44`). -/
theorem mkEigenLowerBound_bealeGaolIntHess (hsym : bealeGaolIntHess.IsSymmetric) :
    mkEigenLowerBound bealeGaolIntHess hsym ∈ Set.Ioo (-2581.445) (-2581.435) := by
  have hnn : ∀ i j : Fin 2, 0 ≤ (bealeGaolIntHess.hi - bealeGaolIntHess.lo) i j :=
    fun i j ↦ sub_nonneg.mpr (bealeGaolIntHess.le i j)
  rw [mkEigenLowerBound_def, isHermitian_minEigenvalue_fin_two_eq,
    realSpectralRadius_fin_two_of_symm_nonneg hsym.isHermitian_hi_sub_lo hnn]
  have hsq1 : Real.sqrt (19044 : ℝ) = 138 := by
    rw [show (19044 : ℝ) = 138 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq2 : Real.sqrt (7589320 : ℝ) = 2 * Real.sqrt 1897330 := by
    rw [show (7589320 : ℝ) = 2 ^ 2 * 1897330 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hval : (bealeGaolIntHess.lo 0 0 + bealeGaolIntHess.lo 1 1 -
        Real.sqrt ((bealeGaolIntHess.lo 0 0 - bealeGaolIntHess.lo 1 1) ^ 2 +
          4 * (bealeGaolIntHess.lo 0 1) ^ 2)) / 2 -
      ((bealeGaolIntHess.hi - bealeGaolIntHess.lo) 0 0 +
          (bealeGaolIntHess.hi - bealeGaolIntHess.lo) 1 1 +
        Real.sqrt (((bealeGaolIntHess.hi - bealeGaolIntHess.lo) 0 0 -
            (bealeGaolIntHess.hi - bealeGaolIntHess.lo) 1 1) ^ 2 +
          4 * ((bealeGaolIntHess.hi - bealeGaolIntHess.lo) 0 1) ^ 2)) / 2 =
      -1204 - Real.sqrt 1897330 := by
    simp only [bealeGaolIntHess_lo, bealeGaolIntHess_hi, Matrix.sub_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num [hsq1, hsq2]
    ring
  rw [hval, mem_Ioo]
  have h2 := sqrt_1897330_bounds
  exact ⟨by linarith, by linarith⟩

/-- Certified numerical enclosure `(-2475.115, -2475.105)` for the Mori–Kokame eigenvalue lower
bound on `bealeExactIntHess` (matching `-2475.11`). -/
theorem mkEigenLowerBound_bealeExactIntHess (hsym : bealeExactIntHess.IsSymmetric) :
    mkEigenLowerBound bealeExactIntHess hsym ∈ Set.Ioo (-2475.115) (-2475.105) := by
  have hnn : ∀ i j : Fin 2, 0 ≤ (bealeExactIntHess.hi - bealeExactIntHess.lo) i j :=
    fun i j ↦ sub_nonneg.mpr (bealeExactIntHess.le i j)
  rw [mkEigenLowerBound_def, isHermitian_minEigenvalue_fin_two_eq,
    realSpectralRadius_fin_two_of_symm_nonneg hsym.isHermitian_hi_sub_lo hnn]
  have hsq1 : Real.sqrt (100 : ℝ) = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq2 : Real.sqrt (7130056 : ℝ) = 2 * Real.sqrt 1782514 := by
    rw [show (7130056 : ℝ) = 2 ^ 2 * 1782514 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hval : (bealeExactIntHess.lo 0 0 + bealeExactIntHess.lo 1 1 -
        Real.sqrt ((bealeExactIntHess.lo 0 0 - bealeExactIntHess.lo 1 1) ^ 2 +
          4 * (bealeExactIntHess.lo 0 1) ^ 2)) / 2 -
      ((bealeExactIntHess.hi - bealeExactIntHess.lo) 0 0 +
          (bealeExactIntHess.hi - bealeExactIntHess.lo) 1 1 +
        Real.sqrt (((bealeExactIntHess.hi - bealeExactIntHess.lo) 0 0 -
            (bealeExactIntHess.hi - bealeExactIntHess.lo) 1 1) ^ 2 +
          4 * ((bealeExactIntHess.hi - bealeExactIntHess.lo) 0 1) ^ 2)) / 2 =
      -1140 - Real.sqrt 1782514 := by
    simp only [bealeExactIntHess_lo, bealeExactIntHess_hi, Matrix.sub_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num [hsq1, hsq2]
    ring
  rw [hval, mem_Ioo]
  have h2 := sqrt_1782514_bounds
  exact ⟨by linarith, by linarith⟩

/-- Strict ordering `MK < EM(rad) < EM(diag) < GGN` on `bealeGaolIntHess`, certifying that GGN
yields the tightest minimum-eigenvalue lower bound on this benchmark enclosure. -/
theorem eigenLowerBounds_strict_order_bealeGaolIntHess (hsym : bealeGaolIntHess.IsSymmetric) :
    mkEigenLowerBound bealeGaolIntHess hsym < emRadEigenLowerBound bealeGaolIntHess hsym ∧
      emRadEigenLowerBound bealeGaolIntHess hsym < emDiagEigenLowerBound bealeGaolIntHess hsym ∧
      emDiagEigenLowerBound bealeGaolIntHess hsym < ggnEigenLowerBound bealeGaolIntHess := by
  have hmk := (mem_Ioo.mp (mkEigenLowerBound_bealeGaolIntHess hsym)).2
  have hrad := mem_Ioo.mp (emRadEigenLowerBound_bealeGaolIntHess hsym)
  have hdiag := mem_Ioo.mp (emDiagEigenLowerBound_bealeGaolIntHess hsym)
  rw [ggnEigenLowerBound_bealeGaolIntHess]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Strict ordering `MK < EM(rad) < EM(diag) < GGN` on `bealeExactIntHess`, certifying that GGN
yields the tightest minimum-eigenvalue lower bound on the exact united interval Hessian as well. -/
theorem eigenLowerBounds_strict_order_bealeExactIntHess (hsym : bealeExactIntHess.IsSymmetric) :
    mkEigenLowerBound bealeExactIntHess hsym < emRadEigenLowerBound bealeExactIntHess hsym ∧
      emRadEigenLowerBound bealeExactIntHess hsym < emDiagEigenLowerBound bealeExactIntHess hsym ∧
      emDiagEigenLowerBound bealeExactIntHess hsym < ggnEigenLowerBound bealeExactIntHess := by
  have hmk := (mem_Ioo.mp (mkEigenLowerBound_bealeExactIntHess hsym)).2
  have hrad := mem_Ioo.mp (emRadEigenLowerBound_bealeExactIntHess hsym)
  have hdiag := mem_Ioo.mp (emDiagEigenLowerBound_bealeExactIntHess hsym)
  rw [ggnEigenLowerBound_bealeExactIntHess]
  exact ⟨by linarith, by linarith, by linarith⟩

end BealeExample

end Papers.arxiv_2510_22342
