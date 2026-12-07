module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongseok Lim, Kyeongsik Nam, Jinwon Sohn,
   "Monotone Curve Estimation via Convex Duality", arXiv:2501.06975 (v2),
   https://arxiv.org/abs/2501.06975v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.MonotoneOperator.Fitzpatrick

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Data.EReal.BigOperators
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Core Definitions and Monotone Curve Parametrization

Core definitions and elementary properties for the monotone curve estimation framework of
*Monotone Curve Estimation via Convex Duality* (`arXiv:2501.06975v2`):

- Coordinatewise monotone sets in $\mathbb{R}^k$, maximal monotonicity, the diagonal coordinate
  $s(\mathbf{x}) = \sum_{i=1}^k x_i$, and the diagonal monotone curve parametrization
  $\gamma = s_\Gamma^{-1}$.
- Proper, lower-semicontinuous, convex extended-real functionals $\mathcal{A}(\mathcal{H})$ on a
  Hilbert space $\mathcal{H}$, contact sets, and mutual Fenchel conjugacy.
- Multi-dimensional cost $c(\mathbf{x}) = \sum_{i<j} x_i x_j$, duality loss
  $H(\mathbf{x}; \mathbf{f})$, $c$-conjugate tuples, quadratic lift $g_i = f_i + x^2/2$, and
  Moreau/proximal curve $\gamma_{\mathbf{f}}(s) = (\mathrm{prox}_{f_i}(s))_{i=1}^k$.
- Admissible class $\mathcal{C}_{\mathbf{m}} \subset C^2(\mathbb{R})$ and the optimization
  objectives for monotone curve estimation (both fixed-coordinate and orthogonally transformed)
  plus the neural-network surrogate objective.

## Main declarations

- `Papers.arxiv_2501_06975.diagSum`, `IsCoordMonotone`, `IsMaxCoordMonotone`,
  `diagImage`, `monotoneCurve`: §2.1 diagonal parametrization and maximal monotonicity.
- `Papers.arxiv_2501_06975.IsProperLscConvex`, `contactSetH`, `IsDualityH`,
  `IsMutuallyConjugate`, `diagSumH`, `toSetOp`: §2.2 Hilbert-space convex duality notions.
- `Papers.arxiv_2501_06975.multiCost`, `lossH`, `IsInDuality`, `cTransformTuple`,
  `IsCConjugate`, `zeroSetGamma`, `quadHalf`, `quadLift`, `tildeCost`, `tildeLossH`,
  `tildeCTransformTuple`, `IsTildeCConjugate`, `curveFromTuple`: §2.3–§2.4 multi-dimensional
  duality objects.
- `Papers.arxiv_2501_06975.admissibleClass`, `lossIntegrand`, `lossObjective`,
  `IsDualityMinimizer`, `IsCConjMinimizer`, `orthoAct`, `orthoLossObjective`,
  `IsOrthoDualityMinimizer`, `IsOrthoCConjMinimizer`, `orthoCurve`, `nnSurrogateObjective`:
  §2.5, §3.1, and §4 estimation problems and objectives.

## Source correspondence

- `MonotoneCurve.tex` lines 495–505 (§2.1): `IsCoordMonotone`, `IsMaxCoordMonotone`,
  `diagSum`, `diagImage`, `monotoneCurve`, `diagSum_injOn`, `monotoneOn_monotoneCurve_comp`,
  `isMaxCoordMonotone_iff_diagImage_eq_univ`.
- `MonotoneCurve.tex` lines 509–516 (§2.2): `IsProperLscConvex`, `contactSetH`,
  `IsMutuallyConjugate`, `diagSumH`.
- `MonotoneCurve.tex` lines 528–569 (§2.3–§2.4): `multiCost`, `lossH`, `IsInDuality`,
  `cTransformTuple`, `IsCConjugate`, `zeroSetGamma`, `quadLift`, `tildeLossH`, `curveFromTuple`.
- `MonotoneCurve.tex` lines 574–634, 678–683 (§2.5, §3.1, §4): `admissibleClass`,
  `lossObjective`, `IsDualityMinimizer`, `IsCConjMinimizer`, `orthoLossObjective`,
  `nnSurrogateObjective`.

## Formalization notes

None in the definitions collected in this module; see `HilbertDuality.lean` and
`MultiMarginalCharacterization.lean` (and `README.md`) for the Case-1 statement repairs in §2.2
and §2.3–§2.4.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_06975

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace Matrix

/-! ### Section 2.1: Coordinatewise monotone sets and diagonal parametrization -/

section MonotoneSet

/-- The diagonal coordinate $s(\mathbf{x}) = \sum_{i=1}^k x_i$ on $\mathbb{R}^k$. -/
def diagSum {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) : ℝ := ∑ i : Fin k, x.ofLp i

theorem diagSum_def {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) :
    diagSum x = ∑ i : Fin k, x.ofLp i := (rfl)

@[simp, grind =]
theorem diagSum_apply {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) :
    diagSum x = ∑ i : Fin k, x.ofLp i := (rfl)

theorem diagSum_zero (k : ℕ) : diagSum (0 : EuclideanSpace ℝ (Fin k)) = 0 := by
  simp

theorem diagSum_add {k : ℕ} (x y : EuclideanSpace ℝ (Fin k)) :
    diagSum (x + y) = diagSum x + diagSum y := by
  simp [Finset.sum_add_distrib]

theorem diagSum_sub {k : ℕ} (x y : EuclideanSpace ℝ (Fin k)) :
    diagSum (x - y) = diagSum x - diagSum y := by
  simp [Finset.sum_sub_distrib]

theorem diagSum_smul {k : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    diagSum (c • x) = c * diagSum x := by
  simp [Finset.mul_sum]

theorem continuous_diagSum (k : ℕ) : Continuous (diagSum (k := k)) := by
  rw [show (diagSum (k := k)) = fun x ↦ ∑ i : Fin k, (EuclideanSpace.proj i) x by
    ext x; simp]
  exact continuous_finsetSum _ fun i _ ↦ (EuclideanSpace.proj i).continuous

theorem measurable_diagSum (k : ℕ) : Measurable (diagSum (k := k)) :=
  (continuous_diagSum k).measurable

/-- A set $\Gamma \subseteq \mathbb{R}^k$ is coordinatewise monotone if for all
$\mathbf{a}, \mathbf{b} \in \Gamma$ and $i, j \in [k]$, $(b_i - a_i)(b_j - a_j) \ge 0$. -/
def IsCoordMonotone {k : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin k))) : Prop :=
  ∀ a ∈ Γ, ∀ b ∈ Γ, ∀ i j : Fin k, 0 ≤ (b.ofLp i - a.ofLp i) * (b.ofLp j - a.ofLp j)

theorem isCoordMonotone_def {k : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin k))) :
    IsCoordMonotone Γ ↔
      ∀ a ∈ Γ, ∀ b ∈ Γ, ∀ i j : Fin k, 0 ≤ (b.ofLp i - a.ofLp i) * (b.ofLp j - a.ofLp j) :=
  Iff.rfl

/-- Equivalence between product-nonnegativity $(b_i - a_i)(b_j - a_j) \ge 0$ and pairwise total
coordinatewise orderability $\mathbf{b} \le \mathbf{a} \lor \mathbf{a} \le \mathbf{b}$. -/
theorem isCoordMonotone_iff_forall_le_or_ge {k : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin k))) :
    IsCoordMonotone Γ ↔
      ∀ a ∈ Γ, ∀ b ∈ Γ, (∀ i : Fin k, b.ofLp i ≤ a.ofLp i) ∨
        (∀ i : Fin k, a.ofLp i ≤ b.ofLp i) := by
  constructor
  · intro hΓ a ha b hb
    by_cases h : ∀ i : Fin k, a.ofLp i ≤ b.ofLp i
    · exact Or.inr h
    · push Not at h
      obtain ⟨i₀, hi₀⟩ := h
      left
      intro j
      have hmul := hΓ a ha b hb i₀ j
      have hneg : b.ofLp i₀ - a.ofLp i₀ < 0 := sub_neg.mpr hi₀
      have hle : b.ofLp j - a.ofLp j ≤ 0 := nonpos_of_mul_nonneg_right hmul hneg
      linarith
  · intro hΓ a ha b hb i j
    rcases hΓ a ha b hb with h | h
    · have hi : b.ofLp i - a.ofLp i ≤ 0 := sub_nonpos.mpr (h i)
      have hj : b.ofLp j - a.ofLp j ≤ 0 := sub_nonpos.mpr (h j)
      exact mul_nonneg_of_nonpos_of_nonpos hi hj
    · have hi : 0 ≤ b.ofLp i - a.ofLp i := sub_nonneg.mpr (h i)
      have hj : 0 ≤ b.ofLp j - a.ofLp j := sub_nonneg.mpr (h j)
      exact mul_nonneg hi hj

theorem isCoordMonotone_mono {k : ℕ} {Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin k))}
    (hsub : Γ₁ ⊆ Γ₂) (hΓ₂ : IsCoordMonotone Γ₂) : IsCoordMonotone Γ₁ :=
  fun a ha b hb i j ↦ hΓ₂ a (hsub ha) b (hsub hb) i j

/-- A monotone set $\Gamma \subseteq \mathbb{R}^k$ is maximally monotone if no proper superset
of $\Gamma$ is coordinatewise monotone. -/
def IsMaxCoordMonotone {k : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin k))) : Prop :=
  IsCoordMonotone Γ ∧ ∀ Γ' : Set (EuclideanSpace ℝ (Fin k)), IsCoordMonotone Γ' → Γ ⊆ Γ' → Γ' = Γ

theorem isMaxCoordMonotone_def {k : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin k))) :
    IsMaxCoordMonotone Γ ↔
      IsCoordMonotone Γ ∧
        ∀ Γ' : Set (EuclideanSpace ℝ (Fin k)), IsCoordMonotone Γ' → Γ ⊆ Γ' → Γ' = Γ :=
  Iff.rfl

/-- The diagonal projection $S(\Gamma) = \{s(\mathbf{x}) \mid \mathbf{x} \in \Gamma\}$. -/
def diagImage {k : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin k))) : Set ℝ :=
  diagSum '' Γ

theorem diagImage_def {k : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin k))) :
    diagImage Γ = diagSum '' Γ := (rfl)

@[simp, grind =]
theorem mem_diagImage_iff {k : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin k))} {s : ℝ} :
    s ∈ diagImage Γ ↔ ∃ x ∈ Γ, diagSum x = s :=
  Iff.rfl

/-- On any coordinatewise monotone set $\Gamma \subseteq \mathbb{R}^k$, the diagonal coordinate
$s_\Gamma : \Gamma \to S(\Gamma)$ is injective (hence bijective onto $S(\Gamma)$). -/
theorem diagSum_injOn {k : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin k))} (hΓ : IsCoordMonotone Γ) :
    Set.InjOn diagSum Γ := by
  intro a ha b hb hsum
  have hord := (isCoordMonotone_iff_forall_le_or_ge Γ).mp hΓ a ha b hb
  ext i
  rcases hord with h | h
  · have hle : ∀ j ∈ Finset.univ, b.ofLp j ≤ a.ofLp j := fun j _ ↦ h j
    have heq : ∑ j : Fin k, b.ofLp j = ∑ j : Fin k, a.ofLp j := hsum.symm
    exact ((Finset.sum_eq_sum_iff_of_le hle).mp heq i (Finset.mem_univ i)).symm
  · have hle : ∀ j ∈ Finset.univ, a.ofLp j ≤ b.ofLp j := fun j _ ↦ h j
    have heq : ∑ j : Fin k, a.ofLp j = ∑ j : Fin k, b.ofLp j := hsum
    exact (Finset.sum_eq_sum_iff_of_le hle).mp heq i (Finset.mem_univ i)

/-- The monotone curve $\gamma = s_\Gamma^{-1} : S(\Gamma) \to \Gamma$ parametrizing $\Gamma$ by
the diagonal coordinate $s$ (returning `0` outside `diagImage Γ`). -/
def monotoneCurve {k : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin k))) (s : ℝ) :
    EuclideanSpace ℝ (Fin k) := by
  classical exact if h : ∃ x ∈ Γ, diagSum x = s then h.choose else 0

theorem monotoneCurve_def {k : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin k))) (s : ℝ) :
    monotoneCurve Γ s =
      @dite (EuclideanSpace ℝ (Fin k)) (∃ x ∈ Γ, diagSum x = s) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ 0) :=
  (rfl)

theorem monotoneCurve_mem_of_mem {k : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin k))} {s : ℝ}
    (hs : s ∈ diagImage Γ) : monotoneCurve Γ s ∈ Γ := by
  classical
  have h : ∃ x ∈ Γ, diagSum x = s := hs
  rw [monotoneCurve_def]
  simp only [h, ↓reduceDIte]
  exact h.choose_spec.1

theorem diagSum_monotoneCurve_of_mem {k : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin k))} {s : ℝ}
    (hs : s ∈ diagImage Γ) : diagSum (monotoneCurve Γ s) = s := by
  classical
  have h : ∃ x ∈ Γ, diagSum x = s := hs
  rw [monotoneCurve_def]
  simp only [h, ↓reduceDIte]
  exact h.choose_spec.2

theorem monotoneCurve_diagSum_of_mem {k : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin k))}
    (hΓ : IsCoordMonotone Γ) {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ Γ) :
    monotoneCurve Γ (diagSum x) = x := by
  have hs : diagSum x ∈ diagImage Γ := ⟨x, hx, rfl⟩
  exact diagSum_injOn hΓ (monotoneCurve_mem_of_mem hs) hx (diagSum_monotoneCurve_of_mem hs)

theorem monotoneCurve_eq_iff {k : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin k))}
    (hΓ : IsCoordMonotone Γ) {s : ℝ} (hs : s ∈ diagImage Γ)
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ Γ) :
    monotoneCurve Γ s = x ↔ diagSum x = s := by
  constructor
  · intro h; rw [← h, diagSum_monotoneCurve_of_mem hs]
  · intro h; rw [← h, monotoneCurve_diagSum_of_mem hΓ hx]

/-- Each coordinate component $\gamma_i$ of the monotone curve $\gamma = s_\Gamma^{-1}$ is
nondecreasing on $S(\Gamma)$. -/
theorem monotoneOn_monotoneCurve_comp {k : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin k))}
    (hΓ : IsCoordMonotone Γ) (i : Fin k) :
    MonotoneOn (fun s ↦ (monotoneCurve Γ s).ofLp i) (diagImage Γ) := by
  intro s₁ hs₁ s₂ hs₂ hle
  have hm₁ := monotoneCurve_mem_of_mem hs₁
  have hm₂ := monotoneCurve_mem_of_mem hs₂
  rcases (isCoordMonotone_iff_forall_le_or_ge Γ).mp hΓ _ hm₁ _ hm₂ with h | h
  · have hsum_le : diagSum (monotoneCurve Γ s₂) ≤ diagSum (monotoneCurve Γ s₁) :=
      Finset.sum_le_sum fun j _ ↦ h j
    rw [diagSum_monotoneCurve_of_mem hs₂, diagSum_monotoneCurve_of_mem hs₁] at hsum_le
    have hs_eq : s₁ = s₂ := le_antisymm hle hsum_le
    rw [hs_eq]
  · exact h i

/-- A monotone curve $\gamma$ is $1$-Lipschitz on $S(\Gamma)$ with respect to the Euclidean norm. -/
theorem norm_monotoneCurve_sub_le {k : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin k))}
    (hΓ : IsCoordMonotone Γ) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ diagImage Γ) (hs₂ : s₂ ∈ diagImage Γ) :
    ‖monotoneCurve Γ s₁ - monotoneCurve Γ s₂‖ ≤ |s₁ - s₂| := by
  have hsq : ‖monotoneCurve Γ s₁ - monotoneCurve Γ s₂‖ ^ 2 ≤ |s₁ - s₂| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsign : ∀ i j : Fin k,
        0 ≤ ((monotoneCurve Γ s₁).ofLp i - (monotoneCurve Γ s₂).ofLp i) *
          ((monotoneCurve Γ s₁).ofLp j - (monotoneCurve Γ s₂).ofLp j) :=
      fun i j ↦ hΓ _ (monotoneCurve_mem_of_mem hs₂) _ (monotoneCurve_mem_of_mem hs₁) i j
    have hsum_eq : ∑ i : Fin k,
        ((monotoneCurve Γ s₁).ofLp i - (monotoneCurve Γ s₂).ofLp i) = s₁ - s₂ := by
      have hsub := diagSum_sub (monotoneCurve Γ s₁) (monotoneCurve Γ s₂)
      rw [diagSum_monotoneCurve_of_mem hs₁, diagSum_monotoneCurve_of_mem hs₂] at hsub
      exact hsub
    have hle_sum : ∑ i : Fin k,
        ‖(monotoneCurve Γ s₁).ofLp i - (monotoneCurve Γ s₂).ofLp i‖ ^ 2 ≤
        (∑ i : Fin k, ((monotoneCurve Γ s₁).ofLp i - (monotoneCurve Γ s₂).ofLp i)) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, sq, Finset.mul_sum]
      exact Finset.single_le_sum (fun j _ ↦ hsign i j) (Finset.mem_univ i)
    simpa [hsum_eq, sq_abs] using hle_sum
  nlinarith [norm_nonneg (monotoneCurve Γ s₁ - monotoneCurve Γ s₂), abs_nonneg (s₁ - s₂)]

private lemma exists_coord_max_of_fin {k : ℕ} (hk : 1 ≤ k)
    {Γ : Set (EuclideanSpace ℝ (Fin k))} (hΓ : IsCoordMonotone Γ)
    (a : Fin k → EuclideanSpace ℝ (Fin k)) (ha : ∀ i, a i ∈ Γ) :
    ∃ j : Fin k, ∀ i : Fin k, ∀ m : Fin k, (a i).ofLp m ≤ (a j).ofLp m := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k))
    (fun i ↦ diagSum (a i)) hne
  refine ⟨j, fun i m ↦ ?_⟩
  rcases (isCoordMonotone_iff_forall_le_or_ge Γ).mp hΓ (a i) (ha i) (a j) (ha j) with h | h
  · have hsum_le : diagSum (a j) ≤ diagSum (a i) := Finset.sum_le_sum fun r _ ↦ h r
    have hsum_eq : diagSum (a i) = diagSum (a j) :=
      le_antisymm (hj i (Finset.mem_univ i)) hsum_le
    have hpt : a i = a j := diagSum_injOn hΓ (ha i) (ha j) hsum_eq
    rw [hpt]
  · exact h m

private lemma exists_coord_min_of_fin {k : ℕ} (hk : 1 ≤ k)
    {Γ : Set (EuclideanSpace ℝ (Fin k))} (hΓ : IsCoordMonotone Γ)
    (b : Fin k → EuclideanSpace ℝ (Fin k)) (hb : ∀ i, b i ∈ Γ) :
    ∃ j : Fin k, ∀ i : Fin k, ∀ m : Fin k, (b j).ofLp m ≤ (b i).ofLp m := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin k))
    (fun i ↦ diagSum (b i)) hne
  refine ⟨j, fun i m ↦ ?_⟩
  rcases (isCoordMonotone_iff_forall_le_or_ge Γ).mp hΓ (b j) (hb j) (b i) (hb i) with h | h
  · have hsum_le : diagSum (b i) ≤ diagSum (b j) := Finset.sum_le_sum fun r _ ↦ h r
    have hsum_eq : diagSum (b j) = diagSum (b i) :=
      le_antisymm (hj i (Finset.mem_univ i)) hsum_le
    have hpt : b j = b i := diagSum_injOn hΓ (hb j) (hb i) hsum_eq
    rw [hpt]
  · exact h m

/-- For $k \ge 1$, a coordinatewise monotone set $\Gamma \subseteq \mathbb{R}^k$ is maximally
monotone if and only if its diagonal image is all of $\mathbb{R}$. -/
theorem isMaxCoordMonotone_iff_diagImage_eq_univ {k : ℕ} (hk : 1 ≤ k)
    (Γ : Set (EuclideanSpace ℝ (Fin k))) :
    IsMaxCoordMonotone Γ ↔ IsCoordMonotone Γ ∧ diagImage Γ = Set.univ := by
  classical
  constructor
  · rintro ⟨hΓ, hmax⟩
    refine ⟨hΓ, Set.eq_univ_iff_forall.mpr fun s₀ ↦ ?_⟩
    by_contra hns
    let A : Set (EuclideanSpace ℝ (Fin k)) := {x ∈ Γ | diagSum x < s₀}
    let B : Set (EuclideanSpace ℝ (Fin k)) := {x ∈ Γ | s₀ < diagSum x}
    have hAB : ∀ a ∈ A, ∀ b ∈ B, ∀ i : Fin k, a.ofLp i ≤ b.ofLp i := by
      intro a ha b hb i
      rcases (isCoordMonotone_iff_forall_le_or_ge Γ).mp hΓ a ha.1 b hb.1 with h | h
      · exfalso
        have hsum : diagSum b ≤ diagSum a := Finset.sum_le_sum fun j _ ↦ h j
        linarith [ha.2, hb.2]
      · exact h i
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hA_bdd : ∀ (hA : A.Nonempty) (i : Fin k),
        BddAbove (Set.range fun a : A ↦ a.1.ofLp i) := by
      intro hA i
      refine ⟨hA.some.ofLp i + (s₀ - diagSum hA.some), ?_⟩
      rintro _ ⟨⟨a, ha⟩, rfl⟩
      rcases (isCoordMonotone_iff_forall_le_or_ge Γ).mp hΓ a ha.1 hA.some hA.some_mem.1 with
        h | h
      · have hnonneg : ∀ j : Fin k, 0 ≤ a.ofLp j - hA.some.ofLp j :=
          fun j ↦ sub_nonneg.mpr (h j)
        have hsingle : a.ofLp i - hA.some.ofLp i ≤ ∑ j : Fin k, (a.ofLp j - hA.some.ofLp j) :=
          Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ i)
        have hsum_eq :
            ∑ j : Fin k, (a.ofLp j - hA.some.ofLp j) = diagSum a - diagSum hA.some := by
          simp [Finset.sum_sub_distrib]
        linarith [ha.2]
      · have hpos : 0 < s₀ - diagSum hA.some := sub_pos.mpr hA.some_mem.2
        linarith [h i]
    have hB_bdd : ∀ (hB : B.Nonempty) (i : Fin k),
        BddBelow (Set.range fun b : B ↦ b.1.ofLp i) := by
      intro hB i
      refine ⟨hB.some.ofLp i - (diagSum hB.some - s₀), ?_⟩
      rintro _ ⟨⟨b, hb⟩, rfl⟩
      rcases (isCoordMonotone_iff_forall_le_or_ge Γ).mp hΓ hB.some hB.some_mem.1 b hb.1 with
        h | h
      · have hnonneg : ∀ j : Fin k, 0 ≤ hB.some.ofLp j - b.ofLp j :=
          fun j ↦ sub_nonneg.mpr (h j)
        have hsingle : hB.some.ofLp i - b.ofLp i ≤ ∑ j : Fin k, (hB.some.ofLp j - b.ofLp j) :=
          Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ i)
        have hsum_eq :
            ∑ j : Fin k, (hB.some.ofLp j - b.ofLp j) = diagSum hB.some - diagSum b := by
          simp [Finset.sum_sub_distrib]
        linarith [hb.2]
      · have hpos : 0 < diagSum hB.some - s₀ := sub_pos.mpr hB.some_mem.2
        linarith [h i]
    let supA : Fin k → ℝ := fun i ↦ ⨆ a : A, a.1.ofLp i
    let infB : Fin k → ℝ := fun i ↦ ⨅ b : B, b.1.ofLp i
    have hsum_supA : A.Nonempty → ∑ i : Fin k, supA i ≤ s₀ := by
      intro hA
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hpick : ∀ i : Fin k, ∃ a ∈ A, supA i - ε / (k : ℝ) < a.ofLp i := by
        intro i
        have : Nonempty A := hA.to_subtype
        obtain ⟨a, ha⟩ := exists_lt_of_lt_ciSup (sub_lt_self (supA i) (div_pos hε hk_pos))
        exact ⟨a.1, a.2, ha⟩
      choose a ha_mem ha_lt using hpick
      obtain ⟨j, hj⟩ := exists_coord_max_of_fin hk hΓ a (fun i ↦ (ha_mem i).1)
      calc ∑ i : Fin k, supA i
          ≤ ∑ i : Fin k, ((a i).ofLp i + ε / (k : ℝ)) :=
            Finset.sum_le_sum fun i _ ↦ (sub_lt_iff_lt_add.mp (ha_lt i)).le
        _ ≤ ∑ i : Fin k, ((a j).ofLp i + ε / (k : ℝ)) :=
            Finset.sum_le_sum fun i _ ↦ add_le_add (hj i i) le_rfl
        _ = diagSum (a j) + ε := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_div_cancel₀ _ hk_pos.ne']
            rfl
        _ ≤ s₀ + ε := add_le_add (ha_mem j).2.le le_rfl
    have hsum_infB : B.Nonempty → s₀ ≤ ∑ i : Fin k, infB i := by
      intro hB
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hpick : ∀ i : Fin k, ∃ b ∈ B, b.ofLp i < infB i + ε / (k : ℝ) := by
        intro i
        have : Nonempty B := hB.to_subtype
        obtain ⟨b, hb⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (infB i) (div_pos hε hk_pos))
        exact ⟨b.1, b.2, hb⟩
      choose b hb_mem hb_lt using hpick
      obtain ⟨j, hj⟩ := exists_coord_min_of_fin hk hΓ b (fun i ↦ (hb_mem i).1)
      have hle1 : s₀ ≤ diagSum (b j) := (hb_mem j).2.le
      have hle2 : diagSum (b j) ≤ ∑ i : Fin k, (infB i + ε / (k : ℝ)) :=
        Finset.sum_le_sum fun i _ ↦ (hj i i).trans (hb_lt i).le
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_div_cancel₀ _ hk_pos.ne'] at hle2
      exact hle1.trans hle2
    let l : Fin k → ℝ := fun i ↦
      if A.Nonempty then supA i
      else if B.Nonempty then infB i + (s₀ - ∑ j : Fin k, infB j) / (k : ℝ)
      else s₀ / (k : ℝ)
    let u : Fin k → ℝ := fun i ↦
      if B.Nonempty then infB i
      else if A.Nonempty then supA i + (s₀ - ∑ j : Fin k, supA j) / (k : ℝ)
      else s₀ / (k : ℝ)
    have hl_le_u : ∀ i : Fin k, l i ≤ u i := by
      intro i
      by_cases hA : A.Nonempty <;> by_cases hB : B.Nonempty
      · simp only [l, u, hA, hB, ↓reduceIte]
        have : Nonempty A := hA.to_subtype
        have : Nonempty B := hB.to_subtype
        exact ciSup_le fun ⟨a, ha⟩ ↦ le_ciInf fun ⟨b, hb⟩ ↦ hAB a ha b hb i
      · simp only [l, u, hA, hB, ↓reduceIte]
        have hdiff : 0 ≤ (s₀ - ∑ j : Fin k, supA j) / (k : ℝ) :=
          div_nonneg (sub_nonneg.mpr (hsum_supA hA)) hk_pos.le
        linarith
      · simp only [l, u, hA, hB, ↓reduceIte]
        have hdiff : (s₀ - ∑ j : Fin k, infB j) / (k : ℝ) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hsum_infB hB)) hk_pos.le
        linarith
      · simp [l, u, hA, hB]
    have hsum_l_le : ∑ i : Fin k, l i ≤ s₀ := by
      by_cases hA : A.Nonempty <;> by_cases hB : B.Nonempty
      · simp only [l, hA, ↓reduceIte]; exact hsum_supA hA
      · simp only [l, hA, ↓reduceIte]; exact hsum_supA hA
      · simp only [l, hA, hB, ↓reduceIte, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [mul_div_cancel₀ _ hk_pos.ne']; linarith
      · simp only [l, hA, hB, ↓reduceIte, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [mul_div_cancel₀ _ hk_pos.ne']
    have hsum_le_u : s₀ ≤ ∑ i : Fin k, u i := by
      by_cases hA : A.Nonempty <;> by_cases hB : B.Nonempty
      · simp only [u, hB, ↓reduceIte]; exact hsum_infB hB
      · simp only [u, hA, hB, ↓reduceIte, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [mul_div_cancel₀ _ hk_pos.ne']; linarith
      · simp only [u, hB, ↓reduceIte]; exact hsum_infB hB
      · simp only [u, hA, hB, ↓reduceIte, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [mul_div_cancel₀ _ hk_pos.ne']
    let L : ℝ := ∑ i : Fin k, l i
    let U : ℝ := ∑ i : Fin k, u i
    let θ : ℝ := if L < U then (s₀ - L) / (U - L) else 0
    have hθ0 : 0 ≤ θ := by
      by_cases hLU : L < U
      · simp only [θ, hLU, ↓reduceIte]
        exact div_nonneg (sub_nonneg.mpr hsum_l_le) (sub_pos.mpr hLU).le
      · simp [θ, hLU]
    have hθ1 : θ ≤ 1 := by
      by_cases hLU : L < U
      · simp only [θ, hLU, ↓reduceIte]
        exact (div_le_one (sub_pos.mpr hLU)).mpr (sub_le_sub_right hsum_le_u L)
      · simp [θ, hLU]
    let z : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun i ↦ (1 - θ) * l i + θ * u i
    have hz_sum : diagSum z = s₀ := by
      simp only [diagSum_def, z]
      have hrewrite :
          ∑ i : Fin k, ((1 - θ) * l i + θ * u i) = (1 - θ) * L + θ * U := by
        simp only [L, U, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hrewrite]
      by_cases hLU : L < U
      · simp only [θ, hLU, ↓reduceIte]
        have hne : U - L ≠ 0 := (sub_pos.mpr hLU).ne'
        field_simp
        ring
      · have hL_eq_U : L = U := le_antisymm (Finset.sum_le_sum fun i _ ↦ hl_le_u i)
          (not_lt.mp hLU)
        have hL_eq_s : L = s₀ := le_antisymm hsum_l_le (hL_eq_U ▸ hsum_le_u)
        simp [θ, hL_eq_s]
    have hz_not_mem : z ∉ Γ := fun hz ↦ hns ⟨z, hz, hz_sum⟩
    have hz_l_le : ∀ i : Fin k, l i ≤ z.ofLp i := fun i ↦ by
      change l i ≤ (1 - θ) * l i + θ * u i
      nlinarith [hl_le_u i]
    have hz_le_u : ∀ i : Fin k, z.ofLp i ≤ u i := fun i ↦ by
      change (1 - θ) * l i + θ * u i ≤ u i
      nlinarith [hl_le_u i]
    have hΓ' : IsCoordMonotone (insert z Γ) := by
      rw [isCoordMonotone_iff_forall_le_or_ge]
      intro a ha b hb
      have cmp_with_z : ∀ x ∈ Γ, (∀ i : Fin k, x.ofLp i ≤ z.ofLp i) ∨
          (∀ i : Fin k, z.ofLp i ≤ x.ofLp i) := by
        intro x hx
        rcases lt_trichotomy (diagSum x) s₀ with hlt | heq | hgt
        · left
          have hxA : x ∈ A := ⟨hx, hlt⟩
          have hA : A.Nonempty := ⟨x, hxA⟩
          intro i
          refine le_trans ?_ (hz_l_le i)
          simp only [l, hA, ↓reduceIte]
          exact le_ciSup (hA_bdd hA i) ⟨x, hxA⟩
        · exact False.elim (hns ⟨x, hx, heq⟩)
        · right
          have hxB : x ∈ B := ⟨hx, hgt⟩
          have hB : B.Nonempty := ⟨x, hxB⟩
          intro i
          refine le_trans (hz_le_u i) ?_
          simp only [u, hB, ↓reduceIte]
          exact ciInf_le (hB_bdd hB i) ⟨x, hxB⟩
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact Or.inl fun _ ↦ le_rfl
      · rcases cmp_with_z b hb with h | h
        · exact Or.inl h
        · exact Or.inr h
      · rcases cmp_with_z a ha with h | h
        · exact Or.inr h
        · exact Or.inl h
      · exact (isCoordMonotone_iff_forall_le_or_ge Γ).mp hΓ a ha b hb
    have heq := hmax (insert z Γ) hΓ' (Set.subset_insert z Γ)
    exact hz_not_mem (heq ▸ Set.mem_insert z Γ)
  · rintro ⟨hΓ, hdiag⟩
    refine ⟨hΓ, fun Γ' hΓ' hsub ↦ Set.Subset.antisymm (fun z hz ↦ ?_) hsub⟩
    have hs : diagSum z ∈ diagImage Γ := by rw [hdiag]; trivial
    obtain ⟨x, hx, hxs⟩ := hs
    have heq : z = x := diagSum_injOn hΓ' hz (hsub hx) hxs.symm
    simpa [heq] using hx

/-- Edge-case lemma for $k = 0$: `diagImage Set.univ = {0}` in $\mathbb{R}^0$. -/
theorem diagImage_univ_fin_zero :
    diagImage (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = {0} := by
  ext s
  simp [diagImage_def, eq_comm]

end MonotoneSet

/-! ### Section 2.2: Hilbert-space proper LSC convex functionals and contact sets -/

section HilbertDualityDefs

/-- The class $\mathcal{A}(H)$ of proper, lower-semicontinuous, convex extended-real functionals
on a real topological vector space $H$. -/
def IsProperLscConvex {H : Type*} [TopologicalSpace H] [AddCommGroup H] [Module ℝ H]
    (f : H → EReal) : Prop :=
  TauCeti.IsProper f ∧ LowerSemicontinuous f ∧ Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}

theorem isProperLscConvex_def {H : Type*} [TopologicalSpace H] [AddCommGroup H] [Module ℝ H]
    (f : H → EReal) :
    IsProperLscConvex f ↔
      TauCeti.IsProper f ∧ LowerSemicontinuous f ∧ Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} :=
  Iff.rfl

@[simp, grind =]
theorem isProperLscConvex_iff {H : Type*} [TopologicalSpace H] [AddCommGroup H] [Module ℝ H]
    {f : H → EReal} :
    IsProperLscConvex f ↔
      TauCeti.IsProper f ∧ LowerSemicontinuous f ∧ Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} :=
  Iff.rfl

theorem IsProperLscConvex.isProper {H : Type*} [TopologicalSpace H] [AddCommGroup H] [Module ℝ H]
    {f : H → EReal} (hf : IsProperLscConvex f) : TauCeti.IsProper f := hf.1

theorem IsProperLscConvex.lowerSemicontinuous {H : Type*} [TopologicalSpace H] [AddCommGroup H]
    [Module ℝ H] {f : H → EReal} (hf : IsProperLscConvex f) : LowerSemicontinuous f := hf.2.1

theorem IsProperLscConvex.convex_epigraph {H : Type*} [TopologicalSpace H] [AddCommGroup H]
    [Module ℝ H] {f : H → EReal} (hf : IsProperLscConvex f) :
    Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} := hf.2.2

theorem IsProperLscConvex.ne_bot {H : Type*} [TopologicalSpace H] [AddCommGroup H] [Module ℝ H]
    {f : H → EReal} (hf : IsProperLscConvex f) (x : H) : f x ≠ ⊥ := hf.1.ne_bot x

theorem IsProperLscConvex.exists_ne_top {H : Type*} [TopologicalSpace H] [AddCommGroup H]
    [Module ℝ H] {f : H → EReal} (hf : IsProperLscConvex f) : ∃ x₀ : H, f x₀ ≠ ⊤ :=
  hf.1.exists_ne_top

/-- Any continuous convex function $f : H \to \mathbb{R}$ on a nonempty space defines a member
of $\mathcal{A}(H)$ via coercion into `EReal`. -/
theorem isProperLscConvex_coe {H : Type*} [TopologicalSpace H] [AddCommGroup H] [Module ℝ H]
    [Nonempty H] {f : H → ℝ} (hconv : ConvexOn ℝ Set.univ f) (hcont : Continuous f) :
    IsProperLscConvex (fun x ↦ (f x : EReal)) := by
  refine ⟨TauCeti.isProper_coe f, (EReal.continuous_coe_iff.mpr hcont).lowerSemicontinuous, ?_⟩
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul, EReal.coe_le_coe_iff] at hp hq ⊢
  calc f (a • p.1 + b • q.1)
      ≤ a * f p.1 + b * f q.1 := hconv.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
    _ ≤ a * p.2 + b * q.2 := by nlinarith

/-- The Fenchel–Young contact set $\Gamma_{f,g} = \{(x, y) \in \mathcal{H}^2 \mid
f(x) + g(y) = \langle x, y \rangle\}$. -/
def contactSetH {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f g : H → EReal) : Set (H × H) :=
  {p | f p.1 + g p.2 = (⟪p.1, p.2⟫_ℝ : EReal)}

theorem contactSetH_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f g : H → EReal) :
    contactSetH f g = {p | f p.1 + g p.2 = (⟪p.1, p.2⟫_ℝ : EReal)} := (rfl)

@[simp, grind =]
theorem mem_contactSetH_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f g : H → EReal} {p : H × H} :
    p ∈ contactSetH f g ↔ f p.1 + g p.2 = (⟪p.1, p.2⟫_ℝ : EReal) := Iff.rfl

/-- Hilbert-space duality condition: $f, g \in \mathcal{A}(\mathcal{H})$ and
$f(x) + g(y) \ge \langle x, y \rangle$ for all $x, y \in \mathcal{H}$. -/
def IsDualityH {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f g : H → EReal) : Prop :=
  IsProperLscConvex f ∧ IsProperLscConvex g ∧ ∀ x y : H, (⟪x, y⟫_ℝ : EReal) ≤ f x + g y

theorem isDualityH_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f g : H → EReal) :
    IsDualityH f g ↔
      IsProperLscConvex f ∧ IsProperLscConvex g ∧ ∀ x y : H, (⟪x, y⟫_ℝ : EReal) ≤ f x + g y :=
  Iff.rfl

/-- Two extended-real functions $f, g$ are mutually conjugate when $f^* = g$ and $g^* = f$. -/
def IsMutuallyConjugate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f g : H → EReal) : Prop :=
  TauCeti.fenchelConjugate (innerₗ H) f = g ∧ TauCeti.fenchelConjugate (innerₗ H) g = f

theorem isMutuallyConjugate_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f g : H → EReal) :
    IsMutuallyConjugate f g ↔
      TauCeti.fenchelConjugate (innerₗ H) f = g ∧
        TauCeti.fenchelConjugate (innerₗ H) g = f :=
  Iff.rfl

/-- The diagonal sum image $S(\Gamma) = \{x + y \mid (x, y) \in \Gamma\}$ for
$\Gamma \subseteq \mathcal{H}^2$. -/
def diagSumH {H : Type*} [Add H] (Γ : Set (H × H)) : Set H :=
  (fun p : H × H ↦ p.1 + p.2) '' Γ

theorem diagSumH_def {H : Type*} [Add H] (Γ : Set (H × H)) :
    diagSumH Γ = (fun p : H × H ↦ p.1 + p.2) '' Γ := (rfl)

@[simp, grind =]
theorem mem_diagSumH_iff {H : Type*} [Add H] {Γ : Set (H × H)} {z : H} :
    z ∈ diagSumH Γ ↔ ∃ p ∈ Γ, p.1 + p.2 = z := Iff.rfl

/-- View a subset $\Gamma \subseteq \alpha \times \beta$ as a set-valued operator
$x \mapsto \{y \mid (x, y) \in \Gamma\}$. -/
def toSetOp {α β : Type*} (Γ : Set (α × β)) (x : α) : Set β := {y | (x, y) ∈ Γ}

theorem toSetOp_def {α β : Type*} (Γ : Set (α × β)) (x : α) :
    toSetOp Γ x = {y | (x, y) ∈ Γ} := (rfl)

@[simp, grind =]
theorem mem_toSetOp_iff {α β : Type*} {Γ : Set (α × β)} {x : α} {y : β} :
    y ∈ toSetOp Γ x ↔ (x, y) ∈ Γ := Iff.rfl

theorem isSetMonotone_toSetOp_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Γ : Set (H × H)} :
    MonotoneOperator.IsSetMonotone (toSetOp Γ) ↔
      ∀ a ∈ Γ, ∀ b ∈ Γ, 0 ≤ ⟪b.2 - a.2, b.1 - a.1⟫_ℝ := by
  rw [MonotoneOperator.isSetMonotone_def]
  constructor
  · intro h a ha b hb
    rw [real_inner_comm]
    have h1 : 0 ≤ ⟪a.1 - b.1, a.2 - b.2⟫_ℝ := h ha hb
    rw [show b.1 - a.1 = -(a.1 - b.1) by abel, show b.2 - a.2 = -(a.2 - b.2) by abel,
      inner_neg_neg]
    exact h1
  · intro h x y u v hu hv
    rw [real_inner_comm]
    have h1 := h (x, u) hu (y, v) hv
    rw [show u - v = -(v - u) by abel, show x - y = -(y - x) by abel, inner_neg_neg]
    exact h1

end HilbertDualityDefs

/-! ### Sections 2.3–2.4: Multi-dimensional cost, duality loss, $c$-conjugacy, and curve -/

section MultiDualityDefs

/-- The pairwise cost $c(\mathbf{x}) = \sum_{1 \le i < j \le k} x_i x_j$ on $\mathbb{R}^k$. -/
def multiCost {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∑ i : Fin k, ∑ j : Fin k, if i < j then x.ofLp i * x.ofLp j else 0

theorem multiCost_def {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) :
    multiCost x = ∑ i : Fin k, ∑ j : Fin k, if i < j then x.ofLp i * x.ofLp j else 0 := (rfl)

@[simp, grind =]
theorem multiCost_apply {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) :
    multiCost x = ∑ i : Fin k, ∑ j : Fin k, if i < j then x.ofLp i * x.ofLp j else 0 := (rfl)

theorem continuous_multiCost (k : ℕ) : Continuous (multiCost (k := k)) := by
  rw [show (multiCost (k := k)) = fun x ↦
      ∑ i : Fin k, ∑ j : Fin k, if i < j then (EuclideanSpace.proj i x) * (EuclideanSpace.proj j x)
        else 0 by
    ext x; rfl]
  refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
  by_cases hij : i < j
  · simp only [hij, ↓reduceIte]
    exact (EuclideanSpace.proj i).continuous.mul (EuclideanSpace.proj j).continuous
  · simp only [hij, ↓reduceIte]
    exact continuous_const

/-- The quadratic shift $q(t) = t^2 / 2$. -/
def quadHalf (t : ℝ) : ℝ := t ^ 2 / 2

theorem quadHalf_def (t : ℝ) : quadHalf t = t ^ 2 / 2 := (rfl)

@[simp, grind =]
theorem quadHalf_apply (t : ℝ) : quadHalf t = t ^ 2 / 2 := (rfl)

theorem two_mul_multiCost_eq {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) :
    2 * multiCost x = (diagSum x) ^ 2 - ∑ i : Fin k, (x.ofLp i) ^ 2 := by
  rw [diagSum_def, sq, Finset.sum_mul]
  have hsq :
      (∑ i : Fin k, x.ofLp i * ∑ j : Fin k, x.ofLp j) =
        ∑ i : Fin k, ∑ j : Fin k, x.ofLp i * x.ofLp j := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  rw [hsq, multiCost_def]
  have hsplit : ∀ i j : Fin k,
      x.ofLp i * x.ofLp j =
        (if i < j then x.ofLp i * x.ofLp j else 0) +
        (if j < i then x.ofLp j * x.ofLp i else 0) +
        (if i = j then (x.ofLp i) ^ 2 else 0) := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, hij.not_gt, hij.ne]
    · simp [sq]
    · simp [hji, hji.not_gt, hji.ne', mul_comm]
  have hsum_split :
      (∑ i : Fin k, ∑ j : Fin k, x.ofLp i * x.ofLp j) =
        (∑ i : Fin k, ∑ j : Fin k, if i < j then x.ofLp i * x.ofLp j else 0) +
        (∑ i : Fin k, ∑ j : Fin k, if j < i then x.ofLp j * x.ofLp i else 0) +
        ∑ i : Fin k, ∑ j : Fin k, if i = j then (x.ofLp i) ^ 2 else 0 := by
    calc (∑ i : Fin k, ∑ j : Fin k, x.ofLp i * x.ofLp j)
        = ∑ i : Fin k, ∑ j : Fin k,
            ((if i < j then x.ofLp i * x.ofLp j else 0) +
             (if j < i then x.ofLp j * x.ofLp i else 0) +
             (if i = j then (x.ofLp i) ^ 2 else 0)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsplit i j
      _ = (∑ i : Fin k, ∑ j : Fin k, if i < j then x.ofLp i * x.ofLp j else 0) +
          (∑ i : Fin k, ∑ j : Fin k, if j < i then x.ofLp j * x.ofLp i else 0) +
          ∑ i : Fin k, ∑ j : Fin k, if i = j then (x.ofLp i) ^ 2 else 0 := by
          simp only [Finset.sum_add_distrib]
  have hswap :
      (∑ i : Fin k, ∑ j : Fin k, if j < i then x.ofLp j * x.ofLp i else 0) =
        ∑ i : Fin k, ∑ j : Fin k, if i < j then x.ofLp i * x.ofLp j else 0 := by
    rw [Finset.sum_comm]
  have hdiag :
      (∑ i : Fin k, ∑ j : Fin k, if i = j then (x.ofLp i) ^ 2 else 0) =
        ∑ i : Fin k, (x.ofLp i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  rw [hsum_split, hswap, hdiag]
  ring

/-- The duality loss function $H(\mathbf{x}; \mathbf{f}) = \sum_{i=1}^k f_i(x_i) - c(\mathbf{x})$
on $\mathbb{R}^k$ for extended-real tuples $\mathbf{f} = (f_1, \dots, f_k)$. -/
def lossH {k : ℕ} (f : Fin k → ℝ → EReal) (x : EuclideanSpace ℝ (Fin k)) : EReal :=
  (∑ i : Fin k, f i (x.ofLp i)) + ((-multiCost x : ℝ) : EReal)

theorem lossH_def {k : ℕ} (f : Fin k → ℝ → EReal) (x : EuclideanSpace ℝ (Fin k)) :
    lossH f x = (∑ i : Fin k, f i (x.ofLp i)) + ((-multiCost x : ℝ) : EReal) := (rfl)

@[simp, grind =]
theorem lossH_apply {k : ℕ} (f : Fin k → ℝ → EReal) (x : EuclideanSpace ℝ (Fin k)) :
    lossH f x = (∑ i : Fin k, f i (x.ofLp i)) + ((-multiCost x : ℝ) : EReal) := (rfl)

theorem lossH_eq_zero_iff {k : ℕ} (f : Fin k → ℝ → EReal) (x : EuclideanSpace ℝ (Fin k)) :
    lossH f x = 0 ↔ ∑ i : Fin k, f i (x.ofLp i) = (multiCost x : EReal) := by
  rw [lossH_def]
  constructor
  · intro h
    have h' := congrArg (· + (multiCost x : EReal)) h
    dsimp only at h'
    rw [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero, zero_add] at h'
    exact h'
  · intro h
    rw [h, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero]

theorem lossH_nonneg_iff {k : ℕ} (f : Fin k → ℝ → EReal) (x : EuclideanSpace ℝ (Fin k)) :
    0 ≤ lossH f x ↔ (multiCost x : EReal) ≤ ∑ i : Fin k, f i (x.ofLp i) := by
  rw [lossH_def]
  constructor
  · intro h
    have h' := add_le_add h (le_rfl : (multiCost x : EReal) ≤ (multiCost x : EReal))
    rw [zero_add, add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero] at h'
    exact h'
  · intro h
    have h' := add_le_add h (le_rfl : ((-multiCost x : ℝ) : EReal) ≤ ((-multiCost x : ℝ) : EReal))
    rw [← EReal.coe_add, add_neg_cancel, EReal.coe_zero] at h'
    exact h'

/-- A tuple $\mathbf{f} \in \mathcal{A}(\mathbb{R})^k$ is in duality position if
$H(\mathbf{x}; \mathbf{f}) \ge 0$ for all $\mathbf{x} \in \mathbb{R}^k$. -/
def IsInDuality {k : ℕ} (f : Fin k → ℝ → EReal) : Prop :=
  (∀ i : Fin k, IsProperLscConvex (f i)) ∧ ∀ x : EuclideanSpace ℝ (Fin k), 0 ≤ lossH f x

theorem isInDuality_def {k : ℕ} (f : Fin k → ℝ → EReal) :
    IsInDuality f ↔
      (∀ i : Fin k, IsProperLscConvex (f i)) ∧ ∀ x : EuclideanSpace ℝ (Fin k), 0 ≤ lossH f x :=
  Iff.rfl

/-- The multi-marginal $c$-transform $\left(\bigoplus_{j \ne i} f_j\right)^c(x_i) =
\sup_{x_j (j \ne i)} \bigl[ c(x_1, \dots, x_k) - \sum_{j \ne i} f_j(x_j) \bigr]$. -/
def cTransformTuple {k : ℕ} (f : Fin k → ℝ → EReal) (i : Fin k) (t : ℝ) : EReal :=
  ⨆ (x : EuclideanSpace ℝ (Fin k)) (_ : x.ofLp i = t),
    (multiCost x : EReal) - ∑ j ∈ Finset.univ.erase i, f j (x.ofLp j)

theorem cTransformTuple_def {k : ℕ} (f : Fin k → ℝ → EReal) (i : Fin k) (t : ℝ) :
    cTransformTuple f i t =
      ⨆ (x : EuclideanSpace ℝ (Fin k)) (_ : x.ofLp i = t),
        (multiCost x : EReal) - ∑ j ∈ Finset.univ.erase i, f j (x.ofLp j) :=
  (rfl)

theorem le_cTransformTuple {k : ℕ} (f : Fin k → ℝ → EReal) {i : Fin k} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin k)} (hx : x.ofLp i = t) :
    (multiCost x : EReal) - ∑ j ∈ Finset.univ.erase i, f j (x.ofLp j) ≤
      cTransformTuple f i t := by
  rw [cTransformTuple_def]
  exact le_iSup_of_le x (le_iSup_of_le hx le_rfl)

theorem cTransformTuple_le_iff {k : ℕ} {f : Fin k → ℝ → EReal} {i : Fin k} {t : ℝ} {a : EReal} :
    cTransformTuple f i t ≤ a ↔
      ∀ x : EuclideanSpace ℝ (Fin k), x.ofLp i = t →
        (multiCost x : EReal) - ∑ j ∈ Finset.univ.erase i, f j (x.ofLp j) ≤ a := by
  rw [cTransformTuple_def]
  simp only [iSup_le_iff]

/-- A tuple $\mathbf{f} \in \mathcal{A}(\mathbb{R})^k$ is a $c$-conjugate tuple if each
$f_i$ equals $\left(\bigoplus_{j \ne i} f_j\right)^c$. -/
def IsCConjugate {k : ℕ} (f : Fin k → ℝ → EReal) : Prop :=
  (∀ i : Fin k, IsProperLscConvex (f i)) ∧ ∀ (i : Fin k) (t : ℝ), f i t = cTransformTuple f i t

theorem isCConjugate_def {k : ℕ} (f : Fin k → ℝ → EReal) :
    IsCConjugate f ↔
      (∀ i : Fin k, IsProperLscConvex (f i)) ∧
        ∀ (i : Fin k) (t : ℝ), f i t = cTransformTuple f i t :=
  Iff.rfl

/-- The contact/zero set $\Gamma_{\mathbf{f}} = \{\mathbf{x} \in \mathbb{R}^k \mid
H(\mathbf{x}; \mathbf{f}) = 0\}$. -/
def zeroSetGamma {k : ℕ} (f : Fin k → ℝ → EReal) : Set (EuclideanSpace ℝ (Fin k)) :=
  {x | lossH f x = 0}

theorem zeroSetGamma_def {k : ℕ} (f : Fin k → ℝ → EReal) :
    zeroSetGamma f = {x | lossH f x = 0} := (rfl)

@[simp, grind =]
theorem mem_zeroSetGamma_iff {k : ℕ} {f : Fin k → ℝ → EReal} {x : EuclideanSpace ℝ (Fin k)} :
    x ∈ zeroSetGamma f ↔ lossH f x = 0 := Iff.rfl

/-- The quadratic lift $g_i(t) = f_i(t) + t^2 / 2$. -/
def quadLift {k : ℕ} (f : Fin k → ℝ → EReal) (i : Fin k) (t : ℝ) : EReal :=
  f i t + (quadHalf t : EReal)

theorem quadLift_def {k : ℕ} (f : Fin k → ℝ → EReal) (i : Fin k) (t : ℝ) :
    quadLift f i t = f i t + (quadHalf t : EReal) := (rfl)

@[simp, grind =]
theorem quadLift_apply {k : ℕ} (f : Fin k → ℝ → EReal) (i : Fin k) (t : ℝ) :
    quadLift f i t = f i t + (quadHalf t : EReal) := (rfl)

theorem quadHalf_convexOn : ConvexOn ℝ Set.univ quadHalf := by
  have hq : quadHalf = fun t : ℝ ↦ t ^ 2 / 2 := by ext t; rfl
  have hdiff : Differentiable ℝ quadHalf := fun x ↦ by
    rw [hq]
    exact ((hasDerivAt_pow 2 x).div_const 2).differentiableAt
  have hd1 : deriv quadHalf = id := by
    ext x
    rw [hq]
    have h := (hasDerivAt_pow 2 x).div_const 2
    have h' : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) x x := by
      convert h using 1; ring
    exact h'.deriv
  refine convexOn_of_deriv2_nonneg' convex_univ hdiff.differentiableOn ?_ ?_
  · rw [hd1]; exact differentiable_id.differentiableOn
  · intro x _
    rw [Function.iterate_succ_apply', Function.iterate_one, hd1]
    simp

theorem isProperLscConvex_quadLift {k : ℕ} {f : Fin k → ℝ → EReal}
    (hf : ∀ i, IsProperLscConvex (f i)) (i : Fin k) :
    IsProperLscConvex (quadLift f i) := by
  have hq_cont : Continuous quadHalf := by
    rw [show quadHalf = fun t : ℝ ↦ t ^ 2 / 2 by ext t; rfl]
    exact (continuous_id.pow 2).div_const 2
  refine ⟨?_, ?_, ?_⟩
  · rw [TauCeti.isProper_iff]
    refine ⟨fun t ↦ ?_, ?_⟩
    · rw [quadLift_apply]
      exact EReal.add_ne_bot_iff.mpr ⟨(hf i).ne_bot t, EReal.coe_ne_bot _⟩
    · obtain ⟨t₀, ht₀⟩ := (hf i).exists_ne_top
      exact ⟨t₀, by rw [quadLift_apply]; exact EReal.add_ne_top ht₀ (EReal.coe_ne_top _)⟩
  · intro t c hc
    dsimp only at hc ⊢
    cases c using EReal.rec with
    | bot =>
        exact Filter.Eventually.of_forall fun t' ↦
          bot_lt_iff_ne_bot.mpr (by
            rw [quadLift_apply]
            exact EReal.add_ne_bot_iff.mpr ⟨(hf i).ne_bot t', EReal.coe_ne_bot _⟩)
    | top => exact absurd hc not_top_lt
    | coe r =>
        rw [quadLift_apply] at hc
        cases hfit : f i t using EReal.rec with
        | bot => exact absurd hfit ((hf i).ne_bot t)
        | top =>
            let R : ℝ := r - quadHalf t + 1
            have ev1 : ∀ᶠ t' in 𝓝 t, (R : EReal) < f i t' := by
              have hlt : (R : EReal) < f i t := by rw [hfit]; exact EReal.coe_lt_top _
              exact (hf i).lowerSemicontinuous t R hlt
            have ev2 : ∀ᶠ t' in 𝓝 t, quadHalf t - 1 < quadHalf t' :=
              (isOpen_lt continuous_const hq_cont).mem_nhds
                (by linarith : quadHalf t - 1 < quadHalf t)
            refine (ev1.and ev2).mono fun t' ⟨ht1, ht2⟩ ↦ ?_
            change (r : EReal) < quadLift f i t'
            rw [quadLift_apply]
            have hlt : ((R + (quadHalf t - 1) : ℝ) : EReal) < f i t' + (quadHalf t' : EReal) := by
              rw [EReal.coe_add]
              exact EReal.add_lt_add_of_lt_of_le ht1 (EReal.coe_le_coe_iff.mpr ht2.le)
                (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
            rwa [show R + (quadHalf t - 1) = r by simp only [R]; ring] at hlt
        | coe v =>
            rw [hfit, ← EReal.coe_add] at hc
            have hlt_rv : r < v + quadHalf t := EReal.coe_lt_coe_iff.mp hc
            let δ : ℝ := (v + quadHalf t - r) / 2
            have hδ : 0 < δ := by dsimp [δ]; linarith
            have ev1 : ∀ᶠ t' in 𝓝 t, ((v - δ : ℝ) : EReal) < f i t' := by
              have hlt : ((v - δ : ℝ) : EReal) < f i t := by
                rw [hfit, EReal.coe_lt_coe_iff]; linarith
              exact (hf i).lowerSemicontinuous t (v - δ) hlt
            have ev2 : ∀ᶠ t' in 𝓝 t, quadHalf t - δ < quadHalf t' :=
              (isOpen_lt continuous_const hq_cont).mem_nhds
                (by linarith : quadHalf t - δ < quadHalf t)
            refine (ev1.and ev2).mono fun t' ⟨ht1, ht2⟩ ↦ ?_
            change (r : EReal) < quadLift f i t'
            rw [quadLift_apply]
            have hlt : (((v - δ) + (quadHalf t - δ) : ℝ) : EReal) <
                f i t' + (quadHalf t' : EReal) := by
              rw [EReal.coe_add]
              exact EReal.add_lt_add_of_lt_of_le ht1 (EReal.coe_le_coe_iff.mpr ht2.le)
                (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
            rwa [show (v - δ) + (quadHalf t - δ) = r by simp only [δ]; ring] at hlt
  · intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul, quadLift_apply] at hp hq ⊢
    have hq_conv : quadHalf (a * p.1 + b * q.1) ≤ a * quadHalf p.1 + b * quadHalf q.1 :=
      quadHalf_convexOn.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
    have hfp : f i p.1 ≠ ⊤ := by
      intro htop
      rw [htop, EReal.top_add_coe] at hp
      exact not_lt_of_ge hp (EReal.coe_lt_top _)
    have hfq : f i q.1 ≠ ⊤ := by
      intro htop
      rw [htop, EReal.top_add_coe] at hq
      exact not_lt_of_ge hq (EReal.coe_lt_top _)
    have hfp_bot := (hf i).ne_bot p.1
    have hfq_bot := (hf i).ne_bot q.1
    have hp_mem : (p.1, p.2 - quadHalf p.1) ∈ {r : ℝ × ℝ | f i r.1 ≤ (r.2 : EReal)} := by
      change f i p.1 ≤ ((p.2 - quadHalf p.1 : ℝ) : EReal)
      rw [← EReal.coe_toReal hfp hfp_bot] at hp ⊢
      rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hp
      rw [EReal.coe_le_coe_iff]; linarith
    have hq_mem : (q.1, q.2 - quadHalf q.1) ∈ {r : ℝ × ℝ | f i r.1 ≤ (r.2 : EReal)} := by
      change f i q.1 ≤ ((q.2 - quadHalf q.1 : ℝ) : EReal)
      rw [← EReal.coe_toReal hfq hfq_bot] at hq ⊢
      rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hq
      rw [EReal.coe_le_coe_iff]; linarith
    have hconv_f := (hf i).convex_epigraph hp_mem hq_mem ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] at hconv_f
    calc f i (a * p.1 + b * q.1) + (quadHalf (a * p.1 + b * q.1) : EReal)
        ≤ ((a * (p.2 - quadHalf p.1) + b * (q.2 - quadHalf q.1) : ℝ) : EReal) +
            ((a * quadHalf p.1 + b * quadHalf q.1 : ℝ) : EReal) :=
          add_le_add hconv_f (EReal.coe_le_coe_iff.mpr hq_conv)
      _ = ((a * p.2 + b * q.2 : ℝ) : EReal) := by
          rw [← EReal.coe_add]; congr 1; ring

/-- The lifted cost $\tilde{c}(\mathbf{x}) = s(\mathbf{x})^2 / 2$. -/
def tildeCost {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) : ℝ := (diagSum x) ^ 2 / 2

theorem tildeCost_def {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) :
    tildeCost x = (diagSum x) ^ 2 / 2 := (rfl)

@[simp, grind =]
theorem tildeCost_apply {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) :
    tildeCost x = (diagSum x) ^ 2 / 2 := (rfl)

/-- The lifted loss $\widetilde{H}(\mathbf{x}; \mathbf{g}) = \sum_{i=1}^k g_i(x_i) -
s(\mathbf{x})^2 / 2$. -/
def tildeLossH {k : ℕ} (g : Fin k → ℝ → EReal) (x : EuclideanSpace ℝ (Fin k)) : EReal :=
  (∑ i : Fin k, g i (x.ofLp i)) + ((-tildeCost x : ℝ) : EReal)

theorem tildeLossH_def {k : ℕ} (g : Fin k → ℝ → EReal) (x : EuclideanSpace ℝ (Fin k)) :
    tildeLossH g x = (∑ i : Fin k, g i (x.ofLp i)) + ((-tildeCost x : ℝ) : EReal) := (rfl)

@[simp, grind =]
theorem tildeLossH_apply {k : ℕ} (g : Fin k → ℝ → EReal) (x : EuclideanSpace ℝ (Fin k)) :
    tildeLossH g x = (∑ i : Fin k, g i (x.ofLp i)) + ((-tildeCost x : ℝ) : EReal) := (rfl)

/-- The $\tilde{c}$-transform of a tuple $\mathbf{g} = (g_1, \dots, g_k)$. -/
def tildeCTransformTuple {k : ℕ} (g : Fin k → ℝ → EReal) (i : Fin k) (t : ℝ) : EReal :=
  ⨆ (x : EuclideanSpace ℝ (Fin k)) (_ : x.ofLp i = t),
    (tildeCost x : EReal) - ∑ j ∈ Finset.univ.erase i, g j (x.ofLp j)

theorem tildeCTransformTuple_def {k : ℕ} (g : Fin k → ℝ → EReal) (i : Fin k) (t : ℝ) :
    tildeCTransformTuple g i t =
      ⨆ (x : EuclideanSpace ℝ (Fin k)) (_ : x.ofLp i = t),
        (tildeCost x : EReal) - ∑ j ∈ Finset.univ.erase i, g j (x.ofLp j) :=
  (rfl)

/-- A tuple $\mathbf{g} \in \mathcal{A}(\mathbb{R})^k$ is $\tilde{c}$-conjugate. -/
def IsTildeCConjugate {k : ℕ} (g : Fin k → ℝ → EReal) : Prop :=
  (∀ i : Fin k, IsProperLscConvex (g i)) ∧ ∀ (i : Fin k) (t : ℝ), g i t = tildeCTransformTuple g i t

theorem isTildeCConjugate_def {k : ℕ} (g : Fin k → ℝ → EReal) :
    IsTildeCConjugate g ↔
      (∀ i : Fin k, IsProperLscConvex (g i)) ∧
        ∀ (i : Fin k) (t : ℝ), g i t = tildeCTransformTuple g i t :=
  Iff.rfl

/-- Remark `fg` identity: $H(\mathbf{x}; \mathbf{f}) = \widetilde{H}(\mathbf{x}; \mathbf{g})$
where $g_i = f_i + q$. -/
theorem lossH_eq_tildeLossH_quadLift {k : ℕ} (f : Fin k → ℝ → EReal)
    (x : EuclideanSpace ℝ (Fin k)) :
    lossH f x = tildeLossH (quadLift f) x := by
  rw [lossH_def, tildeLossH_def]
  have hsum :
      (∑ i : Fin k, quadLift f i (x.ofLp i)) =
        (∑ i : Fin k, f i (x.ofLp i)) +
          ((∑ i : Fin k, quadHalf (x.ofLp i) : ℝ) : EReal) := by
    simp only [quadLift_apply]
    induction (Finset.univ : Finset (Fin k)) using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ih,
          EReal.coe_add]
        ac_rfl
  have hcost :
      ((∑ i : Fin k, quadHalf (x.ofLp i) : ℝ) : EReal) + ((-tildeCost x : ℝ) : EReal) =
        ((-multiCost x : ℝ) : EReal) := by
    rw [← EReal.coe_add]
    congr 1
    have h2 := two_mul_multiCost_eq x
    simp only [quadHalf_def, tildeCost_def]
    have hdiv : (∑ i : Fin k, (x.ofLp i) ^ 2 / 2) = (∑ i : Fin k, (x.ofLp i) ^ 2) / 2 := by
      rw [Finset.sum_div]
    rw [hdiv]
    linarith
  rw [hsum, add_assoc, hcost]

/-- The diagonal-parametrized curve $\gamma_{\mathbf{f}}(s) =
\bigl(\mathrm{prox}_{f_i}(s)\bigr)_{i=1}^k = \bigl((\partial g_i)^{-1}(s)\bigr)_{i=1}^k$. -/
def curveFromTuple {k : ℕ} (f : Fin k → ℝ → EReal) (s : ℝ) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun i ↦ TauCeti.proximalMap (f i) 1 s

theorem curveFromTuple_def {k : ℕ} (f : Fin k → ℝ → EReal) (s : ℝ) :
    curveFromTuple f s = WithLp.toLp 2 fun i ↦ TauCeti.proximalMap (f i) 1 s := (rfl)

@[simp, grind =]
theorem curveFromTuple_apply_ofLp {k : ℕ} (f : Fin k → ℝ → EReal) (s : ℝ) (i : Fin k) :
    (curveFromTuple f s).ofLp i = TauCeti.proximalMap (f i) 1 s := (rfl)

/-- Coercion of a real-valued tuple $f : \mathrm{Fin}\ k \to \mathbb{R} \to \mathbb{R}$ to
extended reals. -/
def coeTuple {k : ℕ} (f : Fin k → ℝ → ℝ) (i : Fin k) (t : ℝ) : EReal :=
  ((f i t : ℝ) : EReal)

theorem coeTuple_def {k : ℕ} (f : Fin k → ℝ → ℝ) (i : Fin k) (t : ℝ) :
    coeTuple f i t = ((f i t : ℝ) : EReal) := (rfl)

@[simp, grind =]
theorem coeTuple_apply {k : ℕ} (f : Fin k → ℝ → ℝ) (i : Fin k) (t : ℝ) :
    coeTuple f i t = ((f i t : ℝ) : EReal) := (rfl)

/-- Real-valued loss $H(\mathbf{x}; \mathbf{f}) = \sum_{i=1}^k f_i(x_i) - c(\mathbf{x})$
for real-valued tuples $\mathbf{f}$. -/
def lossHReal {k : ℕ} (f : Fin k → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin k)) : ℝ :=
  (∑ i : Fin k, f i (x.ofLp i)) - multiCost x

theorem lossHReal_def {k : ℕ} (f : Fin k → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    lossHReal f x = (∑ i : Fin k, f i (x.ofLp i)) - multiCost x := (rfl)

@[simp, grind =]
theorem lossHReal_apply {k : ℕ} (f : Fin k → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    lossHReal f x = (∑ i : Fin k, f i (x.ofLp i)) - multiCost x := (rfl)

theorem lossH_coeTuple {k : ℕ} (f : Fin k → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    lossH (coeTuple f) x = (lossHReal f x : EReal) := by
  rw [lossH_def, lossHReal_def]
  have hsum :
      (∑ i : Fin k, coeTuple f i (x.ofLp i)) = ((∑ i : Fin k, f i (x.ofLp i) : ℝ) : EReal) := by
    simp [EReal.coe_finsetSum]
  rw [hsum, ← EReal.coe_add]
  congr 1

/-- The diagonal-parametrized curve $\gamma_{\mathbf{f}}(s)$ associated to a real-valued tuple. -/
def curveFromRealTuple {k : ℕ} (f : Fin k → ℝ → ℝ) (s : ℝ) : EuclideanSpace ℝ (Fin k) :=
  curveFromTuple (coeTuple f) s

theorem curveFromRealTuple_def {k : ℕ} (f : Fin k → ℝ → ℝ) (s : ℝ) :
    curveFromRealTuple f s = curveFromTuple (coeTuple f) s := (rfl)

@[simp, grind =]
theorem curveFromRealTuple_apply_ofLp {k : ℕ} (f : Fin k → ℝ → ℝ) (s : ℝ) (i : Fin k) :
    (curveFromRealTuple f s).ofLp i = TauCeti.proximalMap (coeTuple f i) 1 s := (rfl)

end MultiDualityDefs

/-! ### Sections 2.5, 3.1, and 4: Admissible class and optimization objectives -/

section OptimizationDefs

/-- The admissible $C^2$ convex function class $\mathcal{C}_{\mathbf{m}}$ of `\eqref{domain}`:
$f \in C^2(\mathbb{R})$ with $|f(0)| \le m_0$, $|f'(0)| \le m_1$, $0 \le f''(x) \le m_2$, and
$|f''(x) - f''(x')| \le m_3 |x - x'|$. -/
def admissibleClass (m₀ m₁ m₂ m₃ : ℝ) : Set (ℝ → ℝ) :=
  {f | ContDiff ℝ 2 f ∧ |f 0| ≤ m₀ ∧ |deriv f 0| ≤ m₁ ∧
    (∀ x : ℝ, 0 ≤ iteratedDeriv 2 f x ∧ iteratedDeriv 2 f x ≤ m₂) ∧
    (∀ x y : ℝ, |iteratedDeriv 2 f x - iteratedDeriv 2 f y| ≤ m₃ * |x - y|)}

theorem admissibleClass_def (m₀ m₁ m₂ m₃ : ℝ) :
    admissibleClass m₀ m₁ m₂ m₃ =
      {f | ContDiff ℝ 2 f ∧ |f 0| ≤ m₀ ∧ |deriv f 0| ≤ m₁ ∧
        (∀ x : ℝ, 0 ≤ iteratedDeriv 2 f x ∧ iteratedDeriv 2 f x ≤ m₂) ∧
        (∀ x y : ℝ, |iteratedDeriv 2 f x - iteratedDeriv 2 f y| ≤ m₃ * |x - y|)} :=
  (rfl)

@[simp, grind =]
theorem mem_admissibleClass_iff {m₀ m₁ m₂ m₃ : ℝ} {f : ℝ → ℝ} :
    f ∈ admissibleClass m₀ m₁ m₂ m₃ ↔
      ContDiff ℝ 2 f ∧ |f 0| ≤ m₀ ∧ |deriv f 0| ≤ m₁ ∧
        (∀ x : ℝ, 0 ≤ iteratedDeriv 2 f x ∧ iteratedDeriv 2 f x ≤ m₂) ∧
        (∀ x y : ℝ, |iteratedDeriv 2 f x - iteratedDeriv 2 f y| ≤ m₃ * |x - y|) :=
  Iff.rfl

theorem convexOn_of_mem_admissibleClass {m₀ m₁ m₂ m₃ : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ admissibleClass m₀ m₁ m₂ m₃) : ConvexOn ℝ Set.univ f := by
  have hc2 := hf.1
  have hdiff1 : Differentiable ℝ f := hc2.differentiable (by decide)
  have hdiff2 : Differentiable ℝ (deriv f) := hc2.differentiable_deriv_two
  refine convexOn_of_deriv2_nonneg' convex_univ hdiff1.differentiableOn
    hdiff2.differentiableOn fun x _ ↦ ?_
  rw [← congr_fun (iteratedDeriv_eq_iterate (n := 2) (f := f)) x]
  exact (hf.2.2.2.1 x).1

theorem isProperLscConvex_coe_of_mem_admissibleClass {m₀ m₁ m₂ m₃ : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ admissibleClass m₀ m₁ m₂ m₃) :
    IsProperLscConvex (fun x ↦ (f x : EReal)) :=
  isProperLscConvex_coe (convexOn_of_mem_admissibleClass hf)
    (hf.1.continuous)

/-- Pointwise loss integrand $H(\mathbf{x}; \mathbf{f}) + \lambda \|\mathbf{x} -
\gamma_{\mathbf{f}}(s(\mathbf{x}))\|^2$. -/
def lossIntegrand {k : ℕ} (lam : ℝ) (f : Fin k → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin k)) : ℝ :=
  lossHReal f x + lam * ‖x - curveFromRealTuple f (diagSum x)‖ ^ 2

theorem lossIntegrand_def {k : ℕ} (lam : ℝ) (f : Fin k → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin k)) :
    lossIntegrand lam f x =
      lossHReal f x + lam * ‖x - curveFromRealTuple f (diagSum x)‖ ^ 2 :=
  (rfl)

@[simp, grind =]
theorem lossIntegrand_apply {k : ℕ} (lam : ℝ) (f : Fin k → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin k)) :
    lossIntegrand lam f x =
      lossHReal f x + lam * ‖x - curveFromRealTuple f (diagSum x)‖ ^ 2 :=
  (rfl)

/-- The population/empirical objective $\mathbb{E}_{\mathbf{X} \sim \mu}\bigl[H(\mathbf{X};
\mathbf{f}) + \lambda \|\mathbf{X} - \gamma_{\mathbf{f}}(s(\mathbf{X}))\|^2\bigr]$. -/
def lossObjective {k : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin k))) (lam : ℝ)
    (f : Fin k → ℝ → ℝ) : ℝ :=
  ∫ x, lossIntegrand lam f x ∂μ

theorem lossObjective_def {k : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin k))) (lam : ℝ)
    (f : Fin k → ℝ → ℝ) :
    lossObjective μ lam f = ∫ x, lossIntegrand lam f x ∂μ := (rfl)

/-- Solution predicate for `\eqref{problem3d}`: minimizing over duality-position tuples in $D^k$. -/
def IsDualityMinimizer {k : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin k))) (lam : ℝ)
    (D : Set (ℝ → ℝ)) (f : Fin k → ℝ → ℝ) : Prop :=
  (∀ i, f i ∈ D) ∧ IsInDuality (coeTuple f) ∧
    ∀ h : Fin k → ℝ → ℝ, (∀ i, h i ∈ D) → IsInDuality (coeTuple h) →
      lossObjective μ lam f ≤ lossObjective μ lam h

theorem isDualityMinimizer_def {k : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin k))) (lam : ℝ)
    (D : Set (ℝ → ℝ)) (f : Fin k → ℝ → ℝ) :
    IsDualityMinimizer μ lam D f ↔
      (∀ i, f i ∈ D) ∧ IsInDuality (coeTuple f) ∧
        ∀ h : Fin k → ℝ → ℝ, (∀ i, h i ∈ D) → IsInDuality (coeTuple h) →
          lossObjective μ lam f ≤ lossObjective μ lam h :=
  Iff.rfl

/-- Solution predicate for `\eqref{problem3d-1}`: minimizing over $c$-conjugate tuples in $D^k$. -/
def IsCConjMinimizer {k : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin k))) (lam : ℝ)
    (D : Set (ℝ → ℝ)) (f : Fin k → ℝ → ℝ) : Prop :=
  (∀ i, f i ∈ D) ∧ IsCConjugate (coeTuple f) ∧
    ∀ h : Fin k → ℝ → ℝ, (∀ i, h i ∈ D) → IsCConjugate (coeTuple h) →
      lossObjective μ lam f ≤ lossObjective μ lam h

theorem isCConjMinimizer_def {k : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin k))) (lam : ℝ)
    (D : Set (ℝ → ℝ)) (f : Fin k → ℝ → ℝ) :
    IsCConjMinimizer μ lam D f ↔
      (∀ i, f i ∈ D) ∧ IsCConjugate (coeTuple f) ∧
        ∀ h : Fin k → ℝ → ℝ, (∀ i, h i ∈ D) → IsCConjugate (coeTuple h) →
          lossObjective μ lam f ≤ lossObjective μ lam h :=
  Iff.rfl

/-- Linear action of an orthogonal matrix $U \in \mathcal{O}(k)$ on $\mathbb{R}^k$. -/
def orthoAct {k : ℕ} (U : Matrix.orthogonalGroup (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (U.1 *ᵥ x.ofLp)

theorem orthoAct_def {k : ℕ} (U : Matrix.orthogonalGroup (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin k)) :
    orthoAct U x = WithLp.toLp 2 (U.1 *ᵥ x.ofLp) := (rfl)

@[simp, grind =]
theorem orthoAct_apply_ofLp {k : ℕ} (U : Matrix.orthogonalGroup (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    (orthoAct U x).ofLp i = ∑ j : Fin k, U.1 i j * x.ofLp j := by
  rw [orthoAct_def]; rfl

theorem norm_orthoAct {k : ℕ} (U : Matrix.orthogonalGroup (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin k)) : ‖orthoAct U x‖ = ‖x‖ := by
  have hsq : ‖orthoAct U x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hU : U.1ᵀ * U.1 = 1 := by
      have h := Matrix.UnitaryGroup.star_mul_self U
      rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    calc ∑ i : Fin k, ‖(orthoAct U x).ofLp i‖ ^ 2
        = ∑ i : Fin k, ((U.1 *ᵥ x.ofLp) i) * ((U.1 *ᵥ x.ofLp) i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs, sq]; rfl
      _ = (U.1 *ᵥ x.ofLp) ⬝ᵥ (U.1 *ᵥ x.ofLp) := rfl
      _ = ((U.1 *ᵥ x.ofLp) ᵥ* U.1) ⬝ᵥ x.ofLp := Matrix.dotProduct_mulVec _ _ _
      _ = (x.ofLp ᵥ* (U.1ᵀ * U.1)) ⬝ᵥ x.ofLp := by rw [Matrix.vecMul_mulVec]
      _ = x.ofLp ⬝ᵥ x.ofLp := by rw [hU, Matrix.vecMul_one]
      _ = ∑ i : Fin k, ‖x.ofLp i‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs, sq]
  nlinarith [norm_nonneg (orthoAct U x), norm_nonneg x]

theorem continuous_orthoAct {k : ℕ} (U : Matrix.orthogonalGroup (Fin k) ℝ) :
    Continuous (orthoAct U) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin k ↦ ℝ)).comp ?_
  rw [show (fun x : EuclideanSpace ℝ (Fin k) ↦ U.1 *ᵥ x.ofLp) =
      fun x i ↦ ∑ j : Fin k, U.1 i j * x.ofLp j by ext x i; rfl]
  exact continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦
    continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) j)

theorem measurable_orthoAct {k : ℕ} (U : Matrix.orthogonalGroup (Fin k) ℝ) :
    Measurable (orthoAct U) := (continuous_orthoAct U).measurable

/-- The rotated curve $s \mapsto U^\top \gamma_{\mathbf{f}}(s)$ in Task 2 (`\ref{algo2}`). -/
def orthoCurve {k : ℕ} (U : Matrix.orthogonalGroup (Fin k) ℝ) (f : Fin k → ℝ → ℝ)
    (s : ℝ) : EuclideanSpace ℝ (Fin k) :=
  orthoAct (U⁻¹) (curveFromRealTuple f s)

theorem orthoCurve_def {k : ℕ} (U : Matrix.orthogonalGroup (Fin k) ℝ) (f : Fin k → ℝ → ℝ)
    (s : ℝ) :
    orthoCurve U f s = orthoAct (U⁻¹) (curveFromRealTuple f s) := (rfl)

/-- Orthogonal-transformation objective for `\eqref{problem3d-ortho}` and
`\eqref{problem3d-ortho-1}`:
$\mathbb{E}_{\mathbf{X} \sim \mu}\bigl[H(U\mathbf{X}; \mathbf{f}) + \lambda \|U\mathbf{X} -
\gamma_{\mathbf{f}}(s(U\mathbf{X}))\|^2\bigr]$. -/
def orthoLossObjective {k : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin k))) (lam : ℝ)
    (U : Matrix.orthogonalGroup (Fin k) ℝ) (f : Fin k → ℝ → ℝ) : ℝ :=
  ∫ x, lossIntegrand lam f (orthoAct U x) ∂μ

theorem orthoLossObjective_def {k : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin k))) (lam : ℝ)
    (U : Matrix.orthogonalGroup (Fin k) ℝ) (f : Fin k → ℝ → ℝ) :
    orthoLossObjective μ lam U f = ∫ x, lossIntegrand lam f (orthoAct U x) ∂μ := (rfl)

/-- Solution predicate for `\eqref{problem3d-ortho}` (Task 2 over duality tuples). -/
def IsOrthoDualityMinimizer {k : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin k))) (lam : ℝ)
    (D : Set (ℝ → ℝ)) (U : Matrix.orthogonalGroup (Fin k) ℝ) (f : Fin k → ℝ → ℝ) : Prop :=
  (∀ i, f i ∈ D) ∧ IsInDuality (coeTuple f) ∧
    ∀ (V : Matrix.orthogonalGroup (Fin k) ℝ) (h : Fin k → ℝ → ℝ),
      (∀ i, h i ∈ D) → IsInDuality (coeTuple h) →
        orthoLossObjective μ lam U f ≤ orthoLossObjective μ lam V h

theorem isOrthoDualityMinimizer_def {k : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin k))) (lam : ℝ)
    (D : Set (ℝ → ℝ)) (U : Matrix.orthogonalGroup (Fin k) ℝ) (f : Fin k → ℝ → ℝ) :
    IsOrthoDualityMinimizer μ lam D U f ↔
      (∀ i, f i ∈ D) ∧ IsInDuality (coeTuple f) ∧
        ∀ (V : Matrix.orthogonalGroup (Fin k) ℝ) (h : Fin k → ℝ → ℝ),
          (∀ i, h i ∈ D) → IsInDuality (coeTuple h) →
            orthoLossObjective μ lam U f ≤ orthoLossObjective μ lam V h :=
  Iff.rfl

/-- Solution predicate for `\eqref{problem3d-ortho-1}` (Task 2 over $c$-conjugate tuples). -/
def IsOrthoCConjMinimizer {k : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin k))) (lam : ℝ)
    (D : Set (ℝ → ℝ)) (U : Matrix.orthogonalGroup (Fin k) ℝ) (f : Fin k → ℝ → ℝ) : Prop :=
  (∀ i, f i ∈ D) ∧ IsCConjugate (coeTuple f) ∧
    ∀ (V : Matrix.orthogonalGroup (Fin k) ℝ) (h : Fin k → ℝ → ℝ),
      (∀ i, h i ∈ D) → IsCConjugate (coeTuple h) →
        orthoLossObjective μ lam U f ≤ orthoLossObjective μ lam V h

theorem isOrthoCConjMinimizer_def {k : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin k))) (lam : ℝ)
    (D : Set (ℝ → ℝ)) (U : Matrix.orthogonalGroup (Fin k) ℝ) (f : Fin k → ℝ → ℝ) :
    IsOrthoCConjMinimizer μ lam D U f ↔
      (∀ i, f i ∈ D) ∧ IsCConjugate (coeTuple f) ∧
        ∀ (V : Matrix.orthogonalGroup (Fin k) ℝ) (h : Fin k → ℝ → ℝ),
          (∀ i, h i ∈ D) → IsCConjugate (coeTuple h) →
            orthoLossObjective μ lam U f ≤ orthoLossObjective μ lam V h :=
  Iff.rfl

/-- The penalized neural-network surrogate objective of `\eqref{opt:main}` in §4:
$\mathbb{E}_{\widehat\mu}[H(U\mathbf{X};\mathbf{f})] +
\lambda \mathbb{E}_{\widehat\mu}[\|U\mathbf{X} - \mathbf{G}_-(s)\|^2] +
\tau \sum_{i=1}^k \mathbb{E}_{\widehat\mu}[|\widehat G_i(G_{-,i}(s)) - s|^2]$,
where $s = \sum_{i=1}^k (U\mathbf{X})_i$ and $\widehat G_i(t) = f_i'(t) + t$. -/
def nnSurrogateObjective {k : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin k))) (lam τ : ℝ)
    (U : Matrix.orthogonalGroup (Fin k) ℝ) (f : Fin k → ℝ → ℝ)
    (Gminus : ℝ → EuclideanSpace ℝ (Fin k)) : ℝ :=
  (∫ x, lossHReal f (orthoAct U x) ∂μ) +
    lam * (∫ x, ‖orthoAct U x - Gminus (diagSum (orthoAct U x))‖ ^ 2 ∂μ) +
    τ * ∑ i : Fin k, ∫ x,
      ((deriv (f i) ((Gminus (diagSum (orthoAct U x))).ofLp i) +
        (Gminus (diagSum (orthoAct U x))).ofLp i) - diagSum (orthoAct U x)) ^ 2 ∂μ

theorem nnSurrogateObjective_def {k : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin k))) (lam τ : ℝ)
    (U : Matrix.orthogonalGroup (Fin k) ℝ) (f : Fin k → ℝ → ℝ)
    (Gminus : ℝ → EuclideanSpace ℝ (Fin k)) :
    nnSurrogateObjective μ lam τ U f Gminus =
      (∫ x, lossHReal f (orthoAct U x) ∂μ) +
        lam * (∫ x, ‖orthoAct U x - Gminus (diagSum (orthoAct U x))‖ ^ 2 ∂μ) +
        τ * ∑ i : Fin k, ∫ x,
          ((deriv (f i) ((Gminus (diagSum (orthoAct U x))).ofLp i) +
            (Gminus (diagSum (orthoAct U x))).ofLp i) - diagSum (orthoAct U x)) ^ 2 ∂μ :=
  (rfl)

end OptimizationDefs

/-! ### Baseline non-vacuity witness: $(k-1) q$ in $\mathcal{C}_{\mathbf{m}}$ -/

section NonVacuity

/-- The quadratic reference potential $f_i(t) = (k - 1) t^2 / 2$ used in the proof of existence. -/
def quadRefTuple (k : ℕ) : Fin k → ℝ → ℝ :=
  fun _ t ↦ ((k : ℝ) - 1) * quadHalf t

theorem quadRefTuple_mem_admissibleClass {k : ℕ} (hk : 1 ≤ k) {m₀ m₁ m₂ m₃ : ℝ}
    (hm₀ : 0 ≤ m₀) (hm₁ : 0 ≤ m₁) (hm₂ : (k : ℝ) - 1 ≤ m₂) (hm₃ : 0 ≤ m₃) (i : Fin k) :
    quadRefTuple k i ∈ admissibleClass m₀ m₁ m₂ m₃ := by
  have hk_ge : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    linarith
  have hfun : quadRefTuple k i = fun t : ℝ ↦ ((k : ℝ) - 1) * (t ^ 2 / 2) := by
    ext t; rfl
  have hc2 : ContDiff ℝ 2 (quadRefTuple k i) := by
    rw [hfun]
    exact ContDiff.mul contDiff_const ((contDiff_id.pow 2).div_const 2)
  have hd1 : deriv (quadRefTuple k i) = fun t ↦ ((k : ℝ) - 1) * t := by
    ext t
    have hhas : HasDerivAt (quadRefTuple k i) (((k : ℝ) - 1) * t) t := by
      rw [hfun]
      convert ((hasDerivAt_pow 2 t).div_const 2).const_mul ((k : ℝ) - 1) using 1
      ring
    exact hhas.deriv
  have hd2 : iteratedDeriv 2 (quadRefTuple k i) = fun _ ↦ (k : ℝ) - 1 := by
    ext t
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    have hhas : HasDerivAt (fun u : ℝ ↦ ((k : ℝ) - 1) * u) ((k : ℝ) - 1) t := by
      simpa using (hasDerivAt_id t).const_mul ((k : ℝ) - 1)
    exact hhas.deriv
  refine ⟨hc2, ?_, ?_, ?_, ?_⟩
  · simp [quadRefTuple, quadHalf, hm₀]
  · simp [hd1, hm₁]
  · intro x; rw [hd2]; exact ⟨hk_ge, hm₂⟩
  · intro x y; rw [hd2]; simp only [sub_self, abs_zero]; positivity

end NonVacuity

end Papers.arxiv_2501_06975
