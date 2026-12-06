module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Machado Pacheco, Pedro Marcolin
   Antunes, Eduardo Camponogara, Laio Oriel Seman, Vinícius Ramos Rosa, Bruno Ferreira Vieira,
   Cesar Longhi, "A relax-fix-and-exclude algorithm for an MINLP problem with multilinear
   interpolations", arXiv:2502.21249 (v2), https://arxiv.org/abs/2502.21249, DOI:
   https://doi.org/10.1007/s10898-026-01603-y. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_21249.Algorithm
public import Papers.arxiv_2502_21249.Defs
public import Papers.arxiv_2502_21249.Relaxation
public import Papers.arxiv_2502_21249.FixExclude

import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order.Basic

/-!
# Exclusion Cut Parameterization, Boundary Degeneracy, and Low-Dimensional Exactness

Mathematical analysis of ceiling-parameterized versus binary-selector exclusion cuts in the
Relax-Fix-and-Exclude (`RFE`) framework (`arXiv:2502.21249v2`, Sections 3.3–3.4), proved under
standard Lean axioms:

1. **Complement subproblem disjunction and mixed-binary counterexample**: sharp characterization
   `MultilinearMINLP.ceilVec_ne_or_y_ne_of_mem_diff_fixedMilpSet` showing that any point in
   $\overline{P} \setminus \overline{P}(\lceil\overline{\bm{\xi}}\rceil, \overline{\bm{y}})$ has
   $\lceil\bm{\xi}\rceil \ne \lceil\overline{\bm{\xi}}\rceil$ or $\bm{y} \ne \overline{\bm{y}}$
   (specializing to $\lceil\bm{\xi}\rceil \ne \lceil\overline{\bm{\xi}}\rceil$ when $p = 0$),
   together with the $p = 1$ counterexample `sameCeilDiffBinaryMINLP` establishing
   `errata_eq18_same_ceil_diff_binary`.
2. **Interior-breakpoint ceiling-cut cycling in dimension three**: literal ceiling-cut step and
   termination relations `IsLiteralCeilCutStep` and `IsLiteralCeilCutTerminal`, three-dimensional
   instance `ceilLoopMINLP` (`dims = ![1, 1, 2]`, `m = 4`, `p = 0`) satisfying all standing
   domain and feasibility hypotheses with true optimal value `1`, existence of an infinite
   literal cycling trace `errata_ceil_cut_infinite_loop_exists` (even when every selector sums
   to `2` along each axis), and solver-independent non-termination
   `errata_ceil_cut_never_terminates`.
3. **Strict-interior agreement and sharp two-dimensional convergence**: proof that
   $\lceil\overline{\bm{\xi}}\rceil = \overline{\bm{\zeta}}$ whenever every axis of
   $\overline{\bm{\xi}}$ has at least two nonzero weights
   (`MultilinearMINLP.ceilVec_eq_selector_of_two_le_ncard_support`), automatic fulfillment of
   this condition when $n \le 2$ and
   $\overline{\bm{\lambda}} \ne \mathrm{prodWeights}(\overline{\bm{\xi}})$ or the `MILP`
   objective is strictly below `erealMinlpOpt`, impossibility of infinite ceiling-cut cycling
   for all $n \le 2$ (`not_exists_infinite_isLiteralCeilCutStep_of_le_two`), and full finite
   convergence and global optimality of literal Algorithm 1 for $n \le 2$
   (`literalCeilCutResult_terminates_and_optimal_of_le_two`).

## Main declarations

- **Complement disjunction & `p = 1` counterexample**:
  `MultilinearMINLP.ceilVec_ne_or_y_ne_of_mem_diff_fixedMilpSet`,
  `MultilinearMINLP.ceilVec_ne_of_mem_diff_fixedMilpSet_fin_zero`,
  `MultilinearMINLP.one_le_noGoodCutExpr_ceilVec_of_mem_diff_fixedMilpSet`,
  `sameCeilDiffBinaryMINLP`, `errata_eq18_same_ceil_diff_binary`.
- **Literal ceiling-cut transition & `n = 3` cycling counterexample**:
  `IsLiteralCeilCutStep`, `IsLiteralCeilCutTerminal`, `ceilLoopMINLP`,
  `ceilLoopMINLP_hasGridInDomain`, `isClosed_ceilLoopMINLP_X`, `ceilLoopMINLP_X_eq_convexHull`,
  `ceilLoopMINLP_minlpFeasibleSet_nonempty`, `ceilLoopMINLP_erealMinlpOpt`,
  `errata_ceil_cut_infinite_loop_two_ones`, `errata_ceil_cut_infinite_loop_exists`,
  `errata_ceil_cut_never_terminates`.
- **Interior-support & `n ≤ 2` exactness and convergence**:
  `MultilinearMINLP.ceilVec_eq_selector_of_two_le_ncard_support`,
  `MultilinearMINLP.ceilVec_eq_selector_of_ne_prodWeights_of_le_two`,
  `MultilinearMINLP.ceilVec_eq_selector_of_lt_erealMinlpOpt_of_le_two`,
  `not_exists_infinite_isLiteralCeilCutStep_of_le_two`,
  `IsLiteralCeilCutStep.preserve_invariant_of_le_two`,
  `literalCeilCutTrace_steps_le_maxRfeIters_of_le_two`,
  `literalCeilCutResult`, `literalCeilCutResult_terminates_and_optimal_of_le_two`,
  `literalCeilCutResult_trichotomy_of_le_two`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.21249v2`):
- Section 3.3: binary-selector no-good cut Eq. (25) (`main.tex:957`).
- Section 3.4: Algorithm 1 Line 4 and Line 9 (`main.tex:1324`), and Proof of Theorem 1 display
  implication Eq. (28) (`main.tex:1025`).

## Formalization Notes

Documents two formalization notes recorded in `README.md#formalization-notes` for
`arXiv:2502.21249v2`:
1. In the proof of Theorem 1 (`main.tex:1025`), membership in
   $\overline{P} \setminus \overline{P}(\lceil\overline{\bm{\xi}}\rceil, \overline{\bm{y}})$
   implies the disjunction $\lceil\bm{\xi}\rceil \ne \lceil\overline{\bm{\xi}}\rceil \lor
   \bm{y} \ne \overline{\bm{y}}$ rather than $\lceil\bm{\xi}\rceil \ne
   \lceil\overline{\bm{\xi}}\rceil$ alone when $p \ge 1$ (`sameCeilDiffBinaryMINLP`).
2. In Algorithm 1 Line 9 with Eq. (25) (`main.tex:957`, `1324`), parameterizing the exclusion cut by
   $\lceil\overline{\bm{\xi}}\rceil$ rather than the active binary selector
   $\overline{\bm{\zeta}}$ can leave an optimal relaxation solution unexcluded when $n \ge 3$ and
   $\overline{\bm{\xi}}$ sits at an interior breakpoint along one axis (`ceilLoopMINLP`), whereas
   for $n \le 2$ no such infinite loop can occur. Parameterizing fixing and exclusion by
   $(\overline{\bm{\zeta}}, \overline{\bm{y}})$ ensures finite convergence in all dimensions.
-/

public section

namespace Papers.arxiv_2502_21249

open Optimization Optimization.MultilinearInterp

/-! ### 1. Complement subproblem disjunction and `p = 1` counterexample -/

private lemma forall_fin_one {P : Fin 1 → Prop} : (∀ j : Fin 1, P j) ↔ P 0 :=
  ⟨fun h ↦ h 0, fun h0 j ↦ Subsingleton.elim j 0 ▸ h0⟩

private lemma forall_fin_three {P : Fin 3 → Prop} :
    (∀ j : Fin 3, P j) ↔ P 0 ∧ P 1 ∧ P 2 := by
  refine ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ j ↦ ?_⟩
  rcases j with ⟨_ | _ | _ | _, hk⟩
  · exact h0
  · exact h1
  · exact h2
  · omega

private lemma isClosed_rectGrid_box {n : ℕ} {dims : Fin n → ℕ} (G : RectGrid n dims) :
    IsClosed G.box := by
  have heq : G.box = ⋂ j : Fin n, (fun x : Fin n → ℝ ↦ x j) ⁻¹'
      Set.Icc (G.axis j).minPoint (G.axis j).maxPoint := by ext x; simp [RectGrid.mem_box_iff]
  exact heq ▸ isClosed_iInter fun j ↦ isClosed_Icc.preimage (continuous_apply j)

private lemma hasGridInDomain_of_X_eq_box {n m p : ℕ} {dims : Fin n → ℕ}
    {P : MultilinearMINLP n dims m p} (hX : P.X = P.grid.box) : P.HasGridInDomain := by
  rw [P.hasGridInDomain_iff, hX]
  intro x hx
  rcases RectGrid.mem_gridPoints_iff.mp hx with ⟨k, rfl⟩
  exact P.grid.vertex_mem_box k

private lemma isSOS2_fin_two (v : Fin 2 → ℝ) : IsSOS2 v :=
  isSOS2_iff.mpr fun _ _ _ _ ↦ by omega

namespace MultilinearMINLP

section ComplementDisjunction

variable {n m p : ℕ} {dims : Fin n → ℕ} {P : MultilinearMINLP n dims m p}

/-- Any `(ξ, lam, y)` in `P.milpFeasibleSet \ P.fixedMilpSet (fun j ↦ ceilVec (ξ_bar j)) y_bar`
differs from `(ξ_bar, y_bar)` either in `fun j ↦ ceilVec (ξ j)` or in `y`. -/
theorem ceilVec_ne_or_y_ne_of_mem_diff_fixedMilpSet
    {ξ_bar ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {lam : MultiIdx dims → ℝ}
    {y_bar y : Fin p → ℝ}
    (hDiff : (ξ, lam, y) ∈
      P.milpFeasibleSet \ P.fixedMilpSet (fun j ↦ ceilVec (ξ_bar j)) y_bar) :
    (fun j ↦ ceilVec (ξ j)) ≠ (fun j ↦ ceilVec (ξ_bar j)) ∨ y ≠ y_bar := by
  by_contra hnot; push Not at hnot; rcases hnot with ⟨hceil, hy⟩
  exact hDiff.2 <| P.mem_fixedMilpSet_iff.mpr
    ⟨P.mem_milpFeasibleSet_iff.mp hDiff.1, hy, fun j ↦ congrFun hceil j ▸ le_ceilVec (ξ j)⟩

/-- Purely continuous specialization (`p = 0`): any `(ξ, lam, y)` in
`P.milpFeasibleSet \ P.fixedMilpSet (fun j ↦ ceilVec (ξ_bar j)) y_bar` satisfies
`(fun j ↦ ceilVec (ξ j)) ≠ (fun j ↦ ceilVec (ξ_bar j))`. -/
theorem ceilVec_ne_of_mem_diff_fixedMilpSet_fin_zero {P : MultilinearMINLP n dims m 0}
    {ξ_bar ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {lam : MultiIdx dims → ℝ}
    {y_bar y : Fin 0 → ℝ}
    (hDiff : (ξ, lam, y) ∈
      P.milpFeasibleSet \ P.fixedMilpSet (fun j ↦ ceilVec (ξ_bar j)) y_bar) :
    (fun j ↦ ceilVec (ξ j)) ≠ (fun j ↦ ceilVec (ξ_bar j)) :=
  (ceilVec_ne_or_y_ne_of_mem_diff_fixedMilpSet hDiff).resolve_right
    (not_not.mpr (Subsingleton.elim y y_bar))

/-- When `(ξ_bar, lam_bar, y_bar) ∈ P.milpFeasibleSet`, any
`(ξ, lam, y) ∈ P.milpFeasibleSet \ P.fixedMilpSet (fun j ↦ ceilVec (ξ_bar j)) y_bar` satisfies
`1 ≤ noGoodCutExpr (fun j ↦ ceilVec (ξ_bar j)) y_bar (fun j ↦ ceilVec (ξ j)) y`. -/
theorem one_le_noGoodCutExpr_ceilVec_of_mem_diff_fixedMilpSet
    {ξ_bar ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {lam_bar lam : MultiIdx dims → ℝ}
    {y_bar y : Fin p → ℝ}
    (hBar : (ξ_bar, lam_bar, y_bar) ∈ P.milpFeasibleSet)
    (hDiff : (ξ, lam, y) ∈
      P.milpFeasibleSet \ P.fixedMilpSet (fun j ↦ ceilVec (ξ_bar j)) y_bar) :
    1 ≤ noGoodCutExpr (fun j ↦ ceilVec (ξ_bar j)) y_bar (fun j ↦ ceilVec (ξ j)) y := by
  have hFeasBar : P.MilpFeasible ξ_bar lam_bar y_bar := P.mem_milpFeasibleSet_iff.mp hBar
  have hFeas : P.MilpFeasible ξ lam y := P.mem_milpFeasibleSet_iff.mp hDiff.1
  have hBinBar := fun j ↦ isBinaryVec_ceilVec (hFeasBar.isUnitIntervalVec_xi j)
  have hBinYBar : IsBinaryVec y_bar := (P.milpFeasible_iff.mp hFeasBar).2.2.2.2.1
  have hBinCeil := fun j ↦ isBinaryVec_ceilVec (hFeas.isUnitIntervalVec_xi j)
  have hBinY : IsBinaryVec y := (P.milpFeasible_iff.mp hFeas).2.2.2.2.1
  have ht1 (j : Fin n) (i : Fin (dims j + 1)) :
      0 ≤ (1 - ceilVec (ξ_bar j) i) * ceilVec (ξ j) i :=
    mul_nonneg (sub_nonneg.mpr (hBinBar j i).le_one) (hBinCeil j i).nonneg
  have ht2 (l : Fin p) : 0 ≤ y_bar l * (1 - y l) + (1 - y_bar l) * y l :=
    add_nonneg (mul_nonneg (hBinYBar l).nonneg (sub_nonneg.mpr (hBinY l).le_one))
      (mul_nonneg (sub_nonneg.mpr (hBinYBar l).le_one) (hBinY l).nonneg)
  rw [noGoodCutExpr_apply]
  have hs1 : 0 ≤ ∑ j, ∑ i, (1 - ceilVec (ξ_bar j) i) * ceilVec (ξ j) i :=
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ ht1 j i
  have hs2 : 0 ≤ ∑ l, (y_bar l * (1 - y l) + (1 - y_bar l) * y l) :=
    Finset.sum_nonneg fun l _ ↦ ht2 l
  by_cases hy : y = y_bar
  · have hnotLe : ¬ ∀ j : Fin n, ξ j ≤ ceilVec (ξ_bar j) :=
      fun hle ↦ hDiff.2 (P.mem_fixedMilpSet_iff.mpr ⟨hFeas, hy, hle⟩)
    push Not at hnotLe; rcases hnotLe with ⟨j₀, hj₀⟩
    have hex : ∃ i₀ : Fin (dims j₀ + 1), ¬ ξ j₀ i₀ ≤ ceilVec (ξ_bar j₀) i₀ := by
      by_contra hall; push Not at hall; exact hj₀ hall
    rcases hex with ⟨i₀, hi₀⟩
    have hBar0 : ceilVec (ξ_bar j₀) i₀ = 0 :=
      ((isBinary_iff _).mp (hBinBar j₀ i₀)).resolve_right
        fun h1 ↦ hi₀ (h1 ▸ (hFeas.isUnitIntervalVec_xi j₀ i₀).2)
    have hXiNe0 : ξ j₀ i₀ ≠ 0 := fun hz ↦ hi₀ (by rw [hz, hBar0])
    have hCeil1 : ceilVec (ξ j₀) i₀ = 1 := by
      rw [ceilVec_eq_ite_of_mem_Icc (hFeas.isUnitIntervalVec_xi j₀ i₀)]; simp [hXiNe0]
    have hterm : 1 ≤ (1 - ceilVec (ξ_bar j₀) i₀) * ceilVec (ξ j₀) i₀ := by
      rw [hBar0, hCeil1]; norm_num
    have hle_in := Finset.single_le_sum (fun i _ ↦ ht1 j₀ i) (Finset.mem_univ i₀)
    have hle_out := Finset.single_le_sum
      (f := fun j ↦ ∑ i, (1 - ceilVec (ξ_bar j) i) * ceilVec (ξ j) i)
      (fun j _ ↦ Finset.sum_nonneg fun i _ ↦ ht1 j i) (Finset.mem_univ j₀)
    linarith
  · have hex : ∃ l₀ : Fin p, y l₀ ≠ y_bar l₀ := by
      by_contra hall; push Not at hall; exact hy (funext hall)
    rcases hex with ⟨l₀, hl₀⟩
    have hterm : 1 ≤ y_bar l₀ * (1 - y l₀) + (1 - y_bar l₀) * y l₀ := by
      rcases (isBinary_iff _).mp (hBinYBar l₀) with h0 | h1 <;>
        rcases (isBinary_iff _).mp (hBinY l₀) with g0 | g1 <;> simp_all
    linarith [Finset.single_le_sum (fun l _ ↦ ht2 l) (Finset.mem_univ l₀)]

end ComplementDisjunction

end MultilinearMINLP

/-- Single-cell breakpoint axis `[0, 1]` with endpoints `0 < 1`. -/
def unitIntervalAxis : BreakpointGrid 1 where
  point := ![0, 1]
  strictMono a b hab := by fin_cases a <;> fin_cases b <;> simp at hab ⊢

@[simp] lemma unitIntervalAxis_point_zero : unitIntervalAxis.point 0 = 0 := by rfl
@[simp] lemma unitIntervalAxis_point_one : unitIntervalAxis.point 1 = 1 := by rfl

private def sameCeilDiffBinaryGrid : RectGrid 1 ![1] where
  axis | ⟨0, _⟩ => unitIntervalAxis

/-- One-dimensional mixed-binary `MultilinearMINLP` instance (`n = 1`, `dims = ![1]`, `m = 0`,
`p = 1`) on `[0, 1]` with objective $x_0 + y_0$, witnessing that distinct binary decisions share
identical continuous weight ceilings. -/
def sameCeilDiffBinaryMINLP : MultilinearMINLP 1 ![1] 0 1 where
  grid := sameCeilDiffBinaryGrid
  X := sameCeilDiffBinaryGrid.box
  objFunc x := x 0
  objBin := ![1]
  constrFunc := Fin.elim0
  constrBin := Fin.elim0
  rhs := Fin.elim0

private lemma minlpFeasible_sameCeilDiffBinary (b : ℝ) (hb : IsBinary b) :
    sameCeilDiffBinaryMINLP.MinlpFeasible
      (fun | ⟨0, _⟩ => (![1 / 2, 1 / 2] : Fin 2 → ℝ)) ![b] := by
  have hs0 : ∀ v : Fin (![1] (0 : Fin 1) + 1) → ℝ, ∑ i, v i = v 0 + v 1 := Fin.sum_univ_two
  rw [sameCeilDiffBinaryMINLP.minlpFeasible_iff]
  refine ⟨forall_fin_one.mpr ⟨Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩,
    by rw [hs0]; norm_num, isSOS2_fin_two _⟩, ?_,
    isBinaryVec_iff.mpr (forall_fin_one.mpr hb), fun i ↦ Fin.elim0 i⟩
  change sameCeilDiffBinaryMINLP.coordOfWeights _ ∈ sameCeilDiffBinaryGrid.box
  rw [RectGrid.mem_box_iff, forall_fin_one, sameCeilDiffBinaryMINLP.coordOfWeights_apply, hs0]
  change (1 / 2 : ℝ) * unitIntervalAxis.point 0 + (1 / 2) * unitIntervalAxis.point 1 ∈
    Set.Icc unitIntervalAxis.minPoint unitIntervalAxis.maxPoint
  rw [BreakpointGrid.minPoint_def, BreakpointGrid.maxPoint_def, Fin.last]; norm_num

/-- Counterexample for $p = 1$: `sameCeilDiffBinaryMINLP` satisfies `HasGridInDomain`,
`IsClosed X`, and `X = convexHull ℝ grid.gridPoints`, yet admits feasible `MILP` solutions
`q_bar` and `q` with `q ∉ fixedMilpSet (ceilVec ∘ q_bar.1) q_bar.2.2` and
`(fun j ↦ ceilVec (q.1 j)) = (fun j ↦ ceilVec (q_bar.1 j))`. -/
theorem errata_eq18_same_ceil_diff_binary :
    sameCeilDiffBinaryMINLP.HasGridInDomain ∧
    IsClosed sameCeilDiffBinaryMINLP.X ∧
    sameCeilDiffBinaryMINLP.X = convexHull ℝ sameCeilDiffBinaryMINLP.grid.gridPoints ∧
    ∃ q_bar ∈ sameCeilDiffBinaryMINLP.milpFeasibleSet,
      ∃ q ∈ sameCeilDiffBinaryMINLP.milpFeasibleSet \
          sameCeilDiffBinaryMINLP.fixedMilpSet (fun j ↦ ceilVec (q_bar.1 j)) q_bar.2.2,
        (fun j ↦ ceilVec (q.1 j)) = (fun j ↦ ceilVec (q_bar.1 j)) := by
  refine ⟨hasGridInDomain_of_X_eq_box rfl, isClosed_rectGrid_box sameCeilDiffBinaryGrid,
    (convexHull_gridPoints_eq_box sameCeilDiffBinaryGrid).symm, ?_⟩
  let ξ₀ : ∀ j : Fin 1, Fin (![1] j + 1) → ℝ := fun | ⟨0, _⟩ => ![1 / 2, 1 / 2]
  refine ⟨(ξ₀, prodWeights ξ₀, ![0]),
    sameCeilDiffBinaryMINLP.mem_milpFeasibleSet_iff.mpr
      (minlpFeasible_sameCeilDiffBinary 0 isBinary_zero).milpFeasible,
    (ξ₀, prodWeights ξ₀, ![1]),
    ⟨sameCeilDiffBinaryMINLP.mem_milpFeasibleSet_iff.mpr
      (minlpFeasible_sameCeilDiffBinary 1 isBinary_one).milpFeasible, ?_⟩, rfl⟩
  rw [sameCeilDiffBinaryMINLP.mem_fixedMilpSet_iff]
  rintro ⟨_, hy, _⟩
  have h10 : (![1] : Fin 1 → ℝ) 0 = (![0] : Fin 1 → ℝ) 0 := congrFun hy 0
  norm_num at h10

/-! ### 2. Literal ceiling-cut transition relation and `n = 3` cycling counterexample -/

/-- One iteration of the Relax-Fix-and-Exclude loop when both subproblem fixing and exclusion cut
generation are parameterized literally by `fun j ↦ ceilVec (ξ_bar j)` and `y_bar`. -/
def IsLiteralCeilCutStep {n m p : ℕ} {dims : Fin n → ℕ} (P : MultilinearMINLP n dims m p)
    (inc : Option ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ)))
    (cuts : List ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ)))
    (inc' : Option ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ)))
    (cuts' : List ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ))) : Prop :=
  ∃ ξ_bar lam_bar ζ_bar y_bar,
    (ξ_bar, lam_bar, ζ_bar, y_bar) ∈ P.excludedExtMilpSet cuts ∧
    IsMinOn (fun q ↦ P.interpObj q.2.1 q.2.2.2) (P.excludedExtMilpSet cuts)
      (ξ_bar, lam_bar, ζ_bar, y_bar) ∧
    (P.interpObj lam_bar y_bar : EReal) < P.incumbentVal inc ∧
    cuts' = (fun j ↦ ceilVec (ξ_bar j), y_bar) :: cuts ∧
    ((P.fixedMinlpSet (fun j ↦ ceilVec (ξ_bar j)) y_bar = ∅ ∧ inc' = inc) ∨
      ∃ ξ_tilde y_tilde,
        (ξ_tilde, y_tilde) ∈ P.fixedMinlpSet (fun j ↦ ceilVec (ξ_bar j)) y_bar ∧
        IsMinOn (fun q ↦ P.interpObj (prodWeights q.1) q.2)
          (P.fixedMinlpSet (fun j ↦ ceilVec (ξ_bar j)) y_bar) (ξ_tilde, y_tilde) ∧
        inc' = if (P.interpObj (prodWeights ξ_tilde) y_tilde : EReal) < P.incumbentVal inc then
          some (ξ_tilde, y_tilde) else inc)

/-- Definitional equality for `IsLiteralCeilCutStep`. -/
lemma isLiteralCeilCutStep_def {n m p : ℕ} {dims : Fin n → ℕ} (P : MultilinearMINLP n dims m p)
    (inc inc' : Option ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ)))
    (cuts cuts' : List ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ))) :
    IsLiteralCeilCutStep P inc cuts inc' cuts' =
      ∃ ξ_bar lam_bar ζ_bar y_bar,
        (ξ_bar, lam_bar, ζ_bar, y_bar) ∈ P.excludedExtMilpSet cuts ∧
        IsMinOn (fun q ↦ P.interpObj q.2.1 q.2.2.2) (P.excludedExtMilpSet cuts)
          (ξ_bar, lam_bar, ζ_bar, y_bar) ∧
        (P.interpObj lam_bar y_bar : EReal) < P.incumbentVal inc ∧
        cuts' = (fun j ↦ ceilVec (ξ_bar j), y_bar) :: cuts ∧
        ((P.fixedMinlpSet (fun j ↦ ceilVec (ξ_bar j)) y_bar = ∅ ∧ inc' = inc) ∨
          ∃ ξ_tilde y_tilde,
            (ξ_tilde, y_tilde) ∈ P.fixedMinlpSet (fun j ↦ ceilVec (ξ_bar j)) y_bar ∧
            IsMinOn (fun q ↦ P.interpObj (prodWeights q.1) q.2)
              (P.fixedMinlpSet (fun j ↦ ceilVec (ξ_bar j)) y_bar) (ξ_tilde, y_tilde) ∧
            inc' =
              if (P.interpObj (prodWeights ξ_tilde) y_tilde : EReal) < P.incumbentVal inc then
                some (ξ_tilde, y_tilde) else inc) := by rfl

@[simp, grind =]
lemma isLiteralCeilCutStep_iff {n m p : ℕ} {dims : Fin n → ℕ} {P : MultilinearMINLP n dims m p}
    {inc inc' : Option ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ))}
    {cuts cuts' : List ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ))} :
    IsLiteralCeilCutStep P inc cuts inc' cuts' ↔
      ∃ ξ_bar lam_bar ζ_bar y_bar,
        (ξ_bar, lam_bar, ζ_bar, y_bar) ∈ P.excludedExtMilpSet cuts ∧
        IsMinOn (fun q ↦ P.interpObj q.2.1 q.2.2.2) (P.excludedExtMilpSet cuts)
          (ξ_bar, lam_bar, ζ_bar, y_bar) ∧
        (P.interpObj lam_bar y_bar : EReal) < P.incumbentVal inc ∧
        cuts' = (fun j ↦ ceilVec (ξ_bar j), y_bar) :: cuts ∧
        ((P.fixedMinlpSet (fun j ↦ ceilVec (ξ_bar j)) y_bar = ∅ ∧ inc' = inc) ∨
          ∃ ξ_tilde y_tilde,
            (ξ_tilde, y_tilde) ∈ P.fixedMinlpSet (fun j ↦ ceilVec (ξ_bar j)) y_bar ∧
            IsMinOn (fun q ↦ P.interpObj (prodWeights q.1) q.2)
              (P.fixedMinlpSet (fun j ↦ ceilVec (ξ_bar j)) y_bar) (ξ_tilde, y_tilde) ∧
            inc' =
              if (P.interpObj (prodWeights ξ_tilde) y_tilde : EReal) < P.incumbentVal inc then
                some (ξ_tilde, y_tilde) else inc) := by rfl

/-- Stopping condition `P.incumbentVal inc ≤ erealInf (P.excludedExtMilpSet cuts) ...` asserting
that the restricted extended `MILP` dual bound meets or exceeds the primal incumbent. -/
def IsLiteralCeilCutTerminal {n m p : ℕ} {dims : Fin n → ℕ} (P : MultilinearMINLP n dims m p)
    (inc : Option ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ)))
    (cuts : List ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ))) : Prop :=
  P.incumbentVal inc ≤ erealInf (P.excludedExtMilpSet cuts) (fun q ↦ P.interpObj q.2.1 q.2.2.2)

/-- Definitional equality for `IsLiteralCeilCutTerminal`. -/
lemma isLiteralCeilCutTerminal_def {n m p : ℕ} {dims : Fin n → ℕ}
    (P : MultilinearMINLP n dims m p)
    (inc : Option ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ)))
    (cuts : List ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ))) :
    IsLiteralCeilCutTerminal P inc cuts =
      (P.incumbentVal inc ≤
        erealInf (P.excludedExtMilpSet cuts) (fun q ↦ P.interpObj q.2.1 q.2.2.2)) := by rfl

@[simp, grind =]
lemma isLiteralCeilCutTerminal_iff {n m p : ℕ} {dims : Fin n → ℕ}
    {P : MultilinearMINLP n dims m p}
    {inc : Option ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ))}
    {cuts : List ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ))} :
    IsLiteralCeilCutTerminal P inc cuts ↔
      P.incumbentVal inc ≤
        erealInf (P.excludedExtMilpSet cuts) (fun q ↦ P.interpObj q.2.1 q.2.2.2) := by rfl

/-- Two-cell breakpoint axis `[0, 1, 2]` with interior breakpoint `1`. -/
def twoCellAxis : BreakpointGrid 2 where
  point := ![0, 1, 2]
  strictMono a b hab := by fin_cases a <;> fin_cases b <;> simp at hab ⊢

@[simp] lemma twoCellAxis_point_zero : twoCellAxis.point 0 = 0 := by rfl
@[simp] lemma twoCellAxis_point_one : twoCellAxis.point 1 = 1 := by rfl
@[simp] lemma twoCellAxis_point_two : twoCellAxis.point 2 = 2 := by rfl

/-- Three-dimensional rectangular grid `[0, 1] × [0, 1] × [0, 2]` with `dims = ![1, 1, 2]`. -/
def ceilLoopGrid : RectGrid 3 ![1, 1, 2] where
  axis | ⟨0, _⟩ => unitIntervalAxis | ⟨1, _⟩ => unitIntervalAxis | ⟨2, _⟩ => twoCellAxis

@[simp] lemma ceilLoopGrid_axis_zero : ceilLoopGrid.axis 0 = unitIntervalAxis := by rfl
@[simp] lemma ceilLoopGrid_axis_one : ceilLoopGrid.axis 1 = unitIntervalAxis := by rfl
@[simp] lemma ceilLoopGrid_axis_two : ceilLoopGrid.axis 2 = twoCellAxis := by rfl

/-- Three-dimensional `MultilinearMINLP` instance (`dims = ![1, 1, 2]`, `m = 4`, `p = 0`) on
`[0, 1] × [0, 1] × [0, 2]` pinning $x_0 = 1 / 2$ and $x_1 = 1 / 2$, with lookup table equal to `0`
at $(0, 1, 1)$ and $(1, 0, 1)$ and `2` at all other grid vertices. -/
noncomputable def ceilLoopMINLP : MultilinearMINLP 3 ![1, 1, 2] 4 0 where
  grid := ceilLoopGrid
  X := ceilLoopGrid.box
  objFunc z := if (z 0 = 0 ∧ z 1 = 1 ∧ z 2 = 1) ∨ (z 0 = 1 ∧ z 1 = 0 ∧ z 2 = 1) then 0 else 2
  objBin := Fin.elim0
  constrFunc := fun | 0 => (· 0) | 1 => (-· 0) | 2 => (· 1) | 3 => (-· 1)
  constrBin _ := Fin.elim0
  rhs := ![1 / 2, -(1 / 2), 1 / 2, -(1 / 2)]

/-- All grid vertices of `ceilLoopMINLP` belong to `ceilLoopMINLP.X`. -/
theorem ceilLoopMINLP_hasGridInDomain : ceilLoopMINLP.HasGridInDomain :=
  hasGridInDomain_of_X_eq_box rfl

/-- The continuous domain `ceilLoopMINLP.X` is closed in `Fin 3 → ℝ`. -/
theorem isClosed_ceilLoopMINLP_X : IsClosed ceilLoopMINLP.X :=
  isClosed_rectGrid_box ceilLoopGrid

/-- Equality `ceilLoopMINLP.X = convexHull ℝ ceilLoopMINLP.grid.gridPoints`. -/
theorem ceilLoopMINLP_X_eq_convexHull :
    ceilLoopMINLP.X = convexHull ℝ ceilLoopMINLP.grid.gridPoints :=
  (convexHull_gridPoints_eq_box ceilLoopGrid).symm

section CeilLoopAnalysis

private lemma sum_axis0 (v : Fin (![1, 1, 2] (0 : Fin 3) + 1) → ℝ) : ∑ i, v i = v 0 + v 1 :=
  Fin.sum_univ_two v

private lemma sum_axis1 (v : Fin (![1, 1, 2] (1 : Fin 3) + 1) → ℝ) : ∑ i, v i = v 0 + v 1 :=
  Fin.sum_univ_two v

private lemma sum_axis2 (v : Fin (![1, 1, 2] (2 : Fin 3) + 1) → ℝ) :
    ∑ i, v i = v 0 + v 1 + v 2 := Fin.sum_univ_three v

private def loopIdxA : MultiIdx ![1, 1, 2] | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 1
private def loopIdxB : MultiIdx ![1, 1, 2] | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1

private lemma loopIdxA_ne_loopIdxB : loopIdxA ≠ loopIdxB :=
  fun h ↦ Fin.zero_ne_one (congrFun h 0 : (0 : Fin 2) = 1)

private noncomputable def loopXiOpt : ∀ j : Fin 3, Fin (![1, 1, 2] j + 1) → ℝ
  | ⟨0, _⟩ => ![1 / 2, 1 / 2] | ⟨1, _⟩ => ![1 / 2, 1 / 2] | ⟨2, _⟩ => ![0, 1, 0]

private def loopCutVec : ∀ j : Fin 3, Fin (![1, 1, 2] j + 1) → ℝ
  | ⟨0, _⟩ => ![1, 1] | ⟨1, _⟩ => ![1, 1] | ⟨2, _⟩ => ![0, 1, 0]

private def loopSelectorTwo : ∀ j : Fin 3, Fin (![1, 1, 2] j + 1) → ℝ
  | ⟨0, _⟩ => ![1, 1] | ⟨1, _⟩ => ![1, 1] | ⟨2, _⟩ => ![1, 1, 0]

private noncomputable def loopLamZero : MultiIdx ![1, 1, 2] → ℝ :=
  fun k ↦ if k = loopIdxA then 1 / 2 else if k = loopIdxB then 1 / 2 else 0

private lemma ceilVec_loopXiOpt : (fun j ↦ ceilVec (loopXiOpt j)) = loopCutVec := by
  have hp : ceilVec (![1 / 2, 1 / 2] : Fin 2 → ℝ) = ![1, 1] := by
    rw [funext_iff, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩ <;> (rw [ceilVec_eq_ite_of_mem_Icc (by norm_num)]; norm_num)
  have ht : ceilVec (![0, 1, 0] : Fin 3 → ℝ) = ![0, 1, 0] := by
    rw [funext_iff, forall_fin_three]
    refine ⟨?_, ?_, ?_⟩ <;> (rw [ceilVec_eq_ite_of_mem_Icc (by norm_num)]; norm_num)
  exact funext (forall_fin_three.mpr ⟨hp, hp, ht⟩)

private lemma ceilLoop_vertex_obj (k : MultiIdx ![1, 1, 2]) :
    ceilLoopMINLP.objFunc (ceilLoopMINLP.grid.vertex k) =
      2 - (if k = loopIdxA then 2 else 0) - (if k = loopIdxB then 2 else 0) := by
  have hpt0 (i : Fin 2) : unitIntervalAxis.point i = 0 ↔ i = 0 := by
    revert i; rw [Fin.forall_fin_two]; norm_num
  have hpt1 (i : Fin 2) : unitIntervalAxis.point i = 1 ↔ i = 1 := by
    revert i; rw [Fin.forall_fin_two]; norm_num
  have hpt2 (i : Fin 3) : twoCellAxis.point i = 1 ↔ i = 1 := by
    revert i; rw [forall_fin_three]; norm_num
  have hkA : (ceilLoopGrid.vertex k 0 = 0 ∧ ceilLoopGrid.vertex k 1 = 1 ∧
      ceilLoopGrid.vertex k 2 = 1) ↔ k = loopIdxA := by
    simp only [RectGrid.vertex_apply, ceilLoopGrid_axis_zero, ceilLoopGrid_axis_one,
      ceilLoopGrid_axis_two, hpt0 (k 0), hpt1 (k 1), hpt2 (k 2)]
    exact ⟨fun ⟨h0, h1, h2⟩ ↦ funext (forall_fin_three.mpr ⟨h0, h1, h2⟩),
      fun h ↦ by subst h; exact ⟨rfl, rfl, rfl⟩⟩
  have hkB : (ceilLoopGrid.vertex k 0 = 1 ∧ ceilLoopGrid.vertex k 1 = 0 ∧
      ceilLoopGrid.vertex k 2 = 1) ↔ k = loopIdxB := by
    simp only [RectGrid.vertex_apply, ceilLoopGrid_axis_zero, ceilLoopGrid_axis_one,
      ceilLoopGrid_axis_two, hpt1 (k 0), hpt0 (k 1), hpt2 (k 2)]
    exact ⟨fun ⟨h0, h1, h2⟩ ↦ funext (forall_fin_three.mpr ⟨h0, h1, h2⟩),
      fun h ↦ by subst h; exact ⟨rfl, rfl, rfl⟩⟩
  change (if (ceilLoopGrid.vertex k 0 = 0 ∧ ceilLoopGrid.vertex k 1 = 1 ∧
        ceilLoopGrid.vertex k 2 = 1) ∨
      (ceilLoopGrid.vertex k 0 = 1 ∧ ceilLoopGrid.vertex k 1 = 0 ∧
        ceilLoopGrid.vertex k 2 = 1) then (0 : ℝ) else 2) =
    2 - (if k = loopIdxA then 2 else 0) - (if k = loopIdxB then 2 else 0)
  by_cases hA : k = loopIdxA
  · have hc := Or.inl (b := ceilLoopGrid.vertex k 0 = 1 ∧ ceilLoopGrid.vertex k 1 = 0 ∧
      ceilLoopGrid.vertex k 2 = 1) (hkA.mpr hA)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]; simp [hA, loopIdxA_ne_loopIdxB]
  · by_cases hB : k = loopIdxB
    · have hc := Or.inr (a := ceilLoopGrid.vertex k 0 = 0 ∧ ceilLoopGrid.vertex k 1 = 1 ∧
        ceilLoopGrid.vertex k 2 = 1) (hkB.mpr hB)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]; simp [hB, loopIdxA_ne_loopIdxB.symm]
    · have hc : ¬ ((ceilLoopGrid.vertex k 0 = 0 ∧ ceilLoopGrid.vertex k 1 = 1 ∧
          ceilLoopGrid.vertex k 2 = 1) ∨ (ceilLoopGrid.vertex k 0 = 1 ∧
          ceilLoopGrid.vertex k 1 = 0 ∧ ceilLoopGrid.vertex k 2 = 1)) := by
        rw [hkA, hkB]; push Not; exact ⟨hA, hB⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]; simp [hA, hB]

private lemma ceilLoop_interpObj_eq (lam : MultiIdx ![1, 1, 2] → ℝ) (y : Fin 0 → ℝ) :
    ceilLoopMINLP.interpObj lam y =
      2 * (∑ k : MultiIdx ![1, 1, 2], lam k) - 2 * lam loopIdxA - 2 * lam loopIdxB := by
  classical
  rw [ceilLoopMINLP.interpObj_apply, multilinearEval_apply]
  have hy : (∑ l : Fin 0, ceilLoopMINLP.objBin l * y l) = 0 := by simp
  rw [hy, add_zero]
  have hexp : ∑ k, lam k * ceilLoopMINLP.objFunc (ceilLoopMINLP.grid.vertex k) =
      2 * (∑ k, lam k) - (∑ k, if k = loopIdxA then 2 * lam k else 0) -
        (∑ k, if k = loopIdxB then 2 * lam k else 0) := by
    simp only [ceilLoop_vertex_obj, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
  rw [hexp]; simp

private lemma multilinearEval_coord_of_marginal_loop
    {ξ : ∀ j : Fin 3, Fin (![1, 1, 2] j + 1) → ℝ} {lam : MultiIdx ![1, 1, 2] → ℝ}
    (hmarg : IsMarginalConstraints ξ lam) (j : Fin 3) :
    multilinearEval (fun k ↦ ceilLoopGrid.vertex k j) lam = ceilLoopMINLP.coordOfWeights ξ j := by
  classical
  rw [multilinearEval_apply, ceilLoopMINLP.coordOfWeights_apply,
    ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun k : MultiIdx ![1, 1, 2] ↦ k j) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(isMarginalConstraints_iff.mp hmarg) j i, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [RectGrid.vertex_apply, (Finset.mem_filter.mp hk).2]; rfl

private lemma ceilLoop_constr_iff {ξ : ∀ j : Fin 3, Fin (![1, 1, 2] j + 1) → ℝ}
    {lam : MultiIdx ![1, 1, 2] → ℝ} (hmarg : IsMarginalConstraints ξ lam) (y : Fin 0 → ℝ) :
    (∀ i : Fin 4,
      multilinearEval (fun k ↦ ceilLoopMINLP.constrFunc i (ceilLoopMINLP.grid.vertex k)) lam +
        ∑ l : Fin 0, ceilLoopMINLP.constrBin i l * y l ≤ ceilLoopMINLP.rhs i) ↔
    (ceilLoopMINLP.coordOfWeights ξ 0 = 1 / 2 ∧ ceilLoopMINLP.coordOfWeights ξ 1 = 1 / 2) := by
  have hc0 := multilinearEval_coord_of_marginal_loop hmarg 0
  have hc1 := multilinearEval_coord_of_marginal_loop hmarg 1
  have hneg (j : Fin 3) : multilinearEval (fun k ↦ -ceilLoopGrid.vertex k j) lam =
      -multilinearEval (fun k ↦ ceilLoopGrid.vertex k j) lam := by
    rw [multilinearEval_apply, multilinearEval_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h0 h1 h2 h3
    change multilinearEval (fun k ↦ ceilLoopGrid.vertex k 0) lam ≤ 1 / 2 at h0
    change multilinearEval (fun k ↦ -ceilLoopGrid.vertex k 0) lam ≤ -(1 / 2) at h1
    change multilinearEval (fun k ↦ ceilLoopGrid.vertex k 1) lam ≤ 1 / 2 at h2
    change multilinearEval (fun k ↦ -ceilLoopGrid.vertex k 1) lam ≤ -(1 / 2) at h3
    rw [hneg 0, hc0] at h1; rw [hc0] at h0; rw [hneg 1, hc1] at h3; rw [hc1] at h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hx0, hx1⟩ i
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    fin_cases i
    · change multilinearEval (fun k ↦ ceilLoopGrid.vertex k 0) lam ≤ 1 / 2; linarith [hc0]
    · change multilinearEval (fun k ↦ -ceilLoopGrid.vertex k 0) lam ≤ -(1 / 2)
      rw [hneg 0, hc0]; linarith
    · change multilinearEval (fun k ↦ ceilLoopGrid.vertex k 1) lam ≤ 1 / 2; linarith [hc1]
    · change multilinearEval (fun k ↦ -ceilLoopGrid.vertex k 1) lam ≤ -(1 / 2)
      rw [hneg 1, hc1]; linarith

private lemma ceilLoop_xi_zero_one_eq {ξ : ∀ j : Fin 3, Fin (![1, 1, 2] j + 1) → ℝ}
    (hsum0 : ∑ i, ξ 0 i = 1) (hsum1 : ∑ i, ξ 1 i = 1)
    (hx0 : ceilLoopMINLP.coordOfWeights ξ 0 = 1 / 2)
    (hx1 : ceilLoopMINLP.coordOfWeights ξ 1 = 1 / 2) :
    ξ 0 = ![1 / 2, 1 / 2] ∧ ξ 1 = ![1 / 2, 1 / 2] := by
  let v0 : Fin 2 → ℝ := ξ 0; let v1 : Fin 2 → ℝ := ξ 1
  have hs0 : v0 0 + v0 1 = 1 := Fin.sum_univ_two v0 ▸ hsum0
  have hs1 : v1 0 + v1 1 = 1 := Fin.sum_univ_two v1 ▸ hsum1
  have hc0 : v0 0 * 0 + v0 1 * 1 = 1 / 2 := by
    rw [ceilLoopMINLP.coordOfWeights_apply] at hx0
    exact Fin.sum_univ_two (fun i : Fin 2 ↦ v0 i * unitIntervalAxis.point i) ▸ hx0
  have hc1 : v1 0 * 0 + v1 1 * 1 = 1 / 2 := by
    rw [ceilLoopMINLP.coordOfWeights_apply] at hx1
    exact Fin.sum_univ_two (fun i : Fin 2 ↦ v1 i * unitIntervalAxis.point i) ▸ hx1
  exact ⟨funext (Fin.forall_fin_two.mpr
      ⟨by change v0 0 = 1 / 2; linarith, by change v0 1 = 1 / 2; linarith⟩),
    funext (Fin.forall_fin_two.mpr
      ⟨by change v1 0 = 1 / 2; linarith, by change v1 1 = 1 / 2; linarith⟩)⟩

private lemma minlpFeasible_loopXiOpt : ceilLoopMINLP.MinlpFeasible loopXiOpt Fin.elim0 := by
  rw [ceilLoopMINLP.minlpFeasible_iff]
  have hsos2 : IsSOS2 (![0, 1, 0] : Fin 3 → ℝ) := by
    rw [isSOS2_iff, forall_fin_three]
    refine ⟨forall_fin_three.mpr ?_, forall_fin_three.mpr ?_, forall_fin_three.mpr ?_⟩ <;> simp
  have hsum : ∀ j : Fin 3, ∑ i, loopXiOpt j i = 1 :=
    forall_fin_three.mpr ⟨by rw [sum_axis0]; dsimp [loopXiOpt]; norm_num,
      by rw [sum_axis1]; dsimp [loopXiOpt]; norm_num,
      by rw [sum_axis2]; dsimp [loopXiOpt]; norm_num⟩
  have hcoord0 : ceilLoopMINLP.coordOfWeights loopXiOpt 0 = 1 / 2 := by
    rw [ceilLoopMINLP.coordOfWeights_apply, sum_axis0]
    change (1 / 2 : ℝ) * 0 + (1 / 2) * 1 = 1 / 2; norm_num
  have hcoord1 : ceilLoopMINLP.coordOfWeights loopXiOpt 1 = 1 / 2 := by
    rw [ceilLoopMINLP.coordOfWeights_apply, sum_axis1]
    change (1 / 2 : ℝ) * 0 + (1 / 2) * 1 = 1 / 2; norm_num
  have hcoord2 : ceilLoopMINLP.coordOfWeights loopXiOpt 2 = 1 := by
    rw [ceilLoopMINLP.coordOfWeights_apply, sum_axis2]
    change (0 : ℝ) * 0 + 1 * 1 + 0 * 2 = 1; norm_num
  have hcon := (ceilLoop_constr_iff (isMarginalConstraints_prodWeights hsum) Fin.elim0).mpr
    ⟨hcoord0, hcoord1⟩
  refine ⟨forall_fin_three.mpr
    ⟨⟨Fin.forall_fin_two.mpr ⟨by dsimp [loopXiOpt]; norm_num, by dsimp [loopXiOpt]; norm_num⟩,
      hsum 0, isSOS2_fin_two _⟩,
     ⟨Fin.forall_fin_two.mpr ⟨by dsimp [loopXiOpt]; norm_num, by dsimp [loopXiOpt]; norm_num⟩,
      hsum 1, isSOS2_fin_two _⟩,
     ⟨forall_fin_three.mpr ⟨by dsimp [loopXiOpt]; norm_num, by dsimp [loopXiOpt]; norm_num,
        by dsimp [loopXiOpt]; norm_num⟩, hsum 2, hsos2⟩⟩,
    ?_, fun l ↦ Fin.elim0 l, hcon⟩
  change ceilLoopMINLP.coordOfWeights loopXiOpt ∈ ceilLoopGrid.box
  rw [RectGrid.mem_box_iff, forall_fin_three]
  refine ⟨?_, ?_, ?_⟩
  · change ceilLoopMINLP.coordOfWeights loopXiOpt 0 ∈
      Set.Icc unitIntervalAxis.minPoint unitIntervalAxis.maxPoint
    rw [hcoord0, BreakpointGrid.minPoint_def, BreakpointGrid.maxPoint_def, Fin.last]; norm_num
  · change ceilLoopMINLP.coordOfWeights loopXiOpt 1 ∈
      Set.Icc unitIntervalAxis.minPoint unitIntervalAxis.maxPoint
    rw [hcoord1, BreakpointGrid.minPoint_def, BreakpointGrid.maxPoint_def, Fin.last]; norm_num
  · change ceilLoopMINLP.coordOfWeights loopXiOpt 2 ∈
      Set.Icc twoCellAxis.minPoint twoCellAxis.maxPoint
    rw [hcoord2, BreakpointGrid.minPoint_def, BreakpointGrid.maxPoint_def, Fin.last]; norm_num

private lemma ceilLoop_minlpObj_eq {ξ : ∀ j : Fin 3, Fin (![1, 1, 2] j + 1) → ℝ}
    {y : Fin 0 → ℝ} (h : ceilLoopMINLP.MinlpFeasible ξ y) :
    ceilLoopMINLP.interpObj (prodWeights ξ) y = 2 - ξ 2 1 := by
  have hraw := ceilLoopMINLP.minlpFeasible_iff.mp h
  have hsum : ∀ j : Fin 3, ∑ i, ξ j i = 1 := fun j ↦ (hraw.1 j).2.1
  rcases (ceilLoop_constr_iff (isMarginalConstraints_prodWeights hsum) y).mp hraw.2.2.2 with
    ⟨hx0, hx1⟩
  rcases ceilLoop_xi_zero_one_eq (hsum 0) (hsum 1) hx0 hx1 with ⟨hξ0, hξ1⟩
  have hsumPW : ∑ k : MultiIdx ![1, 1, 2], prodWeights ξ k = 1 :=
    (sum_prodWeights ξ).trans (Finset.prod_eq_one fun j _ ↦ hsum j)
  have hpwA : prodWeights ξ loopIdxA = (1 / 4) * ξ 2 1 := by
    rw [prodWeights_apply, Fin.prod_univ_three]
    change ξ 0 0 * ξ 1 1 * ξ 2 1 = (1 / 4) * ξ 2 1
    rw [hξ0, hξ1]; change (1 / 2 : ℝ) * (1 / 2) * ξ 2 1 = (1 / 4) * ξ 2 1; ring
  have hpwB : prodWeights ξ loopIdxB = (1 / 4) * ξ 2 1 := by
    rw [prodWeights_apply, Fin.prod_univ_three]
    change ξ 0 1 * ξ 1 0 * ξ 2 1 = (1 / 4) * ξ 2 1
    rw [hξ0, hξ1]; change (1 / 2 : ℝ) * (1 / 2) * ξ 2 1 = (1 / 4) * ξ 2 1; ring
  rw [ceilLoop_interpObj_eq, hsumPW, hpwA, hpwB]; ring

private lemma one_le_ceilLoop_minlpObj {ξ : ∀ j : Fin 3, Fin (![1, 1, 2] j + 1) → ℝ}
    {y : Fin 0 → ℝ} (h : ceilLoopMINLP.MinlpFeasible ξ y) :
    1 ≤ ceilLoopMINLP.interpObj (prodWeights ξ) y := by
  have hraw := ceilLoopMINLP.minlpFeasible_iff.mp h
  have hs2 := (hraw.1 2).2.1; rw [sum_axis2] at hs2
  rw [ceilLoop_minlpObj_eq h]; linarith [(hraw.1 2).1 0, (hraw.1 2).1 2]

private lemma ceilLoop_minlpObj_loopXiOpt :
    ceilLoopMINLP.interpObj (prodWeights loopXiOpt) Fin.elim0 = 1 := by
  rw [ceilLoop_minlpObj_eq minlpFeasible_loopXiOpt]; dsimp [loopXiOpt]; norm_num

/-- Nonemptiness of `ceilLoopMINLP.minlpFeasibleSet`. -/
theorem ceilLoopMINLP_minlpFeasibleSet_nonempty :
    ceilLoopMINLP.minlpFeasibleSet.Nonempty :=
  ⟨(loopXiOpt, Fin.elim0), ceilLoopMINLP.mem_minlpFeasibleSet_iff.mpr minlpFeasible_loopXiOpt⟩

/-- The true `MINLP` optimal value of `ceilLoopMINLP` is `1`. -/
theorem ceilLoopMINLP_erealMinlpOpt : ceilLoopMINLP.erealMinlpOpt = (1 : EReal) := by
  rw [ceilLoopMINLP.erealMinlpOpt_def]
  have hmem : (loopXiOpt, Fin.elim0) ∈ ceilLoopMINLP.minlpFeasibleSet :=
    ceilLoopMINLP.mem_minlpFeasibleSet_iff.mpr minlpFeasible_loopXiOpt
  have hmin : IsMinOn (fun q ↦ ceilLoopMINLP.interpObj (prodWeights q.1) q.2)
      ceilLoopMINLP.minlpFeasibleSet (loopXiOpt, Fin.elim0) := fun ⟨ξ, y⟩ hq ↦ by
    change ceilLoopMINLP.interpObj (prodWeights loopXiOpt) Fin.elim0 ≤
      ceilLoopMINLP.interpObj (prodWeights ξ) y
    rw [ceilLoop_minlpObj_loopXiOpt]
    exact one_le_ceilLoop_minlpObj (ceilLoopMINLP.mem_minlpFeasibleSet_iff.mp hq)
  rw [erealInf_eq_coe_of_isMinOn hmem hmin, ceilLoop_minlpObj_loopXiOpt]; rfl

private lemma ceilLoop_milpObj_nonneg {ξ : ∀ j : Fin 3, Fin (![1, 1, 2] j + 1) → ℝ}
    {lam : MultiIdx ![1, 1, 2] → ℝ} {y : Fin 0 → ℝ}
    (h : ceilLoopMINLP.MilpFeasible ξ lam y) : 0 ≤ ceilLoopMINLP.interpObj lam y := by
  classical
  have hraw := ceilLoopMINLP.milpFeasible_iff.mp h
  have hsum1 := hraw.2.2.1.sum_lam_eq_one (by decide) fun j ↦ (hraw.1 j).1
  have hle := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({loopIdxA, loopIdxB} : Finset (MultiIdx ![1, 1, 2])))
    fun k _ _ ↦ (hraw.2.1 k).1
  rw [Finset.sum_pair loopIdxA_ne_loopIdxB] at hle
  rw [ceilLoop_interpObj_eq, hsum1]; linarith

private lemma isMarginalConstraints_loopWitness :
    IsMarginalConstraints loopXiOpt loopLamZero := by
  have hsupp : ∀ (j : Fin 3) (i : Fin (![1, 1, 2] j + 1)),
      ∑ k ∈ Finset.univ.filter (fun k : MultiIdx ![1, 1, 2] ↦ k j = i), loopLamZero k =
        (if (loopIdxA j : ℕ) = (i : ℕ) then 1 / 2 else 0) +
          (if (loopIdxB j : ℕ) = (i : ℕ) then 1 / 2 else 0) := by
    classical
    intro j i
    have hsub : ∑ k ∈ Finset.univ.filter (fun k : MultiIdx ![1, 1, 2] ↦ k j = i), loopLamZero k =
        ∑ k ∈ ({loopIdxA, loopIdxB} : Finset (MultiIdx ![1, 1, 2])),
          if (k j : ℕ) = (i : ℕ) then loopLamZero k else 0 := by
      simp_rw [← Fin.ext_iff]; rw [← Finset.sum_filter]; symm
      refine Finset.sum_subset (Finset.filter_subset_filter _ (Finset.subset_univ _))
        fun k hk hnot ↦ ?_
      have hnotP : k ∉ ({loopIdxA, loopIdxB} : Finset (MultiIdx ![1, 1, 2])) :=
        fun hp ↦ hnot (Finset.mem_filter.mpr ⟨hp, (Finset.mem_filter.mp hk).2⟩)
      simp [loopLamZero, show k ≠ loopIdxA from fun h ↦ hnotP (by simp [h]),
        show k ≠ loopIdxB from fun h ↦ hnotP (by simp [h])]
    rw [hsub, Finset.sum_pair loopIdxA_ne_loopIdxB]
    simp [loopLamZero, loopIdxA_ne_loopIdxB.symm]
  rw [isMarginalConstraints_iff]; simp_rw [hsupp]; rw [forall_fin_three]
  refine ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    forall_fin_three.mpr ⟨?_, ?_, ?_⟩⟩ <;> (dsimp [loopXiOpt, loopIdxA, loopIdxB]; norm_num)

private lemma extMilpFeasible_loopWitness :
    ceilLoopMINLP.ExtMilpFeasible loopXiOpt loopLamZero loopSelectorTwo Fin.elim0 := by
  have hminlp := ceilLoopMINLP.minlpFeasible_iff.mp minlpFeasible_loopXiOpt
  have hζ2 : IsSOS2 (![1, 1, 0] : Fin 3 → ℝ) := by
    rw [isSOS2_iff, forall_fin_three]
    refine ⟨forall_fin_three.mpr ?_, forall_fin_three.mpr ?_, forall_fin_three.mpr ?_⟩ <;> simp
  have hζ : IsSOS2Selector loopSelectorTwo :=
    isSOS2Selector_iff.mpr <| forall_fin_three.mpr
      ⟨⟨isBinaryVec_iff.mpr (Fin.forall_fin_two.mpr ⟨isBinary_one, isBinary_one⟩),
        isSOS2_fin_two _⟩,
       ⟨isBinaryVec_iff.mpr (Fin.forall_fin_two.mpr ⟨isBinary_one, isBinary_one⟩),
        isSOS2_fin_two _⟩,
       ⟨isBinaryVec_iff.mpr (forall_fin_three.mpr ⟨isBinary_one, isBinary_one, isBinary_zero⟩),
        hζ2⟩⟩
  have hle : ∀ j : Fin 3, loopXiOpt j ≤ loopSelectorTwo j :=
    forall_fin_three.mpr
      ⟨Fin.forall_fin_two.mpr ⟨by dsimp [loopXiOpt, loopSelectorTwo]; norm_num,
        by dsimp [loopXiOpt, loopSelectorTwo]; norm_num⟩,
       Fin.forall_fin_two.mpr ⟨by dsimp [loopXiOpt, loopSelectorTwo]; norm_num,
        by dsimp [loopXiOpt, loopSelectorTwo]; norm_num⟩,
       forall_fin_three.mpr ⟨by dsimp [loopXiOpt, loopSelectorTwo]; norm_num,
        by dsimp [loopXiOpt, loopSelectorTwo]; norm_num,
        by dsimp [loopXiOpt, loopSelectorTwo]; norm_num⟩⟩
  have hlamIcc : ∀ k : MultiIdx ![1, 1, 2], loopLamZero k ∈ Set.Icc (0 : ℝ) 1 := by
    classical intro k; dsimp [loopLamZero]; split_ifs <;> norm_num
  have hcoord := (ceilLoop_constr_iff
    (isMarginalConstraints_prodWeights fun j ↦ (hminlp.1 j).2.1) Fin.elim0).mp hminlp.2.2.2
  rw [ceilLoopMINLP.extMilpFeasible_iff]
  exact ⟨fun j ↦ (hminlp.1 j).2.1, hζ, hle, hlamIcc, isMarginalConstraints_loopWitness,
    hminlp.2.1, hminlp.2.2.1,
    (ceilLoop_constr_iff isMarginalConstraints_loopWitness Fin.elim0).mpr hcoord⟩

private lemma loopSelectorTwo_sum_eq_two :
    ∀ j : Fin 3, ∑ i : Fin (![1, 1, 2] j + 1), loopSelectorTwo j i = 2 :=
  forall_fin_three.mpr ⟨by rw [sum_axis0]; dsimp [loopSelectorTwo]; norm_num,
    by rw [sum_axis1]; dsimp [loopSelectorTwo]; norm_num,
    by rw [sum_axis2]; dsimp [loopSelectorTwo]; norm_num⟩

private lemma ceilLoop_interpObj_loopLamZero :
    ceilLoopMINLP.interpObj loopLamZero Fin.elim0 = 0 := by
  classical
  have hraw := ceilLoopMINLP.milpFeasible_iff.mp extMilpFeasible_loopWitness.milpFeasible
  have hsum1 := hraw.2.2.1.sum_lam_eq_one (by decide) fun j ↦ (hraw.1 j).1
  have hA : loopLamZero loopIdxA = 1 / 2 := by simp [loopLamZero]
  have hB : loopLamZero loopIdxB = 1 / 2 := by simp [loopLamZero, loopIdxA_ne_loopIdxB.symm]
  rw [ceilLoop_interpObj_eq, hsum1, hA, hB]; norm_num

private lemma noGoodCutExpr_loopCutVec_loopSelectorTwo :
    noGoodCutExpr loopCutVec Fin.elim0 loopSelectorTwo Fin.elim0 = 1 := by
  rw [noGoodCutExpr_apply, Fin.sum_univ_three, sum_axis0, sum_axis1, sum_axis2]
  have hy : (∑ l : Fin 0,
      (Fin.elim0 l * (1 - Fin.elim0 l) + (1 - Fin.elim0 l) * Fin.elim0 l : ℝ)) = 0 := by simp
  rw [hy, add_zero]
  change ((1 - 1) * 1 + (1 - 1) * 1) + ((1 - 1) * 1 + (1 - 1) * 1) +
      ((1 - 0) * 1 + (1 - 1) * 1 + (1 - 0) * 0) = (1 : ℝ); norm_num

private lemma loopWitness_mem_and_isMinOn_excludedExtMilpSet
    {cuts : List ((∀ j : Fin 3, Fin (![1, 1, 2] j + 1) → ℝ) × (Fin 0 → ℝ))}
    (hcuts : ∀ c ∈ cuts, c = (loopCutVec, Fin.elim0)) :
    (loopXiOpt, loopLamZero, loopSelectorTwo, Fin.elim0) ∈
      ceilLoopMINLP.excludedExtMilpSet cuts ∧
    IsMinOn (fun q ↦ ceilLoopMINLP.interpObj q.2.1 q.2.2.2)
      (ceilLoopMINLP.excludedExtMilpSet cuts)
      (loopXiOpt, loopLamZero, loopSelectorTwo, Fin.elim0) := by
  refine ⟨ceilLoopMINLP.mem_excludedExtMilpSet_iff.mpr
    ⟨ceilLoopMINLP.mem_extMilpFeasibleSet_iff.mpr extMilpFeasible_loopWitness, fun c hc ↦ ?_⟩, ?_⟩
  · rcases hcuts c hc with rfl; rw [noGoodCutExpr_loopCutVec_loopSelectorTwo]
  · rintro ⟨ξ, lam, ζ, y⟩ hq
    change ceilLoopMINLP.interpObj loopLamZero Fin.elim0 ≤ ceilLoopMINLP.interpObj lam y
    rw [ceilLoop_interpObj_loopLamZero]
    exact ceilLoop_milpObj_nonneg (ceilLoopMINLP.mem_extMilpFeasibleSet_iff.mp
      (ceilLoopMINLP.mem_excludedExtMilpSet_iff.mp hq).1).milpFeasible

private lemma loopXiOpt_mem_and_isMinOn_fixedMinlpSet :
    (loopXiOpt, Fin.elim0) ∈ ceilLoopMINLP.fixedMinlpSet loopCutVec Fin.elim0 ∧
    IsMinOn (fun q ↦ ceilLoopMINLP.interpObj (prodWeights q.1) q.2)
      (ceilLoopMINLP.fixedMinlpSet loopCutVec Fin.elim0) (loopXiOpt, Fin.elim0) := by
  refine ⟨ceilVec_loopXiOpt ▸ ceilLoopMINLP.mem_fixedMinlpSet_ceilVec
    (ceilLoopMINLP.mem_minlpFeasibleSet_iff.mpr minlpFeasible_loopXiOpt), fun ⟨ξ, y⟩ hq ↦ ?_⟩
  change ceilLoopMINLP.interpObj (prodWeights loopXiOpt) Fin.elim0 ≤
    ceilLoopMINLP.interpObj (prodWeights ξ) y
  rw [ceilLoop_minlpObj_loopXiOpt]
  exact one_le_ceilLoop_minlpObj (ceilLoopMINLP.mem_fixedMinlpSet_iff.mp hq).1

private lemma xi_eq_loopXiOpt_of_interpObj_eq_zero
    {ξ ζ : ∀ j : Fin 3, Fin (![1, 1, 2] j + 1) → ℝ} {lam : MultiIdx ![1, 1, 2] → ℝ}
    {y : Fin 0 → ℝ} (hext : ceilLoopMINLP.ExtMilpFeasible ξ lam ζ y)
    (hzero : ceilLoopMINLP.interpObj lam y = 0) : ξ = loopXiOpt := by
  classical
  have hmilp := hext.milpFeasible
  have hraw := ceilLoopMINLP.milpFeasible_iff.mp hmilp
  have hsum1 := hraw.2.2.1.sum_lam_eq_one (by decide) fun j ↦ (hraw.1 j).1
  rcases (ceilLoop_constr_iff hraw.2.2.1 y).mp hraw.2.2.2.2.2 with ⟨hx0, hx1⟩
  rcases ceilLoop_xi_zero_one_eq (hraw.1 0).1 (hraw.1 1).1 hx0 hx1 with ⟨hξ0, hξ1⟩
  have hAB : lam loopIdxA + lam loopIdxB = 1 := by
    have hobj := ceilLoop_interpObj_eq lam y; rw [hzero, hsum1] at hobj; linarith
  have hxi21_ge : 1 ≤ ξ 2 1 := by
    rw [(isMarginalConstraints_iff.mp hraw.2.2.1) 2 1]
    have hsub : ({loopIdxA, loopIdxB} : Finset (MultiIdx ![1, 1, 2])) ⊆
        Finset.univ.filter (fun k : MultiIdx ![1, 1, 2] ↦ k 2 = 1) := fun k hk ↦ by
      rcases Finset.mem_insert.mp hk with rfl | hkB
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      · rw [Finset.mem_singleton.mp hkB]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ (hraw.2.1 k).1
    rwa [Finset.sum_pair loopIdxA_ne_loopIdxB, hAB] at hle
  let v2 : Fin 3 → ℝ := ξ 2
  have hs2 : v2 0 + v2 1 + v2 2 = 1 := Fin.sum_univ_three v2 ▸ (hraw.1 2).1
  have hv21 : 1 ≤ v2 1 := hxi21_ge
  have hv20 : 0 ≤ v2 0 := hmilp.xi_nonneg 2 0
  have hv22 : 0 ≤ v2 2 := hmilp.xi_nonneg 2 2
  exact funext <| forall_fin_three.mpr ⟨hξ0, hξ1, funext <| forall_fin_three.mpr
    ⟨by change v2 0 = 0; linarith, by change v2 1 = 1; linarith, by change v2 2 = 0; linarith⟩⟩

private noncomputable def loopTrace (t : ℕ) :
    Option ((∀ j : Fin 3, Fin (![1, 1, 2] j + 1) → ℝ) × (Fin 0 → ℝ)) ×
      List ((∀ j : Fin 3, Fin (![1, 1, 2] j + 1) → ℝ) × (Fin 0 → ℝ)) :=
  if t = 0 then (none, [])
  else (some (loopXiOpt, Fin.elim0), List.replicate t (loopCutVec, Fin.elim0))

/-- Infinite cycling trace for `ceilLoopMINLP` in which at every step `t : ℕ` the `MILP` minimizer
additionally satisfies the two-ones `SOS2` equality `∀ j : Fin 3, ∑ i, ζ_bar j i = 2`. -/
theorem errata_ceil_cut_infinite_loop_two_ones :
    ∃ trace : ℕ →
      Option ((∀ j : Fin 3, Fin (![1, 1, 2] j + 1) → ℝ) × (Fin 0 → ℝ)) ×
        List ((∀ j : Fin 3, Fin (![1, 1, 2] j + 1) → ℝ) × (Fin 0 → ℝ)),
      trace 0 = (none, []) ∧
      ∀ t : ℕ, ∃ ξ_bar lam_bar ζ_bar y_bar,
        (∀ j : Fin 3, ∑ i : Fin (![1, 1, 2] j + 1), ζ_bar j i = 2) ∧
        (ξ_bar, lam_bar, ζ_bar, y_bar) ∈ ceilLoopMINLP.excludedExtMilpSet (trace t).2 ∧
        IsMinOn (fun q ↦ ceilLoopMINLP.interpObj q.2.1 q.2.2.2)
          (ceilLoopMINLP.excludedExtMilpSet (trace t).2) (ξ_bar, lam_bar, ζ_bar, y_bar) ∧
        (ceilLoopMINLP.interpObj lam_bar y_bar : EReal) <
          ceilLoopMINLP.incumbentVal (trace t).1 ∧
        (trace (t + 1)).2 = (fun j ↦ ceilVec (ξ_bar j), y_bar) :: (trace t).2 ∧
        ∃ ξ_tilde y_tilde,
          (ξ_tilde, y_tilde) ∈
            ceilLoopMINLP.fixedMinlpSet (fun j ↦ ceilVec (ξ_bar j)) y_bar ∧
          IsMinOn (fun q ↦ ceilLoopMINLP.interpObj (prodWeights q.1) q.2)
            (ceilLoopMINLP.fixedMinlpSet (fun j ↦ ceilVec (ξ_bar j)) y_bar) (ξ_tilde, y_tilde) ∧
          (trace (t + 1)).1 =
            if (ceilLoopMINLP.interpObj (prodWeights ξ_tilde) y_tilde : EReal) <
                ceilLoopMINLP.incumbentVal (trace t).1 then
              some (ξ_tilde, y_tilde) else (trace t).1 := by
  refine ⟨loopTrace, rfl, fun t ↦ ?_⟩
  have hcuts : ∀ c ∈ (loopTrace t).2, c = (loopCutVec, Fin.elim0) := by
    dsimp [loopTrace]; split_ifs
    · simp
    · intro c hc; exact List.eq_of_mem_replicate hc
  rcases loopWitness_mem_and_isMinOn_excludedExtMilpSet hcuts with ⟨hmemW, hminW⟩
  rcases loopXiOpt_mem_and_isMinOn_fixedMinlpSet with ⟨hmemFix, hminFix⟩
  refine ⟨loopXiOpt, loopLamZero, loopSelectorTwo, Fin.elim0, loopSelectorTwo_sum_eq_two,
    hmemW, hminW, ?_, ?_, loopXiOpt, Fin.elim0, ceilVec_loopXiOpt.symm ▸ hmemFix,
    ceilVec_loopXiOpt.symm ▸ hminFix, ?_⟩
  · rw [ceilLoop_interpObj_loopLamZero]
    cases t with
    | zero => simp [loopTrace]
    | succ t =>
      simp only [loopTrace, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        MultilinearMINLP.incumbentVal_some, ceilLoop_minlpObj_loopXiOpt]
      exact EReal.coe_lt_coe_iff.mpr (by norm_num)
  · rw [ceilVec_loopXiOpt]
    cases t with
    | zero => rfl
    | succ t => simp [loopTrace, List.replicate_succ]
  · cases t <;> simp [loopTrace]

/-- Existence of an infinite valid literal ceiling-cut execution trace on `ceilLoopMINLP` starting
from `(none, [])`. -/
theorem errata_ceil_cut_infinite_loop_exists :
    ∃ trace : ℕ →
      Option ((∀ j : Fin 3, Fin (![1, 1, 2] j + 1) → ℝ) × (Fin 0 → ℝ)) ×
        List ((∀ j : Fin 3, Fin (![1, 1, 2] j + 1) → ℝ) × (Fin 0 → ℝ)),
      trace 0 = (none, []) ∧
      ∀ t : ℕ, IsLiteralCeilCutStep ceilLoopMINLP (trace t).1 (trace t).2
        (trace (t + 1)).1 (trace (t + 1)).2 := by
  rcases errata_ceil_cut_infinite_loop_two_ones with ⟨trace, h0, hstep⟩
  refine ⟨trace, h0, fun t ↦ ?_⟩
  rcases hstep t with ⟨ξ_bar, lam_bar, ζ_bar, y_bar, _, hmem, hmin, hlt, hcuts, hexFix⟩
  exact isLiteralCeilCutStep_iff.mpr
    ⟨ξ_bar, lam_bar, ζ_bar, y_bar, hmem, hmin, hlt, hcuts, Or.inr hexFix⟩

private lemma ceilLoop_step_preserves_invariant
    {inc inc' : Option ((∀ j : Fin 3, Fin (![1, 1, 2] j + 1) → ℝ) × (Fin 0 → ℝ))}
    {cuts cuts' : List ((∀ j : Fin 3, Fin (![1, 1, 2] j + 1) → ℝ) × (Fin 0 → ℝ))}
    (hcuts : ∀ c ∈ cuts, c = (loopCutVec, Fin.elim0))
    (hinc : (1 : EReal) ≤ ceilLoopMINLP.incumbentVal inc)
    (hstep : IsLiteralCeilCutStep ceilLoopMINLP inc cuts inc' cuts') :
    (∀ c ∈ cuts', c = (loopCutVec, Fin.elim0)) ∧
      (1 : EReal) ≤ ceilLoopMINLP.incumbentVal inc' := by
  rcases isLiteralCeilCutStep_iff.mp hstep with
    ⟨ξ_bar, lam_bar, ζ_bar, y_bar, hmem, hmin, _, hcuts', hbranch⟩
  rcases loopWitness_mem_and_isMinOn_excludedExtMilpSet hcuts with ⟨hmemW, _⟩
  have hle0 : ceilLoopMINLP.interpObj lam_bar y_bar ≤ 0 := by
    have hle := hmin hmemW
    change ceilLoopMINLP.interpObj lam_bar y_bar ≤
      ceilLoopMINLP.interpObj loopLamZero Fin.elim0 at hle
    rwa [ceilLoop_interpObj_loopLamZero] at hle
  have hext := ceilLoopMINLP.mem_extMilpFeasibleSet_iff.mp
    (ceilLoopMINLP.mem_excludedExtMilpSet_iff.mp hmem).1
  have hzero := le_antisymm hle0 (ceilLoop_milpObj_nonneg hext.milpFeasible)
  have hξEq : ξ_bar = loopXiOpt := xi_eq_loopXiOpt_of_interpObj_eq_zero hext hzero
  have hyEq : y_bar = Fin.elim0 := Subsingleton.elim y_bar Fin.elim0
  refine ⟨?_, ?_⟩
  · rw [hcuts', hξEq, ceilVec_loopXiOpt, hyEq]
    intro c hc; rcases List.mem_cons.mp hc with rfl | htail
    · rfl
    · exact hcuts c htail
  · rcases hbranch with ⟨_, rfl⟩ | ⟨ξ_tilde, y_tilde, hmemFix, _, rfl⟩
    · exact hinc
    · split_ifs
      · rw [ceilLoopMINLP.incumbentVal_some]
        exact EReal.coe_le_coe_iff.mpr
          (one_le_ceilLoop_minlpObj (ceilLoopMINLP.mem_fixedMinlpSet_iff.mp hmemFix).1)
      · exact hinc

/-- Solver-independent non-termination on `ceilLoopMINLP`: regardless of how tie-breaking chooses
`MILP` and fixed-`NLP` global minimizers, no finite sequence of `IsLiteralCeilCutStep` transitions
starting from `(none, [])` can reach `IsLiteralCeilCutTerminal`. -/
theorem errata_ceil_cut_never_terminates (T : ℕ)
    (trace : ℕ →
      Option ((∀ j : Fin 3, Fin (![1, 1, 2] j + 1) → ℝ) × (Fin 0 → ℝ)) ×
        List ((∀ j : Fin 3, Fin (![1, 1, 2] j + 1) → ℝ) × (Fin 0 → ℝ)))
    (h0 : trace 0 = (none, []))
    (hsteps : ∀ s < T, IsLiteralCeilCutStep ceilLoopMINLP (trace s).1 (trace s).2
      (trace (s + 1)).1 (trace (s + 1)).2) :
    ¬ IsLiteralCeilCutTerminal ceilLoopMINLP (trace T).1 (trace T).2 := by
  have hinv : ∀ s ≤ T, (∀ c ∈ (trace s).2, c = (loopCutVec, Fin.elim0)) ∧
      (1 : EReal) ≤ ceilLoopMINLP.incumbentVal (trace s).1 := by
    intro s hs; induction s with
    | zero => rw [h0]; simp
    | succ s ih =>
      exact ceilLoop_step_preserves_invariant (ih (Nat.le_of_succ_le hs)).1
        (ih (Nat.le_of_succ_le hs)).2 (hsteps s (Nat.lt_of_succ_le hs))
  rcases hinv T le_rfl with ⟨hcutsT, hincT⟩
  rcases loopWitness_mem_and_isMinOn_excludedExtMilpSet hcutsT with ⟨hmemW, _⟩
  intro hterm; rw [isLiteralCeilCutTerminal_iff] at hterm
  have hinfLe : erealInf (ceilLoopMINLP.excludedExtMilpSet (trace T).2)
      (fun q ↦ ceilLoopMINLP.interpObj q.2.1 q.2.2.2) ≤ (0 : EReal) := by
    have hle := erealInf_le (obj := fun q :
        (∀ j : Fin 3, Fin (![1, 1, 2] j + 1) → ℝ) × (MultiIdx ![1, 1, 2] → ℝ) ×
          (∀ j : Fin 3, Fin (![1, 1, 2] j + 1) → ℝ) × (Fin 0 → ℝ) ↦
        ceilLoopMINLP.interpObj q.2.1 q.2.2.2) hmemW
    dsimp only at hle; rwa [ceilLoop_interpObj_loopLamZero] at hle
  have h10 : (1 : ℝ) ≤ 0 := EReal.coe_le_coe_iff.mp (le_trans hincT (le_trans hterm hinfLe))
  norm_num at h10

end CeilLoopAnalysis

/-! ### 3. Strict-interior agreement and sharp two-dimensional termination -/

private lemma minlpFeasible_of_milpFeasible_prodWeights {n m p : ℕ} {dims : Fin n → ℕ}
    {P : MultilinearMINLP n dims m p} {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {y : Fin p → ℝ}
    (hmilp : P.MilpFeasible ξ (prodWeights ξ) y) : P.MinlpFeasible ξ y := by
  have hnonneg := hmilp.xi_nonneg
  rw [P.milpFeasible_iff] at hmilp; rw [P.minlpFeasible_iff]
  exact ⟨fun j ↦ ⟨hnonneg j, (hmilp.1 j).1, (hmilp.1 j).2⟩,
    hmilp.2.2.2.1, hmilp.2.2.2.2.1, hmilp.2.2.2.2.2⟩

namespace MultilinearMINLP

section PositiveCharacterization

variable {n m p : ℕ} {dims : Fin n → ℕ} {P : MultilinearMINLP n dims m p}

/-- Whenever every axis of `(ξ_bar, lam_bar, ζ_bar, y_bar) ∈ P.extMilpFeasibleSet` has at least
two nonzero barycentric weights (`2 ≤ {i | ξ_bar j i ≠ 0}.ncard`), `fun j ↦ ceilVec (ξ_bar j)`
equals `ζ_bar`, so the ceiling-parameterized no-good cut coincides with
`noGoodCutExpr ζ_bar y_bar` and strictly excludes `(ξ_bar, lam_bar, ζ_bar, y_bar)`. -/
theorem ceilVec_eq_selector_of_two_le_ncard_support
    {ξ_bar ζ_bar : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {lam_bar : MultiIdx dims → ℝ}
    {y_bar : Fin p → ℝ} (hext : (ξ_bar, lam_bar, ζ_bar, y_bar) ∈ P.extMilpFeasibleSet)
    (hsupp : ∀ j : Fin n, 2 ≤ {i : Fin (dims j + 1) | ξ_bar j i ≠ 0}.ncard)
    (cuts : List ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ))) :
    (fun j ↦ ceilVec (ξ_bar j)) = ζ_bar ∧
    (∀ (ζ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) (y : Fin p → ℝ),
      noGoodCutExpr (fun j ↦ ceilVec (ξ_bar j)) y_bar ζ y = noGoodCutExpr ζ_bar y_bar ζ y) ∧
    (ξ_bar, lam_bar, ζ_bar, y_bar) ∉
      P.excludedExtMilpSet ((fun j ↦ ceilVec (ξ_bar j), y_bar) :: cuts) := by
  have hFeas : P.ExtMilpFeasible ξ_bar lam_bar ζ_bar y_bar := P.mem_extMilpFeasibleSet_iff.mp hext
  have hMilp := hFeas.milpFeasible
  have hRaw := P.extMilpFeasible_iff.mp hFeas
  have hζ : IsSOS2Selector ζ_bar := hRaw.2.1
  have hEq : (fun j ↦ ceilVec (ξ_bar j)) = ζ_bar := by
    ext j i
    have hsub : {i' : Fin (dims j + 1) | ξ_bar j i' ≠ 0} ⊆
        {i' : Fin (dims j + 1) | ζ_bar j i' ≠ 0} :=
      fun i' hxi hζ0 ↦ hxi (le_antisymm (hζ0 ▸ hRaw.2.2.1 j i') (hMilp.xi_nonneg j i'))
    have hsuppEq := Set.eq_of_subset_of_ncard_le hsub
      (le_trans (hζ.isSOS2 j).ncard_support_le_two (hsupp j)) (Set.toFinite _)
    rw [ceilVec_eq_ite_of_mem_Icc (hMilp.isUnitIntervalVec_xi j i)]
    by_cases hxi : ξ_bar j i = 0
    · simp only [hxi, ↓reduceIte]
      by_contra hζne
      have hi_mem : i ∈ {i' : Fin (dims j + 1) | ζ_bar j i' ≠ 0} := Ne.symm hζne
      rw [← hsuppEq] at hi_mem; exact hi_mem hxi
    · simp only [hxi, ↓reduceIte]
      have hi_mem : i ∈ {i' : Fin (dims j + 1) | ξ_bar j i' ≠ 0} := hxi
      rw [hsuppEq] at hi_mem
      exact ((hζ.isBinaryVec j i).eq_one_of_ne_zero hi_mem).symm
  refine ⟨hEq, fun ζ y ↦ by rw [hEq], fun hmem ↦ ?_⟩
  have hcut := (P.mem_excludedExtMilpSet_iff.mp hmem).2
    (fun j ↦ ceilVec (ξ_bar j), y_bar) List.mem_cons_self
  dsimp only at hcut
  rw [hEq, noGoodCutExpr_self_eq_zero hζ.isBinaryVec hRaw.2.2.2.2.2.2.1] at hcut
  linarith

private lemma prodWeights_eq_of_single_axis_of_le_two (hn : n ≤ 2)
    {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {lam : MultiIdx dims → ℝ}
    (hsum : ∀ j : Fin n, ∑ i : Fin (dims j + 1), ξ j i = 1)
    (hlam0 : ∀ k : MultiIdx dims, 0 ≤ lam k) (hmarg : IsMarginalConstraints ξ lam)
    (j₀ : Fin n) (hcard : ¬ 2 ≤ {i : Fin (dims j₀ + 1) | ξ j₀ i ≠ 0}.ncard) :
    lam = prodWeights ξ := by
  classical
  have hex : ∃ i₀ : Fin (dims j₀ + 1), ξ j₀ i₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hs := hsum j₀; rw [Finset.sum_eq_zero fun i _ ↦ hall i] at hs; norm_num at hs
  rcases hex with ⟨i₀, hi₀⟩
  have hzero_other : ∀ i : Fin (dims j₀ + 1), i ≠ i₀ → ξ j₀ i = 0 := fun i hne ↦ by
    by_contra hni; apply hcard
    have hsub : ({i₀, i} : Set (Fin (dims j₀ + 1))) ⊆ {i' | ξ j₀ i' ≠ 0} := fun i' hi' ↦ by
      rcases Set.mem_insert_iff.mp hi' with rfl | hi''
      · exact hi₀
      · rw [Set.mem_singleton_iff.mp hi'']; exact hni
    exact Set.ncard_pair hne.symm ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
  have hxi_one : ξ j₀ i₀ = 1 := by
    have hs := hsum j₀; rwa [Fintype.sum_eq_single i₀ fun i hne ↦ hzero_other i hne] at hs
  ext k; by_cases hkj : k j₀ = i₀
  · have hpos_n : n = 1 ∨ n = 2 := by have := j₀.isLt; omega
    rcases hpos_n with rfl | rfl
    · have hj_eq : ∀ j : Fin 1, j = j₀ := fun j ↦ Subsingleton.elim j j₀
      have hlam_eq : lam k = ξ j₀ i₀ := by
        rw [(isMarginalConstraints_iff.mp hmarg) j₀ i₀]; symm; rw [Finset.sum_eq_single k]
        · intro k' hk'_mem hk'_ne; exfalso; apply hk'_ne; funext j
          rw [hj_eq j, (Finset.mem_filter.mp hk'_mem).2, hkj]
        · intro hk_not; simp [hkj] at hk_not
      rw [hlam_eq, hxi_one, prodWeights_apply]; symm
      exact Finset.prod_eq_one fun j _ ↦ by rw [hj_eq j, hkj, hxi_one]
    · let j₁ : Fin 2 := ⟨1 - (j₀ : ℕ), by have := j₀.isLt; omega⟩
      have hj₁_ne : j₁ ≠ j₀ := fun heq ↦ by
        have hv := congrArg Fin.val heq; dsimp [j₁] at hv; have := j₀.isLt; omega
      have hj_dichot : ∀ j : Fin 2, j = j₀ ∨ j = j₁ := fun j ↦ by
        have := j.isLt; have := j₀.isLt
        by_cases h : (j : ℕ) = (j₀ : ℕ)
        · left; exact Fin.ext h
        · right; apply Fin.ext; dsimp [j₁]; omega
      have hlam_eq : lam k = ξ j₁ (k j₁) := by
        rw [(isMarginalConstraints_iff.mp hmarg) j₁ (k j₁)]; symm; rw [Finset.sum_eq_single k]
        · intro k' hk'_mem hk'_ne
          have hk'j₀_ne : k' j₀ ≠ i₀ := fun hk'j₀ ↦ hk'_ne <| funext fun j ↦ by
            rcases hj_dichot j with rfl | rfl
            · exact hk'j₀.trans hkj.symm
            · exact (Finset.mem_filter.mp hk'_mem).2
          exact hmarg.eq_zero_of_xi_eq_zero hlam0 (hzero_other (k' j₀) hk'j₀_ne)
        · intro hk_not; simp at hk_not
      have huniv : (Finset.univ : Finset (Fin 2)) = {j₀, j₁} := by ext j; simp [hj_dichot j]
      rw [hlam_eq, prodWeights_apply, huniv, Finset.prod_pair hj₁_ne.symm, hkj, hxi_one, one_mul]
  · rw [hmarg.eq_zero_of_xi_eq_zero hlam0 (hzero_other (k j₀) hkj), prodWeights_apply]
    exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (hzero_other (k j₀) hkj)).symm

/-- **Low-dimensional exactness (`n ≤ 2`) under non-product weights**: whenever `n ≤ 2` and
`(ξ_bar, lam_bar, ζ_bar, y_bar) ∈ P.extMilpFeasibleSet` has `lam_bar ≠ prodWeights ξ_bar`, every
axis of `ξ_bar` automatically has at least two nonzero weights, so
`(fun j ↦ ceilVec (ξ_bar j)) = ζ_bar`. -/
theorem ceilVec_eq_selector_of_ne_prodWeights_of_le_two (hn : n ≤ 2)
    {ξ_bar ζ_bar : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {lam_bar : MultiIdx dims → ℝ}
    {y_bar : Fin p → ℝ} (hext : (ξ_bar, lam_bar, ζ_bar, y_bar) ∈ P.extMilpFeasibleSet)
    (hne : lam_bar ≠ prodWeights ξ_bar)
    (cuts : List ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ))) :
    (fun j ↦ ceilVec (ξ_bar j)) = ζ_bar ∧
    (∀ (ζ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) (y : Fin p → ℝ),
      noGoodCutExpr (fun j ↦ ceilVec (ξ_bar j)) y_bar ζ y = noGoodCutExpr ζ_bar y_bar ζ y) ∧
    (ξ_bar, lam_bar, ζ_bar, y_bar) ∉
      P.excludedExtMilpSet ((fun j ↦ ceilVec (ξ_bar j), y_bar) :: cuts) := by
  refine ceilVec_eq_selector_of_two_le_ncard_support hext (fun j₀ ↦ ?_) cuts
  by_contra hcard
  have hFeas : P.ExtMilpFeasible ξ_bar lam_bar ζ_bar y_bar := P.mem_extMilpFeasibleSet_iff.mp hext
  have hRaw := P.milpFeasible_iff.mp hFeas.milpFeasible
  exact hne (prodWeights_eq_of_single_axis_of_le_two hn (fun j ↦ (hRaw.1 j).1)
    (fun k ↦ (hRaw.2.1 k).1) hRaw.2.2.1 j₀ hcard)

/-- **Low-dimensional exactness (`n ≤ 2`) under strict relaxation gap**: whenever `n ≤ 2` and
`(ξ_bar, lam_bar, ζ_bar, y_bar) ∈ P.extMilpFeasibleSet` has
`(P.interpObj lam_bar y_bar : EReal) < P.erealMinlpOpt`, `(fun j ↦ ceilVec (ξ_bar j)) = ζ_bar`,
the ceiling cut coincides with `noGoodCutExpr ζ_bar y_bar`, and `(ξ_bar, lam_bar, ζ_bar, y_bar)`
is strictly excluded. -/
theorem ceilVec_eq_selector_of_lt_erealMinlpOpt_of_le_two (hn : n ≤ 2)
    {ξ_bar ζ_bar : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {lam_bar : MultiIdx dims → ℝ}
    {y_bar : Fin p → ℝ} (hext : (ξ_bar, lam_bar, ζ_bar, y_bar) ∈ P.extMilpFeasibleSet)
    (hlt : (P.interpObj lam_bar y_bar : EReal) < P.erealMinlpOpt)
    (cuts : List ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ))) :
    (fun j ↦ ceilVec (ξ_bar j)) = ζ_bar ∧
    (∀ (ζ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) (y : Fin p → ℝ),
      noGoodCutExpr (fun j ↦ ceilVec (ξ_bar j)) y_bar ζ y = noGoodCutExpr ζ_bar y_bar ζ y) ∧
    (ξ_bar, lam_bar, ζ_bar, y_bar) ∉
      P.excludedExtMilpSet ((fun j ↦ ceilVec (ξ_bar j), y_bar) :: cuts) := by
  refine ceilVec_eq_selector_of_ne_prodWeights_of_le_two hn hext (fun hEq ↦ ?_) cuts
  have hFeas : P.ExtMilpFeasible ξ_bar lam_bar ζ_bar y_bar := P.mem_extMilpFeasibleSet_iff.mp hext
  have hMilp : P.MilpFeasible ξ_bar lam_bar y_bar := hFeas.milpFeasible
  rw [hEq] at hMilp hlt
  have hMinlp : (ξ_bar, y_bar) ∈ P.minlpFeasibleSet :=
    P.mem_minlpFeasibleSet_iff.mpr (minlpFeasible_of_milpFeasible_prodWeights hMilp)
  rw [P.erealMinlpOpt_def] at hlt
  exact lt_irrefl _ (lt_of_lt_of_le hlt (erealInf_le
    (obj := fun q ↦ P.interpObj (prodWeights q.1) q.2) hMinlp))

end PositiveCharacterization

end MultilinearMINLP

/-- **Sharpness of dimension `n = 3` for ceiling-cut cycling**: for `n ≤ 2`, no `MultilinearMINLP`
problem admits an infinite sequence of `IsLiteralCeilCutStep` transitions. -/
theorem not_exists_infinite_isLiteralCeilCutStep_of_le_two {n m p : ℕ} (hn : n ≤ 2)
    {dims : Fin n → ℕ} (P : MultilinearMINLP n dims m p) :
    ¬ ∃ trace : ℕ →
      Option ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ)) ×
        List ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ)),
      ∀ t : ℕ, IsLiteralCeilCutStep P (trace t).1 (trace t).2
        (trace (t + 1)).1 (trace (t + 1)).2 := by
  rintro ⟨trace, hstep⟩
  choose ξ_b lam_b ζ_b y_b hmem hmin hlt hcuts hbranch using
    fun t ↦ isLiteralCeilCutStep_iff.mp (hstep t)
  have hne_pw : ∀ t : ℕ, lam_b t ≠ prodWeights (ξ_b t) := fun t hEq ↦ by
    have hExt : P.ExtMilpFeasible (ξ_b t) (lam_b t) (ζ_b t) (y_b t) :=
      P.mem_extMilpFeasibleSet_iff.mp (P.mem_excludedExtMilpSet_iff.mp (hmem t)).1
    have hMilp : P.MilpFeasible (ξ_b t) (lam_b t) (y_b t) := hExt.milpFeasible
    rw [hEq] at hMilp
    have hFixSelf := P.mem_fixedMinlpSet_ceilVec
      (P.mem_minlpFeasibleSet_iff.mpr (minlpFeasible_of_milpFeasible_prodWeights hMilp))
    rcases hbranch t with ⟨hempty, _⟩ | ⟨ξ_tilde, y_tilde, _, hminFix, hinc'⟩
    · rw [hempty] at hFixSelf; exact hFixSelf
    · have hle_tilde :
          P.interpObj (prodWeights ξ_tilde) y_tilde ≤ P.interpObj (lam_b t) (y_b t) :=
        hEq ▸ hminFix hFixSelf
      have hlt_tilde := lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hle_tilde) (hlt t)
      have hinc_next : P.incumbentVal (trace (t + 1)).1 =
          (P.interpObj (prodWeights ξ_tilde) y_tilde : EReal) := by
        rw [hinc', ite_eq_left_iff.mpr fun h ↦ absurd hlt_tilde h, P.incumbentVal_some]
      have hm := P.mem_excludedExtMilpSet_iff.mp (hmem (t + 1)); rw [hcuts t] at hm
      have hmin_le : P.interpObj (lam_b t) (y_b t) ≤ P.interpObj (lam_b (t + 1)) (y_b (t + 1)) :=
        hmin t (P.mem_excludedExtMilpSet_iff.mpr
          ⟨hm.1, fun c hc ↦ hm.2 c (List.mem_cons_of_mem _ hc)⟩)
      have hlt_next := hlt (t + 1); rw [hinc_next] at hlt_next
      linarith [EReal.coe_lt_coe_iff.mp hlt_next]
  have hceilEq : ∀ t : ℕ, (fun j ↦ ceilVec (ξ_b t j)) = ζ_b t := fun t ↦
    (P.ceilVec_eq_selector_of_ne_prodWeights_of_le_two hn
      (P.mem_excludedExtMilpSet_iff.mp (hmem t)).1 (hne_pw t) (trace t).2).1
  have hcut_mem : ∀ s t : ℕ, s < t → (ζ_b s, y_b s) ∈ (trace t).2 := fun s t hst ↦ by
    induction hst with
    | refl => rw [hcuts s, hceilEq s]; exact List.mem_cons_self
    | @step m _ ih => rw [hcuts m]; exact List.mem_cons_of_mem _ ih
  let S : Set ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ)) :=
    {q | IsSOS2Selector q.1 ∧ IsBinaryVec q.2}
  have hmap : ∀ t : ℕ, (ζ_b t, y_b t) ∈ S := fun t ↦ by
    have hRaw := P.extMilpFeasible_iff.mp
      (P.mem_extMilpFeasibleSet_iff.mp (P.mem_excludedExtMilpSet_iff.mp (hmem t)).1)
    exact ⟨hRaw.2.1, hRaw.2.2.2.2.2.2.1⟩
  have hinj : Function.Injective (fun t : ℕ ↦ (ζ_b t, y_b t)) := fun s t hst ↦ by
    rcases lt_trichotomy s t with hlt_st | rfl | hgt_st
    · exact absurd hst.symm <| ne_of_one_le_noGoodCutExpr (hmap s).1.isBinaryVec (hmap s).2
        ((P.mem_excludedExtMilpSet_iff.mp (hmem t)).2 _ (hcut_mem s t hlt_st))
    · rfl
    · exact absurd hst <| ne_of_one_le_noGoodCutExpr (hmap t).1.isBinaryVec (hmap t).2
        ((P.mem_excludedExtMilpSet_iff.mp (hmem s)).2 _ (hcut_mem t s hgt_st))
  exact Set.infinite_range_of_injective hinj
    ((finite_sos2Selector_prod_binary dims p).subset (Set.range_subset_iff.mpr hmap))

private lemma literal_incumbent_invariant_update {n m p : ℕ} {dims : Fin n → ℕ}
    {P : MultilinearMINLP n dims m p} {st st' : RfeState n dims p}
    {ζ₀ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {y₀ : Fin p → ℝ}
    (hcuts : st'.cuts = (ζ₀, y₀) :: st.cuts)
    (hinc_old : match st.incumbent with
      | none => ∀ c ∈ st.cuts, P.fixedMinlpSet c.1 c.2 = ∅
      | some q_star => q_star ∈ P.minlpFeasibleSet ∧
          ∀ c ∈ st.cuts, ∀ q ∈ P.fixedMinlpSet c.1 c.2,
            P.interpObj (prodWeights q_star.1) q_star.2 ≤ P.interpObj (prodWeights q.1) q.2)
    (hfix : (P.fixedMinlpSet ζ₀ y₀ = ∅ ∧ st'.incumbent = st.incumbent) ∨
      ∃ ξ_tilde y_tilde, (ξ_tilde, y_tilde) ∈ P.fixedMinlpSet ζ₀ y₀ ∧
        IsMinOn (fun q ↦ P.interpObj (prodWeights q.1) q.2) (P.fixedMinlpSet ζ₀ y₀)
          (ξ_tilde, y_tilde) ∧
        st'.incumbent = if (P.interpObj (prodWeights ξ_tilde) y_tilde : EReal) <
            P.incumbentVal st.incumbent then some (ξ_tilde, y_tilde) else st.incumbent) :
    match st'.incumbent with
    | none => ∀ c ∈ st'.cuts, P.fixedMinlpSet c.1 c.2 = ∅
    | some q_star => q_star ∈ P.minlpFeasibleSet ∧
        ∀ c ∈ st'.cuts, ∀ q ∈ P.fixedMinlpSet c.1 c.2,
          P.interpObj (prodWeights q_star.1) q_star.2 ≤ P.interpObj (prodWeights q.1) q.2 := by
  rcases hfix with ⟨hempty, hinc_eq⟩ | ⟨ξ_tilde, y_tilde, hmem_tilde, hmin_tilde, hinc_eq⟩
  · rw [hinc_eq, hcuts]
    cases hinc : st.incumbent with
    | none =>
      rw [hinc] at hinc_old; intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hempty
      · exact hinc_old c hc
    | some q_star =>
      rw [hinc] at hinc_old
      refine ⟨hinc_old.1, fun c hc q hq ↦ ?_⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · rw [hempty] at hq; exact False.elim hq
      · exact hinc_old.2 c hc q hq
  · have hfeas_tilde : (ξ_tilde, y_tilde) ∈ P.minlpFeasibleSet :=
      P.fixedMinlpSet_subset ζ₀ y₀ hmem_tilde
    rw [hinc_eq, hcuts]
    split_ifs with hlt
    · refine ⟨hfeas_tilde, fun c hc q hq ↦ ?_⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hmin_tilde hq
      · cases hinc : st.incumbent with
        | none =>
          rw [hinc] at hinc_old; rw [hinc_old c hc] at hq; exact False.elim hq
        | some q_star =>
          rw [hinc, P.incumbentVal_some, EReal.coe_lt_coe_iff] at hlt
          rw [hinc] at hinc_old
          exact le_trans (le_of_lt hlt) (hinc_old.2 c hc q hq)
    · cases hinc : st.incumbent with
      | none =>
        rw [hinc, P.incumbentVal_none] at hlt
        exact False.elim (hlt (EReal.coe_lt_top _))
      | some q_star =>
        rw [hinc, P.incumbentVal_some, not_lt, EReal.coe_le_coe_iff] at hlt
        rw [hinc] at hinc_old
        refine ⟨hinc_old.1, fun c hc q hq ↦ ?_⟩
        rcases List.mem_cons.mp hc with rfl | hc
        · exact le_trans hlt (hmin_tilde hq)
        · exact hinc_old.2 c hc q hq

/-- For `n ≤ 2`, every literal ceiling-cut step (`IsLiteralCeilCutStep`) preserves `IsRfeInvariant`
and strictly increments `cuts.length` by `1`. -/
theorem IsLiteralCeilCutStep.preserve_invariant_of_le_two {n m p : ℕ} (hn : n ≤ 2)
    {dims : Fin n → ℕ} {P : MultilinearMINLP n dims m p} {st st' : RfeState n dims p}
    (hinv : IsRfeInvariant P st)
    (hstep : IsLiteralCeilCutStep P st.incumbent st.cuts st'.incumbent st'.cuts) :
    IsRfeInvariant P st' ∧ st'.cuts.length = st.cuts.length + 1 := by
  rcases isRfeInvariant_iff.mp hinv with ⟨hcuts_sel, hnodup, hinc_inv⟩
  rcases isLiteralCeilCutStep_iff.mp hstep with
    ⟨ξ_bar, lam_bar, ζ_bar, y_bar, hmem_ext, _, hlt_bar, hcuts_eq, hfix⟩
  rcases P.mem_excludedExtMilpSet_iff.mp hmem_ext with ⟨hext_mem, hcut_ge⟩
  have hext : P.ExtMilpFeasible ξ_bar lam_bar ζ_bar y_bar :=
    P.mem_extMilpFeasibleSet_iff.mp hext_mem
  have hmilp := hext.milpFeasible
  have hζ_ceil : IsSOS2Selector (fun j ↦ ceilVec (ξ_bar j)) :=
    isSOS2Selector_ceilVec hmilp.isUnitIntervalVec_xi
      fun j ↦ ((P.milpFeasible_iff.mp hmilp).1 j).2
  have hy_bar : IsBinaryVec y_bar := (P.extMilpFeasible_iff.mp hext).2.2.2.2.2.2.1
  have hnot_mem : (fun j ↦ ceilVec (ξ_bar j), y_bar) ∉ st.cuts := fun hmem_in ↦ by
    by_cases hEq : lam_bar = prodWeights ξ_bar
    · have hmilp' := hmilp
      rw [hEq] at hmilp'
      have hminlp : (ξ_bar, y_bar) ∈ P.minlpFeasibleSet :=
        P.mem_minlpFeasibleSet_iff.mpr (minlpFeasible_of_milpFeasible_prodWeights hmilp')
      have hfixSelf := P.mem_fixedMinlpSet_ceilVec hminlp
      cases hinc : st.incumbent with
      | none =>
        rw [hinc] at hinc_inv
        rw [hinc_inv _ hmem_in] at hfixSelf
        exact hfixSelf
      | some q_star =>
        rw [hinc] at hinc_inv
        have hle := hinc_inv.2 _ hmem_in (ξ_bar, y_bar) hfixSelf
        rw [hinc, P.incumbentVal_some, EReal.coe_lt_coe_iff, hEq] at hlt_bar
        linarith
    · have hceilEq := (P.ceilVec_eq_selector_of_ne_prodWeights_of_le_two hn hext_mem hEq st.cuts).1
      have hζ_bar : IsSOS2Selector ζ_bar := (P.extMilpFeasible_iff.mp hext).2.1
      rw [hceilEq] at hmem_in
      exact ne_of_one_le_noGoodCutExpr (fun j ↦ hζ_bar.isBinaryVec j) hy_bar
        (hcut_ge (ζ_bar, y_bar) hmem_in) rfl
  refine ⟨isRfeInvariant_iff.mpr ⟨fun c hc ↦ ?_, ?_,
    literal_incumbent_invariant_update hcuts_eq hinc_inv hfix⟩, by simp [hcuts_eq]⟩
  · rw [hcuts_eq] at hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨hζ_ceil, hy_bar⟩
    · exact hcuts_sel c hc
  · rw [hcuts_eq, List.nodup_cons]; exact ⟨hnot_mem, hnodup⟩

/-- For `n ≤ 2`, every chain of `K` literal ceiling-cut steps from an `IsRfeInvariant` state
satisfies `K ≤ maxRfeIters dims p`. -/
theorem literalCeilCutTrace_steps_le_maxRfeIters_of_le_two {n m p : ℕ} (hn : n ≤ 2)
    {dims : Fin n → ℕ} {P : MultilinearMINLP n dims m p} {trace : ℕ → RfeState n dims p}
    {K : ℕ} (h0 : IsRfeInvariant P (trace 0))
    (hsteps : ∀ k < K, IsLiteralCeilCutStep P (trace k).incumbent (trace k).cuts
      (trace (k + 1)).incumbent (trace (k + 1)).cuts) :
    K ≤ maxRfeIters dims p := by
  have hchain : ∀ k ≤ K, IsRfeInvariant P (trace k) ∧
      (trace k).cuts.length = (trace 0).cuts.length + k := fun k hk ↦ by
    induction k with
    | zero => exact ⟨h0, by simp⟩
    | succ k ih =>
      rcases ih (Nat.le_of_succ_le hk) with ⟨hinv_k, hlen_k⟩
      rcases IsLiteralCeilCutStep.preserve_invariant_of_le_two hn hinv_k
          (hsteps k (Nat.lt_of_succ_le hk)) with ⟨hinv_s, hlen_s⟩
      exact ⟨hinv_s, by omega⟩
  rcases hchain K le_rfl with ⟨hinv_K, hlen_K⟩
  have hle := hinv_K.cuts_length_le_maxRfeIters
  omega

/-- Under `IsClosed P.X`, every non-terminal state admits a concrete next state satisfying the
literal ceiling-cut step `IsLiteralCeilCutStep`. -/
theorem exists_literalCeilCutStep_of_not_isLiteralCeilCutTerminal {n m p : ℕ}
    {dims : Fin n → ℕ} (P : MultilinearMINLP n dims m p) (hX : IsClosed P.X)
    {st : RfeState n dims p} (hnot : ¬ IsLiteralCeilCutTerminal P st.incumbent st.cuts) :
    ∃ st' : RfeState n dims p,
      IsLiteralCeilCutStep P st.incumbent st.cuts st'.incumbent st'.cuts := by
  rw [isLiteralCeilCutTerminal_iff, not_le] at hnot
  have hne_ext : (P.excludedExtMilpSet st.cuts).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun hempty ↦
      ne_top_of_lt hnot (erealInf_eq_top_iff.mpr hempty)
  rcases P.exists_isMinOn_excludedExtMilpSet hX hne_ext with
    ⟨⟨ξ_bar, lam_bar, ζ_bar, y_bar⟩, hmem_bar, hmin_bar⟩
  have hlt_bar : (P.interpObj lam_bar y_bar : EReal) < P.incumbentVal st.incumbent :=
    (erealInf_eq_coe_of_isMinOn hmem_bar hmin_bar) ▸ hnot
  let ζ_ceil := fun j ↦ ceilVec (ξ_bar j)
  by_cases hne_fix : (P.fixedMinlpSet ζ_ceil y_bar).Nonempty
  · rcases P.exists_isMinOn_fixedMinlpSet hX hne_fix with ⟨⟨ξ_tilde, y_tilde⟩, hmem_t, hmin_t⟩
    let inc' :=
      if (P.interpObj (prodWeights ξ_tilde) y_tilde : EReal) < P.incumbentVal st.incumbent then
        some (ξ_tilde, y_tilde) else st.incumbent
    exact ⟨⟨inc', (ζ_ceil, y_bar) :: st.cuts⟩, ξ_bar, lam_bar, ζ_bar, y_bar, hmem_bar,
      hmin_bar, hlt_bar, rfl, Or.inr ⟨ξ_tilde, y_tilde, hmem_t, hmin_t, rfl⟩⟩
  · exact ⟨⟨st.incumbent, (ζ_ceil, y_bar) :: st.cuts⟩, ξ_bar, lam_bar, ζ_bar, y_bar, hmem_bar,
      hmin_bar, hlt_bar, rfl, Or.inl ⟨Set.not_nonempty_iff_eq_empty.mp hne_fix, rfl⟩⟩

/-- Single-step literal Algorithm 1 transition function under `IsClosed P.X`. -/
noncomputable def literalCeilCutStep {n m p : ℕ} {dims : Fin n → ℕ}
    (P : MultilinearMINLP n dims m p) (hX : IsClosed P.X) (st : RfeState n dims p) :
    Option (RfeState n dims p) :=
  @dite _ (IsLiteralCeilCutTerminal P st.incumbent st.cuts) (Classical.propDecidable _)
    (fun _ ↦ none)
    (fun h ↦ some (Classical.choose
      (exists_literalCeilCutStep_of_not_isLiteralCeilCutTerminal P hX h)))

/-- Bounded-fuel runner for literal Algorithm 1 under `IsClosed P.X`. -/
noncomputable def literalCeilCutRunAux {n m p : ℕ} {dims : Fin n → ℕ}
    (P : MultilinearMINLP n dims m p) (hX : IsClosed P.X) :
    ℕ → RfeState n dims p → RfeState n dims p
  | 0, st => st
  | fuel + 1, st =>
      match literalCeilCutStep P hX st with
      | none => st
      | some st' => literalCeilCutRunAux P hX fuel st'

/-- Final state of literal Algorithm 1 within `maxRfeIters dims p` steps. -/
noncomputable def literalCeilCutFinalState {n m p : ℕ} {dims : Fin n → ℕ}
    (P : MultilinearMINLP n dims m p) (hX : IsClosed P.X) : RfeState n dims p :=
  literalCeilCutRunAux P hX (maxRfeIters dims p) RfeState.init

/-- Outcome returned by literal Algorithm 1 under `IsClosed P.X`. -/
noncomputable def literalCeilCutResult {n m p : ℕ} {dims : Fin n → ℕ}
    (P : MultilinearMINLP n dims m p) (hX : IsClosed P.X) : RfeOutcome n dims p :=
  (literalCeilCutFinalState P hX).toOutcome

private lemma literalCeilCutStep_eq_none_iff {n m p : ℕ} {dims : Fin n → ℕ}
    (P : MultilinearMINLP n dims m p) (hX : IsClosed P.X) {st : RfeState n dims p} :
    literalCeilCutStep P hX st = none ↔ IsLiteralCeilCutTerminal P st.incumbent st.cuts := by
  rw [literalCeilCutStep]; split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨False.elim, fun ht ↦ False.elim (h ht)⟩

private lemma isLiteralCeilCutStep_of_literalCeilCutStep_eq_some {n m p : ℕ} {dims : Fin n → ℕ}
    {P : MultilinearMINLP n dims m p} {hX : IsClosed P.X} {st st' : RfeState n dims p}
    (hstep : literalCeilCutStep P hX st = some st') :
    IsLiteralCeilCutStep P st.incumbent st.cuts st'.incumbent st'.cuts := by
  rw [literalCeilCutStep] at hstep; split_ifs at hstep with h
  injection hstep with hchoose; rw [← hchoose]
  exact Classical.choose_spec (exists_literalCeilCutStep_of_not_isLiteralCeilCutTerminal P hX h)

private lemma isRfeInvariant_literalCeilCutRunAux {n m p : ℕ} (hn : n ≤ 2) {dims : Fin n → ℕ}
    (P : MultilinearMINLP n dims m p) (hX : IsClosed P.X) :
    ∀ (fuel : ℕ) {st : RfeState n dims p},
      IsRfeInvariant P st → IsRfeInvariant P (literalCeilCutRunAux P hX fuel st)
  | 0, _, hinv => hinv
  | fuel + 1, st, hinv => by
      rw [literalCeilCutRunAux]
      cases hstep : literalCeilCutStep P hX st with
      | none => exact hinv
      | some st' =>
          exact isRfeInvariant_literalCeilCutRunAux hn P hX fuel
            (IsLiteralCeilCutStep.preserve_invariant_of_le_two hn hinv
              (isLiteralCeilCutStep_of_literalCeilCutStep_eq_some hstep)).1

private lemma isLiteralCeilCutTerminal_literalCeilCutRunAux {n m p : ℕ} (hn : n ≤ 2)
    {dims : Fin n → ℕ} (P : MultilinearMINLP n dims m p) (hX : IsClosed P.X) :
    ∀ (fuel : ℕ) {st : RfeState n dims p},
      IsRfeInvariant P st → maxRfeIters dims p ≤ st.cuts.length + fuel →
      IsLiteralCeilCutTerminal P (literalCeilCutRunAux P hX fuel st).incumbent
        (literalCeilCutRunAux P hX fuel st).cuts
  | 0, st, hinv, hfuel => by
      rw [literalCeilCutRunAux]; by_contra hnot
      rcases exists_literalCeilCutStep_of_not_isLiteralCeilCutTerminal P hX hnot with
        ⟨st', hstep⟩
      rcases IsLiteralCeilCutStep.preserve_invariant_of_le_two hn hinv hstep with
        ⟨hinv', hlen'⟩
      have hmax := hinv'.cuts_length_le_maxRfeIters; omega
  | fuel + 1, st, hinv, hfuel => by
      rw [literalCeilCutRunAux]
      cases hstep : literalCeilCutStep P hX st with
      | none => exact (literalCeilCutStep_eq_none_iff P hX).mp hstep
      | some st' =>
          rcases IsLiteralCeilCutStep.preserve_invariant_of_le_two hn hinv
              (isLiteralCeilCutStep_of_literalCeilCutStep_eq_some hstep) with ⟨hinv', _⟩
          exact isLiteralCeilCutTerminal_literalCeilCutRunAux hn P hX fuel hinv' (by omega)

/-- **Full Theorem 1 for literal Algorithm 1 in dimension `n ≤ 2`**: under `n ≤ 2` and
`IsClosed P.X`, `literalCeilCutResult P hX` terminates in at most `maxRfeIters dims p` steps,
never returns `.unbounded`, returns `.infeasible` iff `P.minlpFeasibleSet = ∅`, and whenever it
returns `.optimal ξ y`, `(ξ, y)` globally minimizes `P` attaining `P.erealMinlpOpt`. -/
theorem literalCeilCutResult_terminates_and_optimal_of_le_two {n m p : ℕ} (hn : n ≤ 2)
    {dims : Fin n → ℕ} (P : MultilinearMINLP n dims m p) (hX : IsClosed P.X) :
    (literalCeilCutResult P hX = .infeasible ↔ P.minlpFeasibleSet = ∅) ∧
      literalCeilCutResult P hX ≠ .unbounded ∧
      (∀ ξ y, literalCeilCutResult P hX = .optimal ξ y → P.MinlpFeasible ξ y ∧
        IsMinOn (fun q ↦ P.interpObj (prodWeights q.1) q.2) P.minlpFeasibleSet (ξ, y) ∧
        (P.interpObj (prodWeights ξ) y : EReal) = P.erealMinlpOpt) := by
  have hinv : IsRfeInvariant P (literalCeilCutFinalState P hX) :=
    isRfeInvariant_literalCeilCutRunAux hn P hX (maxRfeIters dims p) (isRfeInvariant_init P)
  have hterm : IsRfeTerminal P (literalCeilCutFinalState P hX) :=
    isRfeTerminal_iff.mpr (isLiteralCeilCutTerminal_iff.mp
      (isLiteralCeilCutTerminal_literalCeilCutRunAux hn P hX (maxRfeIters dims p)
        (isRfeInvariant_init P) (by simp)))
  rw [literalCeilCutResult]
  exact ⟨(rfeTerminal_infeasible_iff hinv hterm).1,
    (literalCeilCutFinalState P hX).toOutcome_ne_unbounded,
    fun _ _ hopt ↦ rfeTerminal_optimal_isMinOn hinv hterm hopt⟩

/-- **Tri-state Theorem 1 classification for literal Algorithm 1 when `n ≤ 2`**. -/
theorem literalCeilCutResult_trichotomy_of_le_two {n m p : ℕ} (hn : n ≤ 2)
    {dims : Fin n → ℕ} (P : MultilinearMINLP n dims m p) (hX : IsClosed P.X) :
    (literalCeilCutResult P hX = .infeasible ∧ P.minlpFeasibleSet = ∅) ∨
      (literalCeilCutResult P hX = .unbounded ∧ P.erealMinlpOpt = ⊥) ∨
      ∃ ξ y, literalCeilCutResult P hX = .optimal ξ y ∧ P.MinlpFeasible ξ y ∧
        IsMinOn (fun q ↦ P.interpObj (prodWeights q.1) q.2) P.minlpFeasibleSet (ξ, y) := by
  rcases literalCeilCutResult_terminates_and_optimal_of_le_two hn P hX with
    ⟨hinf, hne_unb, hopt⟩
  cases hout : literalCeilCutResult P hX with
  | infeasible => exact Or.inl ⟨rfl, hinf.mp hout⟩
  | unbounded => exact False.elim (hne_unb hout)
  | optimal ξ y =>
      rcases hopt ξ y hout with ⟨hfeas, hmin, _⟩
      exact Or.inr (Or.inr ⟨ξ, y, rfl, hfeas, hmin⟩)

attribute [nolint defsWithUnderscore]
  unitIntervalAxis sameCeilDiffBinaryMINLP IsLiteralCeilCutStep IsLiteralCeilCutTerminal
  twoCellAxis ceilLoopGrid ceilLoopMINLP literalCeilCutStep literalCeilCutRunAux
  literalCeilCutFinalState literalCeilCutResult

end Papers.arxiv_2502_21249
