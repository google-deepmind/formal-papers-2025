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

public import Papers.arxiv_2502_21249.Defs

import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order.Basic

/-!
# Extended-Space Equivalence, `MILP` Relaxation, and Convex Envelopes (`arXiv:2502.21249v2`)

Mathematical equivalence between the baseline multilinear interpolation problem and its
extended-space `MINLP` formulation, soundness and polyhedral tightness of the marginal `MILP`
relaxation, McCormick envelope specialization, and exact analysis of the two-dimensional lookup
table surfaces and triangulations:

1. **Baseline vs. extended `MINLP` equivalence**: coordinate-to-weight map `weightsOfCoord`,
   mutual inverse identities with `coordOfWeights`, feasibility bijection `origBoxEquivMinlp`,
   optimal-value equality `erealOrigBoxOpt_eq_erealMinlpOpt`, domain inclusion corollary when
   $X \subseteq \mathrm{conv}(\mathcal{B})$, and recursive, one-dimensional, and trilinear
   objective expansions.
2. **Marginal `MILP` relaxation and $2^n$ support sparsity**: `MinlpFeasible.milpFeasible`,
   projection inclusion `minlpFeasibleSet_subset_proj_milpFeasibleSet`, optimal-value lower bound
   `erealMilpOpt_le_erealMinlpOpt`, and `MilpFeasible.ncard_support_lam_le_two_pow`.
3. **Cell convex-hull tightness and piecewise McCormick envelopes**: `multilinearCellGraph`,
   `marginalCellRelaxation`, `convexHull_multilinearCellGraph_eq_marginalCellRelaxation`,
   problem-level fixed-subproblem convexity and convex-hull characterization, and exactness and
   McCormick equivalence on off-diagonal bilinear forms.
4. **Two-dimensional lookup table surfaces, triangulations, and strict relaxation gap**:
   `fig1Grid`, `fig1Table`, `multilinearInterp_fig1`, piecewise-linear triangulation envelope
   characterization `fig1_marginalRelaxation_iff`, and concrete `MultilinearMINLP` witness
   `fig1GapMINLP` exhibiting a strict relaxation gap under standard Lean axioms.

## Main declarations

- **Baseline / `MINLP` equivalence**: `Papers.arxiv_2502_21249.MultilinearMINLP.weightsOfCoord`,
  `Papers.arxiv_2502_21249.MultilinearMINLP.coordOfWeights_weightsOfCoord`,
  `Papers.arxiv_2502_21249.MultilinearMINLP.MinlpFeasible.weightsOfCoord_coordOfWeights`,
  `Papers.arxiv_2502_21249.MultilinearMINLP.OrigFeasible.minlpFeasible_weightsOfCoord`,
  `Papers.arxiv_2502_21249.MultilinearMINLP.MinlpFeasible.origFeasible_coordOfWeights`,
  `Papers.arxiv_2502_21249.MultilinearMINLP.origBoxEquivMinlp`,
  `Papers.arxiv_2502_21249.MultilinearMINLP.erealOrigBoxOpt_eq_erealMinlpOpt`.
- **Relaxation & sparsity**:
  `Papers.arxiv_2502_21249.MultilinearMINLP.MinlpFeasible.milpFeasible`,
  `Papers.arxiv_2502_21249.MultilinearMINLP.minlpFeasibleSet_subset_proj_milpFeasibleSet`,
  `Papers.arxiv_2502_21249.MultilinearMINLP.erealMilpOpt_le_erealMinlpOpt`,
  `Papers.arxiv_2502_21249.MultilinearMINLP.MilpFeasible.ncard_support_lam_le_two_pow`.
- **Convex-hull tightness & McCormick envelopes**:
  `Papers.arxiv_2502_21249.multilinearCellGraph`,
  `Papers.arxiv_2502_21249.marginalCellRelaxation`,
  `Papers.arxiv_2502_21249.convexHull_multilinearCellGraph_eq_marginalCellRelaxation`,
  `Papers.arxiv_2502_21249.MultilinearMINLP.convex_fixedMilpSet`,
  `Papers.arxiv_2502_21249.MultilinearMINLP.convexHull_fixedMinlpSet_eq_fixedMilpSet`,
  `Papers.arxiv_2502_21249.multilinearInterp_offDiagBilinear`,
  `Papers.arxiv_2502_21249.marginalRelaxation_bilinear_iff_isMcCormickOn`.
- **Lookup table surfaces & strict gap witness**: `Papers.arxiv_2502_21249.fig1Grid`,
  `Papers.arxiv_2502_21249.fig1Table`, `Papers.arxiv_2502_21249.multilinearInterp_fig1`,
  `Papers.arxiv_2502_21249.fig1_marginalRelaxation_iff`,
  `Papers.arxiv_2502_21249.fig1GapMINLP`,
  `Papers.arxiv_2502_21249.fig1GapMINLP_strict_relaxation_gap`,
  `Papers.arxiv_2502_21249.convexHull_multilinearCellGraph_ne_marginalCellRelaxation_zero`,
  `Papers.arxiv_2502_21249.fig1GapMINLP_convexHull_fixedMinlpSet_ne_fixedMilpSet`,
  `Papers.arxiv_2502_21249.oneConstrGapMINLP`,
  `Papers.arxiv_2502_21249.oneConstrGapMINLP_convexHull_fixedMinlpSet_ne_fixedMilpSet`,
  `Papers.arxiv_2502_21249.multilinearInterp_diagSq_ne`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.21249v2`):
- Section 2: baseline problem Eq. (1), 1D linear interpolation, trilinear recursive and product
  formulas Eq. (7) and Eq. (8), SOS2 formulation Eqs. (12)–(14), and extended `MINLP`
  ($\mathcal{P}$).
- Section 3.1: marginal constraints Eq. (15), `MILP` relaxation ($\overline{\mathcal{P}}$), $2^n$
  support bound, Proposition 1, cell convex-hull tightness, and off-diagonal bilinear McCormick
  envelope equivalence.
- Figures 1 and 2: $2 \times 2$ bilinear surface
  $8 - \frac{9}{2}x_0 - \frac{9}{2}x_1 + 3 x_0 x_1$ and its main-diagonal and anti-diagonal
  piecewise-linear triangulation facets.

## Formalization Notes

1. `main.tex:659` states informally that fixing discrete variables yields the convex hull of the
   `MINLP` problem; this holds for `m = 0` and `0 < n` (`convexHull_fixedMinlpSet_eq_fixedMilpSet`),
   whereas for `m ≥ 1` (`oneConstrGapMINLP`, `fig1GapMINLP`) the convex hull can be strictly
   smaller than `fixedMilpSet`, and for `n = 0` marginal constraints are vacuous.
2. `main.tex:863` writes $f_m(\bm{x}) = \sum_{(i, j)} a_{ij} x_i x_j$; multilinear interpolation is
   exact for off-diagonal terms $i \ne j$ (`multilinearInterp_offDiagBilinear`), whereas diagonal
   quadratic terms $x_i^2$ are interpolated linearly between adjacent breakpoints
   (`multilinearInterp_diagSq_ne`).
-/

public section

namespace Papers.arxiv_2502_21249

open Optimization Optimization.MultilinearInterp

/-! ### 1. Baseline problem Eq. (1) vs. extended `MINLP` ($\mathcal{P}$) -/

namespace MultilinearMINLP

section BaselineEquivalence

variable {n m p : ℕ} {dims : Fin n → ℕ}

/-- Canonical map sending a continuous point $\bm{x} \in \mathbb{R}^n$ to its per-axis barycentric
`SOS2` grid weights $\xi^j = \mathrm{gridWeights}_j(x_j)$. -/
noncomputable def weightsOfCoord (P : MultilinearMINLP n dims m p) (x : Fin n → ℝ)
    (j : Fin n) : Fin (dims j + 1) → ℝ :=
  (P.grid.axis j).gridWeights (x j)

/-- Definitional equality for `weightsOfCoord`. -/
lemma weightsOfCoord_def (P : MultilinearMINLP n dims m p) (x : Fin n → ℝ) :
    P.weightsOfCoord x = fun j ↦ (P.grid.axis j).gridWeights (x j) := by rfl

@[simp, grind =]
lemma weightsOfCoord_apply (P : MultilinearMINLP n dims m p) (x : Fin n → ℝ) (j : Fin n) :
    P.weightsOfCoord x j = (P.grid.axis j).gridWeights (x j) := by rfl

/-- Reconstructing coordinates via `coordOfWeights` is a left inverse to `weightsOfCoord` on
`P.grid.box`. -/
theorem coordOfWeights_weightsOfCoord (P : MultilinearMINLP n dims m p) {x : Fin n → ℝ}
    (hx : x ∈ P.grid.box) : P.coordOfWeights (P.weightsOfCoord x) = x := by
  ext j; rw [coordOfWeights_apply, weightsOfCoord_apply]
  exact (isGridWeights_gridWeights (P.grid.axis j) (RectGrid.mem_box_iff.mp hx j)).sum_mul_point

/-- On `MINLP`-feasible weights, `weightsOfCoord` is a left inverse to `coordOfWeights`. -/
theorem MinlpFeasible.weightsOfCoord_coordOfWeights {P : MultilinearMINLP n dims m p}
    {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {y : Fin p → ℝ} (h : P.MinlpFeasible ξ y) :
    P.weightsOfCoord (P.coordOfWeights ξ) = ξ := by
  ext j i; rw [weightsOfCoord_apply, gridWeights_eq_of_isGridWeights (h.isGridWeights j)]

/-- Agreement of `P.interpObj (prodWeights (P.weightsOfCoord x)) y` with `P.origObj x y`. -/
theorem interpObj_prodWeights_weightsOfCoord (P : MultilinearMINLP n dims m p)
    (x : Fin n → ℝ) (y : Fin p → ℝ) :
    P.interpObj (prodWeights (P.weightsOfCoord x)) y = P.origObj x y := by
  rw [P.interpObj_apply, P.origObj_apply, multilinearInterp_def, P.weightsOfCoord_def]

/-- Every baseline-feasible pair `(x, y)` with `x ∈ P.grid.box` maps via `weightsOfCoord` to a
`MINLP`-feasible pair with identical objective value. -/
theorem OrigFeasible.minlpFeasible_weightsOfCoord {P : MultilinearMINLP n dims m p}
    {x : Fin n → ℝ} {y : Fin p → ℝ} (h : P.OrigFeasible x y) (hx : x ∈ P.grid.box) :
    P.MinlpFeasible (P.weightsOfCoord x) y ∧
      P.interpObj (prodWeights (P.weightsOfCoord x)) y = P.origObj x y := by
  refine ⟨?_, P.interpObj_prodWeights_weightsOfCoord x y⟩
  rw [origFeasible_iff] at h; rw [minlpFeasible_iff]
  refine ⟨fun j ↦ ?_, (P.coordOfWeights_weightsOfCoord hx).symm ▸ h.1, h.2.1, fun i ↦ ?_⟩
  · have hw := isGridWeights_gridWeights (P.grid.axis j) (RectGrid.mem_box_iff.mp hx j)
    rw [weightsOfCoord_apply]; exact ⟨hw.nonneg, hw.sum_eq_one, hw.isSOS2⟩
  · have hcon := h.2.2 i; rwa [multilinearInterp_def, ← P.weightsOfCoord_def] at hcon

/-- Every `MINLP`-feasible pair `(ξ, y)` maps via `coordOfWeights` to a point in `P.grid.box`
satisfying `OrigFeasible`. -/
theorem MinlpFeasible.origFeasible_coordOfWeights {P : MultilinearMINLP n dims m p}
    {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {y : Fin p → ℝ} (h : P.MinlpFeasible ξ y) :
    P.coordOfWeights ξ ∈ P.grid.box ∧ P.OrigFeasible (P.coordOfWeights ξ) y := by
  refine ⟨h.coordOfWeights_mem_box, ?_⟩
  have hw := h.weightsOfCoord_coordOfWeights
  rw [minlpFeasible_iff] at h; rw [origFeasible_iff]
  refine ⟨h.2.1, h.2.2.1, fun i ↦ ?_⟩
  rw [multilinearInterp_def, ← weightsOfCoord_def, hw]; exact h.2.2.2 i

/-- Exact bijection between the box-restricted original feasible set `P.origBoxFeasibleSet` and
the extended-space `MINLP` feasible set `P.minlpFeasibleSet`. -/
noncomputable def origBoxEquivMinlp (P : MultilinearMINLP n dims m p) :
    P.origBoxFeasibleSet ≃ P.minlpFeasibleSet where
  toFun q := ⟨(P.weightsOfCoord q.1.1, q.1.2), (P.mem_minlpFeasibleSet_iff).mpr
    (((P.mem_origBoxFeasibleSet_iff).mp q.2).2.minlpFeasible_weightsOfCoord
      ((P.mem_origBoxFeasibleSet_iff).mp q.2).1).1⟩
  invFun q := ⟨(P.coordOfWeights q.1.1, q.1.2), (P.mem_origBoxFeasibleSet_iff).mpr
    ((P.mem_minlpFeasibleSet_iff).mp q.2).origFeasible_coordOfWeights⟩
  left_inv q := Subtype.ext <|
    Prod.ext (P.coordOfWeights_weightsOfCoord ((P.mem_origBoxFeasibleSet_iff).mp q.2).1) rfl
  right_inv q := Subtype.ext <|
    Prod.ext ((P.mem_minlpFeasibleSet_iff).mp q.2).weightsOfCoord_coordOfWeights rfl

@[simp, grind =]
lemma origBoxEquivMinlp_apply (P : MultilinearMINLP n dims m p) (q : P.origBoxFeasibleSet) :
    (P.origBoxEquivMinlp q : (∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ)) =
      (P.weightsOfCoord q.1.1, q.1.2) := by rfl

@[simp, grind =]
lemma origBoxEquivMinlp_symm_apply (P : MultilinearMINLP n dims m p) (q : P.minlpFeasibleSet) :
    (P.origBoxEquivMinlp.symm q : (Fin n → ℝ) × (Fin p → ℝ)) =
      (P.coordOfWeights q.1.1, q.1.2) := by rfl

/-- Optimal-value equality between the box-restricted baseline problem and the extended-space
`MINLP` formulation. -/
theorem erealOrigBoxOpt_eq_erealMinlpOpt (P : MultilinearMINLP n dims m p) :
    P.erealOrigBoxOpt = P.erealMinlpOpt := by
  rw [erealOrigBoxOpt_def, erealMinlpOpt_def]
  exact le_antisymm
    (erealInf_le_erealInf_of_map (fun q ↦ (P.coordOfWeights q.1, q.2))
      (fun q hq ↦ (P.mem_origBoxFeasibleSet_iff).mpr
        ((P.mem_minlpFeasibleSet_iff).mp hq).origFeasible_coordOfWeights)
      (fun q hq ↦ (((P.mem_minlpFeasibleSet_iff).mp hq).interpObj_eq_origObj).symm))
    (erealInf_le_erealInf_of_map (fun q ↦ (P.weightsOfCoord q.1, q.2))
      (fun q hq ↦ (P.mem_minlpFeasibleSet_iff).mpr
        (((P.mem_origBoxFeasibleSet_iff).mp hq).2.minlpFeasible_weightsOfCoord
          ((P.mem_origBoxFeasibleSet_iff).mp hq).1).1)
      (fun q _ ↦ P.interpObj_prodWeights_weightsOfCoord q.1 q.2))

/-- When `P.X ⊆ convexHull ℝ P.grid.gridPoints`, every baseline-feasible point automatically lies
in `P.grid.box`. -/
theorem origFeasibleSet_eq_origBoxFeasibleSet (P : MultilinearMINLP n dims m p)
    (hsub : P.X ⊆ convexHull ℝ P.grid.gridPoints) :
    {q : (Fin n → ℝ) × (Fin p → ℝ) | P.OrigFeasible q.1 q.2} = P.origBoxFeasibleSet := by
  have hbox : P.X ⊆ P.grid.box := by rwa [convexHull_gridPoints_eq_box] at hsub
  ext q; simp only [Set.mem_ofPred, mem_origBoxFeasibleSet_iff]
  exact ⟨fun h ↦ ⟨hbox ((P.origFeasible_iff).mp h).1, h⟩, fun h ↦ h.2⟩

/-- When `P.X ⊆ convexHull ℝ P.grid.gridPoints`, the unrestricted baseline optimal value equals
`P.erealMinlpOpt`. -/
theorem erealOrigOpt_eq_erealMinlpOpt (P : MultilinearMINLP n dims m p)
    (hsub : P.X ⊆ convexHull ℝ P.grid.gridPoints) :
    erealInf {q : (Fin n → ℝ) × (Fin p → ℝ) | P.OrigFeasible q.1 q.2}
      (fun q ↦ P.origObj q.1 q.2) = P.erealMinlpOpt := by
  rw [P.origFeasibleSet_eq_origBoxFeasibleSet hsub, ← P.erealOrigBoxOpt_def,
    P.erealOrigBoxOpt_eq_erealMinlpOpt]

/-- Recursive axis-by-axis representation of the baseline objective `origObj`. -/
theorem origObj_eq_recInterp (P : MultilinearMINLP n dims m p) (x : Fin n → ℝ) (y : Fin p → ℝ) :
    P.origObj x y = recInterp P.grid P.objFunc x + ∑ l : Fin p, P.objBin l * y l := by
  rw [P.origObj_apply, multilinearInterp_eq_recInterp]

/-- One-dimensional piecewise-linear segment formula for `origObj` on an active breakpoint
interval. -/
theorem origObj_fin_one {m₀ m p : ℕ} (P : MultilinearMINLP 1 (fun _ ↦ m₀ + 1) m p)
    (k : Fin (m₀ + 1)) {x : Fin 1 → ℝ}
    (hx : x 0 ∈ Set.Icc ((P.grid.axis 0).point k.castSucc) ((P.grid.axis 0).point k.succ))
    (y : Fin p → ℝ) :
    P.origObj x y =
      (((P.grid.axis 0).point k.succ - x 0) /
          ((P.grid.axis 0).point k.succ - (P.grid.axis 0).point k.castSucc)) *
        P.objFunc (fun _ ↦ (P.grid.axis 0).point k.castSucc) +
      ((x 0 - (P.grid.axis 0).point k.castSucc) /
          ((P.grid.axis 0).point k.succ - (P.grid.axis 0).point k.castSucc)) *
        P.objFunc (fun _ ↦ (P.grid.axis 0).point k.succ) +
      ∑ l : Fin p, P.objBin l * y l := by
  rw [origObj_apply, multilinearInterp_fin_one P.grid P.objFunc k hx]

/-- Three-dimensional trilinear product-sum expansion of `origObj`. -/
theorem origObj_fin_three {dims : Fin 3 → ℕ} {m p : ℕ} (P : MultilinearMINLP 3 dims m p)
    (x : Fin 3 → ℝ) (y : Fin p → ℝ) :
    P.origObj x y =
      (∑ k₀ : Fin (dims 0 + 1), ∑ k₁ : Fin (dims 1 + 1), ∑ k₂ : Fin (dims 2 + 1),
        (P.grid.axis 0).gridWeights (x 0) k₀ *
          ((P.grid.axis 1).gridWeights (x 1) k₁ *
            ((P.grid.axis 2).gridWeights (x 2) k₂ *
              P.objFunc ![(P.grid.axis 0).point k₀, (P.grid.axis 1).point k₁,
                (P.grid.axis 2).point k₂]))) +
      ∑ l : Fin p, P.objBin l * y l := by
  rw [origObj_apply, multilinearInterp_fin_three P.grid P.objFunc x]

end BaselineEquivalence

/-! ### 2. Marginal `MILP` relaxation (`Proposition 1`) and $2^n$ support sparsity -/

section MilpRelaxation

variable {n m p : ℕ} {dims : Fin n → ℕ}

/-- Every `MINLP`-feasible pair `(ξ, y)` lifts via `prodWeights ξ` to a feasible triple of the
marginal `MILP` relaxation. -/
theorem MinlpFeasible.milpFeasible {P : MultilinearMINLP n dims m p}
    {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {y : Fin p → ℝ} (h : P.MinlpFeasible ξ y) :
    P.MilpFeasible ξ (prodWeights ξ) y := by
  have hunit (j : Fin n) : IsUnitIntervalVec (ξ j) := (h.isGridWeights j).isUnitIntervalVec
  rw [minlpFeasible_iff] at h
  rw [milpFeasible_iff]
  refine ⟨fun j ↦ ⟨(h.1 j).2.1, (h.1 j).2.2⟩, fun k ↦ ?_,
    isMarginalConstraints_prodWeights (fun j ↦ (h.1 j).2.1), h.2.1, h.2.2.1, h.2.2.2⟩
  refine ⟨prodWeights_nonneg (fun j i ↦ (h.1 j).1 i) k, ?_⟩
  rw [prodWeights_apply]
  exact Finset.prod_le_one₀
    (fun j _ ↦ ((isUnitIntervalVec_iff.mp (hunit j)) (k j)).1)
    (fun j _ ↦ ((isUnitIntervalVec_iff.mp (hunit j)) (k j)).2)

/-- The `MINLP` feasible set is contained in the `(ξ, y)`-projection of the `MILP` relaxation
feasible set. -/
theorem minlpFeasibleSet_subset_proj_milpFeasibleSet (P : MultilinearMINLP n dims m p) :
    P.minlpFeasibleSet ⊆ (fun q ↦ (q.1, q.2.2)) '' P.milpFeasibleSet := by
  rintro ⟨ξ, y⟩ h
  exact ⟨(ξ, prodWeights ξ, y),
    (P.mem_milpFeasibleSet_iff).mpr ((P.mem_minlpFeasibleSet_iff).mp h).milpFeasible, rfl⟩

/-- The `MILP` relaxation optimal value lower-bounds the `MINLP` optimal value. -/
theorem erealMilpOpt_le_erealMinlpOpt (P : MultilinearMINLP n dims m p) :
    P.erealMilpOpt ≤ P.erealMinlpOpt := by
  rw [erealMilpOpt_def, erealMinlpOpt_def]
  exact erealInf_le_erealInf_of_map (fun q ↦ (q.1, prodWeights q.1, q.2))
    (fun q hq ↦ (P.mem_milpFeasibleSet_iff).mpr
      ((P.mem_minlpFeasibleSet_iff).mp hq).milpFeasible)
    (fun _ _ ↦ rfl)

/-- Every `MILP`-feasible solution has at most $2^n$ nonzero vertex weights $\lambda_{\bm{k}}$. -/
theorem MilpFeasible.ncard_support_lam_le_two_pow {P : MultilinearMINLP n dims m p}
    {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {lam : MultiIdx dims → ℝ} {y : Fin p → ℝ}
    (h : P.MilpFeasible ξ lam y) :
    {k : MultiIdx dims | lam k ≠ 0}.ncard ≤ 2 ^ n := by
  rw [milpFeasible_iff] at h
  exact h.2.2.1.ncard_support_le_two_pow (fun k ↦ (h.2.1 k).1) (fun j ↦ (h.1 j).2)

end MilpRelaxation

end MultilinearMINLP

/-! ### 3. Cell convex-hull tightness and piecewise McCormick envelopes -/

section ConvexHullAndMcCormick

/-- Cell-restricted multilinear graph $\{(\bm{\xi}, \bm{\lambda}) : \bm{\xi}^j \ge 0,\,
\sum_i \xi^j_i = 1,\, \bm{\xi}^j \le \bm{\zeta}_0^j,\, \lambda_{\bm{k}} = \prod_j \xi^j_{k_j}\}$.
-/
def multilinearCellGraph {n : ℕ} (dims : Fin n → ℕ)
    (ζ₀ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) :
    Set ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (MultiIdx dims → ℝ)) :=
  {p | (∀ j : Fin n, (∀ i : Fin (dims j + 1), 0 ≤ p.1 j i) ∧
      (∑ i : Fin (dims j + 1), p.1 j i = 1) ∧ p.1 j ≤ ζ₀ j) ∧
    p.2 = prodWeights p.1}

/-- Definitional equality for `multilinearCellGraph`. -/
lemma multilinearCellGraph_def {n : ℕ} (dims : Fin n → ℕ)
    (ζ₀ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) :
    multilinearCellGraph dims ζ₀ =
      {p | (∀ j : Fin n, (∀ i : Fin (dims j + 1), 0 ≤ p.1 j i) ∧
          (∑ i : Fin (dims j + 1), p.1 j i = 1) ∧ p.1 j ≤ ζ₀ j) ∧
        p.2 = prodWeights p.1} := by rfl

@[simp, grind =]
lemma mem_multilinearCellGraph_iff {n : ℕ} {dims : Fin n → ℕ}
    {ζ₀ : ∀ j : Fin n, Fin (dims j + 1) → ℝ}
    {p : (∀ j : Fin n, Fin (dims j + 1) → ℝ) × (MultiIdx dims → ℝ)} :
    p ∈ multilinearCellGraph dims ζ₀ ↔
      (∀ j : Fin n, (∀ i : Fin (dims j + 1), 0 ≤ p.1 j i) ∧
        (∑ i : Fin (dims j + 1), p.1 j i = 1) ∧ p.1 j ≤ ζ₀ j) ∧
      p.2 = prodWeights p.1 := by rfl

/-- Cell-restricted marginal polyhedral relaxation $\{(\bm{\xi}, \bm{\lambda}) :
\sum_i \xi^j_i = 1,\, \bm{\xi}^j \le \bm{\zeta}_0^j,\, \bm{\lambda} \in [0, 1]^{|\mathcal{I}|},\,
\mathrm{IsMarginalConstraints}(\bm{\xi}, \bm{\lambda})\}$. -/
def marginalCellRelaxation {n : ℕ} (dims : Fin n → ℕ)
    (ζ₀ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) :
    Set ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (MultiIdx dims → ℝ)) :=
  {p | (∀ j : Fin n, (∑ i : Fin (dims j + 1), p.1 j i = 1) ∧ p.1 j ≤ ζ₀ j) ∧
    (∀ k : MultiIdx dims, p.2 k ∈ Set.Icc (0 : ℝ) 1) ∧
    IsMarginalConstraints p.1 p.2}

/-- Definitional equality for `marginalCellRelaxation`. -/
lemma marginalCellRelaxation_def {n : ℕ} (dims : Fin n → ℕ)
    (ζ₀ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) :
    marginalCellRelaxation dims ζ₀ =
      {p | (∀ j : Fin n, (∑ i : Fin (dims j + 1), p.1 j i = 1) ∧ p.1 j ≤ ζ₀ j) ∧
        (∀ k : MultiIdx dims, p.2 k ∈ Set.Icc (0 : ℝ) 1) ∧
        IsMarginalConstraints p.1 p.2} := by rfl

@[simp, grind =]
lemma mem_marginalCellRelaxation_iff {n : ℕ} {dims : Fin n → ℕ}
    {ζ₀ : ∀ j : Fin n, Fin (dims j + 1) → ℝ}
    {p : (∀ j : Fin n, Fin (dims j + 1) → ℝ) × (MultiIdx dims → ℝ)} :
    p ∈ marginalCellRelaxation dims ζ₀ ↔
      (∀ j : Fin n, (∑ i : Fin (dims j + 1), p.1 j i = 1) ∧ p.1 j ≤ ζ₀ j) ∧
      (∀ k : MultiIdx dims, p.2 k ∈ Set.Icc (0 : ℝ) 1) ∧
      IsMarginalConstraints p.1 p.2 := by rfl

private lemma prodWeights_pi_single {n : ℕ} {dims : Fin n → ℕ} (ι : MultiIdx dims) :
    prodWeights (fun j : Fin n ↦ Pi.single (ι j) (1 : ℝ)) = Pi.single ι 1 := by
  classical
  ext k; rw [prodWeights_apply]
  by_cases hk : k = ι
  · subst hk; rw [Pi.single_eq_same]; exact Finset.prod_eq_one fun j _ ↦ by simp
  · rw [Pi.single_eq_of_ne hk]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hk
    exact Finset.prod_eq_zero (Finset.mem_univ j) (Pi.single_eq_of_ne hj 1)

private lemma sum_pi_single_one {m₀ : ℕ} (k : Fin m₀) :
    ∑ i : Fin m₀, Pi.single (M := fun _ ↦ ℝ) k 1 i = 1 := by
  rw [Fintype.sum_eq_single k fun i hij ↦ Pi.single_eq_of_ne hij 1, Pi.single_eq_same]

private lemma marginalCellRelaxation_eq_marginalCellFace {n : ℕ} (hn : 0 < n) (dims : Fin n → ℕ)
    (ζ₀ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) :
    marginalCellRelaxation dims ζ₀ = marginalCellFace dims ζ₀ := by
  ext ⟨ξ, lam⟩
  rw [mem_marginalCellRelaxation_iff, mem_marginalCellFace_iff, mem_marginalFace_iff]
  refine ⟨fun ⟨hξ, hlam, hmarg⟩ ↦ ⟨⟨fun k ↦ (hlam k).1,
      hmarg.sum_lam_eq_one hn (fun j ↦ (hξ j).1), hmarg⟩, fun j ↦ (hξ j).2⟩, ?_⟩
  rintro ⟨⟨hlam0, hsum1, hmarg⟩, hle⟩
  refine ⟨fun j ↦ ⟨(hmarg.sum_lam_eq_sum_axis j).symm.trans hsum1, hle j⟩, fun k ↦ ⟨hlam0 k,
    hsum1 ▸ Finset.single_le_sum (fun r _ ↦ hlam0 r) (Finset.mem_univ k)⟩, hmarg⟩

/-- For $n > 0$ and any binary selector $\bm{\zeta}_0$, the convex hull of the cell-restricted
multilinear graph equals the polyhedral marginal relaxation `marginalCellRelaxation dims ζ₀`. -/
theorem convexHull_multilinearCellGraph_eq_marginalCellRelaxation {n : ℕ} (hn : 0 < n)
    (dims : Fin n → ℕ) {ζ₀ : ∀ j : Fin n, Fin (dims j + 1) → ℝ}
    (hbin : ∀ j : Fin n, IsBinaryVec (ζ₀ j)) :
    convexHull ℝ (multilinearCellGraph dims ζ₀) = marginalCellRelaxation dims ζ₀ := by
  classical
  rw [marginalCellRelaxation_eq_marginalCellFace hn dims ζ₀]
  refine subset_antisymm (convexHull_min ?_ (convex_marginalCellFace dims ζ₀)) ?_
  · rintro ⟨ξ, lam⟩ hmem
    rw [← marginalCellRelaxation_eq_marginalCellFace hn dims ζ₀, mem_marginalCellRelaxation_iff]
    rw [mem_multilinearCellGraph_iff] at hmem; dsimp only at hmem ⊢
    rcases hmem with ⟨hξ, rfl⟩
    refine ⟨fun j ↦ ⟨(hξ j).2.1, (hξ j).2.2⟩,
      fun k ↦ ⟨prodWeights_nonneg (fun j i ↦ (hξ j).1 i) k, ?_⟩,
      isMarginalConstraints_prodWeights (fun j ↦ (hξ j).2.1)⟩
    rw [prodWeights_apply]
    exact Finset.prod_le_one₀ (fun j _ ↦ (hξ j).1 (k j)) fun j _ ↦
      (hξ j).2.1 ▸ Finset.single_le_sum (fun i _ ↦ (hξ j).1 i) (Finset.mem_univ (k j))
  · rw [← convexHull_multilinearCellVertexPair_eq_marginalCellFace dims hbin]
    refine convexHull_mono fun _ ⟨ι, hι, hEq⟩ ↦ ?_
    subst hEq
    rw [mem_multilinearCellGraph_iff, funext (multilinearVertexPair_fst ι),
      multilinearVertexPair_snd]
    refine ⟨fun j ↦ ⟨fun i ↦ ?_, sum_pi_single_one (ι j), fun i ↦ ?_⟩,
      (prodWeights_pi_single ι).symm⟩
    · dsimp only; by_cases hij : i = ι j <;> simp [hij]
    · dsimp only; by_cases hij : i = ι j
      · subst hij; simp [hι j]
      · rw [Pi.single_eq_of_ne hij]; exact ((isBinaryVec_iff.mp (hbin j)) i).nonneg

private lemma isSOS2_of_nonneg_of_le_isSOS2 {m₀ : ℕ} {v ζ : Fin m₀ → ℝ}
    (hv : ∀ i, 0 ≤ v i) (hle : v ≤ ζ) (hζ : IsSOS2 ζ) : IsSOS2 v := by
  rw [isSOS2_iff] at hζ ⊢
  exact fun k₁ k₂ hk₁ hk₂ ↦ hζ k₁ k₂
    (lt_of_lt_of_le (lt_of_le_of_ne (hv k₁) hk₁.symm) (hle k₁)).ne'
    (lt_of_lt_of_le (lt_of_le_of_ne (hv k₂) hk₂.symm) (hle k₂)).ne'

namespace MultilinearMINLP

/-- When `P.X` is convex and `ζ₀` satisfies `IsSOS2` along each axis, the fixed `MILP` subproblem
`P.fixedMilpSet ζ₀ y₀` is convex. -/
theorem convex_fixedMilpSet {n m p : ℕ} {dims : Fin n → ℕ} (P : MultilinearMINLP n dims m p)
    {ζ₀ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} (y₀ : Fin p → ℝ)
    (hX : Convex ℝ P.X) (hζ₀ : ∀ j : Fin n, IsSOS2 (ζ₀ j)) :
    Convex ℝ (P.fixedMilpSet ζ₀ y₀) := by
  rintro ⟨ξ₁, lam₁, y₁⟩ h₁ ⟨ξ₂, lam₂, y₂⟩ h₂ a b ha hb hab
  rw [mem_fixedMilpSet_iff, milpFeasible_iff] at h₁ h₂ ⊢; dsimp only at h₁ h₂ ⊢
  rcases h₁ with ⟨⟨hsum₁, hlam₁, hmarg₁, hx₁, hy₁, hcon₁⟩, hy₁_eq, hle₁⟩
  rcases h₂ with ⟨⟨hsum₂, hlam₂, hmarg₂, hx₂, _, hcon₂⟩, hy₂_eq, hle₂⟩
  rw [hy₁_eq] at hy₁ hcon₁ ⊢; rw [hy₂_eq] at hcon₂ ⊢
  have hy_comb : a • y₀ + b • y₀ = y₀ := by rw [← add_smul, hab, one_smul]
  have hle_comb : ∀ j : Fin n, (a • ξ₁ + b • ξ₂) j ≤ ζ₀ j := fun j i ↦ by
    change a * ξ₁ j i + b * ξ₂ j i ≤ ζ₀ j i
    linarith [mul_le_mul_of_nonneg_left (hle₁ j i) ha, mul_le_mul_of_nonneg_left (hle₂ j i) hb,
      show a * ζ₀ j i + b * ζ₀ j i = ζ₀ j i by rw [← add_mul, hab, one_mul]]
  have hlam_comb : ∀ k : MultiIdx dims, (a • lam₁ + b • lam₂) k ∈ Set.Icc (0 : ℝ) 1 :=
    fun k ↦ convex_Icc (0 : ℝ) 1 (hlam₁ k) (hlam₂ k) ha hb hab
  have hmarg_comb : IsMarginalConstraints (a • ξ₁ + b • ξ₂) (a • lam₁ + b • lam₂) := by
    rw [isMarginalConstraints_iff] at hmarg₁ hmarg₂ ⊢; intro j i
    change a * ξ₁ j i + b * ξ₂ j i =
      ∑ k ∈ Finset.univ.filter (fun k : MultiIdx dims ↦ k j = i), (a * lam₁ k + b * lam₂ k)
    rw [hmarg₁ j i, hmarg₂ j i, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  refine ⟨⟨fun j ↦ ⟨?_, ?_⟩, hlam_comb, hmarg_comb, ?_, ?_, fun i ↦ ?_⟩, hy_comb, hle_comb⟩
  · change ∑ r : Fin (dims j + 1), (a * ξ₁ j r + b * ξ₂ j r) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, (hsum₁ j).1, (hsum₂ j).1]
    linarith
  · exact isSOS2_of_nonneg_of_le_isSOS2
      (hmarg_comb.nonneg_xi_of_nonneg_lam (fun k ↦ (hlam_comb k).1) j) (hle_comb j) (hζ₀ j)
  · have hcoord : P.coordOfWeights (a • ξ₁ + b • ξ₂) =
        a • P.coordOfWeights ξ₁ + b • P.coordOfWeights ξ₂ := by
      ext j
      simp only [coordOfWeights_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
        Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
    change P.coordOfWeights (a • ξ₁ + b • ξ₂) ∈ P.X; rw [hcoord]
    exact hX hx₁ hx₂ ha hb hab
  · change IsBinaryVec (a • y₀ + b • y₀); rwa [hy_comb]
  · change multilinearEval (fun k ↦ P.constrFunc i (P.grid.vertex k)) (a • lam₁ + b • lam₂) +
      ∑ l : Fin p, P.constrBin i l * (a • y₀ + b • y₀) l ≤ P.rhs i
    rw [hy_comb, multilinearEval_apply]
    have hexp : ∑ k : MultiIdx dims,
        (a * lam₁ k + b * lam₂ k) * P.constrFunc i (P.grid.vertex k) =
        a * multilinearEval (fun k ↦ P.constrFunc i (P.grid.vertex k)) lam₁ +
          b * multilinearEval (fun k ↦ P.constrFunc i (P.grid.vertex k)) lam₂ := by
      rw [multilinearEval_apply, multilinearEval_apply, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    change ∑ k : MultiIdx dims,
        (a * lam₁ k + b * lam₂ k) * P.constrFunc i (P.grid.vertex k) +
        ∑ l : Fin p, P.constrBin i l * y₀ l ≤ P.rhs i
    rw [hexp]
    linarith [mul_le_mul_of_nonneg_left (hcon₁ i) ha, mul_le_mul_of_nonneg_left (hcon₂ i) hb,
      show a * P.rhs i + b * P.rhs i = P.rhs i by rw [← add_mul, hab, one_mul],
      show a * (∑ l, P.constrBin i l * y₀ l) + b * (∑ l, P.constrBin i l * y₀ l) =
        ∑ l, P.constrBin i l * y₀ l by rw [← add_mul, hab, one_mul]]

/-- Convex-hull inclusion: when `P.X` is convex and `ζ₀` satisfies `IsSOS2` along each axis, the
convex hull of the lifted fixed `MINLP` subproblem is contained in `P.fixedMilpSet ζ₀ y₀`. -/
theorem convexHull_fixedMinlpSet_subset_fixedMilpSet {n m p : ℕ} {dims : Fin n → ℕ}
    (P : MultilinearMINLP n dims m p) {ζ₀ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} (y₀ : Fin p → ℝ)
    (hX : Convex ℝ P.X) (hζ₀ : ∀ j : Fin n, IsSOS2 (ζ₀ j)) :
    convexHull ℝ ((fun q ↦ (q.1, prodWeights q.1, q.2)) '' P.fixedMinlpSet ζ₀ y₀) ⊆
      P.fixedMilpSet ζ₀ y₀ := by
  refine convexHull_min ?_ (P.convex_fixedMilpSet y₀ hX hζ₀)
  rintro _ ⟨⟨ξ, y⟩, hmem, rfl⟩
  rw [mem_fixedMinlpSet_iff] at hmem
  exact (P.mem_fixedMilpSet_iff).mpr ⟨hmem.1.milpFeasible, hmem.2.1, hmem.2.2⟩

/-- Exact problem-level convex-hull tightness for `m = 0`: when `0 < n`, `Convex ℝ P.X`,
`IsSOS2Selector ζ₀`, `IsBinaryVec y₀`, and `P.HasGridInDomain`, the fixed `MILP` subproblem equals
the convex hull of the lifted fixed `MINLP` subproblem. -/
theorem convexHull_fixedMinlpSet_eq_fixedMilpSet {n p : ℕ} (hn : 0 < n) {dims : Fin n → ℕ}
    (P : MultilinearMINLP n dims 0 p) {ζ₀ : ∀ j : Fin n, Fin (dims j + 1) → ℝ}
    {y₀ : Fin p → ℝ} (hX : Convex ℝ P.X) (hζ₀ : IsSOS2Selector ζ₀) (hy₀ : IsBinaryVec y₀)
    (hdom : P.HasGridInDomain) :
    convexHull ℝ ((fun q ↦ (q.1, prodWeights q.1, q.2)) '' P.fixedMinlpSet ζ₀ y₀) =
      P.fixedMilpSet ζ₀ y₀ := by
  classical
  refine subset_antisymm (P.convexHull_fixedMinlpSet_subset_fixedMilpSet y₀ hX hζ₀.isSOS2) ?_
  rintro ⟨ξ, lam, y⟩ hmem
  rw [mem_fixedMilpSet_iff] at hmem; dsimp only at hmem
  rcases hmem with ⟨hmilp, rfl, hle⟩
  rw [milpFeasible_iff] at hmilp
  have hcell : (ξ, lam) ∈
      convexHull ℝ {r | ∃ ι : MultiIdx dims, (∀ j : Fin n, ζ₀ j (ι j) = 1) ∧
        r = multilinearVertexPair ι} := by
    rw [convexHull_multilinearCellVertexPair_eq_marginalCellFace dims hζ₀.isBinaryVec,
      ← marginalCellRelaxation_eq_marginalCellFace hn dims ζ₀, mem_marginalCellRelaxation_iff]
    exact ⟨fun j ↦ ⟨(hmilp.1 j).1, hle j⟩, hmilp.2.1, hmilp.2.2.1⟩
  let C := convexHull ℝ ((fun q ↦ (q.1, prodWeights q.1, q.2)) '' P.fixedMinlpSet ζ₀ y)
  have hconv_slice : Convex ℝ
      {r : (∀ j : Fin n, Fin (dims j + 1) → ℝ) × (MultiIdx dims → ℝ) | (r.1, r.2, y) ∈ C} := by
    rintro r₁ hr₁ r₂ hr₂ a b ha hb hab
    have hcomb := (convex_convexHull ℝ _) hr₁ hr₂ ha hb hab
    have heq : a • (r₁.1, r₁.2, y) + b • (r₂.1, r₂.2, y) =
        ((a • r₁ + b • r₂).1, (a • r₁ + b • r₂).2, y) :=
      Prod.ext rfl (Prod.ext rfl (by change a • y + b • y = y; rw [← add_smul, hab, one_smul]))
    rwa [heq] at hcomb
  refine convexHull_min ?_ hconv_slice hcell
  rintro _ ⟨ι, hι, rfl⟩
  refine subset_convexHull ℝ _ ⟨(fun j ↦ Pi.single (ι j) 1, y), ?_, ?_⟩
  · rw [mem_fixedMinlpSet_iff, minlpFeasible_iff]; dsimp only
    refine ⟨⟨fun j ↦ ⟨fun i ↦ ?_, sum_pi_single_one (ι j), isSOS2_single (ι j) 1⟩,
      ?_, hy₀, fun i ↦ Fin.elim0 i⟩, rfl, fun j i ↦ ?_⟩
    · by_cases hij : i = ι j <;> simp [hij]
    · have hcoord : P.coordOfWeights (fun j ↦ Pi.single (ι j) 1) = P.grid.vertex ι := by
        ext j; rw [coordOfWeights_apply, RectGrid.vertex_apply,
          Fintype.sum_eq_single (ι j) fun i hij ↦ by simp [hij]]; simp
      exact hcoord ▸ ((P.hasGridInDomain_iff).mp hdom) (RectGrid.mem_gridPoints_iff.mpr ⟨ι, rfl⟩)
    · by_cases hij : i = ι j
      · subst hij; simp [hι j]
      · rw [Pi.single_eq_of_ne hij]; exact ((isBinaryVec_iff.mp (hζ₀.isBinaryVec j)) i).nonneg
  · dsimp only
    rw [funext (multilinearVertexPair_fst ι), multilinearVertexPair_snd, prodWeights_pi_single]

end MultilinearMINLP

/-- Multilinear interpolation over `G.box` is exact on every off-diagonal bilinear form
$\sum_{j_1 \ne j_2} A_{j_1, j_2} x_{j_1} x_{j_2}$. -/
theorem multilinearInterp_offDiagBilinear {n : ℕ} {dims : Fin n → ℕ}
    (G : RectGrid n dims) (A : Fin n → Fin n → ℝ) {x : Fin n → ℝ} (hx : x ∈ G.box) :
    multilinearInterp G
        (fun z ↦ ∑ j₁ : Fin n, ∑ j₂ : Fin n, if j₁ = j₂ then 0 else A j₁ j₂ * z j₁ * z j₂) x =
      ∑ j₁ : Fin n, ∑ j₂ : Fin n, if j₁ = j₂ then 0 else A j₁ j₂ * x j₁ * x j₂ := by
  simpa using multilinearInterp_of_offDiagQuad G 0 0 A hx

/-- On any $2 \times 2$ rectangular grid `G : RectGrid 2 (fun _ ↦ 1)`, the marginal relaxation of
the bilinear product $f(z) = z_0 z_1$ coincides with `IsMcCormickOn` over `G.box`. -/
theorem marginalRelaxation_bilinear_iff_isMcCormickOn (G : RectGrid 2 (fun _ ↦ 1))
    {x : Fin 2 → ℝ} {w : ℝ} :
    (∃ (ξ : Fin 2 → Fin 2 → ℝ) (lam : MultiIdx (fun _ : Fin 2 ↦ 1) → ℝ),
      (∀ j, IsGridWeights (G.axis j) (x j) (ξ j)) ∧
      (∀ k, lam k ∈ Set.Icc (0 : ℝ) 1) ∧
      IsMarginalConstraints ξ lam ∧
      multilinearEval (fun k ↦ (fun z : Fin 2 → ℝ ↦ z 0 * z 1) (G.vertex k)) lam = w) ↔
    (x ∈ G.box ∧ IsMcCormickOn ((G.axis 0).point 0) ((G.axis 0).point 1)
      ((G.axis 1).point 0) ((G.axis 1).point 1) (x 0) (x 1) w) :=
  (isMcCormickOn_iff_exists_marginal G).symm

/-- Set-level equality between the marginal relaxation graph of $z_0 z_1$ on `G` and the
McCormick envelope over `G.box`. -/
theorem marginalRelaxationSet_bilinear_eq_mcCormickSet (G : RectGrid 2 (fun _ ↦ 1)) :
    {p : (Fin 2 → ℝ) × ℝ |
      ∃ (ξ : Fin 2 → Fin 2 → ℝ) (lam : MultiIdx (fun _ : Fin 2 ↦ 1) → ℝ),
        (∀ j, IsGridWeights (G.axis j) (p.1 j) (ξ j)) ∧
        (∀ k, lam k ∈ Set.Icc (0 : ℝ) 1) ∧
        IsMarginalConstraints ξ lam ∧
        multilinearEval (fun k ↦ (fun z : Fin 2 → ℝ ↦ z 0 * z 1) (G.vertex k)) lam = p.2} =
    {p : (Fin 2 → ℝ) × ℝ |
      p.1 ∈ G.box ∧ IsMcCormickOn ((G.axis 0).point 0) ((G.axis 0).point 1)
        ((G.axis 1).point 0) ((G.axis 1).point 1) (p.1 0) (p.1 1) p.2} := by
  ext p; exact marginalRelaxation_bilinear_iff_isMcCormickOn G

end ConvexHullAndMcCormick

/-! ### 4. Lookup table surfaces, triangulations (`Figures 1–2`), and strict relaxation gap -/

section FiguresAndStrictGap

/-- Single-interval breakpoint axis with endpoints $1 < 2$. -/
def fig1Axis : BreakpointGrid 1 where
  point := ![1, 2]
  strictMono a b hab := by fin_cases a <;> fin_cases b <;> simp at hab ⊢

@[simp] lemma fig1Axis_point_zero : fig1Axis.point 0 = 1 := by rfl
@[simp] lemma fig1Axis_point_one : fig1Axis.point 1 = 2 := by rfl

/-- Two-dimensional $2 \times 2$ rectangular grid $\{1, 2\} \times \{1, 2\}$. -/
def fig1Grid : RectGrid 2 (fun _ ↦ 1) where
  axis _ := fig1Axis

/-- Definitional equality for `fig1Grid`. -/
lemma fig1Grid_def : fig1Grid = ⟨fun _ ↦ fig1Axis⟩ := by rfl

@[simp] lemma fig1Grid_axis (j : Fin 2) : fig1Grid.axis j = fig1Axis := by rfl

/-- Two-dimensional black-box lookup table taking value $2$ on the main diagonal $(1, 1), (2, 2)$
and $1 / 2$ off the diagonal $(2, 1), (1, 2)$. -/
noncomputable def fig1Table (z : Fin 2 → ℝ) : ℝ :=
  if z 0 = z 1 then 2 else 1 / 2

/-- Definitional equality for `fig1Table`. -/
lemma fig1Table_def (z : Fin 2 → ℝ) :
    fig1Table z = if z 0 = z 1 then 2 else 1 / 2 := by rfl

@[simp, grind =]
lemma fig1Table_apply (z : Fin 2 → ℝ) :
    fig1Table z = if z 0 = z 1 then 2 else 1 / 2 := by rfl

private lemma fig1Grid_mem_box_iff {x : Fin 2 → ℝ} :
    x ∈ fig1Grid.box ↔ x 0 ∈ Set.Icc (1 : ℝ) 2 ∧ x 1 ∈ Set.Icc (1 : ℝ) 2 := by
  simp only [RectGrid.mem_box_iff, Fin.forall_fin_two, fig1Grid_axis, BreakpointGrid.minPoint_def,
    BreakpointGrid.maxPoint_def, Fin.last, fig1Axis_point_zero]
  rfl

private lemma fig1Table_vertex_eq (k : MultiIdx (fun _ : Fin 2 ↦ 1)) :
    fig1Table (fig1Grid.vertex k) =
      8 - (9 / 2) * fig1Grid.vertex k 0 - (9 / 2) * fig1Grid.vertex k 1 +
        3 * (fig1Grid.vertex k 0 * fig1Grid.vertex k 1) := by
  rw [fig1Table_apply]
  simp only [RectGrid.vertex_apply, fig1Grid_axis]
  rcases (by decide : ∀ t : Fin 2, t = 0 ∨ t = 1) (k 0) with h0 | h0 <;>
    rcases (by decide : ∀ t : Fin 2, t = 0 ∨ t = 1) (k 1) with h1 | h1 <;>
    simp [h0, h1] <;> norm_num

/-- Bilinear interpolant formula on `fig1Grid.box`:
`multilinearInterp fig1Grid fig1Table x = 8 - (9 / 2) * x 0 - (9 / 2) * x 1 + 3 * x 0 * x 1`. -/
theorem multilinearInterp_fig1 {x : Fin 2 → ℝ} (hx : x ∈ fig1Grid.box) :
    multilinearInterp fig1Grid fig1Table x =
      8 - (9 / 2) * x 0 - (9 / 2) * x 1 + 3 * x 0 * x 1 := by
  let q : (Fin 2 → ℝ) → ℝ := fun z ↦
    8 + ∑ j : Fin 2, (![-9 / 2, -9 / 2] : Fin 2 → ℝ) j * z j +
      ∑ j₁ : Fin 2, ∑ j₂ : Fin 2,
        if j₁ = j₂ then 0 else (![![0, 3], ![0, 0]] : Fin 2 → Fin 2 → ℝ) j₁ j₂ * z j₁ * z j₂
  have hquad : multilinearInterp fig1Grid q x = q x :=
    multilinearInterp_of_offDiagQuad fig1Grid 8 ![-9 / 2, -9 / 2] ![![0, 3], ![0, 0]] hx
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hq (z : Fin 2 → ℝ) : q z = 8 - (9 / 2) * z 0 - (9 / 2) * z 1 + 3 * z 0 * z 1 := by
    simp only [q, Fin.sum_univ_two, ↓reduceIte, h01, h10, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  have hinterp : multilinearInterp fig1Grid fig1Table x = multilinearInterp fig1Grid q x := by
    simp only [multilinearInterp_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [fig1Table_vertex_eq k, hq]
    ring
  rw [hinterp, hquad, hq]

private lemma multilinearEval_coord_of_marginal {n : ℕ} {dims : Fin n → ℕ} (G : RectGrid n dims)
    {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {lam : MultiIdx dims → ℝ}
    (hmarg : IsMarginalConstraints ξ lam) (j : Fin n) :
    multilinearEval (fun k ↦ G.vertex k j) lam =
      ∑ i : Fin (dims j + 1), ξ j i * (G.axis j).point i := by
  classical
  rw [multilinearEval_apply,
    ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun k : MultiIdx dims ↦ k j) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(isMarginalConstraints_iff.mp hmarg) j i, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k hk ↦ by rw [RectGrid.vertex_apply, (Finset.mem_filter.mp hk).2]

private lemma multilinearEval_fig1Table_eq {x : Fin 2 → ℝ}
    {ξ : Fin 2 → Fin 2 → ℝ} {lam : MultiIdx (fun _ : Fin 2 ↦ 1) → ℝ}
    (hξ : ∀ j, IsGridWeights (fig1Grid.axis j) (x j) (ξ j))
    (hmarg : IsMarginalConstraints ξ lam) :
    multilinearEval (fun k ↦ fig1Table (fig1Grid.vertex k)) lam =
      8 - (9 / 2) * x 0 - (9 / 2) * x 1 +
        3 * multilinearEval (fun k ↦ fig1Grid.vertex k 0 * fig1Grid.vertex k 1) lam := by
  have hsum1 : ∑ k : MultiIdx (fun _ : Fin 2 ↦ 1), lam k = 1 :=
    hmarg.sum_lam_eq_one (by decide) (fun j ↦ (hξ j).sum_eq_one)
  have hc0 : multilinearEval (fun k ↦ fig1Grid.vertex k 0) lam = x 0 :=
    (multilinearEval_coord_of_marginal fig1Grid hmarg 0).trans (hξ 0).sum_mul_point
  have hc1 : multilinearEval (fun k ↦ fig1Grid.vertex k 1) lam = x 1 :=
    (multilinearEval_coord_of_marginal fig1Grid hmarg 1).trans (hξ 1).sum_mul_point
  rw [multilinearEval_apply] at hc0 hc1 ⊢; rw [multilinearEval_apply]
  have hexp : ∑ k : MultiIdx (fun _ : Fin 2 ↦ 1), lam k * fig1Table (fig1Grid.vertex k) =
      8 * (∑ k, lam k) - (9 / 2) * (∑ k, lam k * fig1Grid.vertex k 0) -
        (9 / 2) * (∑ k, lam k * fig1Grid.vertex k 1) +
        3 * (∑ k, lam k * (fig1Grid.vertex k 0 * fig1Grid.vertex k 1)) := by
    simp only [fig1Table_vertex_eq, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, hsum1, hc0, hc1]; ring

/-- Exact convex-envelope characterization on `fig1Grid`: for any `x ∈ fig1Grid.box`, a value
`z : ℝ` is realizable by the marginal relaxation of `fig1Table` if and only if it lies between the
anti-diagonal triangulation lower facet `1 / 2 + (3 / 2) * |x 0 + x 1 - 3|` and the main-diagonal
triangulation upper facet `2 - (3 / 2) * |x 0 - x 1|`. -/
theorem fig1_marginalRelaxation_iff {x : Fin 2 → ℝ} (hx : x ∈ fig1Grid.box) {z : ℝ} :
    (∃ (ξ : Fin 2 → Fin 2 → ℝ) (lam : MultiIdx (fun _ : Fin 2 ↦ 1) → ℝ),
      (∀ j, IsGridWeights (fig1Grid.axis j) (x j) (ξ j)) ∧
      (∀ k, lam k ∈ Set.Icc (0 : ℝ) 1) ∧
      IsMarginalConstraints ξ lam ∧
      multilinearEval (fun k ↦ fig1Table (fig1Grid.vertex k)) lam = z) ↔
    (1 / 2 + (3 / 2) * |x 0 + x 1 - 3| ≤ z ∧ z ≤ 2 - (3 / 2) * |x 0 - x 1|) := by
  let w : ℝ := (z - 8 + (9 / 2) * x 0 + (9 / 2) * x 1) / 3
  have hw_equiv :
      (∃ (ξ : Fin 2 → Fin 2 → ℝ) (lam : MultiIdx (fun _ : Fin 2 ↦ 1) → ℝ),
        (∀ j, IsGridWeights (fig1Grid.axis j) (x j) (ξ j)) ∧
        (∀ k, lam k ∈ Set.Icc (0 : ℝ) 1) ∧ IsMarginalConstraints ξ lam ∧
        multilinearEval (fun k ↦ fig1Table (fig1Grid.vertex k)) lam = z) ↔
      (∃ (ξ : Fin 2 → Fin 2 → ℝ) (lam : MultiIdx (fun _ : Fin 2 ↦ 1) → ℝ),
        (∀ j, IsGridWeights (fig1Grid.axis j) (x j) (ξ j)) ∧
        (∀ k, lam k ∈ Set.Icc (0 : ℝ) 1) ∧ IsMarginalConstraints ξ lam ∧
        multilinearEval (fun k ↦ fig1Grid.vertex k 0 * fig1Grid.vertex k 1) lam = w) :=
    exists_congr fun ξ ↦ exists_congr fun lam ↦ and_congr_right fun hξ ↦
      and_congr_right fun _ ↦ and_congr_right fun hmarg ↦ by
        rw [multilinearEval_fig1Table_eq hξ hmarg]; dsimp [w]
        constructor <;> intro h <;> linarith
  rw [hw_equiv, ← isMcCormickOn_iff_exists_marginal fig1Grid]
  simp only [fig1Grid_axis, fig1Axis_point_zero, fig1Axis_point_one, isMcCormickOn_iff]
  refine ⟨fun ⟨_, h1, h2, h3, h4⟩ ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · dsimp [w] at h1 h2 h3 h4
    refine ⟨?_, ?_⟩
    · rcases le_total 0 (x 0 + x 1 - 3) with h | h
      · rw [abs_of_nonneg h]; linarith
      · rw [abs_of_nonpos h]; linarith
    · rcases le_total 0 (x 0 - x 1) with h | h
      · rw [abs_of_nonneg h]; linarith
      · rw [abs_of_nonpos h]; linarith
  · refine ⟨hx, ?_, ?_, ?_, ?_⟩ <;> dsimp [w]
    · linarith [neg_le_abs (x 0 + x 1 - 3)]
    · linarith [le_abs_self (x 0 + x 1 - 3)]
    · linarith [le_abs_self (x 0 - x 1)]
    · linarith [neg_le_abs (x 0 - x 1)]

/-- Concrete non-degenerate `MultilinearMINLP` instance on `fig1Grid` with `X = fig1Grid.box`
and four linear constraints restricting `x` to `[4 / 3, 5 / 3] × [4 / 3, 5 / 3]`. -/
noncomputable def fig1GapMINLP : MultilinearMINLP 2 (fun _ ↦ 1) 4 0 where
  grid := fig1Grid
  X := fig1Grid.box
  objFunc := fig1Table
  objBin := Fin.elim0
  constrFunc := fun | 0 => (· 0) | 1 => (-· 0) | 2 => (· 1) | 3 => (-· 1)
  constrBin _ := Fin.elim0
  rhs := ![5 / 3, -(4 / 3), 5 / 3, -(4 / 3)]

/-- All grid vertices of `fig1GapMINLP` belong to its continuous domain `X`. -/
theorem fig1GapMINLP_hasGridInDomain : fig1GapMINLP.HasGridInDomain := by
  rw [MultilinearMINLP.hasGridInDomain_iff]
  intro x hx; rcases RectGrid.mem_gridPoints_iff.mp hx with ⟨k, rfl⟩
  exact fig1Grid.vertex_mem_box k

/-- The continuous domain `fig1GapMINLP.X` is closed in `Fin 2 → ℝ`. -/
theorem isClosed_fig1GapMINLP_X : IsClosed fig1GapMINLP.X := by
  have heq : fig1GapMINLP.X = ⋂ j : Fin 2, (fun x : Fin 2 → ℝ ↦ x j) ⁻¹'
      Set.Icc (fig1Grid.axis j).minPoint (fig1Grid.axis j).maxPoint := by
    ext x; simp [fig1GapMINLP, RectGrid.mem_box_iff]
  exact heq ▸ isClosed_iInter fun j ↦ isClosed_Icc.preimage (continuous_apply j)

private lemma fig1GapMINLP_constr_iff {ξ : Fin 2 → Fin 2 → ℝ}
    {lam : MultiIdx (fun _ : Fin 2 ↦ 1) → ℝ} (hmarg : IsMarginalConstraints ξ lam) :
    (∀ i : Fin 4,
      multilinearEval (fun k ↦ fig1GapMINLP.constrFunc i (fig1GapMINLP.grid.vertex k)) lam +
        ∑ l : Fin 0, fig1GapMINLP.constrBin i l * Fin.elim0 l ≤ fig1GapMINLP.rhs i) ↔
    (fig1GapMINLP.coordOfWeights ξ 0 ∈ Set.Icc (4 / 3 : ℝ) (5 / 3) ∧
      fig1GapMINLP.coordOfWeights ξ 1 ∈ Set.Icc (4 / 3 : ℝ) (5 / 3)) := by
  have hc (j : Fin 2) : multilinearEval (fun k ↦ fig1Grid.vertex k j) lam =
      fig1GapMINLP.coordOfWeights ξ j := by
    rw [multilinearEval_coord_of_marginal fig1Grid hmarg j, MultilinearMINLP.coordOfWeights_apply]
    rfl
  have hneg (j : Fin 2) : multilinearEval (fun k ↦ -fig1Grid.vertex k j) lam =
      -fig1GapMINLP.coordOfWeights ξ j := by
    rw [← hc j, multilinearEval_apply, multilinearEval_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h0 h1 h2 h3
    change multilinearEval (fun k ↦ fig1Grid.vertex k 0) lam ≤ 5 / 3 at h0
    change multilinearEval (fun k ↦ -fig1Grid.vertex k 0) lam ≤ -(4 / 3) at h1
    change multilinearEval (fun k ↦ fig1Grid.vertex k 1) lam ≤ 5 / 3 at h2
    change multilinearEval (fun k ↦ -fig1Grid.vertex k 1) lam ≤ -(4 / 3) at h3
    rw [hc 0] at h0; rw [hneg 0] at h1; rw [hc 1] at h2; rw [hneg 1] at h3
    exact ⟨⟨by linarith, h0⟩, ⟨by linarith, h2⟩⟩
  · rintro ⟨⟨h0lo, h0hi⟩, ⟨h1lo, h1hi⟩⟩ i
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    fin_cases i
    · change multilinearEval (fun k ↦ fig1Grid.vertex k 0) lam ≤ 5 / 3; rw [hc 0]; exact h0hi
    · change multilinearEval (fun k ↦ -fig1Grid.vertex k 0) lam ≤ -(4 / 3); rw [hneg 0]; linarith
    · change multilinearEval (fun k ↦ fig1Grid.vertex k 1) lam ≤ 5 / 3; rw [hc 1]; exact h1hi
    · change multilinearEval (fun k ↦ -fig1Grid.vertex k 1) lam ≤ -(4 / 3); rw [hneg 1]; linarith

private lemma mem_fig1GapMINLP_of_mem_subbox {x : Fin 2 → ℝ}
    (hx0 : x 0 ∈ Set.Icc (4 / 3 : ℝ) (5 / 3)) (hx1 : x 1 ∈ Set.Icc (4 / 3 : ℝ) (5 / 3)) :
    x ∈ fig1Grid.box ∧
      (fig1GapMINLP.weightsOfCoord x, Fin.elim0) ∈ fig1GapMINLP.minlpFeasibleSet := by
  have hx_box : x ∈ fig1Grid.box := fig1Grid_mem_box_iff.mpr
    ⟨⟨by linarith [hx0.1], by linarith [hx0.2]⟩, ⟨by linarith [hx1.1], by linarith [hx1.2]⟩⟩
  refine ⟨hx_box, (fig1GapMINLP.mem_minlpFeasibleSet_iff).mpr
    (MultilinearMINLP.OrigFeasible.minlpFeasible_weightsOfCoord ?_ hx_box).1⟩
  rw [MultilinearMINLP.origFeasible_iff]
  refine ⟨hx_box, isBinaryVec_iff.mpr fun i ↦ Fin.elim0 i, fun i ↦ ?_⟩
  have hw (j : Fin 2) := isGridWeights_gridWeights (fig1Grid.axis j)
    (RectGrid.mem_box_iff.mp hx_box j)
  have hm := isMarginalConstraints_prodWeights (fun j ↦ (hw j).sum_eq_one)
  rw [multilinearInterp_def]
  refine (fig1GapMINLP_constr_iff hm).mpr ?_ i
  let w := fig1GapMINLP.weightsOfCoord x
  change fig1GapMINLP.coordOfWeights w 0 ∈ Set.Icc (4 / 3) (5 / 3) ∧
    fig1GapMINLP.coordOfWeights w 1 ∈ Set.Icc (4 / 3) (5 / 3)
  rw [fig1GapMINLP.coordOfWeights_weightsOfCoord hx_box]
  exact ⟨hx0, hx1⟩

/-- Nonemptiness of the `MINLP` feasible region of `fig1GapMINLP`. -/
theorem fig1GapMINLP_minlpFeasibleSet_nonempty : (fig1GapMINLP.minlpFeasibleSet).Nonempty :=
  ⟨_, (mem_fig1GapMINLP_of_mem_subbox (x := ![3 / 2, 3 / 2])
    (by simp; norm_num) (by simp; norm_num)).2⟩

/-- Exact optimal value `(1 / 2 : EReal)` of the `MILP` relaxation on `fig1GapMINLP`. -/
theorem fig1GapMINLP_erealMilpOpt : fig1GapMINLP.erealMilpOpt = ((1 / 2 : ℝ) : EReal) := by
  let x₀ : Fin 2 → ℝ := ![3 / 2, 3 / 2]
  have hx₀ : x₀ ∈ fig1Grid.box :=
    (mem_fig1GapMINLP_of_mem_subbox (x := x₀) (by simp [x₀]; norm_num) (by simp [x₀]; norm_num)).1
  obtain ⟨ξ₀, lam₀, hξ₀, hlam₀, hmarg₀, heval₀⟩ :=
    (fig1_marginalRelaxation_iff (z := 1 / 2) hx₀).mpr (by dsimp [x₀]; norm_num)
  have hcoord₀ : fig1GapMINLP.coordOfWeights ξ₀ = x₀ :=
    funext fun j ↦ (fig1GapMINLP.coordOfWeights_apply ξ₀ j).trans (hξ₀ j).sum_mul_point
  have hmem₀ : (ξ₀, lam₀, Fin.elim0) ∈ fig1GapMINLP.milpFeasibleSet := by
    rw [MultilinearMINLP.mem_milpFeasibleSet_iff, MultilinearMINLP.milpFeasible_iff]
    refine ⟨fun j ↦ ⟨(hξ₀ j).sum_eq_one, (hξ₀ j).isSOS2⟩, hlam₀, hmarg₀, hcoord₀ ▸ hx₀,
      isBinaryVec_iff.mpr fun i ↦ Fin.elim0 i, (fig1GapMINLP_constr_iff hmarg₀).mpr ?_⟩
    rw [hcoord₀]; dsimp [x₀]; constructor <;> constructor <;> norm_num
  rw [MultilinearMINLP.erealMilpOpt_def]
  refine le_antisymm ?_ (le_erealInf fun ⟨ξ, lam, y⟩ hmem ↦ ?_)
  · have hobj₀ : fig1GapMINLP.interpObj lam₀ Fin.elim0 = 1 / 2 := by
      rw [MultilinearMINLP.interpObj_apply]; simpa [fig1GapMINLP] using heval₀
    exact hobj₀ ▸ erealInf_le hmem₀
  · rw [MultilinearMINLP.mem_milpFeasibleSet_iff, MultilinearMINLP.milpFeasible_iff] at hmem
    obtain rfl : y = Fin.elim0 := funext fun i ↦ Fin.elim0 i
    have hsum1 : ∑ k : MultiIdx (fun _ : Fin 2 ↦ 1), lam k = 1 :=
      hmem.2.2.1.sum_lam_eq_one (by decide) (fun j ↦ (hmem.1 j).1)
    refine EReal.coe_le_coe_iff.mpr ?_
    rw [MultilinearMINLP.interpObj_apply]
    simp only [fig1GapMINLP, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact (multilinearEval_mem_Icc (fun k ↦ fig1Table (fig1Grid.vertex k)) lam
      (fun k ↦ (hmem.2.1 k).1) hsum1 (lo := 1 / 2) (hi := 2) (fun k ↦ by
        rw [fig1Table_apply]; split_ifs <;> constructor <;> norm_num)).1

/-- Exact optimal value `(7 / 6 : EReal)` of the `MINLP` formulation on `fig1GapMINLP`. -/
theorem fig1GapMINLP_erealMinlpOpt : fig1GapMINLP.erealMinlpOpt = ((7 / 6 : ℝ) : EReal) := by
  let x_opt : Fin 2 → ℝ := ![4 / 3, 5 / 3]
  obtain ⟨hx_box, hmem_opt⟩ := mem_fig1GapMINLP_of_mem_subbox (x := x_opt)
    (by simp [x_opt]; norm_num) (by simp [x_opt]; norm_num)
  rw [MultilinearMINLP.erealMinlpOpt_def]
  refine le_antisymm ?_ (le_erealInf fun ⟨ξ, y⟩ hmem ↦ ?_)
  · have hobj_opt :
        fig1GapMINLP.interpObj (prodWeights (fig1GapMINLP.weightsOfCoord x_opt)) Fin.elim0 =
          7 / 6 := by
      rw [fig1GapMINLP.interpObj_prodWeights_weightsOfCoord, MultilinearMINLP.origObj_apply]
      simp only [fig1GapMINLP, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      rw [multilinearInterp_fig1 hx_box]; dsimp [x_opt]; norm_num
    exact hobj_opt ▸ erealInf_le hmem_opt
  · obtain rfl : y = Fin.elim0 := funext fun i ↦ Fin.elim0 i
    rw [MultilinearMINLP.mem_minlpFeasibleSet_iff] at hmem
    have hobj : fig1GapMINLP.interpObj (prodWeights ξ) Fin.elim0 =
        8 - (9 / 2) * fig1GapMINLP.coordOfWeights ξ 0 -
          (9 / 2) * fig1GapMINLP.coordOfWeights ξ 1 +
          3 * fig1GapMINLP.coordOfWeights ξ 0 * fig1GapMINLP.coordOfWeights ξ 1 := by
      rw [hmem.interpObj_eq_origObj, MultilinearMINLP.origObj_apply]
      simp only [fig1GapMINLP, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      exact multilinearInterp_fig1 hmem.coordOfWeights_mem_box
    rw [MultilinearMINLP.minlpFeasible_iff] at hmem
    have hm := isMarginalConstraints_prodWeights (fun j ↦ (hmem.1 j).2.1)
    rcases (fig1GapMINLP_constr_iff hm).mp hmem.2.2.2 with ⟨⟨h0lo, h0hi⟩, ⟨h1lo, h1hi⟩⟩
    refine EReal.coe_le_coe_iff.mpr ?_; rw [hobj]
    nlinarith [mul_nonneg (sub_nonneg.mpr h0lo) (sub_nonneg.mpr h1hi),
      mul_nonneg (sub_nonneg.mpr h0hi) (sub_nonneg.mpr h1lo)]

/-- Strict relaxation gap on `fig1GapMINLP`: `erealMilpOpt = 1 / 2 < 7 / 6 = erealMinlpOpt`. -/
theorem fig1GapMINLP_strict_relaxation_gap :
    fig1GapMINLP.erealMilpOpt < fig1GapMINLP.erealMinlpOpt ∧
      ((1 / 2 : ℝ) : EReal) < fig1GapMINLP.erealMinlpOpt := by
  rw [fig1GapMINLP_erealMilpOpt, fig1GapMINLP_erealMinlpOpt]
  have hlt : ((1 / 2 : ℝ) : EReal) < ((7 / 6 : ℝ) : EReal) :=
    EReal.coe_lt_coe_iff.mpr (by norm_num)
  exact ⟨hlt, hlt⟩

end FiguresAndStrictGap

/-! ### 5. Sharpness counterexamples (`n = 0`, `m ≥ 1`, and diagonal quadratic terms) -/

section SharpnessCounterexamples

private lemma convex_rectGrid_box {n : ℕ} {dims : Fin n → ℕ} (G : RectGrid n dims) :
    Convex ℝ G.box := by
  rintro x hx y hy a b ha hb hab
  rw [RectGrid.mem_box_iff] at hx hy ⊢
  intro j
  exact convex_Icc ((G.axis j).minPoint) ((G.axis j).maxPoint) (hx j) (hy j) ha hb hab

private lemma isSOS2Selector_two_ones :
    IsSOS2Selector (fun _ : Fin 2 ↦ (![1, 1] : Fin 2 → ℝ)) := by
  rw [isSOS2Selector_iff]
  refine fun j ↦ ⟨fun i ↦ ?_, isSOS2_iff.mpr fun k₁ k₂ _ _ ↦ by omega⟩
  fin_cases i
  · exact isBinary_one
  · exact isBinary_one

/-- Sharpness of `0 < n`: when `n = 0`, marginal constraints are vacuous, so
`marginalCellRelaxation` allows `lam = 0` while every point in
`convexHull ℝ (multilinearCellGraph dims ζ₀)` has `lam = 1`. -/
theorem convexHull_multilinearCellGraph_ne_marginalCellRelaxation_zero
    (dims : Fin 0 → ℕ) (ζ₀ : ∀ j : Fin 0, Fin (dims j + 1) → ℝ) :
    convexHull ℝ (multilinearCellGraph dims ζ₀) ≠ marginalCellRelaxation dims ζ₀ := by
  intro heq
  let S : Set ((∀ j : Fin 0, Fin (dims j + 1) → ℝ) × (MultiIdx dims → ℝ)) :=
    {p | ∀ k : MultiIdx dims, p.2 k = 1}
  have hconv : Convex ℝ S := by
    rintro p₁ hp₁ p₂ hp₂ a b _ _ hab k
    change a * p₁.2 k + b * p₂.2 k = 1
    rw [hp₁ k, hp₂ k]
    linarith
  have hsub : multilinearCellGraph dims ζ₀ ⊆ S := by
    rintro ⟨ξ, lam⟩ hmem k
    rw [mem_multilinearCellGraph_iff] at hmem
    rw [hmem.2, prodWeights_apply]
    exact Finset.prod_empty
  let ξ₀ : ∀ j : Fin 0, Fin (dims j + 1) → ℝ := fun j ↦ Fin.elim0 j
  have hmem0 : (ξ₀, fun _ : MultiIdx dims ↦ (0 : ℝ)) ∈ marginalCellRelaxation dims ζ₀ := by
    rw [mem_marginalCellRelaxation_iff]
    refine ⟨fun j ↦ Fin.elim0 j, fun _ ↦ ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [isMarginalConstraints_iff]
    intro j; exact Fin.elim0 j
  have h10 : (0 : ℝ) = 1 :=
    convexHull_min hsub hconv (heq ▸ hmem0) (fun j ↦ Fin.elim0 j)
  norm_num at h10

/-- Failure of problem-level fixed-subproblem convex-hull equality when `m ≥ 1` on
`fig1GapMINLP` (`m = 4`, `Convex ℝ X`, `HasGridInDomain`): for the unique cell selector
`ζ₀ = fun _ ↦ ![1, 1]` and `y₀ = Fin.elim0`, the convex hull of the lifted `MINLP` subproblem is
strictly contained in `fig1GapMINLP.fixedMilpSet ζ₀ y₀`. -/
theorem fig1GapMINLP_convexHull_fixedMinlpSet_ne_fixedMilpSet :
    let ζ₀ : ∀ _ : Fin 2, Fin 2 → ℝ := fun _ ↦ ![1, 1]
    let y₀ : Fin 0 → ℝ := Fin.elim0
    Convex ℝ fig1GapMINLP.X ∧ IsSOS2Selector ζ₀ ∧ IsBinaryVec y₀ ∧
      fig1GapMINLP.HasGridInDomain ∧
      convexHull ℝ ((fun q ↦ (q.1, prodWeights q.1, q.2)) '' fig1GapMINLP.fixedMinlpSet ζ₀ y₀) ≠
        fig1GapMINLP.fixedMilpSet ζ₀ y₀ := by
  dsimp only
  refine ⟨convex_rectGrid_box fig1Grid, isSOS2Selector_two_ones,
    isBinaryVec_iff.mpr fun i ↦ Fin.elim0 i, fig1GapMINLP_hasGridInDomain, fun heq ↦ ?_⟩
  let x₀ : Fin 2 → ℝ := ![3 / 2, 3 / 2]
  have hx₀ : x₀ ∈ fig1Grid.box :=
    (mem_fig1GapMINLP_of_mem_subbox (x := x₀) (by simp [x₀]; norm_num)
      (by simp [x₀]; norm_num)).1
  obtain ⟨ξ₀, lam₀, hξ₀, hlam₀, hmarg₀, heval₀⟩ :=
    (fig1_marginalRelaxation_iff (z := 1 / 2) hx₀).mpr (by dsimp [x₀]; norm_num)
  have hcoord₀ : fig1GapMINLP.coordOfWeights ξ₀ = x₀ :=
    funext fun j ↦ (fig1GapMINLP.coordOfWeights_apply ξ₀ j).trans (hξ₀ j).sum_mul_point
  have hmilp₀ : fig1GapMINLP.MilpFeasible ξ₀ lam₀ Fin.elim0 := by
    rw [MultilinearMINLP.milpFeasible_iff]
    refine ⟨fun j ↦ ⟨(hξ₀ j).sum_eq_one, (hξ₀ j).isSOS2⟩, hlam₀, hmarg₀, hcoord₀ ▸ hx₀,
      isBinaryVec_iff.mpr fun i ↦ Fin.elim0 i, (fig1GapMINLP_constr_iff hmarg₀).mpr ?_⟩
    rw [hcoord₀]; dsimp [x₀]; constructor <;> constructor <;> norm_num
  have hmem_fix : (ξ₀, lam₀, Fin.elim0) ∈
      fig1GapMINLP.fixedMilpSet (fun _ ↦ ![1, 1]) Fin.elim0 := by
    rw [MultilinearMINLP.mem_fixedMilpSet_iff]
    refine ⟨hmilp₀, rfl, fun j i ↦ ?_⟩
    fin_cases i
    · exact (hmilp₀.isUnitIntervalVec_xi j 0).2
    · exact (hmilp₀.isUnitIntervalVec_xi j 1).2
  let S : Set ((∀ _ : Fin 2, Fin 2 → ℝ) × (MultiIdx (fun _ : Fin 2 ↦ 1) → ℝ) ×
      (Fin 0 → ℝ)) := {q | (7 / 6 : ℝ) ≤ fig1GapMINLP.interpObj q.2.1 q.2.2}
  have hconv : Convex ℝ S := by
    rintro q₁ hq₁ q₂ hq₂ a b ha hb hab
    change (7 / 6 : ℝ) ≤ fig1GapMINLP.interpObj (a • q₁.2.1 + b • q₂.2.1) (a • q₁.2.2 + b • q₂.2.2)
    have hlin : fig1GapMINLP.interpObj (a • q₁.2.1 + b • q₂.2.1) (a • q₁.2.2 + b • q₂.2.2) =
        a * fig1GapMINLP.interpObj q₁.2.1 q₁.2.2 +
          b * fig1GapMINLP.interpObj q₂.2.1 q₂.2.2 := by
      simp only [MultilinearMINLP.interpObj_apply, multilinearEval_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    change (7 / 6 : ℝ) ≤ fig1GapMINLP.interpObj q₁.2.1 q₁.2.2 at hq₁
    change (7 / 6 : ℝ) ≤ fig1GapMINLP.interpObj q₂.2.1 q₂.2.2 at hq₂
    rw [hlin]
    nlinarith
  have hsub : ((fun q ↦ (q.1, prodWeights q.1, q.2)) ''
      fig1GapMINLP.fixedMinlpSet (fun _ ↦ ![1, 1]) Fin.elim0) ⊆ S := by
    rintro _ ⟨⟨ξ, y⟩, hmem, rfl⟩
    have hminlp : (ξ, y) ∈ fig1GapMINLP.minlpFeasibleSet :=
      fig1GapMINLP.mem_minlpFeasibleSet_iff.mpr (fig1GapMINLP.mem_fixedMinlpSet_iff.mp hmem).1
    have hle := erealInf_le (obj := fun q ↦ fig1GapMINLP.interpObj (prodWeights q.1) q.2) hminlp
    rw [← MultilinearMINLP.erealMinlpOpt_def, fig1GapMINLP_erealMinlpOpt] at hle
    exact EReal.coe_le_coe_iff.mp hle
  have hge : (7 / 6 : ℝ) ≤ fig1GapMINLP.interpObj lam₀ Fin.elim0 :=
    convexHull_min hsub hconv (heq ▸ hmem_fix)
  have hobj₀ : fig1GapMINLP.interpObj lam₀ Fin.elim0 = 1 / 2 := by
    rw [MultilinearMINLP.interpObj_apply]; simpa [fig1GapMINLP] using heval₀
  linarith

/-- Minimal single-constraint (`m = 1`) `MultilinearMINLP` instance on `fig1Grid` with
`X = fig1Grid.box` and constraint value `-1` at `(1, 1)`, `1` at `(2, 2)`, and `2` at `(1, 2)` and
`(2, 1)`. -/
noncomputable def oneConstrGapMINLP : MultilinearMINLP 2 (fun _ ↦ 1) 1 0 where
  grid := fig1Grid
  X := fig1Grid.box
  objFunc := fun _ ↦ 0
  objBin := Fin.elim0
  constrFunc := fun _ z ↦
    if z 0 = 1 ∧ z 1 = 1 then -1 else if z 0 = 2 ∧ z 1 = 2 then 1 else 2
  constrBin _ := Fin.elim0
  rhs := ![0]

/-- Minimal `m = 1` sharpness counterexample: even with `m = 1`, `n = 2`, `p = 0`,
`Convex ℝ oneConstrGapMINLP.X`, and `oneConstrGapMINLP.HasGridInDomain`,
`convexHull ℝ (lifted fixedMinlpSet)` is strictly contained in `fixedMilpSet`. -/
theorem oneConstrGapMINLP_convexHull_fixedMinlpSet_ne_fixedMilpSet :
    let ζ₀ : ∀ _ : Fin 2, Fin 2 → ℝ := fun _ ↦ ![1, 1]
    let y₀ : Fin 0 → ℝ := Fin.elim0
    Convex ℝ oneConstrGapMINLP.X ∧ IsSOS2Selector ζ₀ ∧ IsBinaryVec y₀ ∧
      oneConstrGapMINLP.HasGridInDomain ∧
      convexHull ℝ ((fun q ↦ (q.1, prodWeights q.1, q.2)) ''
          oneConstrGapMINLP.fixedMinlpSet ζ₀ y₀) ≠
        oneConstrGapMINLP.fixedMilpSet ζ₀ y₀ := by
  classical
  dsimp only
  have hdom : oneConstrGapMINLP.HasGridInDomain := by
    rw [MultilinearMINLP.hasGridInDomain_iff]
    intro x hx; rcases RectGrid.mem_gridPoints_iff.mp hx with ⟨k, rfl⟩
    exact fig1Grid.vertex_mem_box k
  refine ⟨convex_rectGrid_box fig1Grid, isSOS2Selector_two_ones,
    isBinaryVec_iff.mpr fun i ↦ Fin.elim0 i, hdom, fun heq ↦ ?_⟩
  let k00 : MultiIdx (fun _ : Fin 2 ↦ 1) := ![0, 0]
  let k01 : MultiIdx (fun _ : Fin 2 ↦ 1) := ![0, 1]
  let k10 : MultiIdx (fun _ : Fin 2 ↦ 1) := ![1, 0]
  let k11 : MultiIdx (fun _ : Fin 2 ↦ 1) := ![1, 1]
  have hk_all (k : MultiIdx (fun _ : Fin 2 ↦ 1)) :
      k = k00 ∨ k = k01 ∨ k = k10 ∨ k = k11 := by
    have h0 : k 0 = 0 ∨ k 0 = 1 := by
      simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]; omega
    have h1 : k 1 = 0 ∨ k 1 = 1 := by
      simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]; omega
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · left; ext j; fin_cases j <;> simp [k00, h0, h1]
    · right; left; ext j; fin_cases j <;> simp [k01, h0, h1]
    · right; right; left; ext j; fin_cases j <;> simp [k10, h0, h1]
    · right; right; right; ext j; fin_cases j <;> simp [k11, h0, h1]
  have hsum_lam (f : MultiIdx (fun _ : Fin 2 ↦ 1) → ℝ) :
      ∑ k : MultiIdx (fun _ : Fin 2 ↦ 1), f k = f k00 + f k01 + f k10 + f k11 := by
    have huniv : (Finset.univ : Finset (MultiIdx (fun _ : Fin 2 ↦ 1))) = {k00, k01, k10, k11} := by
      ext k; simp [hk_all k]
    have hne01 : k00 ≠ k01 := fun h ↦ Fin.zero_ne_one (congrFun h 1)
    have hne02 : k00 ≠ k10 := fun h ↦ Fin.zero_ne_one (congrFun h 0)
    have hne03 : k00 ≠ k11 := fun h ↦ Fin.zero_ne_one (congrFun h 0)
    have hne12 : k01 ≠ k10 := fun h ↦ Fin.zero_ne_one (congrFun h 0)
    have hne13 : k01 ≠ k11 := fun h ↦ Fin.zero_ne_one (congrFun h 0)
    have hne23 : k10 ≠ k11 := fun h ↦ Fin.zero_ne_one (congrFun h 1)
    rw [huniv, Finset.sum_insert (by simp [hne01, hne02, hne03]),
      Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_pair hne23]
    ring
  have hcf00 : oneConstrGapMINLP.constrFunc 0 (oneConstrGapMINLP.grid.vertex k00) = -1 := by
    dsimp [oneConstrGapMINLP, k00]; simp [RectGrid.vertex_apply]
  have hcf01 : oneConstrGapMINLP.constrFunc 0 (oneConstrGapMINLP.grid.vertex k01) = 2 := by
    dsimp [oneConstrGapMINLP, k01]; norm_num [RectGrid.vertex_apply]
  have hcf10 : oneConstrGapMINLP.constrFunc 0 (oneConstrGapMINLP.grid.vertex k10) = 2 := by
    dsimp [oneConstrGapMINLP, k10]; norm_num [RectGrid.vertex_apply]
  have hcf11 : oneConstrGapMINLP.constrFunc 0 (oneConstrGapMINLP.grid.vertex k11) = 1 := by
    dsimp [oneConstrGapMINLP, k11]; norm_num [RectGrid.vertex_apply]
  let ξ₀ : ∀ _ : Fin 2, Fin 2 → ℝ := fun _ ↦ ![1 / 2, 1 / 2]
  let lam₀ : MultiIdx (fun _ : Fin 2 ↦ 1) → ℝ := fun k ↦ if k = k00 ∨ k = k11 then 1 / 2 else 0
  have hlam₀00 : lam₀ k00 = 1 / 2 := by simp [lam₀]
  have hlam₀11 : lam₀ k11 = 1 / 2 := by simp [lam₀]
  have hlam₀01 : lam₀ k01 = 0 := by
    have h1 : k01 ≠ k00 := fun h ↦ Fin.zero_ne_one.symm (congrFun h 1)
    have h2 : k01 ≠ k11 := fun h ↦ Fin.zero_ne_one (congrFun h 0)
    simp [lam₀, h1, h2]
  have hlam₀10 : lam₀ k10 = 0 := by
    have h1 : k10 ≠ k00 := fun h ↦ Fin.zero_ne_one.symm (congrFun h 0)
    have h2 : k10 ≠ k11 := fun h ↦ Fin.zero_ne_one (congrFun h 1)
    simp [lam₀, h1, h2]
  have hmarg₀ : IsMarginalConstraints ξ₀ lam₀ := by
    rw [isMarginalConstraints_iff]
    intro j i
    have hfilt (P : MultiIdx (fun _ : Fin 2 ↦ 1) → Prop) [DecidablePred P] :
        (∑ k ∈ Finset.univ.filter P, lam₀ k) =
          (if P k00 then lam₀ k00 else 0) + (if P k01 then lam₀ k01 else 0) +
            (if P k10 then lam₀ k10 else 0) + (if P k11 then lam₀ k11 else 0) := by
      rw [Finset.sum_filter]; exact hsum_lam (fun k ↦ if P k then lam₀ k else 0)
    rw [hfilt, hlam₀00, hlam₀01, hlam₀10, hlam₀11]
    fin_cases j <;> fin_cases i <;> simp [ξ₀, k00, k01, k10, k11]
  have hmilp₀ : (ξ₀, lam₀, Fin.elim0) ∈
      oneConstrGapMINLP.fixedMilpSet (fun _ ↦ ![1, 1]) Fin.elim0 := by
    rw [MultilinearMINLP.mem_fixedMilpSet_iff, MultilinearMINLP.milpFeasible_iff]
    refine ⟨⟨fun j ↦ ⟨by rw [Fin.sum_univ_two]; dsimp [ξ₀]; norm_num,
        isSOS2_iff.mpr fun k₁ k₂ _ _ ↦ by omega⟩,
      fun k ↦ by dsimp [lam₀]; split_ifs <;> constructor <;> norm_num, hmarg₀, ?_,
      isBinaryVec_iff.mpr fun i ↦ Fin.elim0 i, fun i ↦ ?_⟩, rfl, fun j i ↦ ?_⟩
    · change oneConstrGapMINLP.coordOfWeights ξ₀ ∈ fig1Grid.box
      rw [RectGrid.mem_box_iff]
      intro j
      rw [MultilinearMINLP.coordOfWeights_apply, Fin.sum_univ_two]
      change (1 / 2 : ℝ) * 1 + (1 / 2) * 2 ∈ Set.Icc (fig1Axis.minPoint) (fig1Axis.maxPoint)
      rw [BreakpointGrid.minPoint_def, BreakpointGrid.maxPoint_def, Fin.last]
      simp [fig1Axis]; norm_num
    · fin_cases i
      rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero, multilinearEval_apply, hsum_lam]
      change lam₀ k00 * oneConstrGapMINLP.constrFunc 0 (oneConstrGapMINLP.grid.vertex k00) +
          lam₀ k01 * oneConstrGapMINLP.constrFunc 0 (oneConstrGapMINLP.grid.vertex k01) +
          lam₀ k10 * oneConstrGapMINLP.constrFunc 0 (oneConstrGapMINLP.grid.vertex k10) +
          lam₀ k11 * oneConstrGapMINLP.constrFunc 0 (oneConstrGapMINLP.grid.vertex k11) ≤
        oneConstrGapMINLP.rhs 0
      rw [hcf00, hcf01, hcf10, hcf11, hlam₀00, hlam₀01, hlam₀10, hlam₀11]
      dsimp [oneConstrGapMINLP]; norm_num
    · fin_cases i <;> dsimp [ξ₀] <;> norm_num
  let S : Set ((∀ _ : Fin 2, Fin 2 → ℝ) × (MultiIdx (fun _ : Fin 2 ↦ 1) → ℝ) ×
      (Fin 0 → ℝ)) := {q | q.2.1 k11 ≤ q.2.1 k01 + q.2.1 k10}
  have hconv : Convex ℝ S := by
    rintro q₁ hq₁ q₂ hq₂ a b ha hb hab
    change (a • q₁.2.1 + b • q₂.2.1) k11 ≤
      (a • q₁.2.1 + b • q₂.2.1) k01 + (a • q₁.2.1 + b • q₂.2.1) k10
    change q₁.2.1 k11 ≤ q₁.2.1 k01 + q₁.2.1 k10 at hq₁
    change q₂.2.1 k11 ≤ q₂.2.1 k01 + q₂.2.1 k10 at hq₂
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith
  have hsub : ((fun q ↦ (q.1, prodWeights q.1, q.2)) ''
      oneConstrGapMINLP.fixedMinlpSet (fun _ ↦ ![1, 1]) Fin.elim0) ⊆ S := by
    rintro _ ⟨⟨ξ, y⟩, hmem, rfl⟩
    rw [MultilinearMINLP.mem_fixedMinlpSet_iff, MultilinearMINLP.minlpFeasible_iff] at hmem
    rcases hmem with ⟨⟨hξ, _, _, hcon⟩, _, _⟩
    have ha0 : 0 ≤ ξ 0 1 := (hξ 0).1 1
    have hb0 : 0 ≤ ξ 1 1 := (hξ 1).1 1
    have hs0 : ξ 0 0 + ξ 0 1 = 1 := Fin.sum_univ_two (ξ 0) ▸ (hξ 0).2.1
    have hs1 : ξ 1 0 + ξ 1 1 = 1 := Fin.sum_univ_two (ξ 1) ▸ (hξ 1).2.1
    have ha1 : ξ 0 1 ≤ 1 := by linarith [(hξ 0).1 0]
    have hb1 : ξ 1 1 ≤ 1 := by linarith [(hξ 1).1 0]
    have hc0 := hcon 0
    rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero, multilinearEval_apply, hsum_lam] at hc0
    change prodWeights ξ k00 * oneConstrGapMINLP.constrFunc 0 (oneConstrGapMINLP.grid.vertex k00) +
        prodWeights ξ k01 * oneConstrGapMINLP.constrFunc 0 (oneConstrGapMINLP.grid.vertex k01) +
        prodWeights ξ k10 * oneConstrGapMINLP.constrFunc 0 (oneConstrGapMINLP.grid.vertex k10) +
        prodWeights ξ k11 * oneConstrGapMINLP.constrFunc 0 (oneConstrGapMINLP.grid.vertex k11) ≤
      oneConstrGapMINLP.rhs 0 at hc0
    rw [hcf00, hcf01, hcf10, hcf11] at hc0
    have h00 : ξ 0 0 = 1 - ξ 0 1 := by linarith
    have h10 : ξ 1 0 = 1 - ξ 1 1 := by linarith
    have hpw00 : prodWeights ξ k00 = (1 - ξ 0 1) * (1 - ξ 1 1) := by
      rw [prodWeights_apply, Fin.prod_univ_two]
      change ξ 0 0 * ξ 1 0 = (1 - ξ 0 1) * (1 - ξ 1 1)
      rw [h00, h10]
    have hpw01 : prodWeights ξ k01 = (1 - ξ 0 1) * ξ 1 1 := by
      rw [prodWeights_apply, Fin.prod_univ_two]
      change ξ 0 0 * ξ 1 1 = (1 - ξ 0 1) * ξ 1 1
      rw [h00]
    have hpw10 : prodWeights ξ k10 = ξ 0 1 * (1 - ξ 1 1) := by
      rw [prodWeights_apply, Fin.prod_univ_two]
      change ξ 0 1 * ξ 1 0 = ξ 0 1 * (1 - ξ 1 1)
      rw [h10]
    have hpw11 : prodWeights ξ k11 = ξ 0 1 * ξ 1 1 := by
      rw [prodWeights_apply, Fin.prod_univ_two]; rfl
    change prodWeights ξ k11 ≤ prodWeights ξ k01 + prodWeights ξ k10
    change _ ≤ (0 : ℝ) at hc0
    rw [hpw00, hpw01, hpw10, hpw11] at hc0
    rw [hpw01, hpw10, hpw11]
    by_cases ha : ξ 0 1 ≤ 1 / 3
    · nlinarith
    · by_cases hb : ξ 1 1 ≤ 1 / 3
      · nlinarith
      · have : 0 < 3 * ξ 0 1 + 3 * ξ 1 1 - 4 * (ξ 0 1 * ξ 1 1) - 1 := by
          have hu : 0 < ξ 0 1 - 1 / 3 := by linarith
          have hv : 0 < ξ 1 1 - 1 / 3 := by linarith
          have h53a : 0 < 5 / 3 - 2 * (ξ 1 1 - 1 / 3) := by linarith
          have h53b : 0 < 5 / 3 - 2 * (ξ 0 1 - 1 / 3) := by linarith
          nlinarith
        linarith
  have hbad : lam₀ k11 ≤ lam₀ k01 + lam₀ k10 := convexHull_min hsub hconv (heq ▸ hmilp₀)
  rw [hlam₀11, hlam₀01, hlam₀10] at hbad
  norm_num at hbad

/-- Non-exactness of multilinear interpolation on diagonal quadratic terms (`main.tex:863`): on
`fig1Grid` (`[1, 2]^2`), the multilinear interpolant of `z ↦ (z 0)^2` at `![3 / 2, 3 / 2]`
equals `5 / 2`, strictly differing from `(3 / 2)^2 = 9 / 4`. -/
theorem multilinearInterp_diagSq_ne :
    multilinearInterp fig1Grid (fun z ↦ (z 0) ^ 2) ![3 / 2, 3 / 2] = 5 / 2 ∧
      multilinearInterp fig1Grid (fun z ↦ (z 0) ^ 2) ![3 / 2, 3 / 2] ≠ (3 / 2 : ℝ) ^ 2 := by
  have hbox : (![3 / 2, 3 / 2] : Fin 2 → ℝ) ∈ fig1Grid.box :=
    (mem_fig1GapMINLP_of_mem_subbox (x := ![3 / 2, 3 / 2])
      (by simp; norm_num) (by simp; norm_num)).1
  have hlin : ∀ z : Fin 2 → ℝ, z ∈ fig1Grid.gridPoints → (z 0) ^ 2 = 3 * z 0 - 2 := by
    intro z hz
    rcases RectGrid.mem_gridPoints_iff.mp hz with ⟨k, rfl⟩
    simp only [RectGrid.vertex_apply, fig1Grid]
    have hk0 : k 0 = 0 ∨ k 0 = 1 := by
      simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]; omega
    rcases hk0 with hk0 | hk0 <;> rw [hk0] <;> norm_num [fig1Axis]
  have hcongr : multilinearInterp fig1Grid (fun z ↦ (z 0) ^ 2) ![3 / 2, 3 / 2] =
      multilinearInterp fig1Grid (fun z ↦ 3 * z 0 - 2) ![3 / 2, 3 / 2] := by
    simp only [multilinearInterp_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hlin (fig1Grid.vertex k) (RectGrid.mem_gridPoints_iff.mpr ⟨k, rfl⟩)]
  have hexact : multilinearInterp fig1Grid (fun z ↦ 3 * z 0 - 2) ![3 / 2, 3 / 2] =
      3 * (3 / 2 : ℝ) - 2 := by
    have h := multilinearInterp_of_offDiagQuad fig1Grid (-2) ![3, 0] 0 hbox
    simpa [sub_eq_add_neg, add_comm] using h
  rw [hcongr, hexact]
  constructor <;> norm_num

end SharpnessCounterexamples

attribute [nolint defsWithUnderscore]
  MultilinearMINLP.weightsOfCoord MultilinearMINLP.origBoxEquivMinlp multilinearCellGraph
  marginalCellRelaxation fig1Axis fig1Grid fig1Table fig1GapMINLP oneConstrGapMINLP

end Papers.arxiv_2502_21249
