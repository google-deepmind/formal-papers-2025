module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Leonte, Aamal Hussain, Raphael Huser,
   Francesco Belardinelli, Dario Paccagnan, "Convergence and Connectivity: Dynamics of
   Multi-Agent Q-Learning in Random Networks", arXiv:2503.10186 (v2),
   https://arxiv.org/abs/2503.10186. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2503_10186.MatrixBernstein
public import Papers.arxiv_2503_10186.MatrixTools

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.Matrix.OperatorNormSchur
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef

/-!
# Random Graph Spectral Radius Concentration for Erdős–Rényi and Stochastic Block Models

This module specializes the matrix Bernstein concentration inequality to symmetric random graphs
with independent upper-triangular Bernoulli edges and derives high-probability spectral radius
upper bounds for Erdős–Rényi (`SimpleGraph.binomialRandom`) and balanced Stochastic Block Model
(`sbmRandomGraph`) random networks.

## Main declarations

- **Independent-edge symmetric Bernoulli random graphs**:
  `Papers.arxiv_2503_10186.graphSpectralRadius`,
  `Papers.arxiv_2503_10186.graphSpectralRadius_def`,
  `Papers.arxiv_2503_10186.graphSpectralRadius_eq_adjMatrix_realSpectralRadius`,
  `Papers.arxiv_2503_10186.EdgeIdx`,
  `Papers.arxiv_2503_10186.EdgeIdx.ext`,
  `Papers.arxiv_2503_10186.IsIndepEdgeRandomGraph`,
  `Papers.arxiv_2503_10186.isIndepEdgeRandomGraph_iff`,
  `Papers.arxiv_2503_10186.indepEdgeVarianceBound`,
  `Papers.arxiv_2503_10186.indepEdgeVarianceBound_def`,
  `Papers.arxiv_2503_10186.indepEdgeVarianceBound_zero`,
  `Papers.arxiv_2503_10186.indepEdgeVarianceBound_of_pos`,
  `Papers.arxiv_2503_10186.indepEdgeVarianceBound_le_iff`,
  `Papers.arxiv_2503_10186.indepEdge_fluctuation_spectralRadius_prob`.
- **Canonical Erdős–Rényi and Stochastic Block Model measures and spectral radius bounds**:
  `Papers.arxiv_2503_10186.edgeConfigToGraph`,
  `Papers.arxiv_2503_10186.edgeConfigToGraph_adj`,
  `Papers.arxiv_2503_10186.indepEdgeMeasure`,
  `Papers.arxiv_2503_10186.isProbabilityMeasure_indepEdgeMeasure`,
  `Papers.arxiv_2503_10186.indepEdgeProbMatrix`,
  `Papers.arxiv_2503_10186.indepEdgeProbMatrix_apply`,
  `Papers.arxiv_2503_10186.isIndepEdgeRandomGraph_indepEdgeMeasure`,
  `Papers.arxiv_2503_10186.binomialRandom_eq_indepEdgeMeasure`,
  `Papers.arxiv_2503_10186.sbmEdgeProb`,
  `Papers.arxiv_2503_10186.sbmRandomGraph`,
  `Papers.arxiv_2503_10186.isProbabilityMeasure_sbmRandomGraph`,
  `Papers.arxiv_2503_10186.isIndepEdgeRandomGraph_sbmRandomGraph`,
  `Papers.arxiv_2503_10186.erSpectralRadiusBound`,
  `Papers.arxiv_2503_10186.erSpectralRadiusBound_def`,
  `Papers.arxiv_2503_10186.sbmSpectralRadiusBound`,
  `Papers.arxiv_2503_10186.sbmSpectralRadiusBound_def`,
  `Papers.arxiv_2503_10186.sbmSpectralRadiusBound_one`,
  `Papers.arxiv_2503_10186.er_spectralRadius_bound`,
  `Papers.arxiv_2503_10186.sbm_spectralRadius_bound`.

## Source correspondence

- `tex_files/appendix.tex`:
  - `\label{lemma_we_need}`: `graphSpectralRadius`, `graphSpectralRadius_def`,
    `graphSpectralRadius_eq_adjMatrix_realSpectralRadius`, `EdgeIdx`, `EdgeIdx.ext`,
    `IsIndepEdgeRandomGraph`, `isIndepEdgeRandomGraph_iff`, `indepEdgeVarianceBound`,
    `indepEdgeVarianceBound_def`, `indepEdgeVarianceBound_zero`,
    `indepEdgeVarianceBound_of_pos`, `indepEdgeVarianceBound_le_iff`,
    `indepEdge_fluctuation_spectralRadius_prob`.
- `tex_files/convergence.tex`:
  - `\label{lem::er-spectral-radius}`: `edgeConfigToGraph`, `edgeConfigToGraph_adj`,
    `indepEdgeMeasure`, `isProbabilityMeasure_indepEdgeMeasure`, `indepEdgeProbMatrix`,
    `indepEdgeProbMatrix_apply`, `isIndepEdgeRandomGraph_indepEdgeMeasure`,
    `binomialRandom_eq_indepEdgeMeasure`, `erSpectralRadiusBound`, `erSpectralRadiusBound_def`,
    `er_spectralRadius_bound`.
  - `\label{lem::sbm-spectral-radius}`: `sbmEdgeProb`, `sbmRandomGraph`,
    `isProbabilityMeasure_sbmRandomGraph`, `isIndepEdgeRandomGraph_sbmRandomGraph`,
    `sbmSpectralRadiusBound`, `sbmSpectralRadiusBound_def`, `sbmSpectralRadiusBound_one`,
    `sbm_spectralRadius_bound`.

## Formalization notes

None.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped ENNReal Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2503_10186

/-! ### 1. Independent-Edge Symmetric Bernoulli Random Graphs -/

section IndepEdgeRandomGraphs

/-- The real adjacency spectral radius of a finite simple graph `G`, defined without requiring a
`DecidableRel G.Adj` instance. -/
noncomputable def graphSpectralRadius {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ := by
  classical exact matrixSpectralRadius (G.adjMatrix ℝ)

/-- Definitional unfolding of `graphSpectralRadius`. -/
theorem graphSpectralRadius_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    graphSpectralRadius G = by classical exact matrixSpectralRadius (G.adjMatrix ℝ) :=
  rfl

/-- Compatibility of `graphSpectralRadius` with `matrixSpectralRadius (G.adjMatrix ℝ)` under any
`DecidableRel` instance. -/
@[simp, grind =]
theorem graphSpectralRadius_eq_adjMatrix_realSpectralRadius {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphSpectralRadius G = matrixSpectralRadius (G.adjMatrix ℝ) := by
  unfold graphSpectralRadius
  congr 1
  ext i j
  simp [SimpleGraph.adjMatrix_apply]

/-- Upper-triangular ordered vertex pairs `(i, j)` with `i < j` in `Fin N`, indexing the
independent undirected edge variables of a random graph on `Fin N`. -/
abbrev EdgeIdx (N : ℕ) : Type := {e : Fin N × Fin N // e.1 < e.2}

/-- Extensionality for `EdgeIdx N`. -/
@[ext]
theorem EdgeIdx.ext {N : ℕ} {e₁ e₂ : EdgeIdx N} (h₁ : e₁.1.1 = e₂.1.1) (h₂ : e₁.1.2 = e₂.1.2) :
    e₁ = e₂ :=
  Subtype.ext (Prod.ext h₁ h₂)

/-- Predicate characterizing a random simple graph `G : Ω → SimpleGraph (Fin N)` on `(Ω, μ)` with
symmetric edge-probability matrix `p : Fin N → Fin N → ℝ` (`p i i = 0`, `0 ≤ p i j ≤ 1`): the
upper-triangular edge indicators `1_{(G ω).Adj i j}` (`i < j`) are mutually independent
Bernoulli random variables with success probabilities `p i j`. -/
def IsIndepEdgeRandomGraph {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (G : Ω → SimpleGraph (Fin N)) (μ : Measure Ω) (p : Fin N → Fin N → ℝ) : Prop :=
  Measurable G ∧
  (∀ i j, p i j = p j i) ∧
  (∀ i, p i i = 0) ∧
  (∀ i j, 0 ≤ p i j ∧ p i j ≤ 1) ∧
  ProbabilityTheory.iIndepFun
    (fun (e : EdgeIdx N) ω ↦ @ite ℝ ((G ω).Adj e.1.1 e.1.2) (Classical.propDecidable _) 1 0) μ ∧
  (∀ e : EdgeIdx N, μ.real {ω | (G ω).Adj e.1.1 e.1.2} = p e.1.1 e.1.2)

/-- Definitional unfolding of `IsIndepEdgeRandomGraph`. -/
theorem isIndepEdgeRandomGraph_iff {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (G : Ω → SimpleGraph (Fin N)) (μ : Measure Ω) (p : Fin N → Fin N → ℝ) :
    IsIndepEdgeRandomGraph G μ p ↔
      Measurable G ∧
      (∀ i j, p i j = p j i) ∧
      (∀ i, p i i = 0) ∧
      (∀ i j, 0 ≤ p i j ∧ p i j ≤ 1) ∧
      ProbabilityTheory.iIndepFun
        (fun (e : EdgeIdx N) ω ↦
          @ite ℝ ((G ω).Adj e.1.1 e.1.2) (Classical.propDecidable _) 1 0) μ ∧
      (∀ e : EdgeIdx N, μ.real {ω | (G ω).Adj e.1.1 e.1.2} = p e.1.1 e.1.2) :=
  Iff.rfl

/-- Variance bound `v^2 = \max_i \sum_{j \neq i} p_{ij}(1 - p_{ij})` for an independent-edge
random graph on `Fin N` (`0` when `N = 0`). -/
noncomputable def indepEdgeVarianceBound (N : ℕ) (p : Fin N → Fin N → ℝ) : ℝ :=
  if hN : 0 < N then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) fun i : Fin N ↦
      ∑ j ∈ Finset.univ.erase i, p i j * (1 - p i j)
  else 0

/-- Definitional unfolding of `indepEdgeVarianceBound`. -/
theorem indepEdgeVarianceBound_def (N : ℕ) (p : Fin N → Fin N → ℝ) :
    indepEdgeVarianceBound N p =
      if hN : 0 < N then
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) fun i : Fin N ↦
          ∑ j ∈ Finset.univ.erase i, p i j * (1 - p i j)
      else 0 :=
  rfl

/-- For `N = 0`, `indepEdgeVarianceBound` vanishes. -/
@[simp, grind =]
theorem indepEdgeVarianceBound_zero (p : Fin 0 → Fin 0 → ℝ) :
    indepEdgeVarianceBound 0 p = 0 := by
  simp [indepEdgeVarianceBound_def]

/-- For `0 < N`, `indepEdgeVarianceBound` equals the maximum row variance sum over `Fin N`. -/
theorem indepEdgeVarianceBound_of_pos {N : ℕ} (hN : 0 < N) (p : Fin N → Fin N → ℝ) :
    indepEdgeVarianceBound N p =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) fun i : Fin N ↦
        ∑ j ∈ Finset.univ.erase i, p i j * (1 - p i j) := by
  simp [indepEdgeVarianceBound_def, hN]

/-- Characterization of upper bounds on `indepEdgeVarianceBound N p` when `0 < N`. -/
theorem indepEdgeVarianceBound_le_iff {N : ℕ} (hN : 0 < N) (p : Fin N → Fin N → ℝ) {B : ℝ} :
    indepEdgeVarianceBound N p ≤ B ↔
      ∀ i : Fin N, ∑ j ∈ Finset.univ.erase i, p i j * (1 - p i j) ≤ B := by
  rw [indepEdgeVarianceBound_of_pos hN, Finset.sup'_le_iff]
  simp

private lemma isSymm_realSpectralRadius_eq_l2_opNorm {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) :
    matrixSpectralRadius A = ‖A‖ :=
  (isSymm_l2_opNorm_eq_realSpectralRadius hA).symm

private def edgeBasisSymm {N : ℕ} (e : EdgeIdx N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.single e.1.1 e.1.2 1 + Matrix.single e.1.2 e.1.1 1

private lemma isSymm_edgeBasisSymm {N : ℕ} (e : EdgeIdx N) : (edgeBasisSymm e).IsSymm := by
  change (edgeBasisSymm e)ᵀ = edgeBasisSymm e
  rw [edgeBasisSymm, Matrix.transpose_add, Matrix.transpose_single, Matrix.transpose_single,
    add_comm]

private lemma l2_opNorm_edgeBasisSymm_le_one {N : ℕ} (e : EdgeIdx N) :
    ‖edgeBasisSymm e‖ ≤ 1 := by
  refine (Matrix.l2_opNorm_le_maxRowL1_of_isSymm (isSymm_edgeBasisSymm e)).trans ?_
  rw [Matrix.maxRowL1Norm_le_iff]
  refine ⟨zero_le_one, fun a ↦ ?_⟩
  rw [Matrix.rowL1Norm_def]
  have hne : e.1.1 ≠ e.1.2 := e.2.ne
  by_cases ha1 : a = e.1.1
  · subst ha1
    rw [Finset.sum_eq_single e.1.2]
    · simp [edgeBasisSymm, Matrix.single_apply_of_row_ne hne.symm]
    · intro b _ hb
      simp [edgeBasisSymm, Matrix.single_apply_of_col_ne _ _ hb.symm,
        Matrix.single_apply_of_row_ne hne.symm]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · by_cases ha2 : a = e.1.2
    · subst ha2
      rw [Finset.sum_eq_single e.1.1]
      · simp [edgeBasisSymm, Matrix.single_apply_of_row_ne hne]
      · intro b _ hb
        simp [edgeBasisSymm, Matrix.single_apply_of_row_ne hne,
          Matrix.single_apply_of_col_ne _ _ hb.symm]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · have hzero : ∀ b : Fin N, ‖edgeBasisSymm e a b‖ = 0 := fun b ↦ by
        simp [edgeBasisSymm, Matrix.single_apply_of_row_ne (Ne.symm ha1),
          Matrix.single_apply_of_row_ne (Ne.symm ha2)]
      simp [hzero]

private lemma edgeBasisSymm_sq {N : ℕ} (e : EdgeIdx N) :
    (edgeBasisSymm e) ^ 2 =
      Matrix.diagonal (fun a : Fin N ↦ if a = e.1.1 ∨ a = e.1.2 then (1 : ℝ) else 0) := by
  have hne : e.1.1 ≠ e.1.2 := e.2.ne
  ext a b
  rw [sq, Matrix.mul_apply, Matrix.diagonal_apply]
  have hsum : ∑ c : Fin N, edgeBasisSymm e a c * edgeBasisSymm e c b =
      edgeBasisSymm e a e.1.1 * edgeBasisSymm e e.1.1 b +
        edgeBasisSymm e a e.1.2 * edgeBasisSymm e e.1.2 b := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e.1.1),
      ← Finset.add_sum_erase (Finset.univ.erase e.1.1) _
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ e.1.2⟩), ← add_assoc]
    have hrest : ∑ c ∈ (Finset.univ.erase e.1.1).erase e.1.2,
        edgeBasisSymm e a c * edgeBasisSymm e c b = 0 := by
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      have hc2 : c ≠ e.1.2 := (Finset.mem_erase.mp hc).1
      have hc1 : c ≠ e.1.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      simp [edgeBasisSymm, hc1.symm, hc2.symm]
    rw [hrest, add_zero]
  rw [hsum]
  simp only [edgeBasisSymm, Matrix.single_apply, Matrix.add_apply]
  by_cases ha1 : a = e.1.1
  · subst ha1
    by_cases hb : e.1.1 = b
    · subst hb
      simp [hne, hne.symm]
    · simp [hb, hne, hne.symm]
  · by_cases ha2 : a = e.1.2
    · subst ha2
      by_cases hb : e.1.2 = b
      · subst hb
        simp [hne, hne.symm]
      · simp [hb, hne, hne.symm]
    · simp [ha1, ha2, Ne.symm ha1, Ne.symm ha2]

private lemma adjMatrix_sub_eq_sum_edgeBasisSymm {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (p : Fin N → Fin N → ℝ) (hp_symm : ∀ i j, p i j = p j i)
    (hp_diag : ∀ i, p i i = 0) :
    G.adjMatrix ℝ - Matrix.of p =
      ∑ e : EdgeIdx N,
        ((if G.Adj e.1.1 e.1.2 then (1 : ℝ) else 0) - p e.1.1 e.1.2) • edgeBasisSymm e := by
  ext a b
  rw [Matrix.sub_apply, SimpleGraph.adjMatrix_apply, Matrix.of_apply, Matrix.sum_apply]
  rcases lt_trichotomy a b with hab | rfl | hba
  · let e₀ : EdgeIdx N := ⟨(a, b), hab⟩
    rw [Finset.sum_eq_single e₀]
    · simp [e₀, edgeBasisSymm, hab.ne']
    · intro e _ he
      have h1 : ¬ (e.1.1 = a ∧ e.1.2 = b) := fun ⟨h1, h2⟩ ↦ he (EdgeIdx.ext h1 h2)
      have h2 : ¬ (e.1.2 = a ∧ e.1.1 = b) := fun ⟨h1, h2⟩ ↦ lt_asymm hab (h2 ▸ h1 ▸ e.2)
      simp [edgeBasisSymm, h1, h2]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · simp only [SimpleGraph.irrefl, ↓reduceIte, hp_diag, sub_self]
    refine (Finset.sum_eq_zero fun e _ ↦ ?_).symm
    have h1 : ¬ (e.1.1 = a ∧ e.1.2 = a) := fun ⟨h1, h2⟩ ↦ e.2.ne (h1.trans h2.symm)
    have h2 : ¬ (e.1.2 = a ∧ e.1.1 = a) := fun ⟨h1, h2⟩ ↦ e.2.ne (h2.trans h1.symm)
    simp [edgeBasisSymm, h1, h2]
  · let e₀ : EdgeIdx N := ⟨(b, a), hba⟩
    rw [Finset.sum_eq_single e₀]
    · simp [e₀, edgeBasisSymm, hba.ne, SimpleGraph.adj_comm, hp_symm a b]
    · intro e _ he
      have h1 : ¬ (e.1.1 = a ∧ e.1.2 = b) := fun ⟨h1, h2⟩ ↦ lt_asymm hba (h1 ▸ h2 ▸ e.2)
      have h2 : ¬ (e.1.2 = a ∧ e.1.1 = b) := fun ⟨h1, h2⟩ ↦ he (EdgeIdx.ext h2 h1)
      simp [edgeBasisSymm, h1, h2]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

private lemma sum_edgeIdx_incident_eq_erase {N : ℕ} (i : Fin N) (f : Fin N → Fin N → ℝ)
    (hf : ∀ a b, f a b = f b a) :
    (∑ e : EdgeIdx N, if i = e.1.1 ∨ i = e.1.2 then f e.1.1 e.1.2 else 0) =
      ∑ j ∈ Finset.univ.erase i, f i j := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun e _ ↦ if e.1.1 = i then e.1.2 else e.1.1) ?_ ?_ ?_ ?_
  · intro e he
    rw [Finset.mem_filter] at he
    rw [Finset.mem_erase]
    split_ifs with h1
    · exact ⟨(h1 ▸ e.2).ne', Finset.mem_univ _⟩
    · have h2 : i = e.1.2 := he.2.resolve_left (Ne.symm h1)
      exact ⟨(h2 ▸ e.2).ne, Finset.mem_univ _⟩
  · intro e₁ he₁ e₂ he₂ heq
    rw [Finset.mem_filter] at he₁ he₂
    by_cases h1 : e₁.1.1 = i
    · by_cases h2 : e₂.1.1 = i
      · simp only [h1, h2, ↓reduceIte] at heq
        exact EdgeIdx.ext (h1.trans h2.symm) heq
      · have hi2 : i = e₂.1.2 := he₂.2.resolve_left (Ne.symm h2)
        simp only [h1, h2, ↓reduceIte] at heq
        exact absurd (heq ▸ hi2 ▸ e₂.2) (lt_asymm (h1 ▸ e₁.2))
    · by_cases h2 : e₂.1.1 = i
      · have hi1 : i = e₁.1.2 := he₁.2.resolve_left (Ne.symm h1)
        simp only [h1, h2, ↓reduceIte] at heq
        exact absurd (heq ▸ hi1 ▸ e₁.2) (lt_asymm (h2 ▸ e₂.2))
      · have hi1 : i = e₁.1.2 := he₁.2.resolve_left (Ne.symm h1)
        have hi2 : i = e₂.1.2 := he₂.2.resolve_left (Ne.symm h2)
        simp only [h1, h2, ↓reduceIte] at heq
        exact EdgeIdx.ext heq (hi1.symm.trans hi2)
  · intro j hj
    rw [Finset.mem_erase] at hj
    rcases lt_or_gt_of_ne hj.1 with hji | hij
    · exact ⟨⟨(j, i), hji⟩, by simp, by simp [hji.ne]⟩
    · exact ⟨⟨(i, j), hij⟩, by simp, by simp⟩
  · intro e he
    rw [Finset.mem_filter] at he
    split_ifs with h1
    · rw [h1]
    · have h2 : i = e.1.2 := he.2.resolve_left (Ne.symm h1)
      rw [← h2, hf]

/-- **Fluctuation spectral-radius bound for independent-edge random graphs**: for a random
simple graph `G : Ω → SimpleGraph (Fin N)` (`0 < N`) satisfying `IsIndepEdgeRandomGraph G μ p`
and any `ε > 0`, the centered adjacency matrix `(G ω).adjMatrix ℝ - Matrix.of p` has real
spectral radius at most `matrixBernsteinThreshold N (indepEdgeVarianceBound N p) 1 ε` with
probability strictly greater than `1 - ε`. -/
theorem indepEdge_fluctuation_spectralRadius_prob {N : ℕ} (hN : 0 < N)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Ω → SimpleGraph (Fin N)} [∀ ω, DecidableRel (G ω).Adj]
    {p : Fin N → Fin N → ℝ} (hG : IsIndepEdgeRandomGraph G μ p)
    {ε : ℝ} (hε : 0 < ε) :
    1 - ε < μ.real {ω |
      matrixSpectralRadius ((G ω).adjMatrix ℝ - Matrix.of p) ≤
        matrixBernsteinThreshold N (indepEdgeVarianceBound N p) 1 ε} := by
  have _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  rcases hG with ⟨hG_meas, hp_symm, hp_diag, hp_mem, h_indep, h_prob⟩
  let X : EdgeIdx N → Ω → ℝ := fun e ω ↦
    (if (G ω).Adj e.1.1 e.1.2 then (1 : ℝ) else 0) - p e.1.1 e.1.2
  let Y : EdgeIdx N → Ω → Matrix (Fin N) (Fin N) ℝ := fun e ω ↦ X e ω • edgeBasisSymm e
  have hsum (ω : Ω) : ∑ e : EdgeIdx N, Y e ω = (G ω).adjMatrix ℝ - Matrix.of p :=
    (adjMatrix_sub_eq_sum_edgeBasisSymm (G ω) p hp_symm hp_diag).symm
  have hY_ind : ProbabilityTheory.iIndepFun Y μ := by
    have hY_comp : Y = fun e ↦
        (fun x : ℝ ↦ (x - p e.1.1 e.1.2) • edgeBasisSymm e) ∘
          fun ω ↦ @ite ℝ ((G ω).Adj e.1.1 e.1.2) (Classical.propDecidable _) 1 0 := by
      ext e ω a b
      simp only [Y, X, Function.comp_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hadj : (G ω).Adj e.1.1 e.1.2
      · simp [hadj]
      · simp [hadj]
    rw [hY_comp]
    refine h_indep.comp (fun e x ↦ (x - p e.1.1 e.1.2) • edgeBasisSymm e) fun e ↦ ?_
    exact ((continuous_id.sub continuous_const).smul continuous_const).measurable
  have hA_meas (e : EdgeIdx N) : MeasurableSet {ω | (G ω).Adj e.1.1 e.1.2} :=
    measurableSet_setOfPred.mpr ((SimpleGraph.measurable_iff_adj.mp hG_meas) e.1.1 e.1.2)
  have hY_meas : ∀ e : EdgeIdx N, AEMeasurable (Y e) μ := fun e ↦
    (((measurable_const.ite (hA_meas e) measurable_const).sub measurable_const).smul_const
      (edgeBasisSymm e)).aemeasurable
  have hY_symm : ∀ e ∈ (Finset.univ : Finset (EdgeIdx N)), ∀ᵐ ω ∂μ, (Y e ω).IsSymm :=
    fun e _ ↦ Filter.Eventually.of_forall fun ω ↦ (isSymm_edgeBasisSymm e).smul (X e ω)
  have hY_mean : ∀ e ∈ (Finset.univ : Finset (EdgeIdx N)), ∫ ω, Y e ω ∂μ = 0 := fun e _ ↦ by
    have hX_eq : X e = fun ω ↦
        ({ω | (G ω).Adj e.1.1 e.1.2}.indicator (fun _ ↦ (1 : ℝ)) ω) - p e.1.1 e.1.2 := by
      ext ω
      by_cases hadj : (G ω).Adj e.1.1 e.1.2
      · simp [X, hadj]
      · simp [X, hadj]
    have hX_int : ∫ ω, X e ω ∂μ = 0 := by
      rw [hX_eq, integral_sub ((integrable_const (1 : ℝ)).indicator (hA_meas e))
          (integrable_const _), integral_indicator_const (1 : ℝ) (hA_meas e), integral_const,
        probReal_univ, smul_eq_mul, mul_one, smul_eq_mul, one_mul, h_prob e, sub_self]
    change ∫ ω, X e ω • edgeBasisSymm e ∂μ = 0
    rw [integral_smul_const, hX_int, zero_smul]
  have hY_bdd : ∀ e ∈ (Finset.univ : Finset (EdgeIdx N)), ∀ᵐ ω ∂μ, ‖Y e ω‖ ≤ (1 : ℝ) := by
    intro e _
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    have hX_abs : ‖X e ω‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      obtain ⟨h0, h1⟩ := hp_mem e.1.1 e.1.2
      by_cases hadj : (G ω).Adj e.1.1 e.1.2
      · simp only [X, hadj, ↓reduceIte]
        exact ⟨by linarith, by linarith⟩
      · simp only [X, hadj, ↓reduceIte]
        exact ⟨by linarith, by linarith⟩
    calc ‖Y e ω‖ = ‖X e ω‖ * ‖edgeBasisSymm e‖ := norm_smul _ _
      _ ≤ 1 * 1 := mul_le_mul hX_abs (l2_opNorm_edgeBasisSymm_le_one e) (norm_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  let V : Matrix (Fin N) (Fin N) ℝ := ∑ e : EdgeIdx N, ∫ ω, (Y e ω) ^ 2 ∂μ
  have hXsq_int (e : EdgeIdx N) :
      ∫ ω, (X e ω) ^ 2 ∂μ = p e.1.1 e.1.2 * (1 - p e.1.1 e.1.2) := by
    have hX2 : (fun ω ↦ (X e ω) ^ 2) = fun ω ↦
        {ω | (G ω).Adj e.1.1 e.1.2}.indicator (fun _ ↦ (1 - p e.1.1 e.1.2) ^ 2) ω +
          {ω | (G ω).Adj e.1.1 e.1.2}ᶜ.indicator (fun _ ↦ (p e.1.1 e.1.2) ^ 2) ω := by
      ext ω
      by_cases hadj : (G ω).Adj e.1.1 e.1.2
      · rw [Set.indicator_of_mem hadj, Set.indicator_of_notMem (by simp [hadj]), add_zero]
        simp [X, hadj]
      · rw [Set.indicator_of_notMem hadj, Set.indicator_of_mem (by simp [hadj]), zero_add]
        simp [X, hadj]
    rw [hX2, integral_add ((integrable_const _).indicator (hA_meas e))
        ((integrable_const _).indicator (hA_meas e).compl),
      integral_indicator_const _ (hA_meas e), integral_indicator_const _ (hA_meas e).compl,
      smul_eq_mul, smul_eq_mul,
      probReal_compl_eq_one_sub₀ (hA_meas e).nullMeasurableSet, h_prob e]
    ring
  have hV_diag : V = Matrix.diagonal fun i : Fin N ↦
      ∑ j ∈ Finset.univ.erase i, p i j * (1 - p i j) := by
    have hterm (e : EdgeIdx N) : ∫ ω, (Y e ω) ^ 2 ∂μ =
        (p e.1.1 e.1.2 * (1 - p e.1.1 e.1.2)) • edgeBasisSymm e ^ 2 := by
      have hsq : (fun ω ↦ (Y e ω) ^ 2) = fun ω ↦ (X e ω) ^ 2 • edgeBasisSymm e ^ 2 := by
        ext ω
        simp only [Y, sq, smul_mul_smul_comm]
      rw [hsq, integral_smul_const, hXsq_int e]
    ext i j
    simp only [V, Matrix.sum_apply, hterm, Matrix.smul_apply, smul_eq_mul, edgeBasisSymm_sq]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, mul_ite, mul_one, mul_zero]
      exact sum_edgeIdx_incident_eq_erase i (fun a b ↦ p a b * (1 - p a b)) fun a b ↦ by
        rw [hp_symm a b]
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hV_norm : ‖V‖ = indepEdgeVarianceBound N p := by
    rw [hV_diag, Matrix.l2_opNorm_diagonal]
    have hnn : ∀ i : Fin N, 0 ≤ ∑ j ∈ Finset.univ.erase i, p i j * (1 - p i j) := fun i ↦
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp_mem i j).1 (sub_nonneg.mpr (hp_mem i j).2)
    have hbound_nn : 0 ≤ indepEdgeVarianceBound N p :=
      (hnn ⟨0, hN⟩).trans ((indepEdgeVarianceBound_le_iff hN p).mp le_rfl ⟨0, hN⟩)
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg hbound_nn).mpr fun i ↦ ?_
      rw [Real.norm_of_nonneg (hnn i)]
      exact (indepEdgeVarianceBound_le_iff hN p).mp le_rfl i
    · rw [indepEdgeVarianceBound_le_iff hN p]
      intro i
      exact (le_abs_self _).trans
        (norm_le_pi_norm (fun k : Fin N ↦ ∑ j ∈ Finset.univ.erase k, p k j * (1 - p k j)) i)
  have hq := matrix_bernstein_quantile hY_ind hY_meas zero_lt_one hY_symm hY_mean hY_bdd
    (V := V) rfl hε
  rw [hV_norm, Fintype.card_fin] at hq
  refine hq.trans_le (measureReal_mono fun ω hω ↦ ?_)
  dsimp only [Set.mem_ofPred_eq] at hω ⊢
  rw [hsum ω] at hω
  have hsymm : ((G ω).adjMatrix ℝ - Matrix.of p).IsSymm := by
    refine ((G ω).isSymm_adjMatrix (α := ℝ)).sub ?_
    ext i j
    exact hp_symm j i
  rwa [isSymm_realSpectralRadius_eq_l2_opNorm hsymm]

end IndepEdgeRandomGraphs

/-! ### 2. Canonical Erdős–Rényi and Stochastic Block Model Measures and Bounds -/

section ErdosRenyiAndSBM

/-- Converts a Boolean configuration on upper-triangular vertex pairs `EdgeIdx N` into an
undirected simple graph on `Fin N`. -/
def edgeConfigToGraph (N : ℕ) (cfg : EdgeIdx N → Bool) : SimpleGraph (Fin N) where
  Adj i j := if h : i < j then cfg ⟨(i, j), h⟩ = true
    else if h' : j < i then cfg ⟨(j, i), h'⟩ = true
    else False
  symm := ⟨fun i j ↦ by
    by_cases hij : i < j
    · have hji : ¬ (j < i) := lt_asymm hij
      simp [hij, hji]
    · by_cases hji : j < i
      · simp [hij, hji]
      · simp [hij, hji]⟩
  loopless := ⟨fun i ↦ by simp⟩

/-- Adjacency characterization of `edgeConfigToGraph` on upper-triangular pairs `e : EdgeIdx N`. -/
@[simp, grind =]
theorem edgeConfigToGraph_adj {N : ℕ} (cfg : EdgeIdx N → Bool) (e : EdgeIdx N) :
    (edgeConfigToGraph N cfg).Adj e.1.1 e.1.2 ↔ cfg e = true := by
  simp [edgeConfigToGraph, e.2]

private lemma measurable_edgeConfigToGraph (N : ℕ) : Measurable (edgeConfigToGraph N) := by
  rw [SimpleGraph.measurable_iff_adj]
  intro u v
  by_cases huv : u < v
  · have heq : (fun cfg : EdgeIdx N → Bool ↦ (edgeConfigToGraph N cfg).Adj u v) =
        fun cfg ↦ cfg ⟨(u, v), huv⟩ = true := by
      ext cfg
      simp [edgeConfigToGraph, huv]
    rw [heq]
    exact (measurable_of_countable (fun b : Bool ↦ b = true)).comp (measurable_pi_apply _)
  · by_cases hvu : v < u
    · have heq : (fun cfg : EdgeIdx N → Bool ↦ (edgeConfigToGraph N cfg).Adj u v) =
          fun cfg ↦ cfg ⟨(v, u), hvu⟩ = true := by
        ext cfg
        simp [edgeConfigToGraph, huv, hvu]
      rw [heq]
      exact (measurable_of_countable (fun b : Bool ↦ b = true)).comp (measurable_pi_apply _)
    · have heq : (fun cfg : EdgeIdx N → Bool ↦ (edgeConfigToGraph N cfg).Adj u v) =
          fun _ ↦ False := by
        ext cfg
        simp [edgeConfigToGraph, huv, hvu]
      rw [heq]
      exact measurable_const

private lemma measurableSet_singleton_simpleGraph {N : ℕ} (G : SimpleGraph (Fin N)) :
    MeasurableSet ({G} : Set (SimpleGraph (Fin N))) := by
  classical
  let S : Fin N → Fin N → Set (SimpleGraph (Fin N)) := fun u v ↦
    if G.Adj u v then {H | H.Adj u v} else {H | ¬ H.Adj u v}
  have hS_meas : ∀ u v : Fin N, MeasurableSet (S u v) := fun u v ↦ by
    have hadj : Measurable (fun H : SimpleGraph (Fin N) ↦ H.Adj u v) :=
      (SimpleGraph.measurable_iff_adj.mp measurable_id) u v
    dsimp only [S]
    split_ifs
    · exact measurableSet_setOfPred.mpr hadj
    · exact (measurableSet_setOfPred.mpr hadj).compl
  have heq : ({G} : Set (SimpleGraph (Fin N))) = ⋂ u : Fin N, ⋂ v : Fin N, S u v := by
    ext H
    simp only [Set.mem_singleton_iff, Set.mem_iInter, S]
    constructor
    · rintro rfl u v
      split_ifs with h
      · simp [h]
      · simp [h]
    · intro h
      ext u v
      have huv := h u v
      split_ifs at huv with hG
      · simp_all
      · simp_all
  rw [heq]
  exact MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun v ↦ hS_meas u v

private lemma measure_eq_of_singleton_eq {N : ℕ} {μ ν : Measure (SimpleGraph (Fin N))}
    (h : ∀ G : SimpleGraph (Fin N), μ {G} = ν {G}) : μ = ν := by
  ext s _
  have hs_eq : s = ⋃ G ∈ s.toFinite.toFinset, ({G} : Set (SimpleGraph (Fin N))) := by
    ext G
    simp
  rw [hs_eq, measure_biUnion_finset (fun G _ H _ hGH ↦ Set.disjoint_singleton.mpr hGH)
    (fun G _ ↦ measurableSet_singleton_simpleGraph G),
    measure_biUnion_finset (fun G _ H _ hGH ↦ Set.disjoint_singleton.mpr hGH)
    (fun G _ ↦ measurableSet_singleton_simpleGraph G)]
  exact Finset.sum_congr rfl fun G _ ↦ h G

/-- Canonical probability measure on `SimpleGraph (Fin N)` in which each upper-triangular edge
`e : EdgeIdx N` is included independently with probability `P e : unitInterval`. -/
noncomputable def indepEdgeMeasure {N : ℕ} (P : EdgeIdx N → unitInterval) :
    Measure (SimpleGraph (Fin N)) :=
  Measure.map (edgeConfigToGraph N)
    (Measure.pi fun e : EdgeIdx N ↦ ProbabilityTheory.bernoulliMeasure true false (P e))

/-- `indepEdgeMeasure P` is a probability measure on `SimpleGraph (Fin N)`. -/
instance isProbabilityMeasure_indepEdgeMeasure {N : ℕ} (P : EdgeIdx N → unitInterval) :
    IsProbabilityMeasure (indepEdgeMeasure P) :=
  ⟨by rw [indepEdgeMeasure, Measure.map_apply (measurable_edgeConfigToGraph N) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩

/-- Symmetric edge-probability matrix on `Fin N` induced by upper-triangular probabilities
`P : EdgeIdx N → unitInterval` (with zeros on the diagonal). -/
noncomputable def indepEdgeProbMatrix {N : ℕ} (P : EdgeIdx N → unitInterval) (i j : Fin N) : ℝ :=
  if h : i < j then (P ⟨(i, j), h⟩ : ℝ)
  else if h' : j < i then (P ⟨(j, i), h'⟩ : ℝ)
  else 0

/-- Entry formula for `indepEdgeProbMatrix` on upper-triangular pairs `e : EdgeIdx N`. -/
@[simp, grind =]
theorem indepEdgeProbMatrix_apply {N : ℕ} (P : EdgeIdx N → unitInterval) (e : EdgeIdx N) :
    indepEdgeProbMatrix P e.1.1 e.1.2 = (P e : ℝ) := by
  simp [indepEdgeProbMatrix, e.2]

/-- The identity random graph under `indepEdgeMeasure P` satisfies `IsIndepEdgeRandomGraph` with
edge-probability matrix `indepEdgeProbMatrix P`. -/
theorem isIndepEdgeRandomGraph_indepEdgeMeasure {N : ℕ} (P : EdgeIdx N → unitInterval) :
    IsIndepEdgeRandomGraph id (indepEdgeMeasure P) (indepEdgeProbMatrix P) := by
  let μ_pi : Measure (EdgeIdx N → Bool) :=
    Measure.pi fun e : EdgeIdx N ↦ ProbabilityTheory.bernoulliMeasure true false (P e)
  refine ⟨measurable_id, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hnot : ¬ (j < i) := lt_asymm hij
      simp [indepEdgeProbMatrix, hij, hnot]
    · rfl
    · have hnot : ¬ (i < j) := lt_asymm hji
      simp [indepEdgeProbMatrix, hji, hnot]
  · intro i
    simp [indepEdgeProbMatrix]
  · intro i j
    dsimp only [indepEdgeProbMatrix]
    split_ifs with h1 h2
    · exact ⟨(P ⟨(i, j), h1⟩).2.1, (P ⟨(i, j), h1⟩).2.2⟩
    · exact ⟨(P ⟨(j, i), h2⟩).2.1, (P ⟨(j, i), h2⟩).2.2⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · let f : EdgeIdx N → SimpleGraph (Fin N) → ℝ := fun e G ↦
      @ite ℝ (G.Adj e.1.1 e.1.2) (Classical.propDecidable _) 1 0
    have hf_meas : ∀ e : EdgeIdx N, Measurable (f e) := fun e ↦ by
      have hadj : Measurable (fun G : SimpleGraph (Fin N) ↦ G.Adj e.1.1 e.1.2) :=
        (SimpleGraph.measurable_iff_adj.mp measurable_id) e.1.1 e.1.2
      exact measurable_const.ite (measurableSet_setOfPred.mpr hadj) measurable_const
    dsimp only [id_eq]
    rw [iIndepFun_iff_map_fun_eq_pi_map (μ := indepEdgeMeasure P) fun e ↦ (hf_meas e).aemeasurable]
    have hcomp : ∀ e : EdgeIdx N, (f e ∘ edgeConfigToGraph N) =
        fun cfg : EdgeIdx N → Bool ↦ if cfg e then (1 : ℝ) else 0 := fun e ↦ by
      ext cfg
      simp only [Function.comp_apply, f]
      by_cases hb : cfg e = true
      · have hadj : (edgeConfigToGraph N cfg).Adj e.1.1 e.1.2 :=
          (edgeConfigToGraph_adj cfg e).mpr hb
        simp [hb, hadj]
      · have hnadj : ¬ (edgeConfigToGraph N cfg).Adj e.1.1 e.1.2 :=
          fun h ↦ hb ((edgeConfigToGraph_adj cfg e).mp h)
        simp [hb, hnadj]
    have hpi_ind : ProbabilityTheory.iIndepFun
        (fun (e : EdgeIdx N) (cfg : EdgeIdx N → Bool) ↦ if cfg e then (1 : ℝ) else 0) μ_pi :=
      iIndepFun_pi (X := fun _ (b : Bool) ↦ if b then (1 : ℝ) else 0)
        fun _ ↦ (measurable_of_countable _).aemeasurable
    have hpi_map := hpi_ind.map_fun_eq_pi_map fun e ↦
      ((measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
        (measurable_pi_apply e)).aemeasurable
    dsimp only [Function.comp_apply] at hpi_map
    have hmap_lhs : (indepEdgeMeasure P).map (fun G e ↦ f e G) =
        μ_pi.map (fun cfg e ↦ if cfg e then (1 : ℝ) else 0) := by
      dsimp only [indepEdgeMeasure]
      rw [Measure.map_map (measurable_pi_iff.mpr hf_meas) (measurable_edgeConfigToGraph N)]
      congr 1
      ext cfg e
      exact congrFun (hcomp e) cfg
    have hmap_rhs : ∀ e : EdgeIdx N,
        μ_pi.map (fun cfg : EdgeIdx N → Bool ↦ if cfg e then (1 : ℝ) else 0) =
          (indepEdgeMeasure P).map (f e) := fun e ↦ by
      dsimp only [indepEdgeMeasure]
      rw [Measure.map_map (hf_meas e) (measurable_edgeConfigToGraph N)]
      congr 1
      exact (hcomp e).symm
    rw [hmap_lhs, hpi_map]
    congr 1
    ext e : 1
    exact hmap_rhs e
  · intro e
    have hadj_m : Measurable (fun G : SimpleGraph (Fin N) ↦ G.Adj e.1.1 e.1.2) :=
      (SimpleGraph.measurable_iff_adj.mp measurable_id) e.1.1 e.1.2
    have hset_m : MeasurableSet {G : SimpleGraph (Fin N) | G.Adj e.1.1 e.1.2} :=
      measurableSet_setOfPred.mpr hadj_m
    have hpre : (edgeConfigToGraph N) ⁻¹' {G : SimpleGraph (Fin N) | G.Adj e.1.1 e.1.2} =
        (Function.eval e) ⁻¹' ({true} : Set Bool) := by
      ext cfg
      simp
    rw [indepEdgeProbMatrix_apply, measureReal_def]
    dsimp only [indepEdgeMeasure, id_eq]
    rw [Measure.map_apply (measurable_edgeConfigToGraph N) hset_m, hpre,
      ← Measure.map_apply (measurable_pi_apply e) (measurableSet_singleton true),
      (measurePreserving_eval _ e).map_eq,
      bernoulliMeasure_apply_of_mem_of_notMem (P e) (measurableSet_singleton true) rfl
        (by decide)]
    simp

private lemma card_edgeIdx (N : ℕ) : Fintype.card (EdgeIdx N) = N.choose 2 := by
  induction N with
  | zero =>
    have hempty : IsEmpty (EdgeIdx 0) := ⟨fun e ↦ Fin.elim0 e.1.1⟩
    simp
  | succ N ih =>
    have hpart : (Finset.univ.filter fun e : EdgeIdx (N + 1) ↦ e.1.2.val < N).card +
        (Finset.univ.filter fun e : EdgeIdx (N + 1) ↦ ¬ e.1.2.val < N).card =
          (Finset.univ : Finset (EdgeIdx (N + 1))).card := by
      simpa only [Finset.card_eq_sum_ones] using
        Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (EdgeIdx (N + 1)))
          (fun e : EdgeIdx (N + 1) ↦ e.1.2.val < N) (fun _ ↦ 1)
    rw [← Finset.card_univ, ← hpart]
    have h1 : (Finset.univ.filter fun e : EdgeIdx (N + 1) ↦ e.1.2.val < N).card =
        Fintype.card (EdgeIdx N) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij
        (fun e he ↦ ⟨(⟨e.1.1.val, lt_trans e.2 (Finset.mem_filter.mp he).2⟩,
          ⟨e.1.2.val, (Finset.mem_filter.mp he).2⟩), e.2⟩) ?_ ?_ ?_
      · exact fun _ _ ↦ Finset.mem_univ _
      · intro e₁ _ e₂ _ heq
        exact EdgeIdx.ext (Fin.ext (congrArg (fun x : EdgeIdx N ↦ x.1.1.val) heq))
          (Fin.ext (congrArg (fun x : EdgeIdx N ↦ x.1.2.val) heq))
      · intro e _
        exact ⟨⟨(e.1.1.castSucc, e.1.2.castSucc), e.2⟩, by simp [Fin.val_castSucc],
          EdgeIdx.ext rfl rfl⟩
    have h2 : (Finset.univ.filter fun e : EdgeIdx (N + 1) ↦ ¬ e.1.2.val < N).card =
        (Finset.univ : Finset (Fin N)).card := by
      refine Finset.card_bij
        (fun e _ ↦ ⟨e.1.1.val, lt_of_lt_of_le e.2 (Nat.lt_succ_iff.mp e.1.2.isLt)⟩) ?_ ?_ ?_
      · exact fun _ _ ↦ Finset.mem_univ _
      · intro e₁ he₁ e₂ he₂ heq
        have hn1 : ¬ e₁.1.2.val < N := (Finset.mem_filter.mp he₁).2
        have hn2 : ¬ e₂.1.2.val < N := (Finset.mem_filter.mp he₂).2
        exact EdgeIdx.ext (Fin.ext (congrArg (fun x : Fin N ↦ x.val) heq)) (Fin.ext (by omega))
      · intro i _
        exact ⟨⟨(i.castSucc, Fin.last N), i.isLt⟩, by simp, Fin.ext rfl⟩
    rw [Finset.card_univ, Fintype.card_fin] at h2
    rw [h1, h2, ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private lemma card_filter_adj_edgeIdx {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    (Finset.univ.filter fun e : EdgeIdx N ↦ G.Adj e.1.1 e.1.2).card = G.edgeSet.ncard := by
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  refine Finset.card_bij (fun e _ ↦ s(e.1.1, e.1.2)) ?_ ?_ ?_
  · intro e he
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact (Finset.mem_filter.mp he).2
  · intro e₁ _ e₂ _ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact EdgeIdx.ext h1 h2
    · exact absurd (h1 ▸ h2 ▸ e₂.2) (lt_asymm e₁.2)
  · intro z hz
    rw [SimpleGraph.mem_edgeFinset] at hz
    induction z using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at hz
      rcases lt_or_gt_of_ne (G.ne_of_adj hz) with huv | hvu
      · exact ⟨⟨(u, v), huv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, rfl⟩
      · exact ⟨⟨(v, u), hvu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.symm⟩, Sym2.eq_swap⟩

/-- The canonical Erdős–Rényi random graph measure `SimpleGraph.binomialRandom (Fin N) p` coincides
with `indepEdgeMeasure (fun _ ↦ p)`. -/
theorem binomialRandom_eq_indepEdgeMeasure (N : ℕ) (p : unitInterval) :
    SimpleGraph.binomialRandom (Fin N) p = indepEdgeMeasure (fun _ ↦ p) := by
  classical
  refine measure_eq_of_singleton_eq fun G ↦ ?_
  rw [SimpleGraph.binomialRandom_singleton]
  let cfgG : EdgeIdx N → Bool := fun e ↦ decide (G.Adj e.1.1 e.1.2)
  have hpre : (edgeConfigToGraph N) ⁻¹' ({G} : Set (SimpleGraph (Fin N))) =
      Set.univ.pi fun e : EdgeIdx N ↦ ({cfgG e} : Set Bool) := by
    ext cfg
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · rintro rfl e
      simp [cfgG]
    · intro h
      ext u v
      rcases lt_trichotomy u v with huv | rfl | hvu
      · have he := h ⟨(u, v), huv⟩
        simp only [edgeConfigToGraph, huv, ↓reduceDIte, cfgG] at he ⊢
        rw [he, decide_eq_true_eq]
      · simp [edgeConfigToGraph]
      · have he := h ⟨(v, u), hvu⟩
        simp only [cfgG] at he
        simp [edgeConfigToGraph, hvu, lt_asymm hvu, he, SimpleGraph.adj_comm]
  rw [indepEdgeMeasure,
    Measure.map_apply (measurable_edgeConfigToGraph N) (measurableSet_singleton_simpleGraph G),
    hpre, Measure.pi_pi]
  have hfactor : ∀ e : EdgeIdx N,
      (ProbabilityTheory.bernoulliMeasure true false p) ({cfgG e} : Set Bool) =
        if G.Adj e.1.1 e.1.2 then (unitInterval.toNNReal p : ℝ≥0∞)
        else (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) := fun e ↦ by
    by_cases hadj : G.Adj e.1.1 e.1.2
    · simp [cfgG, hadj, bernoulliMeasure_apply_of_mem_of_notMem]
    · simp [cfgG, hadj, bernoulliMeasure_apply_of_notMem_of_mem]
  simp_rw [hfactor, Finset.prod_ite, Finset.prod_const]
  have hcard1 := card_filter_adj_edgeIdx G
  have hcard_tot : (Finset.univ.filter fun e : EdgeIdx N ↦ G.Adj e.1.1 e.1.2).card +
      (Finset.univ.filter fun e : EdgeIdx N ↦ ¬ G.Adj e.1.1 e.1.2).card = N.choose 2 := by
    have hpart : (Finset.univ.filter fun e : EdgeIdx N ↦ G.Adj e.1.1 e.1.2).card +
        (Finset.univ.filter fun e : EdgeIdx N ↦ ¬ G.Adj e.1.1 e.1.2).card =
          (Finset.univ : Finset (EdgeIdx N)).card := by
      simpa only [Finset.card_eq_sum_ones] using
        Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (EdgeIdx N))
          (fun e : EdgeIdx N ↦ G.Adj e.1.1 e.1.2) (fun _ ↦ 1)
    rw [hpart, Finset.card_univ, card_edgeIdx]
  have hcard2 : (Finset.univ.filter fun e : EdgeIdx N ↦ ¬ G.Adj e.1.1 e.1.2).card =
      (Nat.card (Fin N)).choose 2 - G.edgeSet.ncard := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  rw [hcard1, hcard2]

/-- Edge-probability assignment on `EdgeIdx N` for the Stochastic Block Model with community
assignment `community : Fin N → Fin C`, intra-community probabilities `pComm`, and
inter-community probability `q`. -/
def sbmEdgeProb {N C : ℕ} (community : Fin N → Fin C) (pComm : Fin C → unitInterval)
    (q : unitInterval) (e : EdgeIdx N) : unitInterval :=
  if community e.1.1 = community e.1.2 then pComm (community e.1.1) else q

/-- Definitional unfolding of `sbmEdgeProb`. -/
theorem sbmEdgeProb_def {N C : ℕ} (community : Fin N → Fin C) (pComm : Fin C → unitInterval)
    (q : unitInterval) (e : EdgeIdx N) :
    sbmEdgeProb community pComm q e =
      if community e.1.1 = community e.1.2 then pComm (community e.1.1) else q :=
  rfl

/-- Canonical Stochastic Block Model random graph measure on `SimpleGraph (Fin N)` with `C`
communities, community assignment `community : Fin N → Fin C`, intra-community edge probabilities
`pComm`, and inter-community edge probability `q`. -/
noncomputable def sbmRandomGraph (N C : ℕ) (community : Fin N → Fin C)
    (pComm : Fin C → unitInterval) (q : unitInterval) : Measure (SimpleGraph (Fin N)) :=
  indepEdgeMeasure (sbmEdgeProb community pComm q)

/-- `sbmRandomGraph` is a probability measure on `SimpleGraph (Fin N)`. -/
instance isProbabilityMeasure_sbmRandomGraph (N C : ℕ) (community : Fin N → Fin C)
    (pComm : Fin C → unitInterval) (q : unitInterval) :
    IsProbabilityMeasure (sbmRandomGraph N C community pComm q) :=
  isProbabilityMeasure_indepEdgeMeasure _

/-- The identity random graph under `sbmRandomGraph N C community pComm q` satisfies
`IsIndepEdgeRandomGraph` with block-structured edge probabilities. -/
theorem isIndepEdgeRandomGraph_sbmRandomGraph (N C : ℕ) (community : Fin N → Fin C)
    (pComm : Fin C → unitInterval) (q : unitInterval) :
    IsIndepEdgeRandomGraph id (sbmRandomGraph N C community pComm q)
      (indepEdgeProbMatrix (sbmEdgeProb community pComm q)) :=
  isIndepEdgeRandomGraph_indepEdgeMeasure _

/-- Deterministic-plus-fluctuation spectral radius upper bound `\rho^{ER}` for an Erdős–Rényi
random graph on `N` vertices with edge probability `p` and failure probability `ε`. -/
noncomputable def erSpectralRadiusBound (N : ℕ) (p ε : ℝ) : ℝ :=
  ((N : ℝ) - 1) * p +
    Real.sqrt (2 * ((N : ℝ) - 1) * p * (1 - p) * Real.log (2 * (N : ℝ) / ε)) +
    (2 / 3) * Real.log (2 * (N : ℝ) / ε)

/-- Definitional unfolding of `erSpectralRadiusBound`. -/
theorem erSpectralRadiusBound_def (N : ℕ) (p ε : ℝ) :
    erSpectralRadiusBound N p ε =
      ((N : ℝ) - 1) * p +
        Real.sqrt (2 * ((N : ℝ) - 1) * p * (1 - p) * Real.log (2 * (N : ℝ) / ε)) +
        (2 / 3) * Real.log (2 * (N : ℝ) / ε) :=
  rfl

/-- Deterministic-plus-fluctuation spectral radius upper bound `\rho^{SB}` for a balanced
Stochastic Block Model random graph on `N` vertices with `C` communities, intra-community edge
probabilities `pComm`, inter-community edge probability `q`, and failure probability `ε`. -/
noncomputable def sbmSpectralRadiusBound (N C : ℕ) (pComm : Fin C → ℝ) (q ε : ℝ) : ℝ :=
  let pMax : ℝ := if hC : 0 < C then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hC⟩⟩) pComm else 0
  let sigmaPMax : ℝ := if hC : 0 < C then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hC⟩⟩)
      fun c ↦ Real.sqrt (pComm c * (1 - pComm c)) else 0
  ((N : ℝ) - (N : ℝ) / (C : ℝ)) * q + ((N : ℝ) / (C : ℝ) - 1) * pMax +
    Real.sqrt (2 * (((N : ℝ) - (N : ℝ) / (C : ℝ)) * q * (1 - q) +
      ((N : ℝ) / (C : ℝ) - 1) * sigmaPMax ^ 2) * Real.log (2 * (N : ℝ) / ε)) +
    (2 / 3) * Real.log (2 * (N : ℝ) / ε)

/-- Definitional unfolding of `sbmSpectralRadiusBound`. -/
theorem sbmSpectralRadiusBound_def (N C : ℕ) (pComm : Fin C → ℝ) (q ε : ℝ) :
    sbmSpectralRadiusBound N C pComm q ε =
      let pMax : ℝ := if hC : 0 < C then
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hC⟩⟩) pComm else 0
      let sigmaPMax : ℝ := if hC : 0 < C then
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hC⟩⟩)
          fun c ↦ Real.sqrt (pComm c * (1 - pComm c)) else 0
      ((N : ℝ) - (N : ℝ) / (C : ℝ)) * q + ((N : ℝ) / (C : ℝ) - 1) * pMax +
        Real.sqrt (2 * (((N : ℝ) - (N : ℝ) / (C : ℝ)) * q * (1 - q) +
          ((N : ℝ) / (C : ℝ) - 1) * sigmaPMax ^ 2) * Real.log (2 * (N : ℝ) / ε)) +
        (2 / 3) * Real.log (2 * (N : ℝ) / ε) :=
  rfl

/-- For `C = 1` and `p : unitInterval`, `sbmSpectralRadiusBound N 1 (fun _ ↦ p) q ε` reduces to
`erSpectralRadiusBound N p ε`. -/
theorem sbmSpectralRadiusBound_one (N : ℕ) (p : unitInterval) (q ε : ℝ) :
    sbmSpectralRadiusBound N 1 (fun _ ↦ (p : ℝ)) q ε = erSpectralRadiusBound N p ε := by
  have h1 : (0 : ℕ) < 1 := zero_lt_one
  have hp_nn : 0 ≤ (p : ℝ) * (1 - (p : ℝ)) := mul_nonneg p.2.1 (sub_nonneg.mpr p.2.2)
  have hsup1 : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h1⟩⟩)
      (fun _ : Fin 1 ↦ (p : ℝ)) = (p : ℝ) :=
    le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
      (Finset.le_sup' (fun _ : Fin 1 ↦ (p : ℝ)) (Finset.mem_univ ⟨0, h1⟩))
  have hsup2 : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h1⟩⟩)
      (fun _ : Fin 1 ↦ Real.sqrt ((p : ℝ) * (1 - (p : ℝ)))) =
      Real.sqrt ((p : ℝ) * (1 - (p : ℝ))) :=
    le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
      (Finset.le_sup' (fun _ : Fin 1 ↦ Real.sqrt ((p : ℝ) * (1 - (p : ℝ))))
        (Finset.mem_univ ⟨0, h1⟩))
  rw [sbmSpectralRadiusBound_def, erSpectralRadiusBound_def]
  simp only [h1, ↓reduceDIte, hsup1, hsup2, Nat.cast_one, div_one, sub_self, zero_mul, zero_add,
    Real.sq_sqrt hp_nn]
  have harg : 2 * (((N : ℝ) - 1) * ((p : ℝ) * (1 - (p : ℝ)))) * Real.log (2 * (N : ℝ) / ε) =
      2 * ((N : ℝ) - 1) * (p : ℝ) * (1 - (p : ℝ)) * Real.log (2 * (N : ℝ) / ε) := by ring
  rw [harg]

private lemma graphSpectralRadius_le_of_fluctuation {N : ℕ} (hN : 0 < N)
    {μ : Measure (SimpleGraph (Fin N))} [IsProbabilityMeasure μ]
    {pMat : Fin N → Fin N → ℝ} (hG : IsIndepEdgeRandomGraph id μ pMat)
    {ε D Vbound : ℝ} (hε : 0 < ε) (hdet : ‖Matrix.of pMat‖ ≤ D)
    (hvar_le : indepEdgeVarianceBound N pMat ≤ Vbound) :
    1 - ε < μ.real {G : SimpleGraph (Fin N) |
      graphSpectralRadius G ≤ D + matrixBernsteinThreshold N Vbound 1 ε} := by
  classical
  have hvar_nn : 0 ≤ indepEdgeVarianceBound N pMat :=
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hG.2.2.2.1 ⟨0, hN⟩ j).1
      (sub_nonneg.mpr (hG.2.2.2.1 ⟨0, hN⟩ j).2)).trans
      ((indepEdgeVarianceBound_le_iff hN pMat).mp le_rfl ⟨0, hN⟩)
  have hfluct := indepEdge_fluctuation_spectralRadius_prob hN hG hε
  refine hfluct.trans_le (measureReal_mono fun G₀ hG₀ ↦ ?_)
  dsimp only [Set.mem_ofPred_eq, id_eq] at hG₀ ⊢
  rw [graphSpectralRadius_eq_adjMatrix_realSpectralRadius,
    isSymm_realSpectralRadius_eq_l2_opNorm (G₀.isSymm_adjMatrix (α := ℝ))]
  have hsymm_diff : (G₀.adjMatrix ℝ - Matrix.of pMat).IsSymm := by
    refine (G₀.isSymm_adjMatrix (α := ℝ)).sub ?_
    ext i j
    exact hG.2.1 j i
  rw [isSymm_realSpectralRadius_eq_l2_opNorm hsymm_diff] at hG₀
  have htri : ‖G₀.adjMatrix ℝ‖ ≤ ‖Matrix.of pMat‖ + ‖G₀.adjMatrix ℝ - Matrix.of pMat‖ := by
    have heq : G₀.adjMatrix ℝ = Matrix.of pMat + (G₀.adjMatrix ℝ - Matrix.of pMat) := by abel
    conv_lhs => rw [heq]
    exact norm_add_le _ _
  have hthresh := matrixBernsteinThreshold_mono_vSq (N := N) (L := 1) (ε := ε) hvar_nn hvar_le
  linarith

/-- **Erdős–Rényi spectral radius bound**: for `0 < N`, `p : unitInterval`, and `0 < ε`, a random
graph `G` drawn from `SimpleGraph.binomialRandom (Fin N) p` satisfies
`graphSpectralRadius G ≤ erSpectralRadiusBound N p ε` with probability strictly greater than
`1 - ε`. -/
theorem er_spectralRadius_bound {N : ℕ} (hN : 0 < N) (p : unitInterval) {ε : ℝ} (hε : 0 < ε) :
    1 - ε < (SimpleGraph.binomialRandom (Fin N) p).real
      {G : SimpleGraph (Fin N) | graphSpectralRadius G ≤ erSpectralRadiusBound N p ε} := by
  rw [binomialRandom_eq_indepEdgeMeasure]
  let P : EdgeIdx N → unitInterval := fun _ ↦ p
  let pMat : Fin N → Fin N → ℝ := indepEdgeProbMatrix P
  have hG := isIndepEdgeRandomGraph_indepEdgeMeasure P
  have hp_entry (i j : Fin N) : pMat i j = if i = j then 0 else (p : ℝ) := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [pMat, P, indepEdgeProbMatrix, hij, hij.ne]
    · simp [pMat, indepEdgeProbMatrix]
    · have hnot : ¬ (i < j) := lt_asymm hji
      simp [pMat, P, indepEdgeProbMatrix, hji, hnot, hji.ne']
  have hcard_erase (i : Fin N) : ((Finset.univ.erase i).card : ℝ) = (N : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub hN, Nat.cast_one]
  have hdet_norm : ‖Matrix.of pMat‖ ≤ ((N : ℝ) - 1) * (p : ℝ) := by
    have hsymm : (Matrix.of pMat).IsSymm := by
      ext i j
      exact hG.2.1 j i
    refine (Matrix.l2_opNorm_le_maxRowL1_of_isSymm hsymm).trans ?_
    rw [Matrix.maxRowL1Norm_le_iff]
    have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hN)
    refine ⟨mul_nonneg hN1 p.2.1, fun i ↦ ?_⟩
    rw [Matrix.rowL1Norm_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Matrix.of_apply, hp_entry i i, ↓reduceIte, norm_zero, zero_add]
    have hterm : ∀ j ∈ Finset.univ.erase i, ‖pMat i j‖ = (p : ℝ) := fun j hj ↦ by
      rw [hp_entry i j, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm (Finset.ne_of_mem_erase hj)),
        Real.norm_of_nonneg p.2.1]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcard_erase i]
  have hvar_le : indepEdgeVarianceBound N pMat ≤ ((N : ℝ) - 1) * (p : ℝ) * (1 - (p : ℝ)) := by
    rw [indepEdgeVarianceBound_le_iff hN pMat]
    intro i
    have hterm : ∀ j ∈ Finset.univ.erase i, pMat i j * (1 - pMat i j) = (p : ℝ) * (1 - (p : ℝ)) :=
      fun j hj ↦ by
        rw [hp_entry i j, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm (Finset.ne_of_mem_erase hj))]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcard_erase i, mul_assoc]
  have her_eq : erSpectralRadiusBound N p ε =
      ((N : ℝ) - 1) * (p : ℝ) +
        matrixBernsteinThreshold N (((N : ℝ) - 1) * (p : ℝ) * (1 - (p : ℝ))) 1 ε := by
    rw [erSpectralRadiusBound_def, matrixBernsteinThreshold_def]
    have harg : 2 * (((N : ℝ) - 1) * (p : ℝ) * (1 - (p : ℝ))) * Real.log (2 * (N : ℝ) / ε) =
        2 * ((N : ℝ) - 1) * (p : ℝ) * (1 - (p : ℝ)) * Real.log (2 * (N : ℝ) / ε) := by ring
    rw [harg]
    ring
  rw [her_eq]
  exact graphSpectralRadius_le_of_fluctuation hN hG hε hdet_norm hvar_le

/-- **Stochastic Block Model spectral radius bound**: for `0 < N`, `0 < C`, a balanced community
assignment `community : Fin N → Fin C`
(`∀ c, (Finset.univ.filter fun i ↦ community i = c).card = N / C`),
within-community edge probabilities `pComm : Fin C → unitInterval`, between-community edge
probability `q : unitInterval`, and `0 < ε`, a random graph `G` drawn from
`sbmRandomGraph N C community pComm q` satisfies
`graphSpectralRadius G ≤ sbmSpectralRadiusBound N C (fun c ↦ (pComm c : ℝ)) q ε` with probability
strictly greater than `1 - ε`. -/
theorem sbm_spectralRadius_bound {N C : ℕ} (hN : 0 < N) (hC : 0 < C)
    (community : Fin N → Fin C)
    (hbal : ∀ c : Fin C, (Finset.univ.filter fun i : Fin N ↦ community i = c).card = N / C)
    (pComm : Fin C → unitInterval) (q : unitInterval) {ε : ℝ} (hε : 0 < ε) :
    1 - ε < (sbmRandomGraph N C community pComm q).real
      {G : SimpleGraph (Fin N) |
        graphSpectralRadius G ≤ sbmSpectralRadiusBound N C (fun c ↦ (pComm c : ℝ)) q ε} := by
  let P : EdgeIdx N → unitInterval := sbmEdgeProb community pComm q
  let pMat : Fin N → Fin N → ℝ := indepEdgeProbMatrix P
  have hG := isIndepEdgeRandomGraph_sbmRandomGraph N C community pComm q
  have hdiv_mul : C * (N / C) = N := by
    have hsum : ∑ c : Fin C, (Finset.univ.filter fun i : Fin N ↦ community i = c).card = N := by
      have hpart := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (Fin N))) (t := (Finset.univ : Finset (Fin C)))
        (f := community) (fun _ _ ↦ Finset.mem_univ _)
      simpa only [Finset.card_univ, Fintype.card_fin] using hpart.symm
    simp_rw [hbal] at hsum
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using hsum
  have hdvd : C ∣ N := ⟨N / C, hdiv_mul.symm⟩
  have hNC_pos : 1 ≤ N / C := by
    rcases Nat.eq_zero_or_pos (N / C) with h0 | hpos
    · rw [h0, mul_zero] at hdiv_mul
      exact absurd hdiv_mul.symm hN.ne'
    · exact hpos
  have hNC_le : N / C ≤ N := Nat.div_le_self N C
  have hNC_cast : ((N / C : ℕ) : ℝ) = (N : ℝ) / (C : ℝ) :=
    Nat.cast_div hdvd (Nat.cast_ne_zero.mpr hC.ne')
  have hsame_card (i : Fin N) :
      (((Finset.univ.erase i).filter fun j : Fin N ↦ community j = community i).card : ℝ) =
        (N : ℝ) / (C : ℝ) - 1 := by
    let Fc : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ community j = community i
    have hi_mem : i ∈ Fc := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
    have herase_eq : ((Finset.univ.erase i).filter fun j : Fin N ↦ community j = community i) =
        Fc.erase i := by
      ext j
      simp [Fc, and_comm]
    rw [herase_eq, Finset.card_erase_of_mem hi_mem, hbal (community i), Nat.cast_sub hNC_pos,
      Nat.cast_one, hNC_cast]
  have hdiff_card (i : Fin N) :
      (((Finset.univ.erase i).filter fun j : Fin N ↦ ¬ community j = community i).card : ℝ) =
        (N : ℝ) - (N : ℝ) / (C : ℝ) := by
    have hsum :
        ((Finset.univ.erase i).filter fun j : Fin N ↦ community j = community i).card +
          ((Finset.univ.erase i).filter fun j : Fin N ↦ ¬ community j = community i).card =
            (Finset.univ.erase i).card := by
      simpa only [Finset.card_eq_sum_ones] using
        Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i)
          (fun j : Fin N ↦ community j = community i) (fun _ ↦ 1)
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hsum
    have h1 : ((Finset.univ.erase i).filter fun j : Fin N ↦ community j = community i).card =
        N / C - 1 := by
      have h1r := hsame_card i
      rw [← hNC_cast, ← Nat.cast_one, ← Nat.cast_sub hNC_pos] at h1r
      exact Nat.cast_injective h1r
    have h2 : ((Finset.univ.erase i).filter fun j : Fin N ↦ ¬ community j = community i).card =
        N - N / C := by omega
    rw [h2, Nat.cast_sub hNC_le, hNC_cast]
  have hp_entry (i j : Fin N) :
      pMat i j = if i = j then 0
        else if community i = community j then (pComm (community i) : ℝ) else (q : ℝ) := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp only [pMat, P, indepEdgeProbMatrix, sbmEdgeProb, hij, ↓reduceDIte, hij.ne, ↓reduceIte]
      split_ifs
      · rfl
      · rfl
    · simp [pMat, indepEdgeProbMatrix]
    · have hnot : ¬ (i < j) := lt_asymm hji
      by_cases hc : community i = community j
      · simp [pMat, P, indepEdgeProbMatrix, sbmEdgeProb, hji, hnot, hji.ne', hc.symm]
      · have hc' : community j ≠ community i := fun h ↦ hc h.symm
        simp [pMat, P, indepEdgeProbMatrix, sbmEdgeProb, hji, hnot, hji.ne', hc, hc']
  let pMax : ℝ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hC⟩⟩)
    fun c : Fin C ↦ (pComm c : ℝ)
  let sigmaPMax : ℝ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hC⟩⟩)
    fun c : Fin C ↦ Real.sqrt ((pComm c : ℝ) * (1 - (pComm c : ℝ)))
  have hpMax_nn : 0 ≤ pMax :=
    (pComm ⟨0, hC⟩).2.1.trans (Finset.le_sup' (fun c : Fin C ↦ (pComm c : ℝ))
      (Finset.mem_univ ⟨0, hC⟩))
  have hNC_sub1_nn : 0 ≤ (N : ℝ) / (C : ℝ) - 1 := by
    rw [← hNC_cast, ← Nat.cast_one, ← Nat.cast_sub hNC_pos]
    exact Nat.cast_nonneg _
  have hN_subNC_nn : 0 ≤ (N : ℝ) - (N : ℝ) / (C : ℝ) := by
    rw [← hNC_cast, ← Nat.cast_sub hNC_le]
    exact Nat.cast_nonneg _
  have hsplit_bound (i : Fin N) (f : Fin N → ℝ) (a b : ℝ)
      (ha : ∀ j ∈ (Finset.univ.erase i).filter (fun j ↦ community j = community i), f j ≤ a)
      (hb : ∀ j ∈ (Finset.univ.erase i).filter (fun j ↦ ¬ community j = community i), f j = b) :
      ∑ j ∈ Finset.univ.erase i, f j ≤
        ((N : ℝ) - (N : ℝ) / (C : ℝ)) * b + ((N : ℝ) / (C : ℝ) - 1) * a := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i)
      (fun j : Fin N ↦ community j = community i)]
    have h1 := (Finset.sum_le_sum ha).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, hsame_card i])
    have h2 := (Finset.sum_congr rfl hb).trans
      (by rw [Finset.sum_const, nsmul_eq_mul, hdiff_card i])
    linarith
  have hdet_norm : ‖Matrix.of pMat‖ ≤
      ((N : ℝ) - (N : ℝ) / (C : ℝ)) * (q : ℝ) + ((N : ℝ) / (C : ℝ) - 1) * pMax := by
    have hsymm : (Matrix.of pMat).IsSymm := by
      ext i j
      exact hG.2.1 j i
    refine (Matrix.l2_opNorm_le_maxRowL1_of_isSymm hsymm).trans ?_
    rw [Matrix.maxRowL1Norm_le_iff]
    refine ⟨add_nonneg (mul_nonneg hN_subNC_nn q.2.1) (mul_nonneg hNC_sub1_nn hpMax_nn), fun i ↦ ?_⟩
    rw [Matrix.rowL1Norm_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Matrix.of_apply, hp_entry i i, ↓reduceIte, norm_zero, zero_add]
    refine hsplit_bound i (fun j ↦ ‖pMat i j‖) pMax (q : ℝ) (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    · obtain ⟨hj_ne, hj_c⟩ := Finset.mem_filter.mp hj
      rw [hp_entry i j, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm (Finset.ne_of_mem_erase hj_ne)),
        ite_eq_left_iff.mpr (fun h ↦ absurd hj_c.symm h),
        Real.norm_of_nonneg (pComm (community i)).2.1]
      exact Finset.le_sup' (fun c : Fin C ↦ (pComm c : ℝ)) (Finset.mem_univ (community i))
    · obtain ⟨hj_ne, hj_c⟩ := Finset.mem_filter.mp hj
      rw [hp_entry i j, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm (Finset.ne_of_mem_erase hj_ne)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm hj_c)), Real.norm_of_nonneg q.2.1]
  have hvar_le : indepEdgeVarianceBound N pMat ≤
      ((N : ℝ) - (N : ℝ) / (C : ℝ)) * ((q : ℝ) * (1 - (q : ℝ))) +
        ((N : ℝ) / (C : ℝ) - 1) * sigmaPMax ^ 2 := by
    rw [indepEdgeVarianceBound_le_iff hN pMat]
    intro i
    refine hsplit_bound i (fun j ↦ pMat i j * (1 - pMat i j)) (sigmaPMax ^ 2)
      ((q : ℝ) * (1 - (q : ℝ))) (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    · obtain ⟨hj_ne, hj_c⟩ := Finset.mem_filter.mp hj
      rw [hp_entry i j, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm (Finset.ne_of_mem_erase hj_ne)),
        ite_eq_left_iff.mpr (fun h ↦ absurd hj_c.symm h)]
      have hnn : 0 ≤ (pComm (community i) : ℝ) * (1 - (pComm (community i) : ℝ)) :=
        mul_nonneg (pComm (community i)).2.1 (sub_nonneg.mpr (pComm (community i)).2.2)
      have hsqrt_le : Real.sqrt ((pComm (community i) : ℝ) * (1 - (pComm (community i) : ℝ))) ≤
          sigmaPMax :=
        Finset.le_sup' (fun c : Fin C ↦ Real.sqrt ((pComm c : ℝ) * (1 - (pComm c : ℝ))))
          (Finset.mem_univ (community i))
      calc (pComm (community i) : ℝ) * (1 - (pComm (community i) : ℝ))
          = (Real.sqrt ((pComm (community i) : ℝ) * (1 - (pComm (community i) : ℝ)))) ^ 2 :=
            (Real.sq_sqrt hnn).symm
        _ ≤ sigmaPMax ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    · obtain ⟨hj_ne, hj_c⟩ := Finset.mem_filter.mp hj
      rw [hp_entry i j, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm (Finset.ne_of_mem_erase hj_ne)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm hj_c))]
  have hsbm_eq : sbmSpectralRadiusBound N C (fun c ↦ (pComm c : ℝ)) q ε =
      ((N : ℝ) - (N : ℝ) / (C : ℝ)) * (q : ℝ) + ((N : ℝ) / (C : ℝ) - 1) * pMax +
        matrixBernsteinThreshold N
          (((N : ℝ) - (N : ℝ) / (C : ℝ)) * ((q : ℝ) * (1 - (q : ℝ))) +
            ((N : ℝ) / (C : ℝ) - 1) * sigmaPMax ^ 2) 1 ε := by
    rw [sbmSpectralRadiusBound_def, matrixBernsteinThreshold_def]
    dsimp only
    simp only [hC, ↓reduceDIte, pMax, sigmaPMax, ← add_assoc]
    congr 1
    · congr 1
      congr 1
      congr 1
      ring
    · ring
  rw [hsbm_eq]
  exact graphSpectralRadius_le_of_fluctuation hN hG hε hdet_norm hvar_le

end ErdosRenyiAndSBM

end Papers.arxiv_2503_10186
