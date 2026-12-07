module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Dorchain, S. Nirmala Jenifer, Timoteo
   Carletti, "Turing patterns on adaptive networks", arXiv:2509.10124 (v2),
   https://arxiv.org/abs/2509.10124v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatrixTree.Laplacian
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Adaptive Network Reaction-Diffusion Model and Adaptive Mechanisms

This module formalizes Section 2 and Subsection 2.1
of *Turing patterns on adaptive networks* (`arXiv:2509.10124v2`), covering:

1. Underlying symmetric simple graphs `G : SimpleGraph V`, the unweighted network Laplacian
   `unweightedLaplacian G`, node strengths `s_i`, and the weighted time-varying
   Laplacian `weightedLaplacian G w = -(G.weightedLapMatrix w)`.
2. Global pattern amplitude `globalAmplitude` and local edge-wise pattern
   amplitude `localAmplitude`.
3. The coupled reaction-diffusion and link-weight ODE system and existence of stationary
homogeneous equilibria
   `(u*, v*, w₁*)`.
4. The quadratic and cubic adaptive
   response functions, their equilibria, derivatives at `w₁*`, sign regimes, and invariance of
   `(0, w₁*)`.

## Main declarations

- `unweightedLaplacian`, `weightedLaplacian`, `nodeStrength`
- `globalAmplitude`, `localAmplitude`
- `speciesURHS`, `speciesVRHS`, `adaptiveWeightRHS`, `IsAdaptiveRDTrajectory`
- `stationary_homogeneous_trajectory`
- `quadraticResponse`, `cubicResponse`

## Source correspondence

- `MainDocument.tex` Section 2, Eq. (1), Eq. (2), Eq. (3), Eq. (4).
- `MainDocument.tex` Subsection 2.1, Eq. (5), Eq. (6), Eq. (7).
- `MainDocument.tex` Subsection 2.2, Eq. (8), Eq. (10).
- `MainDocument.tex` Section 3, Eq. (18), Eq. (20), and Footnote 3.

## Formalization Notes

None for the definitions and identities in this module.
-/

namespace Papers.arxiv_2509_10124

open scoped BigOperators
open Matrix

public section

section Laplacians

variable {V : Type*}

/-- Negative-semidefinite unweighted Laplacian matrix `L_{ij} = a_{ij} - δ_{ij} ∑_l a_{il}` of a
symmetric simple network `G`. -/
noncomputable def unweightedLaplacian [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Matrix V V ℝ :=
  -(G.weightedLapMatrix fun _ _ ↦ 1)

theorem unweightedLaplacian_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    unweightedLaplacian G = -(G.weightedLapMatrix fun _ _ ↦ 1) := by
  unfold unweightedLaplacian
  rfl

@[simp]
theorem unweightedLaplacian_apply [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i j : V) :
    unweightedLaplacian G i j =
      if i = j then -(G.degree i : ℝ) else if G.Adj i j then 1 else 0 := by
  rw [unweightedLaplacian_def, Matrix.neg_apply, G.weightedLapMatrix_def, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, neg_inj]
    rw [G.degree_eq_sum_if_adj i]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [G.adj_comm]
  · simp only [hij, ↓reduceIte]
    split_ifs <;> simp

theorem unweightedLaplacian_eq_neg_lapMatrix [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    unweightedLaplacian G = -(G.lapMatrix ℝ) := by
  ext i j
  rw [unweightedLaplacian_apply, Matrix.neg_apply]
  have hlap : G.lapMatrix ℝ i j =
      if i = j then (G.degree i : ℝ) else if G.Adj i j then -1 else 0 := by
    have hmul := G.lapMatrix_mulVec_apply (R := ℝ) i (Pi.single j 1)
    have hlhs : (G.lapMatrix ℝ *ᵥ Pi.single j 1) i = G.lapMatrix ℝ i j := by
      simp
    rw [hlhs] at hmul
    rw [hmul]
    by_cases hij : i = j
    · subst hij
      have hmem : i ∉ G.neighborFinset i := by simp
      have hsum : ∑ u ∈ G.neighborFinset i, (Pi.single i (1 : ℝ) : V → ℝ) u = 0 :=
        Finset.sum_eq_zero fun u hu ↦ Pi.single_eq_of_ne (fun h ↦ by subst h; exact hmem hu) 1
      simp [hsum]
    · simp only [Pi.single_eq_of_ne hij, mul_zero, zero_sub, hij, ↓reduceIte]
      by_cases hadj : G.Adj i j
      · have hmem : j ∈ G.neighborFinset i := by simpa using hadj
        rw [← Finset.add_sum_erase _ _ hmem]
        have hsum : ∑ u ∈ (G.neighborFinset i).erase j, (Pi.single j (1 : ℝ) : V → ℝ) u = 0 :=
          Finset.sum_eq_zero fun u hu ↦ Pi.single_eq_of_ne (Finset.ne_of_mem_erase hu) 1
        simp [hadj, hsum]
      · have hmem : j ∉ G.neighborFinset i := by simpa using hadj
        have hsum : ∑ u ∈ G.neighborFinset i, (Pi.single j (1 : ℝ) : V → ℝ) u = 0 :=
          Finset.sum_eq_zero fun u hu ↦ Pi.single_eq_of_ne (fun h ↦ by subst h; exact hmem hu) 1
        simp [hadj, hsum]
  rw [hlap]
  split_ifs <;> simp

theorem unweightedLaplacian_isSymm [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    (unweightedLaplacian G).IsSymm := by
  rw [unweightedLaplacian_def, Matrix.IsSymm, Matrix.transpose_neg]
  congr 1
  exact G.isSymm_weightedLapMatrix (w := fun _ _ ↦ (1 : ℝ)) fun _ _ ↦ rfl

theorem neg_unweightedLaplacian_posSemidef [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    (-unweightedLaplacian G).PosSemidef := by
  classical
  rw [unweightedLaplacian_eq_neg_lapMatrix, neg_neg]
  exact G.posSemidef_lapMatrix (R := ℝ)

@[simp]
theorem sum_row_unweightedLaplacian [Fintype V] [DecidableEq V] (G : SimpleGraph V) (i : V) :
    ∑ j : V, unweightedLaplacian G i j = 0 := by
  rw [unweightedLaplacian_def]
  have h0 := G.sum_row_weightedLapMatrix_eq_zero (w := fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) i
  simp [Matrix.neg_apply, Finset.sum_neg_distrib, h0]

/-- Strength `s_i = ∑_j a_{ij} w_{ij}` of node `i` in a weighted network on `G`. -/
noncomputable def nodeStrength [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ) (i : V) : ℝ := by
  classical
  exact ∑ j : V, if G.Adj i j then w i j else 0

theorem nodeStrength_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (i : V) :
    nodeStrength G w i = ∑ j : V, if G.Adj i j then w i j else 0 := by
  unfold nodeStrength
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> rfl

/-- Negative-semidefinite weighted Laplacian matrix `ℒ_{ij} = a_{ij} w_{ij} - δ_{ij} s_i`, equal
to `-(G.weightedLapMatrix fun i j ↦ w j i)ᵀ` (and equal to
`-(G.weightedLapMatrix w)` whenever `w` is symmetric). -/
noncomputable def weightedLaplacian [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (w : V → V → ℝ) : Matrix V V ℝ :=
  -(G.weightedLapMatrix fun i j ↦ w j i)ᵀ

theorem weightedLaplacian_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : V → V → ℝ) :
    weightedLaplacian G w = -(G.weightedLapMatrix fun i j ↦ w j i)ᵀ := by
  unfold weightedLaplacian
  rfl

theorem weightedLaplacian_eq_neg_weightedLapMatrix [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {w : V → V → ℝ} (hw : ∀ i j, w i j = w j i) :
    weightedLaplacian G w = -(G.weightedLapMatrix w) := by
  rw [weightedLaplacian_def, neg_inj]
  have h1 : (G.weightedLapMatrix fun i j ↦ w j i) = G.weightedLapMatrix w := by
    congr 1
    ext i j
    exact hw j i
  rw [h1]
  exact (G.isSymm_weightedLapMatrix hw).eq

@[simp]
theorem weightedLaplacian_apply_same [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (w : V → V → ℝ) (i : V) :
    weightedLaplacian G w i i = -nodeStrength G w i := by
  classical
  rw [weightedLaplacian_def, Matrix.neg_apply, Matrix.transpose_apply,
    G.weightedLapMatrix_apply_same, nodeStrength_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [G.adj_comm]

@[simp]
theorem weightedLaplacian_apply_of_ne [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) {i j : V} (hij : i ≠ j) :
    weightedLaplacian G w i j = if G.Adj i j then w i j else 0 := by
  rw [weightedLaplacian_def, Matrix.neg_apply, Matrix.transpose_apply,
    G.weightedLapMatrix_apply_of_ne _ hij.symm]
  simp only [G.adj_comm]
  split_ifs <;> simp

theorem weightedLaplacian_isSymm [Fintype V] [DecidableEq V] (G : SimpleGraph V) {w : V → V → ℝ}
    (hw : ∀ i j, w i j = w j i) : (weightedLaplacian G w).IsSymm := by
  rw [weightedLaplacian_eq_neg_weightedLapMatrix G hw, Matrix.IsSymm, Matrix.transpose_neg]
  congr 1
  exact G.isSymm_weightedLapMatrix hw

@[simp]
theorem sum_row_weightedLaplacian [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (w : V → V → ℝ) (i : V) :
    ∑ j : V, weightedLaplacian G w i j = 0 := by
  rw [weightedLaplacian_def]
  have h0 := G.sum_col_weightedLapMatrix_eq_zero (fun a b ↦ w b a) i
  simp [Matrix.neg_apply, Matrix.transpose_apply, Finset.sum_neg_distrib, h0]

@[simp]
theorem weightedLaplacian_mulVec_const [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (w : V → V → ℝ) (c : ℝ) (i : V) :
    (weightedLaplacian G w *ᵥ fun _ ↦ c) i = 0 := by
  simp only [Matrix.mulVec, dotProduct, ← Finset.sum_mul, sum_row_weightedLaplacian G w i,
    zero_mul]

/-- Evaluating the weighted Laplacian at uniform edge weights `w_{ij} = w₀` yields
`w₀ • unweightedLaplacian G`. -/
theorem weightedLaplacian_const [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w₀ : ℝ) :
    weightedLaplacian G (fun _ _ ↦ w₀) = w₀ • unweightedLaplacian G := by
  classical
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [weightedLaplacian_apply_same, nodeStrength_def, Matrix.smul_apply,
      unweightedLaplacian_apply, ↓reduceIte, smul_eq_mul]
    have hdeg : (G.degree i : ℝ) = ∑ k : V, if G.Adj i k then (1 : ℝ) else 0 :=
      G.degree_eq_sum_if_adj i
    have hsum : (∑ k : V, if G.Adj i k then w₀ else 0) =
        w₀ * ∑ k : V, if G.Adj i k then (1 : ℝ) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring
    rw [hsum, ← hdeg]
    ring
  · simp only [weightedLaplacian_apply_of_ne G _ hij, Matrix.smul_apply,
      unweightedLaplacian_apply, hij, ↓reduceIte, smul_eq_mul]
    split_ifs <;> ring

/-- Linear additivity of the weighted Laplacian in the weight matrix:
`ℒ(w₁* + δw) = w₁* L + ℒ(δw)`. -/
theorem weightedLaplacian_const_add [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w₁Star : ℝ)
    (dw : V → V → ℝ) :
    weightedLaplacian G (fun i j ↦ w₁Star + dw i j) =
      w₁Star • unweightedLaplacian G + weightedLaplacian G dw := by
  classical
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.add_apply, weightedLaplacian_apply_same, nodeStrength_def,
      Matrix.smul_apply, unweightedLaplacian_apply, ↓reduceIte, smul_eq_mul]
    have hdeg : (G.degree i : ℝ) = ∑ k : V, if G.Adj i k then (1 : ℝ) else 0 :=
      G.degree_eq_sum_if_adj i
    have hsum : (∑ k : V, if G.Adj i k then w₁Star + dw i k else 0) =
        w₁Star * (∑ k : V, if G.Adj i k then (1 : ℝ) else 0) +
          ∑ k : V, if G.Adj i k then dw i k else 0 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring
    rw [hsum, ← hdeg]
    ring
  · simp only [Matrix.add_apply, weightedLaplacian_apply_of_ne G _ hij, Matrix.smul_apply,
      unweightedLaplacian_apply, hij, ↓reduceIte, smul_eq_mul]
    split_ifs <;> ring

end Laplacians

section AmplitudesAndSystem

variable {V : Type*}

/-- Global pattern amplitude `A(u, v) = (1 / (2n)) ∑_i [(u_i - u*)^2 + (v_i - v*)^2]`. Guarded
by `Nonempty V` when divided by `2 * Fintype.card V`. -/
noncomputable def globalAmplitude [Fintype V] (uStar vStar : ℝ) (u v : V → ℝ) : ℝ :=
  ∑ i : V, ((u i - uStar) ^ 2 + (v i - vStar) ^ 2) / (2 * (Fintype.card V : ℝ))

theorem globalAmplitude_def [Fintype V] (uStar vStar : ℝ) (u v : V → ℝ) :
    globalAmplitude uStar vStar u v =
      ∑ i : V, ((u i - uStar) ^ 2 + (v i - vStar) ^ 2) / (2 * (Fintype.card V : ℝ)) := by
  unfold globalAmplitude
  rfl

@[simp]
theorem globalAmplitude_self [Fintype V] (uStar vStar : ℝ) :
    globalAmplitude (V := V) uStar vStar (fun _ ↦ uStar) (fun _ ↦ vStar) = 0 := by
  simp [globalAmplitude_def]

theorem globalAmplitude_nonneg [Fintype V] (uStar vStar : ℝ) (u v : V → ℝ) :
    0 ≤ globalAmplitude uStar vStar u v := by
  rw [globalAmplitude_def]
  refine Finset.sum_nonneg fun i _ ↦ div_nonneg ?_ ?_
  · positivity
  · positivity

/-- Local edge-wise pattern amplitude
`A_{loc}(u_i, u_j, v_i, v_j) = ((u_i - u*)^2 + (u_j - u*)^2 + (v_i - v*)^2 + (v_j - v*)^2) / 4`. -/
noncomputable def localAmplitude (uStar vStar ui uj vi vj : ℝ) : ℝ :=
  ((ui - uStar) ^ 2 + (uj - uStar) ^ 2 + (vi - vStar) ^ 2 + (vj - vStar) ^ 2) / 4

theorem localAmplitude_def (uStar vStar ui uj vi vj : ℝ) :
    localAmplitude uStar vStar ui uj vi vj =
      ((ui - uStar) ^ 2 + (uj - uStar) ^ 2 + (vi - vStar) ^ 2 + (vj - vStar) ^ 2) / 4 := by
  unfold localAmplitude
  rfl

@[simp]
theorem localAmplitude_self (uStar vStar : ℝ) :
    localAmplitude uStar vStar uStar uStar vStar vStar = 0 := by
  simp [localAmplitude_def]

theorem localAmplitude_nonneg (uStar vStar ui uj vi vj : ℝ) :
    0 ≤ localAmplitude uStar vStar ui uj vi vj := by
  rw [localAmplitude_def]
  positivity

theorem localAmplitude_symm (uStar vStar ui uj vi vj : ℝ) :
    localAmplitude uStar vStar ui uj vi vj = localAmplitude uStar vStar uj ui vj vi := by
  simp only [localAmplitude_def]
  ring

/-- Right-hand side of the species `u` reaction-diffusion equation:
`du_i/dt = f(u_i, v_i) + D_u ∑_j ℒ_{ij} u_j`. -/
noncomputable def speciesURHS [Fintype V] [DecidableEq V] (G : SimpleGraph V) (f : ℝ → ℝ → ℝ)
    (D_u : ℝ) (u v : V → ℝ) (w : V → V → ℝ) (i : V) : ℝ :=
  f (u i) (v i) + D_u * (weightedLaplacian G w *ᵥ u) i

theorem speciesURHS_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (f : ℝ → ℝ → ℝ) (D_u : ℝ)
    (u v : V → ℝ) (w : V → V → ℝ) (i : V) :
    speciesURHS G f D_u u v w i = f (u i) (v i) + D_u * (weightedLaplacian G w *ᵥ u) i := by
  unfold speciesURHS
  rfl

/-- Right-hand side of the species `v` reaction-diffusion equation:
`dv_i/dt = g(u_i, v_i) + D_v ∑_j ℒ_{ij} v_j`. -/
noncomputable def speciesVRHS [Fintype V] [DecidableEq V] (G : SimpleGraph V) (g : ℝ → ℝ → ℝ)
    (D_v : ℝ) (u v : V → ℝ) (w : V → V → ℝ) (i : V) : ℝ :=
  g (u i) (v i) + D_v * (weightedLaplacian G w *ᵥ v) i

theorem speciesVRHS_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (g : ℝ → ℝ → ℝ) (D_v : ℝ)
    (u v : V → ℝ) (w : V → V → ℝ) (i : V) :
    speciesVRHS G g D_v u v w i = g (u i) (v i) + D_v * (weightedLaplacian G w *ᵥ v) i := by
  unfold speciesVRHS
  rfl

/-- Right-hand side of the link weight adaptation ODE:
`dw_{ij}/dt = a_{ij} (A* - A_{loc}(u_i, u_j, v_i, v_j)) k(w_{ij})`. -/
noncomputable def adaptiveWeightRHS (G : SimpleGraph V) (uStar vStar AStar : ℝ)
    (k : ℝ → ℝ) (u v : V → ℝ) (w : V → V → ℝ) (i j : V) : ℝ := by
  classical
  exact if G.Adj i j then (AStar - localAmplitude uStar vStar (u i) (u j) (v i) (v j)) * k (w i j)
    else 0

theorem adaptiveWeightRHS_def (G : SimpleGraph V) [DecidableRel G.Adj] (uStar vStar AStar : ℝ)
    (k : ℝ → ℝ) (u v : V → ℝ) (w : V → V → ℝ) (i j : V) :
    adaptiveWeightRHS G uStar vStar AStar k u v w i j =
      if G.Adj i j then (AStar - localAmplitude uStar vStar (u i) (u j) (v i) (v j)) * k (w i j)
      else 0 := by
  unfold adaptiveWeightRHS
  split_ifs <;> rfl

/-- Forward-time (`t ≥ 0`) solution trajectory predicate for the coupled adaptive network
reaction-diffusion system. -/
def IsAdaptiveRDTrajectory [Fintype V] [DecidableEq V] (G : SimpleGraph V) (f g : ℝ → ℝ → ℝ)
    (D_u D_v uStar vStar AStar : ℝ) (k : ℝ → ℝ) (u v : ℝ → V → ℝ) (w : ℝ → V → V → ℝ) : Prop :=
  (∀ t ≥ 0, ∀ i, HasDerivAt (fun s ↦ u s i) (speciesURHS G f D_u (u t) (v t) (w t) i) t) ∧
  (∀ t ≥ 0, ∀ i, HasDerivAt (fun s ↦ v s i) (speciesVRHS G g D_v (u t) (v t) (w t) i) t) ∧
  (∀ t ≥ 0, ∀ i j, HasDerivAt (fun s ↦ w s i j)
    (adaptiveWeightRHS G uStar vStar AStar k (u t) (v t) (w t) i j) t)

theorem isAdaptiveRDTrajectory_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (f g : ℝ → ℝ → ℝ)
    (D_u D_v uStar vStar AStar : ℝ) (k : ℝ → ℝ) (u v : ℝ → V → ℝ) (w : ℝ → V → V → ℝ) :
    IsAdaptiveRDTrajectory G f g D_u D_v uStar vStar AStar k u v w =
      ((∀ t ≥ 0, ∀ i, HasDerivAt (fun s ↦ u s i) (speciesURHS G f D_u (u t) (v t) (w t) i) t) ∧
       (∀ t ≥ 0, ∀ i, HasDerivAt (fun s ↦ v s i) (speciesVRHS G g D_v (u t) (v t) (w t) i) t) ∧
       (∀ t ≥ 0, ∀ i j, HasDerivAt (fun s ↦ w s i j)
         (adaptiveWeightRHS G uStar vStar AStar k (u t) (v t) (w t) i j) t)) := by
  unfold IsAdaptiveRDTrajectory
  rfl

/-- Existence of the stationary homogeneous equilibrium `u_i = u*`, `v_i = v*`, `w_{ij} = w₁*`
for the coupled adaptive system whenever
`f(u*, v*) = g(u*, v*) = 0` and `k(w₁*) = 0`. -/
theorem stationary_homogeneous_trajectory [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (f g : ℝ → ℝ → ℝ) (D_u D_v uStar vStar AStar w₁Star : ℝ) (k : ℝ → ℝ)
    (hf : f uStar vStar = 0) (hg : g uStar vStar = 0) (hk : k w₁Star = 0) :
    IsAdaptiveRDTrajectory G f g D_u D_v uStar vStar AStar k
      (fun _ _ ↦ uStar) (fun _ _ ↦ vStar) (fun _ _ _ ↦ w₁Star) := by
  classical
  refine ⟨fun t _ i ↦ ?_, fun t _ i ↦ ?_, fun t _ i j ↦ ?_⟩
  · have h0 : speciesURHS G f D_u (fun _ ↦ uStar) (fun _ ↦ vStar) (fun _ _ ↦ w₁Star) i = 0 := by
      simp [speciesURHS_def, hf]
    rw [h0]
    exact hasDerivAt_const t uStar
  · have h0 : speciesVRHS G g D_v (fun _ ↦ uStar) (fun _ ↦ vStar) (fun _ _ ↦ w₁Star) i = 0 := by
      simp [speciesVRHS_def, hg]
    rw [h0]
    exact hasDerivAt_const t vStar
  · have h0 : adaptiveWeightRHS G uStar vStar AStar k
        (fun _ ↦ uStar) (fun _ ↦ vStar) (fun _ _ ↦ w₁Star) i j = 0 := by
      simp [adaptiveWeightRHS_def, hk]
    rw [h0]
    exact hasDerivAt_const t w₁Star

end AmplitudesAndSystem

section AdaptiveResponses

/-- Quadratic (parabola-like / Hebbian) adaptive response function `k(w) = w(w₁* - w)`. -/
def quadraticResponse (w₁Star w : ℝ) : ℝ :=
  w * (w₁Star - w)

theorem quadraticResponse_def (w₁Star w : ℝ) :
    quadraticResponse w₁Star w = w * (w₁Star - w) := by
  unfold quadraticResponse
  rfl

@[simp]
theorem quadraticResponse_zero (w₁Star : ℝ) : quadraticResponse w₁Star 0 = 0 := by
  simp [quadraticResponse_def]

@[simp]
theorem quadraticResponse_eq_point (w₁Star : ℝ) : quadraticResponse w₁Star w₁Star = 0 := by
  simp [quadraticResponse_def]

theorem quadraticResponse_eq_zero_iff (w₁Star w : ℝ) :
    quadraticResponse w₁Star w = 0 ↔ w = 0 ∨ w = w₁Star := by
  simp [quadraticResponse_def, sub_eq_zero, eq_comm]

theorem quadraticResponse_pos_of_mem_Ioo {w₁Star w : ℝ} (h0 : 0 < w) (h1 : w < w₁Star) :
    0 < quadraticResponse w₁Star w := by
  rw [quadraticResponse_def]
  exact mul_pos h0 (sub_pos.mpr h1)

theorem hasDerivAt_quadraticResponse (w₁Star w : ℝ) :
    HasDerivAt (quadraticResponse w₁Star) (w₁Star - 2 * w) w := by
  have hfn : quadraticResponse w₁Star = fun x : ℝ ↦ x * (w₁Star - x) := by
    ext x
    exact quadraticResponse_def w₁Star x
  rw [hfn]
  have h1 : HasDerivAt (fun x : ℝ ↦ x * (w₁Star - x)) (1 * (w₁Star - w) + w * (0 - 1)) w :=
    (hasDerivAt_id w).mul ((hasDerivAt_const w w₁Star).sub (hasDerivAt_id w))
  convert h1 using 1
  ring

theorem deriv_quadraticResponse_at_eq (w₁Star : ℝ) :
    deriv (quadraticResponse w₁Star) w₁Star = -w₁Star := by
  rw [(hasDerivAt_quadraticResponse w₁Star w₁Star).deriv]
  ring

/-- Sign behavior of the quadratic weight drift `(A* - A_{loc}) k(w)` for `w ∈ (0, w₁*)`:
positive when `A_{loc} < A*` and negative when `A* < A_{loc}`. -/
theorem quadratic_drift_pos_of_lt {w₁Star w AStar Aloc : ℝ}
    (h0 : 0 < w) (h1 : w < w₁Star) (hA : Aloc < AStar) :
    0 < (AStar - Aloc) * quadraticResponse w₁Star w :=
  mul_pos (sub_pos.mpr hA) (quadraticResponse_pos_of_mem_Ioo h0 h1)

theorem quadratic_drift_neg_of_gt {w₁Star w AStar Aloc : ℝ}
    (h0 : 0 < w) (h1 : w < w₁Star) (hA : AStar < Aloc) :
    (AStar - Aloc) * quadraticResponse w₁Star w < 0 :=
  mul_neg_of_neg_of_pos (sub_neg.mpr hA) (quadraticResponse_pos_of_mem_Ioo h0 h1)

/-- Cubic (STDP-like) adaptive response function `k(w) = w(w₁* - w)(w₂* - w)`. -/
def cubicResponse (w₁Star w₂Star w : ℝ) : ℝ :=
  w * (w₁Star - w) * (w₂Star - w)

theorem cubicResponse_def (w₁Star w₂Star w : ℝ) :
    cubicResponse w₁Star w₂Star w = w * (w₁Star - w) * (w₂Star - w) := by
  unfold cubicResponse
  rfl

@[simp]
theorem cubicResponse_zero (w₁Star w₂Star : ℝ) : cubicResponse w₁Star w₂Star 0 = 0 := by
  simp [cubicResponse_def]

@[simp]
theorem cubicResponse_first (w₁Star w₂Star : ℝ) : cubicResponse w₁Star w₂Star w₁Star = 0 := by
  simp [cubicResponse_def]

@[simp]
theorem cubicResponse_second (w₁Star w₂Star : ℝ) : cubicResponse w₁Star w₂Star w₂Star = 0 := by
  simp [cubicResponse_def]

theorem cubicResponse_eq_zero_iff (w₁Star w₂Star w : ℝ) :
    cubicResponse w₁Star w₂Star w = 0 ↔ w = 0 ∨ w = w₁Star ∨ w = w₂Star := by
  simp [cubicResponse_def, mul_eq_zero, sub_eq_zero, eq_comm, or_assoc]

theorem cubicResponse_pos_of_mem_Ioo_left {w₁Star w₂Star w : ℝ}
    (h0 : 0 < w) (h1 : w < w₁Star) (h12 : w₁Star < w₂Star) :
    0 < cubicResponse w₁Star w₂Star w := by
  rw [cubicResponse_def]
  exact mul_pos (mul_pos h0 (sub_pos.mpr h1)) (sub_pos.mpr (lt_trans h1 h12))

theorem cubicResponse_neg_of_mem_Ioo_right {w₁Star w₂Star w : ℝ}
    (h01 : 0 < w₁Star) (h1 : w₁Star < w) (h2 : w < w₂Star) :
    cubicResponse w₁Star w₂Star w < 0 := by
  rw [cubicResponse_def]
  have hw : 0 < w := lt_trans h01 h1
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hw (sub_neg.mpr h1)) (sub_pos.mpr h2)

theorem hasDerivAt_cubicResponse (w₁Star w₂Star w : ℝ) :
    HasDerivAt (cubicResponse w₁Star w₂Star)
      ((w₁Star - w) * (w₂Star - w) - w * (w₂Star - w) - w * (w₁Star - w)) w := by
  have hfn : cubicResponse w₁Star w₂Star = fun x : ℝ ↦ x * (w₁Star - x) * (w₂Star - x) := by
    ext x
    exact cubicResponse_def w₁Star w₂Star x
  rw [hfn]
  have h1 : HasDerivAt (fun x : ℝ ↦ x * (w₁Star - x) * (w₂Star - x))
      ((1 * (w₁Star - w) + w * (0 - 1)) * (w₂Star - w) + w * (w₁Star - w) * (0 - 1)) w :=
    ((hasDerivAt_id w).mul ((hasDerivAt_const w w₁Star).sub (hasDerivAt_id w))).mul
      ((hasDerivAt_const w w₂Star).sub (hasDerivAt_id w))
  convert h1 using 1
  ring

theorem deriv_cubicResponse_at_first (w₁Star w₂Star : ℝ) :
    deriv (cubicResponse w₁Star w₂Star) w₁Star = -w₁Star * (w₂Star - w₁Star) := by
  rw [(hasDerivAt_cubicResponse w₁Star w₂Star w₁Star).deriv]
  ring

/-- When `A* < A_{loc}` in the cubic regime (`0 < w₁* < w₂*`), weights in `(0, w₁*)` drift toward
`0` while weights in `(w₁*, w₂*)` drift toward `w₂*`. -/
theorem cubic_drift_repels_from_first {w₁Star w₂Star w AStar Aloc : ℝ}
    (h01 : 0 < w₁Star) (h12 : w₁Star < w₂Star) (hA : AStar < Aloc) :
    (0 < w ∧ w < w₁Star → (AStar - Aloc) * cubicResponse w₁Star w₂Star w < 0) ∧
    (w₁Star < w ∧ w < w₂Star → 0 < (AStar - Aloc) * cubicResponse w₁Star w₂Star w) := by
  refine ⟨fun ⟨h0, h1⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · exact mul_neg_of_neg_of_pos (sub_neg.mpr hA) (cubicResponse_pos_of_mem_Ioo_left h0 h1 h12)
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr hA) (cubicResponse_neg_of_mem_Ioo_right h01 h1 h2)

/-- Non-degeneracy check on `K_4`: `unweightedLaplacian (⊤ : SimpleGraph (Fin 4))` has row sum
`0` and diagonal `-3`. -/
theorem nondegen_unweightedLaplacian_fin_four :
    unweightedLaplacian (⊤ : SimpleGraph (Fin 4)) 0 0 = -3 ∧
    ∑ j : Fin 4, unweightedLaplacian (⊤ : SimpleGraph (Fin 4)) 0 j = 0 := by
  refine ⟨?_, sum_row_unweightedLaplacian _ 0⟩
  simp [unweightedLaplacian_apply]

end AdaptiveResponses

end

end Papers.arxiv_2509_10124
