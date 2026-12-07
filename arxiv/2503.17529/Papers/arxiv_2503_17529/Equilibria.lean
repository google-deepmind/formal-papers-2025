module

/- Source paper attribution (adapted work):
Title: Network-Driven Global Stability Analysis: SVIRS Epidemic Model
Authors: Madhab Barman, Nachiketa Mishra
Source: arXiv:2503.17529 (v1), https://arxiv.org/abs/2503.17529, DOI: 10.1142/S0218339025500093
Copyright: Copyright (c) 2025 Madhab Barman, Nachiketa Mishra
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import Papers.arxiv_2503_17529.Model

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Equilibria, Next-Generation Matrix, and Basic Reproduction Number $\mathcal{R}_0$

This module formalizes the Equilibria subsection (compiled inside Section 1, `main.tex:196-293`)
of Barman and Mishra (`arXiv:2503.17529v1`):

1. **Disease-free equilibrium $\mathbf{D} = (S_0, V_0, 0, 0)$**: closed-form expressions
   `Papers.arxiv_2503_17529.dfeS`, `Papers.arxiv_2503_17529.dfeV`, verification of
   Eq. (1.5) (`main.tex:202-210`), strict positivity (`0 < S_0`, `0 < V_0`), conservation
   `S_0 + V_0 = N`, and uniqueness among uniform equilibria.
2. **Graph Laplacian matrix, next-generation matrix, and spectral radius $\mathcal{R}_0$**:
   real symmetric graph Laplacian matrix `Papers.arxiv_2503_17529.laplacianMatrix w`,
   transmission matrix `Papers.arxiv_2503_17529.transmissionMatrix P`, transition matrix
   `Papers.arxiv_2503_17529.transitionMatrix P w = (μ + γ) I - ε L`, strict
   positive-definiteness and invertibility of `Σ`, exact smallest eigenvalue `μ + γ` of `Σ`, and
   the exact spectral radius identity
   `ρ(T Σ⁻¹) = β (S_0 + σ V_0) / (μ + γ) = basicReproNum P` (Eqs. (1.6)–(1.7),
   `main.tex:240-247`).
3. **Endemic equilibrium $\mathbf{E} = (S_*, V_*, I_*, R_*)$**: the corrected quadratic equation
   `a I² + b I + c = 0` (`Papers.arxiv_2503_17529.endemicQuadA`,
   `Papers.arxiv_2503_17529.endemicQuadB`, `Papers.arxiv_2503_17529.endemicQuadC`), existence
   and uniqueness of a positive endemic equilibrium whenever `R_0 > 1` (covering both the quadratic
   regime `σ > 0` and the linear boundary case `σ = 0`), and verification of the exact rational
   formulas for `(S_*, V_*, I_*, R_*)` solving Eq. (1.8) (`main.tex:249-258`).

## Main declarations

- `Papers.arxiv_2503_17529.dfeS`, `Papers.arxiv_2503_17529.dfeV`,
  `Papers.arxiv_2503_17529.dfe_solves_eqs`, `Papers.arxiv_2503_17529.dfeS_add_dfeV`,
  `Papers.arxiv_2503_17529.dfeS_pos`, `Papers.arxiv_2503_17529.dfeV_pos`,
  `Papers.arxiv_2503_17529.dfe_unique`.
- `Papers.arxiv_2503_17529.laplacianMatrix`, `Papers.arxiv_2503_17529.transmissionMatrix`,
  `Papers.arxiv_2503_17529.transitionMatrix`, `Papers.arxiv_2503_17529.basicReproNum`,
  `Papers.arxiv_2503_17529.isPosDef_transitionMatrix`,
  `Papers.arxiv_2503_17529.transitionMatrix_minEigenvalue`,
  `Papers.arxiv_2503_17529.nextGenMatrix_realSpectralRadius_eq`.
- `Papers.arxiv_2503_17529.IsUniformEndemicEq`, `Papers.arxiv_2503_17529.endemicQuadA`,
  `Papers.arxiv_2503_17529.endemicQuadB`, `Papers.arxiv_2503_17529.endemicQuadC`,
  `Papers.arxiv_2503_17529.endemicQuadC_eq`,
  `Papers.arxiv_2503_17529.endemic_existsUnique_of_R0_gt_one`.

## Source correspondence

- `main.tex` (Equilibria subsection compiled inside Section 1, `main.tex:196-293`):
  - Eq. (1.5) (`main.tex:202-210`): `Papers.arxiv_2503_17529.dfeS`,
    `Papers.arxiv_2503_17529.dfeV`, `Papers.arxiv_2503_17529.dfe_solves_eqs`,
    `Papers.arxiv_2503_17529.dfe_unique`.
  - Eqs. (1.6)–(1.7) (`main.tex:240-247`): `Papers.arxiv_2503_17529.laplacianMatrix`,
    `Papers.arxiv_2503_17529.transmissionMatrix`, `Papers.arxiv_2503_17529.transitionMatrix`,
    `Papers.arxiv_2503_17529.basicReproNum`,
    `Papers.arxiv_2503_17529.nextGenMatrix_realSpectralRadius_eq`.
  - Eqs. (1.8), (1.10), (1.12) (`main.tex:249-291`):
    `Papers.arxiv_2503_17529.IsUniformEndemicEq`, `Papers.arxiv_2503_17529.endemicQuadA`,
    `Papers.arxiv_2503_17529.endemicQuadB`, `Papers.arxiv_2503_17529.endemicQuadC`,
    `Papers.arxiv_2503_17529.endemic_existsUnique_of_R0_gt_one`.

## Formalization Notes

See `README.md#formalization-notes` for the printing discrepancies in Eqs. (1.10) and (1.12)
(`main.tex:269-292`, including the degenerate `σ = 0` linear case) and for the implicit `0 < μ`
and `[Nonempty V]` hypotheses used in the equilibrium and spectral-radius theorems.
-/

public section

open Matrix WeightedGraph
open scoped Matrix

namespace Papers.arxiv_2503_17529

/-! ### 1. Disease-Free Equilibrium and Basic Reproduction Number -/

/-- Disease-free equilibrium susceptible component `S_0 = (ξ + μ(1 - r)) / (μ + p + ξ) * N`. -/
@[expose] noncomputable def dfeS (P : Params) : ℝ :=
  (P.ξ + P.μ * (1 - P.r)) / (P.μ + P.p + P.ξ) * P.N

/-- Disease-free equilibrium vaccinated component `V_0 = (p + μ r) / (μ + p + ξ) * N`. -/
@[expose] noncomputable def dfeV (P : Params) : ℝ :=
  (P.p + P.μ * P.r) / (P.μ + P.p + P.ξ) * P.N

lemma dfeS_def (P : Params) :
    dfeS P = (P.ξ + P.μ * (1 - P.r)) / (P.μ + P.p + P.ξ) * P.N := rfl

lemma dfeV_def (P : Params) :
    dfeV P = (P.p + P.μ * P.r) / (P.μ + P.p + P.ξ) * P.N := rfl

/-- Basic reproduction number
`\mathcal{R}_0 = β (S_0 + σ V_0) / (μ + γ)`. -/
@[expose] noncomputable def basicReproNum (P : Params) : ℝ :=
  P.β * (dfeS P + P.σ * dfeV P) / (P.μ + P.γ)

lemma basicReproNum_def (P : Params) :
    basicReproNum P = P.β * (dfeS P + P.σ * dfeV P) / (P.μ + P.γ) := rfl

/-- Explicit rational formula for `\mathcal{R}_0` matching Eq. (1.7) (`main.tex:246`). -/
theorem basicReproNum_eq (P : Params) :
    basicReproNum P =
      P.β * ((P.ξ + (1 - P.r) * P.μ) + P.σ * (P.p + P.μ * P.r)) * P.N /
        ((P.γ + P.μ) * (P.μ + P.p + P.ξ)) := by
  simp only [basicReproNum_def, dfeS_def, dfeV_def]
  by_cases h1 : P.μ + P.p + P.ξ = 0
  · simp [h1]
  · by_cases h2 : P.μ + P.γ = 0
    · have h2' : P.γ + P.μ = 0 := by linarith
      simp [h2, h2']
    · have h2' : P.γ + P.μ ≠ 0 := by intro h; exact h2 (by linarith)
      field_simp [h1, h2, h2']
      ring

/-- Positivity of the denominator `μ + p + ξ` when `μ > 0`. -/
lemma denom_pos {P : Params} (hμ : 0 < P.μ) : 0 < P.μ + P.p + P.ξ := by
  linarith [P.p_nonneg, P.ξ_nonneg]

/-- Strict positivity `0 < S_0` when `μ > 0`. -/
theorem dfeS_pos {P : Params} (hμ : 0 < P.μ) : 0 < dfeS P := by
  rw [dfeS_def]
  have hnum : 0 < P.ξ + P.μ * (1 - P.r) := by
    nlinarith [P.ξ_nonneg, P.one_sub_r_pos]
  exact mul_pos (div_pos hnum (denom_pos hμ)) P.N_pos

/-- Strict positivity `0 < V_0` when `μ > 0`. -/
theorem dfeV_pos {P : Params} (hμ : 0 < P.μ) : 0 < dfeV P := by
  rw [dfeV_def]
  have hnum : 0 < P.p + P.μ * P.r := by
    nlinarith [P.p_nonneg, P.r_pos]
  exact mul_pos (div_pos hnum (denom_pos hμ)) P.N_pos

/-- Total population conservation at the disease-free equilibrium: `S_0 + V_0 = N`. -/
theorem dfeS_add_dfeV {P : Params} (hμ : 0 < P.μ) : dfeS P + dfeV P = P.N := by
  have hd : P.μ + P.p + P.ξ ≠ 0 := (denom_pos hμ).ne'
  simp only [dfeS_def, dfeV_def]
  field_simp [hd]
  ring

/-- The disease-free equilibrium `(S_0, V_0, 0, 0)` satisfies the algebraic system
Eq. (1.5) (`main.tex:202-210`) and Eq. (2.2) (`main.tex:347-354`). -/
theorem dfe_solves_eqs {P : Params} (hμ : 0 < P.μ) :
    P.μ * (1 - P.r) * P.N - (P.μ + P.p) * dfeS P + P.ξ * dfeV P = 0 ∧
    P.μ * P.r * P.N + P.p * dfeS P - (P.μ + P.ξ) * dfeV P = 0 := by
  have hd : P.μ + P.p + P.ξ ≠ 0 := (denom_pos hμ).ne'
  simp only [dfeS_def, dfeV_def]
  constructor <;> (field_simp [hd]; ring)

/-- Uniqueness of the disease-free equilibrium: any solution `(S, V, 0, R)` of
Eq. (1.5) (`main.tex:202-210`) with `μ > 0` equals `(S_0, V_0, 0, 0)`. -/
theorem dfe_unique {P : Params} (hμ : 0 < P.μ) {S V_ R : ℝ}
    (h1 : P.μ * (1 - P.r) * P.N - (P.μ + P.p) * S + P.ξ * V_ + P.η * R = 0)
    (h2 : P.μ * P.r * P.N + P.p * S - (P.μ + P.ξ) * V_ = 0)
    (h3 : -(P.μ + P.η) * R = 0) :
    S = dfeS P ∧ V_ = dfeV P ∧ R = 0 := by
  have hR : R = 0 := by
    have hμη : P.μ + P.η ≠ 0 := by linarith [P.η_nonneg]
    have : (P.μ + P.η) * R = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hμη
  subst hR
  have hsum : S + V_ = P.N := by
    have : P.μ * (S + V_ - P.N) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left hμ.ne'
    linarith
  have hd : P.μ + P.p + P.ξ ≠ 0 := (denom_pos hμ).ne'
  have hS : S = dfeS P := by
    rw [dfeS_def]
    have hV_eq : V_ = P.N - S := by linarith
    have hlin : (P.μ + P.p + P.ξ) * S = (P.ξ + P.μ * (1 - P.r)) * P.N := by
      have h1' := h1
      rw [hV_eq] at h1'
      linarith
    field_simp [hd]
    linarith
  have hV : V_ = dfeV P := by
    linarith [dfeS_add_dfeV hμ]
  exact ⟨hS, hV, rfl⟩

/-- The spatially uniform constant trajectory `(S_0, V_0, 0, 0)` is a global solution of the full
networked SVIRS system. -/
theorem dfe_isFullSolution {V : Type*} [Fintype V] {P : Params} (hμ : 0 < P.μ)
    (w : V → V → ℝ) :
    IsFullSolution P w (fun _ _ ↦ dfeS P) (fun _ _ ↦ dfeV P) (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
  obtain ⟨h1, h2⟩ := dfe_solves_eqs hμ
  intro t _ x
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert hasDerivAt_const t (dfeS P) using 1
    simp only [rhsS_def, graphLaplacian_const, Pi.zero_apply, mul_zero, add_zero]
    linarith
  · convert hasDerivAt_const t (dfeV P) using 1
    simp only [rhsV_def, graphLaplacian_const, Pi.zero_apply, mul_zero, sub_zero]
    linarith
  · convert hasDerivAt_const t (0 : ℝ) using 1
    simp [rhsI_def]
  · convert hasDerivAt_const t (0 : ℝ) using 1
    simp [rhsR_def]

/-! ### 2. Graph Laplacian Matrix and Next-Generation Spectral Radius -/

section NextGenMatrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The weighted graph Laplacian matrix `L` of the Equilibria subsection (`main.tex:227-233`):
`L_{ij} = w(i, j)` for `j ≠ i`, and `L_{ii} = -∑_{k} w(i, k)` (assuming `w(i, i) = 0`),
so that `(L *ᵥ u) i = graphLaplacian w u i`. -/
@[expose] noncomputable def laplacianMatrix (w : V → V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if i = j then -(∑ k : V, w i k) else w i j

lemma laplacianMatrix_apply (w : V → V → ℝ) (i j : V) :
    laplacianMatrix w i j = if i = j then -(∑ k : V, w i k) else w i j := rfl

/-- Action of `laplacianMatrix w` on a vector `u` matches `WeightedGraph.graphLaplacian w u`. -/
theorem laplacianMatrix_mulVec_eq {w : V → V → ℝ} (hw : ∀ i, w i i = 0) (u : V → ℝ) (i : V) :
    (laplacianMatrix w *ᵥ u) i = graphLaplacian w u i := by
  rw [mulVec, dotProduct, graphLaplacian_apply]
  have h1 : ∑ j : V, laplacianMatrix w i j * u j =
      (∑ j : V, w i j * u j) - (∑ k : V, w i k) * u i := by
    have hsplit : ∀ j : V, laplacianMatrix w i j * u j =
        w i j * u j + (if i = j then -(∑ k : V, w i k) * u i else 0) := by
      intro j
      rw [laplacianMatrix_apply]
      split_ifs with h
      · subst h; rw [hw i]; ring
      · ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ i]
    simp [sub_eq_add_neg]
  rw [h1]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]

/-- `laplacianMatrix w` is symmetric whenever `w` is symmetric. -/
theorem laplacianMatrix_isSymm {w : V → V → ℝ} (hw : ∀ i j, w i j = w j i) :
    (laplacianMatrix w).IsSymm := by
  ext i j
  simp only [transpose_apply, laplacianMatrix_apply]
  by_cases h : j = i
  · subst h; simp
  · have h' : i ≠ j := Ne.symm h
    simp [h, h', hw j i]

/-- The quadratic form of `-L` is nonnegative: `0 ≤ u ⬝ᵥ (-L *ᵥ u)`. -/
theorem dotProduct_neg_laplacianMatrix_nonneg {w : V → V → ℝ} (hw : IsGraphWeight w) (u : V → ℝ) :
    0 ≤ u ⬝ᵥ ((-laplacianMatrix w) *ᵥ u) := by
  have h : u ⬝ᵥ ((-laplacianMatrix w) *ᵥ u) = -(∑ i : V, u i * graphLaplacian w u i) := by
    rw [neg_mulVec, dotProduct_neg, dotProduct]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [laplacianMatrix_mulVec_eq hw.diag u i]
  rw [h]
  linarith [sum_mul_graphLaplacian_self_nonpos hw u]

/-- The next-generation transmission matrix `T = (β S_0 + β σ V_0) I_n`. -/
@[expose] noncomputable def transmissionMatrix (P : Params) : Matrix V V ℝ :=
  (P.β * (dfeS P + P.σ * dfeV P)) • (1 : Matrix V V ℝ)

/-- The next-generation transition matrix `Σ = (μ + γ) I_n - ε L`. -/
@[expose] noncomputable def transitionMatrix (P : Params) (w : V → V → ℝ) : Matrix V V ℝ :=
  (P.μ + P.γ) • (1 : Matrix V V ℝ) - P.ε • laplacianMatrix w

omit [Fintype V] in
lemma transmissionMatrix_def (P : Params) :
    transmissionMatrix (V := V) P = (P.β * (dfeS P + P.σ * dfeV P)) • (1 : Matrix V V ℝ) := rfl

lemma transitionMatrix_def (P : Params) (w : V → V → ℝ) :
    transitionMatrix P w = (P.μ + P.γ) • (1 : Matrix V V ℝ) - P.ε • laplacianMatrix w := rfl

/-- `Σ = (μ + γ) I_n - ε L` is real symmetric. -/
theorem transitionMatrix_isSymm (P : Params) {w : V → V → ℝ} (hw : ∀ i j, w i j = w j i) :
    (transitionMatrix P w).IsSymm := by
  rw [transitionMatrix_def]
  exact ((Matrix.isSymm_one.smul (P.μ + P.γ)).sub ((laplacianMatrix_isSymm hw).smul P.ε))

/-- Quadratic-form lower bound for `Σ`: `(μ + γ) (u ⬝ᵥ u) ≤ u ⬝ᵥ (Σ *ᵥ u)`. -/
theorem transitionMatrix_quad_ge (P : Params) {w : V → V → ℝ} (hw : IsGraphWeight w) (u : V → ℝ) :
    (P.μ + P.γ) * (u ⬝ᵥ u) ≤ u ⬝ᵥ (transitionMatrix P w *ᵥ u) := by
  rw [transitionMatrix_def, sub_mulVec, smul_mulVec, one_mulVec, smul_mulVec, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hneg : u ⬝ᵥ (laplacianMatrix w *ᵥ u) ≤ 0 := by
    have h1 := dotProduct_neg_laplacianMatrix_nonneg hw u
    rw [neg_mulVec, dotProduct_neg] at h1
    linarith
  nlinarith [P.ε_nonneg]

/-- `Σ = (μ + γ) I_n - ε L` acts as `(μ + γ)` on constant vectors `fun _ ↦ 1`. -/
theorem transitionMatrix_mulVec_const (P : Params) {w : V → V → ℝ} (hw : IsGraphWeight w) :
    transitionMatrix P w *ᵥ (fun _ : V ↦ (1 : ℝ)) = (P.μ + P.γ) • (fun _ : V ↦ (1 : ℝ)) := by
  ext i
  rw [transitionMatrix_def, sub_mulVec, smul_mulVec, one_mulVec, smul_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [laplacianMatrix_mulVec_eq hw.diag (fun _ ↦ (1 : ℝ)) i, graphLaplacian_const]
  simp

/-- `Σ = (μ + γ) I_n - ε L` is positive definite whenever `μ + γ > 0`. -/
theorem isPosDef_transitionMatrix {P : Params} (hμγ : 0 < P.μ + P.γ) {w : V → V → ℝ}
    (hw : IsGraphWeight w) :
    (transitionMatrix P w).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_iff_isSymm.mpr (transitionMatrix_isSymm P hw.symm), fun u hu ↦ ?_⟩
  have h1 := transitionMatrix_quad_ge P hw u
  have hdot : 0 < u ⬝ᵥ u := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
    have hterm : 0 < u i * u i := mul_self_pos.mpr hi
    have hle : u i * u i ≤ ∑ j : V, u j * u j :=
      Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (u j)) (Finset.mem_univ i)
    exact lt_of_lt_of_le hterm hle
  have hmul : 0 < (P.μ + P.γ) * (u ⬝ᵥ u) := mul_pos hμγ hdot
  simpa [star_trivial] using lt_of_lt_of_le hmul h1

/-- Invertibility of `Σ` (`IsUnit (transitionMatrix P w)`) whenever `μ + γ > 0`. -/
theorem isUnit_transitionMatrix {P : Params} (hμγ : 0 < P.μ + P.γ) {w : V → V → ℝ}
    (hw : IsGraphWeight w) :
    IsUnit (transitionMatrix P w) :=
  (isPosDef_transitionMatrix hμγ hw).isUnit

/-- The smallest eigenvalue of `Σ = (μ + γ) I_n - ε L` is exactly `μ + γ` (`main.tex:243`). -/
theorem transitionMatrix_minEigenvalue [Nonempty V] {P : Params} {w : V → V → ℝ}
    (hw : IsGraphWeight w) :
    (transitionMatrix_isSymm P hw.symm).minEigenvalue = P.μ + P.γ := by
  have hS := transitionMatrix_isSymm P hw.symm
  refine le_antisymm ?_ ?_
  · have h1 : (fun _ : V ↦ (1 : ℝ)) ≠ 0 := by
      obtain ⟨i₀⟩ := ‹Nonempty V›
      exact fun h ↦ one_ne_zero (congrFun h i₀)
    exact (hS.eigenvalue_mem_Icc_of_mulVec_eq_smul h1 (transitionMatrix_mulVec_const P hw)).1
  · obtain ⟨v, hv1, heig⟩ := hS.exists_unit_eigenvector_minEigenvalue
    have hq := transitionMatrix_quad_ge P hw v
    rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one, mul_one] at hq
    exact hq

/-- **Next-generation matrix spectral radius identity** (Eqs. (1.6) and (1.7) of
`arXiv:2503.17529v1`, `main.tex:240-247`): for a nonempty finite weighted undirected graph with
`μ > 0`, the real spectral radius of `T Σ⁻¹` equals
`basicReproNum P = β (S_0 + σ V_0) / (μ + γ)`. -/
theorem nextGenMatrix_realSpectralRadius_eq [Nonempty V] {P : Params} (hμ : 0 < P.μ)
    {w : V → V → ℝ} (hw : IsGraphWeight w) :
    (transmissionMatrix (V := V) P * (transitionMatrix P w)⁻¹).realSpectralRadius =
      basicReproNum P := by
  have hμγ : 0 < P.μ + P.γ := by linarith [P.γ_nonneg]
  set Sig := transitionMatrix P w
  set α : ℝ := P.β * (dfeS P + P.σ * dfeV P)
  have hα_nn : 0 ≤ α := by
    have hS0 := (dfeS_pos hμ).le
    have hV0 := (dfeV_pos hμ).le
    exact mul_nonneg P.β_nonneg (add_nonneg hS0 (mul_nonneg P.σ_nonneg hV0))
  have hSig_pos : Sig.PosDef := isPosDef_transitionMatrix hμγ hw
  have hSig_unit : IsUnit Sig := hSig_pos.isUnit
  have hSig_mul_inv : Sig * Sig⁻¹ = 1 :=
    mul_nonsing_inv Sig (isUnit_iff_isUnit_det Sig |>.mp hSig_unit)
  have hSig_inv_mul : Sig⁻¹ * Sig = 1 :=
    nonsing_inv_mul Sig (isUnit_iff_isUnit_det Sig |>.mp hSig_unit)
  have hSig_inv_symm : Sig⁻¹.IsSymm := by
    have hsym := transitionMatrix_isSymm P hw.symm
    rw [Matrix.IsSymm, transpose_nonsing_inv, hsym.eq]
  have hM_eq : transmissionMatrix (V := V) P * Sig⁻¹ = α • Sig⁻¹ := by
    rw [transmissionMatrix_def, smul_mul, one_mul]
  have hM_symm : (α • Sig⁻¹).IsSymm := hSig_inv_symm.smul α
  rw [hM_eq]
  -- Every eigenvalue `λ` of `α • Sig⁻¹` satisfies `0 ≤ λ ≤ α / (μ + γ)`, and `α / (μ + γ)` is
  -- attained on the constant vector `fun _ ↦ 1`.
  have h1_ne : (fun _ : V ↦ (1 : ℝ)) ≠ 0 := by
    obtain ⟨i₀⟩ := ‹Nonempty V›
    exact fun h ↦ one_ne_zero (congrFun h i₀)
  have heig_top : (α • Sig⁻¹) *ᵥ (fun _ : V ↦ (1 : ℝ)) =
      (α / (P.μ + P.γ)) • (fun _ : V ↦ (1 : ℝ)) := by
    have hSig1 := transitionMatrix_mulVec_const P hw
    have hinv1 : Sig⁻¹ *ᵥ (fun _ : V ↦ (1 : ℝ)) = (P.μ + P.γ)⁻¹ • (fun _ : V ↦ (1 : ℝ)) := by
      have h2 := congrArg (Sig⁻¹ *ᵥ ·) hSig1
      rw [mulVec_mulVec, hSig_inv_mul, one_mulVec, mulVec_smul] at h2
      have h3 := congrArg ((P.μ + P.γ)⁻¹ • ·) h2
      rw [smul_smul, inv_mul_cancel₀ hμγ.ne', one_smul] at h3
      exact h3.symm
    rw [smul_mulVec, hinv1, smul_smul, div_eq_mul_inv]
  have hspec_bounds : ∀ r : ℝ, ∀ v : V → ℝ, v ≠ 0 → (α • Sig⁻¹) *ᵥ v = r • v →
      0 ≤ r ∧ r ≤ α / (P.μ + P.γ) := by
    intro r v hv hrv
    set u : V → ℝ := Sig⁻¹ *ᵥ v
    have hu_ne : u ≠ 0 := by
      intro hu0
      have : v = 0 := by
        calc v = (1 : Matrix V V ℝ) *ᵥ v := (one_mulVec v).symm
          _ = (Sig * Sig⁻¹) *ᵥ v := by rw [hSig_mul_inv]
          _ = Sig *ᵥ u := by rw [mulVec_mulVec]
          _ = 0 := by rw [hu0, mulVec_zero]
      exact hv this
    have hSigu : Sig *ᵥ u = v := by
      dsimp [u]; rw [mulVec_mulVec, hSig_mul_inv, one_mulVec]
    have hdot_v : 0 < v ⬝ᵥ v := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
      exact lt_of_lt_of_le (mul_self_pos.mpr hi)
        (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i))
    have hdot_u : 0 < u ⬝ᵥ u := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hu_ne
      exact lt_of_lt_of_le (mul_self_pos.mpr hi)
        (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (u j)) (Finset.mem_univ i))
    have huv : u ⬝ᵥ v = u ⬝ᵥ (Sig *ᵥ u) := by rw [hSigu]
    have hSig_quad := transitionMatrix_quad_ge P hw u
    have hdot_uv_pos : 0 < u ⬝ᵥ v := lt_of_lt_of_le (mul_pos hμγ hdot_u) (huv ▸ hSig_quad)
    have hrv_eq : α • u = r • v := by simpa [u, smul_mulVec] using hrv
    -- Taking `u ⬝ᵥ ·` of `α • u = r • v` gives `α (u ⬝ᵥ u) = r (u ⬝ᵥ v)`.
    have hdot1 : α * (u ⬝ᵥ u) = r * (u ⬝ᵥ v) := by
      have := congrArg (u ⬝ᵥ ·) hrv_eq
      simpa [dotProduct_smul, smul_eq_mul] using this
    -- Taking `v ⬝ᵥ ·` of `α • u = r • v` gives `α (v ⬝ᵥ u) = r (v ⬝ᵥ v)`.
    have hdot2 : α * (u ⬝ᵥ v) = r * (v ⬝ᵥ v) := by
      have := congrArg (v ⬝ᵥ ·) hrv_eq
      rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm v u] at this
      exact this
    have hr_nn : 0 ≤ r := by
      have : 0 ≤ r * (u ⬝ᵥ v) := hdot1 ▸ mul_nonneg hα_nn hdot_u.le
      exact nonneg_of_mul_nonneg_left this hdot_uv_pos
    have hr_le : r ≤ α / (P.μ + P.γ) := by
      rw [le_div_iff₀ hμγ]
      have hstep : r * (P.μ + P.γ) * (u ⬝ᵥ u) ≤ α * (u ⬝ᵥ u) := by
        calc r * (P.μ + P.γ) * (u ⬝ᵥ u) = r * ((P.μ + P.γ) * (u ⬝ᵥ u)) := by ring
          _ ≤ r * (u ⬝ᵥ (Sig *ᵥ u)) := mul_le_mul_of_nonneg_left hSig_quad hr_nn
          _ = r * (u ⬝ᵥ v) := by rw [huv]
          _ = α * (u ⬝ᵥ u) := hdot1.symm
      exact le_of_mul_le_mul_right hstep hdot_u
    exact ⟨hr_nn, hr_le⟩
  rw [hM_symm.realSpectralRadius_eq_max_maxEigenvalue_neg_minEigenvalue]
  have hmax : hM_symm.maxEigenvalue = α / (P.μ + P.γ) := by
    refine le_antisymm ?_ ?_
    · obtain ⟨v, hv1, heig⟩ := hM_symm.exists_unit_eigenvector_maxEigenvalue
      have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
      exact (hspec_bounds _ v hv_ne heig).2
    · exact (hM_symm.eigenvalue_mem_Icc_of_mulVec_eq_smul h1_ne heig_top).2
  have hmin_nn : 0 ≤ hM_symm.minEigenvalue := by
    obtain ⟨v, hv1, heig⟩ := hM_symm.exists_unit_eigenvector_minEigenvalue
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    exact (hspec_bounds _ v hv_ne heig).1
  rw [hmax, max_eq_left (by linarith [div_nonneg hα_nn hμγ.le])]
  rfl

end NextGenMatrix

/-! ### 3. Endemic Equilibrium: Quadratic Equation, Existence, and Uniqueness -/

/-- A spatially uniform endemic equilibrium `(S, V, I, R)` with `S > 0, V > 0, I > 0, R ≥ 0`
solving the algebraic endemic equilibrium system Eq. (1.8) (`main.tex:249-258`). -/
@[expose] def IsUniformEndemicEq (P : Params) (S V_ I R : ℝ) : Prop :=
  0 < S ∧ 0 < V_ ∧ 0 < I ∧ 0 ≤ R ∧
  P.μ * (1 - P.r) * P.N - (P.μ + P.p) * S - P.β * S * I + P.ξ * V_ + P.η * R = 0 ∧
  P.μ * P.r * P.N + P.p * S - P.β * P.σ * V_ * I - (P.μ + P.ξ) * V_ = 0 ∧
  P.β * S + P.β * P.σ * V_ - (P.μ + P.γ) = 0 ∧
  P.γ * I - (P.μ + P.η) * R = 0

lemma isUniformEndemicEq_def (P : Params) (S V_ I R : ℝ) :
    IsUniformEndemicEq P S V_ I R =
      (0 < S ∧ 0 < V_ ∧ 0 < I ∧ 0 ≤ R ∧
       P.μ * (1 - P.r) * P.N - (P.μ + P.p) * S - P.β * S * I + P.ξ * V_ + P.η * R = 0 ∧
       P.μ * P.r * P.N + P.p * S - P.β * P.σ * V_ * I - (P.μ + P.ξ) * V_ = 0 ∧
       P.β * S + P.β * P.σ * V_ - (P.μ + P.γ) = 0 ∧
       P.γ * I - (P.μ + P.η) * R = 0) := rfl

/-- Total population conservation at any uniform endemic equilibrium: `S + V + I + R = N`. -/
theorem IsUniformEndemicEq.sum_eq_N {P : Params} (hμ : 0 < P.μ) {S V_ I R : ℝ}
    (hE : IsUniformEndemicEq P S V_ I R) : S + V_ + I + R = P.N := by
  obtain ⟨_, _, _, _, h1, h2, h3, h4⟩ := hE
  have hsum : P.μ * (P.N - (S + V_ + I + R)) = 0 := by nlinarith
  have := (mul_eq_zero.mp hsum).resolve_left hμ.ne'
  linarith

/-- Any uniform endemic equilibrium defines a constant global solution of the full networked SVIRS
system. -/
theorem IsUniformEndemicEq.isFullSolution {V : Type*} [Fintype V] {P : Params} {S V_ I R : ℝ}
    (hE : IsUniformEndemicEq P S V_ I R) (w : V → V → ℝ) :
    IsFullSolution P w (fun _ _ ↦ S) (fun _ _ ↦ V_) (fun _ _ ↦ I) (fun _ _ ↦ R) := by
  obtain ⟨_, _, _, _, h1, h2, h3, h4⟩ := hE
  intro t _ x
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert hasDerivAt_const t S using 1
    simp only [rhsS_def, graphLaplacian_const, Pi.zero_apply, mul_zero, zero_add]
    linarith
  · convert hasDerivAt_const t V_ using 1
    simp only [rhsV_def, graphLaplacian_const, Pi.zero_apply, mul_zero, zero_add]
    linarith
  · convert hasDerivAt_const t I using 1
    simp only [rhsI_def, graphLaplacian_const, Pi.zero_apply, mul_zero, zero_add]
    nlinarith
  · convert hasDerivAt_const t R using 1
    simp only [rhsR_def, graphLaplacian_const, Pi.zero_apply, mul_zero, zero_add]
    linarith

/-- Leading quadratic coefficient `a` for the endemic infection equation `a I² + b I + c = 0`
(Eq. (1.12), `main.tex:282-291`). -/
@[expose] noncomputable def endemicQuadA (P : Params) : ℝ :=
  P.β * P.σ * P.μ / (P.μ + P.η) * (P.μ + P.γ + P.η)

/-- Linear quadratic coefficient `b` for the endemic infection equation `a I² + b I + c = 0`
(corrected from `(\mu + \sigma)` to `(\mu + \xi)` in Eq. (1.12), `main.tex:286`). -/
@[expose] noncomputable def endemicQuadB (P : Params) : ℝ :=
  (P.μ + P.γ) * (P.σ * (P.μ + P.p) + (P.μ + P.ξ)) - P.μ * P.σ * P.β * P.N -
    (P.μ + P.ξ + P.σ * P.p) * (P.γ * P.η / (P.μ + P.η))

/-- Constant quadratic coefficient `c` for the endemic infection equation `a I² + b I + c = 0`
(Eq. (1.12), `main.tex:282-291`). -/
@[expose] noncomputable def endemicQuadC (P : Params) : ℝ :=
  P.μ * (P.μ + P.γ) * (P.μ + P.ξ + P.p) / P.β * (1 - basicReproNum P)

lemma endemicQuadA_def (P : Params) :
    endemicQuadA P = P.β * P.σ * P.μ / (P.μ + P.η) * (P.μ + P.γ + P.η) := rfl

lemma endemicQuadB_def (P : Params) :
    endemicQuadB P =
      (P.μ + P.γ) * (P.σ * (P.μ + P.p) + (P.μ + P.ξ)) - P.μ * P.σ * P.β * P.N -
        (P.μ + P.ξ + P.σ * P.p) * (P.γ * P.η / (P.μ + P.η)) := rfl

lemma endemicQuadC_def (P : Params) :
    endemicQuadC P = P.μ * (P.μ + P.γ) * (P.μ + P.ξ + P.p) / P.β * (1 - basicReproNum P) := rfl

/-- Expanded formula for `endemicQuadC P` matching the first line of `c` in Eq. (1.12). -/
theorem endemicQuadC_eq {P : Params} (hμ : 0 < P.μ) (hβ : 0 < P.β) :
    endemicQuadC P =
      (P.μ + P.γ) / P.β * ((P.μ + P.p) * (P.μ + P.ξ) - P.ξ * P.p) -
        P.μ * P.N * (P.ξ + (1 - P.r) * P.μ) - P.σ * P.μ * P.N * (P.p + P.r * P.μ) := by
  have hd : P.μ + P.p + P.ξ ≠ 0 := (denom_pos hμ).ne'
  have hμγ : P.μ + P.γ ≠ 0 := by linarith [P.γ_nonneg]
  rw [endemicQuadC_def, basicReproNum_def, dfeS_def, dfeV_def]
  field_simp [hd, hμγ, hβ.ne']
  ring

/-- Corrected rational formulas `(S(I), V(I), R(I))` expressing `(S, V, R)` in terms of `I`
(correcting the printing omissions in Eq. (1.10), `main.tex:269-275`). -/
@[expose] noncomputable def endemicDenom (P : Params) (I : ℝ) : ℝ :=
  (P.μ + P.p + P.β * I) * (P.μ + P.ξ + P.β * P.σ * I) - P.ξ * P.p

/-- Equilibrium recovered compartment `R(I) = γ I / (μ + η)` as a function of `I`. -/
@[expose] noncomputable def endemicR (P : Params) (I : ℝ) : ℝ :=
  P.γ * I / (P.μ + P.η)

/-- Equilibrium susceptible compartment `S(I)` as a function of `I` (corrected Eq. (1.10)). -/
@[expose] noncomputable def endemicS (P : Params) (I : ℝ) : ℝ :=
  (P.μ * P.N * (P.ξ + (1 - P.r) * (P.μ + P.β * P.σ * I)) +
    (P.μ + P.ξ + P.β * P.σ * I) * P.η * endemicR P I) / endemicDenom P I

/-- Equilibrium vaccinated compartment `V(I)` as a function of `I` (Eq. (1.10)). -/
@[expose] noncomputable def endemicV (P : Params) (I : ℝ) : ℝ :=
  (P.μ * P.N * (P.p + P.r * (P.μ + P.β * I)) + P.p * P.η * endemicR P I) / endemicDenom P I

lemma endemicDenom_pos {P : Params} (hμ : 0 < P.μ) {I : ℝ} (hI : 0 ≤ I) :
    0 < endemicDenom P I := by
  rw [endemicDenom]
  have h1 : 0 ≤ P.β * I := mul_nonneg P.β_nonneg hI
  have h2 : 0 ≤ P.β * P.σ * I := mul_nonneg (mul_nonneg P.β_nonneg P.σ_nonneg) hI
  nlinarith [P.p_nonneg, P.ξ_nonneg]

/-- Exact algebraic reduction: for `I > 0` (and `μ > 0`, `β > 0`), `(S, V, I, R)` solves
`IsUniformEndemicEq P` if and only if `S = endemicS P I`, `V = endemicV P I`, `R = endemicR P I`,
and `endemicQuadA P * I^2 + endemicQuadB P * I + endemicQuadC P = 0`. -/
theorem isUniformEndemicEq_iff_quad {P : Params} (hμ : 0 < P.μ) (hβ : 0 < P.β)
    {S V_ I R : ℝ} (hI : 0 < I) :
    IsUniformEndemicEq P S V_ I R ↔
      S = endemicS P I ∧ V_ = endemicV P I ∧ R = endemicR P I ∧
      endemicQuadA P * I ^ 2 + endemicQuadB P * I + endemicQuadC P = 0 := by
  have hD : 0 < endemicDenom P I := endemicDenom_pos hμ hI.le
  have hμη : 0 < P.μ + P.η := by linarith [P.η_nonneg]
  have hS_pos_of : 0 < endemicS P I := by
    rw [endemicS, endemicR]
    refine div_pos ?_ hD
    have h1 : 0 < P.μ * P.N * (P.ξ + (1 - P.r) * (P.μ + P.β * P.σ * I)) := by
      have : 0 < P.ξ + (1 - P.r) * (P.μ + P.β * P.σ * I) := by
        nlinarith [P.ξ_nonneg, P.one_sub_r_pos, mul_nonneg (mul_nonneg P.β_nonneg P.σ_nonneg) hI.le]
      exact mul_pos (mul_pos hμ P.N_pos) this
    have h2 : 0 ≤ (P.μ + P.ξ + P.β * P.σ * I) * P.η * (P.γ * I / (P.μ + P.η)) := by
      have : 0 ≤ P.μ + P.ξ + P.β * P.σ * I := by
        nlinarith [P.ξ_nonneg, mul_nonneg (mul_nonneg P.β_nonneg P.σ_nonneg) hI.le]
      exact mul_nonneg (mul_nonneg this P.η_nonneg)
        (div_nonneg (mul_nonneg P.γ_nonneg hI.le) hμη.le)
    linarith
  have hV_pos_of : 0 < endemicV P I := by
    rw [endemicV, endemicR]
    refine div_pos ?_ hD
    have h1 : 0 < P.μ * P.N * (P.p + P.r * (P.μ + P.β * I)) := by
      have : 0 < P.p + P.r * (P.μ + P.β * I) := by
        nlinarith [P.p_nonneg, P.r_pos, mul_nonneg P.β_nonneg hI.le]
      exact mul_pos (mul_pos hμ P.N_pos) this
    have h2 : 0 ≤ P.p * P.η * (P.γ * I / (P.μ + P.η)) :=
      mul_nonneg (mul_nonneg P.p_nonneg P.η_nonneg)
        (div_nonneg (mul_nonneg P.γ_nonneg hI.le) hμη.le)
    linarith
  have hR_nn_of : 0 ≤ endemicR P I :=
    div_nonneg (mul_nonneg P.γ_nonneg hI.le) hμη.le
  -- Algebraic identity linking eq. 3 evaluated at `(endemicS, endemicV)` to the quadratic:
  -- `((μ + γ) - β S - β σ V) * (endemicDenom / β) = a I² + b I + c`.
  have hpoly_id :
      (P.μ + P.γ - P.β * endemicS P I - P.β * P.σ * endemicV P I) * (endemicDenom P I / P.β) =
      endemicQuadA P * I ^ 2 + endemicQuadB P * I + endemicQuadC P := by
    rw [endemicQuadC_eq hμ hβ, endemicQuadA_def, endemicQuadB_def,
      endemicS, endemicV, endemicR]
    field_simp [hD.ne', hμη.ne', hβ.ne']
    rw [endemicDenom]
    ring
  -- Check that `(endemicS, endemicV, endemicR)` solves eqs. 1, 2, 4 identically:
  have hsol124 :
      P.μ * (1 - P.r) * P.N - (P.μ + P.p) * endemicS P I - P.β * endemicS P I * I +
        P.ξ * endemicV P I + P.η * endemicR P I = 0 ∧
      P.μ * P.r * P.N + P.p * endemicS P I - P.β * P.σ * endemicV P I * I -
        (P.μ + P.ξ) * endemicV P I = 0 ∧
      P.γ * I - (P.μ + P.η) * endemicR P I = 0 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [endemicS, endemicV, endemicR]
      field_simp [hD.ne', hμη.ne']
      rw [endemicDenom]; ring
    · rw [endemicS, endemicV, endemicR]
      field_simp [hD.ne', hμη.ne']
      rw [endemicDenom]; ring
    · rw [endemicR]; field_simp [hμη.ne']; ring
  constructor
  · rintro ⟨_, _, _, _, h1, h2, h3, h4⟩
    have hReq : R = endemicR P I := by
      rw [endemicR, eq_div_iff hμη.ne']; linarith
    subst hReq
    have hSeq : S = endemicS P I := by
      have hdet : endemicDenom P I * S = endemicDenom P I * endemicS P I := by
        rw [endemicS, mul_div_cancel₀ _ hD.ne', endemicDenom]
        have hcomb :
            (P.μ + P.ξ + P.β * P.σ * I) *
              (P.μ * (1 - P.r) * P.N - (P.μ + P.p) * S - P.β * S * I + P.ξ * V_ +
                P.η * endemicR P I) +
            P.ξ * (P.μ * P.r * P.N + P.p * S - P.β * P.σ * V_ * I - (P.μ + P.ξ) * V_) = 0 := by
          rw [h1, h2]; ring
        linarith
      exact mul_left_cancel₀ hD.ne' hdet
    have hVeq : V_ = endemicV P I := by
      have hdet : endemicDenom P I * V_ = endemicDenom P I * endemicV P I := by
        rw [endemicV, mul_div_cancel₀ _ hD.ne', endemicDenom]
        have hcomb :
            P.p * (P.μ * (1 - P.r) * P.N - (P.μ + P.p) * S - P.β * S * I + P.ξ * V_ +
                P.η * endemicR P I) +
            (P.μ + P.p + P.β * I) *
              (P.μ * P.r * P.N + P.p * S - P.β * P.σ * V_ * I - (P.μ + P.ξ) * V_) = 0 := by
          rw [h1, h2]; ring
        linarith
      exact mul_left_cancel₀ hD.ne' hdet
    refine ⟨hSeq, hVeq, rfl, ?_⟩
    rw [← hpoly_id, ← hSeq, ← hVeq]
    have : P.μ + P.γ - P.β * S - P.β * P.σ * V_ = 0 := by linarith
    rw [this, zero_mul]
  · rintro ⟨rfl, rfl, rfl, hq⟩
    refine ⟨hS_pos_of, hV_pos_of, hI, hR_nn_of, hsol124.1, hsol124.2.1, ?_, hsol124.2.2⟩
    have hDB : endemicDenom P I / P.β ≠ 0 := (div_pos hD hβ).ne'
    have h0 : (P.μ + P.γ - P.β * endemicS P I - P.β * P.σ * endemicV P I) *
        (endemicDenom P I / P.β) = 0 := hpoly_id.trans hq
    have := (mul_eq_zero.mp h0).resolve_right hDB
    linarith

/-- **Existence and uniqueness of the endemic equilibrium when `\mathcal{R}_0 > 1`**
(Equilibria subsection compiled inside Section 1, `main.tex:248-292`, covering both `σ > 0`
via the quadratic formula and the boundary case `σ = 0` where `a = 0` and `b > 0`). -/
theorem endemic_existsUnique_of_R0_gt_one {P : Params} (hμ : 0 < P.μ)
    (hR0 : 1 < basicReproNum P) :
    ∃! E : ℝ × ℝ × ℝ × ℝ, IsUniformEndemicEq P E.1 E.2.1 E.2.2.1 E.2.2.2 := by
  have hβ : 0 < P.β := by
    by_contra h
    have hβ0 : P.β = 0 := le_antisymm (not_lt.mp h) P.β_nonneg
    simp [basicReproNum_def, hβ0] at hR0
    linarith
  have hμγ : 0 < P.μ + P.γ := by linarith [P.γ_nonneg]
  have hμη : 0 < P.μ + P.η := by linarith [P.η_nonneg]
  have hc_neg : endemicQuadC P < 0 := by
    rw [endemicQuadC_def]
    have hpos : 0 < P.μ * (P.μ + P.γ) * (P.μ + P.ξ + P.p) / P.β := by
      have : 0 < P.μ + P.ξ + P.p := by linarith [P.ξ_nonneg, P.p_nonneg]
      positivity
    nlinarith
  rcases P.σ_nonneg.eq_or_lt with hσ0 | hσ_pos
  · -- Linear boundary case `σ = 0`: `a = 0`, `b > 0`, unique positive root `I_* = -c / b`.
    have ha0 : endemicQuadA P = 0 := by simp [endemicQuadA_def, ← hσ0]
    have hb_pos : 0 < endemicQuadB P := by
      rw [endemicQuadB_def, ← hσ0]
      have hsimp : (P.μ + P.γ) * (0 * (P.μ + P.p) + (P.μ + P.ξ)) - P.μ * 0 * P.β * P.N -
          (P.μ + P.ξ + 0 * P.p) * (P.γ * P.η / (P.μ + P.η)) =
          (P.μ + P.ξ) * (P.μ * (P.μ + P.γ + P.η) / (P.μ + P.η)) := by
        field_simp [hμη.ne']; ring
      rw [hsimp]
      have h1 : 0 < P.μ + P.ξ := by linarith [P.ξ_nonneg]
      have h2 : 0 < P.μ + P.γ + P.η := by linarith [P.γ_nonneg, P.η_nonneg]
      positivity
    set Istar : ℝ := -endemicQuadC P / endemicQuadB P
    have hIstar_pos : 0 < Istar := div_pos (neg_pos.mpr hc_neg) hb_pos
    refine ⟨(endemicS P Istar, endemicV P Istar, Istar, endemicR P Istar), ?_, ?_⟩
    · dsimp only
      rw [isUniformEndemicEq_iff_quad hμ hβ hIstar_pos]
      refine ⟨rfl, rfl, rfl, ?_⟩
      rw [ha0, zero_mul, zero_add]
      dsimp [Istar]; field_simp [hb_pos.ne']; ring
    · rintro ⟨S, V_, I, R⟩ hE
      dsimp only at hE
      have hIpos : 0 < I := hE.2.2.1
      rw [isUniformEndemicEq_iff_quad hμ hβ hIpos] at hE
      obtain ⟨rfl, rfl, rfl, hq⟩ := hE
      rw [ha0, zero_mul, zero_add] at hq
      have hIeq : I = Istar := by
        dsimp [Istar]; rw [eq_div_iff hb_pos.ne']; linarith
      subst hIeq
      rfl
  · -- Quadratic regime `σ > 0`: `a > 0`, `c < 0`, unique positive root
    -- `I_* = (-b + √(b² - 4 a c)) / (2 a)`.
    have ha_pos : 0 < endemicQuadA P := by
      rw [endemicQuadA_def]
      have h1 : 0 < P.μ + P.γ + P.η := by linarith [P.γ_nonneg, P.η_nonneg]
      positivity
    set a := endemicQuadA P
    set b := endemicQuadB P
    set c := endemicQuadC P
    set disc := b ^ 2 - 4 * a * c
    have hdisc_gt : b ^ 2 < disc := by dsimp [disc]; nlinarith
    have hdisc_pos : 0 < disc := lt_of_le_of_lt (sq_nonneg b) hdisc_gt
    have hsqrt_gt : |b| < Real.sqrt disc := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg b) hdisc_gt
    have hsqrt_gt_b : b < Real.sqrt disc := lt_of_le_of_lt (le_abs_self b) hsqrt_gt
    set Istar : ℝ := (-b + Real.sqrt disc) / (2 * a)
    have hIstar_pos : 0 < Istar := div_pos (by linarith) (by positivity)
    refine ⟨(endemicS P Istar, endemicV P Istar, Istar, endemicR P Istar), ?_, ?_⟩
    · dsimp only
      rw [isUniformEndemicEq_iff_quad hμ hβ hIstar_pos]
      refine ⟨rfl, rfl, rfl, ?_⟩
      change a * Istar ^ 2 + b * Istar + c = 0
      dsimp [Istar]
      have hsq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt hdisc_pos.le
      field_simp [ha_pos.ne']
      nlinarith [hsq]
    · rintro ⟨S, V_, I, R⟩ hE
      dsimp only at hE
      have hIpos : 0 < I := hE.2.2.1
      rw [isUniformEndemicEq_iff_quad hμ hβ hIpos] at hE
      obtain ⟨rfl, rfl, rfl, hq⟩ := hE
      have hq' : a * I ^ 2 + b * I + c = 0 := hq
      have hcompl : (2 * a * I + b) ^ 2 = Real.sqrt disc ^ 2 := by
        rw [Real.sq_sqrt hdisc_pos.le]
        dsimp [disc]
        nlinarith [hq']
      have hlin : 2 * a * I + b = Real.sqrt disc ∨ 2 * a * I + b = -Real.sqrt disc :=
        sq_eq_sq_iff_eq_or_eq_neg.mp hcompl
      have hIeq : I = Istar := by
        rcases hlin with hpos | hneg
        · dsimp [Istar]; rw [eq_div_iff (by positivity)]; linarith
        · exfalso
          have : -Real.sqrt disc < b := by linarith [neg_abs_le b, hsqrt_gt]
          nlinarith [mul_pos ha_pos hIpos]
      subst hIeq
      rfl

end Papers.arxiv_2503_17529
