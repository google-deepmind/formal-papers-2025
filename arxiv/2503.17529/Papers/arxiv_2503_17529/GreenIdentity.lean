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

public import PaperLib.Combinatorics.WeightedGraph.DifferentialCalculus

/-!
# Discrete Green Identities for Weighted Graph Laplacians

This module formalizes Lemma 2.1 and its Corollary 1 and Corollary 2 from
Section 2 of Barman and Mishra (`arXiv:2503.17529v1`, `main.tex:309-335`) on a finite weighted
undirected graph `(V, w)` (`WeightedGraph.IsGraphWeight w`), building directly on
`WeightedGraph.graphLaplacian` from `PaperLib.Combinatorics.WeightedGraph.DifferentialCalculus`.

## Main declarations

- `Papers.arxiv_2503_17529.green_identity`: discrete Green's identity (Lemma 2.1,
  `main.tex:309-314`):
  `∑ x, F x * Δ G x = -(1 / 2) * ∑ x, ∑ y, w x y * (F y - F x) * (G y - G x)`.
- `Papers.arxiv_2503_17529.sum_graphLaplacian_zero`: Corollary 1 (`∑ x, Δ G x = 0`,
  `main.tex:331`).
- `Papers.arxiv_2503_17529.sum_inv_mul_graphLaplacian_eq`: Corollary 2 (`main.tex:332-335`): for
  `G : V → ℝ` nonzero everywhere,
  `∑ x, (1 / G x) * Δ G x = (1 / 2) * ∑ x, ∑ y, w x y * (G y - G x)^2 / (G x * G y)`.
- `Papers.arxiv_2503_17529.sum_sub_div_mul_graphLaplacian_nonpos`: quadratic Laplacian dissipation
  `∑ x, ((u x - u₀) / u₀) * (ε * Δ u x) ≤ 0` used in the disease-free Lyapunov proof.
- `Papers.arxiv_2503_17529.sum_one_sub_div_mul_graphLaplacian_nonpos`: Goh–Volterra Laplacian
  dissipation `∑ x, ε * (1 - ustar / u x) * Δ u x ≤ 0` used in the endemic Lyapunov proof.

## Source correspondence

- `main.tex` (Section 2, `main.tex:294-335`):
  - Lemma 2.1 (`main.tex:309-314`): `Papers.arxiv_2503_17529.green_identity`.
  - Corollary 1 (`main.tex:331`): `Papers.arxiv_2503_17529.sum_graphLaplacian_zero`.
  - Corollary 2 (`main.tex:332-335`): `Papers.arxiv_2503_17529.sum_inv_mul_graphLaplacian_eq`.
  - Diffusion dissipation bounds in the proofs of Theorem 2.2(a) and (b) (`main.tex:339-511`):
    `Papers.arxiv_2503_17529.sum_sub_div_mul_graphLaplacian_eq`,
    `Papers.arxiv_2503_17529.sum_sub_div_mul_graphLaplacian_nonpos`,
    `Papers.arxiv_2503_17529.sum_one_sub_div_mul_graphLaplacian_eq`,
    `Papers.arxiv_2503_17529.sum_one_sub_div_mul_graphLaplacian_nonpos`.

## Formalization Notes

None.
-/

public section

open WeightedGraph

namespace Papers.arxiv_2503_17529

section GreenIdentities

variable {V : Type*} [Fintype V]

/-- **Discrete Green's identity** (Lemma 2.1 of `arXiv:2503.17529v1`, `main.tex:309-314`): for any
symmetric edge weight `w` and vertex functions `F, G : V → ℝ`,
`∑ x, F x * Δ G x = -(1 / 2) * ∑ x, ∑ y, w x y * (F y - F x) * (G y - G x)`. -/
theorem green_identity {w : V → V → ℝ} (hw : ∀ x y, w x y = w y x) (F G : V → ℝ) :
    ∑ x : V, F x * graphLaplacian w G x =
      -(1 / 2 : ℝ) * ∑ x : V, ∑ y : V, w x y * (F y - F x) * (G y - G x) := by
  have h1 : ∑ x : V, F x * graphLaplacian w G x =
      ∑ x : V, ∑ y : V, w x y * F x * (G y - G x) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [graphLaplacian_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  have h2 : ∑ x : V, F x * graphLaplacian w G x =
      ∑ x : V, ∑ y : V, w x y * F y * (G x - G y) := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hw y x]
  have hsum : ∑ x : V, ∑ y : V, w x y * (F y - F x) * (G y - G x) =
      -(∑ x : V, ∑ y : V, w x y * F x * (G y - G x)) -
        ∑ x : V, ∑ y : V, w x y * F y * (G x - G y) := by
    simp only [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  linarith

/-- **Corollary 1 of Lemma 2.1** (`main.tex:331`): for symmetric weights `w`, the total sum of the
graph Laplacian vanishes: `∑ x, Δ G x = 0`. -/
theorem sum_graphLaplacian_zero {w : V → V → ℝ} (hw : ∀ x y, w x y = w y x) (G : V → ℝ) :
    ∑ x : V, graphLaplacian w G x = 0 :=
  WeightedGraph.sum_graphLaplacian_eq_zero hw G

/-- **Corollary 2 of Lemma 2.1** (`main.tex:332-335`): for symmetric weights `w` and a
nowhere-vanishing function `G : V → ℝ`,
`∑ x, (1 / G x) * Δ G x = (1 / 2) * ∑ x, ∑ y, w x y * (G y - G x)^2 / (G x * G y)`. -/
theorem sum_inv_mul_graphLaplacian_eq {w : V → V → ℝ} (hw : ∀ x y, w x y = w y x)
    {G : V → ℝ} (hG : ∀ x : V, G x ≠ 0) :
    ∑ x : V, (1 / G x) * graphLaplacian w G x =
      (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, w x y * (G y - G x) ^ 2 / (G x * G y) := by
  rw [green_identity hw (fun x ↦ 1 / G x) G]
  have hterm : ∑ x : V, ∑ y : V, w x y * (1 / G y - 1 / G x) * (G y - G x) =
      -(∑ x : V, ∑ y : V, w x y * (G y - G x) ^ 2 / (G x * G y)) := by
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    have hx := hG x
    have hy := hG y
    field_simp
    ring
  rw [hterm]
  ring

/-- Quadratic diffusion dissipation identity used in Theorem 2.2(a) (`main.tex:383-391`):
`∑ x, ((u x - u₀) / u₀) * (ε * Δ u x) = -(ε / (2 * u₀)) * ∑ x, ∑ y, w x y * (u y - u x)^2`. -/
theorem sum_sub_div_mul_graphLaplacian_eq {w : V → V → ℝ} (hw : ∀ x y, w x y = w y x)
    {u₀ ε : ℝ} (hu₀ : u₀ ≠ 0) (u : V → ℝ) :
    ∑ x : V, ((u x - u₀) / u₀) * (ε * graphLaplacian w u x) =
      -(ε / (2 * u₀)) * ∑ x : V, ∑ y : V, w x y * (u y - u x) ^ 2 := by
  have hsplit : ∑ x : V, ((u x - u₀) / u₀) * (ε * graphLaplacian w u x) =
      (ε / u₀) * ∑ x : V, u x * graphLaplacian w u x -
        ε * ∑ x : V, graphLaplacian w u x := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    field_simp [hu₀]
  rw [hsplit, sum_graphLaplacian_zero hw u, mul_zero, sub_zero, green_identity hw u u]
  have hsq : ∑ x : V, ∑ y : V, w x y * (u y - u x) * (u y - u x) =
      ∑ x : V, ∑ y : V, w x y * (u y - u x) ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsq]
  field_simp [hu₀]

/-- Nonpositivity of the quadratic diffusion dissipation term when `w ≥ 0`, `ε ≥ 0`, `u₀ > 0`. -/
theorem sum_sub_div_mul_graphLaplacian_nonpos {w : V → V → ℝ} (hw : IsGraphWeight w)
    {u₀ ε : ℝ} (hu₀ : 0 < u₀) (hε : 0 ≤ ε) (u : V → ℝ) :
    ∑ x : V, ((u x - u₀) / u₀) * (ε * graphLaplacian w u x) ≤ 0 := by
  rw [sum_sub_div_mul_graphLaplacian_eq hw.symm hu₀.ne' u]
  have hsum : 0 ≤ ∑ x : V, ∑ y : V, w x y * (u y - u x) ^ 2 :=
    Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
      mul_nonneg (hw.nonneg x y) (sq_nonneg _)
  have hcoeff : 0 ≤ ε / (2 * u₀) := div_nonneg hε (by positivity)
  nlinarith

/-- Goh–Volterra diffusion dissipation identity used in Theorem 2.2(b) (`main.tex:465-476`):
`∑ x, ε * (1 - ustar / u x) * Δ u x =
  -(ε * ustar / 2) * ∑ x, ∑ y, w x y * (u y - u x)^2 / (u x * u y)`. -/
theorem sum_one_sub_div_mul_graphLaplacian_eq {w : V → V → ℝ} (hw : ∀ x y, w x y = w y x)
    (ustar ε : ℝ) {u : V → ℝ} (hu : ∀ x : V, u x ≠ 0) :
    ∑ x : V, ε * (1 - ustar / u x) * graphLaplacian w u x =
      -(ε * ustar / 2) * ∑ x : V, ∑ y : V, w x y * (u y - u x) ^ 2 / (u x * u y) := by
  have hsplit : ∑ x : V, ε * (1 - ustar / u x) * graphLaplacian w u x =
      ε * ∑ x : V, graphLaplacian w u x -
        (ε * ustar) * ∑ x : V, (1 / u x) * graphLaplacian w u x := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hsplit, sum_graphLaplacian_zero hw u, mul_zero, zero_sub,
    sum_inv_mul_graphLaplacian_eq hw hu]
  ring

/-- Nonpositivity of the Goh–Volterra diffusion dissipation term when `w ≥ 0`, `ε ≥ 0`, `ustar ≥ 0`,
and `u > 0` everywhere. -/
theorem sum_one_sub_div_mul_graphLaplacian_nonpos {w : V → V → ℝ} (hw : IsGraphWeight w)
    {ustar ε : ℝ} (hustar : 0 ≤ ustar) (hε : 0 ≤ ε) {u : V → ℝ} (hu : ∀ x : V, 0 < u x) :
    ∑ x : V, ε * (1 - ustar / u x) * graphLaplacian w u x ≤ 0 := by
  rw [sum_one_sub_div_mul_graphLaplacian_eq hw.symm ustar ε (fun x ↦ (hu x).ne')]
  have hsum : 0 ≤ ∑ x : V, ∑ y : V, w x y * (u y - u x) ^ 2 / (u x * u y) :=
    Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
      div_nonneg (mul_nonneg (hw.nonneg x y) (sq_nonneg _)) (mul_pos (hu x) (hu y)).le
  have hcoeff : 0 ≤ ε * ustar / 2 := by positivity
  nlinarith

end GreenIdentities

end Papers.arxiv_2503_17529
