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

public import Papers.arxiv_2509_10124.FitzHughNagumo

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples and Sharp Repairs for Source Discrepancies

This module formalizes concrete counterexamples and sharp repairs for the three mathematical
discrepancies identified in `MainDocument.tex` of *Turing patterns on adaptive networks*
(`arXiv:2509.10124v2`) and documented in `Papers/arxiv_2509_10124/README.md#formalization-notes`,
proved under standard Lean axioms:

1. **Erratum 1 (`MainDocument.tex:216, 235` and `577`) — Weight-block eigenvalue multiplicities**:
   In the `(2n + n²) × (2n + n²)` Jacobian `M`, the diagonal weight block `c_w A'`
   (`A' = diag(a_{ij})` over all `n²` ordered pairs `(i, j)`) has characteristic polynomial
   `(X - c_w)^{2E} X^{n² - 2E}`, not `(X - c_w)^E X^{n² - 2E}` where `E = |E(G)|` is the
   undirected edge count. On `K₄` (`n = 4`, `E = 6`), the true multiplicities are `12` and `4`
   (summing to `16`), whereas `E` and `n² - 2E` give `6` and `4` (summing to `10 ≠ 16`).
2. **Erratum 2 (`MainDocument.tex:467` vs `545, 558`) — Missing `a_{ij}` factor in Eq. `(S-1)`**:
   Literal Eq. (S-1) omits the adjacency indicator `a_{ij}` present in
   Eq. (7), so at a non-edge `(i, j)` (`a_{ij} = 0`, `w_{ij}^* = 0`) with
   `a h(0, 0) > b > 0` the literal derivative of `fhnWeightRHS` at `w₀ = 0` is
   `a h(0, 0) - b > 0`, contradicting the linearized non-edge diagonal entry `0` of
   `fhnLinearizedMatrix` in Eq. (S-8) and Eq. (S-9).
   Restoring the adjacency gate (`fhnEdgeWeightRHS`) aligns the derivative with
   `fhnLinearizedMatrix`.
3. **Erratum 3 (`MainDocument.tex:351` vs `356`) — Partition of `n = 20` ring into `2`- and
   `3`-node components**:
   Ten components each of size `2` or `3` summing to `20` force every component to have size `2`
   (none of size `3`), whereas eight components allow `4 · 2 + 4 · 3 = 20` as stated in the
   caption of Fig. 7.

## Main declarations

- `erratum_edge_multiplicity_counterexample`, `erratum_edge_multiplicity_repair`
- `erratum_fhn_nonedge_linearization_counterexample`, `erratum_fhn_edge_gated_linearization_repair`
- `erratum_twenty_node_ten_components_counterexample`

## Source correspondence

- `MainDocument.tex` Subsection 2.2, lines 216, 235.
- `MainDocument.tex` Section 3, lines 351 and 356 (Fig. 7 caption).
- `MainDocument.tex` Appendix C, Eq. (S-1) (line 467),
  Eq. (S-8) (line 545), Eq. (S-9) (line 558), and
  line 577.
-/

namespace Papers.arxiv_2509_10124

open scoped BigOperators
open Matrix Polynomial

public section

section Erratum1

/-- **Erratum 1 counterexample (`MainDocument.tex:216, 235, 577`)**: on the complete graph
`G = (⊤ : SimpleGraph (Fin 4))` (`n = 4`), `G` has `E = 6` undirected edges and `2E = 12` ordered
adjacent pairs, so `(c_w • adjDiagMatrix G).charpoly = (X - C c_w) ^ 12 * X ^ 4` of degree `16`,
whereas the paper's claimed multiplicities `E` and `n² - 2E` sum to `10 ≠ 16`. -/
theorem erratum_edge_multiplicity_counterexample (c_w : ℝ) :
    let G : SimpleGraph (Fin 4) := ⊤
    G.edgeFinset.card = 6 ∧
      2 * G.edgeFinset.card = 12 ∧
      Fintype.card (Fin 4) ^ 2 - 2 * G.edgeFinset.card = 4 ∧
      (c_w • adjDiagMatrix G).charpoly =
        (Polynomial.X - Polynomial.C c_w) ^ 12 * Polynomial.X ^ 4 ∧
      G.edgeFinset.card + (Fintype.card (Fin 4) ^ 2 - 2 * G.edgeFinset.card) = 10 ∧
      G.edgeFinset.card + (Fintype.card (Fin 4) ^ 2 - 2 * G.edgeFinset.card) ≠
        Fintype.card (Fin 4) ^ 2 := by
  intro G
  have hpairs : (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦ G.Adj p.1 p.2).card = 12 := by
    decide
  have h2E : 2 * G.edgeFinset.card = 12 := by
    rw [← card_adjPairs_eq_two_mul_edges]
    exact hpairs
  have hE : G.edgeFinset.card = 6 := by omega
  have hcard4 : Fintype.card (Fin 4) ^ 2 = 16 := by decide
  have hrem : Fintype.card (Fin 4) ^ 2 - 2 * G.edgeFinset.card = 4 := by omega
  refine ⟨hE, h2E, hrem, ?_, by omega, by omega⟩
  rw [charpoly_adjDiagBlock, h2E, hcard4]

/-- **Erratum 1 sharp repair**: for any finite simple graph `G` on `V`, the true multiplicities `2E`
and `n² - 2E` of `c_w` and `0` in `(c_w • adjDiagMatrix G).charpoly` satisfy `2E ≤ n²` and sum to
the full matrix dimension `n² = Fintype.card V ^ 2`. -/
theorem erratum_edge_multiplicity_repair {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    2 * G.edgeFinset.card ≤ Fintype.card V ^ 2 ∧
      2 * G.edgeFinset.card + (Fintype.card V ^ 2 - 2 * G.edgeFinset.card) =
        Fintype.card V ^ 2 := by
  have hle : 2 * G.edgeFinset.card ≤ Fintype.card V ^ 2 := by
    calc 2 * G.edgeFinset.card
        = (Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2).card :=
          (card_adjPairs_eq_two_mul_edges G).symm
      _ ≤ (Finset.univ : Finset (V × V)).card := Finset.card_filter_le _ _
      _ = Fintype.card (V × V) := Finset.card_univ
      _ = Fintype.card V ^ 2 := by rw [Fintype.card_prod, sq]
  exact ⟨hle, by omega⟩

end Erratum1

section Erratum2

/-- **Erratum 2 counterexample (`MainDocument.tex:467` vs `545, 558`)**: without the adjacency
factor `a_{ij}` in Eq. (S-1), at any non-edge `¬ G.Adj i j` where the homogeneous
equilibrium weight `w₀ = fhnHomogEquilibriumState G (fhnEquilibriumWeight a b h) (Sum.inr (i, j))`
is `0`, under the standing assumptions `0 < b` and `b < a * h 0 0` (Eq. (S-3)), we
have `0 < fhnEquilibriumWeight a b h`, while the derivative of `fhnWeightRHS a b h 0 0 0 0` at `w₀`
is `a * h 0 0 - b > 0`, disagreeing with the linearized non-edge diagonal entry
`fhnLinearizedMatrix G μ γ α D_u D_v a b wStar du_h dv_h (Sum.inr (i, j)) (Sum.inr (i, j)) = 0` in
Eq. (S-8) and Eq. (S-9). -/
theorem erratum_fhn_nonedge_linearization_counterexample {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {i j : V} (hnadj : ¬ G.Adj i j)
    (μ γ α D_u D_v a b du_h dv_h : ℝ) {h : ℝ → ℝ → ℝ} (hb : 0 < b) (hah : b < a * h 0 0) :
    let wStar := fhnEquilibriumWeight a b h
    let w₀ := fhnHomogEquilibriumState G wStar (Sum.inr (i, j))
    0 < wStar ∧
      HasDerivAt (fhnWeightRHS a b h 0 0 0 0) (a * h 0 0 - b) w₀ ∧
      0 < deriv (fhnWeightRHS a b h 0 0 0 0) w₀ ∧
      fhnLinearizedMatrix G μ γ α D_u D_v a b wStar du_h dv_h
        (Sum.inr (i, j)) (Sum.inr (i, j)) = 0 ∧
      deriv (fhnWeightRHS a b h 0 0 0 0) w₀ ≠
        fhnLinearizedMatrix G μ γ α D_u D_v a b wStar du_h dv_h
          (Sum.inr (i, j)) (Sum.inr (i, j)) := by
  classical
  intro wStar w₀
  have hwStar_pos : 0 < wStar := fhnEquilibriumWeight_pos hb hah
  have hw₀ : w₀ = 0 := by simp [w₀, hnadj]
  have hfn : fhnWeightRHS a b h 0 0 0 0 = fun w : ℝ ↦ w * (a * h 0 0 - b * (w + 1)) := by
    ext w
    simp
  have hd : HasDerivAt (fhnWeightRHS a b h 0 0 0 0) (a * h 0 0 - b) w₀ := by
    rw [hw₀, hfn]
    have h1 : HasDerivAt (fun w : ℝ ↦ w + 1) (1 + 0) 0 :=
      (hasDerivAt_id' (0 : ℝ)).fun_add (hasDerivAt_const (0 : ℝ) (1 : ℝ))
    have h2 : HasDerivAt (fun w : ℝ ↦ b * (w + 1)) (0 * (0 + 1) + b * (1 + 0)) 0 :=
      (hasDerivAt_const (0 : ℝ) b).fun_mul h1
    have hinner :
        HasDerivAt (fun w : ℝ ↦ a * h 0 0 - b * (w + 1)) (0 - (0 * (0 + 1) + b * (1 + 0))) 0 :=
      (hasDerivAt_const (0 : ℝ) (a * h 0 0)).fun_sub h2
    exact ((hasDerivAt_id' (0 : ℝ)).fun_mul hinner).congr_deriv (by ring)
  have hderiv : deriv (fhnWeightRHS a b h 0 0 0 0) w₀ = a * h 0 0 - b := hd.deriv
  have hmat : fhnLinearizedMatrix G μ γ α D_u D_v a b wStar du_h dv_h
      (Sum.inr (i, j)) (Sum.inr (i, j)) = 0 := by
    rw [fhnLinearizedMatrix_def, linearizedBlockLowerMatrix_apply_inr_inr, adjDiagMatrix_apply]
    simp [hnadj]
  refine ⟨hwStar_pos, hd, ?_, hmat, ?_⟩ <;> linarith

/-- **Erratum 2 sharp repair**: restoring the adjacency gate (`fhnEdgeWeightRHS`) in
Eq. (S-1) makes the weight right-hand side vanish identically at every non-edge
`¬ G.Adj i j`, so its derivative at `w₀ = fhnHomogEquilibriumState G wStar (Sum.inr (i, j))`
matches the diagonal entry `fhnLinearizedMatrix ... (Sum.inr (i, j)) (Sum.inr (i, j)) = 0` in
Eq. (S-8) and Eq. (S-9) (and the full coupled system satisfies
`hasFDerivAt_fhnAdaptiveSystem`). -/
theorem erratum_fhn_edge_gated_linearization_repair {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {i j : V} (hnadj : ¬ G.Adj i j)
    (μ γ α D_u D_v a b du_h dv_h : ℝ) {h : ℝ → ℝ → ℝ} (hb : 0 < b) (hah : b < a * h 0 0) :
    let wStar := fhnEquilibriumWeight a b h
    let w₀ := fhnHomogEquilibriumState G wStar (Sum.inr (i, j))
    0 < wStar ∧
      deriv (fun w : ℝ ↦
        fhnEdgeWeightRHS G a b h (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ w) i j) w₀ =
        fhnLinearizedMatrix G μ γ α D_u D_v a b wStar du_h dv_h
          (Sum.inr (i, j)) (Sum.inr (i, j)) := by
  classical
  intro wStar w₀
  have hwStar_pos : 0 < wStar := fhnEquilibriumWeight_pos hb hah
  have hfn :
      (fun w : ℝ ↦ fhnEdgeWeightRHS G a b h (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ w) i j) =
        fun _ : ℝ ↦ 0 := by
    ext w
    simp [hnadj]
  have hmat : fhnLinearizedMatrix G μ γ α D_u D_v a b wStar du_h dv_h
      (Sum.inr (i, j)) (Sum.inr (i, j)) = 0 := by
    rw [fhnLinearizedMatrix_def, linearizedBlockLowerMatrix_apply_inr_inr, adjDiagMatrix_apply]
    simp [hnadj]
  refine ⟨hwStar_pos, ?_⟩
  rw [hfn, hmat]
  simp

end Erratum2

section Erratum3

/-- **Erratum 3 counterexample and repair (`MainDocument.tex:351` vs `356`)**: if `10` components
each have size `2` or `3` and total vertex count `20`, then every component must have size `2` (so
no component of size `3` can occur), whereas `8` components admit `4` components of size `2` and
`4` components of size `3` (`4 * 2 + 4 * 3 = 20`), matching the Fig. 7 caption. -/
theorem erratum_twenty_node_ten_components_counterexample :
    (∀ s : Fin 10 → ℕ,
      (∀ r : Fin 10, s r = 2 ∨ s r = 3) →
      (∑ r : Fin 10, s r) = 20 →
      (∀ r : Fin 10, s r = 2) ∧ ¬ ∃ r : Fin 10, s r = 3) ∧
    (∃ s₈ : Fin 8 → ℕ,
      (∀ r : Fin 8, s₈ r = 2 ∨ s₈ r = 3) ∧
      (∑ r : Fin 8, s₈ r) = 20 ∧
      (∃ r : Fin 8, s₈ r = 2) ∧
      (∃ r : Fin 8, s₈ r = 3)) := by
  refine ⟨?_, ?_⟩
  · intro s hs hsum
    have hexcess : ∑ r : Fin 10, (s r - 2) = 0 := by
      have hdecomp : ∑ r : Fin 10, s r = (∑ _r : Fin 10, 2) + ∑ r : Fin 10, (s r - 2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rcases hs r with h2 | h3 <;> omega
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hdecomp
      omega
    have hall2 : ∀ r : Fin 10, s r = 2 := by
      intro r
      have hr0 : s r - 2 = 0 :=
        (Finset.sum_eq_zero_iff.mp hexcess) r (Finset.mem_univ r)
      rcases hs r with h2 | h3 <;> omega
    exact ⟨hall2, fun ⟨r, hr⟩ ↦ by have := hall2 r; omega⟩
  · refine ⟨![2, 2, 2, 2, 3, 3, 3, 3], ?_⟩
    decide

end Erratum3

end

end Papers.arxiv_2509_10124
