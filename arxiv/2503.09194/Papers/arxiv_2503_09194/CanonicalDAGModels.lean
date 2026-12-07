module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xudong Sun, Alex Markham, Pratik Misra,
   Carsten Marr, "Addressing pitfalls in implicit unobserved confounding synthesis using
   explicit block hierarchical ancestral sampling", arXiv:2503.09194 (v2),
   https://arxiv.org/abs/2503.09194. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Causal.AncestralGraph
public import Papers.arxiv_2503_09194.ImplicitExplicitSEM

/-!
# Canonical DAG Isomorphism and Parametric Unidentifiability

This module formalizes Appendix D.2 (`parameter_unidentifiability.tex`) of Xudong Sun, Alex
Markham, Pratik Misra, and Carsten Marr, *"Addressing pitfalls in implicit unobserved confounding
synthesis using explicit block hierarchical ancestral sampling"* (`arXiv:2503.09194v2`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_09194.starThreeADMG`,
  `Papers.arxiv_2503_09194.starThreeDAG`,
  `Papers.arxiv_2503_09194.canonicalThreeDAG`,
  `Papers.arxiv_2503_09194.starThreeADMG_canonicalDAG_iso`:
  canonical DAG isomorphism via `Statistics.DirectedMixedGraph.canonicalDAG` for Example 2.
* `Papers.arxiv_2503_09194.starThreeObsCov_offDiag_eq`,
  `Papers.arxiv_2503_09194.canonicalThreeObsCov_offDiag_eq`,
  `Papers.arxiv_2503_09194.starThreeCov_prod_nonneg`,
  `Papers.arxiv_2503_09194.exists_canonicalThreeCov_prod_neg`,
  `Papers.arxiv_2503_09194.starThreeModel_ssubset_canonicalThreeModel`:
  off-diagonal trek parametrization and strict semi-algebraic separation
  $\Sigma_{23}\Sigma_{24}\Sigma_{34} \ge 0$ between $D_1$ and $D(G(D_1; 1))$.
* `Papers.arxiv_2503_09194.starThreePDModel`,
  `Papers.arxiv_2503_09194.canonicalThreePDModel`,
  `Papers.arxiv_2503_09194.starThreeHighNoisePDModel`,
  `Papers.arxiv_2503_09194.starThreeHighNoisePDModel_ssubset_canonicalThreePDModel`,
  `Papers.arxiv_2503_09194.canonicalThreePDModel_diff_starThreePDModel_nonempty`,
  `Papers.arxiv_2503_09194.starThreePDModel_diff_canonicalThreePDModel_nonempty`:
  full $3 \times 3$ positive definite model comparisons showing both strict inclusion in the
  high-noise regime and a trace obstruction for small error variances.

## Source correspondence

* Appendix D.2 (`parameter_unidentifiability.tex`): canonical DAG definition and Example 2.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_09194

open Matrix
open scoped BigOperators

/-! ### Appendix D.2: Canonical DAG Isomorphism and Parametric Unidentifiability -/

/-- The 3-observable ancestral graph $G(D_1; 1)$ with no directed edges and pairwise bidirected
edges between all distinct observables $i \ne j$ in `Fin 3`. -/
def starThreeADMG : Statistics.DirectedMixedGraph (Fin 3) :=
  Statistics.DirectedMixedGraph.pureBidirected (⊤ : SimpleGraph (Fin 3))

/-- `starThreeADMG` is an ancestral graph (acyclic with no almost-directed cycles). -/
theorem starThreeADMG_isAncestral : starThreeADMG.IsAncestral := by
  rw [Statistics.DirectedMixedGraph.isAncestral_iff_forall_bidir_not_strictAncestor]
  refine ⟨Statistics.DirectedMixedGraph.isADMG_pureBidirected _, fun u v _ hanc ↦ ?_⟩
  rw [Statistics.DirectedMixedGraph.mem_strictAncestors_iff, starThreeADMG,
    Statistics.DirectedMixedGraph.pureBidirected_directed] at hanc
  cases hanc with
  | single hstep => exact hstep
  | tail _ hstep => exact hstep

/-- The 4-vertex single-confounder star DAG $D_1$ on `Fin 3 ⊕ Fin 1`, with directed edges from the
single latent confounder `Sum.inr 0` to every observable `Sum.inl v`. -/
def starThreeDAG : Digraph (Fin 3 ⊕ Fin 1) where
  Adj x y := x = Sum.inr 0 ∧ ∃ v : Fin 3, y = Sum.inl v

/-- `starThreeDAG` is acyclic. -/
theorem starThreeDAG_isAcyclic : starThreeDAG.IsAcyclic := by
  rw [Digraph.isAcyclic_iff]
  intro v h
  cases h with
  | single hstep => rcases hstep with ⟨rfl, w, hw⟩; exact Sum.inr_ne_inl hw
  | tail h1 h2 =>
      rcases h2 with ⟨rfl, w, hw⟩
      cases h1 with
      | single h3 => rcases h3 with ⟨_, w', hw'⟩; exact Sum.inr_ne_inl hw'
      | tail _ h3 => rcases h3 with ⟨_, w', hw'⟩; exact Sum.inr_ne_inl hw'

/-- The 6-vertex canonical DAG $D(G(D_1; 1))$ on `Fin 3 ⊕ Fin 3` with three pairwise latent
confounders: `Sum.inr 0` (confounding `{0, 1}`), `Sum.inr 1` (confounding `{0, 2}`), and
`Sum.inr 2` (confounding `{1, 2}`). -/
def canonicalThreeDAG : Digraph (Fin 3 ⊕ Fin 3) where
  Adj x y :=
    (x = Sum.inr 0 ∧ (y = Sum.inl 0 ∨ y = Sum.inl 1)) ∨
    (x = Sum.inr 1 ∧ (y = Sum.inl 0 ∨ y = Sum.inl 2)) ∨
    (x = Sum.inr 2 ∧ (y = Sum.inl 1 ∨ y = Sum.inl 2))

private def starThreeBidirEquiv :
    {e : Sym2 (Fin 3) // starThreeADMG.bidirEdgePred e} ≃ Fin 3 where
  toFun e :=
    if e.1 = s(0, 1) then 0 else if e.1 = s(0, 2) then 1 else 2
  invFun
    | 0 => ⟨s(0, 1), by
        rw [Statistics.DirectedMixedGraph.bidirEdgePred_mk, starThreeADMG,
          Statistics.DirectedMixedGraph.pureBidirected_bidirected]
        decide⟩
    | 1 => ⟨s(0, 2), by
        rw [Statistics.DirectedMixedGraph.bidirEdgePred_mk, starThreeADMG,
          Statistics.DirectedMixedGraph.pureBidirected_bidirected]
        decide⟩
    | 2 => ⟨s(1, 2), by
        rw [Statistics.DirectedMixedGraph.bidirEdgePred_mk, starThreeADMG,
          Statistics.DirectedMixedGraph.pureBidirected_bidirected]
        decide⟩
  left_inv e := by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      rw [Statistics.DirectedMixedGraph.bidirEdgePred_mk, starThreeADMG,
        Statistics.DirectedMixedGraph.pureBidirected_bidirected] at he
      have hab : a ≠ b := he
      fin_cases a <;> fin_cases b <;>
        first | exact absurd rfl hab | exact Subtype.ext (by first | rfl | (dsimp; decide))
  right_inv i := by fin_cases i <;> decide

/-- The canonical DAG `starThreeADMG.canonicalDAG` constructed by replacing each bidirected edge of
`starThreeADMG` with a latent source vertex is isomorphic (as a `Digraph`) to the 6-vertex DAG
`canonicalThreeDAG`. -/
def starThreeADMG_canonicalDAG_iso : starThreeADMG.canonicalDAG.Iso canonicalThreeDAG where
  toEquiv := Equiv.sumCongr (Equiv.refl (Fin 3)) starThreeBidirEquiv
  map_rel_iff' := by
    intro x y
    rcases x with u | ⟨e, he⟩ <;> rcases y with v | ⟨e', he'⟩
    · change canonicalThreeDAG.Adj (Sum.inl u) (Sum.inl v) ↔ _
      simp [canonicalThreeDAG, starThreeADMG,
        Statistics.DirectedMixedGraph.pureBidirected_directed]
    · change canonicalThreeDAG.Adj (Sum.inl u) (Sum.inr (starThreeBidirEquiv ⟨e', he'⟩)) ↔ _
      simp [canonicalThreeDAG]
    · change canonicalThreeDAG.Adj (Sum.inr (starThreeBidirEquiv ⟨e, he⟩)) (Sum.inl v) ↔ _
      rw [Statistics.DirectedMixedGraph.canonicalDAG_adj_inr_inl]
      induction e using Sym2.ind with
      | _ a b =>
        rw [Statistics.DirectedMixedGraph.bidirEdgePred_mk, starThreeADMG,
          Statistics.DirectedMixedGraph.pureBidirected_bidirected] at he
        have hab : a ≠ b := he
        fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab |
          (fin_cases v <;> simp [starThreeBidirEquiv, canonicalThreeDAG, Sym2.mem_iff])
    · change canonicalThreeDAG.Adj (Sum.inr (starThreeBidirEquiv ⟨e, he⟩))
        (Sum.inr (starThreeBidirEquiv ⟨e', he'⟩)) ↔ _
      simp [canonicalThreeDAG]

/-- `canonicalThreeDAG` is acyclic, inheriting acyclicity from `starThreeADMG.canonicalDAG`. -/
theorem canonicalThreeDAG_isAcyclic : canonicalThreeDAG.IsAcyclic :=
  starThreeADMG_canonicalDAG_iso.isAcyclic_iff.mp
    (Statistics.DirectedMixedGraph.IsADMG.isAcyclic_canonicalDAG
      (Statistics.DirectedMixedGraph.isADMG_pureBidirected _))

/-- Confounder loading matrix $\Lambda_{D_1} = \begin{pmatrix} l_{12} \\ l_{13} \\ l_{14}
\end{pmatrix}$ for the 4-vertex star DAG $D_1$ on `Fin 3 ⊕ Fin 1`. -/
def starThreeLoading (l₁₂ l₁₃ l₁₄ : ℝ) : Matrix (Fin 3) (Fin 1) ℝ :=
  !![l₁₂; l₁₃; l₁₄]

theorem starThreeLoading_def (l₁₂ l₁₃ l₁₄ : ℝ) :
    starThreeLoading l₁₂ l₁₃ l₁₄ = !![l₁₂; l₁₃; l₁₄] := by rfl

/-- Confounder loading matrix $\Lambda_{D(G(D_1; 1))}$ for the 6-vertex canonical DAG on
`Fin 3 ⊕ Fin 3`, whose nonzero pattern matches `canonicalThreeDAG` (columns for confounders
$1, 6, 5$ and rows for observables $2, 3, 4$). -/
def canonicalThreeLoading (l₁₂ l₁₃ l₆₂ l₆₄ l₅₃ l₅₄ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![l₁₂, l₆₂, 0; l₁₃, 0, l₅₃; 0, l₆₄, l₅₄]

theorem canonicalThreeLoading_def (l₁₂ l₁₃ l₆₂ l₆₄ l₅₃ l₅₄ : ℝ) :
    canonicalThreeLoading l₁₂ l₁₃ l₆₂ l₆₄ l₅₃ l₅₄ =
      !![l₁₂, l₆₂, 0; l₁₃, 0, l₅₃; 0, l₆₄, l₅₄] := by rfl

/-- The off-diagonal observable covariance triple $(\Sigma_{23}, \Sigma_{24}, \Sigma_{34})$
induced by the single-confounder star DAG $D_1$ with edges $\{1 \to 2, 1 \to 3, 1 \to 4\}$. -/
def starThreeCov (ω₁ l₁₂ l₁₃ l₁₄ : ℝ) : ℝ × ℝ × ℝ :=
  (ω₁ * l₁₂ * l₁₃, ω₁ * l₁₂ * l₁₄, ω₁ * l₁₃ * l₁₄)

theorem starThreeCov_def (ω₁ l₁₂ l₁₃ l₁₄ : ℝ) :
    starThreeCov ω₁ l₁₂ l₁₃ l₁₄ = (ω₁ * l₁₂ * l₁₃, ω₁ * l₁₂ * l₁₄, ω₁ * l₁₃ * l₁₄) := by rfl

/-- The off-diagonal observable covariance triple $(\Sigma_{23}, \Sigma_{24}, \Sigma_{34})$
induced by the three-confounder canonical DAG $D(G(D_1; 1))$ with edges
$\{1 \to 2, 1 \to 3, 5 \to 3, 5 \to 4, 6 \to 2, 6 \to 4\}$. -/
def canonicalThreeCov (ω₁ ω₅ ω₆ l₁₂ l₁₃ l₆₂ l₆₄ l₅₃ l₅₄ : ℝ) : ℝ × ℝ × ℝ :=
  (ω₁ * l₁₂ * l₁₃, ω₆ * l₆₂ * l₆₄, ω₅ * l₅₃ * l₅₄)

theorem canonicalThreeCov_def (ω₁ ω₅ ω₆ l₁₂ l₁₃ l₆₂ l₆₄ l₅₃ l₅₄ : ℝ) :
    canonicalThreeCov ω₁ ω₅ ω₆ l₁₂ l₁₃ l₆₂ l₆₄ l₅₃ l₅₄ =
      (ω₁ * l₁₂ * l₁₃, ω₆ * l₆₂ * l₆₄, ω₅ * l₅₃ * l₅₄) := by rfl

/-- Direct SEM covariance connection for the 4-vertex star DAG $D_1$: the off-diagonal observable
covariances $(\Sigma_{0,1}, \Sigma_{0,2}, \Sigma_{1,2})$ of both the implicit observable covariance
and the explicit block covariance on `Fin 3 ⊕ Fin 1` equal `starThreeCov ω₁ l₁₂ l₁₃ l₁₄`. -/
theorem starThreeObsCov_offDiag_eq (ω₁ l₁₂ l₁₃ l₁₄ : ℝ) (d_ε : Fin 3 → ℝ) :
    let Λ := starThreeLoading l₁₂ l₁₃ l₁₄
    let S_imp := implicitObsCov (0 : Matrix (Fin 3) (Fin 3) ℝ)
      (explicitIdioCov Λ (Matrix.diagonal ![ω₁]) (Matrix.diagonal d_ε))
    let S_blk := ((1 - explicitBlockAdj (0 : Matrix (Fin 3) (Fin 3) ℝ) Λ)⁻¹ *
      Matrix.fromBlocks (Matrix.diagonal d_ε) 0 0 (Matrix.diagonal ![ω₁]) *
      ((1 - explicitBlockAdj (0 : Matrix (Fin 3) (Fin 3) ℝ) Λ)⁻¹)ᵀ).toBlocks₁₁
    S_blk = S_imp ∧
    (S_imp 0 1, S_imp 0 2, S_imp 1 2) = starThreeCov ω₁ l₁₂ l₁₃ l₁₄ := by
  intro Λ S_imp S_blk
  have hWo : IsUnit (1 - (0 : Matrix (Fin 3) (Fin 3) ℝ)) := by simp
  have hblk : S_blk = S_imp := by
    dsimp [S_blk, S_imp]
    rw [explicitBlockCov_blocks_general Λ (Matrix.diagonal d_ε) (Matrix.diagonal ![ω₁]) hWo,
      Matrix.toBlocks_fromBlocks₁₁, implicitObsCov_def]
  refine ⟨hblk, ?_⟩
  have hinv0 : (1 - (0 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹ = 1 := by simp
  have hS : S_imp = explicitIdioCov Λ (Matrix.diagonal ![ω₁]) (Matrix.diagonal d_ε) := by
    dsimp [S_imp]; rw [implicitObsCov_def, hinv0, Matrix.one_mul, transpose_one, Matrix.mul_one]
  rw [hS, starThreeCov_def,
    explicitIdioCov_diagonal_apply_ne Λ ![ω₁] d_ε (by decide : (0 : Fin 3) ≠ 1),
    explicitIdioCov_diagonal_apply_ne Λ ![ω₁] d_ε (by decide : (0 : Fin 3) ≠ 2),
    explicitIdioCov_diagonal_apply_ne Λ ![ω₁] d_ε (by decide : (1 : Fin 3) ≠ 2)]
  simp [Λ, starThreeLoading_def, mul_comm]

/-- Direct SEM covariance connection for the 6-vertex canonical DAG $D(G(D_1; 1))$: the
off-diagonal observable covariances $(\Sigma_{0,1}, \Sigma_{0,2}, \Sigma_{1,2})$ of both the
implicit observable covariance and the explicit block covariance on `Fin 3 ⊕ Fin 3` equal
`canonicalThreeCov ω₁ ω₅ ω₆ l₁₂ l₁₃ l₆₂ l₆₄ l₅₃ l₅₄`. -/
theorem canonicalThreeObsCov_offDiag_eq (ω₁ ω₅ ω₆ l₁₂ l₁₃ l₆₂ l₆₄ l₅₃ l₅₄ : ℝ)
    (d_ε : Fin 3 → ℝ) :
    let Λ := canonicalThreeLoading l₁₂ l₁₃ l₆₂ l₆₄ l₅₃ l₅₄
    let S_imp := implicitObsCov (0 : Matrix (Fin 3) (Fin 3) ℝ)
      (explicitIdioCov Λ (Matrix.diagonal ![ω₁, ω₆, ω₅]) (Matrix.diagonal d_ε))
    let S_blk := ((1 - explicitBlockAdj (0 : Matrix (Fin 3) (Fin 3) ℝ) Λ)⁻¹ *
      Matrix.fromBlocks (Matrix.diagonal d_ε) 0 0 (Matrix.diagonal ![ω₁, ω₆, ω₅]) *
      ((1 - explicitBlockAdj (0 : Matrix (Fin 3) (Fin 3) ℝ) Λ)⁻¹)ᵀ).toBlocks₁₁
    S_blk = S_imp ∧
    (S_imp 0 1, S_imp 0 2, S_imp 1 2) =
      canonicalThreeCov ω₁ ω₅ ω₆ l₁₂ l₁₃ l₆₂ l₆₄ l₅₃ l₅₄ := by
  intro Λ S_imp S_blk
  have hWo : IsUnit (1 - (0 : Matrix (Fin 3) (Fin 3) ℝ)) := by simp
  have hblk : S_blk = S_imp := by
    dsimp [S_blk, S_imp]
    rw [explicitBlockCov_blocks_general Λ (Matrix.diagonal d_ε)
      (Matrix.diagonal ![ω₁, ω₆, ω₅]) hWo, Matrix.toBlocks_fromBlocks₁₁, implicitObsCov_def]
  refine ⟨hblk, ?_⟩
  have hinv0 : (1 - (0 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹ = 1 := by simp
  have hS : S_imp = explicitIdioCov Λ (Matrix.diagonal ![ω₁, ω₆, ω₅]) (Matrix.diagonal d_ε) := by
    dsimp [S_imp]; rw [implicitObsCov_def, hinv0, Matrix.one_mul, transpose_one, Matrix.mul_one]
  rw [hS, canonicalThreeCov_def,
    explicitIdioCov_diagonal_apply_ne Λ ![ω₁, ω₆, ω₅] d_ε (by decide : (0 : Fin 3) ≠ 1),
    explicitIdioCov_diagonal_apply_ne Λ ![ω₁, ω₆, ω₅] d_ε (by decide : (0 : Fin 3) ≠ 2),
    explicitIdioCov_diagonal_apply_ne Λ ![ω₁, ω₆, ω₅] d_ε (by decide : (1 : Fin 3) ≠ 2)]
  simp [Λ, canonicalThreeLoading_def, Fin.sum_univ_three, mul_comm]

/-- The product $\Sigma_{23}\Sigma_{24}\Sigma_{34}$ of a covariance triple. -/
def covTripleProd (c : ℝ × ℝ × ℝ) : ℝ := c.1 * c.2.1 * c.2.2

@[simp]
theorem covTripleProd_mk (a b c : ℝ) : covTripleProd (a, b, c) = a * b * c := by rfl

/-- For the single-confounder star DAG $D_1$,
$\Sigma_{23}\Sigma_{24}\Sigma_{34} = \omega_1^3 \lambda_{12}^2 \lambda_{13}^2 \lambda_{14}^2$. -/
theorem starThreeCov_prod_eq (ω₁ l₁₂ l₁₃ l₁₄ : ℝ) :
    covTripleProd (starThreeCov ω₁ l₁₂ l₁₃ l₁₄) =
      ω₁ ^ 3 * l₁₂ ^ 2 * l₁₃ ^ 2 * l₁₄ ^ 2 := by
  rw [starThreeCov_def, covTripleProd_mk]; ring

/-- Semi-algebraic inequality constraint on the single-confounder star DAG $D_1$: for any
$\omega_1 \ge 0$, $\Sigma_{23}\Sigma_{24}\Sigma_{34} \ge 0$. -/
theorem starThreeCov_prod_nonneg {ω₁ : ℝ} (hω₁ : 0 ≤ ω₁) (l₁₂ l₁₃ l₁₄ : ℝ) :
    0 ≤ covTripleProd (starThreeCov ω₁ l₁₂ l₁₃ l₁₄) := by
  rw [starThreeCov_prod_eq]; positivity

/-- For the three-confounder canonical DAG $D(G(D_1; 1))$,
$\Sigma_{23}\Sigma_{24}\Sigma_{34} =
\omega_1 \omega_5 \omega_6
\lambda_{12}\lambda_{13}\lambda_{62}\lambda_{64}\lambda_{53}\lambda_{54}$. -/
theorem canonicalThreeCov_prod_eq (ω₁ ω₅ ω₆ l₁₂ l₁₃ l₆₂ l₆₄ l₅₃ l₅₄ : ℝ) :
    covTripleProd (canonicalThreeCov ω₁ ω₅ ω₆ l₁₂ l₁₃ l₆₂ l₆₄ l₅₃ l₅₄) =
      ω₁ * ω₅ * ω₆ * l₁₂ * l₁₃ * l₆₂ * l₆₄ * l₅₃ * l₅₄ := by
  rw [canonicalThreeCov_def, covTripleProd_mk]; ring

/-- The three-confounder canonical DAG $D(G(D_1; 1))$ can realize strictly negative off-diagonal
covariance products $\Sigma_{23}\Sigma_{24}\Sigma_{34} < 0$ with
$\omega_1, \omega_5, \omega_6 > 0$. -/
theorem exists_canonicalThreeCov_prod_neg :
    ∃ ω₁ ω₅ ω₆ l₁₂ l₁₃ l₆₂ l₆₄ l₅₃ l₅₄ : ℝ,
      0 < ω₁ ∧ 0 < ω₅ ∧ 0 < ω₆ ∧
      covTripleProd (canonicalThreeCov ω₁ ω₅ ω₆ l₁₂ l₁₃ l₆₂ l₆₄ l₅₃ l₅₄) < 0 := by
  refine ⟨1, 1, 1, 1, 1, 1, 1, 1, -1, zero_lt_one, zero_lt_one, zero_lt_one, ?_⟩
  rw [canonicalThreeCov_prod_eq]; norm_num

/-- Parameter substitution embedding the single-confounder star DAG $D_1$ into the
three-confounder canonical DAG $D(G(D_1; 1))$. -/
theorem starThreeCov_eq_canonicalThreeCov (ω₁ l₁₂ l₁₃ l₁₄ : ℝ) :
    starThreeCov ω₁ l₁₂ l₁₃ l₁₄ =
      canonicalThreeCov ω₁ ω₁ ω₁ l₁₂ l₁₃ l₁₂ l₁₄ l₁₃ l₁₄ := by
  rw [starThreeCov_def, canonicalThreeCov_def]

/-- The set of off-diagonal observable covariance triples realizable by $D_1$ with
$\omega_1 \ge 0$. -/
def starThreeModel : Set (ℝ × ℝ × ℝ) :=
  {c | ∃ ω₁ l₁₂ l₁₃ l₁₄ : ℝ, 0 ≤ ω₁ ∧ c = starThreeCov ω₁ l₁₂ l₁₃ l₁₄}

@[simp]
theorem mem_starThreeModel_iff {c : ℝ × ℝ × ℝ} :
    c ∈ starThreeModel ↔
      ∃ ω₁ l₁₂ l₁₃ l₁₄ : ℝ, 0 ≤ ω₁ ∧ c = starThreeCov ω₁ l₁₂ l₁₃ l₁₄ := Iff.rfl

/-- The set of off-diagonal observable covariance triples realizable by $D(G(D_1; 1))$ with
$\omega_1, \omega_5, \omega_6 \ge 0$. -/
def canonicalThreeModel : Set (ℝ × ℝ × ℝ) :=
  {c | ∃ ω₁ ω₅ ω₆ l₁₂ l₁₃ l₆₂ l₆₄ l₅₃ l₅₄ : ℝ,
    0 ≤ ω₁ ∧ 0 ≤ ω₅ ∧ 0 ≤ ω₆ ∧
    c = canonicalThreeCov ω₁ ω₅ ω₆ l₁₂ l₁₃ l₆₂ l₆₄ l₅₃ l₅₄}

@[simp]
theorem mem_canonicalThreeModel_iff {c : ℝ × ℝ × ℝ} :
    c ∈ canonicalThreeModel ↔
      ∃ ω₁ ω₅ ω₆ l₁₂ l₁₃ l₆₂ l₆₄ l₅₃ l₅₄ : ℝ,
        0 ≤ ω₁ ∧ 0 ≤ ω₅ ∧ 0 ≤ ω₆ ∧
        c = canonicalThreeCov ω₁ ω₅ ω₆ l₁₂ l₁₃ l₆₂ l₆₄ l₅₃ l₅₄ := Iff.rfl

/-- The single-confounder star model `starThreeModel` is a strict subset of the three-confounder
canonical model `canonicalThreeModel`. -/
theorem starThreeModel_ssubset_canonicalThreeModel :
    starThreeModel ⊂ canonicalThreeModel := by
  refine ⟨?_, ?_⟩
  · rintro c ⟨ω₁, l₁₂, l₁₃, l₁₄, hω₁, rfl⟩
    exact ⟨ω₁, ω₁, ω₁, l₁₂, l₁₃, l₁₂, l₁₄, l₁₃, l₁₄, hω₁, hω₁, hω₁,
      starThreeCov_eq_canonicalThreeCov ω₁ l₁₂ l₁₃ l₁₄⟩
  · intro hsub
    obtain ⟨ω₁, ω₅, ω₆, l₁₂, l₁₃, l₆₂, l₆₄, l₅₃, l₅₄, h1, h5, h6, hneg⟩ :=
      exists_canonicalThreeCov_prod_neg
    have hmem : canonicalThreeCov ω₁ ω₅ ω₆ l₁₂ l₁₃ l₆₂ l₆₄ l₅₃ l₅₄ ∈ canonicalThreeModel :=
      ⟨ω₁, ω₅, ω₆, l₁₂, l₁₃, l₆₂, l₆₄, l₅₃, l₅₄, h1.le, h5.le, h6.le, rfl⟩
    obtain ⟨ω₁', l₁₂', l₁₃', l₁₄', hω₁', heq⟩ := hsub hmem
    have hnonneg := starThreeCov_prod_nonneg hω₁' l₁₂' l₁₃' l₁₄'
    rw [← heq] at hnonneg
    linarith

/-- Full $3 \times 3$ positive definite observable covariance model for the single-confounder star
DAG $D_1$ with $W_o = 0$, $\omega_1 > 0$, and diagonal error variances $d_\epsilon > 0$. -/
def starThreePDModel : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
  {S | ∃ (ω₁ l₁₂ l₁₃ l₁₄ : ℝ) (d_ε : Fin 3 → ℝ),
    0 < ω₁ ∧ (∀ i : Fin 3, 0 < d_ε i) ∧
    S = implicitObsCov (0 : Matrix (Fin 3) (Fin 3) ℝ)
      (explicitIdioCov (starThreeLoading l₁₂ l₁₃ l₁₄) (Matrix.diagonal ![ω₁])
        (Matrix.diagonal d_ε))}

@[simp]
theorem mem_starThreePDModel_iff {S : Matrix (Fin 3) (Fin 3) ℝ} :
    S ∈ starThreePDModel ↔
      ∃ (ω₁ l₁₂ l₁₃ l₁₄ : ℝ) (d_ε : Fin 3 → ℝ),
        0 < ω₁ ∧ (∀ i : Fin 3, 0 < d_ε i) ∧
        S = implicitObsCov (0 : Matrix (Fin 3) (Fin 3) ℝ)
          (explicitIdioCov (starThreeLoading l₁₂ l₁₃ l₁₄) (Matrix.diagonal ![ω₁])
            (Matrix.diagonal d_ε)) := by rfl

/-- Full $3 \times 3$ positive definite observable covariance model for the three-confounder
canonical DAG $D(G(D_1; 1))$ with $W_o = 0$, $\omega_1, \omega_5, \omega_6 > 0$, and
$d_\epsilon > 0$. -/
def canonicalThreePDModel : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
  {S | ∃ (ω₁ ω₅ ω₆ l₁₂ l₁₃ l₆₂ l₆₄ l₅₃ l₅₄ : ℝ) (d_ε : Fin 3 → ℝ),
    0 < ω₁ ∧ 0 < ω₅ ∧ 0 < ω₆ ∧ (∀ i : Fin 3, 0 < d_ε i) ∧
    S = implicitObsCov (0 : Matrix (Fin 3) (Fin 3) ℝ)
      (explicitIdioCov (canonicalThreeLoading l₁₂ l₁₃ l₆₂ l₆₄ l₅₃ l₅₄)
        (Matrix.diagonal ![ω₁, ω₆, ω₅]) (Matrix.diagonal d_ε))}

@[simp]
theorem mem_canonicalThreePDModel_iff {S : Matrix (Fin 3) (Fin 3) ℝ} :
    S ∈ canonicalThreePDModel ↔
      ∃ (ω₁ ω₅ ω₆ l₁₂ l₁₃ l₆₂ l₆₄ l₅₃ l₅₄ : ℝ) (d_ε : Fin 3 → ℝ),
        0 < ω₁ ∧ 0 < ω₅ ∧ 0 < ω₆ ∧ (∀ i : Fin 3, 0 < d_ε i) ∧
        S = implicitObsCov (0 : Matrix (Fin 3) (Fin 3) ℝ)
          (explicitIdioCov (canonicalThreeLoading l₁₂ l₁₃ l₆₂ l₆₄ l₅₃ l₅₄)
            (Matrix.diagonal ![ω₁, ω₆, ω₅]) (Matrix.diagonal d_ε)) := by rfl

private theorem implicitObsCov_zero_eq {n : ℕ} (Ω : Matrix (Fin n) (Fin n) ℝ) :
    implicitObsCov (0 : Matrix (Fin n) (Fin n) ℝ) Ω = Ω := by
  rw [implicitObsCov_def, sub_zero, inv_one, Matrix.one_mul, transpose_one, Matrix.mul_one]

/-- Every covariance matrix in `starThreePDModel` is symmetric positive definite. -/
theorem starThreePDModel_posDef : ∀ S ∈ starThreePDModel, S.PosDef := by
  rintro S ⟨ω₁, l₁₂, l₁₃, l₁₄, d_ε, hω₁, hd_ε, rfl⟩
  rw [implicitObsCov_zero_eq]
  exact explicitIdioCov_diagonal_posDef (starThreeLoading l₁₂ l₁₃ l₁₄)
    (fun u ↦ by fin_cases u; exact hω₁) hd_ε

/-- Every covariance matrix in `canonicalThreePDModel` is symmetric positive definite. -/
theorem canonicalThreePDModel_posDef : ∀ S ∈ canonicalThreePDModel, S.PosDef := by
  rintro S ⟨ω₁, ω₅, ω₆, l₁₂, l₁₃, l₆₂, l₆₄, l₅₃, l₅₄, d_ε, h1, h5, h6, hd_ε, rfl⟩
  rw [implicitObsCov_zero_eq]
  exact explicitIdioCov_diagonal_posDef (canonicalThreeLoading l₁₂ l₁₃ l₆₂ l₆₄ l₅₃ l₅₄)
    (fun u ↦ by fin_cases u <;> assumption) hd_ε

/-- High-noise submodel of `starThreePDModel` where each observable error variance dominates the
corresponding latent variance contribution: $\omega_1 l_{1,k}^2 < d_{\epsilon,k}$. -/
def starThreeHighNoisePDModel : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
  {S | ∃ (ω₁ l₁₂ l₁₃ l₁₄ : ℝ) (d_ε : Fin 3 → ℝ),
    0 < ω₁ ∧ (∀ i : Fin 3, 0 < d_ε i) ∧
    ω₁ * l₁₂ ^ 2 < d_ε 0 ∧ ω₁ * l₁₃ ^ 2 < d_ε 1 ∧ ω₁ * l₁₄ ^ 2 < d_ε 2 ∧
    S = implicitObsCov (0 : Matrix (Fin 3) (Fin 3) ℝ)
      (explicitIdioCov (starThreeLoading l₁₂ l₁₃ l₁₄) (Matrix.diagonal ![ω₁])
        (Matrix.diagonal d_ε))}

/-- There exist positive definite covariance matrices in `canonicalThreePDModel` outside
`starThreePDModel` (witnessed by $\Sigma_{01}\Sigma_{02}\Sigma_{12} = -1 < 0$). -/
theorem canonicalThreePDModel_diff_starThreePDModel_nonempty :
    (canonicalThreePDModel \ starThreePDModel).Nonempty := by
  let S := implicitObsCov (0 : Matrix (Fin 3) (Fin 3) ℝ)
    (explicitIdioCov (canonicalThreeLoading 1 1 1 1 1 (-1))
      (Matrix.diagonal ![1, 1, 1]) (Matrix.diagonal (fun _ : Fin 3 ↦ 1)))
  refine ⟨S, ⟨1, 1, 1, 1, 1, 1, 1, 1, -1, fun _ ↦ 1,
    zero_lt_one, zero_lt_one, zero_lt_one, fun _ ↦ zero_lt_one, rfl⟩, ?_⟩
  rintro ⟨ω₁, l₁₂, l₁₃, l₁₄, d_ε, hω₁, _, hS⟩
  have hc := (canonicalThreeObsCov_offDiag_eq 1 1 1 1 1 1 1 1 (-1) (fun _ ↦ 1)).2
  have hs := (starThreeObsCov_offDiag_eq ω₁ l₁₂ l₁₃ l₁₄ d_ε).2
  change (S 0 1, S 0 2, S 1 2) = canonicalThreeCov 1 1 1 1 1 1 1 1 (-1) at hc
  rw [← hS] at hs
  have hprod := congr_arg covTripleProd (hc.symm.trans hs)
  rw [canonicalThreeCov_prod_eq] at hprod
  have hnonneg := starThreeCov_prod_nonneg hω₁.le l₁₂ l₁₃ l₁₄
  linarith

private theorem explicitIdioCov_diagonal_apply {J_O J_U : Type*}
    [Fintype J_U] [DecidableEq J_O] [DecidableEq J_U]
    (Λ : Matrix J_O J_U ℝ) (d_ξ : J_U → ℝ) (d_ε : J_O → ℝ) (i j : J_O) :
    explicitIdioCov Λ (Matrix.diagonal d_ξ) (Matrix.diagonal d_ε) i j =
      (∑ u : J_U, Λ i u * d_ξ u * Λ j u) + if i = j then d_ε i else 0 := by
  rw [explicitIdioCov_def, Matrix.add_apply, Matrix.diagonal_apply, Matrix.mul_apply]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Matrix.mul_diagonal]; rfl

/-- On the high-noise regime $\omega_1 l_{1,k}^2 < d_{\epsilon,k}$, the full $3 \times 3$ positive
definite star model embeds strictly into `canonicalThreePDModel`. -/
theorem starThreeHighNoisePDModel_ssubset_canonicalThreePDModel :
    starThreeHighNoisePDModel ⊂ canonicalThreePDModel := by
  refine ⟨?_, ?_⟩
  · rintro S ⟨ω₁, l₁₂, l₁₃, l₁₄, d_ε, hω₁, _, h0, h1, h2, rfl⟩
    let d_ε' : Fin 3 → ℝ := ![d_ε 0 - ω₁ * l₁₂ ^ 2, d_ε 1 - ω₁ * l₁₃ ^ 2, d_ε 2 - ω₁ * l₁₄ ^ 2]
    refine ⟨ω₁, ω₁, ω₁, l₁₂, l₁₃, l₁₂, l₁₄, l₁₃, l₁₄, d_ε', hω₁, hω₁, hω₁, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [d_ε'] <;> linarith
    · rw [implicitObsCov_zero_eq, implicitObsCov_zero_eq]
      ext i j
      rw [explicitIdioCov_diagonal_apply, explicitIdioCov_diagonal_apply,
        starThreeLoading_def, canonicalThreeLoading_def, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp [d_ε'] <;> ring
  · intro hsub
    obtain ⟨S, hcan, hnotstar⟩ := canonicalThreePDModel_diff_starThreePDModel_nonempty
    obtain ⟨ω₁, l₁₂, l₁₃, l₁₄, d_ε, hω₁, hd_ε, _, _, _, rfl⟩ := hsub hcan
    exact hnotstar ⟨ω₁, l₁₂, l₁₃, l₁₄, d_ε, hω₁, hd_ε, rfl⟩

/-- Conversely, for sufficiently small error variances, `starThreePDModel` is not contained in
`canonicalThreePDModel`: the star matrix with $\omega_1 = 1$, $l = (1,1,1)$, and
$d_\epsilon = (1/2, 1/2, 1/2)$ has trace $9/2 < 6$, whereas any `canonicalThreePDModel` matrix
with off-diagonal entries $(1, 1, 1)$ has trace strictly greater than $6$. -/
theorem starThreePDModel_diff_canonicalThreePDModel_nonempty :
    (starThreePDModel \ canonicalThreePDModel).Nonempty := by
  let S := implicitObsCov (0 : Matrix (Fin 3) (Fin 3) ℝ)
    (explicitIdioCov (starThreeLoading 1 1 1) (Matrix.diagonal ![1])
      (Matrix.diagonal ![(1 : ℝ) / 2, 1 / 2, 1 / 2]))
  refine ⟨S, ⟨1, 1, 1, 1, ![(1 : ℝ) / 2, 1 / 2, 1 / 2], zero_lt_one,
    fun i ↦ by fin_cases i <;> norm_num, rfl⟩, ?_⟩
  rintro ⟨ω₁, ω₅, ω₆, l₁₂, l₁₃, l₆₂, l₆₄, l₅₃, l₅₄, d_ε, hω₁, hω₅, hω₆, hd_ε, hS⟩
  have hS_star : S.trace = 9 / 2 ∧ S 0 1 = 1 ∧ S 0 2 = 1 ∧ S 1 2 = 1 := by
    dsimp [S]
    rw [implicitObsCov_zero_eq, Matrix.trace]
    simp only [Matrix.diag, Fin.sum_univ_three, Fin.sum_univ_one,
      explicitIdioCov_diagonal_apply, starThreeLoading_def]
    norm_num
  have hoff := (canonicalThreeObsCov_offDiag_eq ω₁ ω₅ ω₆ l₁₂ l₁₃ l₆₂ l₆₄ l₅₃ l₅₄ d_ε).2
  rw [← hS, canonicalThreeCov_def] at hoff
  have hS_can : S.trace =
      ω₁ * (l₁₂ ^ 2 + l₁₃ ^ 2) + ω₆ * (l₆₂ ^ 2 + l₆₄ ^ 2) + ω₅ * (l₅₃ ^ 2 + l₅₄ ^ 2) +
        (d_ε 0 + d_ε 1 + d_ε 2) ∧
      S 0 1 = ω₁ * l₁₂ * l₁₃ ∧ S 0 2 = ω₆ * l₆₂ * l₆₄ ∧ S 1 2 = ω₅ * l₅₃ * l₅₄ := by
    refine ⟨?_, congrArg Prod.fst hoff, congrArg (fun p ↦ p.2.1) hoff,
      congrArg (fun p ↦ p.2.2) hoff⟩
    rw [hS, implicitObsCov_zero_eq, Matrix.trace]
    simp only [Matrix.diag, Fin.sum_univ_three, explicitIdioCov_diagonal_apply,
      canonicalThreeLoading_def]
    norm_num; ring
  have h1 : 2 * (ω₁ * l₁₂ * l₁₃) ≤ ω₁ * (l₁₂ ^ 2 + l₁₃ ^ 2) := by
    nlinarith [mul_nonneg hω₁.le (sq_nonneg (l₁₂ - l₁₃))]
  have h2 : 2 * (ω₆ * l₆₂ * l₆₄) ≤ ω₆ * (l₆₂ ^ 2 + l₆₄ ^ 2) := by
    nlinarith [mul_nonneg hω₆.le (sq_nonneg (l₆₂ - l₆₄))]
  have h3 : 2 * (ω₅ * l₅₃ * l₅₄) ≤ ω₅ * (l₅₃ ^ 2 + l₅₄ ^ 2) := by
    nlinarith [mul_nonneg hω₅.le (sq_nonneg (l₅₃ - l₅₄))]
  have hd0 := hd_ε 0
  have hd1 := hd_ε 1
  have hd2 := hd_ε 2
  linarith

end Papers.arxiv_2503_09194

end
