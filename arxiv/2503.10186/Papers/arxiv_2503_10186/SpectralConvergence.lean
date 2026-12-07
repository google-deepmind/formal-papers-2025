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

public import Papers.arxiv_2503_10186.MatrixTools
public import Papers.arxiv_2503_10186.QLearningDynamics
public import Papers.arxiv_2503_10186.RandomGraphs

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Intensity of Identical Interests, Half-Edge Kronecker Decomposition, and Convergence

This module formalizes the intensity of identical interests $\delta_I$, the uniform bimatrix
network assumption, the undirected half-edge Kronecker product decomposition of the symmetrized
pseudo-Jacobian, Lemma 1 (global asymptotic stability of continuous-time Q-Learning Dynamics when
$T_k > \delta_I \cdot \rho(G)$), and the repaired high-probability convergence theorems for
Erdős–Rényi and balanced Stochastic Block Model random networks ($T_k > \delta_I \cdot \rho^{ER}$
and $T_k > \delta_I \cdot \rho^{SB}$).

## Main declarations

- `Papers.arxiv_2503_10186.intensityOfIdenticalInterests`,
  `Papers.arxiv_2503_10186.intensityOfIdenticalInterests_nonneg`,
  `Papers.arxiv_2503_10186.norm_payoff_add_transpose_le_intensityOfIdenticalInterests`,
  `Papers.arxiv_2503_10186.intensityOfIdenticalInterests_eq_zero_of_zeroSum`: intensity of
  identical interests $\delta_I = \max_{(k,l) \in \mathcal{E}} \|A^{kl} + (A^{lk})^\top\|_2$.
- `Papers.arxiv_2503_10186.IsBimatrixNetworkGame`,
  `Papers.arxiv_2503_10186.intensityOfIdenticalInterests_le_of_isBimatrixNetworkGame`,
  `Papers.arxiv_2503_10186.intensityOfIdenticalInterests_eq_of_isBimatrixNetworkGame`:
  Assumption 1 (every edge is assigned the bimatrix pair $(A, B)$ in either orientation).
- `Papers.arxiv_2503_10186.forwardHalfEdgeMatrix`,
  `Papers.arxiv_2503_10186.backwardHalfEdgeMatrix`,
  `Papers.arxiv_2503_10186.forwardHalfEdgeMatrix_add_backwardHalfEdgeMatrix_eq_adjMatrix`,
  `Papers.arxiv_2503_10186.offDiagPayoffMatrix`,
  `Papers.arxiv_2503_10186.offDiagPayoffMatrix_eq_kronecker`,
  `Papers.arxiv_2503_10186.l2_opNorm_offDiagPayoffMatrix_le`,
  `Papers.arxiv_2503_10186.isStronglyMonotoneOperatorOn_regPseudoGrad_of_isBimatrixNetworkGame`:
  half-edge adjacency splitting $G = G_{k \to l} + G_{l \to k}$, Kronecker product identity for the
  symmetrized off-diagonal payoff operator, and strong monotonicity modulus
  $\min_k T_k - \delta_I \rho(G)$.
- `Papers.arxiv_2503_10186.qld_spectralRadius_convergence`,
  `Papers.arxiv_2503_10186.qld_spectralRadius_global_convergence`:
  Lemma 1, including unconditional global trajectory existence
  and convergence from any `x₀ ∈ interiorSimplex`.
- `Papers.arxiv_2503_10186.er_qld_convergence`,
  `Papers.arxiv_2503_10186.er_qld_global_convergence`:
  repaired Theorem 1 under $T_k > \delta_I \cdot \rho^{ER}$.
- `Papers.arxiv_2503_10186.sbm_qld_convergence`,
  `Papers.arxiv_2503_10186.sbm_qld_global_convergence`:
  repaired Theorem 2 under $T_k > \delta_I \cdot \rho^{SB}$.

## Source correspondence

Corresponds to `tex_files/convergence.tex` and `appendix.tex`:
- `convergence.tex`, `\label{def:id_interests}`: `intensityOfIdenticalInterests` and lemmas.
- `convergence.tex`, `\label{ass::bimatrix-network}` and `appendix.tex`, `\label{app::undirected}`:
  `IsBimatrixNetworkGame`, `forwardHalfEdgeMatrix`, `backwardHalfEdgeMatrix`,
  `forwardHalfEdgeMatrix_add_backwardHalfEdgeMatrix_eq_adjMatrix`.
- `appendix.tex`, `\label{app::proof1}`: `offDiagPayoffMatrix`,
  `offDiagPayoffMatrix_eq_kronecker`, `l2_opNorm_offDiagPayoffMatrix_le`,
  `isStronglyMonotoneOperatorOn_regPseudoGrad_of_isBimatrixNetworkGame`.
- `convergence.tex`, `\label{lem::qld-spectral-radius}`: `qld_spectralRadius_convergence`,
  `qld_spectralRadius_global_convergence`.
- `convergence.tex`, `\label{thm::er-convergence}` and `\label{thm::sbm-convergence}`:
  `er_qld_convergence`, `er_qld_global_convergence`, `sbm_qld_convergence`, and
  `sbm_qld_global_convergence` (restoring the factor $\delta_I$ from Lemma 1; see
  `Papers/arxiv_2503_10186/README.md`, Entry 1).

## Formalization notes

See `Papers/arxiv_2503_10186/README.md` (`## Formalization Notes`, Entry 1): compiled Theorems 1
and 2 in `convergence.tex` (lines 116 and 127) write $T_k(N) > \rho^{ER}$ and
$T_k(N) > \rho^{SB}$, omitting the intensity factor $\delta_I$ from Lemma 1
($T_k > \delta_I \cdot \rho(G)$, line 37). `er_qld_convergence`, `er_qld_global_convergence`,
`sbm_qld_convergence`, and `sbm_qld_global_convergence` state the repaired sufficient conditions
$T_k > \delta_I \cdot \rho^{ER}$ and $T_k > \delta_I \cdot \rho^{SB}$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.L2Operator Kronecker

namespace Papers.arxiv_2503_10186

/-! ### 1. Intensity of Identical Interests and Bimatrix Network Assumption -/

section IntensityAndBimatrix

/-- Intensity of identical interests:
$\delta_I = \max_{(k, l) \in \mathcal{E}} \|A^{kl} + (A^{lk})^\top\|_2$, defaulting to `0` on an
edgeless network. -/
noncomputable def intensityOfIdenticalInterests {V : Type*} [Fintype V] {Act : V → Type*}
    [∀ k, Fintype (Act k)] (G : NetworkPolymatrixGame V Act) : ℝ := by
  classical
  let s : Finset (V × V) := Finset.univ.filter fun e : V × V ↦ G.graph.Adj e.1 e.2
  let f : V × V → NNReal :=
    fun e ↦ ⟨‖G.payoff e.1 e.2 + (G.payoff e.2 e.1)ᵀ‖, norm_nonneg _⟩
  exact ((s.sup f : NNReal) : ℝ)

/-- Nonnegativity of `intensityOfIdenticalInterests G`. -/
theorem intensityOfIdenticalInterests_nonneg {V : Type*} [Fintype V] {Act : V → Type*}
    [∀ k, Fintype (Act k)] (G : NetworkPolymatrixGame V Act) :
    0 ≤ intensityOfIdenticalInterests G := by
  classical
  unfold intensityOfIdenticalInterests
  exact NNReal.coe_nonneg _

/-- Along every edge `(k, l)` of `G`, `‖G.payoff k l + (G.payoff l k)ᵀ‖ ≤
intensityOfIdenticalInterests G`. -/
theorem norm_payoff_add_transpose_le_intensityOfIdenticalInterests {V : Type*} [Fintype V]
    {Act : V → Type*} [∀ k, Fintype (Act k)] [∀ k, DecidableEq (Act k)]
    (G : NetworkPolymatrixGame V Act) {k l : V} (hadj : G.graph.Adj k l) :
    ‖G.payoff k l + (G.payoff l k)ᵀ‖ ≤ intensityOfIdenticalInterests G := by
  classical
  unfold intensityOfIdenticalInterests
  have hmem : (k, l) ∈ Finset.univ.filter fun e : V × V ↦ G.graph.Adj e.1 e.2 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ (k, l), hadj⟩
  exact NNReal.coe_le_coe.mpr (Finset.le_sup
    (f := fun e : V × V ↦ (⟨‖G.payoff e.1 e.2 + (G.payoff e.2 e.1)ᵀ‖, norm_nonneg _⟩ : NNReal))
    hmem)

/-- Upper bound on `intensityOfIdenticalInterests G` from an edgewise bound `c ≥ 0`. -/
theorem intensityOfIdenticalInterests_le_of_forall {V : Type*} [Fintype V] {Act : V → Type*}
    [∀ k, Fintype (Act k)] [∀ k, DecidableEq (Act k)]
    (G : NetworkPolymatrixGame V Act) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ k l : V, G.graph.Adj k l → ‖G.payoff k l + (G.payoff l k)ᵀ‖ ≤ c) :
    intensityOfIdenticalInterests G ≤ c := by
  classical
  unfold intensityOfIdenticalInterests
  let s : Finset (V × V) := Finset.univ.filter fun e : V × V ↦ G.graph.Adj e.1 e.2
  let f : V × V → NNReal :=
    fun e ↦ ⟨‖G.payoff e.1 e.2 + (G.payoff e.2 e.1)ᵀ‖, norm_nonneg _⟩
  lift c to NNReal using hc
  exact NNReal.coe_le_coe.mpr (Finset.sup_le fun e he ↦
    NNReal.coe_le_coe.mp (h e.1 e.2 (Finset.mem_filter.mp he).2))

/-- Every pairwise zero-sum network polymatrix game (`G.payoff k l = -(G.payoff l k)ᵀ` on every
edge) has `intensityOfIdenticalInterests G = 0`. -/
theorem intensityOfIdenticalInterests_eq_zero_of_zeroSum {V : Type*} [Fintype V] {Act : V → Type*}
    [∀ k, Fintype (Act k)] (G : NetworkPolymatrixGame V Act)
    (hzero : ∀ k l : V, G.graph.Adj k l → G.payoff k l = -(G.payoff l k)ᵀ) :
    intensityOfIdenticalInterests G = 0 := by
  classical
  exact le_antisymm
    (intensityOfIdenticalInterests_le_of_forall G le_rfl fun k l hadj ↦ by
      rw [hzero k l hadj, neg_add_cancel, norm_zero])
    (intensityOfIdenticalInterests_nonneg G)

/-- **Assumption 1 (`\label{ass::bimatrix-network}` and `\label{app::undirected}`)**: every
undirected edge `{k, l}` of `G` is assigned the same bimatrix pair `(A, B)`, i.e., either
`(G.payoff k l, G.payoff l k) = (A, B)` or `(G.payoff k l, G.payoff l k) = (B, A)`. -/
def IsBimatrixNetworkGame {V α : Type*} (G : NetworkPolymatrixGame V (fun _ ↦ α))
    (A B : Matrix α α ℝ) : Prop :=
  ∀ k l : V, G.graph.Adj k l →
    (G.payoff k l = A ∧ G.payoff l k = B) ∨ (G.payoff k l = B ∧ G.payoff l k = A)

/-- Under `IsBimatrixNetworkGame G A B`, `intensityOfIdenticalInterests G ≤ ‖A + Bᵀ‖`. -/
theorem intensityOfIdenticalInterests_le_of_isBimatrixNetworkGame {V α : Type*} [Fintype V]
    [Fintype α] [DecidableEq α] {G : NetworkPolymatrixGame V (fun _ ↦ α)}
    {A B : Matrix α α ℝ} (hG : IsBimatrixNetworkGame G A B) :
    intensityOfIdenticalInterests G ≤ ‖A + Bᵀ‖ := by
  refine intensityOfIdenticalInterests_le_of_forall G (norm_nonneg _) fun k l hadj ↦ ?_
  rcases hG k l hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]
    calc ‖B + Aᵀ‖ = ‖(A + Bᵀ)ᵀ‖ := by
          rw [Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
      _ ≤ ‖A + Bᵀ‖ := (l2_opNorm_transpose (A + Bᵀ)).le

/-- Under `IsBimatrixNetworkGame G A B` on a graph with at least one edge,
`intensityOfIdenticalInterests G = ‖A + Bᵀ‖`. -/
theorem intensityOfIdenticalInterests_eq_of_isBimatrixNetworkGame {V α : Type*} [Fintype V]
    [Fintype α] [DecidableEq α] {G : NetworkPolymatrixGame V (fun _ ↦ α)}
    {A B : Matrix α α ℝ} (hG : IsBimatrixNetworkGame G A B)
    (hedge : ∃ k l : V, G.graph.Adj k l) :
    intensityOfIdenticalInterests G = ‖A + Bᵀ‖ := by
  refine le_antisymm (intensityOfIdenticalInterests_le_of_isBimatrixNetworkGame hG) ?_
  obtain ⟨k, l, hadj⟩ := hedge
  have hle := norm_payoff_add_transpose_le_intensityOfIdenticalInterests G hadj
  rcases hG k l hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rwa [h1, h2] at hle
  · rw [h1, h2] at hle
    have heq : ‖B + Aᵀ‖ = ‖A + Bᵀ‖ := by
      calc ‖B + Aᵀ‖ = ‖(A + Bᵀ)ᵀ‖ := by
            rw [Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
        _ = ‖A + Bᵀ‖ := l2_opNorm_transpose (A + Bᵀ)
    rwa [heq] at hle

end IntensityAndBimatrix

/-! ### 2. Half-Edge Adjacency Splitting and Kronecker Product Bound -/

section HalfEdgeDecomposition

/-- Orientation predicate selecting the forward half-edge `k → l` along which `A` is played in
an undirected bimatrix network game (breaking ties when `A = B` via `WellOrderingRel`). -/
def forwardHalfEdgePred {V α : Type*} (G : NetworkPolymatrixGame V (fun _ ↦ α))
    (A B : Matrix α α ℝ) (k l : V) : Prop :=
  G.graph.Adj k l ∧
    (G.payoff k l = A ∧ G.payoff l k = B) ∧
    (¬ (G.payoff l k = A ∧ G.payoff k l = B) ∨ WellOrderingRel k l)

private lemma forwardHalfEdgePred_iff_not_symm {V α : Type*}
    {G : NetworkPolymatrixGame V (fun _ ↦ α)} {A B : Matrix α α ℝ}
    (hG : IsBimatrixNetworkGame G A B) {k l : V} (hadj : G.graph.Adj k l) :
    forwardHalfEdgePred G A B k l ↔ ¬ forwardHalfEdgePred G A B l k := by
  have hadj_symm : G.graph.Adj l k := hadj.symm
  have hne : k ≠ l := hadj.ne
  constructor
  · rintro ⟨_, hkl, htie⟩ ⟨_, hlk, htie'⟩
    rcases htie with hnot | hwo
    · exact hnot hlk
    · rcases htie' with hnot' | hwo'
      · exact hnot' hkl
      · exact asymm_of WellOrderingRel hwo hwo'
  · intro hnot_lk
    rcases hG k l hadj with hkl | hlk
    · refine ⟨hadj, hkl, ?_⟩
      by_cases hrev : G.graph.Adj l k ∧ (G.payoff l k = A ∧ G.payoff k l = B)
      · right
        rcases trichotomous_of WellOrderingRel k l with h1 | rfl | h2
        · exact h1
        · exact absurd rfl hne
        · exact absurd ⟨hadj_symm, hrev.2, Or.inr h2⟩ hnot_lk
      · left
        exact fun h ↦ hrev ⟨hadj_symm, h⟩
    · rcases trichotomous_of WellOrderingRel k l with h1 | rfl | h2
      · by_cases hboth : G.graph.Adj l k → (G.payoff k l = A ∧ G.payoff l k = B)
        · exact ⟨hadj, hboth hadj_symm, Or.inr h1⟩
        · have hnot_both : ¬ (G.payoff k l = A ∧ G.payoff l k = B) :=
            fun h ↦ hboth fun _ ↦ h
          exact absurd ⟨hadj_symm, ⟨hlk.2, hlk.1⟩, Or.inl hnot_both⟩ hnot_lk
      · exact absurd rfl hne
      · exact absurd ⟨hadj_symm, ⟨hlk.2, hlk.1⟩, Or.inr h2⟩ hnot_lk

/-- Half-edge adjacency matrix $G_{k \to l}$ recording directed half-edges along which matrix `A`
is played. -/
noncomputable def forwardHalfEdgeMatrix {V α : Type*} (G : NetworkPolymatrixGame V (fun _ ↦ α))
    (A B : Matrix α α ℝ) : Matrix V V ℝ := by
  classical
  exact Matrix.of fun k l ↦ if forwardHalfEdgePred G A B k l then 1 else 0

/-- Half-edge adjacency matrix $G_{l \to k} = G_{k \to l}^\top$ recording directed half-edges
along which matrix `B` is played. -/
noncomputable def backwardHalfEdgeMatrix {V α : Type*} (G : NetworkPolymatrixGame V (fun _ ↦ α))
    (A B : Matrix α α ℝ) : Matrix V V ℝ :=
  (forwardHalfEdgeMatrix G A B)ᵀ

/-- Undirected adjacency matrix decomposition $G = G_{k \to l} + G_{l \to k}$. -/
theorem forwardHalfEdgeMatrix_add_backwardHalfEdgeMatrix_eq_adjMatrix {V α : Type*}
    {G : NetworkPolymatrixGame V (fun _ ↦ α)} {A B : Matrix α α ℝ}
    (hG : IsBimatrixNetworkGame G A B) :
    forwardHalfEdgeMatrix G A B + backwardHalfEdgeMatrix G A B =
      by classical exact G.graph.adjMatrix ℝ := by
  classical
  ext k l
  simp only [Matrix.add_apply, forwardHalfEdgeMatrix, backwardHalfEdgeMatrix,
    Matrix.transpose_apply, Matrix.of_apply, SimpleGraph.adjMatrix_apply]
  by_cases hadj : G.graph.Adj k l
  · have hiff := forwardHalfEdgePred_iff_not_symm hG hadj
    by_cases hf : forwardHalfEdgePred G A B k l
    · have hnf : ¬ forwardHalfEdgePred G A B l k := hiff.mp hf
      simp [hadj, hf, hnf]
    · have hbf : forwardHalfEdgePred G A B l k := Classical.not_not.mp (mt hiff.mpr hf)
      simp [hadj, hf, hbf]
  · have hnf : ¬ forwardHalfEdgePred G A B k l := fun h ↦ hadj h.1
    have hnb : ¬ forwardHalfEdgePred G A B l k := fun h ↦ hadj h.1.symm
    simp [hadj, hnf, hnb]

/-- Entrywise dominance `0 ≤ (G_{k → l})_{kl} ≤ G_{kl}` for `forwardHalfEdgeMatrix`. -/
theorem forwardHalfEdgeMatrix_nonneg_le_adjMatrix {V α : Type*}
    (G : NetworkPolymatrixGame V (fun _ ↦ α)) [DecidableRel G.graph.Adj]
    (A B : Matrix α α ℝ) (k l : V) :
    0 ≤ forwardHalfEdgeMatrix G A B k l ∧
      forwardHalfEdgeMatrix G A B k l ≤ if G.graph.Adj k l then (1 : ℝ) else 0 := by
  simp only [forwardHalfEdgeMatrix, Matrix.of_apply]
  by_cases hf : forwardHalfEdgePred G A B k l
  · simp [hf, hf.1]
  · by_cases hadj : G.graph.Adj k l
    · simp [hf, hadj]
    · simp [hf, hadj]

/-- Entrywise dominance `0 ≤ (G_{l → k})_{kl} ≤ G_{kl}` for `backwardHalfEdgeMatrix`. -/
theorem backwardHalfEdgeMatrix_nonneg_le_adjMatrix {V α : Type*}
    (G : NetworkPolymatrixGame V (fun _ ↦ α)) [DecidableRel G.graph.Adj]
    (A B : Matrix α α ℝ) (k l : V) :
    0 ≤ backwardHalfEdgeMatrix G A B k l ∧
      backwardHalfEdgeMatrix G A B k l ≤ if G.graph.Adj k l then (1 : ℝ) else 0 := by
  have h := forwardHalfEdgeMatrix_nonneg_le_adjMatrix G A B l k
  simp only [backwardHalfEdgeMatrix, Matrix.transpose_apply]
  have hadj_iff : G.graph.Adj l k ↔ G.graph.Adj k l := G.graph.adj_comm l k
  simpa only [hadj_iff] using h

/-- Operator norm bound `‖G_{k → l}‖ ≤ graphSpectralRadius G.graph`. -/
theorem l2_opNorm_forwardHalfEdgeMatrix_le {V α : Type*} [Fintype V] [DecidableEq V]
    (G : NetworkPolymatrixGame V (fun _ ↦ α)) (A B : Matrix α α ℝ) :
    ‖forwardHalfEdgeMatrix G A B‖ ≤ graphSpectralRadius G.graph := by
  classical
  rw [graphSpectralRadius_eq_adjMatrix_realSpectralRadius,
    ← isSymm_l2_opNorm_eq_realSpectralRadius (G.graph.isSymm_adjMatrix (α := ℝ))]
  refine l2_opNorm_le_of_nonneg_le
    (fun k l ↦ (forwardHalfEdgeMatrix_nonneg_le_adjMatrix G A B k l).1)
    (fun k l ↦ ?_)
  rw [SimpleGraph.adjMatrix_apply]
  exact (forwardHalfEdgeMatrix_nonneg_le_adjMatrix G A B k l).2

/-- Operator norm bound `‖G_{l → k}‖ ≤ graphSpectralRadius G.graph`. -/
theorem l2_opNorm_backwardHalfEdgeMatrix_le {V α : Type*} [Fintype V] [DecidableEq V]
    (G : NetworkPolymatrixGame V (fun _ ↦ α)) (A B : Matrix α α ℝ) :
    ‖backwardHalfEdgeMatrix G A B‖ ≤ graphSpectralRadius G.graph := by
  rw [backwardHalfEdgeMatrix, l2_opNorm_transpose]
  exact l2_opNorm_forwardHalfEdgeMatrix_le G A B

/-- Symmetrized off-diagonal payoff operator $N + N^\top$ on `V × α`,
with `(k, l)` block equal to `-(G.payoff k l + (G.payoff l k)ᵀ)` when `G.graph.Adj k l` and `0`
otherwise. -/
noncomputable def offDiagPayoffMatrix {V α : Type*} (G : NetworkPolymatrixGame V (fun _ ↦ α)) :
    Matrix (V × α) (V × α) ℝ := by
  classical
  exact Matrix.of fun p q ↦
    if G.graph.Adj p.1 q.1 then -(G.payoff p.1 q.1 p.2 q.2 + G.payoff q.1 p.1 q.2 p.2) else 0

/-- Symmetry of `offDiagPayoffMatrix G`. -/
theorem offDiagPayoffMatrix_isSymm {V α : Type*} (G : NetworkPolymatrixGame V (fun _ ↦ α)) :
    (offDiagPayoffMatrix G).IsSymm := by
  classical
  ext ⟨k, i⟩ ⟨l, j⟩
  simp only [offDiagPayoffMatrix, Matrix.transpose_apply, Matrix.of_apply, G.graph.adj_comm]
  split_ifs with hadj
  · ring
  · rfl

/-- Kronecker product identity:
$N + N^\top = -\bigl(G_{k \to l} \otimes (A + B^\top) + G_{l \to k} \otimes (A^\top + B)\bigr)$. -/
theorem offDiagPayoffMatrix_eq_kronecker {V α : Type*}
    {G : NetworkPolymatrixGame V (fun _ ↦ α)} {A B : Matrix α α ℝ}
    (hG : IsBimatrixNetworkGame G A B) :
    offDiagPayoffMatrix G =
      -(forwardHalfEdgeMatrix G A B ⊗ₖ (A + Bᵀ) +
        backwardHalfEdgeMatrix G A B ⊗ₖ (Aᵀ + B)) := by
  classical
  ext ⟨k, i⟩ ⟨l, j⟩
  simp only [offDiagPayoffMatrix, forwardHalfEdgeMatrix, backwardHalfEdgeMatrix,
    Matrix.neg_apply, Matrix.add_apply, Matrix.kronecker_apply, Matrix.transpose_apply,
    Matrix.of_apply]
  by_cases hadj : G.graph.Adj k l
  · have hiff := forwardHalfEdgePred_iff_not_symm hG hadj
    by_cases hf : forwardHalfEdgePred G A B k l
    · have hnf : ¬ forwardHalfEdgePred G A B l k := hiff.mp hf
      have hkl : G.payoff k l = A := hf.2.1.1
      have hlk : G.payoff l k = B := hf.2.1.2
      simp [hadj, hf, hnf, hkl, hlk]
    · have hbf : forwardHalfEdgePred G A B l k := Classical.not_not.mp (mt hiff.mpr hf)
      have hlk : G.payoff l k = A := hbf.2.1.1
      have hkl : G.payoff k l = B := hbf.2.1.2
      simp only [hadj, hf, hbf, hkl, hlk, ↓reduceIte, zero_mul, one_mul, zero_add]
      ring
  · have hnf : ¬ forwardHalfEdgePred G A B k l := fun h ↦ hadj h.1
    have hnb : ¬ forwardHalfEdgePred G A B l k := fun h ↦ hadj h.1.symm
    simp [hadj, hnf, hnb]

/-- Spectral norm bound on `offDiagPayoffMatrix G`:
$\frac{1}{2} \|N + N^\top\|_2 \le \delta_I \cdot \rho(G)$. -/
theorem l2_opNorm_offDiagPayoffMatrix_le {V α : Type*} [Fintype V] [DecidableEq V]
    [Fintype α] [DecidableEq α] {G : NetworkPolymatrixGame V (fun _ ↦ α)}
    {A B : Matrix α α ℝ} (hG : IsBimatrixNetworkGame G A B) :
    ‖offDiagPayoffMatrix G‖ ≤
      2 * (intensityOfIdenticalInterests G * graphSpectralRadius G.graph) := by
  by_cases hedge : ∃ k l : V, G.graph.Adj k l
  · have hδ : intensityOfIdenticalInterests G = ‖A + Bᵀ‖ :=
      intensityOfIdenticalInterests_eq_of_isBimatrixNetworkGame hG hedge
    have hAtB : ‖Aᵀ + B‖ = ‖A + Bᵀ‖ := by
      have heq : Aᵀ + B = (A + Bᵀ)ᵀ := by
        ext i j
        simp
      rw [heq, l2_opNorm_transpose]
    rw [hδ, offDiagPayoffMatrix_eq_kronecker hG, norm_neg]
    calc ‖forwardHalfEdgeMatrix G A B ⊗ₖ (A + Bᵀ) +
          backwardHalfEdgeMatrix G A B ⊗ₖ (Aᵀ + B)‖
        ≤ ‖forwardHalfEdgeMatrix G A B ⊗ₖ (A + Bᵀ)‖ +
            ‖backwardHalfEdgeMatrix G A B ⊗ₖ (Aᵀ + B)‖ := norm_add_le _ _
      _ = ‖forwardHalfEdgeMatrix G A B‖ * ‖A + Bᵀ‖ +
            ‖backwardHalfEdgeMatrix G A B‖ * ‖Aᵀ + B‖ := by
          rw [l2_opNorm_kronecker, l2_opNorm_kronecker]
      _ ≤ graphSpectralRadius G.graph * ‖A + Bᵀ‖ +
            graphSpectralRadius G.graph * ‖A + Bᵀ‖ := by
          rw [hAtB]
          exact add_le_add
            (mul_le_mul_of_nonneg_right (l2_opNorm_forwardHalfEdgeMatrix_le G A B) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (l2_opNorm_backwardHalfEdgeMatrix_le G A B) (norm_nonneg _))
      _ = 2 * (‖A + Bᵀ‖ * graphSpectralRadius G.graph) := by ring
  · have hzero : offDiagPayoffMatrix G = 0 := by
      classical
      ext ⟨k, i⟩ ⟨l, j⟩
      have hadj : ¬ G.graph.Adj k l := fun h ↦ hedge ⟨k, l, h⟩
      simp [offDiagPayoffMatrix, hadj]
    rw [hzero, norm_zero]
    classical
    rw [graphSpectralRadius_eq_adjMatrix_realSpectralRadius]
    have hG0 : G.graph.adjMatrix ℝ = 0 := by
      ext k l
      have hadj : ¬ G.graph.Adj k l := fun h ↦ hedge ⟨k, l, h⟩
      simp [SimpleGraph.adjMatrix_apply, hadj]
    rw [hG0, ← isSymm_l2_opNorm_eq_realSpectralRadius Matrix.isSymm_zero, norm_zero,
      mul_zero, mul_zero]

/-- Quadratic-form identity linking the pseudo-gradient inner product to `offDiagPayoffMatrix G`:
$\langle F(x) - F(y), x - y \rangle = \frac{1}{2} w^\top (N + N^\top) w$ where
$w_{(k, i)} = x_{ki} - y_{ki}$. -/
theorem inner_pseudoGrad_sub_eq_half_offDiagPayoffMatrix {V α : Type*} [Fintype V] [Fintype α]
    (G : NetworkPolymatrixGame V (fun _ ↦ α)) (x y : JointSpace V (fun _ ↦ α)) :
    inner ℝ (pseudoGrad G x - pseudoGrad G y) (x - y) =
      (1 / 2 : ℝ) *
        ((fun p : V × α ↦ x ⟨p.1, p.2⟩ - y ⟨p.1, p.2⟩) ⬝ᵥ
          (offDiagPayoffMatrix G).mulVec (fun p : V × α ↦ x ⟨p.1, p.2⟩ - y ⟨p.1, p.2⟩)) := by
  classical
  let w : V × α → ℝ := fun p ↦ x ⟨p.1, p.2⟩ - y ⟨p.1, p.2⟩
  have hrew : ∀ k : V, ∀ i : α,
      (pseudoGrad G x ⟨k, i⟩ - pseudoGrad G y ⟨k, i⟩) * (x ⟨k, i⟩ - y ⟨k, i⟩) =
        ∑ l : V, ∑ j : α,
          (if G.graph.Adj k l then -(G.payoff k l i j * w (l, j) * w (k, i)) else 0) := by
    intro k i
    simp only [pseudoGrad_apply, w]
    rw [actionReward_def, actionReward_def]
    have hsub_sum :
        -(∑ l ∈ G.graph.neighborFinset k, ∑ j : α, G.payoff k l i j * x ⟨l, j⟩) -
          -(∑ l ∈ G.graph.neighborFinset k, ∑ j : α, G.payoff k l i j * y ⟨l, j⟩) =
        -(∑ l ∈ G.graph.neighborFinset k, ∑ j : α,
            G.payoff k l i j * (x ⟨l, j⟩ - y ⟨l, j⟩)) := by
      simp only [Finset.sum_sub_distrib, mul_sub]
      ring
    have hnb : G.graph.neighborFinset k = Finset.univ.filter (fun l ↦ G.graph.Adj k l) := by
      ext l
      simp [SimpleGraph.mem_neighborFinset]
    rw [hsub_sum, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, hnb, Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hadj : G.graph.Adj k l
    · simp [hadj, Finset.sum_mul]
    · simp [hadj]
  have h1 :
      inner ℝ (pseudoGrad G x - pseudoGrad G y) (x - y) =
        ∑ k : V, ∑ i : α, ∑ l : V, ∑ j : α,
          (if G.graph.Adj k l then -(G.payoff k l i j * w (l, j) * w (k, i)) else 0) := by
    rw [inner_sub_jointSpace]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ hrew k i
  have h2 :
      inner ℝ (pseudoGrad G x - pseudoGrad G y) (x - y) =
        ∑ k : V, ∑ i : α, ∑ l : V, ∑ j : α,
          (if G.graph.Adj k l then -(G.payoff l k j i * w (k, i) * w (l, j)) else 0) := by
    have hs1 :
        (∑ k : V, ∑ i : α, ∑ l : V, ∑ j : α,
          (if G.graph.Adj k l then -(G.payoff k l i j * w (l, j) * w (k, i)) else 0)) =
        ∑ i : α, ∑ k : V, ∑ l : V, ∑ j : α,
          (if G.graph.Adj k l then -(G.payoff k l i j * w (l, j) * w (k, i)) else 0) :=
      Finset.sum_comm
    have hs2 :
        (∑ i : α, ∑ k : V, ∑ l : V, ∑ j : α,
          (if G.graph.Adj k l then -(G.payoff k l i j * w (l, j) * w (k, i)) else 0)) =
        ∑ i : α, ∑ l : V, ∑ k : V, ∑ j : α,
          (if G.graph.Adj k l then -(G.payoff k l i j * w (l, j) * w (k, i)) else 0) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    have hs3 :
        (∑ i : α, ∑ l : V, ∑ k : V, ∑ j : α,
          (if G.graph.Adj k l then -(G.payoff k l i j * w (l, j) * w (k, i)) else 0)) =
        ∑ i : α, ∑ l : V, ∑ j : α, ∑ k : V,
          (if G.graph.Adj k l then -(G.payoff k l i j * w (l, j) * w (k, i)) else 0) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    have hs4 :
        (∑ i : α, ∑ l : V, ∑ j : α, ∑ k : V,
          (if G.graph.Adj k l then -(G.payoff k l i j * w (l, j) * w (k, i)) else 0)) =
        ∑ l : V, ∑ i : α, ∑ j : α, ∑ k : V,
          (if G.graph.Adj k l then -(G.payoff k l i j * w (l, j) * w (k, i)) else 0) :=
      Finset.sum_comm
    have hs5 :
        (∑ l : V, ∑ i : α, ∑ j : α, ∑ k : V,
          (if G.graph.Adj k l then -(G.payoff k l i j * w (l, j) * w (k, i)) else 0)) =
        ∑ l : V, ∑ j : α, ∑ i : α, ∑ k : V,
          (if G.graph.Adj k l then -(G.payoff k l i j * w (l, j) * w (k, i)) else 0) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    have hs6 :
        (∑ l : V, ∑ j : α, ∑ i : α, ∑ k : V,
          (if G.graph.Adj k l then -(G.payoff k l i j * w (l, j) * w (k, i)) else 0)) =
        ∑ l : V, ∑ j : α, ∑ k : V, ∑ i : α,
          (if G.graph.Adj k l then -(G.payoff k l i j * w (l, j) * w (k, i)) else 0) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [h1, hs1, hs2, hs3, hs4, hs5, hs6]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [G.graph.adj_comm]
  have hquad :
      (w ⬝ᵥ (offDiagPayoffMatrix G).mulVec w) =
        ∑ k : V, ∑ i : α, ∑ l : V, ∑ j : α,
          (if G.graph.Adj k l then
            -(G.payoff k l i j * w (l, j) * w (k, i)) +
              -(G.payoff l k j i * w (k, i) * w (l, j))
          else 0) := by
    simp only [dotProduct, Matrix.mulVec, offDiagPayoffMatrix, Matrix.of_apply,
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hadj
    · ring
    · ring
  have hsum_add :
      (∑ k : V, ∑ i : α, ∑ l : V, ∑ j : α,
        (if G.graph.Adj k l then -(G.payoff k l i j * w (l, j) * w (k, i)) else 0)) +
      (∑ k : V, ∑ i : α, ∑ l : V, ∑ j : α,
        (if G.graph.Adj k l then -(G.payoff l k j i * w (k, i) * w (l, j)) else 0)) =
      w ⬝ᵥ (offDiagPayoffMatrix G).mulVec w := by
    rw [hquad, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · ring
    · ring
  linarith

/-- Lower bound on the pseudo-gradient inner product under `IsBimatrixNetworkGame G A B`:
$\langle F(x) - F(y), x - y \rangle \ge -\delta_I \, \rho(G) \, \|x - y\|^2$. -/
theorem inner_pseudoGrad_sub_ge_neg_intensity_mul_spectralRadius {V α : Type*} [Fintype V]
    [Fintype α]
    {G : NetworkPolymatrixGame V (fun _ ↦ α)} {A B : Matrix α α ℝ}
    (hG : IsBimatrixNetworkGame G A B) (x y : JointSpace V (fun _ ↦ α)) :
    -(intensityOfIdenticalInterests G * graphSpectralRadius G.graph) * ‖x - y‖ ^ 2 ≤
      inner ℝ (pseudoGrad G x - pseudoGrad G y) (x - y) := by
  classical
  let w : V × α → ℝ := fun p ↦ x ⟨p.1, p.2⟩ - y ⟨p.1, p.2⟩
  let wE : EuclideanSpace ℝ (V × α) := WithLp.toLp 2 w
  let vE : EuclideanSpace ℝ (V × α) := WithLp.toLp 2 ((offDiagPayoffMatrix G).mulVec w)
  have hw_norm_sq : ‖wE‖ ^ 2 = ‖x - y‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, norm_sub_sq_jointSpace, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simp [wE, w, Real.norm_eq_abs, sq_abs]
  have hinner_eq : w ⬝ᵥ (offDiagPayoffMatrix G).mulVec w = inner ℝ wE vE := by
    simp only [dotProduct, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, wE, vE]
    exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
  have hcs : |w ⬝ᵥ (offDiagPayoffMatrix G).mulVec w| ≤ ‖offDiagPayoffMatrix G‖ * ‖x - y‖ ^ 2 := by
    rw [hinner_eq]
    calc |inner ℝ wE vE|
        ≤ ‖wE‖ * ‖vE‖ := abs_real_inner_le_norm wE vE
      _ ≤ ‖wE‖ * (‖offDiagPayoffMatrix G‖ * ‖wE‖) :=
          mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mulVec (offDiagPayoffMatrix G) wE)
            (norm_nonneg _)
      _ = ‖offDiagPayoffMatrix G‖ * ‖wE‖ ^ 2 := by ring
      _ = ‖offDiagPayoffMatrix G‖ * ‖x - y‖ ^ 2 := by rw [hw_norm_sq]
  have hquad_ge : -(‖offDiagPayoffMatrix G‖ * ‖x - y‖ ^ 2) ≤
      w ⬝ᵥ (offDiagPayoffMatrix G).mulVec w := (abs_le.mp hcs).1
  have hnorm_le := l2_opNorm_offDiagPayoffMatrix_le hG
  have hmul_le : ‖offDiagPayoffMatrix G‖ * ‖x - y‖ ^ 2 ≤
      2 * (intensityOfIdenticalInterests G * graphSpectralRadius G.graph) * ‖x - y‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hnorm_le (sq_nonneg _)
  rw [inner_pseudoGrad_sub_eq_half_offDiagPayoffMatrix]
  linarith

/-- Strong monotonicity of the entropy-regularized pseudo-gradient `regPseudoGrad G T` on
`interiorSimplex V (fun _ ↦ α)` with modulus $(\min_k T_k) - \delta_I \rho(G)$ under
`IsBimatrixNetworkGame G A B`. -/
theorem isStronglyMonotoneOperatorOn_regPseudoGrad_of_isBimatrixNetworkGame {V α : Type*}
    [Fintype V] [Nonempty V] [Fintype α]
    {G : NetworkPolymatrixGame V (fun _ ↦ α)} {A B : Matrix α α ℝ}
    (hG : IsBimatrixNetworkGame G A B) {T : V → ℝ} (hT : ∀ k, 0 < T k) :
    GameTheory.IsStronglyMonotoneOperatorOn (interiorSimplex V (fun _ ↦ α))
      ((Finset.univ.inf' Finset.univ_nonempty T) -
        intensityOfIdenticalInterests G * graphSpectralRadius G.graph)
      (regPseudoGrad G T) := by
  intro x hx y hy
  set τ : ℝ := Finset.univ.inf' Finset.univ_nonempty T
  have hx_mem : x ∈ jointSimplex V (fun _ ↦ α) := interiorSimplex_subset_jointSimplex _ _ hx
  have hy_mem : y ∈ jointSimplex V (fun _ ↦ α) := interiorSimplex_subset_jointSimplex _ _ hy
  have hgame := inner_pseudoGrad_sub_ge_neg_intensity_mul_spectralRadius hG x y
  have hent_k : ∀ k : V,
      τ * ∑ i : α, (x ⟨k, i⟩ - y ⟨k, i⟩) ^ 2 ≤
        ∑ i : α,
          (T k * (Real.log (x ⟨k, i⟩) + 1) - T k * (Real.log (y ⟨k, i⟩) + 1)) *
            (x ⟨k, i⟩ - y ⟨k, i⟩) := by
    intro k
    let px : α → ℝ := fun i ↦ x ⟨k, i⟩
    let py : α → ℝ := fun i ↦ y ⟨k, i⟩
    have hpx : px ∈ agentSimplex α := ⟨fun i ↦ hx_mem.1 k i, hx_mem.2 k⟩
    have hpy : py ∈ agentSimplex α := ⟨fun i ↦ hy_mem.1 k i, hy_mem.2 k⟩
    have h1 := negEntropy_grad_ineq (hT k) hpx (fun i ↦ hx.1 k i) hpy
    have h2 := negEntropy_grad_ineq (hT k) hpy (fun i ↦ hy.1 k i) hpx
    have hadd := add_le_add h1 h2
    have hsq : ∑ i : α, (y ⟨k, i⟩ - x ⟨k, i⟩) ^ 2 =
        ∑ i : α, (x ⟨k, i⟩ - y ⟨k, i⟩) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    have hgrad_sum :
        -(∑ i : α, (T k * (Real.log (x ⟨k, i⟩) + 1)) * (y ⟨k, i⟩ - x ⟨k, i⟩)) -
          (∑ i : α, (T k * (Real.log (y ⟨k, i⟩) + 1)) * (x ⟨k, i⟩ - y ⟨k, i⟩)) =
          ∑ i : α,
            (T k * (Real.log (x ⟨k, i⟩) + 1) - T k * (Real.log (y ⟨k, i⟩) + 1)) *
              (x ⟨k, i⟩ - y ⟨k, i⟩) := by
      simp only [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hTk_bound : T k * ∑ i : α, (x ⟨k, i⟩ - y ⟨k, i⟩) ^ 2 ≤
        ∑ i : α,
          (T k * (Real.log (x ⟨k, i⟩) + 1) - T k * (Real.log (y ⟨k, i⟩) + 1)) *
            (x ⟨k, i⟩ - y ⟨k, i⟩) := by
      dsimp only [px, py] at hadd
      rw [hsq] at hadd
      linarith
    have hτ_le : τ ≤ T k := Finset.inf'_le T (Finset.mem_univ k)
    have hτ_mul : τ * ∑ i : α, (x ⟨k, i⟩ - y ⟨k, i⟩) ^ 2 ≤
        T k * ∑ i : α, (x ⟨k, i⟩ - y ⟨k, i⟩) ^ 2 :=
      mul_le_mul_of_nonneg_right hτ_le (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    exact hτ_mul.trans hTk_bound
  have hsplit : inner ℝ (regPseudoGrad G T x - regPseudoGrad G T y) (x - y) =
      (∑ k : V, ∑ i : α,
        (T k * (Real.log (x ⟨k, i⟩) + 1) - T k * (Real.log (y ⟨k, i⟩) + 1)) *
          (x ⟨k, i⟩ - y ⟨k, i⟩)) +
        inner ℝ (pseudoGrad G x - pseudoGrad G y) (x - y) := by
    rw [inner_sub_jointSpace, inner_sub_jointSpace, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [regPseudoGrad_apply, pseudoGrad_apply]
    ring
  rw [norm_sub_sq_jointSpace, sub_mul, Finset.mul_sum, hsplit]
  have hent_sum := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ hent_k k
  rw [norm_sub_sq_jointSpace] at hgame
  linarith

end HalfEdgeDecomposition

/-! ### 3. Spectral-Radius Convergence and Repaired Random-Graph Theorems -/

section ConvergenceTheorems

/-- **Lemma 1 (`\label{lem::qld-spectral-radius}`, `convergence.tex` lines 36–43)**:
let `G` be a network polymatrix game satisfying Assumption 1 (`IsBimatrixNetworkGame G A B`).
If `∀ k, 0 < T k` and `∀ k, intensityOfIdenticalInterests G * graphSpectralRadius G.graph < T k`,
then `G` admits a unique logit QRE `xStar`, which is Lyapunov stable and globally attractive under
continuous-time Q-Learning Dynamics on `interiorSimplex`. -/
theorem qld_spectralRadius_convergence {V α : Type*} [Fintype V] [Nonempty V]
    [Fintype α] [Nonempty α]
    {G : NetworkPolymatrixGame V (fun _ ↦ α)} {A B : Matrix α α ℝ}
    (hG : IsBimatrixNetworkGame G A B) {T : V → ℝ}
    (hT_pos : ∀ k, 0 < T k)
    (hT_gt : ∀ k, intensityOfIdenticalInterests G * graphSpectralRadius G.graph < T k) :
    ∃! xStar : JointSpace V (fun _ ↦ α), IsQRE G T xStar ∧
      (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → JointSpace V (fun _ ↦ α),
        (∀ t ≥ (0 : ℝ), x t ∈ interiorSimplex V (fun _ ↦ α)) →
        (∀ t ≥ (0 : ℝ), HasDerivAt x (qldField G T (x t)) t) →
        ‖x 0 - xStar‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - xStar‖ < ε) ∧
      (∀ x : ℝ → JointSpace V (fun _ ↦ α),
        (∀ t ≥ (0 : ℝ), x t ∈ interiorSimplex V (fun _ ↦ α)) →
        (∀ t ≥ (0 : ℝ), HasDerivAt x (qldField G T (x t)) t) →
        Tendsto x atTop (𝓝 xStar)) := by
  let μ_mod : ℝ :=
    (Finset.univ.inf' Finset.univ_nonempty T) -
      intensityOfIdenticalInterests G * graphSpectralRadius G.graph
  have hμ_pos : 0 < μ_mod := by
    have hinf : intensityOfIdenticalInterests G * graphSpectralRadius G.graph <
        Finset.univ.inf' Finset.univ_nonempty T :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hT_gt k
    linarith
  have hstrong := isStronglyMonotoneOperatorOn_regPseudoGrad_of_isBimatrixNetworkGame hG hT_pos
  obtain ⟨xStar, hxStar, huniq⟩ := existsUnique_isQRE_of_stronglyMonotone_reg hT_pos hμ_pos hstrong
  refine ⟨xStar, ⟨hxStar,
    qld_lyapunovStable_of_stronglyMonotone_reg hT_pos hμ_pos hstrong hxStar,
    fun x hx_int hx_deriv ↦
      qld_tendsto_isQRE_of_stronglyMonotone_reg hT_pos hμ_pos hstrong hxStar hx_int hx_deriv⟩,
    fun y hy ↦ huniq y hy.1⟩

/-- **Unconditional Lemma 1**: under
`IsBimatrixNetworkGame G A B` with `∀ k, 0 < T k` and
`∀ k, intensityOfIdenticalInterests G * graphSpectralRadius G.graph < T k`,
`G` admits a unique logit QRE `xStar`, `qldTrajectory G T` is Lyapunov stable around `xStar`, and
from every initial condition `x₀ ∈ interiorSimplex V (fun _ ↦ α)` there exists a global
forward-invariant interior QLD trajectory on `[0, ∞)` converging to `xStar`. -/
theorem qld_spectralRadius_global_convergence {V α : Type*} [Fintype V] [Nonempty V]
    [Fintype α] [Nonempty α]
    {G : NetworkPolymatrixGame V (fun _ ↦ α)} {A B : Matrix α α ℝ}
    (hG : IsBimatrixNetworkGame G A B) {T : V → ℝ}
    (hT_pos : ∀ k, 0 < T k)
    (hT_gt : ∀ k, intensityOfIdenticalInterests G * graphSpectralRadius G.graph < T k) :
    ∃! xStar : JointSpace V (fun _ ↦ α), IsQRE G T xStar ∧
      (∀ ε > 0, ∃ δ > 0, ∀ x₀ ∈ interiorSimplex V (fun _ ↦ α),
        ‖x₀ - xStar‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖qldTrajectory G T x₀ t - xStar‖ < ε) ∧
      (∀ x₀ ∈ interiorSimplex V (fun _ ↦ α),
        ∃ x : ℝ → JointSpace V (fun _ ↦ α),
          x 0 = x₀ ∧
          (∀ t ≥ (0 : ℝ), x t ∈ interiorSimplex V (fun _ ↦ α)) ∧
          (∀ t ≥ (0 : ℝ), HasDerivAt x (qldField G T (x t)) t) ∧
          Tendsto x atTop (𝓝 xStar)) := by
  let μ_mod : ℝ :=
    (Finset.univ.inf' Finset.univ_nonempty T) -
      intensityOfIdenticalInterests G * graphSpectralRadius G.graph
  have hμ_pos : 0 < μ_mod := by
    have hinf : intensityOfIdenticalInterests G * graphSpectralRadius G.graph <
        Finset.univ.inf' Finset.univ_nonempty T :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hT_gt k
    linarith
  have hstrong := isStronglyMonotoneOperatorOn_regPseudoGrad_of_isBimatrixNetworkGame hG hT_pos
  obtain ⟨xStar, hxStar, huniq⟩ := existsUnique_isQRE_of_stronglyMonotone_reg hT_pos hμ_pos hstrong
  refine ⟨xStar, ⟨hxStar,
    qldTrajectory_lyapunovStable_of_stronglyMonotone_reg hT_pos hμ_pos hstrong hxStar,
    fun x₀ hx₀ ↦
      qld_exists_tendsto_isQRE_of_stronglyMonotone_reg hT_pos hμ_pos hstrong hxStar hx₀⟩,
    fun y hy ↦ huniq y hy.1⟩

private lemma intensity_mul_spectralRadius_lt_of_bound {V α : Type*} [Fintype V]
    [Fintype α] [DecidableEq α] {G : NetworkPolymatrixGame V (fun _ ↦ α)} {g : SimpleGraph V}
    {A B : Matrix α α ℝ} {R tk : ℝ} (hgraph : G.graph = g)
    (hbim : IsBimatrixNetworkGame G A B) (hρ : graphSpectralRadius g ≤ R)
    (htk : ‖A + Bᵀ‖ * R < tk) :
    intensityOfIdenticalInterests G * graphSpectralRadius G.graph < tk := by
  classical
  have hρ_nn : 0 ≤ graphSpectralRadius G.graph := by
    rw [graphSpectralRadius_eq_adjMatrix_realSpectralRadius,
      ← isSymm_l2_opNorm_eq_realSpectralRadius (G.graph.isSymm_adjMatrix (α := ℝ))]
    exact norm_nonneg _
  have hρ_le : graphSpectralRadius G.graph ≤ R := hgraph.symm ▸ hρ
  exact (mul_le_mul (intensityOfIdenticalInterests_le_of_isBimatrixNetworkGame hbim)
    hρ_le hρ_nn (norm_nonneg _)).trans_lt htk

/-- **Repaired Theorem 1 (`\label{thm::er-convergence}`, `convergence.tex` lines 114–120)**:
for a family of bimatrix network games `gameOf g` on `SimpleGraph (Fin N)` satisfying
`IsBimatrixNetworkGame (gameOf g) A B` with `0 < N`, `p : unitInterval`, and `0 < ε`, if
`∀ k, 0 < T k` and `∀ k, ‖A + Bᵀ‖ * erSpectralRadiusBound N p ε < T k` (restoring the factor
$\delta_I \le \|A + B^\top\|_2$ from Lemma 1; see `Papers/arxiv_2503_10186/README.md`, Entry 1),
then with probability strictly greater than `1 - ε` under `SimpleGraph.binomialRandom (Fin N) p`,
`gameOf g` admits a unique logit QRE `xStar` that is Lyapunov stable and globally attractive
under continuous-time Q-Learning Dynamics. -/
theorem er_qld_convergence {N : ℕ} (hN : 0 < N) {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] (p : unitInterval) {ε : ℝ} (hε : 0 < ε)
    {A B : Matrix α α ℝ}
    (gameOf : SimpleGraph (Fin N) → NetworkPolymatrixGame (Fin N) (fun _ ↦ α))
    (hgame_graph : ∀ g : SimpleGraph (Fin N), (gameOf g).graph = g)
    (hgame_bim : ∀ g : SimpleGraph (Fin N), IsBimatrixNetworkGame (gameOf g) A B)
    {T : Fin N → ℝ} (hT_pos : ∀ k, 0 < T k)
    (hT_gt : ∀ k, ‖A + Bᵀ‖ * erSpectralRadiusBound N p ε < T k) :
    1 - ε < (SimpleGraph.binomialRandom (Fin N) p).real
      {g : SimpleGraph (Fin N) |
        ∃! xStar : JointSpace (Fin N) (fun _ ↦ α), IsQRE (gameOf g) T xStar ∧
          (∀ η > 0, ∃ δ > 0, ∀ x : ℝ → JointSpace (Fin N) (fun _ ↦ α),
            (∀ t ≥ (0 : ℝ), x t ∈ interiorSimplex (Fin N) (fun _ ↦ α)) →
            (∀ t ≥ (0 : ℝ), HasDerivAt x (qldField (gameOf g) T (x t)) t) →
            ‖x 0 - xStar‖ < δ →
            ∀ t ≥ (0 : ℝ), ‖x t - xStar‖ < η) ∧
          (∀ x : ℝ → JointSpace (Fin N) (fun _ ↦ α),
            (∀ t ≥ (0 : ℝ), x t ∈ interiorSimplex (Fin N) (fun _ ↦ α)) →
            (∀ t ≥ (0 : ℝ), HasDerivAt x (qldField (gameOf g) T (x t)) t) →
            Tendsto x atTop (𝓝 xStar))} := by
  have _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  refine (er_spectralRadius_bound hN p hε).trans_le (measureReal_mono fun g hg ↦ ?_)
  dsimp only [Set.mem_ofPred_eq] at hg ⊢
  exact qld_spectralRadius_convergence (hgame_bim g) hT_pos fun k ↦
    intensity_mul_spectralRadius_lt_of_bound (hgame_graph g) (hgame_bim g) hg (hT_gt k)

/-- **Unconditional Repaired Theorem 1**: under
`∀ k, ‖A + Bᵀ‖ * erSpectralRadiusBound N p ε < T k`, with probability strictly greater than
`1 - ε` under `SimpleGraph.binomialRandom (Fin N) p`, `gameOf g` admits a unique logit QRE `xStar`
such that `qldTrajectory (gameOf g) T` is Lyapunov stable around `xStar` and from every
`x₀ ∈ interiorSimplex (Fin N) (fun _ ↦ α)` a global forward-invariant interior QLD trajectory on
`[0, ∞)` exists and converges to `xStar`. -/
theorem er_qld_global_convergence {N : ℕ} (hN : 0 < N) {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] (p : unitInterval) {ε : ℝ} (hε : 0 < ε)
    {A B : Matrix α α ℝ}
    (gameOf : SimpleGraph (Fin N) → NetworkPolymatrixGame (Fin N) (fun _ ↦ α))
    (hgame_graph : ∀ g : SimpleGraph (Fin N), (gameOf g).graph = g)
    (hgame_bim : ∀ g : SimpleGraph (Fin N), IsBimatrixNetworkGame (gameOf g) A B)
    {T : Fin N → ℝ} (hT_pos : ∀ k, 0 < T k)
    (hT_gt : ∀ k, ‖A + Bᵀ‖ * erSpectralRadiusBound N p ε < T k) :
    1 - ε < (SimpleGraph.binomialRandom (Fin N) p).real
      {g : SimpleGraph (Fin N) |
        ∃! xStar : JointSpace (Fin N) (fun _ ↦ α), IsQRE (gameOf g) T xStar ∧
          (∀ η > 0, ∃ δ > 0, ∀ x₀ ∈ interiorSimplex (Fin N) (fun _ ↦ α),
            ‖x₀ - xStar‖ < δ →
            ∀ t ≥ (0 : ℝ), ‖qldTrajectory (gameOf g) T x₀ t - xStar‖ < η) ∧
          (∀ x₀ ∈ interiorSimplex (Fin N) (fun _ ↦ α),
            ∃ x : ℝ → JointSpace (Fin N) (fun _ ↦ α),
              x 0 = x₀ ∧
              (∀ t ≥ (0 : ℝ), x t ∈ interiorSimplex (Fin N) (fun _ ↦ α)) ∧
              (∀ t ≥ (0 : ℝ), HasDerivAt x (qldField (gameOf g) T (x t)) t) ∧
              Tendsto x atTop (𝓝 xStar))} := by
  have _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  refine (er_spectralRadius_bound hN p hε).trans_le (measureReal_mono fun g hg ↦ ?_)
  dsimp only [Set.mem_ofPred_eq] at hg ⊢
  exact qld_spectralRadius_global_convergence (hgame_bim g) hT_pos fun k ↦
    intensity_mul_spectralRadius_lt_of_bound (hgame_graph g) (hgame_bim g) hg (hT_gt k)

/-- **Repaired Theorem 2 (`\label{thm::sbm-convergence}`, `convergence.tex` lines 122–134)**:
for a family of bimatrix network games `gameOf g` on `SimpleGraph (Fin N)` satisfying
`IsBimatrixNetworkGame (gameOf g) A B` under a balanced Stochastic Block Model with `0 < N`,
`0 < C`, community probabilities `pComm : Fin C → unitInterval`, inter-community probability
`q : unitInterval`, and `0 < ε`, if `∀ k, 0 < T k` and
`∀ k, ‖A + Bᵀ‖ * sbmSpectralRadiusBound N C (fun c ↦ (pComm c : ℝ)) q ε < T k` (restoring the
factor $\delta_I \le \|A + B^\top\|_2$ from Lemma 1; see `Papers/arxiv_2503_10186/README.md`,
Entry 1), then
with probability strictly greater than `1 - ε` under `sbmRandomGraph N C community pComm q`,
`gameOf g` admits a unique logit QRE `xStar` that is Lyapunov stable and globally attractive
under continuous-time Q-Learning Dynamics. -/
theorem sbm_qld_convergence {N C : ℕ} (hN : 0 < N) (hC : 0 < C) {α : Type*} [Fintype α]
    [DecidableEq α] [Nonempty α]
    (community : Fin N → Fin C)
    (hbal : ∀ c : Fin C, (Finset.univ.filter fun i : Fin N ↦ community i = c).card = N / C)
    (pComm : Fin C → unitInterval) (q : unitInterval) {ε : ℝ} (hε : 0 < ε)
    {A B : Matrix α α ℝ}
    (gameOf : SimpleGraph (Fin N) → NetworkPolymatrixGame (Fin N) (fun _ ↦ α))
    (hgame_graph : ∀ g : SimpleGraph (Fin N), (gameOf g).graph = g)
    (hgame_bim : ∀ g : SimpleGraph (Fin N), IsBimatrixNetworkGame (gameOf g) A B)
    {T : Fin N → ℝ} (hT_pos : ∀ k, 0 < T k)
    (hT_gt : ∀ k,
      ‖A + Bᵀ‖ * sbmSpectralRadiusBound N C (fun c ↦ (pComm c : ℝ)) q ε < T k) :
    1 - ε < (sbmRandomGraph N C community pComm q).real
      {g : SimpleGraph (Fin N) |
        ∃! xStar : JointSpace (Fin N) (fun _ ↦ α), IsQRE (gameOf g) T xStar ∧
          (∀ η > 0, ∃ δ > 0, ∀ x : ℝ → JointSpace (Fin N) (fun _ ↦ α),
            (∀ t ≥ (0 : ℝ), x t ∈ interiorSimplex (Fin N) (fun _ ↦ α)) →
            (∀ t ≥ (0 : ℝ), HasDerivAt x (qldField (gameOf g) T (x t)) t) →
            ‖x 0 - xStar‖ < δ →
            ∀ t ≥ (0 : ℝ), ‖x t - xStar‖ < η) ∧
          (∀ x : ℝ → JointSpace (Fin N) (fun _ ↦ α),
            (∀ t ≥ (0 : ℝ), x t ∈ interiorSimplex (Fin N) (fun _ ↦ α)) →
            (∀ t ≥ (0 : ℝ), HasDerivAt x (qldField (gameOf g) T (x t)) t) →
            Tendsto x atTop (𝓝 xStar))} := by
  have _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  refine (sbm_spectralRadius_bound hN hC community hbal pComm q hε).trans_le
    (measureReal_mono fun g hg ↦ ?_)
  dsimp only [Set.mem_ofPred_eq] at hg ⊢
  exact qld_spectralRadius_convergence (hgame_bim g) hT_pos fun k ↦
    intensity_mul_spectralRadius_lt_of_bound (hgame_graph g) (hgame_bim g) hg (hT_gt k)

/-- **Unconditional Repaired Theorem 2**: under
`∀ k, ‖A + Bᵀ‖ * sbmSpectralRadiusBound N C (fun c ↦ (pComm c : ℝ)) q ε < T k`, with probability
strictly greater than `1 - ε` under `sbmRandomGraph N C community pComm q`, `gameOf g` admits a
unique logit QRE `xStar` such that `qldTrajectory (gameOf g) T` is Lyapunov stable around `xStar`
and from every `x₀ ∈ interiorSimplex (Fin N) (fun _ ↦ α)` a global forward-invariant interior QLD
trajectory on `[0, ∞)` exists and converges to `xStar`. -/
theorem sbm_qld_global_convergence {N C : ℕ} (hN : 0 < N) (hC : 0 < C) {α : Type*} [Fintype α]
    [DecidableEq α] [Nonempty α]
    (community : Fin N → Fin C)
    (hbal : ∀ c : Fin C, (Finset.univ.filter fun i : Fin N ↦ community i = c).card = N / C)
    (pComm : Fin C → unitInterval) (q : unitInterval) {ε : ℝ} (hε : 0 < ε)
    {A B : Matrix α α ℝ}
    (gameOf : SimpleGraph (Fin N) → NetworkPolymatrixGame (Fin N) (fun _ ↦ α))
    (hgame_graph : ∀ g : SimpleGraph (Fin N), (gameOf g).graph = g)
    (hgame_bim : ∀ g : SimpleGraph (Fin N), IsBimatrixNetworkGame (gameOf g) A B)
    {T : Fin N → ℝ} (hT_pos : ∀ k, 0 < T k)
    (hT_gt : ∀ k,
      ‖A + Bᵀ‖ * sbmSpectralRadiusBound N C (fun c ↦ (pComm c : ℝ)) q ε < T k) :
    1 - ε < (sbmRandomGraph N C community pComm q).real
      {g : SimpleGraph (Fin N) |
        ∃! xStar : JointSpace (Fin N) (fun _ ↦ α), IsQRE (gameOf g) T xStar ∧
          (∀ η > 0, ∃ δ > 0, ∀ x₀ ∈ interiorSimplex (Fin N) (fun _ ↦ α),
            ‖x₀ - xStar‖ < δ →
            ∀ t ≥ (0 : ℝ), ‖qldTrajectory (gameOf g) T x₀ t - xStar‖ < η) ∧
          (∀ x₀ ∈ interiorSimplex (Fin N) (fun _ ↦ α),
            ∃ x : ℝ → JointSpace (Fin N) (fun _ ↦ α),
              x 0 = x₀ ∧
              (∀ t ≥ (0 : ℝ), x t ∈ interiorSimplex (Fin N) (fun _ ↦ α)) ∧
              (∀ t ≥ (0 : ℝ), HasDerivAt x (qldField (gameOf g) T (x t)) t) ∧
              Tendsto x atTop (𝓝 xStar))} := by
  have _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  refine (sbm_spectralRadius_bound hN hC community hbal pComm q hε).trans_le
    (measureReal_mono fun g hg ↦ ?_)
  dsimp only [Set.mem_ofPred_eq] at hg ⊢
  exact qld_spectralRadius_global_convergence (hgame_bim g) hT_pos fun k ↦
    intensity_mul_spectralRadius_lt_of_bound (hgame_graph g) (hgame_bim g) hg (hT_gt k)

end ConvergenceTheorems

end Papers.arxiv_2503_10186
