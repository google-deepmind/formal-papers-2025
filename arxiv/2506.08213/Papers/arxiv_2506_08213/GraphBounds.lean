module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasem Hamoud, Artem Kornosov, "Degree
   Sequence of Albertson and σ-Indices on Trees of Order n ≥ 3", arXiv:2506.08213,
   https://arxiv.org/abs/2506.08213. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Parameterized
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2506_08213.CaterpillarIndices
public import Papers.arxiv_2506_08213.Indices

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Degree-Extremal and Special-Family Bounds for Irregularity Indices

Formalization of **Lemma 2.1**, **Theorem 2.2 (`\cite{Sekar}`)**, and
**Theorem 2.3 (`\cite{GutmanTogan}`)** in Section 2 (`\section{Preliminaries}\label{sec2}`) of
Hamoud and Kornosov (`arXiv:2506.08213v3`):

1. **Lemma 2.1**: Upper bound on $\mathrm{irr}(G)$ in terms of
   minimum degree $\delta$, maximum degree $\Delta$, edge count $\lvert E \rvert$, and canonical
   second Zagreb index `SimpleGraph.secondZagrebIndex`.
2. **Theorem 2.2 (`\cite{Sekar}`)**: Exact $\sigma$-index of complete bipartite graphs
   $\sigma(K_{m,n}) = mn(n - m)^2$.
3. **Theorem 2.3 (`\cite{GutmanTogan}`)**: Exact $\sigma$-index of double stars
   $\sigma(S_{r,k}) = (k - 1)^3 + k^2 + (r - 1)^3 + r^2 - 2kr$.

(Proposition 2.1 is formalized in `Papers.arxiv_2506_08213.SpectralBounds`, Lemmas 2.4–2.5 in
`TreeBounds`, and Theorem 2.6 in `TotalSigmaBounds` and `TotalSigmaExtremal`.)

## Main declarations

- **Lemma 2.1**:
  `Papers.arxiv_2506_08213.albertsonIndex_sq_mul_minDegree_mul_maxDegree_le`,
  `Papers.arxiv_2506_08213.albertsonIndex_le_div_sqrt_mul_sqrt`,
  `Papers.arxiv_2506_08213.albertsonIrregularity_le_div_sqrt_mul_sqrt`,
  `Papers.arxiv_2506_08213.Connected.albertsonIndex_le_div_sqrt_mul_sqrt`,
  `Papers.arxiv_2506_08213.Connected.albertsonIrregularity_le_div_sqrt_mul_sqrt`.
- **Theorem 2.2 (`\cite{Sekar}`) & Theorem 2.3 (`\cite{GutmanTogan}`)**:
  `Papers.arxiv_2506_08213.sigmaIndex_completeBipartiteGraph`,
  `Papers.arxiv_2506_08213.sigmaIndex_completeBipartiteGraph_int`,
  `Papers.arxiv_2506_08213.sigmaIrregularity_completeBipartiteGraph`,
  `Papers.arxiv_2506_08213.sigmaIrregularity_completeBipartiteGraph_type`,
  `Papers.arxiv_2506_08213.sigmaIndex_doubleStar`,
  `Papers.arxiv_2506_08213.sigmaIndex_doubleStar_int`,
  `Papers.arxiv_2506_08213.sigmaIrregularity_doubleStar`.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2506_08213

/-! ### 1. Lemma 2.1: Degree-Extremal Upper Bound on Albertson Irregularity -/

section Lemma21

section

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma minDegree_mul_maxDegree_mul_edgeImbalance_sq_le
    {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    G.minDegree * G.maxDegree * (edgeImbalance G e) ^ 2 ≤
      (G.maxDegree - G.minDegree) ^ 2 * edgeDegreeProd G e := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := mem_edgeFinset.mp he
    have hδu : G.minDegree ≤ G.degree u := G.minDegree_le_degree u
    have hδv : G.minDegree ≤ G.degree v := G.minDegree_le_degree v
    have huΔ : G.degree u ≤ G.maxDegree := G.degree_le_maxDegree u
    have hvΔ : G.degree v ≤ G.maxDegree := G.degree_le_maxDegree v
    have hδΔ : G.minDegree ≤ G.maxDegree := le_trans hδu huΔ
    have h1 : G.minDegree * G.degree v ≤ G.maxDegree * G.degree u := by
      simpa [Nat.mul_comm] using Nat.mul_le_mul hδu hvΔ
    have h2 : G.minDegree * G.degree u ≤ G.maxDegree * G.degree v := by
      simpa [Nat.mul_comm] using Nat.mul_le_mul hδv huΔ
    rw [edgeImbalance_mk, edgeDegreeProd_mk]
    zify [hδΔ, h1, h2]
    have hdiff : ((G.degree u - G.degree v : ℕ) : ℤ) + ((G.degree v - G.degree u : ℕ) : ℤ) =
        |(G.degree u : ℤ) - (G.degree v : ℤ)| := by
      rcases le_total (G.degree u) (G.degree v) with h | h
      · have h0 : G.degree u - G.degree v = 0 := Nat.sub_eq_zero_of_le h
        rw [h0, Nat.cast_zero, zero_add, Nat.cast_sub h, abs_of_nonpos (by omega)]
        ring
      · have h0 : G.degree v - G.degree u = 0 := Nat.sub_eq_zero_of_le h
        rw [h0, Nat.cast_zero, add_zero, Nat.cast_sub h, abs_of_nonneg (by omega)]
    rw [hdiff, sq_abs]
    nlinarith [mul_nonneg (sub_nonneg.mpr ((Nat.cast_le (α := ℤ)).mpr h1))
      (sub_nonneg.mpr ((Nat.cast_le (α := ℤ)).mpr h2))]

/-- **Lemma 2.1 (`\label{lem3}`, polynomial form)**: For every finite simple graph `G`,
$$\mathrm{irr}(G)^2 \cdot \delta(G) \cdot \Delta(G) \le
  (\Delta(G) - \delta(G))^2 \cdot \lvert E(G) \rvert \cdot M_2(G).$$ -/
theorem albertsonIndex_sq_mul_minDegree_mul_maxDegree_le :
    (albertsonIndex G) ^ 2 * (G.minDegree * G.maxDegree) ≤
      (G.maxDegree - G.minDegree) ^ 2 *
        (G.edgeFinset.card * ∑ e ∈ G.edgeFinset, edgeDegreeProd G e) := by
  have hcs : (albertsonIndex G) ^ 2 ≤
      G.edgeFinset.card * ∑ e ∈ G.edgeFinset, (edgeImbalance G e) ^ 2 := by
    rw [albertsonIndex_def]
    simpa using
      (Finset.sum_mul_sq_le_sq_mul_sq (R := ℕ) G.edgeFinset 1 (fun e ↦ edgeImbalance G e))
  have hsum : (G.minDegree * G.maxDegree) *
      (∑ e ∈ G.edgeFinset, (edgeImbalance G e) ^ 2) ≤
      (G.maxDegree - G.minDegree) ^ 2 * ∑ e ∈ G.edgeFinset, edgeDegreeProd G e := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun e he ↦ minDegree_mul_maxDegree_mul_edgeImbalance_sq_le G he
  calc
    (albertsonIndex G) ^ 2 * (G.minDegree * G.maxDegree)
      ≤ (G.edgeFinset.card * ∑ e ∈ G.edgeFinset, (edgeImbalance G e) ^ 2) *
          (G.minDegree * G.maxDegree) := Nat.mul_le_mul_right _ hcs
    _ = G.edgeFinset.card *
          ((G.minDegree * G.maxDegree) * ∑ e ∈ G.edgeFinset, (edgeImbalance G e) ^ 2) := by ring
    _ ≤ G.edgeFinset.card *
          ((G.maxDegree - G.minDegree) ^ 2 * ∑ e ∈ G.edgeFinset, edgeDegreeProd G e) :=
          Nat.mul_le_mul_left _ hsum
    _ = (G.maxDegree - G.minDegree) ^ 2 *
          (G.edgeFinset.card * ∑ e ∈ G.edgeFinset, edgeDegreeProd G e) := by ring

/-- **Lemma 2.1 (`\label{lem3}`, Dimitrov--Abdo / Marjan)**: For any finite simple graph `G`
with positive minimum degree $\delta > 0$,
$$\mathrm{irr}(G) \le \frac{\Delta - \delta}{\sqrt{\Delta \delta}}
  \sqrt{\lvert E(G) \rvert \cdot M_2(G)}.$$ -/
theorem albertsonIndex_le_div_sqrt_mul_sqrt (hδ : 0 < G.minDegree) :
    (albertsonIndex G : ℝ) ≤
      ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) /
        Real.sqrt ((G.maxDegree : ℝ) * (G.minDegree : ℝ)) *
        Real.sqrt ((G.edgeFinset.card : ℝ) * G.secondZagrebIndex) := by
  have hδΔ : G.minDegree ≤ G.maxDegree := G.minDegree_le_maxDegree
  have hΔ : 0 < G.maxDegree := lt_of_lt_of_le hδ hδΔ
  have hprod_pos : (0 : ℝ) < (G.maxDegree : ℝ) * (G.minDegree : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt ((G.maxDegree : ℝ) * (G.minDegree : ℝ)) :=
    Real.sqrt_pos.mpr hprod_pos
  have hM2_nn : 0 ≤ G.secondZagrebIndex := G.secondZagrebIndex_nonneg
  have hpoly : ((albertsonIndex G : ℝ) *
      Real.sqrt ((G.maxDegree : ℝ) * (G.minDegree : ℝ))) ^ 2 ≤
      (((G.maxDegree : ℝ) - (G.minDegree : ℝ)) *
        Real.sqrt ((G.edgeFinset.card : ℝ) * G.secondZagrebIndex)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hprod_pos), Real.sq_sqrt (by positivity),
      ← coe_sum_edgeDegreeProd_eq_secondZagrebIndex]
    have hnat := albertsonIndex_sq_mul_minDegree_mul_maxDegree_le G
    have hreal : ((albertsonIndex G : ℝ) ^ 2 * ((G.minDegree : ℝ) * (G.maxDegree : ℝ))) ≤
        ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2 *
          ((G.edgeFinset.card : ℝ) * ((∑ e ∈ G.edgeFinset, edgeDegreeProd G e : ℕ) : ℝ)) := by
      have hcast : (((albertsonIndex G) ^ 2 * (G.minDegree * G.maxDegree) : ℕ) : ℝ) ≤
          (((G.maxDegree - G.minDegree) ^ 2 *
            (G.edgeFinset.card * ∑ e ∈ G.edgeFinset, edgeDegreeProd G e) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      push_cast [Nat.cast_sub hδΔ] at hcast
      rw [← Nat.cast_sum, ← coe_albertsonIndex_eq] at hcast
      exact hcast
    rw [show (G.minDegree : ℝ) * (G.maxDegree : ℝ) = (G.maxDegree : ℝ) * (G.minDegree : ℝ) by ring]
      at hreal
    exact hreal
  have habs := abs_le_of_sq_le_sq' hpoly (by
    have : (0 : ℝ) ≤ (G.maxDegree : ℝ) - (G.minDegree : ℝ) :=
      sub_nonneg.mpr (Nat.cast_le.mpr hδΔ)
    positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ hsqrt_pos]
  exact habs.2

/-- Canonical `SimpleGraph.albertsonIrregularity` form of **Lemma 2.1**: for any
finite simple graph `G` with positive minimum degree $\delta > 0$,
$$\mathrm{irr}(G) \le \frac{\Delta - \delta}{\sqrt{\Delta \delta}}
  \sqrt{\lvert E(G) \rvert \cdot M_2(G)}.$$ -/
theorem albertsonIrregularity_le_div_sqrt_mul_sqrt (hδ : 0 < G.minDegree) :
    G.albertsonIrregularity ≤
      ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) /
        Real.sqrt ((G.maxDegree : ℝ) * (G.minDegree : ℝ)) *
        Real.sqrt ((G.edgeFinset.card : ℝ) * G.secondZagrebIndex) := by
  rw [← coe_albertsonIndex_eq]
  exact albertsonIndex_le_div_sqrt_mul_sqrt G hδ

end

/-- **Lemma 2.1** for every connected finite simple graph `G` (including the
one-vertex graph, where both sides vanish). -/
theorem Connected.albertsonIndex_le_div_sqrt_mul_sqrt
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    (albertsonIndex G : ℝ) ≤
      ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) /
        Real.sqrt ((G.maxDegree : ℝ) * (G.minDegree : ℝ)) *
        Real.sqrt ((G.edgeFinset.card : ℝ) * G.secondZagrebIndex) := by
  by_cases hnt : Nontrivial V
  · have : Nonempty V := hG.nonempty
    obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    obtain ⟨w, hw⟩ := exists_ne v
    have hdeg : 0 < G.degree v := by
      let p := (hG v w).some
      cases p with
      | nil => exact absurd rfl hw
      | @cons _ u _ hadj _ =>
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr hadj⟩
    have hδ : 0 < G.minDegree := hv ▸ hdeg
    exact Papers.arxiv_2506_08213.albertsonIndex_le_div_sqrt_mul_sqrt G hδ
  · have : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnt
    have hedge : G.edgeFinset = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun e he ↦ ?_
      induction e using Sym2.ind with
      | _ u v => exact G.ne_of_adj (mem_edgeFinset.mp he) (Subsingleton.elim u v)
    have hirr : albertsonIndex G = 0 := by
      rw [albertsonIndex_def, hedge, Finset.sum_empty]
    have hM2 : G.secondZagrebIndex = 0 := by
      rw [← coe_sum_edgeDegreeProd_eq_secondZagrebIndex, hedge, Finset.sum_empty, Nat.cast_zero]
    rw [hirr, hM2, hedge, Finset.card_empty]
    simp

/-- Canonical `SimpleGraph.albertsonIrregularity` form of **Lemma 2.1** for
every connected finite simple graph `G`. -/
theorem Connected.albertsonIrregularity_le_div_sqrt_mul_sqrt
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    G.albertsonIrregularity ≤
      ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) /
        Real.sqrt ((G.maxDegree : ℝ) * (G.minDegree : ℝ)) *
        Real.sqrt ((G.edgeFinset.card : ℝ) * G.secondZagrebIndex) := by
  rw [← coe_albertsonIndex_eq]
  exact Papers.arxiv_2506_08213.Connected.albertsonIndex_le_div_sqrt_mul_sqrt hG

end Lemma21

/-! ### 2. Theorems 2.2 and 2.3: Complete Bipartite Graphs and Double Stars -/

section BipartiteAndDoubleStar

attribute [local instance] Classical.propDecidable

private lemma neighborFinset_completeBipartiteGraph_inl (m n : ℕ) (i : Fin m) :
    (completeBipartiteGraph (Fin m) (Fin n)).neighborFinset (.inl i) =
      Finset.univ.image Sum.inr := by
  ext v
  rcases v with j | j <;> simp

private lemma neighborFinset_completeBipartiteGraph_inr (m n : ℕ) (j : Fin n) :
    (completeBipartiteGraph (Fin m) (Fin n)).neighborFinset (.inr j) =
      Finset.univ.image Sum.inl := by
  ext v
  rcases v with i | i <;> simp

private lemma degree_completeBipartiteGraph_inl (m n : ℕ) (i : Fin m) :
    (completeBipartiteGraph (Fin m) (Fin n)).degree (.inl i) = n := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_completeBipartiteGraph_inl,
    Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]

private lemma degree_completeBipartiteGraph_inr (m n : ℕ) (j : Fin n) :
    (completeBipartiteGraph (Fin m) (Fin n)).degree (.inr j) = m := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_completeBipartiteGraph_inr,
    Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]

/-- **Theorem 2.2 (`\cite{Sekar}`)**: For any complete bipartite graph $K_{m,n}$,
$$\sigma(K_{m,n}) = m n (n - m)^2.$$ -/
theorem sigmaIndex_completeBipartiteGraph (m n : ℕ) :
    sigmaIndex (completeBipartiteGraph (Fin m) (Fin n)) =
      m * n * ((n - m) + (m - n)) ^ 2 := by
  have h2 := two_mul_sigmaIndex (completeBipartiteGraph (Fin m) (Fin n))
  rw [Fintype.sum_sum_type] at h2
  have hleft : ∑ i : Fin m,
      ∑ v ∈ (completeBipartiteGraph (Fin m) (Fin n)).neighborFinset (.inl i),
        edgeSqImbalance (completeBipartiteGraph (Fin m) (Fin n)) s(.inl i, v) =
      m * (n * ((n - m) + (m - n)) ^ 2) := by
    have h1 : ∀ i : Fin m,
        ∑ v ∈ (completeBipartiteGraph (Fin m) (Fin n)).neighborFinset (.inl i),
          edgeSqImbalance (completeBipartiteGraph (Fin m) (Fin n)) s(.inl i, v) =
        n * ((n - m) + (m - n)) ^ 2 := fun i ↦ by
      rw [neighborFinset_completeBipartiteGraph_inl,
        Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
      simp only [edgeSqImbalance_mk, degree_completeBipartiteGraph_inl,
        degree_completeBipartiteGraph_inr, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hright : ∑ j : Fin n,
      ∑ v ∈ (completeBipartiteGraph (Fin m) (Fin n)).neighborFinset (.inr j),
        edgeSqImbalance (completeBipartiteGraph (Fin m) (Fin n)) s(.inr j, v) =
      n * (m * ((n - m) + (m - n)) ^ 2) := by
    have h1 : ∀ j : Fin n,
        ∑ v ∈ (completeBipartiteGraph (Fin m) (Fin n)).neighborFinset (.inr j),
          edgeSqImbalance (completeBipartiteGraph (Fin m) (Fin n)) s(.inr j, v) =
        m * ((n - m) + (m - n)) ^ 2 := fun j ↦ by
      rw [neighborFinset_completeBipartiteGraph_inr,
        Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h)]
      simp only [edgeSqImbalance_mk, degree_completeBipartiteGraph_inl,
        degree_completeBipartiteGraph_inr, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, Nat.add_comm (m - n) (n - m)]
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  simp only [edgeSqImbalance_mk] at hleft hright
  rw [hleft, hright] at h2
  have hring : m * (n * ((n - m) + (m - n)) ^ 2) + n * (m * ((n - m) + (m - n)) ^ 2) =
      2 * (m * n * ((n - m) + (m - n)) ^ 2) := by ring
  omega

/-- Integer-valued form of **Theorem 2.2 (`\cite{Sekar}`)**:
$(\sigma(K_{m,n}) : \mathbb{Z}) = m n (n - m)^2$. -/
theorem sigmaIndex_completeBipartiteGraph_int (m n : ℕ) :
    (sigmaIndex (completeBipartiteGraph (Fin m) (Fin n)) : ℤ) =
      (m : ℤ) * (n : ℤ) * ((n : ℤ) - (m : ℤ)) ^ 2 := by
  rw [sigmaIndex_completeBipartiteGraph]
  push_cast
  rcases le_total m n with h | h
  · have h0 : m - n = 0 := Nat.sub_eq_zero_of_le h
    rw [h0, Nat.cast_zero, add_zero, Nat.cast_sub h]
  · have h0 : n - m = 0 := Nat.sub_eq_zero_of_le h
    rw [h0, Nat.cast_zero, zero_add, Nat.cast_sub h]
    ring

/-- Canonical `SimpleGraph.sigmaIrregularity` form of **Theorem 2.2 (`\cite{Sekar}`)**:
$$\sigma(K_{m,n}) = m n (n - m)^2.$$ -/
theorem sigmaIrregularity_completeBipartiteGraph (m n : ℕ) :
    (completeBipartiteGraph (Fin m) (Fin n)).sigmaIrregularity =
      (m : ℝ) * (n : ℝ) * ((n : ℝ) - (m : ℝ)) ^ 2 := by
  have h := congrArg (Int.cast (R := ℝ)) (sigmaIndex_completeBipartiteGraph_int m n)
  push_cast at h
  exact h

/-- Canonical `SimpleGraph.sigmaIrregularity` form of **Theorem 2.2 (`\cite{Sekar}`)** for
arbitrary finite vertex parts `V` and `W`:
$$\sigma(K_{\lvert V \rvert, \lvert W \rvert}) = \lvert V \rvert \lvert W \rvert
  (\lvert W \rvert - \lvert V \rvert)^2.$$ -/
theorem sigmaIrregularity_completeBipartiteGraph_type {V W : Type*} [Fintype V] [Fintype W] :
    (completeBipartiteGraph V W).sigmaIrregularity =
      (Fintype.card V : ℝ) * (Fintype.card W : ℝ) *
        ((Fintype.card W : ℝ) - (Fintype.card V : ℝ)) ^ 2 := by
  let e : completeBipartiteGraph V W ≃g
      completeBipartiteGraph (Fin (Fintype.card V)) (Fin (Fintype.card W)) :=
    { toEquiv := Equiv.sumCongr (Fintype.equivFin V) (Fintype.equivFin W)
      map_rel_iff' := by
        intro a b
        rcases a with a | a <;> rcases b with b | b <;> simp }
  rw [SimpleGraph.Iso.sigmaIrregularity_eq e, sigmaIrregularity_completeBipartiteGraph]

/-- **Theorem 2.3 (`\cite{GutmanTogan}`)**: For any double star graph $S_{r,k}$ whose two
adjacent central vertices have degrees $d_u = k \ge 1$ and $d_v = r \ge 1$
(`doubleStar (k - 1) (r - 1)`),
$$\sigma(S_{r,k}) = (k - 1)^3 + k^2 + (r - 1)^3 + r^2 - 2kr.$$ -/
theorem sigmaIndex_doubleStar_int {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    (sigmaIndex (doubleStar (k - 1) (r - 1)) : ℤ) =
      ((k : ℤ) - 1) ^ 3 + (k : ℤ) ^ 2 + ((r : ℤ) - 1) ^ 3 + (r : ℤ) ^ 2 -
        2 * (k : ℤ) * (r : ℤ) := by
  have hiso : sigmaIndex (doubleStar (k - 1) (r - 1)) =
      sigmaIndex (caterpillarGraph ![k - 1, r - 1]) :=
    (Iso.sigmaIndex_eq (caterpillarGraphTwoIsoDoubleStar ![k - 1, r - 1])).symm
  have hd0 : (caterpillarGraph ![k - 1, r - 1]).degree (Sum.inl 0) = k := by
    have h := degree_caterpillarGraph_inl_of_endpoint (p := ![k - 1, r - 1]) (by decide)
      (Or.inl (rfl : (0 : Fin 2).val = 0))
    simp only [Matrix.cons_val_zero] at h
    omega
  have hd1 : (caterpillarGraph ![k - 1, r - 1]).degree (Sum.inl 1) = r := by
    have h := degree_caterpillarGraph_inl_of_endpoint (p := ![k - 1, r - 1]) (by decide)
      (Or.inr (rfl : (1 : Fin 2).val + 1 = 2))
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
    omega
  have hd1' : (caterpillarGraph ![k - 1, r - 1]).degree (Sum.inl ⟨1, by decide⟩) = r := hd1
  rw [hiso, sigmaIndex_caterpillarGraph (by decide : 2 ≤ 2), Fin.sum_univ_two, Fin.sum_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fin.isValue, Fin.val_zero, Fin.zero_eta]
  rw [hd0, hd1, hd1']
  push_cast [Nat.cast_sub hk, Nat.cast_sub hr]
  rcases le_total k r with hkr | hrk
  · have h0 : k - r = 0 := Nat.sub_eq_zero_of_le hkr
    rw [h0, Nat.cast_zero, zero_add, Nat.cast_sub hkr]
    ring
  · have h0 : r - k = 0 := Nat.sub_eq_zero_of_le hrk
    rw [h0, Nat.cast_zero, add_zero, Nat.cast_sub hrk]
    ring

/-- Natural-number form of **Theorem 2.3 (`\cite{GutmanTogan}`)** for $k \ge 1, r \ge 1$:
$$\sigma(S_{r,k}) = (k - 1)^3 + (r - 1)^3 + \lvert k - r \rvert^2.$$ -/
theorem sigmaIndex_doubleStar {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    sigmaIndex (doubleStar (k - 1) (r - 1)) =
      (k - 1) ^ 3 + (r - 1) ^ 3 + ((k - r) + (r - k)) ^ 2 := by
  have hint := sigmaIndex_doubleStar_int hk hr
  zify [Nat.cast_sub hk, Nat.cast_sub hr]
  rw [hint]
  rcases le_total k r with hkr | hrk
  · have h0 : k - r = 0 := Nat.sub_eq_zero_of_le hkr
    rw [h0, Nat.cast_zero, zero_add, Nat.cast_sub hkr]
    ring
  · have h0 : r - k = 0 := Nat.sub_eq_zero_of_le hrk
    rw [h0, Nat.cast_zero, add_zero, Nat.cast_sub hrk]
    ring

/-- Canonical `SimpleGraph.sigmaIrregularity` form of **Theorem 2.3 (`\cite{GutmanTogan}`)** for
any double star graph $S_{r,k}$ (`doubleStar (k - 1) (r - 1)`, $k, r \ge 1$):
$$\sigma(S_{r,k}) = (k - 1)^3 + k^2 + (r - 1)^3 + r^2 - 2kr.$$ -/
theorem sigmaIrregularity_doubleStar {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    (doubleStar (k - 1) (r - 1)).sigmaIrregularity =
      ((k : ℝ) - 1) ^ 3 + (k : ℝ) ^ 2 + ((r : ℝ) - 1) ^ 3 + (r : ℝ) ^ 2 -
        2 * (k : ℝ) * (r : ℝ) := by
  have h := congrArg (Int.cast (R := ℝ)) (sigmaIndex_doubleStar_int hk hr)
  push_cast at h
  exact h

end BipartiteAndDoubleStar

end Papers.arxiv_2506_08213
