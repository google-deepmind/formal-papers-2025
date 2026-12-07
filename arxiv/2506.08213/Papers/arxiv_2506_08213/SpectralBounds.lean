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

public import PaperLib.Combinatorics.ExtremalGraphTheory.ExtremalSplitGraph
public import Papers.arxiv_2506_08213.Indices

import PaperLib.Combinatorics.SimpleGraph.MultiStar
import PaperLib.Combinatorics.SpectralGraph.SpectralOperations
import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
import Papers.arxiv_2506_08213.ThresholdCompression
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spectral Trace and Sharp Collatz--Sinogowitz Irregularity Bounds

Formalization of **Proposition 2.1** (repaired) in Section 2 of Hamoud and
Kornosov (`arXiv:2506.08213v3`):

1. Spectral trace identity $\sum_{i=0}^{n-1} \lambda_i(G)^2 = 2\lvert E(G) \rvert$
   (`sum_sq_adjEigenvalues_eq_two_mul_card_edgeFinset`) and Wilf's leading-eigenvalue bound
   $n \lambda_1(G)^2 \le 2\lvert E(G) \rvert (n - 1)$ (`card_mul_adjEigenvalues_zero_sq_le`).
2. Bell's (1992) sharp upper bound on the Collatz--Sinogowitz spectral irregularity
   $\lambda_1(G) - \bar{d}(G)$ (`collatzSinogowitzIrregularity_le_bell`), attainment by the
   extremal split graph $K_{\lfloor n/2 \rfloor + 1} \sqcup \overline{K_{\lceil n/2 \rceil - 1}}$
   (`collatzSinogowitzIrregularity_extremalSplitGraph`), and the uniform corollary
   $\lambda_1(G) - \bar{d}(G) \le (n - 1)/4$ (`collatzSinogowitzIrregularity_le_quarter_sub`).

## Formalization notes

Proposition 2.1 writes $\mathrm{irr}(G) = \lambda(G) - \bar{d}(G)$, conflating
`albertsonIndex` with `collatzSinogowitzIrregularity`. See `Papers/arxiv_2506_08213/Errata.lean`
and `Papers/arxiv_2506_08213/README.md` (`## Refuted Key Results` and `## Formalization Notes`).
-/

public section

open Finset SimpleGraph
open scoped Matrix

namespace Papers.arxiv_2506_08213

/-! ### 1. Spectral Trace and Wilf's Eigenvalue Bound -/

section SpectralIrregularity

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The sum of squares of the real adjacency eigenvalues of a finite simple graph equals twice
its edge count: $\sum_{i=0}^{n-1} \lambda_i(G)^2 = 2\lvert E(G) \rvert$. -/
theorem sum_sq_adjEigenvalues_eq_two_mul_card_edgeFinset :
    ∑ i : Fin (Fintype.card V), (G.adjEigenvalues i) ^ 2 = 2 * (G.edgeFinset.card : ℝ) := by
  have hH : (G.adjMatrix ℝ).IsHermitian := G.isHermitian_adjMatrix_real
  rw [adjEigenvalues_def]
  have hsum : ∑ i : Fin (Fintype.card V), (hH.eigenvalues₀ i) ^ 2 =
      ∑ v : V, (hH.eigenvalues v) ^ 2 :=
    (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _ fun _ ↦ rfl).symm
  rw [hsum]
  let U : Matrix V V ℝ := (hH.eigenvectorUnitary : Matrix V V ℝ)
  have hstar_U : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hA : G.adjMatrix ℝ = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc] using hH.spectral_theorem
  have hAA : G.adjMatrix ℝ * G.adjMatrix ℝ =
      (U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star U) *
        (U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star U) :=
    congrArg₂ (· * ·) hA hA
  have htr_diag : Matrix.trace (G.adjMatrix ℝ * G.adjMatrix ℝ) =
      ∑ v : V, (hH.eigenvalues v) ^ 2 := by
    rw [hAA]
    calc
      Matrix.trace ((U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star U) *
          (U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star U))
        = Matrix.trace (U * (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * (star U * U) *
            Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)) * star U) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace (U * (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
            Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)) * star U) := by
            rw [hstar_U, Matrix.mul_one]
      _ = Matrix.trace (star U * U * (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
            Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues))) := by
            rw [Matrix.trace_mul_cycle]
      _ = Matrix.trace (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
            Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)) := by
            rw [hstar_U, Matrix.one_mul]
      _ = ∑ v : V, (hH.eigenvalues v) ^ 2 := by
            simp [Matrix.trace, Matrix.diagonal, Matrix.mul_apply, sq]
  have htr_adj : Matrix.trace (G.adjMatrix ℝ * G.adjMatrix ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, adjMatrix_apply]
    have hrow : ∀ u : V, (∑ v : V, (if G.Adj u v then (1 : ℝ) else 0) *
        (if G.Adj v u then (1 : ℝ) else 0)) = (G.degree u : ℝ) := fun u ↦ by
      have hterm : ∀ v : V, (if G.Adj u v then (1 : ℝ) else 0) *
          (if G.Adj v u then (1 : ℝ) else 0) = if G.Adj u v then 1 else 0 := fun v ↦ by
        by_cases huv : G.Adj u v
        · simp [huv, huv.symm]
        · simp [huv]
      have hfilt : Finset.univ.filter (fun v : V ↦ G.Adj u v) = G.neighborFinset u := by
        ext v; simp [mem_neighborFinset]
      simp_rw [hterm]
      rw [Finset.sum_boole, hfilt, card_neighborFinset_eq_degree]
    simp_rw [hrow]
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [← htr_diag, htr_adj]

/-- **Wilf's spectral radius bound**: for any nonempty finite simple graph `G` on $n$ vertices,
$$n \cdot \lambda_1(G)^2 \le 2 \lvert E(G) \rvert (n - 1).$$ -/
theorem card_mul_adjEigenvalues_zero_sq_le (hn : 1 ≤ Fintype.card V) :
    (Fintype.card V : ℝ) * (G.adjEigenvalues ⟨0, by omega⟩) ^ 2 ≤
      2 * (G.edgeFinset.card : ℝ) * ((Fintype.card V : ℝ) - 1) := by
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 1 := ⟨Fintype.card V - 1, by omega⟩
  have hcard_cast : (Fintype.card V : ℝ) = (m : ℝ) + 1 := by exact_mod_cast hm
  have hsum0 : ∑ i : Fin (Fintype.card V), G.adjEigenvalues i = 0 := G.sum_adjEigenvalues_eq_zero
  have hsum2 : ∑ i : Fin (Fintype.card V), (G.adjEigenvalues i) ^ 2 =
      2 * (G.edgeFinset.card : ℝ) :=
    sum_sq_adjEigenvalues_eq_two_mul_card_edgeFinset G
  have hsum0' : ∑ i : Fin (m + 1), G.adjEigenvalues (finCongr hm.symm i) = 0 := by
    rw [← hsum0]
    exact Fintype.sum_equiv (finCongr hm.symm) _ _ fun _ ↦ rfl
  have hsum2' : ∑ i : Fin (m + 1), (G.adjEigenvalues (finCongr hm.symm i)) ^ 2 =
      2 * (G.edgeFinset.card : ℝ) := by
    rw [← hsum2]
    exact Fintype.sum_equiv (finCongr hm.symm) _ _ fun _ ↦ rfl
  rw [Fin.sum_univ_succ] at hsum0' hsum2'
  have htail_sum : ∑ i : Fin m, G.adjEigenvalues (finCongr hm.symm i.succ) =
      -G.adjEigenvalues (finCongr hm.symm 0) := by linarith
  have hcs : (-G.adjEigenvalues (finCongr hm.symm 0)) ^ 2 ≤
      (m : ℝ) * ∑ i : Fin m, (G.adjEigenvalues (finCongr hm.symm i.succ)) ^ 2 := by
    rw [← htail_sum]
    simpa using (Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) Finset.univ 1
      (fun i : Fin m ↦ G.adjEigenvalues (finCongr hm.symm i.succ)))
  have h0_eq : (⟨0, by omega⟩ : Fin (Fintype.card V)) = finCongr hm.symm 0 := by
    ext; rfl
  rw [h0_eq, hcard_cast]
  nlinarith [sq_nonneg (G.adjEigenvalues (finCongr hm.symm 0))]

end SpectralIrregularity

/-! ### 2. Bell's Sharp Collatz--Sinogowitz Upper Bound and Extremal Split Graph -/

section SpectralIrregularityBell

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_t : 0 ≤ ∑ i ∈ t, f i := Finset.sum_nonneg hft
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    nlinarith [ih hft, mul_nonneg hfa hsum_t]

private lemma bell_threshold_middle_step {n p : ℕ} (hnp : n = 2 * p) (hp2 : 2 ≤ p)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {k : ℕ} (hk_le : k ≤ n)
    (hA_clique : ∀ i j : Fin n, i.val < k → j.val < k → i ≠ j → H.Adj i j)
    (hB_indep : ∀ i j : Fin n, k ≤ i.val → k ≤ j.val → ¬ H.Adj i j)
    (hBA_adj : ∀ w : Fin n, k ≤ w.val → ∀ i : Fin n, H.Adj w i → i.val < k)
    (hsum_deg : (∑ v : Fin n, H.degree v) =
      k * (k - 1) + 2 * ∑ w ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j.val), H.degree w)
    {s : ℕ} (hs1 : 1 ≤ s) (hsp : s < p)
    (hm_eq : ∑ v : Fin n, H.degree v = p * (p - 1) + 2 * s) :
    (p : ℝ) * H.adjSpectralRadius ≤ (p : ℝ) * ((p : ℝ) - 1) + (s : ℝ) := by
  classical
  set B : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ k ≤ j.val)
  set A : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.val < k)
  set c : ℕ := ∑ w ∈ B, H.degree w
  have hc_rel : k * (k - 1) + 2 * c = p * (p - 1) + 2 * s := by
    rw [← hsum_deg, hm_eq]
  have hk_le_p : k ≤ p := by
    by_contra hgt
    have hpk : p + 1 ≤ k := by omega
    have hmul : (p + 1) * p ≤ k * (k - 1) := Nat.mul_le_mul hpk (by omega)
    have hlin : p * (p + 1) ≤ p * (p - 1) + 2 * s := by
      calc p * (p + 1) = (p + 1) * p := Nat.mul_comm _ _
        _ ≤ k * (k - 1) := hmul
        _ ≤ k * (k - 1) + 2 * c := Nat.le_add_right _ _
        _ = p * (p - 1) + 2 * s := hc_rel
    have hdiff : p * (p + 1) = p * (p - 1) + 2 * p := by
      zify [(by omega : 1 ≤ p)]; ring
    omega
  set ρ : ℝ := H.adjSpectralRadius
  by_cases hρ_le : ρ ≤ (p : ℝ) - 1
  · have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hρ_gt : (p : ℝ) - 1 < ρ := lt_of_not_ge hρ_le
  have hρ_pos : 0 < ρ := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    linarith
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨x, hx_nn, hx1, heig⟩ := H.exists_unit_nonneg_eigenvector_adjSpectralRadius
  change H.adjMatrix ℝ *ᵥ x = ρ • x at heig
  set S_A : ℝ := ∑ i ∈ A, x i
  set X_A : ℝ := ∑ i ∈ A, x i ^ 2
  set X_B : ℝ := ∑ j ∈ B, x j ^ 2
  have hBeq : B = Finset.univ.filter (fun j : Fin n ↦ ¬ j.val < k) := by
    ext j; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hA_card : A.card = k := by
    refine Finset.card_bij (fun i _ ↦ i.val)
      (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun a ha ↦ ⟨⟨a, lt_of_lt_of_le (Finset.mem_range.mp ha) hk_le⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩) |>.trans
      (Finset.card_range k)
  have hXA_XB : X_A + X_B = 1 := by
    dsimp only [X_A, X_B]
    rw [hBeq, Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun i : Fin n ↦ i.val < k) (fun i ↦ x i ^ 2)]
    simpa [dotProduct, sq] using hx1
  have hXA_nn : 0 ≤ X_A := Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)
  have hXB_nn : 0 ≤ X_B := Finset.sum_nonneg fun j _ ↦ sq_nonneg (x j)
  have hSA_nn : 0 ≤ S_A := Finset.sum_nonneg fun i _ ↦ hx_nn i
  have hrow_ite : ∀ u : Fin n, (∑ v : Fin n, if H.Adj u v then x v else 0) = ρ * x u := by
    intro u
    rw [← Finset.sum_filter,
      show Finset.univ.filter (fun v : Fin n ↦ H.Adj u v) = H.neighborFinset u by
        ext v; simp [mem_neighborFinset]]
    simpa [adjMatrix_mulVec_apply] using congrFun heig u
  have hpart_fn : ∀ f : Fin n → ℝ, (∑ v : Fin n, f v) = (∑ v ∈ A, f v) + (∑ v ∈ B, f v) := by
    intro f
    rw [hBeq]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : Fin n ↦ v.val < k) f).symm
  have hrowA : ∀ i ∈ A, (ρ + 1) * x i = S_A + ∑ j ∈ B, if H.Adj i j then x j else 0 := by
    intro i hi
    have hik : i.val < k := (Finset.mem_filter.mp hi).2
    have hri := hrow_ite i
    rw [hpart_fn] at hri
    have hAA : ∑ v ∈ A, (if H.Adj i v then x v else 0) = S_A - x i := by
      have hcongr : ∑ v ∈ A, (if H.Adj i v then x v else 0) =
          ∑ v ∈ A, (if v = i then (0 : ℝ) else x v) := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hvk : v.val < k := (Finset.mem_filter.mp hv).2
        by_cases hvi : v = i
        · simp [hvi]
        · have hadj : H.Adj i v := hA_clique i v hik hvk (Ne.symm hvi)
          simp [hvi, hadj]
      rw [hcongr, ← Finset.add_sum_erase A (fun v ↦ if v = i then (0 : ℝ) else x v) hi]
      have hSA : S_A = x i + ∑ v ∈ A.erase i, x v := (Finset.add_sum_erase A x hi).symm
      have hrest : ∑ v ∈ A.erase i, (if v = i then (0 : ℝ) else x v) = ∑ v ∈ A.erase i, x v :=
        Finset.sum_congr rfl fun v hv ↦ by simp [Finset.ne_of_mem_erase hv]
      simp only [↓reduceIte, zero_add, hrest, hSA]
      ring
    rw [hAA] at hri
    linarith
  have hrowB : ∀ j ∈ B, ρ * x j = ∑ i ∈ A, if H.Adj i j then x i else 0 := by
    intro j hj
    have hjk : k ≤ j.val := (Finset.mem_filter.mp hj).2
    have hrj := hrow_ite j
    rw [hpart_fn] at hrj
    have hBB : ∑ v ∈ B, (if H.Adj j v then x v else 0) = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hvk : k ≤ v.val := (Finset.mem_filter.mp hv).2
      simp [hB_indep j v hjk hvk]
    have hBA_comm : ∑ i ∈ A, (if H.Adj j i then x i else 0) =
        ∑ i ∈ A, if H.Adj i j then x i else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [H.adj_comm]
    rw [hBB, add_zero, hBA_comm] at hrj
    exact hrj.symm
  set E_val : ℝ := ∑ i ∈ A, ∑ j ∈ B, if H.Adj i j then x i * x j else 0
  have hEval_B : ρ * X_B = E_val := by
    have h1 : ρ * X_B = ∑ j ∈ B, x j * (ρ * x j) := by
      dsimp only [X_B]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1]
    have h2 : ∑ j ∈ B, x j * (ρ * x j) =
        ∑ j ∈ B, ∑ i ∈ A, if H.Adj i j then x i * x j else 0 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hrowB j hj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> ring
    rw [h2, Finset.sum_comm]
  have hEval_A : (ρ + 1) * X_A = S_A ^ 2 + ρ * X_B := by
    have h1 : (ρ + 1) * X_A = ∑ i ∈ A, x i * ((ρ + 1) * x i) := by
      dsimp only [X_A]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1, hEval_B]
    have h2 : ∑ i ∈ A, x i * ((ρ + 1) * x i) =
        ∑ i ∈ A, (x i * S_A + ∑ j ∈ B, if H.Adj i j then x i * x j else 0) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hrowA i hi, mul_add]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    rw [h2, Finset.sum_add_distrib, ← Finset.sum_mul]
    congr 1
    ring
  have hXA_pos : 0 < X_A := by
    refine lt_of_le_of_ne hXA_nn (fun h0 ↦ ?_)
    have hX0 : X_A = 0 := h0.symm
    have hSA_sq : S_A ^ 2 ≤ (A.card : ℝ) * X_A :=
      sq_sum_le_card_mul_sum_sq (s := A) (f := x)
    rw [hX0, mul_zero] at hSA_sq
    have hSA0 : S_A = 0 := sq_eq_zero_iff.mp (le_antisymm hSA_sq (sq_nonneg _))
    have hXB1 : X_B = 1 := by linarith [hXA_XB, hX0]
    rw [hX0, hSA0, hXB1] at hEval_A
    linarith
  have hSA_pos : 0 < S_A := by
    refine lt_of_le_of_ne hSA_nn (fun h0 ↦ ?_)
    have hxA0 : ∀ i ∈ A, x i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hx_nn i).mp h0.symm
    have hXA0 : X_A = 0 := Finset.sum_eq_zero fun i hi ↦ by simp [hxA0 i hi]
    linarith
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by
    have hA0 : A = ∅ := by ext i; simp [A, hk0]
    have hX0 : X_A = 0 := by dsimp only [X_A]; rw [hA0, Finset.sum_empty]
    linarith
  have hB_nbr : ∀ j ∈ B, H.neighborFinset j = A.filter (fun i ↦ H.Adj i j) := by
    intro j hj
    have hj_ge : k ≤ j.val := (Finset.mem_filter.mp hj).2
    ext i
    simp only [mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and, A]
    exact ⟨fun hji ↦ ⟨hBA_adj j hj_ge i hji, hji.symm⟩, fun ⟨_, hij⟩ ↦ hij.symm⟩
  rcases lt_or_eq_of_le hk_le_p with hk_lt | hk_eq
  · have hSA_cs : S_A ^ 2 ≤ (k : ℝ) * X_A := by
      simpa [hA_card] using sq_sum_le_card_mul_sum_sq (s := A) (f := x)
    have hXB_pos : 0 < X_B := by
      refine lt_of_le_of_ne hXB_nn (fun h0 ↦ ?_)
      have hX0 : X_B = 0 := h0.symm
      rw [hX0, mul_zero, add_zero] at hEval_A
      have hle_k : (ρ + 1) * X_A ≤ (k : ℝ) * X_A := hEval_A ▸ hSA_cs
      have hρ_k : ρ + 1 ≤ (k : ℝ) := le_of_mul_le_mul_right hle_k hXA_pos
      have hkp : (k : ℝ) ≤ (p : ℝ) - 1 := by
        have : (k : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ p)
        linarith
      linarith
    set E_AB : Finset (Fin n × Fin n) := (A ×ˢ B).filter (fun e ↦ H.Adj e.1 e.2)
    have hE_card : E_AB.card = c := by
      rw [Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← Finset.card_filter, ← hB_nbr j hj, card_neighborFinset_eq_degree]
    have hE_sum : ∑ e ∈ E_AB, x e.1 * x e.2 = E_val := by
      dsimp only [E_AB, E_val]
      rw [Finset.sum_filter, Finset.sum_product]
    have hE_sq : ∑ e ∈ E_AB, (x e.1 * x e.2) ^ 2 ≤ X_A * X_B := by
      calc ∑ e ∈ E_AB, (x e.1 * x e.2) ^ 2
          ≤ ∑ e ∈ A ×ˢ B, (x e.1 * x e.2) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ sq_nonneg _
        _ = ∑ i ∈ A, ∑ j ∈ B, x i ^ 2 * x j ^ 2 := by
            rw [Finset.sum_product]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        _ = X_A * X_B := by
            dsimp only [X_A, X_B]
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hcs_E : E_val ^ 2 ≤ (c : ℝ) * (X_A * X_B) := by
      have h1 := sq_sum_le_card_mul_sum_sq (s := E_AB) (f := fun e ↦ x e.1 * x e.2)
      rw [hE_sum, hE_card] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hE_sq (Nat.cast_nonneg _))
    have hρXB_sq : ρ ^ 2 * X_B ≤ (c : ℝ) * X_A := by
      have h1 : ρ ^ 2 * X_B * X_B ≤ (c : ℝ) * X_A * X_B := by
        calc ρ ^ 2 * X_B * X_B = (ρ * X_B) ^ 2 := by ring
          _ = E_val ^ 2 := by rw [hEval_B]
          _ ≤ (c : ℝ) * (X_A * X_B) := hcs_E
          _ = (c : ℝ) * X_A * X_B := by ring
      exact le_of_mul_le_mul_right h1 hXB_pos
    have hquad_ρ : ρ * (ρ + 1 - (k : ℝ)) ≤ (c : ℝ) := by
      have h1 : (ρ + 1 - (k : ℝ)) * X_A ≤ ρ * X_B := by linarith [hEval_A, hSA_cs]
      have h2 : ρ * (ρ + 1 - (k : ℝ)) * X_A ≤ (c : ℝ) * X_A := by
        calc ρ * (ρ + 1 - (k : ℝ)) * X_A = ρ * ((ρ + 1 - (k : ℝ)) * X_A) := by ring
          _ ≤ ρ * (ρ * X_B) := mul_le_mul_of_nonneg_left h1 hρ_pos.le
          _ = ρ ^ 2 * X_B := by ring
          _ ≤ (c : ℝ) * X_A := hρXB_sq
      exact le_of_mul_le_mul_right h2 hXA_pos
    by_contra hbad
    have hlt_bad : (p : ℝ) * ((p : ℝ) - 1) + (s : ℝ) < (p : ℝ) * ρ := lt_of_not_ge hbad
    set M : ℝ := (p : ℝ) - 1 + (s : ℝ) / (p : ℝ)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have hMp : (p : ℝ) * M = (p : ℝ) * ((p : ℝ) - 1) + (s : ℝ) := by
      dsimp only [M]; field_simp
    have hM_lt : M < ρ := lt_of_mul_lt_mul_left (by linarith) hp_pos.le
    have hk_le_M : (k : ℝ) - 1 ≤ M := by
      have h1 : (k : ℝ) - 1 ≤ (p : ℝ) - 1 := by
        have : (k : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : k ≤ p)
        linarith
      have h2 : (0 : ℝ) ≤ (s : ℝ) / (p : ℝ) := by positivity
      dsimp only [M]; linarith
    have hM_nonneg : 0 ≤ M := by
      have h1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by exact_mod_cast (by omega : 0 ≤ k - 1)
      linarith
    have hM_lt_ρ : M * (M + 1 - (k : ℝ)) < ρ * (ρ + 1 - (k : ℝ)) := by
      have hdiff_pos : 0 < (ρ - M) * (ρ + M + 1 - (k : ℝ)) :=
        mul_pos (sub_pos.mpr hM_lt) (by linarith)
      linarith
    set d : ℕ := p - 1 - k
    have hc2_int : 2 * (c : ℤ) = 2 * (s : ℤ) + 2 * (k : ℤ) * ((d : ℤ) + 1) +
        (d : ℤ) * ((d : ℤ) + 1) := by
      have hpd : (p : ℤ) = (k : ℤ) + (d : ℤ) + 1 := by exact_mod_cast (by omega : p = k + d + 1)
      have hcr : (k : ℤ) * ((k : ℤ) - 1) + 2 * (c : ℤ) =
          (p : ℤ) * ((p : ℤ) - 1) + 2 * (s : ℤ) := by
        zify [hk1, (by omega : 1 ≤ p)] at hc_rel
        exact hc_rel
      rw [hpd] at hcr
      linarith
    have hc_eq : (c : ℝ) = (s : ℝ) + (k : ℝ) * ((d : ℝ) + 1) +
        (d : ℝ) * ((d : ℝ) + 1) / 2 := by
      have hc2 : 2 * (c : ℝ) = 2 * (s : ℝ) + 2 * (k : ℝ) * ((d : ℝ) + 1) +
          (d : ℝ) * ((d : ℝ) + 1) := by exact_mod_cast hc2_int
      linarith
    have hpk : (k : ℝ) = (p : ℝ) - (d : ℝ) - 1 := by
      have : (p : ℝ) = (k : ℝ) + (d : ℝ) + 1 := by exact_mod_cast (by omega : p = k + d + 1)
      linarith
    have hid : 2 * (p : ℝ) ^ 2 * (M * (M + 1 - (k : ℝ)) - (c : ℝ)) =
        (p : ℝ) ^ 2 * (d : ℝ) * ((d : ℝ) + 1) + 2 * (p : ℝ) * (d : ℝ) * (s : ℝ) +
          2 * (s : ℝ) ^ 2 := by
      rw [hc_eq, hpk]
      dsimp only [M]
      field_simp
      ring
    have hid_nn : 0 ≤ 2 * (p : ℝ) ^ 2 * (M * (M + 1 - (k : ℝ)) - (c : ℝ)) := by
      rw [hid]; positivity
    have hc_le_M : (c : ℝ) ≤ M * (M + 1 - (k : ℝ)) :=
      sub_nonneg.mp (nonneg_of_mul_nonneg_right hid_nn (by positivity))
    linarith
  · set δ : ℝ := ρ + 1 - (p : ℝ)
    have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
    have hρ_eq : ρ = (p : ℝ) - 1 + δ := by dsimp only [δ]; ring
    have hcs_eq : c = s := by rw [hk_eq] at hc_rel; omega
    have hA_card_p : A.card = p := hA_card.trans hk_eq
    have hA_lb : ∀ i ∈ A, S_A ≤ ((p : ℝ) + δ) * x i := by
      intro i hi
      have hr := hrowA i hi
      have hB_nn : 0 ≤ ∑ j ∈ B, if H.Adj i j then x j else 0 :=
        Finset.sum_nonneg fun j _ ↦ by split_ifs <;> [exact hx_nn j; exact le_rfl]
      rw [show ρ + 1 = (p : ℝ) + δ by dsimp only [δ]; ring] at hr
      linarith
    have hB_ub : ∀ j ∈ B, ((p : ℝ) + δ) * (ρ * x j) ≤ (δ + (H.degree j : ℝ)) * S_A := by
      intro j hj
      have hr := hrowB j hj
      have hsplitA : S_A = (∑ i ∈ A, if H.Adj i j then x i else 0) +
          ∑ i ∈ A, if ¬ H.Adj i j then x i else 0 := by
        dsimp only [S_A]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> simp
      have hcpl_sum : ∑ i ∈ A, (if ¬ H.Adj i j then ((p : ℝ) + δ) * x i else 0) ≥
          ((p : ℝ) - (H.degree j : ℝ)) * S_A := by
        have h1 : ∑ i ∈ A, (if ¬ H.Adj i j then S_A else 0) ≤
            ∑ i ∈ A, (if ¬ H.Adj i j then ((p : ℝ) + δ) * x i else 0) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          by_cases hij : H.Adj i j
          · simp [hij]
          · simp [hij, hA_lb i hi]
        have hcard_adj : (A.filter (fun i ↦ H.Adj i j)).card = H.degree j := by
          rw [← hB_nbr j hj, card_neighborFinset_eq_degree]
        have hdeg_le_p : H.degree j ≤ p := by
          have hsub := Finset.card_le_card (Finset.filter_subset (fun i ↦ H.Adj i j) A)
          rw [hcard_adj, hA_card_p] at hsub
          exact hsub
        have hcard_not : (A.filter (fun i ↦ ¬ H.Adj i j)).card = p - H.degree j := by
          have hcpl := Finset.card_filter_add_card_filter_not (s := A) (fun i ↦ H.Adj i j)
          rw [hcard_adj, hA_card_p] at hcpl
          omega
        have h2 : ∑ i ∈ A, (if ¬ H.Adj i j then S_A else 0) =
            ((p : ℝ) - (H.degree j : ℝ)) * S_A := by
          have hite : ∀ i ∈ A, (if ¬ H.Adj i j then S_A else 0) =
              (if ¬ H.Adj i j then (1 : ℝ) else 0) * S_A := fun i _ ↦ by split_ifs <;> simp
          rw [Finset.sum_congr rfl hite, ← Finset.sum_mul, Finset.sum_boole, hcard_not,
            Nat.cast_sub hdeg_le_p]
        linarith
      have hmul_eq : ((p : ℝ) + δ) * (ρ * x j) =
          ((p : ℝ) + δ) * S_A - ∑ i ∈ A, if ¬ H.Adj i j then ((p : ℝ) + δ) * x i else 0 := by
        rw [hr, hsplitA]
        have hdistrib : ((p : ℝ) + δ) * ∑ i ∈ A, (if ¬ H.Adj i j then x i else 0) =
            ∑ i ∈ A, if ¬ H.Adj i j then ((p : ℝ) + δ) * x i else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> ring
        linarith
      rw [hmul_eq]
      linarith
    have hδ_SA : δ * S_A = ∑ j ∈ B, (H.degree j : ℝ) * x j := by
      have hsumA : ∑ i ∈ A, (ρ + 1) * x i =
          ∑ i ∈ A, (S_A + ∑ j ∈ B, if H.Adj i j then x j else 0) :=
        Finset.sum_congr rfl fun i hi ↦ hrowA i hi
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, hA_card_p, nsmul_eq_mul,
        Finset.sum_comm] at hsumA
      have hswap : (∑ j ∈ B, ∑ i ∈ A, if H.Adj i j then x j else 0) =
          ∑ j ∈ B, (H.degree j : ℝ) * x j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hite : ∀ i ∈ A, (if H.Adj i j then x j else 0) =
            (if H.Adj i j then (1 : ℝ) else 0) * x j := fun i _ ↦ by split_ifs <;> simp
        rw [Finset.sum_congr rfl hite, ← Finset.sum_mul, Finset.sum_boole, ← hB_nbr j hj,
          card_neighborFinset_eq_degree]
      rw [hswap, show ρ + 1 = (p : ℝ) + δ by dsimp only [δ]; ring] at hsumA
      change ((p : ℝ) + δ) * S_A = (p : ℝ) * S_A + ∑ j ∈ B, (H.degree j : ℝ) * x j at hsumA
      linarith
    have hsumB_deg : (∑ j ∈ B, (H.degree j : ℝ)) = (s : ℝ) := by
      have hnat : (∑ j ∈ B, H.degree j) = s := by dsimp only [c] at hcs_eq; exact hcs_eq
      exact_mod_cast hnat
    have hsumB_sq : (∑ j ∈ B, (H.degree j : ℝ) ^ 2) ≤ (s : ℝ) ^ 2 := by
      rw [← hsumB_deg]
      exact sum_sq_le_sq_sum_of_nonneg B (fun j ↦ (H.degree j : ℝ)) fun j _ ↦ Nat.cast_nonneg _
    have hcubic : δ * ((p : ℝ) - 1 + δ) * ((p : ℝ) + δ) ≤ (s : ℝ) * (δ + (s : ℝ)) := by
      have h1 : δ * ((p : ℝ) - 1 + δ) * ((p : ℝ) + δ) * S_A =
          ∑ j ∈ B, (H.degree j : ℝ) * (((p : ℝ) + δ) * (ρ * x j)) := by
        have hmul : δ * ((p : ℝ) - 1 + δ) * ((p : ℝ) + δ) * S_A =
            ((p : ℝ) + δ) * ρ * (δ * S_A) := by
          rw [hρ_eq]; ring
        rw [hmul, hδ_SA, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have h2 : (∑ j ∈ B, (H.degree j : ℝ) * (((p : ℝ) + δ) * (ρ * x j))) ≤
          ∑ j ∈ B, (H.degree j : ℝ) * ((δ + (H.degree j : ℝ)) * S_A) :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hB_ub j hj) (Nat.cast_nonneg _)
      have h3 : (∑ j ∈ B, (H.degree j : ℝ) * ((δ + (H.degree j : ℝ)) * S_A)) =
          S_A * (δ * (∑ j ∈ B, (H.degree j : ℝ)) + ∑ j ∈ B, (H.degree j : ℝ) ^ 2) := by
        have hterm : ∀ j ∈ B, (H.degree j : ℝ) * ((δ + (H.degree j : ℝ)) * S_A) =
            S_A * (δ * (H.degree j : ℝ) + (H.degree j : ℝ) ^ 2) := fun j _ ↦ by ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h4 : S_A * (δ * (∑ j ∈ B, (H.degree j : ℝ)) + ∑ j ∈ B, (H.degree j : ℝ) ^ 2) ≤
          ((s : ℝ) * (δ + (s : ℝ))) * S_A := by
        rw [hsumB_deg]
        nlinarith [hSA_pos, hsumB_sq]
      exact le_of_mul_le_mul_right (h1.trans_le (h2.trans (h3.trans_le h4))) hSA_pos
    by_contra hbad
    have hu_pos : 0 < (p : ℝ) * δ - (s : ℝ) := by
      have hlt : (p : ℝ) * ((p : ℝ) - 1) + (s : ℝ) < (p : ℝ) * ρ := lt_of_not_ge hbad
      rw [hρ_eq] at hlt
      linarith
    set u : ℝ := (p : ℝ) * δ - (s : ℝ)
    have hpδ : (p : ℝ) * δ = (s : ℝ) + u := by dsimp only [u]; ring
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have hid : (p : ℝ) ^ 3 * (δ * ((p : ℝ) - 1 + δ) * ((p : ℝ) + δ) - (s : ℝ) * (δ + (s : ℝ))) =
        u ^ 3 + (2 * (p : ℝ) ^ 2 - (p : ℝ) + 3 * (s : ℝ)) * u ^ 2 +
          ((p : ℝ) ^ 3 * ((p : ℝ) - 1) + (p : ℝ) * (s : ℝ) * (3 * (p : ℝ) - 2) +
            3 * (s : ℝ) ^ 2) * u +
          (s : ℝ) * ((p : ℝ) ^ 3 * ((p : ℝ) - 1 - (s : ℝ)) +
            (p : ℝ) * (s : ℝ) * ((p : ℝ) - 1) + (s : ℝ) ^ 2) := by
      have hLHS : (p : ℝ) ^ 3 * (δ * ((p : ℝ) - 1 + δ) * ((p : ℝ) + δ) - (s : ℝ) * (δ + (s : ℝ))) =
          ((p : ℝ) * δ) * ((p : ℝ) ^ 2 - (p : ℝ) + (p : ℝ) * δ) * ((p : ℝ) ^ 2 + (p : ℝ) * δ) -
            (p : ℝ) ^ 2 * (s : ℝ) * ((p : ℝ) * δ + (p : ℝ) * (s : ℝ)) := by ring
      rw [hLHS, hpδ]
      ring
    have hcoeff1 : 0 ≤ 2 * (p : ℝ) ^ 2 - (p : ℝ) + 3 * (s : ℝ) := by
      have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      have hp_nn : (0 : ℝ) ≤ (p : ℝ) := by linarith
      have hmul_nn : 0 ≤ (p : ℝ) * (2 * (p : ℝ) - 1) := mul_nonneg hp_nn (by linarith)
      have hsq : (p : ℝ) * (2 * (p : ℝ) - 1) = 2 * (p : ℝ) ^ 2 - (p : ℝ) := by ring
      have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
      linarith
    have hcoeff2 : 0 ≤ (p : ℝ) ^ 3 * ((p : ℝ) - 1) + (p : ℝ) * (s : ℝ) * (3 * (p : ℝ) - 2) +
        3 * (s : ℝ) ^ 2 := by
      have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      have hp_nn : (0 : ℝ) ≤ (p : ℝ) := by linarith
      have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
      have h1 : 0 ≤ (p : ℝ) ^ 3 * ((p : ℝ) - 1) := mul_nonneg (pow_nonneg hp_nn 3) (by linarith)
      have h2 : 0 ≤ (p : ℝ) * (s : ℝ) * (3 * (p : ℝ) - 2) :=
        mul_nonneg (mul_nonneg hp_nn hs_nn) (by linarith)
      have h3 : 0 ≤ 3 * (s : ℝ) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
      exact add_nonneg (add_nonneg h1 h2) h3
    have hcoeff3 : 0 ≤ (s : ℝ) * ((p : ℝ) ^ 3 * ((p : ℝ) - 1 - (s : ℝ)) +
        (p : ℝ) * (s : ℝ) * ((p : ℝ) - 1) + (s : ℝ) ^ 2) := by
      have hp_sub : (0 : ℝ) ≤ (p : ℝ) - 1 - (s : ℝ) := by
        have : (s : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast (by omega : s + 1 ≤ p)
        linarith
      have hp1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
        linarith
      have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
      have h1 : 0 ≤ (p : ℝ) ^ 3 * ((p : ℝ) - 1 - (s : ℝ)) := mul_nonneg (by positivity) hp_sub
      have h2 : 0 ≤ (p : ℝ) * (s : ℝ) * ((p : ℝ) - 1) :=
        mul_nonneg (mul_nonneg hp_pos.le hs_nn) hp1
      have h3 : 0 ≤ (s : ℝ) ^ 2 := sq_nonneg _
      exact mul_nonneg hs_nn (add_nonneg (add_nonneg h1 h2) h3)
    have hpos : 0 < (p : ℝ) ^ 3 * (δ * ((p : ℝ) - 1 + δ) * ((p : ℝ) + δ) -
        (s : ℝ) * (δ + (s : ℝ))) := by
      rw [hid]
      have h1 : 0 < u ^ 3 := pow_pos hu_pos 3
      have h2 : 0 ≤ (2 * (p : ℝ) ^ 2 - (p : ℝ) + 3 * (s : ℝ)) * u ^ 2 :=
        mul_nonneg hcoeff1 (sq_nonneg u)
      have h3 : 0 ≤ ((p : ℝ) ^ 3 * ((p : ℝ) - 1) + (p : ℝ) * (s : ℝ) * (3 * (p : ℝ) - 2) +
          3 * (s : ℝ) ^ 2) * u := mul_nonneg hcoeff2 hu_pos.le
      exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg h1 h2) h3)
        hcoeff3
    have hneg : (p : ℝ) ^ 3 * (δ * ((p : ℝ) - 1 + δ) * ((p : ℝ) + δ) -
        (s : ℝ) * (δ + (s : ℝ))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hcubic)
    linarith

/-- **Proposition 2.1 (`\label{proe1}`, Bell's sharp Collatz--Sinogowitz irregularity bound)**:
For every nonempty finite simple graph `G` on $n$ vertices,
$$\lambda_1(G) - \bar{d}(G) \le \begin{cases}
  \frac{n}{4} - \frac{1}{2} & \text{if } n \text{ is even}, \\
  \frac{n}{4} - \frac{1}{2} + \frac{1}{4n} & \text{if } n \text{ is odd}.
\end{cases}$$ -/
theorem collatzSinogowitzIrregularity_le_bell {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 1 ≤ Fintype.card V) :
    collatzSinogowitzIrregularity G ≤
      if Even (Fintype.card V) then
        (Fintype.card V : ℝ) / 4 - 1 / 2
      else
        (Fintype.card V : ℝ) / 4 - 1 / 2 + 1 / (4 * (Fintype.card V : ℝ)) := by
  rw [collatzSinogowitzIrregularity_def, SimpleGraph.avgDegree_eq_two_mul_card_edgeFinset_div]
  set n := Fintype.card V
  set m := G.edgeFinset.card
  set ρ := G.adjSpectralRadius
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hρ_nn : 0 ≤ ρ := G.adjSpectralRadius_nonneg
  have hhsf : ρ ^ 2 + ρ ≤ 2 * (m : ℝ) := by
    have h := G.adjSpectralRadius_sq_sub_le_of_forall_le_degree (r := 0) (fun _ ↦ Nat.zero_le _)
    simpa [ρ, m] using h
  split_ifs with heven
  · obtain ⟨p, hp⟩ := heven
    have hnp : n = 2 * p := by omega
    have hp1 : 1 ≤ p := by omega
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp1
    suffices htarget : 2 * (p : ℝ) * ρ - 2 * (m : ℝ) ≤ (p : ℝ) * ((p : ℝ) - 1) by
      have hmul : (n : ℝ) * (ρ - 2 * (m : ℝ) / (n : ℝ)) ≤
          (n : ℝ) * ((n : ℝ) / 4 - 1 / 2) := by
        have hn_real : (n : ℝ) = 2 * (p : ℝ) := by exact_mod_cast hnp
        have hdiv : (n : ℝ) * (ρ - 2 * (m : ℝ) / (n : ℝ)) = 2 * (p : ℝ) * ρ - 2 * (m : ℝ) := by
          rw [hn_real]
          field_simp
        have hrhs : (n : ℝ) * ((n : ℝ) / 4 - 1 / 2) = (p : ℝ) * ((p : ℝ) - 1) := by
          rw [hn_real]; ring
        rw [hdiv, hrhs]
        exact htarget
      exact le_of_mul_le_mul_left hmul hn_pos
    have hid : 2 * (p : ℝ) * ρ - (ρ ^ 2 + ρ) =
        (p : ℝ) * ((p : ℝ) - 1) - (ρ - (p : ℝ)) * (ρ - ((p : ℝ) - 1)) := by ring
    rcases le_or_gt (2 * m) (p * (p - 1)) with hm_lo | hm_lo
    · have hm_real : 2 * (m : ℝ) ≤ (p : ℝ) * ((p : ℝ) - 1) := by
        have h1 : ((2 * m : ℕ) : ℝ) ≤ ((p * (p - 1) : ℕ) : ℝ) := Nat.cast_le.mpr hm_lo
        push_cast [Nat.cast_sub hp1] at h1
        exact h1
      have hρ_ub : ρ ≤ (p : ℝ) - 1 := by
        have hfac : (ρ - ((p : ℝ) - 1)) * (ρ + (p : ℝ)) =
            (ρ ^ 2 + ρ) - (p : ℝ) * ((p : ℝ) - 1) := by ring
        have hle0 : (ρ - ((p : ℝ) - 1)) * (ρ + (p : ℝ)) ≤ 0 := by linarith
        exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hle0 (by linarith))
      have hprod : 0 ≤ (ρ - (p : ℝ)) * (ρ - ((p : ℝ) - 1)) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      linarith
    · rcases le_or_gt (p * (p + 1)) (2 * m) with hm_hi | hm_hi
      · have hm_real : (p : ℝ) * ((p : ℝ) + 1) ≤ 2 * (m : ℝ) := by exact_mod_cast hm_hi
        rcases le_or_gt ρ (p : ℝ) with hρ_p | hρ_p
        · have : 2 * (p : ℝ) * ρ ≤ 2 * (p : ℝ) * (p : ℝ) :=
            mul_le_mul_of_nonneg_left hρ_p (by positivity)
          linarith
        · have hprod : 0 ≤ (ρ - (p : ℝ)) * (ρ - ((p : ℝ) - 1)) :=
            mul_nonneg (by linarith) (by linarith)
          linarith
      · have hp2 : 2 ≤ p := by
          by_contra hp_lt
          have : p = 1 := by omega
          subst this
          omega
        have hm_even : (p * (p - 1)) % 2 = 0 := by
          rcases Nat.even_or_odd p with ⟨q, hq⟩ | ⟨q, hq⟩
          · have : p * (p - 1) = 2 * (q * (p - 1)) := by rw [hq]; ring
            omega
          · have : p - 1 = 2 * q := by omega
            have : p * (p - 1) = 2 * (p * q) := by rw [this]; ring
            omega
        set s : ℕ := (2 * m - p * (p - 1)) / 2
        have hs_eq : 2 * m = p * (p - 1) + 2 * s := by omega
        have hs1 : 1 ≤ s := by omega
        have hsp : s < p := by
          have : p * (p - 1) + 2 * p = p * (p + 1) := by
            zify [hp1]; ring
          omega
        classical
        obtain ⟨G', hdec', hthr', _, hedge', hspec', _⟩ := exists_threshold_ge G
        have hdec_eq' : hdec' = Classical.decRel G'.Adj := Subsingleton.elim _ _
        subst hdec_eq'
        obtain ⟨H, hdecH, ⟨hiso⟩, k, hk_le, hA_cl, hB_in, hBA, hdeg_sum⟩ :=
          threshold_durfee_partition G' hthr'
        have hdecH_eq : hdecH = Classical.decRel H.Adj := Subsingleton.elim _ _
        subst hdecH_eq
        have hm_H : ∑ v : Fin n, H.degree v = p * (p - 1) + 2 * s := by
          have hsum_eq : ∑ v : Fin n, H.degree v = ∑ v : V, G'.degree v :=
            Fintype.sum_equiv hiso.toEquiv _ _ fun v ↦ (hiso.degree_eq v).symm
          rw [hsum_eq, G'.sum_degrees_eq_twice_card_edges, hedge', hs_eq]
        have hstep := bell_threshold_middle_step hnp hp2 H hk_le hA_cl hB_in hBA hdeg_sum
          hs1 hsp hm_H
        have hρ_le_H : ρ ≤ H.adjSpectralRadius := by
          have heq : H.adjSpectralRadius = G'.adjSpectralRadius := hiso.adjSpectralRadius_eq
          rw [heq]
          exact hspec'
        have hp_ρ_le : (p : ℝ) * ρ ≤ (p : ℝ) * ((p : ℝ) - 1) + (s : ℝ) :=
          (mul_le_mul_of_nonneg_left hρ_le_H hp_pos.le).trans hstep
        have hm_real : 2 * (m : ℝ) = (p : ℝ) * ((p : ℝ) - 1) + 2 * (s : ℝ) := by
          have h1 : ((2 * m : ℕ) : ℝ) = ((p * (p - 1) + 2 * s : ℕ) : ℝ) :=
            congrArg Nat.cast hs_eq
          push_cast [Nat.cast_sub hp1] at h1
          exact h1
        linarith
  · have hmul : (n : ℝ) * (ρ - 2 * (m : ℝ) / (n : ℝ)) ≤
        (n : ℝ) * ((n : ℝ) / 4 - 1 / 2 + 1 / (4 * (n : ℝ))) := by
      have hdiv : (n : ℝ) * (ρ - 2 * (m : ℝ) / (n : ℝ)) = (n : ℝ) * ρ - 2 * (m : ℝ) := by
        field_simp
      have hrhs : (n : ℝ) * ((n : ℝ) / 4 - 1 / 2 + 1 / (4 * (n : ℝ))) =
          ((n : ℝ) - 1) ^ 2 / 4 := by
        field_simp
        ring
      rw [hdiv, hrhs]
      nlinarith [sq_nonneg (ρ - ((n : ℝ) - 1) / 2)]
    exact le_of_mul_le_mul_left hmul hn_pos

private lemma degree_extremalSplitGraph_zero_of_lt {n : ℕ} (hn : 1 ≤ n)
    {i : Fin n} (hi : i.val < n / 2 + 1) :
    (extremalSplitGraph n (n / 2 + 1) 0).degree i = n / 2 := by
  set q := n / 2 + 1
  have hq : q ≤ n := by omega
  have hnb : (extremalSplitGraph n q 0).neighborFinset i =
      (Finset.univ.filter (fun j : Fin n ↦ j.val < q)).erase i := by
    ext j
    simp only [mem_neighborFinset, extremalSplitGraph_adj, Nat.not_lt_zero, false_or,
      Nat.sub_zero, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hij, _, hj⟩ ↦ ⟨hij.symm, hj⟩, fun ⟨hji, hj⟩ ↦ ⟨hji.symm, hi, hj⟩⟩
  have hcardA : (Finset.univ.filter (fun j : Fin n ↦ j.val < q)).card = q := by
    refine Finset.card_bij (fun j _ ↦ j.val)
      (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun a ha ↦ ⟨⟨a, lt_of_lt_of_le (Finset.mem_range.mp ha) hq⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩) |>.trans
      (Finset.card_range q)
  have hi_mem : i ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < q) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_erase_of_mem hi_mem, hcardA]
  omega

private lemma neighborFinset_extremalSplitGraph_zero_of_ge {n : ℕ}
    {i : Fin n} (hi : n / 2 + 1 ≤ i.val) :
    (extremalSplitGraph n (n / 2 + 1) 0).neighborFinset i = ∅ := by
  ext j
  simp only [mem_neighborFinset, extremalSplitGraph_adj, Nat.not_lt_zero, false_or,
    Nat.sub_zero, Finset.notMem_empty, iff_false]
  intro ⟨_, hii, _⟩
  omega

/-- **Proposition 2.1 (`\label{proe1}`, Bell's extremal split graph)**: For every $n \ge 1$, the
graph $K_{\lfloor n/2 \rfloor + 1} \sqcup \overline{K_{\lceil n/2 \rceil - 1}}$
(`extremalSplitGraph n (n / 2 + 1) 0`) attains equality in Bell's spectral irregularity bound:
$$\lambda_1(G) - \bar{d}(G) = \begin{cases}
  \frac{n}{4} - \frac{1}{2} & \text{if } n \text{ is even}, \\
  \frac{n}{4} - \frac{1}{2} + \frac{1}{4n} & \text{if } n \text{ is odd}.
\end{cases}$$ -/
theorem collatzSinogowitzIrregularity_extremalSplitGraph {n : ℕ} (hn : 1 ≤ n) :
    collatzSinogowitzIrregularity (extremalSplitGraph n (n / 2 + 1) 0) =
      if Even n then
        (n : ℝ) / 4 - 1 / 2
      else
        (n : ℝ) / 4 - 1 / 2 + 1 / (4 * (n : ℝ)) := by
  set G := extremalSplitGraph n (n / 2 + 1) 0
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let c : Fin n → ℝ := fun i ↦ if i.val < n / 2 + 1 then 1 else 0
  have hc_ne : c ≠ 0 := by
    intro h0
    have hval := congrFun h0 ⟨0, hn⟩
    simp [c] at hval
  have hGc : G.adjMatrix ℝ *ᵥ c = ((n / 2 : ℕ) : ℝ) • c := by
    ext i
    rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i.val < n / 2 + 1
    · have hterm : ∀ j ∈ G.neighborFinset i, c j = 1 := fun j hj ↦ by
        have hadj := (mem_neighborFinset G i j).mp hj
        rw [extremalSplitGraph_adj] at hadj
        have hj_lt : j.val < n / 2 + 1 := by
          rcases hadj.2 with h0 | h0 | ⟨_, hj⟩
          · omega
          · omega
          · simpa using hj
        dsimp only [c]
        split_ifs
        rfl
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_neighborFinset_eq_degree,
        degree_extremalSplitGraph_zero_of_lt hn hi, nsmul_eq_mul, mul_one]
      dsimp only [c]
      split_ifs
      rw [mul_one]
    · have hnb : G.neighborFinset i = ∅ :=
        neighborFinset_extremalSplitGraph_zero_of_ge (not_lt.mp hi)
      rw [hnb, Finset.sum_empty]
      dsimp only [c]
      split_ifs
      rw [mul_zero]
  have hρ_ge : ((n / 2 : ℕ) : ℝ) ≤ G.adjSpectralRadius := by
    refine G.le_adjSpectralRadius_of_dotProduct_mulVec hc_ne ?_
    rw [hGc, dotProduct_smul, smul_eq_mul]
  have hρ_le : G.adjSpectralRadius ≤ ((n / 2 : ℕ) : ℝ) := by
    obtain ⟨v, hv_nn, hv1, heig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n)) v
      Finset.univ_nonempty
    have hv_pos : 0 < v i₀ := by
      refine lt_of_le_of_ne (hv_nn i₀) fun h0 ↦ ?_
      have hv0 : ∀ j : Fin n, v j = 0 := fun j ↦
        le_antisymm ((hi₀ j (Finset.mem_univ j)).trans h0.symm.le) (hv_nn j)
      have hdot : v ⬝ᵥ v = 0 := by simp [dotProduct, hv0]
      linarith [hv1]
    have hdeg_le : G.degree i₀ ≤ n / 2 := by
      by_cases hi : i₀.val < n / 2 + 1
      · rw [degree_extremalSplitGraph_zero_of_lt hn hi]
      · have hnb : G.neighborFinset i₀ = ∅ :=
          neighborFinset_extremalSplitGraph_zero_of_ge (not_lt.mp hi)
        rw [← card_neighborFinset_eq_degree, hnb, Finset.card_empty]
        exact Nat.zero_le _
    have hmul : G.adjSpectralRadius * v i₀ ≤ ((n / 2 : ℕ) : ℝ) * v i₀ := by
      calc G.adjSpectralRadius * v i₀ = (G.adjMatrix ℝ *ᵥ v) i₀ := by
            rw [heig, Pi.smul_apply, smul_eq_mul]
        _ = ∑ j ∈ G.neighborFinset i₀, v j := by rw [adjMatrix_mulVec_apply]
        _ ≤ ∑ _j ∈ G.neighborFinset i₀, v i₀ :=
            Finset.sum_le_sum fun j _ ↦ hi₀ j (Finset.mem_univ j)
        _ = (G.degree i₀ : ℝ) * v i₀ := by
            rw [Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]
        _ ≤ ((n / 2 : ℕ) : ℝ) * v i₀ :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdeg_le) hv_pos.le
    exact le_of_mul_le_mul_right hmul hv_pos
  have hρ_eq : G.adjSpectralRadius = ((n / 2 : ℕ) : ℝ) := le_antisymm hρ_le hρ_ge
  have hedge : 2 * G.edgeFinset.card = (n / 2 + 1) * (n / 2) := by
    have hcard := card_edgeFinset_extremalSplitGraph (n := n) (k := n / 2 + 1) (a := 0)
      (by omega) (by omega)
    have hcalc : extremalCliqueCount n (n / 2 + 1) 0 2 = (n / 2 + 1).choose 2 := by
      rw [extremalCliqueCount_two]
      simp
    have hch : (n / 2 + 1).choose 2 = (n / 2 + 1) * (n / 2) / 2 := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
    have h2 : G.edgeFinset.card = (n / 2 + 1) * (n / 2) / 2 :=
      (hcard.trans hcalc).trans hch
    have heven_prod : 2 ∣ (n / 2 + 1) * (n / 2) := by
      rcases Nat.even_or_odd (n / 2) with ⟨q, hq⟩ | ⟨q, hq⟩
      · exact ⟨(n / 2 + 1) * q, by rw [hq]; ring⟩
      · exact ⟨(q + 1) * (2 * q + 1), by rw [hq]; ring⟩
    rw [h2, Nat.mul_div_cancel' heven_prod]
  rw [collatzSinogowitzIrregularity_def, avgDegree_eq_two_mul_card_edgeFinset_div, hρ_eq,
    Fintype.card_fin]
  have hedge_R : 2 * (G.edgeFinset.card : ℝ) = ((n / 2 : ℕ) : ℝ) * (((n / 2 : ℕ) : ℝ) + 1) := by
    have h1 : ((2 * G.edgeFinset.card : ℕ) : ℝ) = (((n / 2 + 1) * (n / 2) : ℕ) : ℝ) :=
      congrArg Nat.cast hedge
    push_cast at h1
    linarith
  rw [hedge_R]
  split_ifs with heven
  · obtain ⟨p, hp⟩ := heven
    have hnp : (n : ℝ) = 2 * (p : ℝ) := by exact_mod_cast (by omega : n = 2 * p)
    have hhalf : ((n / 2 : ℕ) : ℝ) = (p : ℝ) := by exact_mod_cast (by omega : n / 2 = p)
    have hp_ne : (p : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    rw [hnp, hhalf]
    field_simp
    ring
  · have hmod : n % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp heven)
    have hn_odd : n = 2 * (n / 2) + 1 := by omega
    have hn_R : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hn_odd
    have hn_ne : (2 * ((n / 2 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    rw [hn_R]
    field_simp
    ring

/-- **Proposition 2.1 (`\label{proe1}`, weak Collatz--Sinogowitz irregularity upper bound)**:
For every nonempty finite simple graph `G` on $n$ vertices,
$$\lambda_1(G) - \bar{d}(G) \le \frac{n - 1}{4}.$$ -/
theorem collatzSinogowitzIrregularity_le_quarter_sub {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 1 ≤ Fintype.card V) :
    collatzSinogowitzIrregularity G ≤ ((Fintype.card V : ℝ) - 1) / 4 := by
  have hbell := collatzSinogowitzIrregularity_le_bell G hn
  have hn_pos : (1 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.one_le_cast.mpr hn
  split_ifs at hbell
  · linarith
  · have hdiv : 1 / (4 * (Fintype.card V : ℝ)) ≤ 1 / 4 := by
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith

/-- For $n = 1$, the extremal split graph `extremalSplitGraph 1 (1 / 2 + 1) 0` (the trivial graph
$K_1$) is connected and has Collatz--Sinogowitz irregularity `0`. -/
theorem collatzSinogowitzIrregularity_extremalSplitGraph_one :
    (extremalSplitGraph 1 (1 / 2 + 1) 0).Connected ∧
      collatzSinogowitzIrregularity (extremalSplitGraph 1 (1 / 2 + 1) 0) = 0 := by
  refine ⟨⟨fun u v ↦ by rw [Subsingleton.elim u v]⟩, ?_⟩
  rw [collatzSinogowitzIrregularity_extremalSplitGraph le_rfl]
  simp [Nat.not_even_one]
  norm_num

end SpectralIrregularityBell

end Papers.arxiv_2506_08213
