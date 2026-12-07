module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chetkar Jha, Mingyao Li, Ian Barnett,
   "Multiple Hypothesis Testing To Estimate The Number Of Communities in Stochastic Block
   Models", arXiv:2507.15471 (v2), https://arxiv.org/abs/2507.15471. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15471.Counterexamples
public import Papers.arxiv_2507_15471.RecoveryRates

/-!
# Dense-Regime Asymptotic Power and Consistency Refutations

Standard-Lean-axiom refutations of Theorem `\label{asm.power}` (`main.tex:380-386`) and
Corollary `\label{hatk}` in the dense regime (i) (`main.tex:432-437`) on the balanced assortative
2-community SBM `(gAlt, G_dense)` (`9 / 10` within-block, `3 / 5` between-block). At `K = 1 < 2`,
the empirical edge density concentrates around `3 / 4 > 1 / 2`, triggering the complement branch
of `smtTestStat`. The complement matrix `1 - G_dense` (`1 / 10` diagonal, `2 / 5` off-diagonal)
is disassortative, leaving the second eigenvalue of `estComplScaledAdjMatrix` bounded strictly
below `2` (`≤ 19 / 10`) while `smtTestStat` diverges to `-∞` in probability, driving asymptotic
power to `0` and forcing `smtEstimateK = 1` with probability tending to `1`. Meanwhile, a genuine
graph-only common-neighbor estimator consistently recovers `gAlt` at `K = 2`.

## Main results

* `Papers.arxiv_2507_15471.refutes_asm_power`: refutation of Theorem `\label{asm.power}`.
* `Papers.arxiv_2507_15471.refutes_hatk_dense`: refutation of Corollary `\label{hatk}` in the
  dense regime (i).

## Source correspondence

* `main.tex` (`arXiv:2507.15471v2`):
  `\label{asm.power}` (`main.tex:380-386`) and `\label{hatk}` (`main.tex:432-437`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix.Norms.L2Operator unitInterval

namespace Papers.arxiv_2507_15471

private lemma gAlt_dense_commonNeighbor_isConsistent :
    IsConsistentCommunityEstimator
      (fun n ↦ sbmMeasure (gAlt n) G_dense isBlockProbMatrix_G_dense)
      (fun _ ↦ 2) gAlt
      (fun n A ↦ commonNeighborEstimator n 2 (by decide) A) := by
  have hbase := commonNeighborEstimator_isConsistent (fun _ ↦ 2) (fun _ ↦ by decide)
    (by norm_num : (0 : ℝ) ≤ 3 / 5) (by norm_num : (3 / 5 : ℝ) < 9 / 10)
    (by norm_num : (9 / 10 : ℝ) ≤ 1) tendsto_two_sq_log_div
  have hg_eq : ∀ n, modBlockPartition n 2 (by decide) = gAlt n := fun n ↦ by
    ext i
    simp [modBlockPartition_apply, gAlt_apply]
  have hG' : IsBlockProbMatrix
      (Matrix.of fun r s : Fin 2 ↦ if r = s then (9 / 10 : ℝ) else 3 / 5) :=
    (isBlockProbMatrix_iff _).mpr ⟨by ext r s; simp [eq_comm], fun r s ↦ by
      simp only [Matrix.of_apply]; split_ifs <;> norm_num⟩
  have hP : ∀ n, sbmMeasure (modBlockPartition n 2 (by decide))
      (Matrix.of fun r s : Fin 2 ↦ if r = s then (9 / 10 : ℝ) else 3 / 5) hG' =
      sbmMeasure (gAlt n) G_dense isBlockProbMatrix_G_dense := by
    intro n
    rw [sbmMeasure_def, sbmMeasure_def]
    congr 1
    ext e
    induction e using Sym2.ind with | _ i j =>
    simp only [sbmEdgeProb_mk, hg_eq n, G_dense_apply, Matrix.of_apply]
  rw [isConsistentCommunityEstimator_iff] at hbase ⊢
  refine hbase.congr fun n ↦ ?_
  dsimp only
  rw [hP n, hg_eq n]

private noncomputable def G_comp : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun k k' ↦ if k = k' then (1 / 10 : ℝ) else 2 / 5

private lemma isBlockProbMatrix_G_comp : IsBlockProbMatrix G_comp := by
  refine (isBlockProbMatrix_iff _).mpr ⟨?_, fun k k' ↦ ?_⟩
  · ext i j; simp [G_comp, eq_comm]
  · simp only [G_comp, Matrix.of_apply]; split_ifs <;> norm_num

private noncomputable def qComp (N : ℕ) : Sym2 (Fin N) → unitInterval :=
  sbmEdgeProb (gAlt0 N) G_comp isBlockProbMatrix_G_comp

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma dense_edge_expectation_close (n : ℕ) :
    |∑ e ∈ SimpleGraph.nonDiagSym2Finset (Fin (n + 1)),
        (2 / ((n + 1 : ℝ) ^ 2)) *
          (sbmEdgeProb (gAlt n) G_dense isBlockProbMatrix_G_dense e : ℝ) - 3 / 4| ≤
      1 / (n + 1 : ℝ) := by
  let N := n + 1
  let F : Fin N → Fin N → ℝ := fun i j ↦ G_dense (gAlt n i) (gAlt n j)
  have hF : ∀ i j, F i j = F j i := fun i j ↦ by
    dsimp only [F]
    exact (((isBlockProbMatrix_iff _).mp isBlockProbMatrix_G_dense).1.apply _ _).symm
  have hsum_eq :
      ∑ e ∈ SimpleGraph.nonDiagSym2Finset (Fin N),
          (2 / (N : ℝ) ^ 2) * (sbmEdgeProb (gAlt n) G_dense isBlockProbMatrix_G_dense e : ℝ) =
        ((∑ i : Fin N, ∑ j : Fin N, F i j) - ∑ i : Fin N, F i i) / (N : ℝ) ^ 2 := by
    rw [← Finset.mul_sum, ← two_mul_sum_nonDiagSym2Finset F hF]
    have hcongr :
        ∑ e ∈ SimpleGraph.nonDiagSym2Finset (Fin N),
            (sbmEdgeProb (gAlt n) G_dense isBlockProbMatrix_G_dense e : ℝ) =
          ∑ e ∈ SimpleGraph.nonDiagSym2Finset (Fin N), Sym2.lift ⟨F, hF⟩ e := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with | _ i j =>
      simp [sbmEdgeProb_mk, F]
    rw [hcongr]
    ring
  let S₀ := Finset.univ.filter (fun i : Fin N ↦ gAlt0 N i = 0)
  let S₁ := Finset.univ.filter (fun i : Fin N ↦ gAlt0 N i = 1)
  have hN0 : (S₀.card : ℝ) = ((N + 1) / 2 : ℕ) := by rw [card_filter_gAlt0_zero]
  have hN1 : (S₁.card : ℝ) = (N / 2 : ℕ) := by rw [card_filter_gAlt0_one]
  have hN01_diff : |(S₀.card : ℝ) - (S₁.card : ℝ)| ≤ 1 := by
    rw [hN0, hN1]
    have h1 : (((N + 1) / 2 : ℕ) : ℝ) ≤ ((N / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : (N + 1) / 2 ≤ N / 2 + 1)
    have h2 : ((N / 2 : ℕ) : ℝ) ≤ (((N + 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : N / 2 ≤ (N + 1) / 2)
    rw [abs_le]; constructor <;> linarith
  have hdouble : ∑ i : Fin N, ∑ j : Fin N, F i j =
      (3 / 4 : ℝ) * (N : ℝ) ^ 2 + (3 / 20 : ℝ) * ((S₀.card : ℝ) - (S₁.card : ℝ)) ^ 2 := by
    have hval : ∀ i j : Fin N, F i j =
        (3 / 4 : ℝ) + (3 / 20 : ℝ) *
          ((if gAlt0 N i = 0 then (1 : ℝ) else -1) *
            (if gAlt0 N j = 0 then (1 : ℝ) else -1)) := by
      intro i j
      dsimp only [F]
      have hi : gAlt n i = gAlt0 N i := by rw [gAlt_apply, gAlt0_apply]
      have hj : gAlt n j = gAlt0 N j := by rw [gAlt_apply, gAlt0_apply]
      rw [hi, hj]
      rcases fin2_cases (gAlt0 N i) with hi0 | hi0 <;>
        rcases fin2_cases (gAlt0 N j) with hj0 | hj0 <;>
        rw [hi0, hj0] <;> simp [G_dense_apply] <;> norm_num
    simp_rw [hval, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    have hs : ∑ i : Fin N, (if gAlt0 N i = 0 then (1 : ℝ) else -1) =
        (S₀.card : ℝ) - (S₁.card : ℝ) := by
      have hite : ∀ i : Fin N,
          (if gAlt0 N i = 0 then (1 : ℝ) else -1) =
            (if gAlt0 N i = 0 then (1 : ℝ) else 0) -
              (if gAlt0 N i = 1 then (1 : ℝ) else 0) := by
        intro i
        rcases fin2_cases (gAlt0 N i) with hi0 | hi0 <;> rw [hi0] <;> simp
      simp_rw [hite, Finset.sum_sub_distrib, Finset.sum_boole]
      rfl
    rw [hs]
    ring
  have hdiag : ∑ i : Fin N, F i i = (9 / 10 : ℝ) * (N : ℝ) := by
    have hconst : ∀ i : Fin N, F i i = (9 / 10 : ℝ) := fun i ↦ by
      dsimp only [F]
      simp [G_dense_apply]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hN_cast : (N : ℝ) = (n : ℝ) + 1 := by
    dsimp only [N]
    push_cast
    rfl
  simp_rw [← hN_cast]
  rw [hsum_eq, hdouble, hdiag]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hdiff_sq : ((S₀.card : ℝ) - (S₁.card : ℝ)) ^ 2 ≤ 1 := by nlinarith [abs_le.mp hN01_diff]
  have hexact :
      ((3 / 4 * (N : ℝ) ^ 2 + 3 / 20 * ((S₀.card : ℝ) - (S₁.card : ℝ)) ^ 2 -
          9 / 10 * (N : ℝ)) / (N : ℝ) ^ 2) - 3 / 4 =
        (3 / 20 * ((S₀.card : ℝ) - (S₁.card : ℝ)) ^ 2 - 9 / 10 * (N : ℝ)) / (N : ℝ) ^ 2 := by
    field_simp [hNpos.ne']
    ring
  rw [hexact, abs_div, abs_of_pos (sq_pos_of_pos hNpos)]
  have hnum : |3 / 20 * ((S₀.card : ℝ) - (S₁.card : ℝ)) ^ 2 - 9 / 10 * (N : ℝ)| ≤ (N : ℝ) := by
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.succ_pos n)
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg ((S₀.card : ℝ) - (S₁.card : ℝ))]
  calc |3 / 20 * ((S₀.card : ℝ) - (S₁.card : ℝ)) ^ 2 - 9 / 10 * (N : ℝ)| / (N : ℝ) ^ 2
      ≤ (N : ℝ) / (N : ℝ) ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
    _ = 1 / (N : ℝ) := by field_simp [hNpos.ne']

private lemma exists_N0_dense_compl_edge_bound :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 1 ≤ N →
      (SimpleGraph.inhomogeneousRandomMeasure (Fin N) (qComp N)).real
        {A | ∃ k : Fin (Fintype.card (Fin N)),
          2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + (1 / 6 : ℝ)) <
            |(isHermitian_centeredWignerMatrix qComp (fun _ ↦ 33 / 200) N A).eigenvalues₀ k|} ≤
        (N : ℝ) ^ (-(1 : ℝ)) := by
  refine exists_N0_spectral_edge_bound_inhomogeneous qComp (fun _ ↦ 33 / 200)
    (fun _ _ ↦ by norm_num) (c₁ := 6 / 11) (c₂ := 16 / 11) (c₃ := 5) (C := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
    (by norm_num) (by norm_num)
  · intro _ _
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hlt : (1 / 9 : ℝ) ≤ 33 / 200 := by norm_num
    nlinarith [Real.sqrt_nonneg (33 / 200 : ℝ), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 33 / 200)]
  · intro N _ i j _
    have hq : (qComp N s(i, j) : ℝ) = G_comp (gAlt0 N i) (gAlt0 N j) := sbmEdgeProb_mk _ _ _ i j
    rw [hq]
    simp only [G_comp, Matrix.of_apply]
    split_ifs <;> norm_num
  · intro N _ i j _
    have hq : (qComp N s(i, j) : ℝ) = G_comp (gAlt0 N i) (gAlt0 N j) := sbmEdgeProb_mk _ _ _ i j
    rw [hq]
    simp only [G_comp, Matrix.of_apply]
    split_ifs <;> norm_num
  · intro N hN1 i
    let S₀ := Finset.univ.filter (fun j : Fin N ↦ gAlt0 N j = 0)
    let S₁ := Finset.univ.filter (fun j : Fin N ↦ gAlt0 N j = 1)
    let nSame := (Finset.univ.filter (fun j : Fin N ↦ i ≠ j ∧ gAlt0 N j = gAlt0 N i)).card
    let nDiff := (Finset.univ.filter (fun j : Fin N ↦ i ≠ j ∧ gAlt0 N j ≠ gAlt0 N i)).card
    have hpart :
        (∑ j : Fin N, if i = j then (0 : ℝ) else
          (qComp N s(i, j) : ℝ) * (1 - (qComp N s(i, j) : ℝ)) / ((N : ℝ) * (33 / 200))) =
          ((nSame : ℝ) * (9 / 100) + (nDiff : ℝ) * (6 / 25)) / ((N : ℝ) * (33 / 200)) := by
      have hterm : ∀ j : Fin N,
          (if i = j then (0 : ℝ) else
            (qComp N s(i, j) : ℝ) * (1 - (qComp N s(i, j) : ℝ)) / ((N : ℝ) * (33 / 200))) =
            (if i ≠ j ∧ gAlt0 N j = gAlt0 N i then (9 / 100 : ℝ) / ((N : ℝ) * (33 / 200)) else 0) +
              (if i ≠ j ∧ gAlt0 N j ≠ gAlt0 N i then (6 / 25 : ℝ) / ((N : ℝ) * (33 / 200))
                else 0) := by
        intro j
        by_cases hij : i = j
        · subst hij; simp
        · have hq : (qComp N s(i, j) : ℝ) = G_comp (gAlt0 N i) (gAlt0 N j) :=
            sbmEdgeProb_mk _ _ _ i j
          rw [ite_eq_right hij, hq]
          by_cases hgrp : gAlt0 N j = gAlt0 N i
          · rw [ite_eq_left ⟨hij, hgrp⟩, ite_eq_right (fun h ↦ h.2 hgrp), add_zero, hgrp]
            simp only [G_comp, Matrix.of_apply, ↓reduceIte]
            ring
          · have hneq : gAlt0 N i ≠ gAlt0 N j := fun h ↦ hgrp h.symm
            rw [ite_eq_right (fun h ↦ hgrp h.2), ite_eq_left ⟨hij, hgrp⟩, zero_add]
            simp only [G_comp, Matrix.of_apply, ite_eq_right hneq]
            ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite,
        Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      dsimp only [nSame, nDiff]
      ring
    have hsum_card : nSame + nDiff = N - 1 := by
      have hdisj : Disjoint
          (Finset.univ.filter (fun j : Fin N ↦ i ≠ j ∧ gAlt0 N j = gAlt0 N i))
          (Finset.univ.filter (fun j : Fin N ↦ i ≠ j ∧ gAlt0 N j ≠ gAlt0 N i)) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
      have hunion :
          (Finset.univ.filter (fun j : Fin N ↦ i ≠ j ∧ gAlt0 N j = gAlt0 N i)) ∪
            (Finset.univ.filter (fun j : Fin N ↦ i ≠ j ∧ gAlt0 N j ≠ gAlt0 N i)) =
            Finset.univ.erase i := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase, ne_eq]
        tauto
      have hc := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        at hc
      exact hc.symm
    have hdiff_bound : |(nSame : ℝ) - (nDiff : ℝ)| ≤ 2 := by
      have hi_mem : i ∈ Finset.univ.filter (fun j : Fin N ↦ gAlt0 N j = gAlt0 N i) := by simp
      have hsame_eq : Finset.univ.filter (fun j : Fin N ↦ i ≠ j ∧ gAlt0 N j = gAlt0 N i) =
          (Finset.univ.filter (fun j : Fin N ↦ gAlt0 N j = gAlt0 N i)).erase i := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
        exact ⟨fun h ↦ ⟨Ne.symm h.1, h.2⟩, fun h ↦ ⟨Ne.symm h.1, h.2⟩⟩
      have hdiff_eq : Finset.univ.filter (fun j : Fin N ↦ i ≠ j ∧ gAlt0 N j ≠ gAlt0 N i) =
          Finset.univ.filter (fun j : Fin N ↦ gAlt0 N j ≠ gAlt0 N i) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ h (by rw [heq]), h⟩⟩
      have hN0 := card_filter_gAlt0_zero N
      have hN1c := card_filter_gAlt0_one N
      have hcard_same : nSame =
          (Finset.univ.filter (fun j : Fin N ↦ gAlt0 N j = gAlt0 N i)).card - 1 := by
        dsimp only [nSame]; rw [hsame_eq, Finset.card_erase_of_mem hi_mem]
      rcases fin2_cases (gAlt0 N i) with hi0 | hi0
      · have hd_eq : Finset.univ.filter (fun j : Fin N ↦ gAlt0 N j ≠ gAlt0 N i) = S₁ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hi0, S₁]
          rcases fin2_cases (gAlt0 N j) with hj0 | hj0 <;> rw [hj0] <;> decide
        have hpos_same : 1 ≤ S₀.card := Finset.card_pos.mpr ⟨i, by simpa [S₀] using hi0⟩
        have hs' : nSame = S₀.card - 1 := by
          rw [hi0] at hcard_same
          simpa [S₀] using hcard_same
        have hd' : nDiff = S₁.card := by dsimp only [nDiff]; rw [hdiff_eq, hd_eq]
        rw [hs', hd', Nat.cast_sub hpos_same, hN0, hN1c]
        have ha : ((((N + 1) / 2 : ℕ) : ℝ)) ≤ ((N / 2 : ℕ) : ℝ) + 3 := by
          exact_mod_cast (by omega : (N + 1) / 2 ≤ N / 2 + 3)
        have hb : ((N / 2 : ℕ) : ℝ) + 1 ≤ (((N + 1) / 2 : ℕ) : ℝ) + 2 := by
          exact_mod_cast (by omega : N / 2 + 1 ≤ (N + 1) / 2 + 2)
        rw [abs_le]; constructor <;> linarith
      · have hd_eq : Finset.univ.filter (fun j : Fin N ↦ gAlt0 N j ≠ gAlt0 N i) = S₀ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hi0, S₀]
          rcases fin2_cases (gAlt0 N j) with hj0 | hj0 <;> rw [hj0] <;> decide
        have hpos_same : 1 ≤ S₁.card := Finset.card_pos.mpr ⟨i, by simpa [S₁] using hi0⟩
        have hs' : nSame = S₁.card - 1 := by
          rw [hi0] at hcard_same
          simpa [S₁] using hcard_same
        have hd' : nDiff = S₀.card := by dsimp only [nDiff]; rw [hdiff_eq, hd_eq]
        rw [hs', hd', Nat.cast_sub hpos_same, hN0, hN1c]
        have ha : ((N / 2 : ℕ) : ℝ) ≤ (((N + 1) / 2 : ℕ) : ℝ) + 3 := by
          exact_mod_cast (by omega : N / 2 ≤ (N + 1) / 2 + 3)
        have hb : (((N + 1) / 2 : ℕ) : ℝ) + 1 ≤ ((N / 2 : ℕ) : ℝ) + 2 := by
          exact_mod_cast (by omega : (N + 1) / 2 + 1 ≤ N / 2 + 2)
        rw [abs_le]; constructor <;> linarith
    rw [hpart]
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hsum_r : (nSame : ℝ) + (nDiff : ℝ) = (N : ℝ) - 1 := by
      exact_mod_cast hsum_card
    have hid :
        ((nSame : ℝ) * (9 / 100) + (nDiff : ℝ) * (6 / 25)) / ((N : ℝ) * (33 / 200)) - 1 =
          ((5 / 11 : ℝ) * ((nDiff : ℝ) - (nSame : ℝ)) - 1) / (N : ℝ) := by
      have : (nSame : ℝ) + (nDiff : ℝ) = (N : ℝ) - 1 := hsum_r
      field_simp [hNpos.ne']
      linarith
    rw [hid, abs_div, abs_of_pos hNpos]
    have hnum : |(5 / 11 : ℝ) * ((nDiff : ℝ) - (nSame : ℝ)) - 1| ≤ 5 := by
      have h1 := abs_le.mp hdiff_bound
      rw [abs_le]
      constructor <;> linarith
    exact div_le_div_of_nonneg_right hnum hNpos.le

private lemma dense_deterministic_bound {n : ℕ} (hn : 9999 ≤ n)
    (A : SimpleGraph (Fin (n + 1))) [DecidableRel A.Adj]
    (gHat : Fin (n + 1) → Fin 1)
    (hp : |estBlockProbMatrix A gHat 0 0 - 3 / 4| ≤ 1 / 1000)
    (hspec : ∀ k : Fin (Fintype.card (Fin (n + 1))),
      |(isHermitian_centeredWignerMatrix qComp (fun _ ↦ 33 / 200) (n + 1) Aᶜ).eigenvalues₀ k| ≤
        2 + ((n + 1 : ℝ)) ^ (-(2 : ℝ) / 3 + (1 / 6 : ℝ))) :
    smtTestStat A gHat ≤ -(1 / 10 : ℝ) * ((n + 1 : ℝ)) ^ ((2 : ℝ) / 3) := by
  let N := n + 1
  let pHat := estBlockProbMatrix A gHat 0 0
  have hp_lo : 749 / 1000 ≤ pHat := by linarith [(abs_le.mp hp).1]
  have hp_hi : pHat ≤ 751 / 1000 := by linarith [(abs_le.mp hp).2]
  have hp_half : 1 / 2 < pHat := by linarith
  have hp_pos : 0 < pHat := by linarith
  have h1p_pos : 0 < 1 - pHat := by linarith
  have hp_prod : 373 / 2000 < pHat * (1 - pHat) := by
    have hsq : (pHat - 1 / 2) ^ 2 ≤ (251 / 1000 : ℝ) ^ 2 := by
      have h1 : |pHat - 1 / 2| ≤ 251 / 1000 := by rw [abs_le]; constructor <;> linarith
      nlinarith [abs_le.mp h1]
    nlinarith
  have hcard : Fintype.card {v : Fin N // gHat v = 0} = N := card_fin_one_fiber gHat
  rw [smtTestStat_fin_one, blockTestStat_of_gt A gHat 0 hp_half, hcard]
  let e : {v : Fin N // gHat v = 0} ≃ Fin N :=
    ⟨Subtype.val, fun i ↦ ⟨i, Fin.eq_zero _⟩, fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩
  let M : Matrix (Fin N) (Fin N) ℝ := Matrix.reindex e e (estComplScaledAdjMatrix A gHat 0)
  have hM : M.IsHermitian := by
    ext i j
    simpa [M, Matrix.reindex_apply] using
      (isHermitian_estComplScaledAdjMatrix A gHat 0).apply (e.symm i) (e.symm j)
  let αHat : ℝ := 1 / Real.sqrt ((N : ℝ) * pHat * (1 - pHat))
  let W : Matrix (Fin N) (Fin N) ℝ := centeredWignerMatrix qComp (fun _ ↦ 33 / 200) N Aᶜ
  have hW := isHermitian_centeredWignerMatrix qComp (fun _ ↦ 33 / 200) N Aᶜ
  let s : Fin N → ℝ := fun i ↦ if i.1 % 2 = 0 then 1 else -1
  let c : ℝ := αHat * Real.sqrt ((N : ℝ) * (33 / 200))
  let R : Matrix (Fin N) (Fin N) ℝ := (αHat / 4) • Matrix.vecMulVec (fun _ ↦ 1) (fun _ ↦ 1)
  let Q : Matrix (Fin N) (Fin N) ℝ := (3 * αHat / 20) • Matrix.vecMulVec s s
  have hα_nn : 0 ≤ αHat := by positivity
  have hc_nn : 0 ≤ c := by positivity
  have hQ_herm : Q.IsHermitian := isHermitian_smul_vecMulVec _ _
  have hR_rank : R.rank ≤ 1 := rank_smul_vecMulVec_le_one _ _
  have hQ_psd : Q.PosSemidef := posSemidef_smul_vecMulVec (by positivity) s
  have hdecomp : M = c • W + R - Q - (αHat / 10) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    ext i j
    have hq_val : (qComp N s(i, j) : ℝ) = 1 / 4 - 3 / 20 * (s i * s j) := by
      have hmk : (qComp N s(i, j) : ℝ) = G_comp (gAlt0 N i) (gAlt0 N j) :=
        sbmEdgeProb_mk _ _ _ i j
      rw [hmk]
      dsimp only [s]
      simp only [gAlt0_apply]
      by_cases hi : i.1 % 2 = 0 <;> by_cases hj : j.1 % 2 = 0
      · simp [hi, hj, G_comp]; norm_num
      · have hj1 : j.1 % 2 = 1 := by omega
        simp [hi, hj1, G_comp]; norm_num
      · have hi1 : i.1 % 2 = 1 := by omega
        simp [hi1, hj, G_comp]; norm_num
      · have hi1 : i.1 % 2 = 1 := by omega
        have hj1 : j.1 % 2 = 1 := by omega
        simp [hi1, hj1, G_comp]; norm_num
    have hsqrt_ne : Real.sqrt ((N : ℝ) * (33 / 200)) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    have hM_ij : M i j = if i ≠ j ∧ ¬ A.Adj i j then αHat else 0 := by
      dsimp only [M]
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, estComplScaledAdjMatrix_apply, hcard]
      have hcond :
          (e.symm i ≠ e.symm j ∧ ¬ A.Adj (e.symm i).1 (e.symm j).1) ↔ (i ≠ j ∧ ¬ A.Adj i j) := by
        simp [e]
      rw [if_congr hcond rfl rfl]
    by_cases hij : i = j
    · subst hij
      have hss : s i * s i = 1 := by by_cases h : i.1 % 2 = 0 <;> simp [s, h]
      simp only [hM_ij, ne_eq, not_true_eq_false, false_and, ↓reduceIte, Matrix.sub_apply,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, W, centeredWignerMatrix_apply,
        mul_zero, zero_add, R, Q, Matrix.vecMulVec_apply, mul_one, Matrix.one_apply_eq, hss]
      ring
    · have hadj : Aᶜ.Adj i j ↔ ¬ A.Adj i j := by
        simp [SimpleGraph.compl_adj, hij]
      simp only [hM_ij, ne_eq, hij, not_false_eq_true, true_and, Matrix.sub_apply,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, W, centeredWignerMatrix_apply,
        ↓reduceIte, R, Q, Matrix.vecMulVec_apply, mul_one, Matrix.one_apply_ne hij, mul_zero,
        sub_zero, hq_val, hadj]
      have hcancel : c * (((if ¬ A.Adj i j then (1 : ℝ) else 0) -
          (1 / 4 - 3 / 20 * (s i * s j))) / Real.sqrt ((N : ℝ) * (33 / 200))) =
          αHat * ((if ¬ A.Adj i j then (1 : ℝ) else 0) - (1 / 4 - 3 / 20 * (s i * s j))) := by
        dsimp only [c]
        rw [mul_assoc, mul_div_assoc', mul_comm (Real.sqrt _), mul_div_cancel_right₀ _ hsqrt_ne]
      rw [hcancel]
      split_ifs <;> ring
  have hN_gt : 1 < Fintype.card (Fin N) := by simp [N]; omega
  have hlam2 : secondEigenvalue (estComplScaledAdjMatrix A gHat 0)
      (isHermitian_estComplScaledAdjMatrix A gHat 0) ≤
      c * hW.eigenvalues₀ ⟨0, by simp [N]⟩ - αHat / 10 := by
    rw [← secondEigenvalue_reindex e (isHermitian_estComplScaledAdjMatrix A gHat 0) hM]
    exact secondEigenvalue_le_of_rank_one_sub_psd hN_gt hM hW hQ_herm hc_nn (αHat / 10)
      hR_rank hQ_psd hdecomp
  have hc_le : c ≤ 945 / 1000 := by
    have hNpos : (0 : ℝ) < N := by positivity
    have hsq : c ^ 2 ≤ (945 / 1000 : ℝ) ^ 2 := by
      have hden_pos : 0 < (N : ℝ) * pHat * (1 - pHat) := by positivity
      have hc2 : c ^ 2 = (33 / 200 : ℝ) / (pHat * (1 - pHat)) := by
        dsimp only [c, αHat]
        rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hden_pos.le, Real.sq_sqrt (by positivity)]
        field_simp [hNpos.ne']
      rw [hc2]
      calc (33 / 200 : ℝ) / (pHat * (1 - pHat))
          ≤ (33 / 200 : ℝ) / (373 / 2000) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp_prod.le
        _ ≤ (945 / 1000 : ℝ) ^ 2 := by norm_num
    exact le_of_sq_le_sq hsq (by norm_num)
  have hW_le : hW.eigenvalues₀ ⟨0, by simp [N]⟩ ≤ 201 / 100 := by
    have hsp := hspec ⟨0, by simp⟩
    have hpow : ((N : ℝ)) ^ (-(2 : ℝ) / 3 + (1 / 6 : ℝ)) ≤ 1 / 100 := by
      have hexp : -(2 : ℝ) / 3 + (1 / 6 : ℝ) = -(1 : ℝ) / 2 := by norm_num
      rw [hexp]
      have hN10000 : (10000 : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (show 10000 ≤ n + 1 by omega)
      have hmono : (N : ℝ) ^ (-(1 : ℝ) / 2) ≤ (10000 : ℝ) ^ (-(1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hN10000 (by norm_num)
      have hval : (10000 : ℝ) ^ (-(1 : ℝ) / 2) = 1 / 100 := by
        rw [show (10000 : ℝ) = (100 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith
    dsimp only [N] at hpow
    push_cast at hpow
    exact (le_abs_self _).trans (hsp.trans (by linarith))
  have hmul_le : c * hW.eigenvalues₀ ⟨0, by simp [N]⟩ ≤ 19 / 10 := by
    have h1 : c * hW.eigenvalues₀ ⟨0, by simp [N]⟩ ≤ c * (201 / 100) :=
      mul_le_mul_of_nonneg_left hW_le hc_nn
    have h2 : c * (201 / 100) ≤ (945 / 1000) * (201 / 100) :=
      mul_le_mul_of_nonneg_right hc_le (by norm_num)
    linarith
  have htail : 0 ≤ 1 / ((N : ℝ) - (N : ℝ) * pHat) := by
    have hNpos : (0 : ℝ) < N := by positivity
    have hsub : 0 < (N : ℝ) - (N : ℝ) * pHat := by nlinarith
    positivity
  have hinner : secondEigenvalue (estComplScaledAdjMatrix A gHat 0)
      (isHermitian_estComplScaledAdjMatrix A gHat 0) - 2 - 1 / ((N : ℝ) - (N : ℝ) * pHat) ≤
      -(1 / 10 : ℝ) := by linarith
  have hNpow_nn : 0 ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  calc (N : ℝ) ^ ((2 : ℝ) / 3) *
        (secondEigenvalue (estComplScaledAdjMatrix A gHat 0)
          (isHermitian_estComplScaledAdjMatrix A gHat 0) - 2 - 1 / ((N : ℝ) - (N : ℝ) * pHat))
      ≤ (N : ℝ) ^ ((2 : ℝ) / 3) * (-(1 / 10 : ℝ)) := mul_le_mul_of_nonneg_left hinner hNpow_nn
    _ = -(1 / 10 : ℝ) * ((n + 1 : ℝ)) ^ ((2 : ℝ) / 3) := by
        dsimp only [N]
        push_cast
        ring

private noncomputable def denseEdgeWeight (n : ℕ) (_ : Sym2 (Fin (n + 1))) : ℝ :=
  2 / ((n + 1 : ℝ) ^ 2)

private noncomputable def denseEp (n : ℕ) : ℝ :=
  ∑ e ∈ SimpleGraph.nonDiagSym2Finset (Fin (n + 1)),
    denseEdgeWeight n e * (sbmEdgeProb (gAlt n) G_dense isBlockProbMatrix_G_dense e : ℝ)

private lemma dense_bad1_prob_le (n : ℕ) :
    (sbmMeasure (gAlt n) G_dense isBlockProbMatrix_G_dense).real
        {A | (1 / 2000 : ℝ) ≤ |edgeSum (denseEdgeWeight n) A - denseEp n|} ≤
      8000000 / ((n + 1 : ℝ) ^ 2) := by
  rw [sbmMeasure_def]
  have hcheb := measureReal_edgeSum_sub_ge_le
    (sbmEdgeProb (gAlt n) G_dense isBlockProbMatrix_G_dense) (denseEdgeWeight n)
    (by norm_num : (0 : ℝ) < 1 / 2000)
  refine hcheb.trans ?_
  have hvar_le :
      ∑ e ∈ SimpleGraph.nonDiagSym2Finset (Fin (n + 1)),
        (denseEdgeWeight n e) ^ 2 *
          (sbmEdgeProb (gAlt n) G_dense isBlockProbMatrix_G_dense e : ℝ) *
          (1 - (sbmEdgeProb (gAlt n) G_dense isBlockProbMatrix_G_dense e : ℝ)) ≤
        2 / ((n + 1 : ℝ) ^ 2) := by
    have hterm : ∀ e ∈ SimpleGraph.nonDiagSym2Finset (Fin (n + 1)),
        (denseEdgeWeight n e) ^ 2 *
          (sbmEdgeProb (gAlt n) G_dense isBlockProbMatrix_G_dense e : ℝ) *
          (1 - (sbmEdgeProb (gAlt n) G_dense isBlockProbMatrix_G_dense e : ℝ)) ≤
          4 / ((n + 1 : ℝ) ^ 4) := fun e _ ↦ by
      let hq := sbmEdgeProb (gAlt n) G_dense isBlockProbMatrix_G_dense e
      have h0 : (0 : ℝ) ≤ hq := hq.2.1
      have h1 : (hq : ℝ) ≤ 1 := hq.2.2
      have hprod : (hq : ℝ) * (1 - (hq : ℝ)) ≤ 1 := by nlinarith
      have hf2 : (denseEdgeWeight n e) ^ 2 = 4 / ((n + 1 : ℝ) ^ 4) := by
        dsimp only [denseEdgeWeight]
        field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
        ring
      rw [hf2, mul_assoc]
      exact mul_le_of_le_one_right (by positivity) hprod
    calc ∑ e ∈ SimpleGraph.nonDiagSym2Finset (Fin (n + 1)), _
        ≤ ∑ _e ∈ SimpleGraph.nonDiagSym2Finset (Fin (n + 1)), (4 / ((n + 1 : ℝ) ^ 4)) :=
          Finset.sum_le_sum hterm
      _ = ((Nat.choose (n + 1) 2 : ℕ) : ℝ) * (4 / ((n + 1 : ℝ) ^ 4)) := by
          rw [Finset.sum_const, SimpleGraph.card_nonDiagSym2Finset, Fintype.card_fin,
            nsmul_eq_mul]
      _ ≤ (((n + 1 : ℝ) ^ 2) / 2) * (4 / ((n + 1 : ℝ) ^ 4)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hch : 2 * Nat.choose (n + 1) 2 ≤ (n + 1) ^ 2 := by
            rw [Nat.choose_two_right,
              Nat.mul_div_cancel' (Nat.even_mul_pred_self (n + 1)).two_dvd]
            nlinarith [Nat.sub_le (n + 1) 1]
          have hch' : 2 * ((Nat.choose (n + 1) 2 : ℕ) : ℝ) ≤ (n + 1 : ℝ) ^ 2 := by
            exact_mod_cast hch
          linarith
      _ = 2 / ((n + 1 : ℝ) ^ 2) := by
          have hnpos : (0 : ℝ) < n + 1 := by positivity
          field_simp [hnpos.ne']
          ring
  calc (∑ e ∈ SimpleGraph.nonDiagSym2Finset (Fin (n + 1)), _) / (1 / 2000 : ℝ) ^ 2
      ≤ (2 / ((n + 1 : ℝ) ^ 2)) / (1 / 2000 : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hvar_le (by norm_num)
    _ = 8000000 / ((n + 1 : ℝ) ^ 2) := by ring

/-- Refutation of Theorem `\label{asm.power}` (`main.tex:380-386`) on the dense balanced
assortative 2-community SBM `(gAlt, G_dense)`: `(gAlt, G_dense)` satisfies all standing hypotheses,
yet at under-fitted `K = 1 < 2`, for every threshold `t : ℝ` and every estimator `gHat`, the
rejection probability converges to `0` and the acceptance probability converges to `1`. -/
theorem refutes_asm_power (t : ℝ)
    (gHat : ∀ n, SimpleGraph (Fin (n + 1)) → Fin (n + 1) → Fin 1) :
    IsBlockProbMatrix G_dense ∧ IsAssortative G_dense ∧
      (∀ k k', G_dense k k' ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ n, 1 ≤ n → IsBalancedPartition (1 / 2) 2 (gAlt n)) ∧
      (∃ gHat2, IsConsistentCommunityEstimator
        (fun n ↦ sbmMeasure (gAlt n) G_dense isBlockProbMatrix_G_dense)
        (fun _ ↦ 2) gAlt gHat2) ∧
      Tendsto (fun n ↦ (sbmMeasure (gAlt n) G_dense isBlockProbMatrix_G_dense).real
        {A | let _ := Classical.decRel A.Adj
          estBlockProbMatrix A (gHat n A) 0 0 ∈ Set.Icc (1 / 2 : ℝ) 1}) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ (sbmMeasure (gAlt n) G_dense isBlockProbMatrix_G_dense).real
        {A | let _ := Classical.decRel A.Adj
          t ≤ smtTestStat A (gHat n A)}) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (sbmMeasure (gAlt n) G_dense isBlockProbMatrix_G_dense).real
        {A | let _ := Classical.decRel A.Adj
          smtTestStat A (gHat n A) ≤ t}) atTop (𝓝 1) ∧
      ¬ Tendsto (fun n ↦ (sbmMeasure (gAlt n) G_dense isBlockProbMatrix_G_dense).real
        {A | let _ := Classical.decRel A.Adj
          t ≤ smtTestStat A (gHat n A)}) atTop (𝓝 1) := by
  classical
  obtain ⟨N₀, hN₀⟩ := exists_N0_dense_compl_edge_bound
  let B₁ : ∀ n, Set (SimpleGraph (Fin (n + 1))) := fun n ↦
    {A | (1 / 2000 : ℝ) ≤ |edgeSum (denseEdgeWeight n) A - denseEp n|}
  let B₂ : ∀ n, Set (SimpleGraph (Fin (n + 1))) := fun n ↦
    {A | ∃ k : Fin (Fintype.card (Fin (n + 1))),
      2 + ((n + 1 : ℝ)) ^ (-(2 : ℝ) / 3 + (1 / 6 : ℝ)) <
        |(isHermitian_centeredWignerMatrix qComp (fun _ ↦ 33 / 200) (n + 1) Aᶜ).eigenvalues₀ k|}
  have hB₁ : ∀ᶠ n in atTop,
      (sbmMeasure (gAlt n) G_dense isBlockProbMatrix_G_dense).real (B₁ n) ≤
        8000000 / ((n + 1 : ℝ) ^ 2) :=
    Eventually.of_forall dense_bad1_prob_le
  have hB₂ : ∀ᶠ n in atTop,
      (sbmMeasure (gAlt n) G_dense isBlockProbMatrix_G_dense).real (B₂ n) ≤
        ((n + 1 : ℝ)) ^ (-(1 : ℝ)) := by
    filter_upwards [eventually_ge_atTop N₀] with n hn
    have hmap :
        (sbmMeasure (gAlt n) G_dense isBlockProbMatrix_G_dense).map Compl.compl =
          SimpleGraph.inhomogeneousRandomMeasure (Fin (n + 1)) (qComp (n + 1)) := by
      rw [map_compl_sbmMeasure (gAlt n) isBlockProbMatrix_G_dense, sbmMeasure_def]
      congr 1
      ext e
      induction e using Sym2.ind with | _ i j =>
      simp only [qComp, sbmEdgeProb_mk]
      change 1 - G_dense (gAlt n i) (gAlt n j) = G_comp (gAlt0 (n + 1) i) (gAlt0 (n + 1) j)
      have hi : gAlt n i = gAlt0 (n + 1) i := by rw [gAlt_apply, gAlt0_apply]
      have hj : gAlt n j = gAlt0 (n + 1) j := by rw [gAlt_apply, gAlt0_apply]
      rw [hi, hj]
      rcases fin2_cases (gAlt0 (n + 1) i) with hi0 | hi0 <;>
        rcases fin2_cases (gAlt0 (n + 1) j) with hj0 | hj0 <;>
        rw [hi0, hj0] <;> simp [G_dense_apply, G_comp] <;> norm_num
    have hmeas_eq :
        (sbmMeasure (gAlt n) G_dense isBlockProbMatrix_G_dense).real (B₂ n) =
          (SimpleGraph.inhomogeneousRandomMeasure (Fin (n + 1)) (qComp (n + 1))).real
            {A | ∃ k : Fin (Fintype.card (Fin (n + 1))),
              2 + ((n + 1 : ℝ)) ^ (-(2 : ℝ) / 3 + (1 / 6 : ℝ)) <
                |(isHermitian_centeredWignerMatrix qComp (fun _ ↦ 33 / 200)
                  (n + 1) A).eigenvalues₀ k|} := by
      rw [← hmap, measureReal_def, measureReal_def,
        Measure.map_apply SimpleGraph.measurable_compl MeasurableSet.of_discrete]
      rfl
    rw [hmeas_eq]
    simpa only [Nat.cast_add, Nat.cast_one] using hN₀ (n + 1) (by omega) (Nat.succ_pos n)
  have hpow_atTop : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)) ^ ((2 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim_t : ∀ᶠ n : ℕ in atTop, -(1 / 10 : ℝ) * ((n + 1 : ℝ)) ^ ((2 : ℝ) / 3) < t := by
    have hmul : Tendsto (fun n : ℕ ↦ -(1 / 10 : ℝ) * ((n + 1 : ℝ)) ^ ((2 : ℝ) / 3))
        atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by norm_num) hpow_atTop
    exact hmul.eventually_lt_atBot t
  have h_edge_eq : ∀ n,
      (fun _ : Sym2 (Fin (n + 1)) ↦ 2 / ((n + 1 : ℕ) : ℝ) ^ 2) = denseEdgeWeight n := by
    intro n
    ext _
    unfold denseEdgeWeight
    push_cast
    rfl
  have hp_close_of_not_B1 : ∀ n, 1999 ≤ n →
      ∀ (A : SimpleGraph (Fin (n + 1))) [DecidableRel A.Adj], A ∉ B₁ n →
        |estBlockProbMatrix A (gHat n A) 0 0 - 3 / 4| ≤ 1 / 1000 := by
    intro n hn A _ hA
    have h1 : |edgeSum (denseEdgeWeight n) A - denseEp n| < 1 / 2000 := by
      by_contra hge
      exact hA (not_lt.mp hge)
    rw [estBlockProbMatrix_fin_one_eq, h_edge_eq n]
    have hEp := dense_edge_expectation_close n
    have hN_ge : (2000 : ℝ) ≤ n + 1 := by exact_mod_cast (by omega : 2000 ≤ n + 1)
    have hEp' : |denseEp n - 3 / 4| ≤ 1 / 2000 :=
      hEp.trans ((div_le_div_of_nonneg_left zero_le_one (by norm_num) hN_ge).trans (by norm_num))
    exact (abs_sub_le _ (denseEp n) _).trans (by linarith)
  have hsub : ∀ᶠ n in atTop,
      {A : SimpleGraph (Fin (n + 1)) |
        let _ := Classical.decRel A.Adj
        t ≤ smtTestStat A (gHat n A)} ⊆ B₁ n ∪ B₂ n := by
    filter_upwards [eventually_ge_atTop 9999, hlim_t] with n hn ht A hA
    by_contra hnot
    have h2 : ∀ k : Fin (Fintype.card (Fin (n + 1))),
        |(isHermitian_centeredWignerMatrix qComp (fun _ ↦ 33 / 200)
          (n + 1) Aᶜ).eigenvalues₀ k| ≤
          2 + ((n + 1 : ℝ)) ^ (-(2 : ℝ) / 3 + (1 / 6 : ℝ)) := by
      intro k
      by_contra hlt
      exact hnot (Or.inr ⟨k, not_le.mp hlt⟩)
    let _ := Classical.decRel A.Adj
    have hp_close := hp_close_of_not_B1 n (by omega) A fun hB ↦ hnot (Or.inl hB)
    have hbound := dense_deterministic_bound hn A (gHat n A) hp_close h2
    linarith [show t ≤ smtTestStat A (gHat n A) from hA]
  have hu₁ : Tendsto (fun n : ℕ ↦ (8000000 : ℝ) / ((n + 1 : ℝ) ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by norm_num)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hu₂ : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)) ^ (-(1 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htend0 : Tendsto (fun n ↦ (sbmMeasure (gAlt n) G_dense isBlockProbMatrix_G_dense).real
      {A | let _ := Classical.decRel A.Adj
        t ≤ smtTestStat A (gHat n A)}) atTop (𝓝 0) :=
    tendsto_prob_subset_zero hsub hB₁ hB₂ hu₁ hu₂
  have hd_not_Icc : ∀ᶠ n in atTop,
      {A : SimpleGraph (Fin (n + 1)) |
        let _ := Classical.decRel A.Adj
        estBlockProbMatrix A (gHat n A) 0 0 ∉ Set.Icc (1 / 2 : ℝ) 1} ⊆ B₁ n ∪ ∅ := by
    filter_upwards [eventually_ge_atTop 1999] with n hn A hA
    by_contra hnot
    have hnot1 : A ∉ B₁ n := fun hB ↦ hnot (Or.inl hB)
    let _ := Classical.decRel A.Adj
    have hp_close := hp_close_of_not_B1 n hn A hnot1
    have hp_ge : (1 / 2 : ℝ) ≤ estBlockProbMatrix A (gHat n A) 0 0 := by
      linarith [(abs_le.mp hp_close).1]
    have hp_le : estBlockProbMatrix A (gHat n A) 0 0 ≤ 1 :=
      (((isBlockProbMatrix_iff _).mp (isBlockProbMatrix_estBlockProbMatrix A (gHat n A))).2
        0 0).2
    exact hA ⟨hp_ge, hp_le⟩
  have hnot_Icc_zero : Tendsto
      (fun n ↦ (sbmMeasure (gAlt n) G_dense isBlockProbMatrix_G_dense).real
        {A | let _ := Classical.decRel A.Adj
          estBlockProbMatrix A (gHat n A) 0 0 ∉ Set.Icc (1 / 2 : ℝ) 1}) atTop (𝓝 0) := by
    refine tendsto_prob_subset_zero hd_not_Icc hB₁ (Eventually.of_forall fun _ ↦ by simp) hu₁
      tendsto_const_nhds
  have hIcc_one : Tendsto
      (fun n ↦ (sbmMeasure (gAlt n) G_dense isBlockProbMatrix_G_dense).real
        {A | let _ := Classical.decRel A.Adj
          estBlockProbMatrix A (gHat n A) 0 0 ∈ Set.Icc (1 / 2 : ℝ) 1}) atTop (𝓝 1) := by
    have hcompl : (fun n ↦ (sbmMeasure (gAlt n) G_dense isBlockProbMatrix_G_dense).real
        {A | let _ := Classical.decRel A.Adj
          estBlockProbMatrix A (gHat n A) 0 0 ∈ Set.Icc (1 / 2 : ℝ) 1}) =
        fun n ↦ 1 - (sbmMeasure (gAlt n) G_dense isBlockProbMatrix_G_dense).real
          {A | let _ := Classical.decRel A.Adj
            estBlockProbMatrix A (gHat n A) 0 0 ∉ Set.Icc (1 / 2 : ℝ) 1} := by
      ext n
      have hset : {A : SimpleGraph (Fin (n + 1)) |
            let _ := Classical.decRel A.Adj
            estBlockProbMatrix A (gHat n A) 0 0 ∉ Set.Icc (1 / 2 : ℝ) 1} =
          {A : SimpleGraph (Fin (n + 1)) |
            let _ := Classical.decRel A.Adj
            estBlockProbMatrix A (gHat n A) 0 0 ∈ Set.Icc (1 / 2 : ℝ) 1}ᶜ := by
        ext A; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
      rw [hset, measureReal_compl MeasurableSet.of_discrete, probReal_univ, sub_sub_cancel]
    rw [hcompl]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hnot_Icc_zero
  refine ⟨isBlockProbMatrix_G_dense, isAssortative_G_dense, G_dense_mem_Ioo,
    isBalancedPartition_gAlt,
    ⟨fun n A ↦ commonNeighborEstimator n 2 (by decide) A,
      gAlt_dense_commonNeighbor_isConsistent⟩,
    hIcc_one, htend0, ?_, fun h ↦ zero_ne_one (tendsto_nhds_unique htend0 h)⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub htend0)
    tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦
      (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
  refine Eventually.of_forall fun n ↦ ?_
  have hcompl_sub :
      ({A : SimpleGraph (Fin (n + 1)) |
          let _ := Classical.decRel A.Adj
          t ≤ smtTestStat A (gHat n A)})ᶜ ⊆
        {A : SimpleGraph (Fin (n + 1)) |
          let _ := Classical.decRel A.Adj
          smtTestStat A (gHat n A) ≤ t} :=
    fun A hA ↦ by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hA ⊢
      exact (not_le.mp hA).le
  have hcompl_eq :
      (sbmMeasure (gAlt n) G_dense isBlockProbMatrix_G_dense).real
          ({A : SimpleGraph (Fin (n + 1)) |
            let _ := Classical.decRel A.Adj
            t ≤ smtTestStat A (gHat n A)})ᶜ =
        1 - (sbmMeasure (gAlt n) G_dense isBlockProbMatrix_G_dense).real
          {A | let _ := Classical.decRel A.Adj
            t ≤ smtTestStat A (gHat n A)} := by
    rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ]
  rw [← hcompl_eq]
  exact measureReal_mono hcompl_sub

/-- Refutation of Corollary `\label{hatk}` in the dense regime (i) (`main.tex:432-437`) on
`(gAlt, G_dense)`: the SBM satisfies all standing assumptions (including existence of a consistent
estimator at the true `K = 2`), yet for every reference law `μTW`, level `α`, and sequence of
estimators `gHatSeq`, `P(K̂ = 2) → 0` and `P(K̂ = 1) → 1`. -/
theorem refutes_hatk_dense (μTW : Measure ℝ) (α : ℝ)
    (gHatSeq : ∀ n k, SimpleGraph (Fin (n + 1)) → Fin (n + 1) → Fin k) :
    IsBlockProbMatrix G_dense ∧ IsAssortative G_dense ∧
      (∀ k k', G_dense k k' ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ n, 1 ≤ n → IsBalancedPartition (1 / 2) 2 (gAlt n)) ∧
      (∃ gHat2, IsConsistentCommunityEstimator
        (fun n ↦ sbmMeasure (gAlt n) G_dense isBlockProbMatrix_G_dense)
        (fun _ ↦ 2) gAlt gHat2) ∧
      Tendsto (fun n ↦ (sbmMeasure (gAlt n) G_dense isBlockProbMatrix_G_dense).real
        {A | let _ := Classical.decRel A.Adj
          smtEstimateK μTW (fun k ↦ smtTestStat A (gHatSeq n k A)) α = 2}) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (sbmMeasure (gAlt n) G_dense isBlockProbMatrix_G_dense).real
        {A | let _ := Classical.decRel A.Adj
          smtEstimateK μTW (fun k ↦ smtTestStat A (gHatSeq n k A)) α = 1}) atTop (𝓝 1) ∧
      ¬ Tendsto (fun n ↦ (sbmMeasure (gAlt n) G_dense isBlockProbMatrix_G_dense).real
        {A | let _ := Classical.decRel A.Adj
          smtEstimateK μTW (fun k ↦ smtTestStat A (gHatSeq n k A)) α = 2}) atTop (𝓝 1) := by
  classical
  have hpow := refutes_asm_power (μTW.quantile (1 - α)) (fun n ↦ gHatSeq n 1)
  have htend1 : Tendsto (fun n ↦ (sbmMeasure (gAlt n) G_dense isBlockProbMatrix_G_dense).real
      {A | let _ := Classical.decRel A.Adj
        smtEstimateK μTW (fun k ↦ smtTestStat A (gHatSeq n k A)) α = 1}) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hpow.2.2.2.2.2.2.2.1 tendsto_const_nhds
      (Eventually.of_forall fun n ↦ measureReal_mono fun A hA ↦ ?_)
      (Eventually.of_forall fun _ ↦
        (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
    let _ := Classical.decRel A.Adj
    exact smtEstimateK_eq_one_of_le μTW _ α hA
  have htend0 : Tendsto (fun n ↦ (sbmMeasure (gAlt n) G_dense isBlockProbMatrix_G_dense).real
      {A | let _ := Classical.decRel A.Adj
        smtEstimateK μTW (fun k ↦ smtTestStat A (gHatSeq n k A)) α = 2}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub htend1)
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦ ?_)
    have hcompl_eq :
        (sbmMeasure (gAlt n) G_dense isBlockProbMatrix_G_dense).real
            ({A : SimpleGraph (Fin (n + 1)) |
              let _ := Classical.decRel A.Adj
              smtEstimateK μTW (fun k ↦ smtTestStat A (gHatSeq n k A)) α = 1})ᶜ =
          1 - (sbmMeasure (gAlt n) G_dense isBlockProbMatrix_G_dense).real
            {A | let _ := Classical.decRel A.Adj
              smtEstimateK μTW (fun k ↦ smtTestStat A (gHatSeq n k A)) α = 1} := by
      rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ]
    rw [← hcompl_eq]
    exact measureReal_mono fun A hA ↦ by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hA ⊢
      rw [hA]
      decide
  refine ⟨isBlockProbMatrix_G_dense, isAssortative_G_dense, G_dense_mem_Ioo,
    isBalancedPartition_gAlt,
    ⟨fun n A ↦ commonNeighborEstimator n 2 (by decide) A,
      gAlt_dense_commonNeighbor_isConsistent⟩,
    htend0, htend1, fun h ↦ zero_ne_one (tendsto_nhds_unique htend0 h)⟩

end Papers.arxiv_2507_15471
