module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anum Fatima, Gesine Reinert, "A Pure
   Hypothesis Test for Inhomogeneous Random Graph Models Based on a Kernelised Stein
   Discrepancy", arXiv:2505.21580 (v3), https://arxiv.org/abs/2505.21580. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2505_21580.KernelStatistic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Stein's Method, Continuous-Time Glauber Dynamics, and IRG Discrepancy Bounds

This module formalizes the inhomogeneous random graph (IRG) Stein characterization, the
continuous-time Glauber Markov generator and its stationary distribution, the semigroup solution of
the IRG Stein equation with its single-edge difference bound, and the resulting expectation and
Stein discrepancy bounds comparing general IRGs, Erdős–Rényi mixture models (ERMMs), homogeneous
Erdős–Rényi graphs, and network triangle proportions from Anum Fatima and Gesine Reinert, *A Pure
Hypothesis Test for Inhomogeneous Random Graph Models Based on a Kernelised Stein Discrepancy*
(`arXiv:2505.21580v3`).

## Main declarations

- **Mean-zero Stein operator**: `integral_irgSiteSteinOp_eq_zero`, `integral_irgSteinOp_eq_zero`.
- **Glauber Markov generator and stationary law**: `irgSiteTransitionMatrix`,
  `irgSiteTransitionMatrix_mulVec`, `irgGlauberGenerator`, `irgGlauberGenerator_mulVec`,
  `isMarkovGenerator_irgGlauberGenerator`, `isReversibleMeasure_irgGlauberGenerator`,
  `inhomogeneousWeight_vecMul_irgGlauberGenerator`,
  `inhomogeneousWeight_vecMul_exp_irgGlauberGenerator`, `eq_inhomogeneousWeight_of_vecMul_eq_zero`.
- **Semigroup Stein solution and comparison identity**: `irgSteinSolution`,
  `irgSteinOp_irgSteinSolution`, `abs_edgeDiff_irgSteinSolution_le`,
  `integral_sub_irg_eq_sum_edgeDiff`, `exists_irg_integral_sub_ne_swapped_sum_edgeDiff`.
- **IRG, ERMM, Erdős–Rényi, and triangle discrepancy bounds**: `abs_integral_sub_irg_le`,
  `sSup_abs_integral_sub_irg_le`, `steinDiscrepancy_irg_le`,
  `steinDiscrepancy_irg_maxEdgeDiffNorm_le`, `abs_integral_sub_ermm_le`,
  `abs_integral_sub_ermm_binomialRandom_le`, `triangleProportion`,
  `maxEdgeDiffNorm_triangleProportion_le`, `abs_integral_triangleProportion_sub_irg_le`.

## Source correspondence

`Paper_arXiv.tex` (`arXiv:2505.21580v3`):
- Section 3.2 (`\label{prop:stein}`, `\eqref{stein_op}`) & Section E (lines 1778–1788):
  `integral_irgSiteSteinOp_eq_zero`, `integral_irgSteinOp_eq_zero`.
- Section E (`\eqref{eq:IRG_gen}`, lines 1752–1789):
  `irgSiteTransitionMatrix`, `irgGlauberGenerator`, `isMarkovGenerator_irgGlauberGenerator`,
  `isReversibleMeasure_irgGlauberGenerator`, `inhomogeneousWeight_vecMul_irgGlauberGenerator`,
  `inhomogeneousWeight_vecMul_exp_irgGlauberGenerator`, `eq_inhomogeneousWeight_of_vecMul_eq_zero`.
- Section E (`\eqref{SE_irg}`, `\eqref{eq:opcomp}`, `\eqref{sol_gen}`,
  `\eqref{sol_SE_ERM}`, `\eqref{bound_IRG}`, `\eqref{bound_ERMM_ER}`, `\eqref{eq:boundondis}`):
  `irgSteinSolution`,
  `irgSteinOp_irgSteinSolution`, `abs_edgeDiff_irgSteinSolution_le`,
  `integral_sub_irg_eq_sum_edgeDiff`, `abs_integral_sub_irg_le`, `sSup_abs_integral_sub_irg_le`,
  `steinDiscrepancy_irg_le`, `steinDiscrepancy_irg_maxEdgeDiffNorm_le`,
  `abs_integral_sub_ermm_le`, `abs_integral_sub_ermm_binomialRandom_le`,
  `triangleProportion`, `maxEdgeDiffNorm_triangleProportion_le`,
  `abs_integral_triangleProportion_sub_irg_le`.

## Formalization Notes

In `arXiv:2505.21580v3`, Section E, `\eqref{eq:opcomp}` (line 1802), subtracting `0 = E[A_q f_h(W)]`
from `\eqref{SE_irg}` at `W` gives `(p_s - q_s)` rather than `(q_s - p_s)` because `f_h` in
`\eqref{sol_gen}` carries a leading minus sign (`exists_irg_integral_sub_ne_swapped_sum_edgeDiff`
gives a `Fin 2` counterexample; `integral_sub_irg_eq_sum_edgeDiff` proves the exact identity).
Subsequent absolute-value bounds (`\eqref{comparison_trans}`, `\eqref{bound_IRG}`) are unaffected.
-/

@[expose] public section

namespace Papers.arxiv_2505_21580

open Filter MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped ENNReal Finset Matrix Topology

section MeanZero

/-- Under `inhomogeneousRandomMeasure V p`, every single-site Glauber Stein operator
`irgSiteSteinOp p s f` has expectation zero. -/
theorem integral_irgSiteSteinOp_eq_zero {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) (s : Sym2 V) (f : SimpleGraph V → ℝ) :
    ∫ G, irgSiteSteinOp p s f G ∂(inhomogeneousRandomMeasure V p) = 0 := by
  classical
  rw [integral_inhomogeneousRandomMeasure]
  by_cases hs : s.IsDiag
  · exact Finset.sum_eq_zero fun G _ ↦ by
      rw [irgSiteSteinOp_def, setEdge_of_isDiag G hs, setEdge_of_isDiag G hs]; ring
  · set φ : SimpleGraph V → ℝ := fun G ↦ inhomogeneousWeight p G * irgSiteSteinOp p s f G
    have hinv : ∀ G : SimpleGraph V, setEdge (setEdge G s (!decide (s ∈ G.edgeSet))) s
        (!decide (s ∈ (setEdge G s (!decide (s ∈ G.edgeSet))).edgeSet)) = G := fun G ↦ by
      rw [decide_mem_edgeSet_setEdge_self G hs, Bool.not_not, setEdge_setEdge_same,
        setEdge_decide_mem_edgeSet]
    let flip : SimpleGraph V ≃ SimpleGraph V := ⟨fun G ↦ setEdge G s (!decide (s ∈ G.edgeSet)),
      fun G ↦ setEdge G s (!decide (s ∈ G.edgeSet)), hinv, hinv⟩
    have hpair : ∀ G : SimpleGraph V, φ G + φ (flip G) = 0 := fun G ↦ by
      have hw1 := inhomogeneousWeight_setEdge_true p G hs
      have hw0 := inhomogeneousWeight_setEdge_false p G hs
      have htf : φ (setEdge G s true) + φ (setEdge G s false) = 0 := by
        simp only [φ, irgSiteSteinOp_def, setEdge_setEdge_same]
        linear_combination (f (setEdge G s false) - f (setEdge G s true)) *
          ((1 - (p s : ℝ)) * hw1 - (p s : ℝ) * hw0)
      by_cases hG : s ∈ G.edgeSet
      · rw [show flip G = setEdge G s false by simp [flip, hG], ← htf, setEdge_eq_self_of_mem hG]
      · rw [show flip G = setEdge G s true by simp [flip, hG], add_comm, ← htf,
          setEdge_eq_self_of_notMem hG]
    have hdouble : 2 * ∑ G : SimpleGraph V, φ G = 0 := by
      rw [two_mul, ← Equiv.sum_comp flip φ, add_comm, Equiv.sum_comp flip φ]
      nth_rw 2 [← Equiv.sum_comp flip φ]
      rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun G _ ↦ hpair G
    linarith

/-- Under `inhomogeneousRandomMeasure V p`, the averaged Glauber Stein operator `irgSteinOp p f`
has expectation zero for every `f : SimpleGraph V → ℝ`. -/
theorem integral_irgSteinOp_eq_zero {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) (f : SimpleGraph V → ℝ) :
    ∫ G, irgSteinOp p f G ∂(inhomogeneousRandomMeasure V p) = 0 := by
  classical
  rw [integral_inhomogeneousRandomMeasure]
  simp_rw [irgSteinOp_def, mul_left_comm (inhomogeneousWeight p _), Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [← Finset.mul_sum, ← integral_inhomogeneousRandomMeasure, integral_irgSiteSteinOp_eq_zero,
    mul_zero]

end MeanZero

section GlauberGenerator

/-- Single-site Glauber resampling transition matrix at unordered pair `s`, resampling `s` to
present with probability `p s` and absent with probability `1 - p s`. -/
noncomputable def irgSiteTransitionMatrix {V : Type*} (p : Sym2 V → unitInterval)
    (s : Sym2 V) : Matrix (SimpleGraph V) (SimpleGraph V) ℝ :=
  let _ := Classical.typeDecidableEq (SimpleGraph V)
  Matrix.of fun G G' ↦ (if G' = setEdge G s true then (p s : ℝ) else 0) +
    (if G' = setEdge G s false then 1 - (p s : ℝ) else 0)

/-- Entrywise formula for `irgSiteTransitionMatrix` under `[DecidableEq (SimpleGraph V)]`. -/
theorem irgSiteTransitionMatrix_def {V : Type*} [DecidableEq (SimpleGraph V)]
    (p : Sym2 V → unitInterval) (s : Sym2 V) (G G' : SimpleGraph V) :
    irgSiteTransitionMatrix p s G G' = (if G' = setEdge G s true then (p s : ℝ) else 0) +
      (if G' = setEdge G s false then 1 - (p s : ℝ) else 0) := by
  unfold irgSiteTransitionMatrix; dsimp only [Matrix.of_apply]
  congr 1 <;> [by_cases h1 : G' = setEdge G s true; by_cases h1 : G' = setEdge G s false] <;>
    simp [h1]

/-- Action of `irgSiteTransitionMatrix p s` on any observable `f : SimpleGraph V → ℝ`. -/
@[simp]
theorem irgSiteTransitionMatrix_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (s : Sym2 V) (f : SimpleGraph V → ℝ) (G : SimpleGraph V) :
    (irgSiteTransitionMatrix p s *ᵥ f) G =
      (p s : ℝ) * f (setEdge G s true) + (1 - (p s : ℝ)) * f (setEdge G s false) := by
  let _ := Classical.typeDecidableEq (SimpleGraph V)
  simp only [Matrix.mulVec, dotProduct]
  simp_rw [irgSiteTransitionMatrix_def, add_mul, Finset.sum_add_distrib]; simp

private lemma isStochasticMatrix_irgSiteTransitionMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (s : Sym2 V) :
    IsStochasticMatrix (irgSiteTransitionMatrix p s) := by
  let _ := Classical.typeDecidableEq (SimpleGraph V)
  refine (isStochasticMatrix_iff _).mpr ⟨fun G G' ↦ ?_, fun G ↦ ?_⟩
  · rw [irgSiteTransitionMatrix_def]
    exact add_nonneg (by split_ifs; exacts [(p s).2.1, le_rfl])
      (by split_ifs; exacts [sub_nonneg.mpr (p s).2.2, le_rfl])
  · have h := irgSiteTransitionMatrix_mulVec p s (fun _ ↦ (1 : ℝ)) G
    simp only [Matrix.mulVec, dotProduct, mul_one] at h; linarith

private lemma isReversibleMeasure_irgSiteTransitionMatrix {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) {s : Sym2 V} (hs : ¬ s.IsDiag) :
    IsReversibleMeasure (irgSiteTransitionMatrix p s) (inhomogeneousWeight p) := by
  classical
  let _ := Classical.typeDecidableEq (SimpleGraph V)
  intro G G'
  by_cases hEq : G = G'
  · subst hEq; rfl
  · rw [irgSiteTransitionMatrix_def, irgSiteTransitionMatrix_def]
    by_cases hreach : G' = setEdge G s true ∨ G' = setEdge G s false
    · have hne_tf : setEdge G s true ≠ setEdge G s false := fun hc ↦ by
        have hmem := (mem_edgeSet_setEdge_true G hs).mpr (.inl rfl)
        rw [hc, mem_edgeSet_setEdge_false] at hmem; exact hmem.2 rfl
      have hw1 := inhomogeneousWeight_setEdge_true p G hs
      rcases hreach with rfl | rfl
      · have hG0 : G = setEdge G s false := by
          by_cases hm : s ∈ G.edgeSet
          · exact (hEq (setEdge_eq_self_of_mem hm).symm).elim
          · exact (setEdge_eq_self_of_notMem hm).symm
        simp only [setEdge_setEdge_same, eq_true hG0, ↓reduceIte, hne_tf, hEq, zero_add, add_zero]
        nth_rw 1 [hG0]; linear_combination -hw1
      · have hG1 : G = setEdge G s true := by
          by_cases hm : s ∈ G.edgeSet
          · exact (setEdge_eq_self_of_mem hm).symm
          · exact (hEq (setEdge_eq_self_of_notMem hm).symm).elim
        simp only [setEdge_setEdge_same, eq_true hG1, ↓reduceIte, hne_tf.symm, hEq, zero_add,
          add_zero]
        nth_rw 1 [hG1]; linear_combination hw1
    · rcases not_or.mp hreach with ⟨hr1, hr0⟩
      have hrev : ∀ b : Bool, G ≠ setEdge G' s b := fun b hb ↦ by
        have hG' : G' = setEdge G s (decide (s ∈ G'.edgeSet)) := by
          rw [hb, setEdge_setEdge_same, setEdge_decide_mem_edgeSet]
        cases hdec : decide (s ∈ G'.edgeSet) <;> rw [hdec] at hG'
        · exact hr0 hG'
        · exact hr1 hG'
      simp [hr1, hr0, hrev true, hrev false]

/-- Continuous-time Glauber Markov generator matrix `Q` on `SimpleGraph V` whose action on
observables equals `irgSteinOp p`. -/
noncomputable def irgGlauberGenerator {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) : Matrix (SimpleGraph V) (SimpleGraph V) ℝ :=
  let _ := Classical.decEq V
  let _ := Classical.typeDecidableEq (SimpleGraph V)
  ((Fintype.card V).choose 2 : ℝ)⁻¹ • ∑ s ∈ nonDiagSym2Finset V, (irgSiteTransitionMatrix p s - 1)

/-- Explicit sum-over-sites matrix representation of `irgGlauberGenerator`. -/
theorem irgGlauberGenerator_def {V : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq (SimpleGraph V)] (p : Sym2 V → unitInterval) :
    irgGlauberGenerator p = ((Fintype.card V).choose 2 : ℝ)⁻¹ •
      ∑ s ∈ nonDiagSym2Finset V, (irgSiteTransitionMatrix p s - 1) := by
  unfold irgGlauberGenerator; ext G G'
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.sub_apply, smul_eq_mul]
  congr 1
  rw [show @nonDiagSym2Finset V _ (Classical.decEq V) = nonDiagSym2Finset V by ext e; simp]
  exact Finset.sum_congr rfl fun _ _ ↦ by by_cases hEq : G = G' <;> simp [Matrix.one_apply, hEq]

/-- Matrix-vector action of `irgGlauberGenerator p` coincides with `irgSteinOp p`. -/
@[simp]
theorem irgGlauberGenerator_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (f : SimpleGraph V → ℝ) (G : SimpleGraph V) :
    (irgGlauberGenerator p *ᵥ f) G = irgSteinOp p f G := by
  let _ := Classical.typeDecidableEq (SimpleGraph V)
  rw [irgGlauberGenerator_def, irgSteinOp_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    Matrix.sum_mulVec, Finset.sum_apply]
  congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, irgSiteTransitionMatrix_mulVec,
    irgSiteSteinOp_def]; ring

private lemma isMarkovGenerator_sub_one_of_isStochasticMatrix {S : Type*} [Fintype S]
    [DecidableEq S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) :
    (P - 1).IsMarkovGenerator :=
  Matrix.isMarkovGenerator_iff.mpr
    ⟨Matrix.isMetzler_iff.mpr fun i j hij ↦ by simp [Matrix.one_apply_ne hij, hP.nonneg i j],
      fun i ↦ by simp [Finset.sum_sub_distrib, hP.row_sum i, Matrix.one_apply]⟩

/-- `irgGlauberGenerator p` is a conservative Markov generator (Metzler with zero row sums). -/
theorem isMarkovGenerator_irgGlauberGenerator {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) : (irgGlauberGenerator p).IsMarkovGenerator := by
  let _ := Classical.typeDecidableEq (SimpleGraph V)
  rw [irgGlauberGenerator_def]
  refine (Finset.sum_induction _ Matrix.IsMarkovGenerator (fun _ _ h₁ h₂ ↦ h₁.add h₂)
    Matrix.isMarkovGenerator_zero fun s _ ↦ ?_).smul (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact isMarkovGenerator_sub_one_of_isStochasticMatrix
    (isStochasticMatrix_irgSiteTransitionMatrix p s)

/-- Detailed balance of `irgGlauberGenerator p` with respect to
`SimpleGraph.inhomogeneousWeight p`. -/
theorem isReversibleMeasure_irgGlauberGenerator {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) :
    IsReversibleMeasure (irgGlauberGenerator p) (inhomogeneousWeight p) := by
  let _ := Classical.decEq V
  let _ := Classical.typeDecidableEq (SimpleGraph V)
  intro G G'; rw [irgGlauberGenerator_def]
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.sub_apply, smul_eq_mul,
    mul_left_comm (inhomogeneousWeight p _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  congr 1
  have hrev := isReversibleMeasure_irgSiteTransitionMatrix p (mem_nonDiagSym2Finset_iff.mp hs) G G'
  by_cases hEq : G = G'
  · subst hEq; rfl
  · simp only [Matrix.one_apply_ne hEq, Matrix.one_apply_ne (Ne.symm hEq), sub_zero]; exact hrev

/-- `SimpleGraph.inhomogeneousWeight p` is an infinitesimal stationary measure for the Glauber
Markov generator: `inhomogeneousWeight p ᵥ* irgGlauberGenerator p = 0`. -/
theorem inhomogeneousWeight_vecMul_irgGlauberGenerator {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) : inhomogeneousWeight p ᵥ* irgGlauberGenerator p = 0 := by
  ext G'; simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
  calc ∑ G : SimpleGraph V, inhomogeneousWeight p G * irgGlauberGenerator p G G'
      = ∑ G : SimpleGraph V, inhomogeneousWeight p G' * irgGlauberGenerator p G' G :=
        Finset.sum_congr rfl fun G _ ↦ isReversibleMeasure_irgGlauberGenerator p G G'
    _ = inhomogeneousWeight p G' * ∑ G : SimpleGraph V, irgGlauberGenerator p G' G :=
        (Finset.mul_sum _ _ _).symm
    _ = 0 := by rw [(isMarkovGenerator_irgGlauberGenerator p).row_sum G', mul_zero]

/-- Stationarity of `SimpleGraph.inhomogeneousWeight p` under the continuous-time Glauber
transition semigroup `NormedSpace.exp (t • irgGlauberGenerator p)` for all `t : ℝ`. -/
theorem inhomogeneousWeight_vecMul_exp_irgGlauberGenerator {V : Type*} [Fintype V]
    [DecidableEq V] [DecidableEq (SimpleGraph V)] (p : Sym2 V → unitInterval) (t : ℝ) :
    inhomogeneousWeight p ᵥ* NormedSpace.exp (t • irgGlauberGenerator p) =
      inhomogeneousWeight p :=
  Matrix.vecMul_exp_smul_eq_self_of_vecMul_eq_zero
    (inhomogeneousWeight_vecMul_irgGlauberGenerator p) t

end GlauberGenerator

section SteinSolution

private lemma uniformizedChain_irgGlauberGenerator_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq (SimpleGraph V)] (p : Sym2 V → unitInterval) (hV : 2 ≤ Fintype.card V)
    (g : SimpleGraph V → ℝ) (G : SimpleGraph V) :
    (Matrix.uniformizedChain (irgGlauberGenerator p) 1 *ᵥ g) G =
      ((Fintype.card V).choose 2 : ℝ)⁻¹ *
        ∑ r ∈ nonDiagSym2Finset V, (irgSiteTransitionMatrix p r *ᵥ g) G := by
  have hN : ((Fintype.card V).choose 2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hV).ne'
  rw [Matrix.uniformizedChain_def, inv_one, one_smul, Matrix.add_mulVec, Matrix.one_mulVec,
    Pi.add_apply, irgGlauberGenerator_mulVec, irgSteinOp_def]
  have hsum : ∑ r ∈ nonDiagSym2Finset V, irgSiteSteinOp p r g G =
      (∑ r ∈ nonDiagSym2Finset V, (irgSiteTransitionMatrix p r *ᵥ g) G) -
        ((Fintype.card V).choose 2 : ℝ) * g G := by
    rw [← card_nonDiagSym2Finset V, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [irgSiteSteinOp_def, irgSiteTransitionMatrix_mulVec]; ring
  rw [hsum, mul_sub, ← mul_assoc, inv_mul_cancel₀ hN, one_mul]; ring

private lemma edgeDiffNorm_uniformizedChain_pow_le {V : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq (SimpleGraph V)] (p : Sym2 V → unitInterval) {s : Sym2 V} (hs : ¬ s.IsDiag)
    (h : SimpleGraph V → ℝ) (n : ℕ) :
    edgeDiffNorm s ((Matrix.uniformizedChain (irgGlauberGenerator p) 1 ^ n) *ᵥ h) ≤
      (1 - ((Fintype.card V).choose 2 : ℝ)⁻¹) ^ n * edgeDiffNorm s h := by
  have hs_mem : s ∈ nonDiagSym2Finset V := mem_nonDiagSym2Finset_iff.mpr hs
  have hpos_nat : 0 < (Fintype.card V).choose 2 := by
    rw [← card_nonDiagSym2Finset V]; exact Finset.card_pos.mpr ⟨s, hs_mem⟩
  have hV : 2 ≤ Fintype.card V := by
    by_contra hlt; exact (Nat.choose_eq_zero_of_lt (not_le.mp hlt) ▸ hpos_nat).false
  set N : ℝ := ((Fintype.card V).choose 2 : ℝ)
  have hN_ge : 1 ≤ N := Nat.one_le_cast.mpr hpos_nat
  have hN_pos : 0 < N := by linarith
  have hstep : ∀ g : SimpleGraph V → ℝ,
      edgeDiffNorm s (Matrix.uniformizedChain (irgGlauberGenerator p) 1 *ᵥ g) ≤
        (1 - N⁻¹) * edgeDiffNorm s g := fun g ↦ by
    rw [edgeDiffNorm_le_iff]; intro G
    rw [edgeDiff_def, uniformizedChain_irgGlauberGenerator_mulVec p hV,
      uniformizedChain_irgGlauberGenerator_mulVec p hV, ← mul_sub, ← Finset.sum_sub_distrib,
      ← Finset.add_sum_erase _ _ hs_mem,
      show (irgSiteTransitionMatrix p s *ᵥ g) (setEdge G s true) -
        (irgSiteTransitionMatrix p s *ᵥ g) (setEdge G s false) = 0 by simp [setEdge_setEdge_same],
      zero_add, abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
    have hterm : ∀ r ∈ (nonDiagSym2Finset V).erase s,
        |(irgSiteTransitionMatrix p r *ᵥ g) (setEdge G s true) -
          (irgSiteTransitionMatrix p r *ᵥ g) (setEdge G s false)| ≤ edgeDiffNorm s g :=
      fun r hr ↦ by
        have hne : s ≠ r := (Finset.mem_erase.mp hr).1.symm
        rw [show (irgSiteTransitionMatrix p r *ᵥ g) (setEdge G s true) -
            (irgSiteTransitionMatrix p r *ᵥ g) (setEdge G s false) =
            (p r : ℝ) * edgeDiff s g (setEdge G r true) +
              (1 - (p r : ℝ)) * edgeDiff s g (setEdge G r false) by
          simp only [irgSiteTransitionMatrix_mulVec, setEdge_comm _ hne, edgeDiff_def]; ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (p r).2.1, abs_mul, abs_of_nonneg (sub_nonneg.mpr (p r).2.2)]
        linarith [mul_le_mul_of_nonneg_left (abs_edgeDiff_le_edgeDiffNorm s g (setEdge G r true))
          (p r).2.1, mul_le_mul_of_nonneg_left (abs_edgeDiff_le_edgeDiffNorm s g
          (setEdge G r false)) (sub_nonneg.mpr (p r).2.2)]
    have hcard_er : (((nonDiagSym2Finset V).erase s).card : ℝ) = N - 1 := by
      rw [Finset.card_erase_of_mem hs_mem, card_nonDiagSym2Finset, Nat.cast_sub hpos_nat,
        Nat.cast_one]
    calc N⁻¹ * |∑ r ∈ (nonDiagSym2Finset V).erase s,
            ((irgSiteTransitionMatrix p r *ᵥ g) (setEdge G s true) -
              (irgSiteTransitionMatrix p r *ᵥ g) (setEdge G s false))|
        ≤ N⁻¹ * ∑ _r ∈ (nonDiagSym2Finset V).erase s, edgeDiffNorm s g :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum hterm)) (inv_nonneg.mpr hN_pos.le)
      _ = (1 - N⁻¹) * edgeDiffNorm s g := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_er, ← mul_assoc, mul_sub,
            inv_mul_cancel₀ hN_pos.ne', mul_one]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ', mul_assoc]
    exact (hstep _).trans
      (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (inv_le_one_of_one_le₀ hN_ge)))

private lemma abs_edgeDiff_exp_irgGlauberGenerator_le {V : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq (SimpleGraph V)] (p : Sym2 V → unitInterval) {s : Sym2 V} (hs : ¬ s.IsDiag)
    (h : SimpleGraph V → ℝ) {t : ℝ} (ht : 0 ≤ t) (G : SimpleGraph V) :
    |edgeDiff s (NormedSpace.exp (t • irgGlauberGenerator p) *ᵥ h) G| ≤
      Real.exp (-(((Fintype.card V).choose 2 : ℝ)⁻¹ * t)) * edgeDiffNorm s h := by
  set N : ℝ := ((Fintype.card V).choose 2 : ℝ)
  let ev : Matrix (SimpleGraph V) (SimpleGraph V) ℝ →+ ℝ :=
    { toFun := fun M ↦ edgeDiff s (M *ᵥ h) G, map_zero' := by simp [edgeDiff_def],
      map_add' := fun M₁ M₂ ↦ by simp only [Matrix.add_mulVec]; exact edgeDiff_add s _ _ G }
  have hcont : Continuous ev := by
    refine Continuous.sub ?_ ?_ <;>
      exact continuous_finsetSum _ fun G' _ ↦ (continuous_apply_apply _ G').mul continuous_const
  have ha : HasSum (fun n : ℕ ↦ Real.exp (-t) * (t ^ n / (n.factorial : ℝ)) *
        edgeDiff s ((Matrix.uniformizedChain (irgGlauberGenerator p) 1 ^ n) *ᵥ h) G)
      (edgeDiff s (NormedSpace.exp (t • irgGlauberGenerator p) *ᵥ h) G) :=
    ((Matrix.hasSum_exp_smul_uniformizedChain (irgGlauberGenerator p) one_ne_zero t).map
      ev hcont).congr_fun fun n ↦ by
      dsimp [ev]; rw [Matrix.smul_mulVec, one_mul]; exact (edgeDiff_smul s _ _ G).symm
  have hb : HasSum (fun n : ℕ ↦ Real.exp (-t) * (t ^ n / (n.factorial : ℝ)) *
        ((1 - N⁻¹) ^ n * edgeDiffNorm s h)) (Real.exp (-(N⁻¹ * t)) * edgeDiffNorm s h) := by
    have h1 := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((1 - N⁻¹) * t)).mul_left
      (Real.exp (-t))).mul_right (edgeDiffNorm s h)
    rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, show -t + (1 - N⁻¹) * t = -(N⁻¹ * t) by ring] at h1
    exact h1.congr_fun fun n ↦ by simp only [smul_eq_mul, mul_pow]; ring
  have hbd : ∀ n : ℕ, |Real.exp (-t) * (t ^ n / (n.factorial : ℝ)) *
        edgeDiff s ((Matrix.uniformizedChain (irgGlauberGenerator p) 1 ^ n) *ᵥ h) G| ≤
        Real.exp (-t) * (t ^ n / (n.factorial : ℝ)) * ((1 - N⁻¹) ^ n * edgeDiffNorm s h) :=
    fun n ↦ by
      have hw : 0 ≤ Real.exp (-t) * (t ^ n / (n.factorial : ℝ)) :=
        mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg ht n) (Nat.cast_nonneg _))
      rw [abs_mul, abs_of_nonneg hw]
      exact mul_le_mul_of_nonneg_left ((abs_edgeDiff_le_edgeDiffNorm s _ G).trans
        (edgeDiffNorm_uniformizedChain_pow_le p hs h n)) hw
  exact abs_le.mpr ⟨hasSum_le (fun n ↦ (abs_le.mp (hbd n)).1) hb.neg ha,
    hasSum_le (fun n ↦ (abs_le.mp (hbd n)).2) ha hb⟩

private lemma abs_sub_setEdge_le_edgeDiffNorm {V : Type*} [Finite V]
    (u : SimpleGraph V → ℝ) (s : Sym2 V) (H : SimpleGraph V) (b : Bool) :
    |u (setEdge H s b) - u H| ≤ edgeDiffNorm s u := by
  classical
  nth_rw 2 [(setEdge_decide_mem_edgeSet H s).symm]
  cases b <;> cases decide (s ∈ H.edgeSet)
  · simp [edgeDiffNorm_nonneg]
  · simpa [edgeDiff_def, abs_sub_comm] using abs_edgeDiff_le_edgeDiffNorm s u H
  · simpa [edgeDiff_def] using abs_edgeDiff_le_edgeDiffNorm s u H
  · simp [edgeDiffNorm_nonneg]

private lemma abs_sub_le_sum_edgeDiffNorm {V : Type*} [Fintype V] [DecidableEq V]
    (u : SimpleGraph V → ℝ) (G X : SimpleGraph V) :
    |u G - u X| ≤ ∑ s ∈ nonDiagSym2Finset V, edgeDiffNorm s u := by
  classical
  let diffSet : SimpleGraph V → Finset (Sym2 V) := fun H ↦
    (nonDiagSym2Finset V).filter fun e ↦ decide (e ∈ G.edgeSet) ≠ decide (e ∈ H.edgeSet)
  suffices ∀ n : ℕ, ∀ H : SimpleGraph V, (diffSet H).card = n →
      |u G - u H| ≤ ∑ s ∈ diffSet H, edgeDiffNorm s u from
    (this _ X rfl).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun s _ _ ↦ edgeDiffNorm_nonneg s u)
  intro n; induction n with
  | zero =>
    intro H h0
    have hEq : G = H := by
      rw [← edgeSet_inj]; ext e
      by_cases hd : e.IsDiag
      · exact iff_of_false (fun h ↦ G.not_isDiag_of_mem_edgeSet h hd)
          (fun h ↦ H.not_isDiag_of_mem_edgeSet h hd)
      · simpa [diffSet, hd] using (Finset.card_eq_zero.mp h0 ▸ Finset.notMem_empty e :
          e ∉ diffSet H)
    subst hEq; simp [Finset.card_eq_zero.mp h0]
  | succ k ih =>
    intro H hk
    obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < (diffSet H).card)
    have hs_nd : ¬ Sym2.IsDiag s := mem_nonDiagSym2Finset_iff.mp (Finset.mem_filter.mp hs).1
    set H' := setEdge H s (decide (s ∈ G.edgeSet))
    have hdiff_eq : diffSet H' = (diffSet H).erase s := by
      ext e; simp only [diffSet, Finset.mem_filter, Finset.mem_erase]
      by_cases hes : e = s
      · subst hes; simp [H', decide_mem_edgeSet_setEdge_self H hs_nd]
      · simp [H', hes, mem_edgeSet_setEdge_of_ne H hes]
    rw [← Finset.add_sum_erase _ _ hs, ← hdiff_eq]
    calc |u G - u H| ≤ |u G - u H'| + |u H' - u H| := by
            simpa [sub_add_sub_cancel] using abs_add_le (u G - u H') (u H' - u H)
      _ ≤ edgeDiffNorm s u + ∑ r ∈ diffSet H', edgeDiffNorm r u := by
            linarith [ih H' (by rw [hdiff_eq, Finset.card_erase_of_mem hs, hk]; rfl),
              abs_sub_setEdge_le_edgeDiffNorm u s H (decide (s ∈ G.edgeSet))]

private lemma subsingleton_simpleGraph_of_card_lt_two {V : Type*} [Fintype V]
    (hV : Fintype.card V < 2) : Subsingleton (SimpleGraph V) := by
  have _ : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  exact ⟨fun G₁ G₂ ↦ by ext u v; cases Subsingleton.elim u v; simp⟩

private lemma abs_exp_irgGlauberGenerator_sub_integral_le {V : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq (SimpleGraph V)] (p : Sym2 V → unitInterval) (h : SimpleGraph V → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (G : SimpleGraph V) :
    |(NormedSpace.exp (t • irgGlauberGenerator p) *ᵥ h) G -
        ∫ X, h X ∂(inhomogeneousRandomMeasure V p)| ≤
      (∑ s ∈ nonDiagSym2Finset V, edgeDiffNorm s h) *
        Real.exp (-(((Fintype.card V).choose 2 : ℝ)⁻¹ * t)) := by
  set u := NormedSpace.exp (t • irgGlauberGenerator p) *ᵥ h
  have hstat : ∫ X, h X ∂(inhomogeneousRandomMeasure V p) =
      ∑ X : SimpleGraph V, inhomogeneousWeight p X * u X := by
    rw [integral_inhomogeneousRandomMeasure]
    change inhomogeneousWeight p ⬝ᵥ h = inhomogeneousWeight p ⬝ᵥ u
    rw [Matrix.dotProduct_mulVec, inhomogeneousWeight_vecMul_exp_irgGlauberGenerator p t]
  have huG : u G = ∑ X : SimpleGraph V, inhomogeneousWeight p X * u G := by
    rw [← Finset.sum_mul, sum_inhomogeneousWeight_eq_one, one_mul]
  have hpt : ∀ X : SimpleGraph V, |u G - u X| ≤ (∑ s ∈ nonDiagSym2Finset V, edgeDiffNorm s h) *
      Real.exp (-(((Fintype.card V).choose 2 : ℝ)⁻¹ * t)) := fun X ↦ by
    refine (abs_sub_le_sum_edgeDiffNorm u G X).trans ?_
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun s hs ↦ ?_
    rw [mul_comm, edgeDiffNorm_le_iff]
    exact abs_edgeDiff_exp_irgGlauberGenerator_le p (mem_nonDiagSym2Finset_iff.mp hs) h ht
  calc |u G - ∫ X, h X ∂(inhomogeneousRandomMeasure V p)|
      = |∑ X : SimpleGraph V, inhomogeneousWeight p X * (u G - u X)| := by
          rw [hstat]; nth_rw 1 [huG]; simp_rw [← Finset.sum_sub_distrib, mul_sub]
    _ ≤ ∑ X : SimpleGraph V, inhomogeneousWeight p X * |u G - u X| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun X _ ↦ by
          rw [abs_mul, abs_of_nonneg (inhomogeneousWeight_nonneg p X)])
    _ ≤ ∑ X : SimpleGraph V, inhomogeneousWeight p X *
          ((∑ s ∈ nonDiagSym2Finset V, edgeDiffNorm s h) *
            Real.exp (-(((Fintype.card V).choose 2 : ℝ)⁻¹ * t))) :=
        Finset.sum_le_sum fun X _ ↦
          mul_le_mul_of_nonneg_left (hpt X) (inhomogeneousWeight_nonneg p X)
    _ = (∑ s ∈ nonDiagSym2Finset V, edgeDiffNorm s h) *
          Real.exp (-(((Fintype.card V).choose 2 : ℝ)⁻¹ * t)) := by
        rw [← Finset.sum_mul, sum_inhomogeneousWeight_eq_one, one_mul]

private lemma integrableOn_exp_irgGlauberGenerator_sub {V : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq (SimpleGraph V)] (p : Sym2 V → unitInterval) (h : SimpleGraph V → ℝ)
    (G : SimpleGraph V) :
    IntegrableOn (fun t : ℝ ↦ (NormedSpace.exp (t • irgGlauberGenerator p) *ᵥ h) G -
      ∫ X, h X ∂(inhomogeneousRandomMeasure V p)) (Set.Ioi 0) := by
  by_cases hV : 2 ≤ Fintype.card V
  · have ha_neg : -(((Fintype.card V).choose 2 : ℝ)⁻¹) < 0 :=
      neg_lt_zero.mpr (inv_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos hV)))
    have hcont : Continuous (fun t : ℝ ↦ (NormedSpace.exp (t • irgGlauberGenerator p) *ᵥ h) G -
        ∫ X, h X ∂(inhomogeneousRandomMeasure V p)) :=
      (continuous_finsetSum _ fun G' _ ↦
        ((continuous_apply_apply G G').comp (Matrix.continuous_exp_smul _)).mul
          continuous_const).sub continuous_const
    refine ((integrableOn_exp_mul_Ioi ha_neg 0).const_mul
      (∑ s ∈ nonDiagSym2Finset V, edgeDiffNorm s h)).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, neg_mul]
    exact abs_exp_irgGlauberGenerator_sub_integral_le p h (Set.mem_Ioi.mp ht).le G
  · have _ := subsingleton_simpleGraph_of_card_lt_two (not_le.mp hV)
    rw [show (fun t : ℝ ↦ (NormedSpace.exp (t • irgGlauberGenerator p) *ᵥ h) G -
        ∫ X, h X ∂(inhomogeneousRandomMeasure V p)) = 0 by
      ext t; rw [show h = fun _ ↦ h G from funext fun X ↦ congrArg h (Subsingleton.elim X G),
        integral_const]
      simp [Matrix.mulVec, dotProduct, ← Finset.sum_mul,
        Matrix.sum_exp_smul_row_eq_one (isMarkovGenerator_irgGlauberGenerator p).row_sum t G]]
    exact integrableOn_zero

private lemma tendsto_exp_irgGlauberGenerator_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq (SimpleGraph V)] (p : Sym2 V → unitInterval) (h : SimpleGraph V → ℝ)
    (G : SimpleGraph V) :
    Tendsto (fun t : ℝ ↦ (NormedSpace.exp (t • irgGlauberGenerator p) *ᵥ h) G) atTop
      (𝓝 (∫ X, h X ∂(inhomogeneousRandomMeasure V p))) := by
  rw [← tendsto_sub_nhds_zero_iff]
  by_cases hV : 2 ≤ Fintype.card V
  · have hN_pos : 0 < ((Fintype.card V).choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hV)
    have hlim : Tendsto (fun t : ℝ ↦ (∑ s ∈ nonDiagSym2Finset V, edgeDiffNorm s h) *
        Real.exp (-(((Fintype.card V).choose 2 : ℝ)⁻¹ * t))) atTop (𝓝 0) := by
      simpa using ((Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
        (Filter.tendsto_id.const_mul_atTop (inv_pos.mpr hN_pos)))).const_mul
          (∑ s ∈ nonDiagSym2Finset V, edgeDiffNorm s h))
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [Filter.Ici_mem_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs]; exact abs_exp_irgGlauberGenerator_sub_integral_le p h ht G
  · have _ := subsingleton_simpleGraph_of_card_lt_two (not_le.mp hV)
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun t ↦ ?_)
    rw [show h = fun _ ↦ h G from funext fun X ↦ congrArg h (Subsingleton.elim X G), integral_const]
    simp [Matrix.mulVec, dotProduct, ← Finset.sum_mul,
      Matrix.sum_exp_smul_row_eq_one (isMarkovGenerator_irgGlauberGenerator p).row_sum t G]

/-- Uniqueness of the stationary probability distribution of `irgGlauberGenerator p`: any signed
weight `π : SimpleGraph V → ℝ` satisfying `π ᵥ* irgGlauberGenerator p = 0` and `∑ G, π G = 1`
equals `SimpleGraph.inhomogeneousWeight p`. -/
theorem eq_inhomogeneousWeight_of_vecMul_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {p : Sym2 V → unitInterval} {π : SimpleGraph V → ℝ}
    (hstat : π ᵥ* irgGlauberGenerator p = 0) (hsum : ∑ G : SimpleGraph V, π G = 1) :
    π = inhomogeneousWeight p := by
  let _ := Classical.typeDecidableEq (SimpleGraph V)
  ext G₀
  let ind : SimpleGraph V → ℝ := fun G ↦ if G = G₀ then 1 else 0
  have hconst : ∀ t : ℝ, ∑ G : SimpleGraph V,
      π G * (NormedSpace.exp (t • irgGlauberGenerator p) *ᵥ ind) G = π G₀ := fun t ↦ by
    change π ⬝ᵥ (NormedSpace.exp (t • irgGlauberGenerator p) *ᵥ ind) = π G₀
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_exp_smul_eq_self_of_vecMul_eq_zero hstat t]
    simp [dotProduct, ind]
  have htend_sum : ∀ S : Finset (SimpleGraph V), Tendsto (fun t : ℝ ↦
      ∑ G ∈ S, π G * (NormedSpace.exp (t • irgGlauberGenerator p) *ᵥ ind) G) atTop
      (𝓝 (∑ G ∈ S, π G * ∫ X, ind X ∂(inhomogeneousRandomMeasure V p))) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((tendsto_exp_irgGlauberGenerator_mulVec p ind a).const_mul (π a)).add ih
  have htend := htend_sum Finset.univ
  rw [show ∑ G : SimpleGraph V, π G * ∫ X, ind X ∂(inhomogeneousRandomMeasure V p) =
      inhomogeneousWeight p G₀ by
    rw [← Finset.sum_mul, hsum, one_mul, integral_inhomogeneousRandomMeasure]; simp [ind]] at htend
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun t ↦ (hconst t).symm) htend

/-- Continuous-time semigroup solution
`f_h(G) = -∫_{t > 0} ((exp(t Q) h)(G) - E_p[h]) dt` of the IRG Stein equation. -/
noncomputable def irgSteinSolution {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) (h : SimpleGraph V → ℝ) (G : SimpleGraph V) : ℝ := by
  let _ := Classical.decEq V
  let _ := Classical.typeDecidableEq (SimpleGraph V)
  exact -(∫ t in Set.Ioi (0 : ℝ),
    ((NormedSpace.exp (t • irgGlauberGenerator p) *ᵥ h) G -
      ∫ X, h X ∂(inhomogeneousRandomMeasure V p)))

/-- `irgSteinSolution p h` solves the IRG Stein equation:
`irgSteinOp p (irgSteinSolution p h) G = h G - ∫ X, h X ∂(inhomogeneousRandomMeasure V p)`. -/
theorem irgSteinOp_irgSteinSolution {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) (h : SimpleGraph V → ℝ) (G : SimpleGraph V) :
    irgSteinOp p (irgSteinSolution p h) G =
      h G - ∫ X, h X ∂(inhomogeneousRandomMeasure V p) := by
  let _ := Classical.decEq V
  let _ := Classical.typeDecidableEq (SimpleGraph V)
  set Q := irgGlauberGenerator p
  set c := ∫ X, h X ∂(inhomogeneousRandomMeasure V p)
  set φ : SimpleGraph V → ℝ → ℝ := fun G' t ↦ (NormedSpace.exp (t • Q) *ᵥ h) G' - c
  have hsol : ∀ G' : SimpleGraph V, irgSteinSolution p h G' = -∫ t in Set.Ioi (0 : ℝ), φ G' t :=
    fun _ ↦ by unfold irgSteinSolution; rfl
  rw [← irgGlauberGenerator_mulVec]; simp only [Matrix.mulVec, dotProduct]
  have hpull : ∑ G' : SimpleGraph V, Q G G' * irgSteinSolution p h G' =
      -∫ t in Set.Ioi (0 : ℝ), ∑ G' : SimpleGraph V, Q G G' * φ G' t := by
    simp_rw [hsol, mul_neg, Finset.sum_neg_distrib]; congr 1
    rw [integral_finsetSum _ fun G' _ ↦
      (integrableOn_exp_irgGlauberGenerator_sub p h G').const_mul (Q G G')]
    exact Finset.sum_congr rfl fun G' _ ↦ (integral_const_mul (Q G G') _).symm
  have hsum_eq : ∀ t : ℝ,
      ∑ G' : SimpleGraph V, Q G G' * φ G' t = ((Q * NormedSpace.exp (t • Q)) *ᵥ h) G := fun t ↦ by
    change (Q *ᵥ (NormedSpace.exp (t • Q) *ᵥ h - fun _ ↦ c)) G = _
    rw [Matrix.mulVec_sub, (isMarkovGenerator_irgGlauberGenerator p).mulVec_const c,
      sub_zero, Matrix.mulVec_mulVec]
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt (fun u : ℝ ↦ (NormedSpace.exp (u • Q) *ᵥ h) G)
      (((Q * NormedSpace.exp (t • Q)) *ᵥ h) G) t := fun t _ ↦ by
    simp only [Matrix.mulVec, dotProduct]
    refine HasDerivAt.fun_sum fun G' _ ↦ ?_
    have hd : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • Q) G G')
        ((Q * NormedSpace.exp (t • Q)) G G') t :=
      HasFDerivAtFilter.of_isLittleOTVS
        (((Matrix.hasDerivAt_exp_smul_left Q t).isLittleOTVS.proj G).proj G')
    exact hd.mul_const (h G')
  have hint : IntegrableOn (fun t : ℝ ↦ ((Q * NormedSpace.exp (t • Q)) *ᵥ h) G) (Set.Ioi 0) := by
    simp_rw [← hsum_eq]
    exact integrable_finsetSum _ fun G' _ ↦
      (integrableOn_exp_irgGlauberGenerator_sub p h G').const_mul (Q G G')
  rw [hpull]; simp_rw [hsum_eq]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint
    (tendsto_exp_irgGlauberGenerator_mulVec p h G),
    show (NormedSpace.exp ((0 : ℝ) • Q) *ᵥ h) G = h G by simp]; ring

/-- Uniform single-edge difference bound for the IRG Stein solution:
`|edgeDiff s (irgSteinSolution p h) G| ≤ edgeDiffNorm s h * ((Fintype.card V).choose 2 : ℝ)`. -/
theorem abs_edgeDiff_irgSteinSolution_le {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) (s : Sym2 V) (h : SimpleGraph V → ℝ) (G : SimpleGraph V) :
    |edgeDiff s (irgSteinSolution p h) G| ≤
      edgeDiffNorm s h * ((Fintype.card V).choose 2 : ℝ) := by
  let _ := Classical.decEq V
  let _ := Classical.typeDecidableEq (SimpleGraph V)
  by_cases hs : s.IsDiag
  · rw [edgeDiff_of_isDiag hs, abs_zero]
    exact mul_nonneg (edgeDiffNorm_nonneg s h) (Nat.cast_nonneg _)
  · have hV : 2 ≤ Fintype.card V := by
      have hpos : 0 < (nonDiagSym2Finset V).card :=
        Finset.card_pos.mpr ⟨s, mem_nonDiagSym2Finset_iff.mpr hs⟩
      rw [card_nonDiagSym2Finset] at hpos
      by_contra hlt; exact (Nat.choose_eq_zero_of_lt (not_le.mp hlt) ▸ hpos).false
    set N : ℝ := ((Fintype.card V).choose 2 : ℝ)
    have ha_neg : -(N⁻¹) < 0 :=
      neg_lt_zero.mpr (inv_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos hV)))
    have hint1 := integrableOn_exp_irgGlauberGenerator_sub p h (setEdge G s true)
    have hint0 := integrableOn_exp_irgGlauberGenerator_sub p h (setEdge G s false)
    set g : ℝ → ℝ := fun t ↦ edgeDiff s (NormedSpace.exp (t • irgGlauberGenerator p) *ᵥ h) G
    have hsol : ∀ G' : SimpleGraph V, irgSteinSolution p h G' = -∫ t in Set.Ioi (0 : ℝ),
        ((NormedSpace.exp (t • irgGlauberGenerator p) *ᵥ h) G' -
          ∫ X, h X ∂(inhomogeneousRandomMeasure V p)) := fun _ ↦ by unfold irgSteinSolution; rfl
    have hedge_eq : edgeDiff s (irgSteinSolution p h) G = -∫ t in Set.Ioi (0 : ℝ), g t := by
      have hsub := integral_sub hint1 hint0
      have hcongr : ∫ t in Set.Ioi (0 : ℝ),
          (((NormedSpace.exp (t • irgGlauberGenerator p) *ᵥ h) (setEdge G s true) -
              ∫ X, h X ∂(inhomogeneousRandomMeasure V p)) -
            ((NormedSpace.exp (t • irgGlauberGenerator p) *ᵥ h) (setEdge G s false) -
              ∫ X, h X ∂(inhomogeneousRandomMeasure V p))) =
          ∫ t in Set.Ioi (0 : ℝ), g t := by
        congr 1; ext t; dsimp [g]; rw [edgeDiff_def]; ring
      rw [edgeDiff_def, hsol, hsol]; linarith
    have hint_diff : IntegrableOn g (Set.Ioi 0) :=
      (hint1.sub hint0).congr_fun (fun t _ ↦ by dsimp [g]; rw [edgeDiff_def]; ring)
        measurableSet_Ioi
    rw [hedge_eq, abs_neg]
    have hnorm_le := norm_integral_le_integral_norm (μ := volume.restrict (Set.Ioi 0)) g
    simp only [Real.norm_eq_abs] at hnorm_le
    calc |∫ t in Set.Ioi (0 : ℝ), g t| ≤ ∫ t in Set.Ioi (0 : ℝ), |g t| := hnorm_le
      _ ≤ ∫ t in Set.Ioi (0 : ℝ), edgeDiffNorm s h * Real.exp (-(N⁻¹) * t) := by
            refine setIntegral_mono_on hint_diff.norm
              ((integrableOn_exp_mul_Ioi ha_neg 0).const_mul _) measurableSet_Ioi fun t ht ↦ ?_
            simp only [g, neg_mul, mul_comm (edgeDiffNorm s h)]
            exact abs_edgeDiff_exp_irgGlauberGenerator_le p hs h (Set.mem_Ioi.mp ht).le G
      _ = edgeDiffNorm s h * N := by
            rw [integral_const_mul, integral_exp_mul_Ioi ha_neg 0, mul_zero, Real.exp_zero,
              neg_div_neg_eq, div_inv_eq_mul, one_mul]

end SteinSolution

section IRGComparison

private lemma integral_irgSteinOp_eq_sum_sub {V : Type*} [Fintype V] [DecidableEq V]
    (p q : Sym2 V → unitInterval) (f : SimpleGraph V → ℝ) :
    ∫ W, irgSteinOp p f W ∂(inhomogeneousRandomMeasure V q) =
      ((Fintype.card V).choose 2 : ℝ)⁻¹ * ∑ s ∈ nonDiagSym2Finset V,
        ((p s : ℝ) - (q s : ℝ)) * ∫ W, edgeDiff s f W ∂(inhomogeneousRandomMeasure V q) := by
  have hzero := integral_irgSteinOp_eq_zero q f
  rw [integral_inhomogeneousRandomMeasure] at hzero ⊢
  rw [show ∑ W : SimpleGraph V, inhomogeneousWeight q W * irgSteinOp p f W =
      ∑ W : SimpleGraph V, inhomogeneousWeight q W * (irgSteinOp p f W - irgSteinOp q f W) by
    simp_rw [mul_sub, Finset.sum_sub_distrib, hzero, sub_zero]]
  have hpt : ∀ W : SimpleGraph V, inhomogeneousWeight q W * (irgSteinOp p f W - irgSteinOp q f W) =
      ((Fintype.card V).choose 2 : ℝ)⁻¹ * ∑ s ∈ nonDiagSym2Finset V,
        ((p s : ℝ) - (q s : ℝ)) * (inhomogeneousWeight q W * edgeDiff s f W) := fun W ↦ by
    rw [irgSteinOp_eq_sum_add_sub, irgSteinOp_eq_sum_add_sub, ← mul_sub, ← Finset.sum_sub_distrib,
      mul_left_comm (inhomogeneousWeight q W), Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hpt, ← Finset.mul_sum]; rw [Finset.sum_comm]; congr 1
  exact Finset.sum_congr rfl fun s _ ↦ by rw [← Finset.mul_sum, integral_inhomogeneousRandomMeasure]

private lemma abs_integral_irgSteinOp_le {V : Type*} [Fintype V] [DecidableEq V]
    (p q : Sym2 V → unitInterval) (f : SimpleGraph V → ℝ) :
    |∫ W, irgSteinOp p f W ∂(inhomogeneousRandomMeasure V q)| ≤
      ((Fintype.card V).choose 2 : ℝ)⁻¹ *
        ∑ s ∈ nonDiagSym2Finset V, |(p s : ℝ) - (q s : ℝ)| * edgeDiffNorm s f := by
  rw [integral_irgSteinOp_eq_sum_sub p q f, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun s _ ↦ ?_)) (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [abs_mul, integral_inhomogeneousRandomMeasure]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc |∑ W : SimpleGraph V, inhomogeneousWeight q W * edgeDiff s f W|
      ≤ ∑ W : SimpleGraph V, inhomogeneousWeight q W * |edgeDiff s f W| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun W _ ↦ by
          rw [abs_mul, abs_of_nonneg (inhomogeneousWeight_nonneg q W)])
    _ ≤ ∑ W : SimpleGraph V, inhomogeneousWeight q W * edgeDiffNorm s f :=
        Finset.sum_le_sum fun W _ ↦ mul_le_mul_of_nonneg_left (abs_edgeDiff_le_edgeDiffNorm s f W)
          (inhomogeneousWeight_nonneg q W)
    _ = edgeDiffNorm s f := by rw [← Finset.sum_mul, sum_inhomogeneousWeight_eq_one, one_mul]

/-- Exact Stein expectation-comparison identity between two IRG distributions `p` and `q`:
`E_q[h] - E_p[h] = C(|V|, 2)⁻¹ * ∑_{s ∈ E} (p_s - q_s) E_q[Δ_s f_h]`, where
`f_h = irgSteinSolution p h`. -/
theorem integral_sub_irg_eq_sum_edgeDiff {V : Type*} [Fintype V] [DecidableEq V]
    (p q : Sym2 V → unitInterval) (h : SimpleGraph V → ℝ) :
    ∫ W, h W ∂(inhomogeneousRandomMeasure V q) - ∫ X, h X ∂(inhomogeneousRandomMeasure V p) =
      ((Fintype.card V).choose 2 : ℝ)⁻¹ * ∑ s ∈ nonDiagSym2Finset V,
        ((p s : ℝ) - (q s : ℝ)) *
          ∫ W, edgeDiff s (irgSteinSolution p h) W ∂(inhomogeneousRandomMeasure V q) := by
  rw [← integral_irgSteinOp_eq_sum_sub p q (irgSteinSolution p h),
    integral_inhomogeneousRandomMeasure q h,
    integral_inhomogeneousRandomMeasure q (irgSteinOp p (irgSteinSolution p h))]
  simp_rw [irgSteinOp_irgSteinSolution p h, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_inhomogeneousWeight_eq_one, one_mul]

/-- Two-vertex counterexample showing that replacing `(p_s - q_s)` by `(q_s - p_s)` in the
un-absoluted Stein comparison identity negates a nonzero expectation difference on `Fin 2`. -/
theorem exists_irg_integral_sub_ne_swapped_sum_edgeDiff :
    ∃ (p q : Sym2 (Fin 2) → unitInterval) (h : SimpleGraph (Fin 2) → ℝ),
      ∫ W, h W ∂(inhomogeneousRandomMeasure (Fin 2) q) -
          ∫ X, h X ∂(inhomogeneousRandomMeasure (Fin 2) p) ≠
        ((Fintype.card (Fin 2)).choose 2 : ℝ)⁻¹ * ∑ s ∈ nonDiagSym2Finset (Fin 2),
          ((q s : ℝ) - (p s : ℝ)) *
            ∫ W, edgeDiff s (irgSteinSolution p h) W ∂(inhomogeneousRandomMeasure (Fin 2) q) := by
  let p : Sym2 (Fin 2) → unitInterval := fun _ ↦ ⟨1 / 4, by norm_num, by norm_num⟩
  let q : Sym2 (Fin 2) → unitInterval := fun _ ↦ ⟨3 / 4, by norm_num, by norm_num⟩
  let h : SimpleGraph (Fin 2) → ℝ := fun G ↦ (G.edgeSet.ncard : ℝ)
  refine ⟨p, q, h, ?_⟩
  have hcard : (nonDiagSym2Finset (Fin 2)).card = 1 := by rw [card_nonDiagSym2Finset]; decide
  have hlhs : ∫ W, h W ∂(inhomogeneousRandomMeasure (Fin 2) q) -
      ∫ X, h X ∂(inhomogeneousRandomMeasure (Fin 2) p) = 1 / 2 := by
    rw [integral_ncard_edgeSet_inhomogeneousRandomMeasure,
      integral_ncard_edgeSet_inhomogeneousRandomMeasure]
    simp only [q, p, Finset.sum_const, hcard, one_smul]; norm_num
  have hneg : ((Fintype.card (Fin 2)).choose 2 : ℝ)⁻¹ * ∑ s ∈ nonDiagSym2Finset (Fin 2),
        ((q s : ℝ) - (p s : ℝ)) *
          ∫ W, edgeDiff s (irgSteinSolution p h) W ∂(inhomogeneousRandomMeasure (Fin 2) q) =
      -(∫ W, h W ∂(inhomogeneousRandomMeasure (Fin 2) q) -
          ∫ X, h X ∂(inhomogeneousRandomMeasure (Fin 2) p)) := by
    rw [integral_sub_irg_eq_sum_edgeDiff p q h, ← mul_neg, ← Finset.sum_neg_distrib]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hneg, hlhs]; norm_num

/-- Expectation discrepancy bound between two IRG models `p` and `pStar` on the same vertex type
`V`: `|E_p[h] - E_{p*}[h]| ≤ maxEdgeDiffNorm h * ∑_{s ∈ E} |p_s - p*_s|`. -/
theorem abs_integral_sub_irg_le {V : Type*} [Fintype V] [DecidableEq V]
    (p pStar : Sym2 V → unitInterval) (h : SimpleGraph V → ℝ) :
    |∫ X, h X ∂(inhomogeneousRandomMeasure V p) -
        ∫ Y, h Y ∂(inhomogeneousRandomMeasure V pStar)| ≤
      maxEdgeDiffNorm h * ∑ s ∈ nonDiagSym2Finset V, |(p s : ℝ) - (pStar s : ℝ)| := by
  set N : ℝ := ((Fintype.card V).choose 2 : ℝ)
  rw [abs_sub_comm, integral_sub_irg_eq_sum_edgeDiff p pStar h,
    ← integral_irgSteinOp_eq_sum_sub p pStar (irgSteinSolution p h)]
  refine (abs_integral_irgSteinOp_le p pStar (irgSteinSolution p h)).trans ?_
  calc N⁻¹ * ∑ s ∈ nonDiagSym2Finset V,
          |(p s : ℝ) - (pStar s : ℝ)| * edgeDiffNorm s (irgSteinSolution p h)
      ≤ N⁻¹ * ∑ s ∈ nonDiagSym2Finset V,
          |(p s : ℝ) - (pStar s : ℝ)| * (maxEdgeDiffNorm h * N) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s hs ↦ mul_le_mul_of_nonneg_left
          (edgeDiffNorm_le_iff.mpr fun G ↦ (abs_edgeDiff_irgSteinSolution_le p s h G).trans
            (mul_le_mul_of_nonneg_right
              (edgeDiffNorm_le_maxEdgeDiffNorm h (mem_nonDiagSym2Finset_iff.mp hs))
              (Nat.cast_nonneg _))) (abs_nonneg _)) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = maxEdgeDiffNorm h * (N⁻¹ * N) * ∑ s ∈ nonDiagSym2Finset V, |(p s : ℝ) - (pStar s : ℝ)| := by
        rw [← Finset.sum_mul]; ring
    _ ≤ maxEdgeDiffNorm h * ∑ s ∈ nonDiagSym2Finset V, |(p s : ℝ) - (pStar s : ℝ)| := by
        have hNN : N⁻¹ * N ≤ 1 := by by_cases h0 : N = 0 <;> [simp [h0]; rw [inv_mul_cancel₀ h0]]
        simpa [mul_one] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hNN (maxEdgeDiffNorm_nonneg h))
          (Finset.sum_nonneg fun s _ ↦ abs_nonneg ((p s : ℝ) - pStar s))

/-- Integral probability metric supremum bound over `{h | maxEdgeDiffNorm h ≤ K}` (`0 ≤ K`) between
two IRG distributions `p` and `pStar`. -/
theorem sSup_abs_integral_sub_irg_le {V : Type*} [Fintype V] [DecidableEq V]
    (p pStar : Sym2 V → unitInterval) {K : ℝ} (hK : 0 ≤ K) :
    sSup ((fun h ↦ |∫ X, h X ∂(inhomogeneousRandomMeasure V p) -
        ∫ Y, h Y ∂(inhomogeneousRandomMeasure V pStar)|) ''
      {h : SimpleGraph V → ℝ | maxEdgeDiffNorm h ≤ K}) ≤
      K * ∑ s ∈ nonDiagSym2Finset V, |(p s : ℝ) - (pStar s : ℝ)| := by
  have hzero : (fun _ : SimpleGraph V ↦ (0 : ℝ)) ∈
      {h : SimpleGraph V → ℝ | maxEdgeDiffNorm h ≤ K} :=
    (maxEdgeDiffNorm_le_iff hK).mpr fun _ _ ↦ edgeDiffNorm_le_iff.mpr fun _ ↦ by simp [hK]
  refine csSup_le ⟨_, ⟨_, hzero, rfl⟩⟩ ?_
  rintro _ ⟨h, hh, rfl⟩
  exact (abs_integral_sub_irg_le p pStar h).trans
    (mul_le_mul_of_nonneg_right hh (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))

/-- Stein-operator `steinDiscrepancy` bound between `irgSteinOp p` and
`inhomogeneousRandomMeasure V pStar` over the Stein-solution class
`{f | ∀ s ∈ nonDiagSym2Finset V, edgeDiffNorm s f ≤ K * C(|V|, 2)}` (`0 ≤ K`). -/
theorem steinDiscrepancy_irg_le {V : Type*} [Fintype V] [DecidableEq V]
    (p pStar : Sym2 V → unitInterval) {K : ℝ} (hK : 0 ≤ K) :
    steinDiscrepancy (irgSteinOp p) (inhomogeneousRandomMeasure V pStar)
        {f : SimpleGraph V → ℝ | ∀ s ∈ nonDiagSym2Finset V,
          edgeDiffNorm s f ≤ K * ((Fintype.card V).choose 2 : ℝ)} ≤
      K * ∑ s ∈ nonDiagSym2Finset V, |(p s : ℝ) - (pStar s : ℝ)| := by
  set N : ℝ := ((Fintype.card V).choose 2 : ℝ)
  have hzero : (fun _ : SimpleGraph V ↦ (0 : ℝ)) ∈
      {f : SimpleGraph V → ℝ | ∀ s ∈ nonDiagSym2Finset V, edgeDiffNorm s f ≤ K * N} :=
    fun _ _ ↦ edgeDiffNorm_le_iff.mpr fun _ ↦ by simpa using mul_nonneg hK (Nat.cast_nonneg _)
  rw [steinDiscrepancy_def]
  refine csSup_le ⟨_, ⟨_, hzero, rfl⟩⟩ ?_
  rintro _ ⟨f, hf, rfl⟩
  refine (abs_integral_irgSteinOp_le p pStar f).trans ?_
  calc N⁻¹ * ∑ s ∈ nonDiagSym2Finset V, |(p s : ℝ) - (pStar s : ℝ)| * edgeDiffNorm s f
      ≤ N⁻¹ * ∑ s ∈ nonDiagSym2Finset V, |(p s : ℝ) - (pStar s : ℝ)| * (K * N) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s hs ↦
          mul_le_mul_of_nonneg_left (hf s hs) (abs_nonneg _)) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = K * (N⁻¹ * N) * ∑ s ∈ nonDiagSym2Finset V, |(p s : ℝ) - (pStar s : ℝ)| := by
        rw [← Finset.sum_mul]; ring
    _ ≤ K * ∑ s ∈ nonDiagSym2Finset V, |(p s : ℝ) - (pStar s : ℝ)| := by
        have hNN : N⁻¹ * N ≤ 1 := by by_cases h0 : N = 0 <;> [simp [h0]; rw [inv_mul_cancel₀ h0]]
        simpa [mul_one] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNN hK)
          (Finset.sum_nonneg fun s _ ↦ abs_nonneg ((p s : ℝ) - pStar s))

/-- Direct `steinDiscrepancy` bound between `irgSteinOp p` and
`inhomogeneousRandomMeasure V pStar` over `{h | maxEdgeDiffNorm h ≤ K}` (`0 ≤ K`). -/
theorem steinDiscrepancy_irg_maxEdgeDiffNorm_le {V : Type*} [Fintype V] [DecidableEq V]
    (p pStar : Sym2 V → unitInterval) {K : ℝ} (hK : 0 ≤ K) :
    steinDiscrepancy (irgSteinOp p) (inhomogeneousRandomMeasure V pStar)
        {h : SimpleGraph V → ℝ | maxEdgeDiffNorm h ≤ K} ≤
      K * ∑ s ∈ nonDiagSym2Finset V, |(p s : ℝ) - (pStar s : ℝ)| := by
  have hzero : (fun _ : SimpleGraph V ↦ (0 : ℝ)) ∈
      {h : SimpleGraph V → ℝ | maxEdgeDiffNorm h ≤ K} :=
    (maxEdgeDiffNorm_le_iff hK).mpr fun _ _ ↦ edgeDiffNorm_le_iff.mpr fun _ ↦ by simp [hK]
  rw [steinDiscrepancy_def]
  refine csSup_le ⟨_, ⟨_, hzero, rfl⟩⟩ ?_
  rintro _ ⟨f, hf, rfl⟩
  refine (abs_integral_irgSteinOp_le p pStar f).trans ?_
  by_cases hN : (Fintype.card V).choose 2 = 0
  · have hE : nonDiagSym2Finset V = ∅ :=
      Finset.card_eq_zero.mp (by rw [card_nonDiagSym2Finset, hN])
    simp [hE]
  · have hN1 : (1 : ℝ) ≤ ((Fintype.card V).choose 2 : ℝ) :=
      Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hN)
    have hinv_le : (((Fintype.card V).choose 2 : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
    calc (((Fintype.card V).choose 2 : ℝ))⁻¹ *
            ∑ s ∈ nonDiagSym2Finset V, |(p s : ℝ) - (pStar s : ℝ)| * edgeDiffNorm s f
        ≤ 1 * ∑ s ∈ nonDiagSym2Finset V, |(p s : ℝ) - (pStar s : ℝ)| * K :=
          mul_le_mul hinv_le (Finset.sum_le_sum fun s hs ↦ mul_le_mul_of_nonneg_left
            ((edgeDiffNorm_le_maxEdgeDiffNorm f (mem_nonDiagSym2Finset_iff.mp hs)).trans hf)
            (abs_nonneg _))
            (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (edgeDiffNorm_nonneg _ _))
            zero_le_one
      _ = K * ∑ s ∈ nonDiagSym2Finset V, |(p s : ℝ) - (pStar s : ℝ)| := by
          rw [one_mul, ← Finset.sum_mul, mul_comm]

end IRGComparison

section ERMMBounds

/-- Expectation discrepancy bound between two `L`-block Erdős–Rényi mixture models sharing vertex
group assignment `g : V → Fin L`:
`|E_Q[h] - E_{Q*}[h]| ≤ maxEdgeDiffNorm h * ∑_{i ≤ j} N_{i,j} * |Q_{i,j} - Q*_{i,j}|`. -/
theorem abs_integral_sub_ermm_le {V : Type*} [Fintype V] {L : ℕ}
    (g : V → Fin L) (Q QStar : Fin L → Fin L → unitInterval)
    (hQ : ∀ i j, Q i j = Q j i) (hQStar : ∀ i j, QStar i j = QStar j i)
    (h : SimpleGraph V → ℝ) :
    |∫ X, h X ∂(ermmMeasure V g Q hQ) - ∫ Y, h Y ∂(ermmMeasure V g QStar hQStar)| ≤
      maxEdgeDiffNorm h * ∑ i : Fin L, ∑ j ∈ Finset.Ici i,
        (ermmPairCount g i j : ℝ) * |(Q i j : ℝ) - (QStar i j : ℝ)| := by
  classical
  rw [ermmMeasure_def, ermmMeasure_def]
  refine (abs_integral_sub_irg_le (ermmEdgeProb g Q hQ) (ermmEdgeProb g QStar hQStar) h).trans_eq ?_
  congr 1
  let F : Fin L → Fin L → ℝ := fun i j ↦ |(Q i j : ℝ) - (QStar i j : ℝ)|
  rw [← sum_nonDiagSym2Finset_comp_group_eq g (F := F) fun i j ↦ by simp [F, hQ i j, hQStar i j]]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  induction s using Sym2.ind with | _ u v => simp [F]

/-- Expectation discrepancy bound comparing an `L`-block Erdős–Rényi mixture model against a
homogeneous Erdős–Rényi random graph `G(V, p)`:
`|E_Q[h] - E_{G(V,p)}[h]| ≤ maxEdgeDiffNorm h * ∑_{i ≤ j} N_{i,j} * |Q_{i,j} - p|`. -/
theorem abs_integral_sub_ermm_binomialRandom_le {V : Type*} [Fintype V] {L : ℕ}
    (g : V → Fin L) (Q : Fin L → Fin L → unitInterval)
    (hQ : ∀ i j, Q i j = Q j i) (p : unitInterval) (h : SimpleGraph V → ℝ) :
    |∫ X, h X ∂(ermmMeasure V g Q hQ) - ∫ Z, h Z ∂G(V, p)| ≤
      maxEdgeDiffNorm h * ∑ i : Fin L, ∑ j ∈ Finset.Ici i,
        (ermmPairCount g i j : ℝ) * |(Q i j : ℝ) - (p : ℝ)| := by
  rw [← ermmMeasure_const_eq_binomialRandom V g p]
  exact abs_integral_sub_ermm_le g Q (fun _ _ ↦ p) hQ (fun _ _ ↦ rfl) h

end ERMMBounds

section TriangleProportion

/-- Proportion of triangles (`3`-cliques) in `G` among all `C(|V|, 3)` unordered vertex triples. -/
noncomputable def triangleProportion {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  let _ := Classical.decEq V
  let _ := Classical.decRel G.Adj
  ((G.cliqueFinset 3).card : ℝ) / ((Fintype.card V).choose 3 : ℝ)

/-- Definitional `cliqueFinset` formula for `triangleProportion` under `[DecidableEq V]` and
`[DecidableRel G.Adj]`. -/
theorem triangleProportion_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    triangleProportion G = ((G.cliqueFinset 3).card : ℝ) / ((Fintype.card V).choose 3 : ℝ) := by
  unfold triangleProportion; dsimp only
  congr 2; refine congrArg Finset.card ?_; ext T; simp [mem_cliqueFinset_iff]

/-- Single-edge sensitivity bound for `triangleProportion`: on any vertex set of size `|V| ≥ 3`,
`maxEdgeDiffNorm triangleProportion ≤ 3 / C(|V|, 2)`. -/
theorem maxEdgeDiffNorm_triangleProportion_le {V : Type*} [Fintype V]
    (hV : 3 ≤ Fintype.card V) :
    maxEdgeDiffNorm (triangleProportion (V := V)) ≤ 3 / ((Fintype.card V).choose 2 : ℝ) := by
  classical
  have hN2_pos : 0 < ((Fintype.card V).choose 2 : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hN3_pos : 0 < ((Fintype.card V).choose 3 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hV)
  rw [maxEdgeDiffNorm_le_iff (div_nonneg (by norm_num) hN2_pos.le)]
  intro s hs; rw [edgeDiffNorm_le_iff]; intro G
  induction s using Sym2.ind with | _ u v =>
  have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hs
  set G₁ := setEdge G s(u, v) true
  set G₀ := setEdge G s(u, v) false
  have hsub_cliques : G₀.cliqueFinset 3 ⊆ G₁.cliqueFinset 3 := fun T hT ↦ by
    rw [mem_cliqueFinset_iff] at hT ⊢
    refine hT.mono (edgeSet_subset_edgeSet.mp fun e he ↦ ?_)
    rw [mem_edgeSet_setEdge_true G hs]
    exact Or.inr ((mem_edgeSet_setEdge_false G s(u, v) e).mp he).1
  have hsdiff_sub : G₁.cliqueFinset 3 \ G₀.cliqueFinset 3 ⊆
      (((Finset.univ : Finset V).erase u).erase v).image (fun w ↦ {u, v, w}) := by
    intro T hT
    rw [Finset.mem_sdiff, mem_cliqueFinset_iff, mem_cliqueFinset_iff] at hT
    obtain ⟨hT1, hT0⟩ := hT
    have huv_mem : u ∈ T ∧ v ∈ T := by
      by_contra hnot
      refine hT0 ⟨fun x hx y hy hxy ↦ ?_, hT1.card_eq⟩
      have hne_pair : s(x, y) ≠ s(u, v) := fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          [exact hnot ⟨hx, hy⟩; exact hnot ⟨hy, hx⟩]
      have hG1 : s(x, y) ∈ G₁.edgeSet := G₁.mem_edgeSet.mpr (hT1.isClique hx hy hxy)
      rw [← G₀.mem_edgeSet]
      exact (mem_edgeSet_setEdge_of_ne G hne_pair false).mpr
        ((mem_edgeSet_setEdge_of_ne G hne_pair true).mp hG1)
    have hcard1 : ((T.erase u).erase v).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, huv_mem.2⟩),
        Finset.card_erase_of_mem huv_mem.1, hT1.card_eq]
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcard1
    have hw_mem : w ∈ (T.erase u).erase v := hw_eq ▸ Finset.mem_singleton_self w
    refine Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw_mem).1,
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hw_mem).2).1,
        Finset.mem_univ w⟩⟩, ?_⟩
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hzu : z = u
    · subst hzu; simp [huv_mem.1]
    · by_cases hzv : z = v
      · subst hzv; simp [huv_mem.2]
      · simpa [Finset.mem_erase, hzu, hzv] using
          (show z ∈ (T.erase u).erase v ↔ z = w by rw [hw_eq, Finset.mem_singleton]).symm
  have hcard_diff : (G₁.cliqueFinset 3).card - (G₀.cliqueFinset 3).card ≤ Fintype.card V - 2 := by
    rw [← Finset.card_sdiff_of_subset hsub_cliques]
    refine (Finset.card_le_card hsdiff_sub).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]; omega
  have hcard_le : (G₀.cliqueFinset 3).card ≤ (G₁.cliqueFinset 3).card :=
    Finset.card_le_card hsub_cliques
  have hchoose_id : ((Fintype.card V - 2 : ℕ) : ℝ) / ((Fintype.card V).choose 3 : ℝ) =
      3 / ((Fintype.card V).choose 2 : ℝ) := by
    rw [div_eq_div_iff hN3_pos.ne' hN2_pos.ne']
    have hcast : (((Fintype.card V).choose 3 * 3 : ℕ) : ℝ) =
        (((Fintype.card V).choose 2 * (Fintype.card V - 2) : ℕ) : ℝ) :=
      congrArg Nat.cast (Nat.choose_succ_right_eq (Fintype.card V) 2)
    push_cast at hcast; linarith
  rw [edgeDiff_def, triangleProportion_def, triangleProportion_def, ← sub_div, abs_div,
    abs_of_pos hN3_pos, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hcard_le)),
    ← Nat.cast_sub hcard_le, ← hchoose_id]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_diff) hN3_pos.le

/-- Discrepancy bound for expected triangle proportions between two IRG models `p` and `pStar` on
any vertex set of size `|V| ≥ 3`. -/
theorem abs_integral_triangleProportion_sub_irg_le {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 3 ≤ Fintype.card V) (p pStar : Sym2 V → unitInterval) :
    |∫ X, triangleProportion X ∂(inhomogeneousRandomMeasure V p) -
        ∫ Y, triangleProportion Y ∂(inhomogeneousRandomMeasure V pStar)| ≤
      (3 / ((Fintype.card V).choose 2 : ℝ)) *
        ∑ s ∈ nonDiagSym2Finset V, |(p s : ℝ) - (pStar s : ℝ)| :=
  (abs_integral_sub_irg_le p pStar triangleProportion).trans
    (mul_le_mul_of_nonneg_right (maxEdgeDiffNorm_triangleProportion_le hV)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))

end TriangleProportion

end Papers.arxiv_2505_21580
