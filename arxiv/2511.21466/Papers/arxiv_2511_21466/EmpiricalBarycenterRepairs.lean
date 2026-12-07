module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William De Deyn, Michael Herty, Giovanni
   Samaey, "Mean-Field Model for Two-Layer Neural Networks Trained with Consensus-Based
   Optimization", arXiv:2511.21466 (v3), https://arxiv.org/abs/2511.21466. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.HilbertWassersteinLift
public import Mathlib.Analysis.Convex.Birkhoff
public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2511_21466.OptimalTransportCBO

import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Repaired Empirical Wasserstein Barycenter Theorems (Proposition 2)

This module formalizes three sharp repaired theorems for Section 5.1, Proposition 2 of De Deyn,
Herty, and Samaey (`arXiv:2511.21466v3`), proved under standard Lean axioms, complementing the
unrestricted counterexample in `Papers.«arxiv-2511.21466».EmpiricalBarycenterCounterexample`:

1. **Restricted $M$-atom optimization** (`empiricalBarycenterSupportEnergy`,
   `exists_isMinOn_empiricalBarycenterSupportEnergy`,
   `eq_sum_smul_perm_of_isMinOn_empiricalBarycenterSupportEnergy`): over uniform $M$-atom
   empirical measures on a finite-dimensional real normed space, a global minimizer exists and
   satisfies the permutation-matrix barycenter formula.
2. **Exact unrestricted validity for $N = 2$ empirical measures**
   (`exists_perm_isMinOn_weightedQuadraticFrechetEnergy_fin_two`,
   `exists_perm_isFrechetBarycenter_empirical_fin_two`): for two uniform $M$-atom empirical
   measures on any separable real Banach space, any Birkhoff-optimal permutation produces a true
   unrestricted global minimizer in $\mathcal{P}_2(E)$.
3. **Exact unrestricted unique validity in dimension $d = 1$**
   (`isFrechetBarycenter_empirical_real_of_monotone`,
   `isFrechetBarycenter_empirical_real_sort`,
   `isMinOn_weightedQuadraticFrechetEnergy_empirical_real_sort`,
   `isMinOn_weightedQuadraticFrechetEnergy_empirical_euclidean_one`): on $\mathbb{R}$ and
   `EuclideanSpace ℝ (Fin 1)`, monotone sorting of each empirical support yields the unique
   unrestricted quadratic Wasserstein barycenter.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2511.21466»`:

- `empiricalBarycenterSupportEnergy`, `empiricalBarycenterSupportEnergy_def`,
  `empiricalBarycenterSupportEnergy_eq_sum_iInf_perm`,
  `continuous_empiricalBarycenterSupportEnergy`,
  `exists_isMinOn_empiricalBarycenterSupportEnergy`,
  `eq_sum_smul_perm_of_isMinOn_empiricalBarycenterSupportEnergy`,
- `exists_perm_isMinOn_weightedQuadraticFrechetEnergy_fin_two`,
  `exists_perm_isFrechetBarycenter_empirical_fin_two`,
- `isFrechetBarycenter_empirical_real_of_monotone`,
  `isFrechetBarycenter_empirical_real_sort`,
  `isMinOn_weightedQuadraticFrechetEnergy_empirical_real_sort`,
  `isMinOn_weightedQuadraticFrechetEnergy_empirical_euclidean_one`.

## Source correspondence

- `main.tex` (Section 5.1, Proposition 2): sharp repaired
  formulations in the restricted $M$-atom class, for $N = 2$, and for $d = 1$.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2511_21466

/-! ### 1. Repaired Theorem 1: Restricted $M$-atom optimization and permutation matrices -/

section RepairedRestrictedEmpirical

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- Weighted quadratic Wasserstein energy restricted to uniform $M$-atom empirical measures
$\hat{\nu} = \frac{1}{M}\sum_{j=1}^M \delta_{\bm{y}_j}$, viewed as a function of
`y : Fin M → E`. -/
def empiricalBarycenterSupportEnergy [SecondCountableTopology E] [StandardBorelSpace E]
    {N M : ℕ} (hM : 0 < M) (w : Fin N → ℝ) (x : Fin N → Fin M → E) (y : Fin M → E) : ℝ :=
  weightedQuadraticFrechetEnergy w (fun n ↦ MeasureTheory.empiricalMeasureP2 hM (x n))
    (MeasureTheory.empiricalMeasureP2 hM y)

/-- Definitional equation for `empiricalBarycenterSupportEnergy`. -/
theorem empiricalBarycenterSupportEnergy_def [SecondCountableTopology E] [StandardBorelSpace E]
    {N M : ℕ} (hM : 0 < M) (w : Fin N → ℝ) (x : Fin N → Fin M → E) (y : Fin M → E) :
    empiricalBarycenterSupportEnergy hM w x y =
      weightedQuadraticFrechetEnergy w (fun n ↦ MeasureTheory.empiricalMeasureP2 hM (x n))
        (MeasureTheory.empiricalMeasureP2 hM y) := rfl

/-- Birkhoff permutation formula for `empiricalBarycenterSupportEnergy`:
$F(\bm{y}_1, \dots, \bm{y}_M) = \frac{1}{2}\sum_{n=1}^N w_n \min_{\sigma_n \in S_M}
\frac{1}{M}\sum_{j=1}^M \|\bm{y}_j - \bm{x}_{n, \sigma_n(j)}\|^2$. -/
theorem empiricalBarycenterSupportEnergy_eq_sum_iInf_perm [SecondCountableTopology E]
    [StandardBorelSpace E] {N M : ℕ} (hM : 0 < M) (w : Fin N → ℝ) (x : Fin N → Fin M → E)
    (y : Fin M → E) :
    empiricalBarycenterSupportEnergy hM w x y =
      (1 / 2 : ℝ) * ∑ n : Fin N, w n *
        (⨅ σ : Equiv.Perm (Fin M), (M : ℝ)⁻¹ * ∑ j : Fin M, ‖y j - x n (σ j)‖ ^ 2) := by
  rw [empiricalBarycenterSupportEnergy_def, weightedQuadraticFrechetEnergy_def]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [MeasureTheory.wassersteinDist_sq_empiricalMeasureP2_eq_min_perm hM y (x n)]
  simp only [dist_eq_norm]

private lemma dist_empiricalMeasureP2_le_pi [SecondCountableTopology E] [StandardBorelSpace E]
    {M : ℕ} (hM : 0 < M) (y y' : Fin M → E) :
    dist (MeasureTheory.empiricalMeasureP2 hM y) (MeasureTheory.empiricalMeasureP2 hM y') ≤
      dist y y' := by
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.2 hM
  have hsq :
      dist (MeasureTheory.empiricalMeasureP2 hM y) (MeasureTheory.empiricalMeasureP2 hM y') ^ 2 ≤
        dist y y' ^ 2 := by
    refine (MeasureTheory.wassersteinDist_sq_empiricalMeasureP2_le_perm hM y y' 1).trans ?_
    rw [inv_mul_le_iff₀ hM_pos]
    calc
      ∑ j : Fin M, dist (y j) (y' ((1 : Equiv.Perm (Fin M)) j)) ^ 2
          ≤ ∑ _ : Fin M, dist y y' ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ dist_nonneg (dist_le_pi_dist y y' j) 2
      _ = (M : ℝ) * dist y y' ^ 2 := by simp
  exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 hsq

/-- `empiricalBarycenterSupportEnergy hM w x` is continuous on `Fin M → E`. -/
theorem continuous_empiricalBarycenterSupportEnergy [SecondCountableTopology E]
    [StandardBorelSpace E] {N M : ℕ} (hM : 0 < M) (w : Fin N → ℝ) (x : Fin N → Fin M → E) :
    Continuous (empiricalBarycenterSupportEnergy hM w x) := by
  have hemp : Continuous (MeasureTheory.empiricalMeasureP2 (E := E) hM) :=
    LipschitzWith.continuous (LipschitzWith.of_dist_le_mul (K := 1) fun y y' ↦ by
      simpa using dist_empiricalMeasureP2_le_pi hM y y')
  exact (continuous_weightedQuadraticFrechetEnergy w
    (fun n ↦ MeasureTheory.empiricalMeasureP2 hM (x n))).comp hemp

/-- **Repaired Proposition 2 (Existence of a restricted $M$-atom minimizer)**: on any
finite-dimensional real normed space `E` (in particular $\mathbb{R}^d$), for $N > 0$, $M > 0$,
and any weight vector `w`, `empiricalBarycenterSupportEnergy hM w x` attains its global minimum
over `Fin M → E`. -/
theorem exists_isMinOn_empiricalBarycenterSupportEnergy [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {N M : ℕ} (hN : 0 < N) (hM : 0 < M) {w : Fin N → ℝ} (hw : MeasureTheory.IsWeightVec w)
    (x : Fin N → Fin M → E) :
    ∃ yStar : Fin M → E, IsMinOn (empiricalBarycenterSupportEnergy hM w x) Set.univ yStar := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.1 hN
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.1 hM
  have : ProperSpace (Fin M → E) := FiniteDimensional.proper ℝ (Fin M → E)
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.2 hM
  obtain ⟨n₀, -, hn₀_ne⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero (hw.sum_eq_one.trans_ne one_ne_zero)
  have hn₀_pos : 0 < w n₀ := lt_of_le_of_ne (hw.nonneg n₀) (Ne.symm hn₀_ne)
  set f := empiricalBarycenterSupportEnergy hM w x
  have hf_cont : Continuous f := continuous_empiricalBarycenterSupportEnergy hM w x
  have hf0_nonneg : 0 ≤ f 0 :=
    weightedQuadraticFrechetEnergy_nonneg hw.nonneg
      (fun n ↦ MeasureTheory.empiricalMeasureP2 hM (x n)) _
  set C₀ : ℝ := Real.sqrt (2 * f 0 / w n₀) +
    dist (MeasureTheory.empiricalMeasureP2 hM (x n₀))
      (MeasureTheory.empiricalMeasureP2 hM (0 : Fin M → E))
  set R : ℝ := max 1 (Real.sqrt (M : ℝ) * C₀)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨yStar, _, hyStar_min⟩ := (isCompact_closedBall 0 R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR_pos.le⟩ hf_cont.continuousOn
  refine ⟨yStar, isMinOn_univ_iff.2 fun y ↦ ?_⟩
  by_cases hy : y ∈ Metric.closedBall (0 : Fin M → E) R
  · exact isMinOn_iff.1 hyStar_min y hy
  · refine (isMinOn_iff.1 hyStar_min 0 (Metric.mem_closedBall_self hR_pos.le)).trans ?_
    by_contra! hlt
    have hsingle := Finset.single_le_sum (f := fun n : Fin N ↦
      w n * dist (MeasureTheory.empiricalMeasureP2 hM y)
        (MeasureTheory.empiricalMeasureP2 hM (x n)) ^ 2)
      (fun n _ ↦ mul_nonneg (hw.nonneg n) (sq_nonneg _)) (Finset.mem_univ n₀)
    have hwn₀ : w n₀ * dist (MeasureTheory.empiricalMeasureP2 hM y)
        (MeasureTheory.empiricalMeasureP2 hM (x n₀)) ^ 2 ≤ 2 * f y := by
      have hfy : 2 * f y = ∑ n : Fin N, w n * dist (MeasureTheory.empiricalMeasureP2 hM y)
          (MeasureTheory.empiricalMeasureP2 hM (x n)) ^ 2 := by
        simp only [f, empiricalBarycenterSupportEnergy_def, weightedQuadraticFrechetEnergy_def]
        ring
      exact hfy ▸ hsingle
    have hdist_le : dist (MeasureTheory.empiricalMeasureP2 hM y)
        (MeasureTheory.empiricalMeasureP2 hM (x n₀)) ≤ Real.sqrt (2 * f 0 / w n₀) := by
      rw [← Real.sqrt_sq dist_nonneg]
      exact Real.sqrt_le_sqrt
        ((le_div_iff₀' hn₀_pos).2 (hwn₀.trans (mul_le_mul_of_nonneg_left hlt.le (by norm_num))))
    have hdist0 : dist (MeasureTheory.empiricalMeasureP2 hM y)
        (MeasureTheory.empiricalMeasureP2 hM (0 : Fin M → E)) ≤ C₀ :=
      (dist_triangle _ (MeasureTheory.empiricalMeasureP2 hM (x n₀)) _).trans
        (add_le_add hdist_le le_rfl)
    obtain ⟨σ, hσ⟩ := MeasureTheory.exists_perm_wassersteinDist_sq_empiricalMeasureP2_eq
      hM y (0 : Fin M → E)
    obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image Finset.univ (fun j : Fin M ↦ ‖y j‖)
      Finset.univ_nonempty
    have hnorm_sq : ‖y‖ ^ 2 ≤
        (M : ℝ) * dist (MeasureTheory.empiricalMeasureP2 hM y)
          (MeasureTheory.empiricalMeasureP2 hM (0 : Fin M → E)) ^ 2 := by
      rw [hσ, mul_inv_cancel_left₀ hM_pos.ne']
      have hy_norm : ‖y‖ ≤ ‖y j₀‖ :=
        (pi_norm_le_iff_of_nonneg (norm_nonneg (y j₀))).2 fun j ↦ hj₀ j (Finset.mem_univ j)
      exact (pow_le_pow_left₀ (norm_nonneg y) hy_norm 2).trans (by
        simpa [dist_zero_right] using Finset.single_le_sum
          (f := fun j : Fin M ↦ dist (y j) 0 ^ 2) (fun j _ ↦ sq_nonneg _) (Finset.mem_univ j₀))
    have hC₀_nonneg : 0 ≤ C₀ := add_nonneg (Real.sqrt_nonneg _) dist_nonneg
    have hsq_R : ‖y‖ ^ 2 ≤ (Real.sqrt (M : ℝ) * C₀) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hM_pos.le]
      exact hnorm_sq.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ dist_nonneg hdist0 2) hM_pos.le)
    refine hy (Metric.mem_closedBall.2 ?_)
    rw [dist_zero_right]
    exact ((pow_le_pow_iff_left₀ (norm_nonneg y) (by positivity) two_ne_zero).1 hsq_R).trans
      (le_max_right 1 _)

/-- **Repaired Proposition 2 (Permutation-matrix formula for restricted $M$-atom minimizers)**:
every global minimizer `yStar : Fin M → E` of `empiricalBarycenterSupportEnergy hM w x` satisfies
$\bm{y}_j^* = \sum_{n=1}^N w_n \bm{x}_{n, \sigma_n(j)}
= \sum_{n=1}^N w_n \sum_{i=1}^M (\pi_n^*)_{j, i} \bm{x}_{n, i}$
for some permutations $\sigma_n \in S_M$ (with permutation matrices $\pi_n^*$). -/
theorem eq_sum_smul_perm_of_isMinOn_empiricalBarycenterSupportEnergy
    [InnerProductSpace ℝ E] [SecondCountableTopology E] [StandardBorelSpace E]
    {N M : ℕ} (hM : 0 < M) {w : Fin N → ℝ} (hw : MeasureTheory.IsWeightVec w)
    (x : Fin N → Fin M → E) {yStar : Fin M → E}
    (hmin : IsMinOn (empiricalBarycenterSupportEnergy hM w x) Set.univ yStar) :
    ∃ σ : Fin N → Equiv.Perm (Fin M), ∀ j : Fin M,
      yStar j = ∑ n : Fin N, w n • x n (σ n j) ∧
      yStar j = ∑ n : Fin N, w n • ∑ i : Fin M, (σ n).permMatrix ℝ j i • x n i := by
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.2 hM
  choose σ hσ using fun n : Fin N ↦
    MeasureTheory.exists_perm_wassersteinDist_sq_empiricalMeasureP2_eq hM yStar (x n)
  let G : (Fin M → E) → ℝ := fun y ↦
    (1 / 2 : ℝ) * ∑ n : Fin N, w n * ((M : ℝ)⁻¹ * ∑ j : Fin M, ‖y j - x n (σ n j)‖ ^ 2)
  have hFG : empiricalBarycenterSupportEnergy hM w x yStar = G yStar := by
    rw [empiricalBarycenterSupportEnergy_def, weightedQuadraticFrechetEnergy_def]
    exact congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun n _ ↦ by
      rw [hσ n]; simp only [dist_eq_norm])
  have hle_G : ∀ y : Fin M → E, empiricalBarycenterSupportEnergy hM w x y ≤ G y := fun y ↦ by
    rw [empiricalBarycenterSupportEnergy_def, weightedQuadraticFrechetEnergy_def]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦
      mul_le_mul_of_nonneg_left ?_ (hw.nonneg n)) (by norm_num)
    simpa only [dist_eq_norm] using
      MeasureTheory.wassersteinDist_sq_empiricalMeasureP2_le_perm hM y (x n) (σ n)
  have hG_split : ∀ y : Fin M → E,
      G y = (M : ℝ)⁻¹ * ∑ j : Fin M,
        weightedQuadraticFrechetEnergy w (fun n ↦ x n (σ n j)) (y j) := fun y ↦ by
    dsimp only [G]
    have hinner :
        (1 / 2 : ℝ) * ∑ n : Fin N, w n * ((M : ℝ)⁻¹ * ∑ j : Fin M, ‖y j - x n (σ n j)‖ ^ 2) =
          ∑ n : Fin N, ∑ j : Fin M,
            (M : ℝ)⁻¹ * ((1 / 2 : ℝ) * (w n * ‖y j - x n (σ n j)‖ ^ 2)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hterm : w n * ((M : ℝ)⁻¹ * ∑ j : Fin M, ‖y j - x n (σ n j)‖ ^ 2) =
          (w n * (M : ℝ)⁻¹) * ∑ j : Fin M, ‖y j - x n (σ n j)‖ ^ 2 := by ring
      rw [hterm, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hinner, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [weightedQuadraticFrechetEnergy_normed, Finset.mul_sum, Finset.mul_sum]
  refine ⟨σ, fun j ↦ ?_⟩
  have hj_min :
      IsMinOn (weightedQuadraticFrechetEnergy w (fun n ↦ x n (σ n j))) Set.univ (yStar j) := by
    refine isMinOn_univ_iff.2 fun v ↦ ?_
    have htest := (isMinOn_iff.1 hmin (Function.update yStar j v) (Set.mem_univ _)).trans
      (hle_G (Function.update yStar j v))
    rw [hFG, hG_split, hG_split] at htest
    have hmul := (mul_le_mul_iff_of_pos_left (inv_pos.2 hM_pos)).1 htest
    have hupd_eq :
        ∑ k : Fin M,
          weightedQuadraticFrechetEnergy w (fun n ↦ x n (σ n k)) (Function.update yStar j v k) =
          (∑ k ∈ Finset.univ.erase j,
            weightedQuadraticFrechetEnergy w (fun n ↦ x n (σ n k)) (yStar k)) +
            weightedQuadraticFrechetEnergy w (fun n ↦ x n (σ n j)) v := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), Function.update_self]
      exact congrArg (· + _) (Finset.sum_congr rfl fun k hk ↦
        by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)])
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), hupd_eq] at hmul; linarith
  have hyStar_j :=
    (isMinOn_weightedQuadraticFrechetEnergy_iff_eq_sum_smul hw _ (yStar j)).1 hj_min
  refine ⟨hyStar_j, hyStar_j.trans (Finset.sum_congr rfl fun n _ ↦ congrArg (w n • ·) ?_)⟩
  rw [Finset.sum_eq_single (σ n j)]
  · simp [Equiv.toPEquiv_apply]
  · intro i _ hi
    have h0 : (σ n).permMatrix ℝ j i = 0 := by simp [Equiv.toPEquiv_apply, Ne.symm hi]
    rw [h0, zero_smul]
  · intro hi; exact (hi (Finset.mem_univ _)).elim

end RepairedRestrictedEmpirical

/-! ### 2. Repaired Theorem 2: Exact unrestricted validity for $N = 2$ empirical measures -/

section RepairedTwoMeasures

/-- **Repaired Proposition 2 ($N = 2$ case)**: for two uniform $M$-atom empirical measures on a
separable standard-Borel real normed space `E`, any Birkhoff-optimal permutation $\sigma \in S_M$
between `x 0` and `x 1` produces a uniform $M$-atom empirical measure $\bar{\nu} =
\frac{1}{M}\sum_{j=1}^M \delta_{w_0 \bm{x}_{0, j} + w_1 \bm{x}_{1, \sigma(j)}}$ that is a true
unrestricted global minimizer of the weighted quadratic Wasserstein energy over all of
$\mathcal{P}_2(E)$. -/
theorem exists_perm_isMinOn_weightedQuadraticFrechetEnergy_fin_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [StandardBorelSpace E]
    {M : ℕ} (hM : 0 < M) {w : Fin 2 → ℝ} (hw : MeasureTheory.IsWeightVec w)
    (x : Fin 2 → Fin M → E) :
    ∃ σ : Equiv.Perm (Fin M),
      IsMinOn
        (weightedQuadraticFrechetEnergy w (fun n ↦ MeasureTheory.empiricalMeasureP2 hM (x n)))
        Set.univ
        (MeasureTheory.empiricalMeasureP2 hM
          (fun j : Fin M ↦ w 0 • x 0 j + w 1 • x 1 (σ j))) := by
  set μ₀ := MeasureTheory.empiricalMeasureP2 hM (x 0)
  set μ₁ := MeasureTheory.empiricalMeasureP2 hM (x 1)
  obtain ⟨σ, hσ⟩ := MeasureTheory.exists_perm_wassersteinDist_sq_empiricalMeasureP2_eq
    hM (x 0) (x 1)
  let y : Fin M → E := fun j ↦ w 0 • x 0 j + w 1 • x 1 (σ j)
  set νBar := MeasureTheory.empiricalMeasureP2 hM y
  have hw_sum : w 0 + w 1 = 1 := by simpa [Fin.sum_univ_two] using hw.sum_eq_one
  have hw₀ : 0 ≤ w 0 := hw.nonneg 0
  have hw₁ : 0 ≤ w 1 := hw.nonneg 1
  have hy0 (j : Fin M) : dist (y j) (x 0 j) = w 1 * dist (x 0 j) (x 1 (σ j)) := by
    have hdiff : y j - x 0 j = w 1 • (x 1 (σ j) - x 0 j) := by
      calc w 0 • x 0 j + w 1 • x 1 (σ j) - x 0 j
          = w 0 • x 0 j + w 1 • x 1 (σ j) - (w 0 + w 1) • x 0 j := by rw [hw_sum, one_smul]
        _ = w 1 • (x 1 (σ j) - x 0 j) := by module
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hw₁, dist_comm, dist_eq_norm]
  have hy1 (j : Fin M) : dist (y j) (x 1 (σ j)) = w 0 * dist (x 0 j) (x 1 (σ j)) := by
    have hdiff : y j - x 1 (σ j) = w 0 • (x 0 j - x 1 (σ j)) := by
      calc w 0 • x 0 j + w 1 • x 1 (σ j) - x 1 (σ j)
          = w 0 • x 0 j + w 1 • x 1 (σ j) - (w 0 + w 1) • x 1 (σ j) := by rw [hw_sum, one_smul]
        _ = w 0 • (x 0 j - x 1 (σ j)) := by module
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hw₀, dist_eq_norm]
  have hd0 : dist νBar μ₀ ^ 2 ≤ w 1 ^ 2 * dist μ₀ μ₁ ^ 2 := by
    refine (MeasureTheory.wassersteinDist_sq_empiricalMeasureP2_le_perm hM y (x 0) 1).trans_eq ?_
    simp only [Equiv.Perm.coe_one, id_eq, hy0, mul_pow, ← Finset.mul_sum]; rw [hσ]; ring
  have hd1 : dist νBar μ₁ ^ 2 ≤ w 0 ^ 2 * dist μ₀ μ₁ ^ 2 := by
    refine (MeasureTheory.wassersteinDist_sq_empiricalMeasureP2_le_perm hM y (x 1) σ).trans_eq ?_
    simp only [hy1, mul_pow, ← Finset.mul_sum]; rw [hσ]; ring
  refine ⟨σ, isMinOn_univ_iff.2 fun ν ↦ ?_⟩
  have htri_sq : dist μ₀ μ₁ ^ 2 ≤ (dist ν μ₀ + dist ν μ₁) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg (dist_triangle_left μ₀ μ₁ ν) 2
  have hprod_nonneg : 0 ≤ w 0 * w 1 := mul_nonneg hw₀ hw₁
  have hident : w 0 * dist ν μ₀ ^ 2 + w 1 * dist ν μ₁ ^ 2 =
      (w 0 * dist ν μ₀ - w 1 * dist ν μ₁) ^ 2 + w 0 * w 1 * (dist ν μ₀ + dist ν μ₁) ^ 2 := by
    calc w 0 * dist ν μ₀ ^ 2 + w 1 * dist ν μ₁ ^ 2
        = (w 0 + w 1) * (w 0 * dist ν μ₀ ^ 2 + w 1 * dist ν μ₁ ^ 2) := by rw [hw_sum, one_mul]
      _ = (w 0 * dist ν μ₀ - w 1 * dist ν μ₁) ^ 2 +
            w 0 * w 1 * (dist ν μ₀ + dist ν μ₁) ^ 2 := by ring
  have hlow : w 0 * w 1 * dist μ₀ μ₁ ^ 2 ≤ w 0 * dist ν μ₀ ^ 2 + w 1 * dist ν μ₁ ^ 2 := by
    nlinarith [sq_nonneg (w 0 * dist ν μ₀ - w 1 * dist ν μ₁)]
  have hhigh :
      w 0 * dist νBar μ₀ ^ 2 + w 1 * dist νBar μ₁ ^ 2 ≤ w 0 * w 1 * dist μ₀ μ₁ ^ 2 := by
    calc w 0 * dist νBar μ₀ ^ 2 + w 1 * dist νBar μ₁ ^ 2
        ≤ w 0 * (w 1 ^ 2 * dist μ₀ μ₁ ^ 2) + w 1 * (w 0 ^ 2 * dist μ₀ μ₁ ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hd0 hw₀) (mul_le_mul_of_nonneg_left hd1 hw₁)
      _ = w 0 * w 1 * (w 0 + w 1) * dist μ₀ μ₁ ^ 2 := by ring
      _ = w 0 * w 1 * dist μ₀ μ₁ ^ 2 := by rw [hw_sum, mul_one]
  rw [weightedQuadraticFrechetEnergy_def, weightedQuadraticFrechetEnergy_def,
    Fin.sum_univ_two, Fin.sum_univ_two]
  change (1 / 2 : ℝ) * (w 0 * dist νBar μ₀ ^ 2 + w 1 * dist νBar μ₁ ^ 2) ≤
    (1 / 2 : ℝ) * (w 0 * dist ν μ₀ ^ 2 + w 1 * dist ν μ₁ ^ 2)
  linarith

/-- Fréchet barycenter form of `exists_perm_isMinOn_weightedQuadraticFrechetEnergy_fin_two`. -/
theorem exists_perm_isFrechetBarycenter_empirical_fin_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [StandardBorelSpace E]
    {M : ℕ} (hM : 0 < M) {w : Fin 2 → ℝ≥0} (hw : ∑ n : Fin 2, w n = 1)
    (x : Fin 2 → Fin M → E) :
    ∃ σ : Equiv.Perm (Fin M),
      TauCeti.IsFrechetBarycenter 2
        (∑ n : Fin 2, w n • Measure.dirac (MeasureTheory.empiricalMeasureP2 hM (x n)))
        (MeasureTheory.empiricalMeasureP2 hM
          (fun j : Fin M ↦ (w 0 : ℝ) • x 0 j + (w 1 : ℝ) • x 1 (σ j))) := by
  have hw' : MeasureTheory.IsWeightVec (fun n : Fin 2 ↦ (w n : ℝ)) :=
    ⟨fun n ↦ (w n).coe_nonneg, by rw [← NNReal.coe_one, ← hw]; push_cast; rfl⟩
  obtain ⟨σ, hσ⟩ := exists_perm_isMinOn_weightedQuadraticFrechetEnergy_fin_two hM hw' x
  exact ⟨σ, (isMinOn_weightedQuadraticFrechetEnergy_wasserstein_iff_isFrechetBarycenter w
    (fun n ↦ MeasureTheory.empiricalMeasureP2 hM (x n)) _).1 hσ⟩

end RepairedTwoMeasures

/-! ### 3. Repaired Theorem 3: Exact unrestricted unique validity in dimension $d = 1$ -/

section RepairedOneDimension

private def stepIndex {M : ℕ} (hM : 0 < M) (t : ℝ) : Fin M :=
  ⟨min (M - 1) ⌊(M : ℝ) * t⌋₊,
    Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hM zero_lt_one)⟩

private lemma monotone_stepIndex {M : ℕ} (hM : 0 < M) : Monotone (stepIndex hM) := fun _ _ hst ↦
  le_min (min_le_left _ _)
    ((min_le_right _ _).trans
      (Nat.floor_mono (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg M))))

private lemma map_stepIndex_volume_Ioo {M : ℕ} (hM : 0 < M) :
    (volume.restrict (Set.Ioo (0 : ℝ) 1)).map (stepIndex hM) =
      ∑ j : Fin M, ENNReal.ofReal ((M : ℝ)⁻¹) • Measure.dirac j := by
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.2 hM
  have hmeas : Measurable (stepIndex hM) := (monotone_stepIndex hM).measurable
  rw [← ((volume.restrict (Set.Ioo (0 : ℝ) 1)).map (stepIndex hM)).sum_smul_dirac,
    Measure.sum_fintype]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (· • Measure.dirac j) ?_
  rw [Measure.map_apply hmeas (measurableSet_singleton j),
    Measure.restrict_apply (hmeas (measurableSet_singleton j))]
  have hpre : stepIndex hM ⁻¹' {j} ∩ Set.Ioo (0 : ℝ) 1 =
      Set.Ico ((j.1 : ℝ) / M) (((j.1 : ℝ) + 1) / M) \ {(0 : ℝ)} := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioo,
      Set.mem_sdiff, Set.mem_Ico]
    constructor
    · rintro ⟨hj_eq, ht0, ht1⟩
      have hfl_lt : ⌊(M : ℝ) * t⌋₊ < M := (Nat.floor_lt (by positivity)).2 (by nlinarith)
      have hmin : min (M - 1) ⌊(M : ℝ) * t⌋₊ = ⌊(M : ℝ) * t⌋₊ :=
        min_eq_right (Nat.le_sub_one_of_lt hfl_lt)
      have hfl_eq : ⌊(M : ℝ) * t⌋₊ = j.1 := by
        simpa [stepIndex, hmin] using congrArg Fin.val hj_eq
      have hbounds := (Nat.floor_eq_iff (by positivity)).1 hfl_eq
      rw [mul_comm] at hbounds
      exact ⟨⟨(div_le_iff₀ hM_pos).2 hbounds.1, (lt_div_iff₀ hM_pos).2 hbounds.2⟩, ht0.ne'⟩
    · rintro ⟨⟨hlo, hhi⟩, ht_ne⟩
      have ht0 : 0 < t := lt_of_le_of_ne ((by positivity : (0 : ℝ) ≤ (j.1 : ℝ) / M).trans hlo)
        (Ne.symm ht_ne)
      have hj1_le : (j.1 : ℝ) + 1 ≤ M := by exact_mod_cast j.2
      have hfl_eq : ⌊(M : ℝ) * t⌋₊ = j.1 := (Nat.floor_eq_iff (by positivity)).2
        ⟨by nlinarith [(div_le_iff₀ hM_pos).1 hlo], by nlinarith [(lt_div_iff₀ hM_pos).1 hhi]⟩
      refine ⟨Fin.ext ?_, ht0, hhi.trans_le ((div_le_one hM_pos).2 hj1_le)⟩
      dsimp only [stepIndex]
      rw [hfl_eq]
      exact min_eq_right (Nat.le_sub_one_of_lt j.2)
  rw [hpre, measure_sdiff_null (measure_singleton 0), Real.volume_Ico]
  congr 1; field_simp [hM_pos.ne']; ring

private lemma quantile_uniformProbMeasure_ae_of_monotone {M : ℕ} (hM : 0 < M)
    {x : Fin M → ℝ} (hx : Monotone x) :
    (MeasureTheory.uniformProbMeasure x).quantile =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun t ↦ x (stepIndex hM t) := by
  have hx_meas : Measurable x := measurable_of_countable x
  have hmeas : Measurable (stepIndex hM) := (monotone_stepIndex hM).measurable
  have hmap : MeasureTheory.uniformProbMeasure x =
      (volume.restrict (Set.Ioo (0 : ℝ) 1)).map (fun t ↦ x (stepIndex hM t)) := by
    change _ = (volume.restrict (Set.Ioo (0 : ℝ) 1)).map (x ∘ stepIndex hM)
    rw [← Measure.map_map hx_meas hmeas, map_stepIndex_volume_Ioo hM,
      MeasureTheory.uniformProbMeasure_def, MeasureTheory.finiteProbMeasure_def, Fintype.card_fin]
    have hfin_sum : ∀ s : Finset (Fin M),
        (∑ j ∈ s, ENNReal.ofReal ((M : ℝ)⁻¹) • Measure.dirac j).map x =
          ∑ j ∈ s, ENNReal.ofReal ((M : ℝ)⁻¹) • Measure.dirac (x j) := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          have hfin_s :
              IsFiniteMeasure (∑ j ∈ s, ENNReal.ofReal ((M : ℝ)⁻¹) • Measure.dirac j) :=
            ⟨by simp [ENNReal.mul_lt_top]⟩
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.map_add _ _ hx_meas,
            Measure.map_smul _ hx_meas.aemeasurable, Measure.map_dirac' hx_meas, ih]
    exact (hfin_sum Finset.univ).symm
  rw [hmap]
  exact Measure.quantile_map_volume_Ioo_ae (fun _ _ _ _ hab ↦ hx (monotone_stepIndex hM hab))

/-- **Repaired Proposition 2 ($d = 1$, monotone configurations)**: on $\mathbb{R}$, when every
empirical configuration `x n : Fin M → ℝ` is sorted in nondecreasing order, the pointwise weighted
average $\bar{y}_j = \sum_{n=1}^N w_n x_{n, j}$ defines the **unique** quadratic Wasserstein
barycenter in $\mathcal{P}_2(\mathbb{R})$. -/
theorem isFrechetBarycenter_empirical_real_of_monotone {N M : ℕ} (hM : 0 < M)
    {w : Fin N → ℝ≥0} (hw : ∑ n : Fin N, w n = 1) (x : Fin N → Fin M → ℝ)
    (hx : ∀ n : Fin N, Monotone (x n)) :
    TauCeti.IsFrechetBarycenter 2
      (∑ n : Fin N, w n • Measure.dirac (MeasureTheory.empiricalMeasureP2 hM (x n)))
      (MeasureTheory.empiricalMeasureP2 hM
        (fun j : Fin M ↦ ∑ n : Fin N, (w n : ℝ) * x n j)) := by
  have hy_mono : Monotone (fun j : Fin M ↦ ∑ n : Fin N, (w n : ℝ) * x n j) := fun _ _ hj ↦
    Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (hx n hj) (w n).coe_nonneg
  rw [TauCeti.isFrechetBarycenter_two_iff_quantile_ae_eq hw]
  simp only [MeasureTheory.empiricalMeasureP2_toMeasure]
  have hq_y := quantile_uniformProbMeasure_ae_of_monotone hM hy_mono
  have hq_x : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1), ∀ n : Fin N,
      (MeasureTheory.uniformProbMeasure (x n)).quantile t = x n (stepIndex hM t) :=
    ae_all_iff.2 fun n ↦ quantile_uniformProbMeasure_ae_of_monotone hM (hx n)
  filter_upwards [hq_y, hq_x] with t hyt hxt
  simp only [hyt, hxt]

/-- **Repaired Proposition 2 ($d = 1$, arbitrary configurations via monotone sorting)**: on
$\mathbb{R}$, for any $N > 0, M > 0$ and arbitrary configurations `x : Fin N → Fin M → ℝ`, sorting
each configuration via `σ n := Tuple.sort (x n)` yields the **unique** quadratic Fréchet
barycenter in $\mathcal{P}_2(\mathbb{R})$ with support points
$\bar{y}_j = \sum_{n=1}^N w_n x_{n, \sigma_n(j)}$. -/
theorem isFrechetBarycenter_empirical_real_sort {N M : ℕ} (hM : 0 < M)
    {w : Fin N → ℝ≥0} (hw : ∑ n : Fin N, w n = 1) (x : Fin N → Fin M → ℝ) :
    TauCeti.IsFrechetBarycenter 2
      (∑ n : Fin N, w n • Measure.dirac (MeasureTheory.empiricalMeasureP2 hM (x n)))
      (MeasureTheory.empiricalMeasureP2 hM
        (fun j : Fin M ↦ ∑ n : Fin N, (w n : ℝ) * x n (Tuple.sort (x n) j))) := by
  have hemp_eq : ∀ n : Fin N,
      MeasureTheory.empiricalMeasureP2 hM (x n ∘ Tuple.sort (x n)) =
        MeasureTheory.empiricalMeasureP2 hM (x n) := fun n ↦ by
    apply TauCeti.WassersteinSpace.ext
    apply ProbabilityMeasure.toMeasure_injective
    simp only [MeasureTheory.empiricalMeasureP2_toMeasure, MeasureTheory.uniformProbMeasure_def,
      MeasureTheory.finiteProbMeasure_def]
    exact Equiv.sum_comp (Tuple.sort (x n))
      (fun i ↦ ENNReal.ofReal ((Fintype.card (Fin M) : ℝ)⁻¹) • Measure.dirac (x n i))
  simpa only [hemp_eq, Function.comp_apply] using
    isFrechetBarycenter_empirical_real_of_monotone hM hw
      (fun n ↦ x n ∘ Tuple.sort (x n)) (fun n ↦ Tuple.monotone_sort (x n))

/-- Global minimizer form of `isFrechetBarycenter_empirical_real_sort` in
`TauCeti.WassersteinSpace 2 ℝ`. -/
theorem isMinOn_weightedQuadraticFrechetEnergy_empirical_real_sort {N M : ℕ} (hM : 0 < M)
    {w : Fin N → ℝ} (hw : MeasureTheory.IsWeightVec w) (x : Fin N → Fin M → ℝ) :
    IsMinOn
      (weightedQuadraticFrechetEnergy w (fun n ↦ MeasureTheory.empiricalMeasureP2 hM (x n)))
      Set.univ
      (MeasureTheory.empiricalMeasureP2 hM
        (fun j : Fin M ↦ ∑ n : Fin N, w n * x n (Tuple.sort (x n) j))) := by
  let wNN : Fin N → ℝ≥0 := fun n ↦ ⟨w n, hw.nonneg n⟩
  have hwNN : ∑ n : Fin N, wNN n = 1 := by
    apply NNReal.coe_injective; push_cast; exact hw.sum_eq_one
  exact (isMinOn_weightedQuadraticFrechetEnergy_wasserstein_iff_isFrechetBarycenter wNN
    (fun n ↦ MeasureTheory.empiricalMeasureP2 hM (x n)) _).2
    (isFrechetBarycenter_empirical_real_sort hM hwNN x)

private def euclideanOneMeasurableEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ where
  toFun v := v 0
  invFun r := WithLp.toLp 2 (fun _ : Fin 1 ↦ r)
  left_inv v := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  measurable_toFun := (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
  measurable_invFun := ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
    (continuous_pi fun _ : Fin 1 ↦ continuous_id)).measurable

private lemma isometry_euclideanOneMeasurableEquiv : Isometry euclideanOneMeasurableEquiv := by
  intro u v
  rw [edist_dist, edist_dist]
  congr 1
  rw [EuclideanSpace.dist_eq]
  simp only [Fin.sum_univ_one, Real.dist_eq, Real.sqrt_sq_eq_abs, abs_abs]
  rfl

/-- **Repaired Proposition 2 ($d = 1$ in `EuclideanSpace ℝ (Fin 1)`)**: in dimension $d = 1$,
for any $N > 0, M > 0$ and any weight vector `w`, sorting each configuration along its single
coordinate produces a uniform $M$-atom empirical measure that is a true unrestricted global
minimizer of `weightedQuadraticFrechetEnergy` over
`TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1))`. -/
theorem isMinOn_weightedQuadraticFrechetEnergy_empirical_euclidean_one {N M : ℕ} (hM : 0 < M)
    {w : Fin N → ℝ} (hw : MeasureTheory.IsWeightVec w)
    (x : Fin N → Fin M → EuclideanSpace ℝ (Fin 1)) :
    IsMinOn
      (weightedQuadraticFrechetEnergy w (fun n ↦ MeasureTheory.empiricalMeasureP2 hM (x n)))
      Set.univ
      (MeasureTheory.empiricalMeasureP2 hM
        (fun j : Fin M ↦ ∑ n : Fin N, w n • x n (Tuple.sort (fun i ↦ x n i 0) j))) := by
  let eW := TauCeti.WassersteinSpace.mapIsometryEquiv (p := 2)
    euclideanOneMeasurableEquiv isometry_euclideanOneMeasurableEquiv
  let xR : Fin N → Fin M → ℝ := fun n i ↦ x n i 0
  have hmap_emp : ∀ z : Fin M → EuclideanSpace ℝ (Fin 1),
      eW (MeasureTheory.empiricalMeasureP2 hM z) =
        MeasureTheory.empiricalMeasureP2 hM (fun i ↦ z i 0) := fun z ↦ by
    apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
    rw [TauCeti.WassersteinSpace.mapIsometryEquiv_apply, TauCeti.WassersteinSpace.coe_map,
      ProbabilityMeasure.toMeasure_map, MeasureTheory.empiricalMeasureP2_toMeasure,
      MeasureTheory.empiricalMeasureP2_toMeasure, MeasureTheory.uniformProbMeasure_def,
      MeasureTheory.uniformProbMeasure_def,
      MeasureTheory.map_finiteProbMeasure z _ euclideanOneMeasurableEquiv.measurable]; rfl
  let yStar : Fin M → EuclideanSpace ℝ (Fin 1) :=
    fun j ↦ ∑ n : Fin N, w n • x n (Tuple.sort (xR n) j)
  have hyStar_map : eW (MeasureTheory.empiricalMeasureP2 hM yStar) =
      MeasureTheory.empiricalMeasureP2 hM
        (fun j : Fin M ↦ ∑ n : Fin N, w n * xR n (Tuple.sort (xR n) j)) := by
    rw [hmap_emp]; congr 1; funext j; simp [yStar, xR]
  have hdist : ∀ z : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1)),
      weightedQuadraticFrechetEnergy w (fun n ↦ MeasureTheory.empiricalMeasureP2 hM (x n)) z =
        weightedQuadraticFrechetEnergy w (fun n ↦ MeasureTheory.empiricalMeasureP2 hM (xR n))
          (eW z) := fun z ↦ by
    rw [weightedQuadraticFrechetEnergy_def, weightedQuadraticFrechetEnergy_def]
    exact congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun n _ ↦ by
      rw [← hmap_emp (x n), eW.dist_eq z (MeasureTheory.empiricalMeasureP2 hM (x n))])
  refine isMinOn_univ_iff.2 fun ν ↦ ?_
  have hle := isMinOn_iff.1 (isMinOn_weightedQuadraticFrechetEnergy_empirical_real_sort hM hw xR)
    (eW ν) (Set.mem_univ _)
  rw [← hyStar_map] at hle
  rw [hdist (MeasureTheory.empiricalMeasureP2 hM yStar), hdist ν]
  exact hle

end RepairedOneDimension

end Papers.arxiv_2511_21466
