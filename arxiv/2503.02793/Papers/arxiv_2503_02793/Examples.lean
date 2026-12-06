module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Salez, Pierre Youssef, "Intrinsic
   regularity in the discrete log-Sobolev inequality", arXiv:2503.02793v1,
   https://arxiv.org/abs/2503.02793v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02793.CurvatureLSI

/-!
# Sharpness Family, Two-State Swap Counterexample, and Joint Non-Vacuity Witnesses

Concrete families and witnesses for Justin Salez and Pierre Youssef, *Intrinsic regularity in the
discrete log-Sobolev inequality* (`arXiv:2503.02793`), proved under standard Lean axioms:

1. **Rank-one sharpness family (Remark 2)**: for any fully-supported probability distribution $\pi$
   on a finite state space, the rank-one transition matrix $T(x, y) = \pi(y)$ has sparsity
   parameter $d = 1 / \pi_\star$, Bakry–Émery curvature $\kappa \ge 1/2$, Ollivier–Ricci curvature
   $\tilde{\kappa} \ge 1$, relaxation time $\mathrm{t}_{\mathrm{rel}} = 1$, modified
   log-Sobolev constant $\mathrm{t}_{\mathrm{MLS}} \in [1/2, 1]$, and log-Sobolev constant
   $\log(1 / \pi_\star) \le \mathrm{t}_{\mathrm{LS}} \le 66 \log(1 / \pi_\star)$ whenever
   $d \ge 2$ (`rankOneMatrix`, `sparsityParam_rankOne`, `relaxationTime_rankOne`,
   `invModLogSobolevConst_rankOne_bounds`, `invLogSobolevConst_rankOne_bounds`).
2. **Two-state deterministic swap chain counterexample (`README.md#formalization-notes`)**: on
   `Fin 2` with uniform
   stationary distribution $\pi = (1/2, 1/2)$, the transition matrix
   $T = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ is irreducible and reversible with
   $|\mathbb{X}| = 2 \ne 1$, $d = 1$ ($\log d = 0$), $\mathrm{t}_{\mathrm{rel}} = 1/2$,
   $\mathrm{t}_{\mathrm{MLS}} = 1/4$, $\mathrm{t}_{\mathrm{LS}} = 1$, $\kappa = 2$, and
   $\tilde{\kappa} = 2$, disproving the unguarded $\log d$ upper bounds when $d = 1$
   (`swapMatrix2`, `sparsityParam_swapMatrix2`, `invLogSobolevConst_swapMatrix2`,
   `invModLogSobolevConst_swapMatrix2`, `bakryEmeryCurvature_swapMatrix2`,
   `ollivierRicciCurvature_swapMatrix2`, `not_theorem2_unconditional_on_swapMatrix2`,
   `not_theorem3_unconditional_on_swapMatrix2`).
3. **Joint non-vacuity witness on `Fin 3`**: the uniform rank-one chain on `Fin 3` simultaneously
   satisfies irreducibility, reversibility, $d = 3 \ge 2$, $\kappa \ge 1/2 > 0$,
   $\tilde{\kappa} \ge 1 > 0$, and $\log 3 \le \mathrm{t}_{\mathrm{LS}} \le 66 \log 3$
   (`uniformMatrix3`, `uniformProb3`, `joint_nonvacuity_witness_fin3`).

## Main declarations

* `Papers.arxiv_2503_02793.rankOneMatrix`, `Papers.arxiv_2503_02793.minProb`,
  `Papers.arxiv_2503_02793.sparsityParam_rankOne`,
  `Papers.arxiv_2503_02793.relaxationTime_rankOne`,
  `Papers.arxiv_2503_02793.invModLogSobolevConst_rankOne_bounds`,
  `Papers.arxiv_2503_02793.invLogSobolevConst_rankOne_bounds` (Remark 2).
* `Papers.arxiv_2503_02793.swapMatrix2`, `Papers.arxiv_2503_02793.uniformProb2`,
  `Papers.arxiv_2503_02793.sparsityParam_swapMatrix2`,
  `Papers.arxiv_2503_02793.invLogSobolevConst_swapMatrix2`,
  `Papers.arxiv_2503_02793.invModLogSobolevConst_swapMatrix2`,
  `Papers.arxiv_2503_02793.bakryEmeryCurvature_swapMatrix2`,
  `Papers.arxiv_2503_02793.ollivierRicciCurvature_swapMatrix2`,
  `Papers.arxiv_2503_02793.not_theorem2_unconditional_on_swapMatrix2`,
  `Papers.arxiv_2503_02793.not_theorem3_unconditional_on_swapMatrix2`,
  `Papers.arxiv_2503_02793.not_conjecture1_unconditional_on_swapMatrix2`.
* `Papers.arxiv_2503_02793.uniformMatrix3`, `Papers.arxiv_2503_02793.uniformProb3`,
  `Papers.arxiv_2503_02793.joint_nonvacuity_witness_fin3`.
* `Papers.arxiv_2503_02793.cycleMatrix3`,
  `Papers.arxiv_2503_02793.cycle3_genDirichletForm_ne_dirichletForm`,
  `Papers.arxiv_2503_02793.cycle3_nonreversible_remark3` (Remark 3 witness).

## Source correspondence

* `main.tex`, Section 1 (line 109): remark that $d \ge 2$ unless
  $|\mathbb{X}| = 1$, together with the `Fin 2` deterministic swap chain `swapMatrix2` ($d = 1$,
  $\mathrm{t}_{\mathrm{LS}} = 1$, $\mathrm{t}_{\mathrm{MLS}} = 1/4$, $\kappa = 2$) refuting the
  unguarded $\log d$ upper bounds (`not_theorem2_unconditional_on_swapMatrix2`,
  `not_theorem3_unconditional_on_swapMatrix2`, `not_conjecture1_unconditional_on_swapMatrix2`).
* `main.tex`, Section 1 (lines 142–150): Remark 2 (Sharpness on the
  rank-one chain $T(x, y) = \pi(y)$) and Remark 3 (Non-reversible 3-cycle witness).
-/

public section

open scoped BigOperators Matrix NNReal Topology
open Filter Finset ProbabilityTheory

namespace Papers.arxiv_2503_02793

/-! ### 1. Rank-one sharpness family (Remark 2) -/

section RankOneSharpness

/-- Rank-one transition matrix $T(x, y) = \pi(y)$ associated with a weight vector $\pi$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def rankOneMatrix {X : Type*} (π : X → ℝ) : Matrix X X ℝ :=
  Matrix.of fun _ y ↦ π y
lemma rankOneMatrix_def {X : Type*} (π : X → ℝ) :
    rankOneMatrix π = Matrix.of fun _ y ↦ π y := rfl
@[simp] lemma rankOneMatrix_apply {X : Type*} (π : X → ℝ) (x y : X) :
    rankOneMatrix π x y = π y := rfl

section FiniteRankOne

/-- The rank-one transition matrix $T(x, y) = \pi(y)$ is row-stochastic for any probability
distribution $\pi$. -/
theorem isStochasticMatrix_rankOne {X : Type*} [Fintype X] {π : X → ℝ} (hπ : IsProbDist π) :
    IsStochasticMatrix (rankOneMatrix π) :=
  ⟨fun _ y ↦ hπ.nonneg y, fun _ ↦ hπ.sum_eq_one⟩

/-- Detailed balance of `rankOneMatrix π` with respect to `π`. -/
theorem isReversibleMeasure_rankOne {X : Type*} (π : X → ℝ) :
    IsReversibleMeasure (rankOneMatrix π) π := fun x y ↦ by
  simp only [rankOneMatrix_apply]; ring

/-- Irreducibility of `rankOneMatrix π` when $\pi(x) > 0$ for every $x \in X$. -/
theorem isIrreducible_rankOne {X : Type*} [Finite X] {π : X → ℝ} (hpos : ∀ x, 0 < π x) :
    (rankOneMatrix π).IsIrreducible := by
  classical
  let := Fintype.ofFinite X
  refine (Matrix.isIrreducible_iff_exists_pow_pos fun _ y ↦ (hpos y).le).mpr fun x y ↦ ?_
  refine ⟨1, zero_lt_one, ?_⟩
  change 0 < (rankOneMatrix π ^ 1) x y
  rw [pow_one, rankOneMatrix_apply]; exact hpos y

variable {X : Type*} [Fintype X]

/-- Minimum probability $\pi_\star := \min_{x \in X} \pi(x)$ on a nonempty finite state space. -/
@[expose, nolint defsWithUnderscore]
noncomputable def minProb [Nonempty X] (π : X → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty π
lemma minProb_def [Nonempty X] (π : X → ℝ) :
    minProb π = Finset.univ.inf' Finset.univ_nonempty π := rfl

lemma minProb_le [Nonempty X] (π : X → ℝ) (x : X) : minProb π ≤ π x :=
  Finset.inf'_le π (Finset.mem_univ x)

lemma exists_eq_minProb [Nonempty X] (π : X → ℝ) : ∃ x : X, π x = minProb π := by
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty π
  exact ⟨x, hx.symm⟩

lemma minProb_pos [Nonempty X] {π : X → ℝ} (hpos : ∀ x, 0 < π x) : 0 < minProb π := by
  obtain ⟨x, hx⟩ := exists_eq_minProb π; rw [← hx]; exact hpos x

/-- Sparsity parameter $d = 1 / \pi_\star$ of the rank-one chain $T(x, y) = \pi(y)$
(**Remark 2**). -/
theorem sparsityParam_rankOne [Nonempty X] {π : X → ℝ} (hpos : ∀ x, 0 < π x) :
    sparsityParam (rankOneMatrix π) = (minProb π)⁻¹ := by
  have hm_pos := minProb_pos hpos
  refine le_antisymm ?_ ?_
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨x, y, _, heq⟩ := exists_pos_one_div_eq_sparsityParam (T := rankOneMatrix π)
      ⟨x₀, x₀, by rw [rankOneMatrix_apply]; exact hpos x₀⟩
    rw [← heq, rankOneMatrix_apply, one_div]
    exact inv_anti₀ hm_pos (minProb_le π y)
  · obtain ⟨y, hy⟩ := exists_eq_minProb π
    rw [← hy, ← one_div]
    exact one_div_le_sparsityParam_of_pos (T := rankOneMatrix π) (x := y) (y := y)
      (by rw [rankOneMatrix_apply]; exact hpos y)

/-- For the rank-one chain $T(x, y) = \pi(y)$, the Dirichlet energy equals the variance
$\mathcal{E}(f) = \mathrm{Var}_\pi(f)$. -/
theorem dirichletEnergy_rankOne_eq_l2Var {π : X → ℝ} (hπ : IsProbDist π) (f : X → ℝ) :
    dirichletEnergy (rankOneMatrix π) π f = l2Var π f := by
  rw [dirichletEnergy_apply, expectation_apply, l2Var_def, l2Inner_def, l2Inner_def]
  have hrow (x : X) :
      π x * carreDuChamp (rankOneMatrix π) f x =
        (1 / 2 : ℝ) * (π x * ∑ y : X, π y * f y ^ 2) -
          (π x * f x) * (∑ y : X, π y * f y) +
          (1 / 2 : ℝ) * (π x * f x ^ 2) := by
    rw [carreDuChamp_apply]; simp only [rankOneMatrix_apply]
    have hsum : ∑ y : X, π y * (f y - f x) ^ 2 =
        (∑ y : X, π y * f y ^ 2) - 2 * f x * (∑ y : X, π y * f y) + f x ^ 2 := by
      calc ∑ y : X, π y * (f y - f x) ^ 2
          = ∑ y : X, (π y * f y ^ 2 - 2 * f x * (π y * f y) + π y * f x ^ 2) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (∑ y : X, π y * f y ^ 2) - (∑ y : X, 2 * f x * (π y * f y)) +
              (∑ y : X, π y * f x ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (∑ y : X, π y * f y ^ 2) - 2 * f x * (∑ y : X, π y * f y) +
              (∑ y : X, π y) * f x ^ 2 := by
            rw [← Finset.mul_sum, ← Finset.sum_mul]
        _ = (∑ y : X, π y * f y ^ 2) - 2 * f x * (∑ y : X, π y * f y) + f x ^ 2 := by
            rw [hπ.sum_eq_one, one_mul]
    rw [hsum]; ring
  simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    hπ.sum_eq_one, mul_one, one_mul]
  have hsq : ∑ x : X, π x * (f x * f x) = ∑ x : X, π x * f x ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsq]; ring

/-- Exact relaxation time $\mathrm{t}_{\mathrm{rel}} = 1$ for any nontrivial rank-one chain
$T(x, y) = \pi(y)$. -/
theorem relaxationTime_rankOne [Nontrivial X] {π : X → ℝ} (hπ : IsProbDist π)
    (hpos : ∀ x, 0 < π x) :
    relaxationTime (rankOneMatrix π) π = 1 := by
  have hT := isStochasticMatrix_rankOne hπ
  have hIrr := isIrreducible_rankOne hpos
  have hrev := isReversibleMeasure_rankOne π
  refine le_antisymm ?_ ?_
  · refine (isLeast_relaxationTime hT hIrr hπ hrev).2 ⟨zero_le_one, fun f ↦ ?_⟩
    rw [dirichletEnergy_rankOne_eq_l2Var hπ f, one_mul]
  · classical
    obtain ⟨a, b, hab⟩ := exists_pair_ne X
    let f : X → ℝ := fun z ↦ if z = a then 1 else 0
    have hnc : ¬ ∃ c : ℝ, f = fun _ ↦ c := fun ⟨c, hc⟩ ↦ by
      have ha := congrFun hc a; have hb := congrFun hc b
      simp [f, hab.symm] at ha hb; linarith
    have hvar_pos : 0 < l2Var π f :=
      lt_of_le_of_ne (l2Var_nonneg hπ f) (Ne.symm fun h0 ↦ hnc
        ((l2Var_eq_zero_iff_const hπ hpos f).mp h0))
    have hle := l2Var_le_relaxationTime_mul hT hIrr hπ hrev f
    rw [dirichletEnergy_rankOne_eq_l2Var hπ f] at hle
    exact le_of_mul_le_mul_right (by linarith) hvar_pos

/-- Exact MLSI energy identity for the rank-one chain $T(x, y) = \pi(y)$:
$\mathcal{E}(f, \log f) = \mathbf{E}_\pi[f \log f] - \mathbf{E}_\pi[f]\,\mathbf{E}_\pi[\log f]$.
-/
theorem dirichletForm_log_rankOne {π : X → ℝ} (hπ : IsProbDist π) (f : X → ℝ) :
    dirichletForm (rankOneMatrix π) π f (fun x ↦ Real.log (f x)) =
      expectation π (fun x ↦ f x * Real.log (f x)) -
        expectation π f * expectation π (fun x ↦ Real.log (f x)) := by
  rw [dirichletForm_apply, expectation_apply, expectation_apply, expectation_apply]
  have hrow (x : X) :
      π x * ((1 / 2 : ℝ) * ∑ y : X, rankOneMatrix π x y * (f y - f x) *
        (Real.log (f y) - Real.log (f x))) =
        (1 / 2 : ℝ) * (π x * ∑ y : X, π y * (f y * Real.log (f y))) -
          (1 / 2 : ℝ) * (π x * f x) * (∑ y : X, π y * Real.log (f y)) -
          (1 / 2 : ℝ) * (π x * Real.log (f x)) * (∑ y : X, π y * f y) +
          (1 / 2 : ℝ) * (π x * (f x * Real.log (f x))) := by
    simp only [rankOneMatrix_apply]
    have hsum : ∑ y : X, π y * (f y - f x) * (Real.log (f y) - Real.log (f x)) =
        (∑ y : X, π y * (f y * Real.log (f y))) - f x * (∑ y : X, π y * Real.log (f y)) -
          Real.log (f x) * (∑ y : X, π y * f y) + f x * Real.log (f x) := by
      calc ∑ y : X, π y * (f y - f x) * (Real.log (f y) - Real.log (f x))
          = ∑ y : X, (π y * (f y * Real.log (f y)) - f x * (π y * Real.log (f y)) -
              Real.log (f x) * (π y * f y) + π y * (f x * Real.log (f x))) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (∑ y : X, π y * (f y * Real.log (f y))) -
              (∑ y : X, f x * (π y * Real.log (f y))) -
              (∑ y : X, Real.log (f x) * (π y * f y)) +
              (∑ y : X, π y * (f x * Real.log (f x))) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
        _ = (∑ y : X, π y * (f y * Real.log (f y))) -
              f x * (∑ y : X, π y * Real.log (f y)) -
              Real.log (f x) * (∑ y : X, π y * f y) +
              (∑ y : X, π y) * (f x * Real.log (f x)) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
        _ = (∑ y : X, π y * (f y * Real.log (f y))) -
              f x * (∑ y : X, π y * Real.log (f y)) -
              Real.log (f x) * (∑ y : X, π y * f y) + f x * Real.log (f x) := by
            rw [hπ.sum_eq_one, one_mul]
    rw [hsum]; ring
  simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    hπ.sum_eq_one]
  simp_rw [← Finset.mul_sum]
  ring

/-- Constant-order bounds $1 / 2 \le \mathrm{t}_{\mathrm{MLS}} \le 1$ for any nontrivial
rank-one chain $T(x, y) = \pi(y)$ (**Remark 2**). -/
theorem invModLogSobolevConst_rankOne_bounds [Nontrivial X] {π : X → ℝ} (hπ : IsProbDist π)
    (hpos : ∀ x, 0 < π x) :
    1 / 2 ≤ invModLogSobolevConst (rankOneMatrix π) π ∧
      invModLogSobolevConst (rankOneMatrix π) π ≤ 1 := by
  have hT := isStochasticMatrix_rankOne hπ
  have hIrr := isIrreducible_rankOne hpos
  have hrev := isReversibleMeasure_rankOne π
  refine ⟨?_, ?_⟩
  · have h1 := relaxationTime_rankOne hπ hpos
    have h2 := relaxationTime_le_two_mul_invModLogSobolevConst hT hIrr hπ hrev
    linarith
  · refine (isLeast_invModLogSobolevConst hT hIrr hπ hrev).2 ⟨zero_le_one, fun f hf ↦ ?_⟩
    rw [one_mul, entropy_def, dirichletForm_log_rankOne hπ f]
    obtain ⟨x₀⟩ := hπ.nonempty
    have hEf_pos : 0 < expectation π f := by
      rw [expectation_apply]
      exact (mul_pos (hpos x₀) (hf x₀)).trans_le
        (Finset.single_le_sum (fun x _ ↦ mul_nonneg (hπ.nonneg x) (hf x).le) (Finset.mem_univ x₀))
    have hjen : expectation π (fun x ↦ Real.log (f x)) ≤ Real.log (expectation π f) := by
      have hsub : expectation π (fun x ↦ Real.log (f x) - Real.log (expectation π f)) ≤ 0 := by
        calc expectation π (fun x ↦ Real.log (f x) - Real.log (expectation π f))
            = expectation π (fun x ↦ Real.log (f x / expectation π f)) := by
              congr 1; ext x; exact (Real.log_div (hf x).ne' hEf_pos.ne').symm
          _ ≤ expectation π (fun x ↦ f x / expectation π f - 1) :=
              expectation_mono hπ.nonneg fun x ↦
                Real.log_le_sub_one_of_pos (div_pos (hf x) hEf_pos)
          _ = 0 := by
              rw [expectation_apply]
              calc ∑ x : X, π x * (f x / expectation π f - 1)
                  = (∑ x : X, π x * f x) * (expectation π f)⁻¹ - ∑ x : X, π x := by
                    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, div_eq_mul_inv, ← mul_assoc,
                      ← Finset.sum_mul]
                _ = 0 := by
                    rw [← expectation_apply, mul_inv_cancel₀ hEf_pos.ne', hπ.sum_eq_one, sub_self]
      have hexp_sub : expectation π (fun x ↦ Real.log (f x) - Real.log (expectation π f)) =
          expectation π (fun x ↦ Real.log (f x)) - Real.log (expectation π f) := by
        rw [show (fun x ↦ Real.log (f x) - Real.log (expectation π f)) =
            (fun x ↦ Real.log (f x)) - fun _ ↦ Real.log (expectation π f) from rfl,
          expectation_sub, expectation_const hπ]
      linarith
    have := mul_le_mul_of_nonneg_left hjen hEf_pos.le
    linarith

/-- Logarithmic-order bounds
$\log(1 / \pi_\star) \le \mathrm{t}_{\mathrm{LS}} \le 66 \log(1 / \pi_\star)$
for any nontrivial rank-one chain $T(x, y) = \pi(y)$ with $1 / \pi_\star \ge 2$ (**Remark 2**). -/
theorem invLogSobolevConst_rankOne_bounds [Nontrivial X] {π : X → ℝ} (hπ : IsProbDist π)
    (hpos : ∀ x, 0 < π x) (hd : 2 ≤ (minProb π)⁻¹) :
    Real.log ((minProb π)⁻¹) ≤ invLogSobolevConst (rankOneMatrix π) π ∧
      invLogSobolevConst (rankOneMatrix π) π ≤ 66 * Real.log ((minProb π)⁻¹) := by
  have hT := isStochasticMatrix_rankOne hπ
  have hIrr := isIrreducible_rankOne hpos
  have hrev := isReversibleMeasure_rankOne π
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx⟩ := exists_eq_minProb π
    rw [← hx]
    exact log_inv_prob_le_invLogSobolevConst hT hIrr hπ hrev x
  · have hsp : sparsityParam (rankOneMatrix π) = (minProb π)⁻¹ := sparsityParam_rankOne hpos
    have hbe : HasBakryEmeryCurvature (rankOneMatrix π) (1 / 2) :=
      hasBakryEmeryCurvature_rankOne_half hπ
    have hth3 := invLogSobolevConst_le_of_hasBakryEmeryCurvature hT hIrr hπ hrev hbe
      (by norm_num : (0 : ℝ) < 1 / 2) (hsp ▸ hd)
    rw [hsp] at hth3
    linarith [show 33 * Real.log ((minProb π)⁻¹) / (1 / 2 : ℝ) =
      66 * Real.log ((minProb π)⁻¹) by ring]

end FiniteRankOne

end RankOneSharpness

/-! ### 2. Two-state deterministic swap chain counterexample (`README.md#formalization-notes`) -/

section TwoStateSwapCounterexample

/-- Deterministic two-state swap transition matrix
$T = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ on `Fin 2`. -/
@[expose, nolint defsWithUnderscore]
def swapMatrix2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1
lemma swapMatrix2_def :
    swapMatrix2 = Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1 := rfl
@[simp] lemma swapMatrix2_apply (i j : Fin 2) :
    swapMatrix2 i j = if i = j then 0 else 1 := rfl

/-- Uniform stationary probability distribution $\pi = (1/2, 1/2)$ on `Fin 2`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def uniformProb2 : Fin 2 → ℝ := fun _ ↦ 1 / 2
lemma uniformProb2_def : uniformProb2 = fun _ : Fin 2 ↦ (1 / 2 : ℝ) := rfl
@[simp] lemma uniformProb2_apply (i : Fin 2) : uniformProb2 i = 1 / 2 := rfl

/-- `swapMatrix2` is row-stochastic. -/
theorem isStochasticMatrix_swapMatrix2 : IsStochasticMatrix swapMatrix2 := by
  refine ⟨fun i j ↦ by simp; split_ifs <;> norm_num, fun i ↦ ?_⟩
  fin_cases i <;> simp [Fin.sum_univ_two]

/-- `swapMatrix2` is irreducible. -/
theorem isIrreducible_swapMatrix2 : swapMatrix2.IsIrreducible := by
  refine (Matrix.isIrreducible_iff_exists_pow_pos isStochasticMatrix_swapMatrix2.nonneg).mpr
    fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · refine ⟨2, by norm_num, ?_⟩
    rw [pow_two, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  · refine ⟨1, by norm_num, ?_⟩
    rw [pow_one]; norm_num
  · refine ⟨1, by norm_num, ?_⟩
    rw [pow_one]; norm_num
  · refine ⟨2, by norm_num, ?_⟩
    rw [pow_two, Matrix.mul_apply, Fin.sum_univ_two]; norm_num

/-- `uniformProb2` is a probability distribution on `Fin 2`. -/
theorem isProbDist_uniformProb2 : IsProbDist uniformProb2 :=
  ⟨fun _ ↦ by norm_num, by simp⟩

/-- `swapMatrix2` is reversible with respect to `uniformProb2`. -/
theorem isReversibleMeasure_swapMatrix2 : IsReversibleMeasure swapMatrix2 uniformProb2 :=
  fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num

/-- `swapMatrix2` is a two-state zero-diagonal swap chain (`IsTwoStateSwap swapMatrix2`). -/
theorem isTwoStateSwap_swapMatrix2 : IsTwoStateSwap swapMatrix2 :=
  ⟨by decide, fun i ↦ by fin_cases i <;> simp⟩

/-- Exact sparsity parameter $d(\mathrm{swapMatrix2}) = 1$ (so $\log d = 0$). -/
theorem sparsityParam_swapMatrix2 : sparsityParam swapMatrix2 = 1 := by
  refine le_antisymm ?_ (one_le_sparsityParam isStochasticMatrix_swapMatrix2)
  obtain ⟨i, j, hij, heq⟩ := exists_pos_one_div_eq_sparsityParam (T := swapMatrix2) ⟨0, 1, by simp⟩
  rw [← heq]
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- Exact Dirichlet energy $\mathcal{E}(f) = \frac{1}{2}(f(1) - f(0))^2$ for `swapMatrix2`. -/
theorem dirichletEnergy_swapMatrix2 (f : Fin 2 → ℝ) :
    dirichletEnergy swapMatrix2 uniformProb2 f = (1 / 2 : ℝ) * (f 1 - f 0) ^ 2 := by
  simp only [dirichletEnergy_apply, expectation_apply, carreDuChamp_apply,
    Fin.sum_univ_two, uniformProb2_apply, swapMatrix2_apply]
  norm_num; ring

/-- Exact variance $\mathrm{Var}_\pi(f) = \frac{1}{4}(f(1) - f(0))^2$ for `uniformProb2`. -/
theorem l2Var_uniformProb2 (f : Fin 2 → ℝ) :
    l2Var uniformProb2 f = (1 / 4 : ℝ) * (f 1 - f 0) ^ 2 := by
  rw [l2Var_def, l2Inner_def, l2Inner_def]
  simp only [Fin.sum_univ_two, uniformProb2_apply]; ring

/-- Exact relaxation time $\mathrm{t}_{\mathrm{rel}}(\mathrm{swapMatrix2}) = 1 / 2$. -/
theorem relaxationTime_swapMatrix2 : relaxationTime swapMatrix2 uniformProb2 = 1 / 2 := by
  have hT := isStochasticMatrix_swapMatrix2
  have hIrr := isIrreducible_swapMatrix2
  have hπ := isProbDist_uniformProb2
  have hrev := isReversibleMeasure_swapMatrix2
  refine le_antisymm ?_ ?_
  · refine (isLeast_relaxationTime hT hIrr hπ hrev).2 ⟨by norm_num, fun f ↦ ?_⟩
    rw [l2Var_uniformProb2, dirichletEnergy_swapMatrix2]; nlinarith [sq_nonneg (f 1 - f 0)]
  · have hle := l2Var_le_relaxationTime_mul hT hIrr hπ hrev (fun i : Fin 2 ↦ (i : ℝ))
    rw [l2Var_uniformProb2, dirichletEnergy_swapMatrix2] at hle
    norm_num at hle; linarith

private lemma hasDerivAt_sqrt' {t : ℝ} (ht : 0 < t) :
    HasDerivAt Real.sqrt (2 * Real.sqrt t)⁻¹ t := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hcont : Tendsto (fun s : ℝ ↦ (Real.sqrt s + Real.sqrt t)⁻¹) (𝓝[≠] t)
      (𝓝 (2 * Real.sqrt t)⁻¹) := by
    have h1 : Tendsto (fun s : ℝ ↦ Real.sqrt s + Real.sqrt t) (𝓝[≠] t)
        (𝓝 (Real.sqrt t + Real.sqrt t)) :=
      ((Real.continuous_sqrt.tendsto t).mono_left nhdsWithin_le_nhds).add tendsto_const_nhds
    have hne : Real.sqrt t + Real.sqrt t ≠ 0 := by positivity
    simpa [two_mul] using h1.inv₀ hne
  refine hcont.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht), self_mem_nhdsWithin] with s (hs : 0 < s)
    (hne : s ≠ t)
  have hden1 : Real.sqrt s + Real.sqrt t ≠ 0 := by positivity
  rw [slope_def_field, inv_eq_one_div, div_eq_div_iff hden1 (sub_ne_zero.mpr hne)]
  have hsq : (Real.sqrt s - Real.sqrt t) * (Real.sqrt s + Real.sqrt t) = s - t := by
    nlinarith [Real.mul_self_sqrt hs.le, Real.mul_self_sqrt ht.le]
  linarith

private lemma twoPoint_logSobolev_unit {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ((1 - s) / 2) * Real.log (1 - s) + ((1 + s) / 2) * Real.log (1 + s) ≤
      1 - Real.sqrt (1 - s ^ 2) := by
  let h : ℝ → ℝ := fun t ↦
    (1 - Real.sqrt (1 - t ^ 2)) - (((1 - t) / 2) * Real.log (1 - t) +
      ((1 + t) / 2) * Real.log (1 + t))
  let h' : ℝ → ℝ := fun t ↦ t / Real.sqrt (1 - t ^ 2) - (1 / 2) * Real.log ((1 + t) / (1 - t))
  let h'' : ℝ → ℝ := fun t ↦ (1 - Real.sqrt (1 - t ^ 2)) / ((1 - t ^ 2) * Real.sqrt (1 - t ^ 2))
  have hderiv1 : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt h (h' t) t := fun t ht ↦ by
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have h1pt : 0 < 1 + t := by linarith [ht.1]
    have hq : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hsq_in : HasDerivAt (fun r : ℝ ↦ 1 - r ^ 2) (-2 * t) t := by
      simpa using ((hasDerivAt_pow 2 t).const_sub 1).congr_deriv (by ring)
    have hsq_d : HasDerivAt (fun r : ℝ ↦ Real.sqrt (1 - r ^ 2)) (-t / Real.sqrt (1 - t ^ 2)) t :=
      ((hasDerivAt_sqrt' hq).comp t hsq_in).congr_deriv (by ring)
    have ha : HasDerivAt (fun r : ℝ ↦ ((1 - r) / 2) * Real.log (1 - r))
        ((-1 / 2) * Real.log (1 - t) - 1 / 2) t := by
      have ha1 : HasDerivAt (fun r : ℝ ↦ (1 - r) / 2) (-1 / 2) t := by
        simpa using (((hasDerivAt_id t).const_sub 1).div_const 2).congr_deriv (by ring)
      have ha2 : HasDerivAt (fun r : ℝ ↦ Real.log (1 - r)) (-(1 - t)⁻¹) t :=
        ((Real.hasDerivAt_log h1t.ne').comp t
          ((hasDerivAt_id t).const_sub 1)).congr_deriv (by ring)
      refine (ha1.mul ha2).congr_deriv ?_
      field_simp [h1t.ne']; ring
    have hb : HasDerivAt (fun r : ℝ ↦ ((1 + r) / 2) * Real.log (1 + r))
        ((1 / 2) * Real.log (1 + t) + 1 / 2) t := by
      have hb1 : HasDerivAt (fun r : ℝ ↦ (1 + r) / 2) (1 / 2) t := by
        simpa using (((hasDerivAt_id t).const_add 1).div_const 2).congr_deriv (by ring)
      have hb2 : HasDerivAt (fun r : ℝ ↦ Real.log (1 + r)) ((1 + t)⁻¹) t :=
        ((Real.hasDerivAt_log h1pt.ne').comp t
          ((hasDerivAt_id t).const_add 1)).congr_deriv (by ring)
      refine (hb1.mul hb2).congr_deriv ?_
      field_simp [h1pt.ne']
    refine ((hsq_d.const_sub 1).sub (ha.add hb)).congr_deriv ?_
    dsimp only [h']
    rw [Real.log_div h1pt.ne' h1t.ne']; ring
  have hderiv2 : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt h' (h'' t) t := fun t ht ↦ by
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have h1pt : 0 < 1 + t := by linarith [ht.1]
    have hq : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hsq_in : HasDerivAt (fun r : ℝ ↦ 1 - r ^ 2) (-2 * t) t := by
      simpa using ((hasDerivAt_pow 2 t).const_sub 1).congr_deriv (by ring)
    have hsq_d : HasDerivAt (fun r : ℝ ↦ Real.sqrt (1 - r ^ 2)) (-t / Real.sqrt (1 - t ^ 2)) t :=
      ((hasDerivAt_sqrt' hq).comp t hsq_in).congr_deriv (by ring)
    have hq1 : HasDerivAt (fun r : ℝ ↦ r / Real.sqrt (1 - r ^ 2))
        (1 / ((1 - t ^ 2) * Real.sqrt (1 - t ^ 2))) t := by
      refine ((hasDerivAt_id t).div hsq_d (Real.sqrt_pos.mpr hq).ne').congr_deriv ?_
      have hsr : Real.sqrt (1 - t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
      have hsq2 : Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - t ^ 2) = 1 - t ^ 2 :=
        Real.mul_self_sqrt hq.le
      calc (1 * Real.sqrt (1 - t ^ 2) - t * (-t / Real.sqrt (1 - t ^ 2))) /
              (Real.sqrt (1 - t ^ 2)) ^ 2
          = (Real.sqrt (1 - t ^ 2) + t ^ 2 / Real.sqrt (1 - t ^ 2)) /
              (Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - t ^ 2)) := by ring
        _ = (Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - t ^ 2) + t ^ 2) /
              ((Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - t ^ 2)) * Real.sqrt (1 - t ^ 2)) := by
            field_simp [hsr]
        _ = 1 / ((1 - t ^ 2) * Real.sqrt (1 - t ^ 2)) := by rw [hsq2]; ring
    have hlog_eq : (fun r : ℝ ↦ (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r))) =ᶠ[𝓝 t]
        fun r : ℝ ↦ (1 / 2 : ℝ) * (Real.log (1 + r) - Real.log (1 - r)) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
      rw [Real.log_div (by linarith [hr.1]) (by linarith [hr.2])]
    have hq2 : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r)))
        (1 / (1 - t ^ 2)) t := by
      have ha : HasDerivAt (fun r : ℝ ↦ Real.log (1 + r)) ((1 + t)⁻¹) t :=
        ((Real.hasDerivAt_log h1pt.ne').comp t
          ((hasDerivAt_id t).const_add 1)).congr_deriv (by ring)
      have hb : HasDerivAt (fun r : ℝ ↦ Real.log (1 - r)) (-(1 - t)⁻¹) t :=
        ((Real.hasDerivAt_log h1t.ne').comp t
          ((hasDerivAt_id t).const_sub 1)).congr_deriv (by ring)
      refine (((ha.sub hb).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq hlog_eq).congr_deriv ?_
      have hprod : 1 - t ^ 2 = (1 + t) * (1 - t) := by ring
      rw [hprod]; field_simp [h1pt.ne', h1t.ne']; ring
    refine (hq1.sub hq2).congr_deriv ?_
    dsimp only [h'']
    have hsr : Real.sqrt (1 - t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
    have hqne : 1 - t ^ 2 ≠ 0 := hq.ne'
    field_simp [hsr, hqne]
  have hh'_mono : MonotoneOn h' (Set.Icc 0 s) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
      (fun t ht ↦
        (hderiv2 t ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousAt.continuousWithinAt)
      (fun t ht ↦
        (hderiv2 t
          ⟨by linarith [(interior_subset ht).1],
            by linarith [(interior_subset ht).2]⟩).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have ht_mem := interior_subset ht
        rw [(hderiv2 t ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩).deriv]
        dsimp only [h'']
        have hq : 0 < 1 - t ^ 2 := by nlinarith [ht_mem.1, ht_mem.2]
        have hsq_le : Real.sqrt (1 - t ^ 2) ≤ 1 := by
          calc Real.sqrt (1 - t ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith [ht_mem.1])
            _ = 1 := Real.sqrt_one
        exact div_nonneg (sub_nonneg.mpr hsq_le) (mul_nonneg hq.le (Real.sqrt_nonneg _))
  have hh_mono : MonotoneOn h (Set.Icc 0 s) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
      (fun t ht ↦
        (hderiv1 t ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousAt.continuousWithinAt)
      (fun t ht ↦
        (hderiv1 t
          ⟨by linarith [(interior_subset ht).1],
            by linarith [(interior_subset ht).2]⟩).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have ht_mem := Set.mem_Icc.mp (interior_subset ht)
        rw [(hderiv1 t ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩).deriv]
        have h0 : h' 0 ≤ h' t := hh'_mono ⟨le_rfl, hs0⟩ ht_mem ht_mem.1
        have hh'0 : h' 0 = 0 := by simp [h']
        linarith
  have h0s := hh_mono ⟨le_rfl, hs0⟩ ⟨hs0, le_rfl⟩ hs0
  have hh0 : h 0 = 0 := by simp [h]
  dsimp only [h] at h0s hh0; linarith

private lemma twoPoint_logSobolev_general {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((1 / 2 : ℝ) * (a ^ 2 * Real.log (a ^ 2) + b ^ 2 * Real.log (b ^ 2)) -
      ((1 / 2 : ℝ) * (a ^ 2 + b ^ 2)) * Real.log ((1 / 2 : ℝ) * (a ^ 2 + b ^ 2))) ≤
      (1 / 2 : ℝ) * (b - a) ^ 2 := by
  wlog hab : a ≤ b generalizing a b
  · have hsym := this hb ha (le_of_not_ge hab)
    have hlog : Real.log ((1 / 2 : ℝ) * (a ^ 2 + b ^ 2)) =
        Real.log ((1 / 2 : ℝ) * (b ^ 2 + a ^ 2)) := by ring_nf
    rw [hlog]
    linarith [show a ^ 2 * Real.log (a ^ 2) + b ^ 2 * Real.log (b ^ 2) =
        b ^ 2 * Real.log (b ^ 2) + a ^ 2 * Real.log (a ^ 2) by ring,
      show a ^ 2 + b ^ 2 = b ^ 2 + a ^ 2 by ring,
      show (b - a) ^ 2 = (a - b) ^ 2 by ring]
  let m : ℝ := (a ^ 2 + b ^ 2) / 2
  have hm_pos : 0 < m := by positivity
  let s : ℝ := (b ^ 2 - a ^ 2) / (a ^ 2 + b ^ 2)
  have hs0 : 0 ≤ s := div_nonneg (by nlinarith) (by positivity)
  have hs1 : s < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith
  have ha_sq : a ^ 2 = m * (1 - s) := by
    dsimp only [m, s]; field_simp [(by positivity : a ^ 2 + b ^ 2 ≠ 0)]; ring
  have hb_sq : b ^ 2 = m * (1 + s) := by
    dsimp only [m, s]; field_simp [(by positivity : a ^ 2 + b ^ 2 ≠ 0)]; ring
  have h1s_pos : 0 < 1 - s := by linarith
  have h1ps_pos : 0 < 1 + s := by linarith
  have hprod_sq : a * b = m * Real.sqrt (1 - s ^ 2) := by
    have hsq : (a * b) ^ 2 = (m * Real.sqrt (1 - s ^ 2)) ^ 2 := by
      calc (a * b) ^ 2 = a ^ 2 * b ^ 2 := by ring
        _ = m ^ 2 * (1 - s ^ 2) := by rw [ha_sq, hb_sq]; ring
        _ = (m * Real.sqrt (1 - s ^ 2)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by nlinarith)]
    have h1 : 0 ≤ a * b := mul_nonneg ha.le hb.le
    have h2 : 0 ≤ m * Real.sqrt (1 - s ^ 2) := mul_nonneg hm_pos.le (Real.sqrt_nonneg _)
    nlinarith
  have hlhs_eq : (1 / 2 : ℝ) * (a ^ 2 * Real.log (a ^ 2) + b ^ 2 * Real.log (b ^ 2)) -
      ((1 / 2 : ℝ) * (a ^ 2 + b ^ 2)) * Real.log ((1 / 2 : ℝ) * (a ^ 2 + b ^ 2)) =
      m * (((1 - s) / 2) * Real.log (1 - s) + ((1 + s) / 2) * Real.log (1 + s)) := by
    rw [ha_sq, hb_sq, Real.log_mul hm_pos.ne' h1s_pos.ne', Real.log_mul hm_pos.ne' h1ps_pos.ne']
    have hm_half : (1 / 2 : ℝ) * (m * (1 - s) + m * (1 + s)) = m := by ring
    rw [hm_half]; ring
  have hrhs_eq : (1 / 2 : ℝ) * (b - a) ^ 2 = m * (1 - Real.sqrt (1 - s ^ 2)) := by
    calc (1 / 2 : ℝ) * (b - a) ^ 2
        = (a ^ 2 + b ^ 2) / 2 - a * b := by ring
      _ = m - m * Real.sqrt (1 - s ^ 2) := by rw [hprod_sq]
      _ = m * (1 - Real.sqrt (1 - s ^ 2)) := by ring
  rw [hlhs_eq, hrhs_eq]
  exact mul_le_mul_of_nonneg_left (twoPoint_logSobolev_unit hs0 hs1) hm_pos.le

/-- Exact inverse log-Sobolev constant $\mathrm{t}_{\mathrm{LS}}(\mathrm{swapMatrix2}) = 1$. -/
theorem invLogSobolevConst_swapMatrix2 : invLogSobolevConst swapMatrix2 uniformProb2 = 1 := by
  have hT := isStochasticMatrix_swapMatrix2
  have hIrr := isIrreducible_swapMatrix2
  have hπ := isProbDist_uniformProb2
  have hrev := isReversibleMeasure_swapMatrix2
  refine le_antisymm ?_ ?_
  · refine (isLeast_invLogSobolevConst hT hIrr hπ hrev).2 ⟨zero_le_one, fun f hf ↦ ?_⟩
    rw [one_mul, entropy_def, dirichletEnergy_swapMatrix2]
    simp only [expectation_apply, Fin.sum_univ_two, uniformProb2_apply]
    have h0 : 0 < Real.sqrt (f 0) := Real.sqrt_pos.mpr (hf 0)
    have h1 : 0 < Real.sqrt (f 1) := Real.sqrt_pos.mpr (hf 1)
    have hgen := twoPoint_logSobolev_general h0 h1
    rw [Real.sq_sqrt (hf 0).le, Real.sq_sqrt (hf 1).le] at hgen
    ring_nf at hgen ⊢
    linarith
  · have h1 := relaxationTime_swapMatrix2
    have h2 := relaxationTime_le_two_mul_invModLogSobolevConst hT hIrr hπ hrev
    have h3 := four_mul_invModLogSobolevConst_le_invLogSobolevConst hT hIrr hπ hrev
    linarith

/-- Exact inverse modified log-Sobolev constant
$\mathrm{t}_{\mathrm{MLS}}(\mathrm{swapMatrix2}) = 1 / 4$. -/
theorem invModLogSobolevConst_swapMatrix2 :
    invModLogSobolevConst swapMatrix2 uniformProb2 = 1 / 4 := by
  have hT := isStochasticMatrix_swapMatrix2
  have hIrr := isIrreducible_swapMatrix2
  have hπ := isProbDist_uniformProb2
  have hrev := isReversibleMeasure_swapMatrix2
  have h1 := relaxationTime_swapMatrix2
  have h2 := relaxationTime_le_two_mul_invModLogSobolevConst hT hIrr hπ hrev
  have h3 := invLogSobolevConst_swapMatrix2
  have h4 := four_mul_invModLogSobolevConst_le_invLogSobolevConst hT hIrr hπ hrev
  linarith

private lemma semigroup_swapMatrix2_apply (t : ℝ) (f : Fin 2 → ℝ) (i : Fin 2) :
    semigroup swapMatrix2 t f i =
      ((1 + Real.exp (-2 * t)) / 2) * f i + ((1 - Real.exp (-2 * t)) / 2) * f (1 - i) := by
  have hT := isStochasticMatrix_swapMatrix2
  have hrev := isReversibleMeasure_swapMatrix2
  let δ : ℝ → ℝ := fun s ↦
    Real.exp (2 * s) * (semigroup swapMatrix2 s f i - semigroup swapMatrix2 s f (1 - i))
  have hδ_deriv (s : ℝ) : HasDerivAt δ 0 s := by
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (2 * r)) (2 * Real.exp (2 * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul 2).exp
    have hdiff : HasDerivAt
        (fun r : ℝ ↦ semigroup swapMatrix2 r f i - semigroup swapMatrix2 r f (1 - i))
        (generator swapMatrix2 (semigroup swapMatrix2 s f) i -
          generator swapMatrix2 (semigroup swapMatrix2 s f) (1 - i)) s :=
      (hasDerivAt_semigroup hT s f i).sub (hasDerivAt_semigroup hT s f (1 - i))
    refine (hexp.mul hdiff).congr_deriv ?_
    have hgen : generator swapMatrix2 (semigroup swapMatrix2 s f) i -
        generator swapMatrix2 (semigroup swapMatrix2 s f) (1 - i) =
        -2 * (semigroup swapMatrix2 s f i - semigroup swapMatrix2 s f (1 - i)) := by
      fin_cases i <;>
        simp only [generator_apply, Fin.sum_univ_two, swapMatrix2_apply] <;>
        norm_num <;> ring
    rw [hgen]; ring
  have hδ_const : δ t = δ 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hδ_deriv s).differentiableAt)
      (fun s ↦ (hδ_deriv s).deriv) t 0
  dsimp only [δ] at hδ_const
  simp only [mul_zero, Real.exp_zero, one_mul, semigroup_zero] at hδ_const
  have hsum : semigroup swapMatrix2 t f i + semigroup swapMatrix2 t f (1 - i) =
      f i + f (1 - i) := by
    have he := expectation_semigroup hT hrev t f
    simp only [expectation_apply, Fin.sum_univ_two, uniformProb2_apply] at he
    fin_cases i <;> simp <;> linarith
  have hdiff_t : semigroup swapMatrix2 t f i - semigroup swapMatrix2 t f (1 - i) =
      Real.exp (-2 * t) * (f i - f (1 - i)) := by
    have hmul := congrArg (fun r : ℝ ↦ Real.exp (-2 * t) * r) hδ_const
    rw [← mul_assoc, ← Real.exp_add, show -2 * t + 2 * t = 0 by ring, Real.exp_zero, one_mul]
      at hmul
    exact hmul
  linarith

private lemma carreDuChamp_swapMatrix2 (f : Fin 2 → ℝ) (i : Fin 2) :
    carreDuChamp swapMatrix2 f i = (1 / 2 : ℝ) * (f 1 - f 0) ^ 2 := by
  rw [carreDuChamp_apply]
  fin_cases i
  · simp [Fin.sum_univ_two, swapMatrix2_apply]
  · simp [Fin.sum_univ_two, swapMatrix2_apply]; ring

private lemma lipConst_swapMatrix2 (f : Fin 2 → ℝ) :
    lipConst swapMatrix2 f = |f 1 - f 0| := by
  refine le_antisymm ?_ ?_
  · refine (lipConst_le_iff (abs_nonneg _)).mpr fun i j hij ↦ ?_
    fin_cases i <;> fin_cases j <;> simp_all [abs_sub_comm]
  · exact abs_sub_le_lipConst f (by simp : 0 < swapMatrix2 0 1)

/-- Exact Bakry–Émery curvature $\kappa(\mathrm{swapMatrix2}) = 2$. -/
theorem bakryEmeryCurvature_swapMatrix2 : bakryEmeryCurvature swapMatrix2 = 2 := by
  have hT := isStochasticMatrix_swapMatrix2
  have hIrr := isIrreducible_swapMatrix2
  have hπ := isProbDist_uniformProb2
  have hrev := isReversibleMeasure_swapMatrix2
  refine le_antisymm (bakryEmeryCurvature_le_two hT hIrr hπ hrev) ?_
  refine (isGreatest_bakryEmeryCurvature hT hIrr hπ hrev).2 fun t _ f i ↦ ?_
  have hconst : carreDuChamp swapMatrix2 f = fun _ ↦ (1 / 2 : ℝ) * (f 1 - f 0) ^ 2 :=
    funext (carreDuChamp_swapMatrix2 f)
  rw [hconst, semigroup_const hT, carreDuChamp_swapMatrix2,
    semigroup_swapMatrix2_apply t f 1, semigroup_swapMatrix2_apply t f 0]
  have h10 : (1 : Fin 2) - 1 = 0 := rfl
  have h01 : (1 : Fin 2) - 0 = 1 := rfl
  rw [h10, h01]
  have hexp : Real.exp (-2 * 2 * t) = Real.exp (-2 * t) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hexp]; ring_nf; exact le_rfl

/-- Exact Ollivier–Ricci curvature $\tilde{\kappa}(\mathrm{swapMatrix2}) = 2$. -/
theorem ollivierRicciCurvature_swapMatrix2 : ollivierRicciCurvature swapMatrix2 = 2 := by
  have hT := isStochasticMatrix_swapMatrix2
  have hIrr := isIrreducible_swapMatrix2
  refine le_antisymm (ollivierRicciCurvature_le_two hT hIrr) ?_
  refine (isGreatest_ollivierRicciCurvature hT hIrr).2 fun t _ f ↦ ?_
  rw [lipConst_swapMatrix2, lipConst_swapMatrix2,
    semigroup_swapMatrix2_apply t f 1, semigroup_swapMatrix2_apply t f 0]
  have h10 : (1 : Fin 2) - 1 = 0 := rfl
  have h01 : (1 : Fin 2) - 0 = 1 := rfl
  rw [h10, h01]
  have hdiff :
      ((1 + Real.exp (-2 * t)) / 2 * f 1 + (1 - Real.exp (-2 * t)) / 2 * f 0) -
        ((1 + Real.exp (-2 * t)) / 2 * f 0 + (1 - Real.exp (-2 * t)) / 2 * f 1) =
        Real.exp (-2 * t) * (f 1 - f 0) := by ring
  rw [hdiff, abs_mul, abs_of_pos (Real.exp_pos _)]

/-- Refutation of the unguarded $\log d$ upper bound in Theorem 2 on `swapMatrix2` ($d = 1$). -/
theorem not_theorem2_unconditional_on_swapMatrix2 :
    ¬ (invLogSobolevConst swapMatrix2 uniformProb2 ≤
        15 * invModLogSobolevConst swapMatrix2 uniformProb2 *
          Real.log (sparsityParam swapMatrix2)) := by
  rw [invLogSobolevConst_swapMatrix2, invModLogSobolevConst_swapMatrix2, sparsityParam_swapMatrix2,
    Real.log_one]
  norm_num

/-- Refutation of the unguarded $\log d$ upper bound in Theorem 3 on `swapMatrix2` ($d = 1$). -/
theorem not_theorem3_unconditional_on_swapMatrix2 :
    ¬ (invLogSobolevConst swapMatrix2 uniformProb2 ≤
        33 * Real.log (sparsityParam swapMatrix2) / bakryEmeryCurvature swapMatrix2) := by
  rw [invLogSobolevConst_swapMatrix2, sparsityParam_swapMatrix2, Real.log_one,
    bakryEmeryCurvature_swapMatrix2]
  norm_num

/-- Refutation of the unguarded $\log d$ upper bound in Conjecture 1 on `swapMatrix2` ($d = 1$). -/
theorem not_conjecture1_unconditional_on_swapMatrix2 :
    ¬ (∃ c : ℝ, 0 < c ∧
        invLogSobolevConst swapMatrix2 uniformProb2 ≤
          c * Real.log (sparsityParam swapMatrix2) / ollivierRicciCurvature swapMatrix2) := by
  rintro ⟨c, -, hc⟩
  rw [invLogSobolevConst_swapMatrix2, sparsityParam_swapMatrix2, Real.log_one,
    ollivierRicciCurvature_swapMatrix2] at hc
  norm_num at hc

end TwoStateSwapCounterexample

/-! ### 3. Joint non-vacuity witness on `Fin 3` -/

section JointNonVacuityWitness

/-- Uniform stationary probability distribution $\pi = (1/3, 1/3, 1/3)$ on `Fin 3`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def uniformProb3 : Fin 3 → ℝ := fun _ ↦ 1 / 3
lemma uniformProb3_def : uniformProb3 = fun _ : Fin 3 ↦ (1 / 3 : ℝ) := rfl
@[simp] lemma uniformProb3_apply (i : Fin 3) : uniformProb3 i = 1 / 3 := rfl

/-- Uniform rank-one transition matrix $T(x, y) = 1 / 3$ on `Fin 3`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def uniformMatrix3 : Matrix (Fin 3) (Fin 3) ℝ := rankOneMatrix uniformProb3
lemma uniformMatrix3_def : uniformMatrix3 = rankOneMatrix uniformProb3 := rfl
@[simp] lemma uniformMatrix3_apply (i j : Fin 3) : uniformMatrix3 i j = 1 / 3 := rfl

/-- `uniformProb3` is a probability distribution on `Fin 3`. -/
theorem isProbDist_uniformProb3 : IsProbDist uniformProb3 :=
  ⟨fun _ ↦ by norm_num, by simp⟩

/-- Joint non-vacuity witness on `Fin 3`: `uniformMatrix3` and `uniformProb3` simultaneously
satisfy row-stochasticity, irreducibility, probability-measure normalization, detailed balance,
$d = 3 \ge 2$, $\kappa \ge 1/2 > 0$, $\tilde{\kappa} \ge 1 > 0$, and
$\log 3 \le \mathrm{t}_{\mathrm{LS}} \le 66 \log 3$. -/
theorem joint_nonvacuity_witness_fin3 :
    IsStochasticMatrix uniformMatrix3 ∧
      uniformMatrix3.IsIrreducible ∧
      IsProbDist uniformProb3 ∧
      IsReversibleMeasure uniformMatrix3 uniformProb3 ∧
      2 ≤ sparsityParam uniformMatrix3 ∧
      0 < bakryEmeryCurvature uniformMatrix3 ∧
      0 < ollivierRicciCurvature uniformMatrix3 ∧
      Real.log 3 ≤ invLogSobolevConst uniformMatrix3 uniformProb3 ∧
      invLogSobolevConst uniformMatrix3 uniformProb3 ≤ 66 * Real.log 3 := by
  have hπ := isProbDist_uniformProb3
  have hpos : ∀ i : Fin 3, 0 < uniformProb3 i := fun _ ↦ by norm_num
  have hT : IsStochasticMatrix uniformMatrix3 := isStochasticMatrix_rankOne hπ
  have hIrr : uniformMatrix3.IsIrreducible := isIrreducible_rankOne hpos
  have hrev : IsReversibleMeasure uniformMatrix3 uniformProb3 :=
    isReversibleMeasure_rankOne uniformProb3
  have hmin : minProb uniformProb3 = 1 / 3 := by
    refine le_antisymm (minProb_le uniformProb3 0) ?_
    obtain ⟨i, hi⟩ := exists_eq_minProb uniformProb3
    rw [← hi]; norm_num
  have hsp : sparsityParam uniformMatrix3 = 3 := by
    rw [uniformMatrix3_def, sparsityParam_rankOne hpos, hmin]; norm_num
  have hbe : 1 / 2 ≤ bakryEmeryCurvature uniformMatrix3 :=
    (isGreatest_bakryEmeryCurvature hT hIrr hπ hrev).2 (hasBakryEmeryCurvature_rankOne_half hπ)
  have hor : 1 ≤ ollivierRicciCurvature uniformMatrix3 :=
    (isGreatest_ollivierRicciCurvature hT hIrr).2 (hasOllivierRicciCurvature_rankOne_one hπ)
  have hls := invLogSobolevConst_rankOne_bounds hπ hpos (by rw [hmin]; norm_num)
  rw [hmin, show ((1 / 3 : ℝ))⁻¹ = 3 by norm_num] at hls
  exact ⟨hT, hIrr, hπ, hrev, by linarith, by linarith, by linarith, hls.1, hls.2⟩

end JointNonVacuityWitness

/-! ### 4. Non-reversible 3-cycle witness for Remark 3 -/

section NonReversibleCycle3

/-- Deterministic cyclic shift $T(i, j) = \mathbf{1}_{j = i + 1}$ on `Fin 3`. -/
@[expose, nolint defsWithUnderscore]
def cycleMatrix3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if j = i + 1 then 1 else 0
lemma cycleMatrix3_def :
    cycleMatrix3 = Matrix.of fun i j : Fin 3 ↦ if j = i + 1 then 1 else 0 := rfl
@[simp] lemma cycleMatrix3_apply (i j : Fin 3) :
    cycleMatrix3 i j = if j = i + 1 then 1 else 0 := rfl

/-- `cycleMatrix3` is row-stochastic. -/
theorem isStochasticMatrix_cycleMatrix3 : IsStochasticMatrix cycleMatrix3 := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · by_cases h : j = i + 1 <;> simp [h]
  · fin_cases i <;> simp

/-- `cycleMatrix3` is irreducible. -/
theorem isIrreducible_cycleMatrix3 : cycleMatrix3.IsIrreducible := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos isStochasticMatrix_cycleMatrix3.nonneg]
  intro i j
  have hsq : ∀ a b : Fin 3, (cycleMatrix3 ^ 2) a b = if b = a + 2 then 1 else 0 := by
    intro a b; fin_cases a <;> fin_cases b <;>
      simp [pow_two, Matrix.mul_apply, Fin.sum_univ_three]
  have hcb : ∀ a b : Fin 3, (cycleMatrix3 ^ 3) a b = if b = a then 1 else 0 := by
    intro a b; fin_cases a <;> fin_cases b <;>
      simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j
  · exact ⟨3, by norm_num, by simp [hcb]⟩
  · exact ⟨1, by norm_num, by simp⟩
  · exact ⟨2, by norm_num, by simp [hsq]⟩
  · exact ⟨2, by norm_num, by simp [hsq]⟩
  · exact ⟨3, by norm_num, by simp [hcb]⟩
  · exact ⟨1, by norm_num, by simp⟩
  · exact ⟨1, by norm_num, by simp⟩
  · exact ⟨2, by norm_num, by simp [hsq]⟩
  · exact ⟨3, by norm_num, by simp [hcb]⟩

/-- `uniformProb3` is stationary for `cycleMatrix3`. -/
theorem isStationaryMeasure_cycleMatrix3 : IsStationaryMeasure cycleMatrix3 uniformProb3 := by
  ext j
  simp only [Matrix.vecMul, dotProduct]
  fin_cases j <;> simp [Fin.sum_univ_three]

/-- `cycleMatrix3` is not reversible with respect to `uniformProb3`. -/
theorem not_isReversibleMeasure_cycleMatrix3 : ¬ IsReversibleMeasure cycleMatrix3 uniformProb3 := by
  intro hrev
  have h01 := hrev 0 1
  simp only [uniformProb3_apply, cycleMatrix3_apply] at h01
  norm_num at h01

/-- On the non-reversible 3-cycle `cycleMatrix3`, the genuine generator entropy dissipation
`genDirichletForm` differs strictly from the symmetrized `dirichletForm` of the additive
reversibilization at `f = ![1, 4, 2]`: `(5 / 3) * log 2` vs `(3 / 2) * log 2`. -/
theorem cycle3_genDirichletForm_ne_dirichletForm :
    let f : Fin 3 → ℝ := ![1, 4, 2]
    genDirichletForm cycleMatrix3 uniformProb3 f (fun x ↦ Real.log (f x)) ≠
      dirichletForm (additiveReversibilization cycleMatrix3 uniformProb3) uniformProb3 f
        (fun x ↦ Real.log (f x)) := by
  intro f
  have hgen : genDirichletForm cycleMatrix3 uniformProb3 f (fun x ↦ Real.log (f x)) =
      (5 / 3 : ℝ) * Real.log 2 := by
    have hf4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
    simp only [genDirichletForm_apply, generator_apply, Fin.sum_univ_three,
      uniformProb3_apply, cycleMatrix3_apply, f, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num [Real.log_one, hf4]; ring
  have hdir : dirichletForm (additiveReversibilization cycleMatrix3 uniformProb3)
      uniformProb3 f (fun x ↦ Real.log (f x)) = (3 / 2 : ℝ) * Real.log 2 := by
    have hpos : ∀ x : Fin 3, 0 < uniformProb3 x := fun _ ↦ by norm_num
    rw [dirichletForm_additiveReversibilization cycleMatrix3 hpos]
    have hf4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
    simp only [dirichletForm_apply, Fin.sum_univ_three, uniformProb3_apply, cycleMatrix3_apply, f,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num [Real.log_one, hf4]; ring
  rw [hgen, hdir]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

/-- Non-vacuity of Remark 3 on the non-reversible 3-cycle `cycleMatrix3`:
$\widehat{d} = 2 \ge 2$ and
$\mathrm{t}_{\mathrm{LS}} \le 30\,\mathrm{t}_{\mathrm{MLS}}\log \widehat{d}$ holds non-trivially
with the genuine non-reversible `invModLogSobolevConst`. -/
theorem cycle3_nonreversible_remark3 :
    sparsityParam (additiveReversibilization cycleMatrix3 uniformProb3) = 2 ∧
      invLogSobolevConst cycleMatrix3 uniformProb3 ≤
        30 * invModLogSobolevConst cycleMatrix3 uniformProb3 *
          Real.log (sparsityParam (additiveReversibilization cycleMatrix3 uniformProb3)) := by
  have h01 : 0 < additiveReversibilization cycleMatrix3 uniformProb3 (0 : Fin 3) 1 := by
    simp [additiveReversibilization_apply]
  have h01_eq : 1 / additiveReversibilization cycleMatrix3 uniformProb3 (0 : Fin 3) 1 = 2 := by
    simp [additiveReversibilization_apply]
  have hd : sparsityParam (additiveReversibilization cycleMatrix3 uniformProb3) = 2 := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨2, (0 : Fin 3), (1 : Fin 3), h01, h01_eq.symm⟩ ?_
      rintro r ⟨i, j, hij, rfl⟩
      fin_cases i <;> fin_cases j <;>
        simp [additiveReversibilization_apply] at hij ⊢
    · exact h01_eq ▸ one_div_le_sparsityParam_of_pos h01
  refine ⟨hd, invLogSobolevConst_le_thirty_mul_of_nonreversible isStochasticMatrix_cycleMatrix3
    isIrreducible_cycleMatrix3 isProbDist_uniformProb3 isStationaryMeasure_cycleMatrix3
    (by linarith)⟩

end NonReversibleCycle3

end Papers.arxiv_2503_02793

end
