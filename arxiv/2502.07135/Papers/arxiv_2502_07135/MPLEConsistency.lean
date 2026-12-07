module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Galanis, Leslie Ann Goldberg,
   Xusheng Zhang, "One-Shot Learning for k-SAT", arXiv:2502.07135,
   https://arxiv.org/abs/2502.07135, DOI: https://doi.org/10.1016/j.ic.2025.105385. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07135.MPLEMoments
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# MPLE Consistency, Second-Moment Bounds, and Binary Search Algorithm

Formalizes the positive algorithmic and statistical consistency guarantees for the maximum
pseudo-likelihood estimator (MPLE) in the weighted $k$-SAT Gibbs model, using standard Lean
axioms only:

1. **First-derivative second-moment bound** (`gkk_first_deriv_second_moment_le`): proves
   $\mathbb{E}_{\Phi,\beta}[(\partial_\beta F(\beta;\sigma))^2] \le k d n$ via coordinate-wise
   score orthogonality for non-adjacent variables.
2. **Repaired second-derivative lower bound** (`gkk_second_deriv_lower_bound`): combines
   `lem_flippable`, `hasDerivAt_mpleGrad`, and the lower bound on $e^\beta/(e^\beta+1)^2$ over
   $[-2B, 2B]$ to obtain a uniform $\Omega(n)$ concavity bound on $[-2B, 2B]$ with probability
   $1 - e^{-\Omega(n)}$.
3. **Binary search MPLE algorithm**: defines `mpleGradFast`, `binarySearchStep`,
   `binarySearchMPLE`, and `mpleSearchSteps`, proving fast gradient equivalence, search interval
   invariance, $O(n^{-1/2})$ accuracy after $O(\log(nB))$ steps, and logarithmic step bounds.
4. **Repaired consistency and algorithmic theorems**: establishes the mean-value consistency lemma
   (`mpleEst_mvt_bound`), Chebyshev $O(n^{-1/2})$ probability bounds, $O(1/n)$ mean squared error
   (MSE) bounds, fixed-$\varepsilon$ Markov corollaries for both the exact unclamped MPLE
   (`mpleEst`) and the binary search estimator (`binarySearchMPLE`), and an explicit non-vacuity
   witness (`thm_algo_bound_nonvacuous`).

## Main declarations

- `Papers.arxiv_2502_07135.gkk_first_deriv_second_moment_le`,
  `Papers.arxiv_2502_07135.gkk_second_deriv_lower_bound`
- `Papers.arxiv_2502_07135.mpleGradFast`, `Papers.arxiv_2502_07135.binarySearchStep`,
  `Papers.arxiv_2502_07135.binarySearchMPLE`, `Papers.arxiv_2502_07135.mpleSearchSteps`,
  `Papers.arxiv_2502_07135.abs_binarySearchMPLE_mpleSearchSteps_sub_mpleEst_le`,
  `Papers.arxiv_2502_07135.mpleSearchSteps_le_logb`
- `Papers.arxiv_2502_07135.mpleEst_mvt_bound`, `Papers.arxiv_2502_07135.clampedMPLE`,
  `Papers.arxiv_2502_07135.thm_consistent_chebyshev`,
  `Papers.arxiv_2502_07135.thm_consistent_mse`,
  `Papers.arxiv_2502_07135.thm_consistent_eps`,
  `Papers.arxiv_2502_07135.thm_algo_bound_chebyshev`,
  `Papers.arxiv_2502_07135.thm_algo_bound_mse`,
  `Papers.arxiv_2502_07135.thm_algo_bound_eps`,
  `Papers.arxiv_2502_07135.thm_algo_bound_nonvacuous`

## Source correspondence

- `arxiv_sub3.tex`:
  - `§1.1` (Theorem 1.1 `thm: algo bound`, Eq. (2) `eq:k/2 condition`): `thm_algo_bound_chebyshev`,
    `thm_algo_bound_mse`, `thm_algo_bound_eps`, `thm_algo_bound_nonvacuous`.
  - `§2.1` (`sec: MPLE`, Eq. (7) `eq: derivative F2`): `mpleGradFast`,
    `mpleGrad_eq_mpleGradFast`, `binarySearchStep`, `binarySearchMPLE`, `mpleSearchSteps`.
  - `§2.2` (Theorem 2.1 `thm: consistent`, Eq. (10) `eq: GKK bound 1`, Eq. (11) `eq: GKK bound 2`):
    `gkk_first_deriv_second_moment_le`, `gkk_second_deriv_lower_bound`,
    `thm_consistent_chebyshev`, `thm_consistent_mse`, `thm_consistent_eps`.
- Repairs: Eq. (11) (`eq: GKK bound 2`) is restricted to compact $[-2B, 2B]$ with negated
  derivative $-\partial_\beta^2 F$; Theorem 2.1 (`thm: consistent`) and Theorem 1.1
  (`thm: algo bound`) are stated in their sound Chebyshev ($1 - \delta - e^{-cn}$) and
  $O(1/n)$-MSE forms (see `MPLECounterexamples.lean` for counterexamples to the literal
  unbounded/exponential-tail versions).
-/

public section

namespace Papers.arxiv_2502_07135

open Finset BooleanFunction

/-! ### 2. Repaired Second-Derivative Lower Bound -/

private lemma exp_div_sq_ge_on_Icc {B b : ℝ} (hb : b ∈ Set.Icc (-2 * B) (2 * B)) :
    Real.exp (2 * B) / (Real.exp (2 * B) + 1) ^ 2 ≤ Real.exp b / (Real.exp b + 1) ^ 2 := by
  have hden1 : 0 < (Real.exp (2 * B) + 1) ^ 2 := by positivity
  have hden2 : 0 < (Real.exp b + 1) ^ 2 := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  have hle : Real.exp b ≤ Real.exp (2 * B) := Real.exp_le_exp.mpr hb.2
  have hprod : 1 ≤ Real.exp (2 * B) * Real.exp b := by
    rw [← Real.exp_add, Real.one_le_exp_iff]
    linarith [hb.1]
  have hnonneg : 0 ≤ (Real.exp (2 * B) - Real.exp b) * (Real.exp (2 * B) * Real.exp b - 1) :=
    mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hprod)
  linarith [hnonneg]

/-- Repaired second-derivative lower bound on compact $[-2B, 2B]$: with probability at least
$1 - e^{-n / (6 d^2 k^2)}$, the negated second derivative $-\partial_\beta^2 F(\beta; \sigma)$
is uniformly bounded below by $\Omega(n)$ over $\beta \in [-2B, 2B]$. -/
theorem gkk_second_deriv_lower_bound {n k d : ℕ} (βstar : ℝ) (hd : 3 ≤ d) (hk : 3 ≤ k)
    (hcond : (d : ℝ) ≤ (1 / (Real.exp 3 * Real.sqrt k)) *
      (1 + Real.exp (-|βstar|)) ^ ((k : ℝ) / 2))
    {Φ : KSATFormula n k} (hΦ : Φ.InClass d) (B : ℝ) :
    gibbsEventProb Φ βstar
        {σ | Φ.Satisfies σ ∧ ∀ β ∈ Set.Icc (-2 * B) (2 * B),
          (Real.exp (2 * B) / (Real.exp (2 * B) + 1) ^ 2) *
              ((n : ℝ) / (3 * (d : ℝ) ^ 2 * (k : ℝ) ^ 2)) ≤
            -deriv (fun b ↦ mpleGrad Φ b σ) β} ≥
      1 - Real.exp (-(1 / (6 * (d : ℝ) ^ 2 * (k : ℝ) ^ 2)) * (n : ℝ)) := by
  have hfl := lem_flippable βstar hd hk hcond hΦ
  rw [← gibbsEventProb_inter_satisfies] at hfl
  refine hfl.trans (gibbsEventProb_mono fun σ hσ ↦ ?_)
  rcases hσ with ⟨hflip, hsat⟩
  rw [Set.mem_ofPred_eq] at hflip hsat ⊢
  refine ⟨hsat, fun β hβ ↦ ?_⟩
  rw [(hasDerivAt_mpleGrad hsat β).deriv, neg_mul, neg_neg]
  exact mul_le_mul (exp_div_sq_ge_on_Icc hβ) hflip (by positivity) (by positivity)

/-! ### 3. Fast Pseudo-Likelihood Evaluation and Binary Search Algorithm -/

/-- Constant-time evaluation formula for the log-pseudo-likelihood gradient using the
precomputed flippable counts `nT` and `nF`. -/
noncomputable def mpleGradFast (nT nF : ℕ) (β : ℝ) : ℝ :=
  (nT : ℝ) - ((nT + nF : ℕ) : ℝ) * (Real.exp β / (Real.exp β + 1))

/-- Definitional unfolding of `mpleGradFast`. -/
lemma mpleGradFast_def (nT nF : ℕ) (β : ℝ) :
    mpleGradFast nT nF β =
      (nT : ℝ) - ((nT + nF : ℕ) : ℝ) * (Real.exp β / (Real.exp β + 1)) := by rfl

/-- When `Φ.Satisfies σ`, `mpleGrad Φ β σ` agrees with `mpleGradFast`. -/
lemma mpleGrad_eq_mpleGradFast {n k : ℕ} {Φ : KSATFormula n k} {σ : Fin n → Bool}
    (hσ : Φ.Satisfies σ) (β : ℝ) :
    mpleGrad Φ β σ = mpleGradFast (flippableTrueCount Φ σ) (flippableFalseCount Φ σ) β := by
  rw [mpleGrad_eq_flippable hσ, mpleGradFast_def, flippableTrueCount_add_flippableFalseCount]

/-- One binary-search interval halving step for finding the root of `mpleGradFast nT nF`. -/
noncomputable def binarySearchStep (nT nF : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let mid := (p.1 + p.2) / 2
  if 0 ≤ mpleGradFast nT nF mid then (mid, p.2) else (p.1, mid)

/-- Definitional unfolding of `binarySearchStep`. -/
lemma binarySearchStep_def (nT nF : ℕ) (p : ℝ × ℝ) :
    binarySearchStep nT nF p =
      let mid := (p.1 + p.2) / 2
      if 0 ≤ mpleGradFast nT nF mid then (mid, p.2) else (p.1, mid) := by rfl

/-- Binary search MPLE estimator after `N` halving steps on `[-2 * B, 2 * B]`. -/
noncomputable def binarySearchMPLE {n k : ℕ} (Φ : KSATFormula n k) (B : ℝ) (N : ℕ)
    (σ : Fin n → Bool) : ℝ :=
  let res := Nat.iterate
    (binarySearchStep (flippableTrueCount Φ σ) (flippableFalseCount Φ σ)) N (-2 * B, 2 * B)
  (res.1 + res.2) / 2

/-- Definitional unfolding of `binarySearchMPLE`. -/
lemma binarySearchMPLE_def {n k : ℕ} (Φ : KSATFormula n k) (B : ℝ) (N : ℕ)
    (σ : Fin n → Bool) :
    binarySearchMPLE Φ B N σ =
      let res := Nat.iterate
        (binarySearchStep (flippableTrueCount Φ σ) (flippableFalseCount Φ σ)) N (-2 * B, 2 * B)
      (res.1 + res.2) / 2 := by rfl

/-- Zero binary search steps returns the midpoint `0` of `[-2 * B, 2 * B]`. -/
@[simp]
lemma binarySearchMPLE_zero {n k : ℕ} (Φ : KSATFormula n k) (B : ℝ) (σ : Fin n → Bool) :
    binarySearchMPLE Φ B 0 σ = 0 := by
  rw [binarySearchMPLE_def]
  simp

/-- Exact interval-halving iteration count `Nat.clog 2 (Nat.ceil (2 * B * Real.sqrt n))`
before the stopping condition `hi - lo ≤ 2 / Real.sqrt n` holds. -/
noncomputable def mpleStopSteps (B : ℝ) (n : ℕ) : ℕ :=
  Nat.clog 2 (Nat.ceil (2 * B * Real.sqrt n))

/-- Definitional unfolding of `mpleStopSteps`. -/
lemma mpleStopSteps_def (B : ℝ) (n : ℕ) :
    mpleStopSteps B n = Nat.clog 2 (Nat.ceil (2 * B * Real.sqrt n)) := by rfl

/-- Number of binary search iterations sufficient for $n^{-1/2}$ precision on `[-2 * B, 2 * B]`. -/
noncomputable def mpleSearchSteps (B : ℝ) (n : ℕ) : ℕ :=
  Nat.clog 2 (Nat.ceil (2 * B * Real.sqrt n) + 1)

/-- Definitional unfolding of `mpleSearchSteps`. -/
lemma mpleSearchSteps_def (B : ℝ) (n : ℕ) :
    mpleSearchSteps B n = Nat.clog 2 (Nat.ceil (2 * B * Real.sqrt n) + 1) := by rfl

/-- `mpleStopSteps B n` is at most `mpleSearchSteps B n`. -/
lemma mpleStopSteps_le_mpleSearchSteps (B : ℝ) (n : ℕ) :
    mpleStopSteps B n ≤ mpleSearchSteps B n :=
  Nat.clog_mono_right 2 (Nat.le_succ _)

/-- Loop invariant for `binarySearchStep`: after `N` steps from `(-2 * B, 2 * B)`, the interval
stays within `[-2 * B, 2 * B]` and has width `4 * B / 2 ^ N`. -/
lemma binarySearchStep_invariant (nT nF : ℕ) {B : ℝ} (hB : 0 ≤ B) (N : ℕ) :
    let p := Nat.iterate (binarySearchStep nT nF) N (-2 * B, 2 * B)
    (-2 * B ≤ p.1) ∧ p.1 ≤ p.2 ∧ p.2 ≤ 2 * B ∧ p.2 - p.1 = (4 * B) / (2 : ℝ) ^ N := by
  induction N with
  | zero =>
    simp only [Function.iterate_zero_apply, pow_zero, div_one]
    refine ⟨le_rfl, by linarith, le_rfl, by ring⟩
  | succ N ih =>
    rcases ih with ⟨h1, h12, h2, hdiff⟩
    rw [Function.iterate_succ_apply', binarySearchStep_def]
    dsimp only
    split_ifs
    · refine ⟨by linarith, by linarith, h2, ?_⟩
      dsimp only; rw [pow_succ, ← div_div, ← hdiff]; ring
    · refine ⟨h1, by linarith, by linarith, ?_⟩
      dsimp only; rw [pow_succ, ← div_div, ← hdiff]; ring

/-- For `0 ≤ B`, `binarySearchMPLE Φ B N σ` always lies in `Set.Icc (-2 * B) (2 * B)`. -/
lemma binarySearchMPLE_mem_Icc {n k : ℕ} (Φ : KSATFormula n k) {B : ℝ} (hB : 0 ≤ B)
    (N : ℕ) (σ : Fin n → Bool) :
    binarySearchMPLE Φ B N σ ∈ Set.Icc (-2 * B) (2 * B) := by
  rw [binarySearchMPLE_def]
  have hinv := binarySearchStep_invariant
    (flippableTrueCount Φ σ) (flippableFalseCount Φ σ) hB N
  rcases hinv with ⟨h1, h12, h2, _⟩
  exact ⟨by linarith, by linarith⟩

/-- After `N` binary-search steps, `binarySearchMPLE Φ B N σ` approximates `mpleEst Φ σ` to
within `(2 * B) / 2 ^ N` whenever `Φ.Satisfies σ`, `HasUniqueMPLE Φ σ`, and
`|mpleEst Φ σ| ≤ 2 * B`. -/
theorem abs_binarySearchMPLE_sub_mpleEst_le {n k : ℕ} {Φ : KSATFormula n k}
    {σ : Fin n → Bool} (hσ : Φ.Satisfies σ) (hu : HasUniqueMPLE Φ σ)
    {B : ℝ} (hB : |mpleEst Φ σ| ≤ 2 * B) (N : ℕ) :
    |binarySearchMPLE Φ B N σ - mpleEst Φ σ| ≤ (2 * B) / (2 : ℝ) ^ N := by
  have hB0 : 0 ≤ B := by linarith [abs_nonneg (mpleEst Φ σ)]
  have hu' := hasUniqueMPLE_iff.mp hu
  have hpos : 0 < flippableCount Φ σ := by
    rw [← flippableTrueCount_add_flippableFalseCount Φ σ]; omega
  have hanti : StrictAnti (mpleGradFast (flippableTrueCount Φ σ) (flippableFalseCount Φ σ)) := by
    have heq : mpleGradFast (flippableTrueCount Φ σ) (flippableFalseCount Φ σ) =
        fun b ↦ mpleGrad Φ b σ := by
      ext b; exact (mpleGrad_eq_mpleGradFast hσ b).symm
    rw [heq]
    exact mpleGrad_strictAnti hσ hpos
  have hroot : mpleGradFast (flippableTrueCount Φ σ) (flippableFalseCount Φ σ)
      (mpleEst Φ σ) = 0 := by
    rw [← mpleGrad_eq_mpleGradFast hσ]
    exact mpleGrad_mpleEst_eq_zero hσ hu
  have hmem : ∀ M : ℕ,
      let p := Nat.iterate
        (binarySearchStep (flippableTrueCount Φ σ) (flippableFalseCount Φ σ)) M (-2 * B, 2 * B)
      p.1 ≤ mpleEst Φ σ ∧ mpleEst Φ σ ≤ p.2 := by
    intro M
    induction M with
    | zero =>
      simp only [Function.iterate_zero_apply]
      have habs := abs_le.mp hB
      exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
    | succ M ih =>
      rcases ih with ⟨hl, hr⟩
      rw [Function.iterate_succ_apply', binarySearchStep_def]
      dsimp only
      split_ifs with hm
      · refine ⟨?_, hr⟩
        by_contra hlt
        push Not at hlt
        have := hanti hlt
        linarith [hroot]
      · refine ⟨hl, ?_⟩
        push Not at hm
        by_contra hlt
        push Not at hlt
        have := hanti hlt
        linarith [hroot]
  rw [binarySearchMPLE_def]
  dsimp only
  have hinv := binarySearchStep_invariant
    (flippableTrueCount Φ σ) (flippableFalseCount Φ σ) hB0 N
  rcases hinv with ⟨_, _, _, hdiff⟩
  rcases hmem N with ⟨hl, hr⟩
  rw [show (4 * B) / (2 : ℝ) ^ N = 2 * ((2 * B) / (2 : ℝ) ^ N) by ring] at hdiff
  rw [abs_le]
  constructor <;> linarith [hdiff]

/-- Evaluating `binarySearchMPLE` for `mpleSearchSteps B n` steps yields an error of at most
`1 / Real.sqrt n` relative to `mpleEst Φ σ`. -/
theorem abs_binarySearchMPLE_mpleSearchSteps_sub_mpleEst_le {n k : ℕ} {Φ : KSATFormula n k}
    {σ : Fin n → Bool} (hσ : Φ.Satisfies σ) (hu : HasUniqueMPLE Φ σ)
    {B : ℝ} (hB : |mpleEst Φ σ| ≤ 2 * B) (hn : 1 ≤ n) :
    |binarySearchMPLE Φ B (mpleSearchSteps B n) σ - mpleEst Φ σ| ≤ 1 / Real.sqrt n := by
  have hB0 : 0 ≤ B := by linarith [abs_nonneg (mpleEst Φ σ)]
  have hpow : 2 * B * Real.sqrt n ≤ (2 : ℝ) ^ mpleSearchSteps B n := by
    have hnat : Nat.ceil (2 * B * Real.sqrt n) + 1 ≤ 2 ^ mpleSearchSteps B n := by
      rw [mpleSearchSteps_def]
      exact Nat.le_pow_clog (by decide) _
    have h1 : 2 * B * Real.sqrt n ≤ (Nat.ceil (2 * B * Real.sqrt n) : ℝ) :=
      Nat.le_ceil _
    have h2 : (Nat.ceil (2 * B * Real.sqrt n) : ℝ) ≤ (2 : ℝ) ^ mpleSearchSteps B n := by
      exact_mod_cast (by omega : Nat.ceil (2 * B * Real.sqrt n) ≤ 2 ^ mpleSearchSteps B n)
    exact h1.trans h2
  have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hdiv : (2 * B) / (2 : ℝ) ^ mpleSearchSteps B n ≤ 1 / Real.sqrt n := by
    rw [div_le_div_iff₀ (by positivity) hsqn]
    linarith [hpow]
  exact (abs_binarySearchMPLE_sub_mpleEst_le hσ hu hB (mpleSearchSteps B n)).trans hdiv

/-- Logarithmic upper bound on `mpleSearchSteps B n` for all `0 ≤ B` and `n : ℕ`. -/
theorem mpleSearchSteps_le_logb {B : ℝ} (hB : 0 ≤ B) (n : ℕ) :
    (mpleSearchSteps B n : ℝ) ≤ Real.logb 2 (2 * B * Real.sqrt n + 2) + 1 := by
  rw [mpleSearchSteps_def]
  set m : ℕ := Nat.ceil (2 * B * Real.sqrt n) + 1
  have hm_pos : 1 ≤ m := by simp [m]
  have harg : 2 ≤ 2 * B * Real.sqrt n + 2 := by
    linarith [mul_nonneg (by positivity : 0 ≤ 2 * B) (Real.sqrt_nonneg n)]
  by_cases hm1 : m = 1
  · have hclog : Nat.clog 2 m = 0 :=
      Nat.eq_zero_of_le_zero ((Nat.clog_le_iff_le_pow (by decide)).mpr (by simp [hm1]))
    rw [hclog, Nat.cast_zero]
    have hlog_ge : 1 ≤ Real.logb 2 (2 * B * Real.sqrt n + 2) := by
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) harg
    linarith
  · have hm2 : 2 ≤ m := by omega
    have hc_pos : 0 < Nat.clog 2 m := Nat.clog_pos (by decide) hm2
    have hlt_nat : 2 ^ (Nat.clog 2 m - 1) < m :=
      (Nat.lt_clog_iff_pow_lt (by decide)).mp (Nat.sub_lt hc_pos Nat.one_pos)
    have hm_lt : (m : ℝ) < 2 * B * Real.sqrt n + 2 := by
      have hceil : (Nat.ceil (2 * B * Real.sqrt n) : ℝ) < 2 * B * Real.sqrt n + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg (by positivity) (Real.sqrt_nonneg n))
      simp only [m, Nat.cast_add, Nat.cast_one]
      linarith
    have hlt_real : (2 : ℝ) ^ (Nat.clog 2 m - 1) < 2 * B * Real.sqrt n + 2 := by
      have h1 : ((2 ^ (Nat.clog 2 m - 1) : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast hlt_nat
      push_cast at h1
      exact h1.trans hm_lt
    have hlog : ((Nat.clog 2 m - 1 : ℕ) : ℝ) < Real.logb 2 (2 * B * Real.sqrt n + 2) := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by linarith), Real.rpow_natCast]
      exact hlt_real
    have hsub : ((Nat.clog 2 m - 1 : ℕ) : ℝ) = (Nat.clog 2 m : ℝ) - 1 := by
      rw [Nat.cast_sub hc_pos, Nat.cast_one]
    linarith

/-- Logarithmic upper bound `Real.logb 2 (n * B) + 3` on `mpleSearchSteps B n` whenever
`1 ≤ n` and `1 ≤ (n : ℝ) * B`. -/
theorem mpleSearchSteps_le_logb_mul {B : ℝ} {n : ℕ} (hB : 0 ≤ B) (hn : 1 ≤ n)
    (hBn : 1 ≤ (n : ℝ) * B) :
    (mpleSearchSteps B n : ℝ) ≤ Real.logb 2 ((n : ℝ) * B) + 3 := by
  have hsqn_le : Real.sqrt n ≤ (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    calc Real.sqrt n ≤ Real.sqrt ((n : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = (n : ℝ) := Real.sqrt_sq (by linarith)
  have harg : 2 * B * Real.sqrt n + 2 ≤ 4 * ((n : ℝ) * B) := by
    have := mul_le_mul_of_nonneg_left hsqn_le (by positivity : 0 ≤ 2 * B)
    linarith
  have hlog : Real.logb 2 (2 * B * Real.sqrt n + 2) ≤
      Real.logb 2 ((n : ℝ) * B) + 2 := by
    calc Real.logb 2 (2 * B * Real.sqrt n + 2)
      _ ≤ Real.logb 2 (4 * ((n : ℝ) * B)) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) harg
      _ = Real.logb 2 4 + Real.logb 2 ((n : ℝ) * B) :=
          Real.logb_mul (by norm_num) (by positivity)
      _ = Real.logb 2 ((n : ℝ) * B) + 2 := by
          have h4 : Real.logb 2 4 = 2 := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
              Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
          linarith
  exact (mpleSearchSteps_le_logb hB n).trans (by linarith)

/-- Evaluating `binarySearchMPLE` for `mpleStopSteps B n` steps yields an error of at most
`1 / Real.sqrt n` relative to `mpleEst Φ σ`. -/
theorem abs_binarySearchMPLE_mpleStopSteps_sub_mpleEst_le {n k : ℕ} {Φ : KSATFormula n k}
    {σ : Fin n → Bool} (hσ : Φ.Satisfies σ) (hu : HasUniqueMPLE Φ σ)
    {B : ℝ} (hB : |mpleEst Φ σ| ≤ 2 * B) (hn : 1 ≤ n) :
    |binarySearchMPLE Φ B (mpleStopSteps B n) σ - mpleEst Φ σ| ≤ 1 / Real.sqrt n := by
  have hB0 : 0 ≤ B := by linarith [abs_nonneg (mpleEst Φ σ)]
  have hpow : 2 * B * Real.sqrt n ≤ (2 : ℝ) ^ mpleStopSteps B n := by
    have hnat : Nat.ceil (2 * B * Real.sqrt n) ≤ 2 ^ mpleStopSteps B n := by
      rw [mpleStopSteps_def]
      exact Nat.le_pow_clog (by decide) _
    have h1 : 2 * B * Real.sqrt n ≤ (Nat.ceil (2 * B * Real.sqrt n) : ℝ) :=
      Nat.le_ceil _
    have h2 : (Nat.ceil (2 * B * Real.sqrt n) : ℝ) ≤ (2 : ℝ) ^ mpleStopSteps B n := by
      exact_mod_cast hnat
    exact h1.trans h2
  have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hdiv : (2 * B) / (2 : ℝ) ^ mpleStopSteps B n ≤ 1 / Real.sqrt n := by
    rw [div_le_div_iff₀ (by positivity) hsqn]
    linarith [hpow]
  exact (abs_binarySearchMPLE_sub_mpleEst_le hσ hu hB (mpleStopSteps B n)).trans hdiv

/-- Logarithmic upper bound on `mpleStopSteps B n` for all `0 ≤ B` and `n : ℕ`. -/
theorem mpleStopSteps_le_logb {B : ℝ} (hB : 0 ≤ B) (n : ℕ) :
    (mpleStopSteps B n : ℝ) ≤ Real.logb 2 (2 * B * Real.sqrt n + 2) + 1 :=
  (Nat.cast_le.mpr (mpleStopSteps_le_mpleSearchSteps B n)).trans (mpleSearchSteps_le_logb hB n)

/-- Logarithmic upper bound `Real.logb 2 (n * B) + 3` on `mpleStopSteps B n` whenever
`1 ≤ n` and `1 ≤ (n : ℝ) * B`. -/
theorem mpleStopSteps_le_logb_mul {B : ℝ} {n : ℕ} (hB : 0 ≤ B) (hn : 1 ≤ n)
    (hBn : 1 ≤ (n : ℝ) * B) :
    (mpleStopSteps B n : ℝ) ≤ Real.logb 2 ((n : ℝ) * B) + 3 :=
  (Nat.cast_le.mpr (mpleStopSteps_le_mpleSearchSteps B n)).trans
    (mpleSearchSteps_le_logb_mul hB hn hBn)

/-! ### 4. Mean-Value Consistency Lemma, Chebyshev & MSE Bounds, and Non-Vacuity -/

private noncomputable def kappaBound (B : ℝ) : ℝ :=
  Real.exp (2 * B) / (Real.exp (2 * B) + 1) ^ 2

private lemma kappaBound_def (B : ℝ) :
    kappaBound B = Real.exp (2 * B) / (Real.exp (2 * B) + 1) ^ 2 := by rfl

private lemma kappaBound_pos (B : ℝ) : 0 < kappaBound B := by
  dsimp [kappaBound]; positivity

private noncomputable def flipDensityConst (d k : ℕ) : ℝ :=
  1 / (3 * (d : ℝ) ^ 2 * (k : ℝ) ^ 2)

private lemma flipDensityConst_def (d k : ℕ) :
    flipDensityConst d k = 1 / (3 * (d : ℝ) ^ 2 * (k : ℝ) ^ 2) := by rfl

private lemma flipDensityConst_pos {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    0 < flipDensityConst d k := by
  dsimp [flipDensityConst]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  positivity

private noncomputable def flipTailConst (d k : ℕ) : ℝ :=
  1 / (6 * (d : ℝ) ^ 2 * (k : ℝ) ^ 2)

private lemma flipTailConst_def (d k : ℕ) :
    flipTailConst d k = 1 / (6 * (d : ℝ) ^ 2 * (k : ℝ) ^ 2) := by rfl

private lemma flipTailConst_pos {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    0 < flipTailConst d k := by
  dsimp [flipTailConst]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  positivity

private lemma mpleGrad_slope_lower_bound {n k : ℕ} {Φ : KSATFormula n k} {σ : Fin n → Bool}
    (hσ : Φ.Satisfies σ) {B a b : ℝ} (ha : a ∈ Set.Icc (-2 * B) (2 * B))
    (hb : b ∈ Set.Icc (-2 * B) (2 * B)) (hab : a ≤ b) :
    (Real.exp (2 * B) / (Real.exp (2 * B) + 1) ^ 2) * (flippableCount Φ σ : ℝ) * (b - a) ≤
      mpleGrad Φ a σ - mpleGrad Φ b σ := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hcont : ContinuousOn (fun x ↦ mpleGrad Φ x σ) (Set.Icc a b) := fun x _ ↦
      (hasDerivAt_mpleGrad hσ x).continuousAt.continuousWithinAt
    have hderiv : ∀ x ∈ Set.Ioo a b,
        HasDerivAt (fun x ↦ mpleGrad Φ x σ)
          (-(Real.exp x / (Real.exp x + 1) ^ 2) * (flippableCount Φ σ : ℝ)) x :=
      fun x _ ↦ hasDerivAt_mpleGrad hσ x
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun x ↦ mpleGrad Φ x σ) _ hlt hcont hderiv
    have hξIcc : ξ ∈ Set.Icc (-2 * B) (2 * B) :=
      ⟨ha.1.trans hξ.1.le, hξ.2.le.trans hb.2⟩
    have hκ := exp_div_sq_ge_on_Icc hξIcc
    have hneg : mpleGrad Φ a σ - mpleGrad Φ b σ =
        (Real.exp ξ / (Real.exp ξ + 1) ^ 2) * (flippableCount Φ σ : ℝ) * (b - a) := by
      have hba : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
      rw [eq_div_iff hba] at hslope
      linarith [hslope]
    rw [hneg]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg _)) (sub_nonneg.mpr hab)

/-- Mean-value consistency lemma: when `Φ.Satisfies σ`, `|β*| ≤ B`, `c₀ * n ≤ flippableCount Φ σ`,
and `|mpleGrad Φ β* σ|` is smaller than `κ_B * flippableCount Φ σ * B`, the log-pseudo-likelihood
has a unique maximizer `mpleEst Φ σ` in `[-2B, 2B]` satisfying
`|mpleEst Φ σ - β*| ≤ |mpleGrad Φ β* σ| / (κ_B * c₀ * n)`. -/
theorem mpleEst_mvt_bound {n k : ℕ} {Φ : KSATFormula n k} {σ : Fin n → Bool}
    (hσ : Φ.Satisfies σ) {βstar B c₀ : ℝ} (hβ : |βstar| ≤ B) (hB : 0 < B)
    (hc₀ : 0 < c₀) (hn : 1 ≤ n) (hflip : c₀ * (n : ℝ) ≤ (flippableCount Φ σ : ℝ))
    (hgrad : |mpleGrad Φ βstar σ| <
      (Real.exp (2 * B) / (Real.exp (2 * B) + 1) ^ 2) * (flippableCount Φ σ : ℝ) * B) :
    HasUniqueMPLE Φ σ ∧ |mpleEst Φ σ| ≤ 2 * B ∧
      |mpleEst Φ σ - βstar| ≤ |mpleGrad Φ βstar σ| /
        ((Real.exp (2 * B) / (Real.exp (2 * B) + 1) ^ 2) * c₀ * (n : ℝ)) := by
  have hκpos : 0 < kappaBound B := kappaBound_pos B
  change |mpleGrad Φ βstar σ| < kappaBound B * (flippableCount Φ σ : ℝ) * B at hgrad
  have hβabs := abs_le.mp hβ
  have hβmem : βstar ∈ Set.Icc (-2 * B) (2 * B) := ⟨by linarith, by linarith⟩
  have hlo : -2 * B ∈ Set.Icc (-2 * B) (2 * B) := ⟨le_rfl, by linarith⟩
  have hhi : 2 * B ∈ Set.Icc (-2 * B) (2 * B) := ⟨by linarith, le_rfl⟩
  have hsl_hi : kappaBound B * (flippableCount Φ σ : ℝ) * (2 * B - βstar) ≤
      mpleGrad Φ βstar σ - mpleGrad Φ (2 * B) σ :=
    mpleGrad_slope_lower_bound hσ hβmem hhi (by linarith)
  have hsl_lo : kappaBound B * (flippableCount Φ σ : ℝ) * (βstar - (-2 * B)) ≤
      mpleGrad Φ (-2 * B) σ - mpleGrad Φ βstar σ :=
    mpleGrad_slope_lower_bound hσ hlo hβmem (by linarith)
  have hMnn : 0 ≤ kappaBound B * (flippableCount Φ σ : ℝ) :=
    mul_nonneg hκpos.le (Nat.cast_nonneg _)
  have hhi_neg : mpleGrad Φ (2 * B) σ < 0 := by
    have h1 : kappaBound B * (flippableCount Φ σ : ℝ) * B ≤
        kappaBound B * (flippableCount Φ σ : ℝ) * (2 * B - βstar) :=
      mul_le_mul_of_nonneg_left (by linarith) hMnn
    linarith [(abs_lt.mp hgrad).2]
  have hlo_pos : 0 < mpleGrad Φ (-2 * B) σ := by
    have h1 : kappaBound B * (flippableCount Φ σ : ℝ) * B ≤
        kappaBound B * (flippableCount Φ σ : ℝ) * (βstar - (-2 * B)) :=
      mul_le_mul_of_nonneg_left (by linarith) hMnn
    linarith [(abs_lt.mp hgrad).1]
  have hcont : ContinuousOn (fun x ↦ mpleGrad Φ x σ) (Set.Icc (-2 * B) (2 * B)) := fun x _ ↦
    (hasDerivAt_mpleGrad hσ x).continuousAt.continuousWithinAt
  obtain ⟨β₀, hβ₀_mem, hβ₀_eq⟩ := intermediate_value_Icc' (by linarith) hcont
    ⟨hhi_neg.le, hlo_pos.le⟩
  have hβ0 : mpleGrad Φ β₀ σ = 0 := hβ₀_eq
  have hfl_pos : 0 < flippableCount Φ σ := by
    have : (0 : ℝ) < (flippableCount Φ σ : ℝ) :=
      lt_of_lt_of_le (mul_pos hc₀ (by exact_mod_cast hn)) hflip
    exact_mod_cast this
  have hq : 0 < Real.exp β₀ / (Real.exp β₀ + 1) ^ 2 := by positivity
  have hq0 : 0 < Real.exp β₀ / (Real.exp β₀ + 1) := by positivity
  have hq1 : Real.exp β₀ / (Real.exp β₀ + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hgrad0 : (flippableTrueCount Φ σ : ℝ) =
      (flippableCount Φ σ : ℝ) * (Real.exp β₀ / (Real.exp β₀ + 1)) := by
    have := hβ0
    rw [mpleGrad_eq_flippable hσ] at this
    linarith
  have ht_pos : 0 < flippableTrueCount Φ σ := by
    by_contra ht0
    have htz : flippableTrueCount Φ σ = 0 := by omega
    rw [htz, Nat.cast_zero] at hgrad0
    have hr : 0 < (flippableCount Φ σ : ℝ) * (Real.exp β₀ / (Real.exp β₀ + 1)) :=
      mul_pos (by exact_mod_cast hfl_pos) hq0
    linarith
  have hf_pos : 0 < flippableFalseCount Φ σ := by
    by_contra hf0
    have hfz : flippableFalseCount Φ σ = 0 := by omega
    have hsum : flippableTrueCount Φ σ = flippableCount Φ σ := by
      have := flippableTrueCount_add_flippableFalseCount Φ σ; omega
    rw [hsum] at hgrad0
    have hlt : (flippableCount Φ σ : ℝ) * (Real.exp β₀ / (Real.exp β₀ + 1)) <
        (flippableCount Φ σ : ℝ) := by
      simpa using mul_lt_mul_of_pos_left hq1 (by exact_mod_cast hfl_pos : (0 : ℝ) < _)
    linarith
  have hu : HasUniqueMPLE Φ σ := hasUniqueMPLE_iff.mpr ⟨ht_pos, hf_pos⟩
  have hest_eq : mpleEst Φ σ = β₀ := by
    have hzero : mpleGrad Φ (mpleEst Φ σ) σ = mpleGrad Φ β₀ σ := by
      rw [mpleGrad_mpleEst_eq_zero hσ hu, hβ0]
    exact (mpleGrad_strictAnti hσ hfl_pos).injective hzero
  have hest_mem : mpleEst Φ σ ∈ Set.Icc (-2 * B) (2 * B) := hest_eq ▸ hβ₀_mem
  have hdiff_bound : kappaBound B * (flippableCount Φ σ : ℝ) * |mpleEst Φ σ - βstar| ≤
      |mpleGrad Φ βstar σ| := by
    rcases le_total (mpleEst Φ σ) βstar with hle | hle
    · have hsl := mpleGrad_slope_lower_bound hσ hest_mem hβmem hle
      rw [mpleGrad_mpleEst_eq_zero hσ hu, zero_sub] at hsl
      rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      exact hsl.trans (neg_le_abs _)
    · have hsl := mpleGrad_slope_lower_bound hσ hβmem hest_mem hle
      rw [mpleGrad_mpleEst_eq_zero hσ hu, sub_zero] at hsl
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hsl.trans (le_abs_self _)
  have hden_pos : 0 < kappaBound B * c₀ * (n : ℝ) := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have hc0_le : kappaBound B * c₀ * (n : ℝ) * |mpleEst Φ σ - βstar| ≤ |mpleGrad Φ βstar σ| := by
    have h1 : kappaBound B * (c₀ * (n : ℝ)) * |mpleEst Φ σ - βstar| ≤
        kappaBound B * (flippableCount Φ σ : ℝ) * |mpleEst Φ σ - βstar| := by
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      exact mul_le_mul_of_nonneg_left hflip hκpos.le
    calc kappaBound B * c₀ * (n : ℝ) * |mpleEst Φ σ - βstar|
      _ = kappaBound B * (c₀ * (n : ℝ)) * |mpleEst Φ σ - βstar| := by ring
      _ ≤ kappaBound B * (flippableCount Φ σ : ℝ) * |mpleEst Φ σ - βstar| := h1
      _ ≤ |mpleGrad Φ βstar σ| := hdiff_bound
  have hest_abs : |mpleEst Φ σ| ≤ 2 * B :=
    abs_le.mpr ⟨by linarith [hest_mem.1], by linarith [hest_mem.2]⟩
  exact ⟨hu, hest_abs, (le_div_iff₀ hden_pos).mpr (by rw [mul_comm]; exact hc0_le)⟩

/-- Clamped MPLE estimator projecting `mpleEst Φ σ` onto `[-2 * B, 2 * B]`. -/
noncomputable def clampedMPLE {n k : ℕ} (Φ : KSATFormula n k) (B : ℝ) (σ : Fin n → Bool) : ℝ :=
  max (-2 * B) (min (2 * B) (mpleEst Φ σ))

/-- Definitional unfolding of `clampedMPLE`. -/
lemma clampedMPLE_def {n k : ℕ} (Φ : KSATFormula n k) (B : ℝ) (σ : Fin n → Bool) :
    clampedMPLE Φ B σ = max (-2 * B) (min (2 * B) (mpleEst Φ σ)) := by rfl

/-- When `0 ≤ B`, `clampedMPLE Φ B σ` lies in `Set.Icc (-2 * B) (2 * B)`. -/
lemma clampedMPLE_mem_Icc {n k : ℕ} (Φ : KSATFormula n k) {B : ℝ} (hB : 0 ≤ B)
    (σ : Fin n → Bool) : clampedMPLE Φ B σ ∈ Set.Icc (-2 * B) (2 * B) := by
  rw [clampedMPLE_def]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- Whenever `|mpleEst Φ σ| ≤ 2 * B`, `clampedMPLE Φ B σ` equals `mpleEst Φ σ`. -/
lemma clampedMPLE_eq_of_abs_le {n k : ℕ} {Φ : KSATFormula n k} {σ : Fin n → Bool}
    {B : ℝ} (h : |mpleEst Φ σ| ≤ 2 * B) : clampedMPLE Φ B σ = mpleEst Φ σ := by
  rw [clampedMPLE_def]
  have habs := abs_le.mp h
  rw [min_eq_right habs.2, max_eq_right (by linarith [habs.1])]

private lemma cond_of_abs_le {d k : ℕ} {B βstar : ℝ} (hβ : |βstar| ≤ B)
    (hcond : (d : ℝ) ≤ (1 / (Real.exp 3 * Real.sqrt k)) *
      (1 + Real.exp (-B)) ^ ((k : ℝ) / 2)) :
    (d : ℝ) ≤ (1 / (Real.exp 3 * Real.sqrt k)) *
      (1 + Real.exp (-|βstar|)) ^ ((k : ℝ) / 2) := by
  refine hcond.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact Real.rpow_le_rpow (by positivity) (by gcongr) (by positivity)

private lemma mpleGrad_chebyshev {n k d : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) {Φ : KSATFormula n k}
    (hΦ : Φ.InClass d) (βstar : ℝ) {t : ℝ} (ht : 0 < t) :
    gibbsEventProb Φ βstar {σ | t ≤ |mpleGrad Φ βstar σ|} ≤
      (k : ℝ) * (d : ℝ) * (n : ℝ) / t ^ 2 := by
  have hsub : {σ : Fin n → Bool | t ≤ |mpleGrad Φ βstar σ|} ⊆
      {σ | t ^ 2 ≤ (mpleGrad Φ βstar σ) ^ 2} := fun σ hσ ↦ by
    rw [Set.mem_ofPred_eq] at hσ ⊢
    calc t ^ 2 ≤ |mpleGrad Φ βstar σ| ^ 2 := pow_le_pow_left₀ ht.le hσ 2
      _ = (mpleGrad Φ βstar σ) ^ 2 := sq_abs _
  have hmark := gibbsEventProb_ge_le_gibbsExpectation_div
    (Φ := Φ) (β := βstar) (fun σ ↦ sq_nonneg (mpleGrad Φ βstar σ)) (sq_pos_of_pos ht)
  have h2m := gkk_first_deriv_second_moment_le hd hk hΦ βstar
  exact (gibbsEventProb_mono hsub).trans
    (hmark.trans (div_le_div_of_nonneg_right h2m (by positivity)))

private lemma estimator_chebyshev_large {n k d : ℕ} {B βstar δ err : ℝ}
    (hd : 3 ≤ d) (hk : 3 ≤ k) (hB : 0 < B) (hβ : |βstar| ≤ B) (hδ : 0 < δ)
    (hcond : (d : ℝ) ≤ (1 / (Real.exp 3 * Real.sqrt k)) *
      (1 + Real.exp (-|βstar|)) ^ ((k : ℝ) / 2))
    {Φ : KSATFormula n k} (hΦ : Φ.InClass d) (hn : 1 ≤ n)
    (hN0 : (k : ℝ) * d / (δ * (kappaBound B * flipDensityConst d k * B) ^ 2) < n)
    (est : (Fin n → Bool) → ℝ)
    (hclose : ∀ σ, Φ.Satisfies σ → HasUniqueMPLE Φ σ → |mpleEst Φ σ| ≤ 2 * B →
      |est σ - mpleEst Φ σ| ≤ err / Real.sqrt n) :
    gibbsEventProb Φ βstar
        {σ | HasUniqueMPLE Φ σ ∧ |mpleEst Φ σ| ≤ 2 * B ∧
          |est σ - βstar| ≤
            (Real.sqrt ((k : ℝ) * d / δ) /
              (kappaBound B * flipDensityConst d k) + err) / Real.sqrt n} ≥
      1 - δ - Real.exp (-flipTailConst d k * (n : ℝ)) := by
  have hκpos : 0 < kappaBound B := kappaBound_pos B
  have hc₀pos : 0 < flipDensityConst d k := flipDensityConst_pos (by omega) (by omega)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  set t : ℝ := Real.sqrt ((k : ℝ) * d * n / δ)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have ht_lt : t < kappaBound B * flipDensityConst d k * (n : ℝ) * B := by
    rw [Real.sqrt_lt' (by positivity)]
    have hden_pos : 0 < δ * (kappaBound B * flipDensityConst d k * B) ^ 2 := by positivity
    have hmul : (k : ℝ) * d < (n : ℝ) * (δ * (kappaBound B * flipDensityConst d k * B) ^ 2) :=
      (div_lt_iff₀ hden_pos).mp hN0
    rw [div_lt_iff₀ hδ]
    calc (k : ℝ) * d * (n : ℝ)
      _ < (n : ℝ) * (δ * (kappaBound B * flipDensityConst d k * B) ^ 2) * (n : ℝ) :=
          mul_lt_mul_of_pos_right hmul hn_pos
      _ = (kappaBound B * flipDensityConst d k * (n : ℝ) * B) ^ 2 * δ := by ring
  let E₁ : Set (Fin n → Bool) := {σ | t ≤ |mpleGrad Φ βstar σ|}
  let E₂ : Set (Fin n → Bool) :=
    {σ | ¬ (Φ.Satisfies σ ∧ flipDensityConst d k * (n : ℝ) ≤ (flippableCount Φ σ : ℝ))}
  have hE₁ : gibbsEventProb Φ βstar E₁ ≤ δ := by
    refine (mpleGrad_chebyshev (by omega) (by omega) hΦ βstar ht_pos).trans_eq ?_
    rw [Real.sq_sqrt (by positivity)]
    have hkd : (k : ℝ) * d * n ≠ 0 := by positivity
    field_simp [hkd, hδ.ne']
  have hE₂ : gibbsEventProb Φ βstar E₂ ≤ Real.exp (-flipTailConst d k * n) := by
    have hsat := lem_flippable_sat βstar hd hk hcond hΦ
    have hfl := lem_flippable βstar hd hk hcond hΦ
    rw [← gibbsEventProb_inter_satisfies] at hfl
    have hset : {σ : Fin n → Bool | (n : ℝ) / (3 * (d : ℝ) ^ 2 * (k : ℝ) ^ 2) ≤
          (flippableCount Φ σ : ℝ)} ∩ {σ | Φ.Satisfies σ} =
        {σ | flipDensityConst d k * (n : ℝ) ≤ (flippableCount Φ σ : ℝ) ∧ Φ.Satisfies σ} := by
      ext σ
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, flipDensityConst_def, one_div_mul_eq_div]
    have hcompl : E₂ =
        {σ | flipDensityConst d k * (n : ℝ) ≤ (flippableCount Φ σ : ℝ) ∧ Φ.Satisfies σ}ᶜ := by
      ext σ; simp [E₂, and_comm]
    have hc_eq : -flipTailConst d k * (n : ℝ) =
        -(1 / (6 * (d : ℝ) ^ 2 * (k : ℝ) ^ 2)) * (n : ℝ) := by
      rw [flipTailConst_def]
    rw [hcompl, gibbsEventProb_compl hsat, ← hset, hc_eq]
    linarith [hfl]
  let G : Set (Fin n → Bool) :=
    {σ | HasUniqueMPLE Φ σ ∧ |mpleEst Φ σ| ≤ 2 * B ∧
      |est σ - βstar| ≤
        (Real.sqrt ((k : ℝ) * d / δ) / (kappaBound B * flipDensityConst d k) + err) /
          Real.sqrt n}
  have hsub : Gᶜ ⊆ E₁ ∪ E₂ := by
    intro σ hσ
    by_contra hun
    rw [Set.mem_union, not_or] at hun
    simp only [E₁, E₂, Set.mem_ofPred_eq, not_le, not_not] at hun
    have hmvt := mpleEst_mvt_bound hun.2.1 hβ hB hc₀pos hn hun.2.2 (by
      have h1 : kappaBound B * (flipDensityConst d k * (n : ℝ)) * B ≤
          kappaBound B * (flippableCount Φ σ : ℝ) * B :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hun.2.2 hκpos.le) hB.le
      rw [← kappaBound_def]
      linarith [hun.1, ht_lt])
    rw [← kappaBound_def] at hmvt
    have hcl := hclose σ hun.2.1 hmvt.1 hmvt.2.1
    have hgrad_le : |mpleGrad Φ βstar σ| / (kappaBound B * flipDensityConst d k * n) ≤
        Real.sqrt ((k : ℝ) * d / δ) / (kappaBound B * flipDensityConst d k) / Real.sqrt n := by
      have ht_eq : t = Real.sqrt ((k : ℝ) * d / δ) * Real.sqrt n := by
        dsimp only [t]
        rw [show (k : ℝ) * d * n / δ = ((k : ℝ) * d / δ) * n by ring,
          Real.sqrt_mul (by positivity)]
      rw [div_le_div_iff₀ (by positivity) hsqn]
      calc |mpleGrad Φ βstar σ| * Real.sqrt n
        _ ≤ t * Real.sqrt n := mul_le_mul_of_nonneg_right hun.1.le hsqn.le
        _ = Real.sqrt ((k : ℝ) * d / δ) * (Real.sqrt n * Real.sqrt n) := by rw [ht_eq]; ring
        _ = Real.sqrt ((k : ℝ) * d / δ) * n := by rw [Real.mul_self_sqrt hn_pos.le]
        _ = Real.sqrt ((k : ℝ) * d / δ) / (kappaBound B * flipDensityConst d k) *
              (kappaBound B * flipDensityConst d k * n) := by
            field_simp [hκpos.ne', hc₀pos.ne']
    have herr_le : |est σ - βstar| ≤
        (Real.sqrt ((k : ℝ) * d / δ) / (kappaBound B * flipDensityConst d k) + err) /
          Real.sqrt n := by
      calc |est σ - βstar|
        _ ≤ |est σ - mpleEst Φ σ| + |mpleEst Φ σ - βstar| := abs_sub_le _ _ _
        _ ≤ err / Real.sqrt n +
              Real.sqrt ((k : ℝ) * d / δ) / (kappaBound B * flipDensityConst d k) / Real.sqrt n :=
            add_le_add hcl (hmvt.2.2.trans hgrad_le)
        _ = (Real.sqrt ((k : ℝ) * d / δ) / (kappaBound B * flipDensityConst d k) + err) /
              Real.sqrt n := by ring
    exact hσ ⟨hmvt.1, hmvt.2.1, herr_le⟩
  have hsat := lem_flippable_sat βstar hd hk hcond hΦ
  have hbad : gibbsEventProb Φ βstar Gᶜ ≤ δ + Real.exp (-flipTailConst d k * n) :=
    (gibbsEventProb_mono hsub).trans ((gibbsEventProb_union_le Φ βstar E₁ E₂).trans
      (add_le_add hE₁ hE₂))
  rw [gibbsEventProb_compl hsat] at hbad
  dsimp only [G] at hbad
  linarith

private lemma estimator_mse_core {n k d : ℕ} {B βstar err : ℝ}
    (hd : 3 ≤ d) (hk : 3 ≤ k) (hB : 0 < B) (hβ : |βstar| ≤ B)
    (hcond : (d : ℝ) ≤ (1 / (Real.exp 3 * Real.sqrt k)) *
      (1 + Real.exp (-|βstar|)) ^ ((k : ℝ) / 2))
    {Φ : KSATFormula n k} (hΦ : Φ.InClass d) (hn : 1 ≤ n)
    (est : (Fin n → Bool) → ℝ)
    (hbdd : ∀ σ, |est σ - βstar| ≤ 3 * B)
    (hclose : ∀ σ, Φ.Satisfies σ → HasUniqueMPLE Φ σ → |mpleEst Φ σ| ≤ 2 * B →
      |est σ - mpleEst Φ σ| ≤ err / Real.sqrt n) :
    gibbsExpectation Φ βstar (fun σ ↦ (est σ - βstar) ^ 2) ≤
      (2 * err ^ 2 + 9 * (k : ℝ) * d / (kappaBound B * flipDensityConst d k) ^ 2 +
        9 * B ^ 2 / flipTailConst d k) / (n : ℝ) := by
  have hκpos : 0 < kappaBound B := kappaBound_pos B
  have hc₀pos : 0 < flipDensityConst d k := flipDensityConst_pos (by omega) (by omega)
  have hcpos : 0 < flipTailConst d k := flipTailConst_pos (by omega) (by omega)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let G₂ : Set (Fin n → Bool) :=
    {σ | Φ.Satisfies σ ∧ flipDensityConst d k * (n : ℝ) ≤ (flippableCount Φ σ : ℝ)}
  have hpt : ∀ σ : Fin n → Bool,
      (est σ - βstar) ^ 2 ≤
        (2 * err ^ 2 / (n : ℝ) +
          9 * (mpleGrad Φ βstar σ) ^ 2 / (kappaBound B * flipDensityConst d k * (n : ℝ)) ^ 2) +
          if σ ∈ G₂ then 0 else 9 * B ^ 2 := by
    intro σ
    have h9 : (est σ - βstar) ^ 2 ≤ 9 * B ^ 2 := by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (hbdd σ) 2
      rw [sq_abs, mul_pow, show (3 : ℝ) ^ 2 = 9 by norm_num] at hsq
      exact hsq
    by_cases hσ : σ ∈ G₂
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hσ), add_zero]
      rcases Set.mem_ofPred_eq.mp hσ with ⟨hsat, hfl⟩
      by_cases hg : |mpleGrad Φ βstar σ| < kappaBound B * (flippableCount Φ σ : ℝ) * B
      · have hmvt := mpleEst_mvt_bound hsat hβ hB hc₀pos hn hfl
          (by rw [← kappaBound_def]; exact hg)
        rw [← kappaBound_def] at hmvt
        have hcl := hclose σ hsat hmvt.1 hmvt.2.1
        have htri : |est σ - βstar| ≤
            err / Real.sqrt n +
              |mpleGrad Φ βstar σ| / (kappaBound B * flipDensityConst d k * n) :=
          (abs_sub_le _ _ _).trans (add_le_add hcl hmvt.2.2)
        have hsq : (est σ - βstar) ^ 2 ≤
            2 * (err / Real.sqrt n) ^ 2 +
              2 * (|mpleGrad Φ βstar σ| / (kappaBound B * flipDensityConst d k * n)) ^ 2 := by
          have := (sq_abs (est σ - βstar)).symm.trans_le
            (pow_le_pow_left₀ (abs_nonneg _) htri 2)
          linarith [sq_nonneg
            (err / Real.sqrt n -
              |mpleGrad Φ βstar σ| / (kappaBound B * flipDensityConst d k * n))]
        have hsq1 : 2 * (err / Real.sqrt n) ^ 2 = 2 * err ^ 2 / (n : ℝ) := by
          rw [div_pow, Real.sq_sqrt hn_pos.le, ← mul_div_assoc']
        have hsq2 : 2 * (|mpleGrad Φ βstar σ| / (kappaBound B * flipDensityConst d k * n)) ^ 2 ≤
            9 * (mpleGrad Φ βstar σ) ^ 2 /
              (kappaBound B * flipDensityConst d k * (n : ℝ)) ^ 2 := by
          rw [div_pow, sq_abs]
          have hnn : 0 ≤ (mpleGrad Φ βstar σ) ^ 2 /
              (kappaBound B * flipDensityConst d k * (n : ℝ)) ^ 2 := by positivity
          calc 2 * ((mpleGrad Φ βstar σ) ^ 2 /
                (kappaBound B * flipDensityConst d k * (n : ℝ)) ^ 2)
            _ ≤ 9 * ((mpleGrad Φ βstar σ) ^ 2 /
                  (kappaBound B * flipDensityConst d k * (n : ℝ)) ^ 2) := by linarith
            _ = 9 * (mpleGrad Φ βstar σ) ^ 2 /
                  (kappaBound B * flipDensityConst d k * (n : ℝ)) ^ 2 := by ring
        linarith
      · push Not at hg
        have h1 : kappaBound B * flipDensityConst d k * (n : ℝ) * B ≤ |mpleGrad Φ βstar σ| := by
          have : kappaBound B * (flipDensityConst d k * (n : ℝ)) * B ≤
              kappaBound B * (flippableCount Φ σ : ℝ) * B :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfl hκpos.le) hB.le
          linarith
        have hsq_g : (kappaBound B * flipDensityConst d k * (n : ℝ) * B) ^ 2 ≤
            (mpleGrad Φ βstar σ) ^ 2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) h1 2
        have h9_le : 9 * B ^ 2 ≤
            9 * (mpleGrad Φ βstar σ) ^ 2 / (kappaBound B * flipDensityConst d k * (n : ℝ)) ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          calc 9 * B ^ 2 * (kappaBound B * flipDensityConst d k * (n : ℝ)) ^ 2
            _ = 9 * (kappaBound B * flipDensityConst d k * (n : ℝ) * B) ^ 2 := by ring
            _ ≤ 9 * (mpleGrad Φ βstar σ) ^ 2 := by gcongr
        have hnn : 0 ≤ 2 * err ^ 2 / (n : ℝ) := by positivity
        linarith
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hσ)]
      have hnn : 0 ≤ 2 * err ^ 2 / (n : ℝ) +
          9 * (mpleGrad Φ βstar σ) ^ 2 / (kappaBound B * flipDensityConst d k * n) ^ 2 := by
        positivity
      linarith
  have hE_le := gibbsExpectation_le_gibbsExpectation (Φ := Φ) (β := βstar) hpt
  rw [gibbsExpectation_add, gibbsExpectation_add] at hE_le
  have hsat := lem_flippable_sat βstar hd hk hcond hΦ
  have hconst : gibbsExpectation Φ βstar (fun _ ↦ 2 * err ^ 2 / (n : ℝ)) =
      2 * err ^ 2 / (n : ℝ) := by
    rw [gibbsExpectation_def, ← Finset.sum_mul, sum_gibbsProb_eq_one hsat βstar, one_mul]
  have h2m : gibbsExpectation Φ βstar
      (fun σ ↦ 9 * (mpleGrad Φ βstar σ) ^ 2 /
        (kappaBound B * flipDensityConst d k * (n : ℝ)) ^ 2) ≤
      9 * (k : ℝ) * d / (kappaBound B * flipDensityConst d k) ^ 2 / (n : ℝ) := by
    have heq : ∀ σ, gibbsProb Φ βstar σ *
        (9 * (mpleGrad Φ βstar σ) ^ 2 /
          (kappaBound B * flipDensityConst d k * (n : ℝ)) ^ 2) =
        (9 / (kappaBound B * flipDensityConst d k * (n : ℝ)) ^ 2) *
          (gibbsProb Φ βstar σ * (mpleGrad Φ βstar σ) ^ 2) := fun σ ↦ by ring
    rw [gibbsExpectation_def]
    simp_rw [heq, ← Finset.mul_sum, ← gibbsExpectation_def]
    have hgb := gkk_first_deriv_second_moment_le (by omega) (by omega) hΦ βstar
    have hmul := mul_le_mul_of_nonneg_left hgb
      (by positivity : 0 ≤ 9 / (kappaBound B * flipDensityConst d k * (n : ℝ)) ^ 2)
    refine hmul.trans_eq ?_
    field_simp [hκpos.ne', hc₀pos.ne', hn_pos.ne']
  have htail : gibbsExpectation Φ βstar (fun σ ↦ if σ ∈ G₂ then (0 : ℝ) else 9 * B ^ 2) ≤
      9 * B ^ 2 / flipTailConst d k / (n : ℝ) := by
    classical
    have heq : gibbsExpectation Φ βstar (fun σ ↦ if σ ∈ G₂ then (0 : ℝ) else 9 * B ^ 2) =
        9 * B ^ 2 * gibbsEventProb Φ βstar G₂ᶜ := by
      rw [gibbsExpectation_def, gibbsEventProb_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      by_cases hσ : σ ∈ G₂
      · have hnc : ¬ σ ∈ G₂ᶜ := not_not_intro hσ
        rw [ite_eq_left_of_eq_true _ _ (eq_true hσ),
          ite_eq_right_of_eq_false _ _ (eq_false hnc), mul_zero, mul_zero]
      · have hc : σ ∈ G₂ᶜ := hσ
        rw [ite_eq_right_of_eq_false _ _ (eq_false hσ),
          ite_eq_left_of_eq_true _ _ (eq_true hc)]; ring
    have hfl := lem_flippable βstar hd hk hcond hΦ
    rw [← gibbsEventProb_inter_satisfies] at hfl
    have hG₂_eq : G₂ =
        {σ | (n : ℝ) / (3 * (d : ℝ) ^ 2 * (k : ℝ) ^ 2) ≤ (flippableCount Φ σ : ℝ)} ∩
          {σ | Φ.Satisfies σ} := by
      ext σ
      simp only [G₂, Set.mem_inter_iff, Set.mem_ofPred_eq, flipDensityConst_def,
        one_div_mul_eq_div, and_comm]
    have hc_eq : -flipTailConst d k * (n : ℝ) =
        -(1 / (6 * (d : ℝ) ^ 2 * (k : ℝ) ^ 2)) * (n : ℝ) := by
      rw [flipTailConst_def]
    have hprob : gibbsEventProb Φ βstar G₂ᶜ ≤ Real.exp (-flipTailConst d k * n) := by
      rw [hG₂_eq, gibbsEventProb_compl hsat, hc_eq]
      linarith [hfl]
    have hexp : Real.exp (-flipTailConst d k * n) ≤ 1 / (flipTailConst d k * n) := by
      rw [neg_mul, Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity)
        (by linarith [Real.add_one_le_exp (flipTailConst d k * n)])
    rw [heq]
    calc 9 * B ^ 2 * gibbsEventProb Φ βstar G₂ᶜ
      _ ≤ 9 * B ^ 2 * (1 / (flipTailConst d k * n)) :=
          mul_le_mul_of_nonneg_left (hprob.trans hexp) (by positivity)
      _ = 9 * B ^ 2 / flipTailConst d k / (n : ℝ) := by field_simp [hcpos.ne', hn_pos.ne']
  rw [hconst] at hE_le
  refine hE_le.trans ?_
  calc 2 * err ^ 2 / (n : ℝ) +
        gibbsExpectation Φ βstar
          (fun σ ↦ 9 * (mpleGrad Φ βstar σ) ^ 2 /
            (kappaBound B * flipDensityConst d k * (n : ℝ)) ^ 2) +
        gibbsExpectation Φ βstar (fun σ ↦ if σ ∈ G₂ then (0 : ℝ) else 9 * B ^ 2)
    _ ≤ 2 * err ^ 2 / (n : ℝ) +
          9 * (k : ℝ) * d / (kappaBound B * flipDensityConst d k) ^ 2 / (n : ℝ) +
          9 * B ^ 2 / flipTailConst d k / (n : ℝ) := add_le_add (add_le_add le_rfl h2m) htail
    _ = (2 * err ^ 2 + 9 * (k : ℝ) * d / (kappaBound B * flipDensityConst d k) ^ 2 +
          9 * B ^ 2 / flipTailConst d k) / (n : ℝ) := by ring

private lemma eventProb_abs_le_of_mse {n k : ℕ} {Φ : KSATFormula n k} (hSat : Φ.IsSatisfiable)
    {βstar C : ℝ} (est : (Fin n → Bool) → ℝ)
    (hmse : gibbsExpectation Φ βstar (fun σ ↦ (est σ - βstar) ^ 2) ≤ C / (n : ℝ))
    (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    gibbsEventProb Φ βstar {σ | |est σ - βstar| ≤ ε} ≥ 1 - C / ((n : ℝ) * ε ^ 2) := by
  have hsub : {σ : Fin n → Bool | |est σ - βstar| ≤ ε}ᶜ ⊆
      {σ | ε ^ 2 ≤ (est σ - βstar) ^ 2} := fun σ hσ ↦ by
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hσ
    rw [Set.mem_ofPred_eq, ← sq_abs (est σ - βstar)]
    exact pow_le_pow_left₀ hε.le hσ.le 2
  have hmark := gibbsEventProb_ge_le_gibbsExpectation_div (Φ := Φ) (β := βstar)
    (fun σ ↦ sq_nonneg (est σ - βstar)) (sq_pos_of_pos hε)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hbad : gibbsEventProb Φ βstar {σ | |est σ - βstar| ≤ ε}ᶜ ≤ C / ((n : ℝ) * ε ^ 2) := by
    refine (gibbsEventProb_mono hsub).trans (hmark.trans ?_)
    calc gibbsExpectation Φ βstar (fun σ ↦ (est σ - βstar) ^ 2) / ε ^ 2
      _ ≤ (C / (n : ℝ)) / ε ^ 2 := div_le_div_of_nonneg_right hmse (by positivity)
      _ = C / ((n : ℝ) * ε ^ 2) := by rw [div_div]
  rw [gibbsEventProb_compl hSat] at hbad
  linarith

/-- Repaired Chebyshev consistency theorem for the exact MPLE: for all `δ > 0`, there exist
constants `c, C > 0` independent of `n` and `Φ` such that for all `n ≥ 1` and `Φ ∈ Φ_{n,k,d}`,
`HasUniqueMPLE Φ σ` and `|mpleEst Φ σ - β*| ≤ C / √n` hold with probability at least
`1 - δ - exp (-c * n)`. -/
theorem thm_consistent_chebyshev {k d : ℕ} (βstar : ℝ) (hd : 3 ≤ d) (hk : 3 ≤ k)
    (hcond : (d : ℝ) ≤ (1 / (Real.exp 3 * Real.sqrt k)) *
      (1 + Real.exp (-|βstar|)) ^ ((k : ℝ) / 2))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c > 0, ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ (Φ : KSATFormula n k), Φ.InClass d →
      gibbsEventProb Φ βstar
        {σ | HasUniqueMPLE Φ σ ∧ |mpleEst Φ σ - βstar| ≤ C / Real.sqrt n} ≥
        1 - δ - Real.exp (-c * n) := by
  set B : ℝ := |βstar| + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hβ : |βstar| ≤ B := by dsimp [B]; linarith
  have hκpos : 0 < kappaBound B := kappaBound_pos B
  have hc₀pos : 0 < flipDensityConst d k := flipDensityConst_pos (by omega) (by omega)
  have hcLpos : 0 < flipTailConst d k := flipTailConst_pos (by omega) (by omega)
  let thr : ℝ := (k : ℝ) * d / (δ * (kappaBound B * flipDensityConst d k * B) ^ 2)
  let N₀ : ℕ := Nat.ceil thr + 1
  have hN0_pos : 1 ≤ N₀ := by simp [N₀]
  set C : ℝ := Real.sqrt ((k : ℝ) * d / δ) / (kappaBound B * flipDensityConst d k) + 1
  have hCpos : 0 < C := by dsimp [C]; positivity
  by_cases hδ1 : 1 ≤ δ
  · refine ⟨flipTailConst d k, hcLpos, C, hCpos, fun {n} hn Φ _ ↦ ?_⟩
    have hnn : 0 ≤ gibbsEventProb Φ βstar
        {σ | HasUniqueMPLE Φ σ ∧ |mpleEst Φ σ - βstar| ≤ C / Real.sqrt n} :=
      gibbsEventProb_nonneg _ _ _
    have hexp : 0 < Real.exp (-flipTailConst d k * n) := Real.exp_pos _
    linarith
  · push Not at hδ1
    have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
    have hlog_pos : 0 < -Real.log (1 - δ) := by
      rw [neg_pos]; exact Real.log_neg h1δ (by linarith)
    set c : ℝ := min (flipTailConst d k) ((-Real.log (1 - δ)) / (N₀ : ℝ))
    have hcpos : 0 < c := lt_min hcLpos (div_pos hlog_pos (by exact_mod_cast hN0_pos))
    refine ⟨c, hcpos, C, hCpos, fun {n} hn Φ hΦ ↦ ?_⟩
    by_cases hn_ge : N₀ ≤ n
    · have hN0_lt : thr < (n : ℝ) := by
        have h1 : thr ≤ (Nat.ceil thr : ℝ) := Nat.le_ceil thr
        have h2 : (Nat.ceil thr : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn_ge
        linarith
      have hmain := estimator_chebyshev_large (err := 1) hd hk hB hβ hδ hcond hΦ hn hN0_lt
        (fun σ ↦ mpleEst Φ σ) (fun σ _ _ _ ↦ by rw [sub_self, abs_zero]; positivity)
      have hsub : {σ | HasUniqueMPLE Φ σ ∧ |mpleEst Φ σ| ≤ 2 * B ∧
            |mpleEst Φ σ - βstar| ≤ C / Real.sqrt n} ⊆
          {σ | HasUniqueMPLE Φ σ ∧ |mpleEst Φ σ - βstar| ≤ C / Real.sqrt n} :=
        fun σ hσ ↦ ⟨hσ.1, hσ.2.2⟩
      have hexp_le : Real.exp (-flipTailConst d k * n) ≤ Real.exp (-c * n) := by
        apply Real.exp_le_exp.mpr
        have hc_le : c ≤ flipTailConst d k := min_le_left _ _
        nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
      exact (by linarith [hmain, hexp_le] : 1 - δ - Real.exp (-c * n) ≤ _).trans
        (gibbsEventProb_mono hsub)
    · push Not at hn_ge
      have hcn : c * (n : ℝ) ≤ -Real.log (1 - δ) := by
        have hc_le : c ≤ (-Real.log (1 - δ)) / (N₀ : ℝ) := min_le_right _ _
        have hn_le : (n : ℝ) ≤ N₀ := by exact_mod_cast hn_ge.le
        calc c * (n : ℝ) ≤ ((-Real.log (1 - δ)) / (N₀ : ℝ)) * N₀ :=
              mul_le_mul hc_le hn_le (Nat.cast_nonneg n) (by positivity)
          _ = -Real.log (1 - δ) := div_mul_cancel₀ _ (by exact_mod_cast (by omega : N₀ ≠ 0))
      have h1_le : 1 - δ ≤ Real.exp (-c * n) := by
        rw [neg_mul, ← Real.log_le_iff_le_exp h1δ]
        linarith
      exact (by linarith : 1 - δ - Real.exp (-c * n) ≤ 0).trans (gibbsEventProb_nonneg _ _ _)

private lemma abs_mpleEst_le_log {n k : ℕ} (Φ : KSATFormula n k) (hn : 1 ≤ n)
    (σ : Fin n → Bool) : |mpleEst Φ σ| ≤ Real.log n := by
  rw [mpleEst_def]
  split_ifs with h
  · have ht1 : (1 : ℝ) ≤ flippableTrueCount Φ σ := by exact_mod_cast h.1
    have hf1 : (1 : ℝ) ≤ flippableFalseCount Φ σ := by exact_mod_cast h.2
    have htn : (flippableTrueCount Φ σ : ℝ) ≤ n := by
      exact_mod_cast (by
        have := flippableTrueCount_add_flippableFalseCount Φ σ
        have := flippableCount_le Φ σ; omega : flippableTrueCount Φ σ ≤ n)
    have hfn : (flippableFalseCount Φ σ : ℝ) ≤ n := by
      exact_mod_cast (by
        have := flippableTrueCount_add_flippableFalseCount Φ σ
        have := flippableCount_le Φ σ; omega : flippableFalseCount Φ σ ≤ n)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hlo : (1 : ℝ) / n ≤ (flippableTrueCount Φ σ : ℝ) / (flippableFalseCount Φ σ : ℝ) :=
      div_le_div₀ (by positivity) ht1 (by positivity) hfn
    have hhi : (flippableTrueCount Φ σ : ℝ) / (flippableFalseCount Φ σ : ℝ) ≤ n :=
      (div_le_iff₀ (by positivity)).mpr (htn.trans (le_mul_of_one_le_right hn_pos.le hf1))
    rw [abs_le]
    refine ⟨?_, Real.log_le_log (by positivity) hhi⟩
    have hlog := Real.log_le_log (by positivity) hlo
    rw [one_div, Real.log_inv] at hlog
    exact hlog
  · rw [abs_zero]
    exact Real.log_nonneg (by exact_mod_cast hn)

private lemma abs_mpleEst_le_two_mul_sqrt {n k : ℕ} (Φ : KSATFormula n k) (hn : 1 ≤ n)
    (σ : Fin n → Bool) : |mpleEst Φ σ| ≤ 2 * Real.sqrt n := by
  have h1 : Real.log n ≤ 2 * Real.sqrt n := by
    have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    have heq : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt n) := by
      rw [Real.log_sqrt (Nat.cast_nonneg n)]; ring
    linarith [Real.log_le_sub_one_of_pos hsq]
  exact (abs_mpleEst_le_log Φ hn σ).trans h1

private lemma abs_mpleEst_le_nat {n k : ℕ} (Φ : KSATFormula n k) (hn : 1 ≤ n)
    (σ : Fin n → Bool) : |mpleEst Φ σ| ≤ (n : ℝ) :=
  (abs_mpleEst_le_log Φ hn σ).trans
    (by linarith [Real.log_le_sub_one_of_pos (by exact_mod_cast hn : (0 : ℝ) < n)])

/-- Repaired MSE bound for the exact MPLE: under `(eq:k/2 condition 2)`, there exists `C > 0`
independent of `n` and `Φ` such that `E[(mpleEst Φ σ - β*)^2] ≤ C / n`. -/
theorem thm_consistent_mse {k d : ℕ} (βstar : ℝ) (hd : 3 ≤ d) (hk : 3 ≤ k)
    (hcond : (d : ℝ) ≤ (1 / (Real.exp 3 * Real.sqrt k)) *
      (1 + Real.exp (-|βstar|)) ^ ((k : ℝ) / 2)) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ (Φ : KSATFormula n k), Φ.InClass d →
      gibbsExpectation Φ βstar
        (fun σ ↦ (mpleEst Φ σ - βstar) ^ 2) ≤ C / (n : ℝ) := by
  set B : ℝ := |βstar| + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hβ : |βstar| ≤ B := by dsimp [B]; linarith
  have hκpos : 0 < kappaBound B := kappaBound_pos B
  have hc₀pos : 0 < flipDensityConst d k := flipDensityConst_pos (by omega) (by omega)
  have hcpos : 0 < flipTailConst d k := flipTailConst_pos (by omega) (by omega)
  set C₄ : ℝ := 3 * ((k : ℝ) * d) ^ 2 + 4 * ((k : ℝ) * d) ^ 3
  set C : ℝ :=
    (k : ℝ) * d / (kappaBound B * flipDensityConst d k) ^ 2 +
      (8 + 2 * βstar ^ 2) * C₄ / (kappaBound B * flipDensityConst d k * B) ^ 4 +
      27 * (2 + 2 * βstar ^ 2) / flipTailConst d k ^ 3
  have hC : 0 < C := by dsimp [C, C₄]; positivity
  refine ⟨C, hC, fun {n} hn Φ hΦ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsat := lem_flippable_sat βstar hd hk hcond hΦ
  let G₂ : Set (Fin n → Bool) :=
    {σ | Φ.Satisfies σ ∧ flipDensityConst d k * (n : ℝ) ≤ (flippableCount Φ σ : ℝ)}
  have hpt : ∀ σ : Fin n → Bool,
      (mpleEst Φ σ - βstar) ^ 2 ≤
        (mpleGrad Φ βstar σ) ^ 2 / (kappaBound B * flipDensityConst d k * (n : ℝ)) ^ 2 +
          (8 + 2 * βstar ^ 2) * (n : ℝ) * (mpleGrad Φ βstar σ) ^ 4 /
            (kappaBound B * flipDensityConst d k * B * (n : ℝ)) ^ 4 +
          if σ ∈ G₂ then 0 else (2 + 2 * βstar ^ 2) * (n : ℝ) ^ 2 := by
    intro σ
    have hnn1 : 0 ≤ (mpleGrad Φ βstar σ) ^ 2 /
        (kappaBound B * flipDensityConst d k * (n : ℝ)) ^ 2 := by positivity
    have hnn2 : 0 ≤ (8 + 2 * βstar ^ 2) * (n : ℝ) * (mpleGrad Φ βstar σ) ^ 4 /
        (kappaBound B * flipDensityConst d k * B * (n : ℝ)) ^ 4 := by positivity
    by_cases hσ : σ ∈ G₂
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hσ), add_zero]
      rcases Set.mem_ofPred_eq.mp hσ with ⟨hsatσ, hfl⟩
      by_cases hg : |mpleGrad Φ βstar σ| < kappaBound B * (flippableCount Φ σ : ℝ) * B
      · have hmvt := mpleEst_mvt_bound hsatσ hβ hB hc₀pos hn hfl
          (by rw [← kappaBound_def]; exact hg)
        rw [← kappaBound_def] at hmvt
        have hsq : (mpleEst Φ σ - βstar) ^ 2 ≤
            (mpleGrad Φ βstar σ) ^ 2 / (kappaBound B * flipDensityConst d k * (n : ℝ)) ^ 2 := by
          rw [← sq_abs (mpleEst Φ σ - βstar), ← sq_abs (mpleGrad Φ βstar σ), ← div_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) hmvt.2.2 2
        linarith
      · push Not at hg
        have h1 : kappaBound B * flipDensityConst d k * B * (n : ℝ) ≤ |mpleGrad Φ βstar σ| := by
          have : kappaBound B * (flipDensityConst d k * (n : ℝ)) * B ≤
              kappaBound B * (flippableCount Φ σ : ℝ) * B :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfl hκpos.le) hB.le
          linarith
        have h4 : 1 ≤ (mpleGrad Φ βstar σ) ^ 4 /
            (kappaBound B * flipDensityConst d k * B * (n : ℝ)) ^ 4 := by
          rw [one_le_div (by positivity)]
          have hpow := pow_le_pow_left₀ (by positivity) h1 4
          simpa only [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs] using hpow
        have hm2 : (mpleEst Φ σ - βstar) ^ 2 ≤ (8 + 2 * βstar ^ 2) * (n : ℝ) := by
          have htri : |mpleEst Φ σ - βstar| ≤ 2 * Real.sqrt n + |βstar| :=
            (abs_sub _ _).trans (add_le_add (abs_mpleEst_le_two_mul_sqrt Φ hn σ) le_rfl)
          have hsq := (sq_abs (mpleEst Φ σ - βstar)).symm.trans_le
            (pow_le_pow_left₀ (abs_nonneg _) htri 2)
          have h2ab : (2 * Real.sqrt n + |βstar|) ^ 2 ≤
              2 * (2 * Real.sqrt n) ^ 2 + 2 * βstar ^ 2 := by
            linarith [sq_nonneg (2 * Real.sqrt n - |βstar|), sq_abs βstar]
          have hsqn : (2 * Real.sqrt n) ^ 2 = 4 * (n : ℝ) := by
            rw [mul_pow, Real.sq_sqrt hn_pos.le]; norm_num
          have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
          nlinarith [sq_nonneg βstar]
        have hmul := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ (8 + 2 * βstar ^ 2) * n)
        rw [mul_one, mul_div_assoc'] at hmul
        linarith [hm2.trans hmul]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hσ)]
      have hm2 : (mpleEst Φ σ - βstar) ^ 2 ≤ (2 + 2 * βstar ^ 2) * (n : ℝ) ^ 2 := by
        have htri : |mpleEst Φ σ - βstar| ≤ (n : ℝ) + |βstar| :=
          (abs_sub _ _).trans (add_le_add (abs_mpleEst_le_nat Φ hn σ) le_rfl)
        have hsq := (sq_abs (mpleEst Φ σ - βstar)).symm.trans_le
          (pow_le_pow_left₀ (abs_nonneg _) htri 2)
        have h2ab : ((n : ℝ) + |βstar|) ^ 2 ≤ 2 * (n : ℝ) ^ 2 + 2 * βstar ^ 2 := by
          linarith [sq_nonneg ((n : ℝ) - |βstar|), sq_abs βstar]
        have h1n : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hn)
        nlinarith [sq_nonneg βstar]
      linarith
  have hE_le := gibbsExpectation_le_gibbsExpectation (Φ := Φ) (β := βstar) hpt
  rw [gibbsExpectation_add, gibbsExpectation_add] at hE_le
  have h2m : gibbsExpectation Φ βstar (fun σ ↦ (mpleGrad Φ βstar σ) ^ 2 /
        (kappaBound B * flipDensityConst d k * (n : ℝ)) ^ 2) ≤
      (k : ℝ) * d / (kappaBound B * flipDensityConst d k) ^ 2 / (n : ℝ) := by
    have heq : ∀ σ, gibbsProb Φ βstar σ *
        ((mpleGrad Φ βstar σ) ^ 2 / (kappaBound B * flipDensityConst d k * (n : ℝ)) ^ 2) =
        (1 / (kappaBound B * flipDensityConst d k * (n : ℝ)) ^ 2) *
          (gibbsProb Φ βstar σ * (mpleGrad Φ βstar σ) ^ 2) := fun σ ↦ by ring
    rw [gibbsExpectation_def]; simp_rw [heq, ← Finset.mul_sum, ← gibbsExpectation_def]
    have hmul := mul_le_mul_of_nonneg_left
      (gkk_first_deriv_second_moment_le (by omega) (by omega) hΦ βstar)
      (by positivity : 0 ≤ 1 / (kappaBound B * flipDensityConst d k * (n : ℝ)) ^ 2)
    refine hmul.trans_eq ?_; field_simp [hκpos.ne', hc₀pos.ne', hn_pos.ne']
  have h4m : gibbsExpectation Φ βstar (fun σ ↦ (8 + 2 * βstar ^ 2) * (n : ℝ) *
        (mpleGrad Φ βstar σ) ^ 4 / (kappaBound B * flipDensityConst d k * B * (n : ℝ)) ^ 4) ≤
      (8 + 2 * βstar ^ 2) * C₄ / (kappaBound B * flipDensityConst d k * B) ^ 4 / (n : ℝ) := by
    have heq : ∀ σ, gibbsProb Φ βstar σ *
        ((8 + 2 * βstar ^ 2) * (n : ℝ) * (mpleGrad Φ βstar σ) ^ 4 /
          (kappaBound B * flipDensityConst d k * B * (n : ℝ)) ^ 4) =
        ((8 + 2 * βstar ^ 2) * (n : ℝ) /
          (kappaBound B * flipDensityConst d k * B * (n : ℝ)) ^ 4) *
          (gibbsProb Φ βstar σ * (mpleGrad Φ βstar σ) ^ 4) := fun σ ↦ by ring
    rw [gibbsExpectation_def]; simp_rw [heq, ← Finset.mul_sum, ← gibbsExpectation_def]
    have hmul := mul_le_mul_of_nonneg_left
      (gkk_first_deriv_fourth_moment_le (by omega) (by omega) hΦ βstar)
      (by positivity : 0 ≤ (8 + 2 * βstar ^ 2) * (n : ℝ) /
        (kappaBound B * flipDensityConst d k * B * (n : ℝ)) ^ 4)
    refine hmul.trans_eq ?_; dsimp [C₄]; field_simp [hκpos.ne', hc₀pos.ne', hB.ne', hn_pos.ne']
  have htail : gibbsExpectation Φ βstar
      (fun σ ↦ if σ ∈ G₂ then (0 : ℝ) else (2 + 2 * βstar ^ 2) * (n : ℝ) ^ 2) ≤
      27 * (2 + 2 * βstar ^ 2) / flipTailConst d k ^ 3 / (n : ℝ) := by
    classical
    have heq : gibbsExpectation Φ βstar
        (fun σ ↦ if σ ∈ G₂ then (0 : ℝ) else (2 + 2 * βstar ^ 2) * (n : ℝ) ^ 2) =
        (2 + 2 * βstar ^ 2) * (n : ℝ) ^ 2 * gibbsEventProb Φ βstar G₂ᶜ := by
      rw [gibbsExpectation_def, gibbsEventProb_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      by_cases hσ : σ ∈ G₂
      · have hnc : ¬ σ ∈ G₂ᶜ := not_not_intro hσ
        rw [ite_eq_left_of_eq_true _ _ (eq_true hσ),
          ite_eq_right_of_eq_false _ _ (eq_false hnc), mul_zero, mul_zero]
      · have hc : σ ∈ G₂ᶜ := hσ
        rw [ite_eq_right_of_eq_false _ _ (eq_false hσ),
          ite_eq_left_of_eq_true _ _ (eq_true hc)]; ring
    have hfl := lem_flippable βstar hd hk hcond hΦ
    rw [← gibbsEventProb_inter_satisfies] at hfl
    have hG₂_eq : G₂ =
        {σ | (n : ℝ) / (3 * (d : ℝ) ^ 2 * (k : ℝ) ^ 2) ≤ (flippableCount Φ σ : ℝ)} ∩
          {σ | Φ.Satisfies σ} := by
      ext σ; simp only [G₂, Set.mem_inter_iff, Set.mem_ofPred_eq, flipDensityConst_def,
        one_div_mul_eq_div, and_comm]
    have hprob : gibbsEventProb Φ βstar G₂ᶜ ≤ Real.exp (-flipTailConst d k * n) := by
      rw [hG₂_eq, gibbsEventProb_compl hsat, show -flipTailConst d k * (n : ℝ) =
        -(1 / (6 * (d : ℝ) ^ 2 * (k : ℝ) ^ 2)) * (n : ℝ) by rw [flipTailConst_def]]
      linarith [hfl]
    have hexp : Real.exp (-flipTailConst d k * n) ≤
        27 / (flipTailConst d k ^ 3 * (n : ℝ) ^ 3) := by
      have hx : 0 ≤ flipTailConst d k * (n : ℝ) := by positivity
      have h1 : flipTailConst d k * (n : ℝ) / 3 ≤
          Real.exp (flipTailConst d k * (n : ℝ) / 3) := by
        linarith [Real.add_one_le_exp (flipTailConst d k * (n : ℝ) / 3)]
      have h3 : (flipTailConst d k * (n : ℝ)) ^ 3 / 27 ≤ Real.exp (flipTailConst d k * n) := by
        have hp := pow_le_pow_left₀ (by positivity) h1 3
        rw [← Real.exp_nat_mul] at hp
        simpa only [div_pow, show (3 : ℝ) ^ 3 = 27 by norm_num,
          show (3 : ℕ) * (flipTailConst d k * (n : ℝ) / 3) = flipTailConst d k * n by ring]
          using hp
      rw [neg_mul, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
      exact div_le_of_le_mul₀ (by positivity) (by positivity) (by linarith [h3])
    rw [heq]
    calc (2 + 2 * βstar ^ 2) * (n : ℝ) ^ 2 * gibbsEventProb Φ βstar G₂ᶜ
      _ ≤ (2 + 2 * βstar ^ 2) * (n : ℝ) ^ 2 * (27 / (flipTailConst d k ^ 3 * (n : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_left (hprob.trans hexp) (by positivity)
      _ = 27 * (2 + 2 * βstar ^ 2) / flipTailConst d k ^ 3 / (n : ℝ) := by
          field_simp [hcpos.ne', hn_pos.ne']
  calc gibbsExpectation Φ βstar (fun σ ↦ (mpleEst Φ σ - βstar) ^ 2)
    _ ≤ _ := hE_le
    _ ≤ (k : ℝ) * d / (kappaBound B * flipDensityConst d k) ^ 2 / (n : ℝ) +
          (8 + 2 * βstar ^ 2) * C₄ / (kappaBound B * flipDensityConst d k * B) ^ 4 / (n : ℝ) +
          27 * (2 + 2 * βstar ^ 2) / flipTailConst d k ^ 3 / (n : ℝ) :=
        add_le_add (add_le_add h2m h4m) htail
    _ = C / (n : ℝ) := by dsimp [C]; ring

/-- Fixed-`ε` Markov corollary of `thm_consistent_mse` for the exact MPLE `mpleEst`. -/
theorem thm_consistent_eps {k d : ℕ} (βstar : ℝ) (hd : 3 ≤ d) (hk : 3 ≤ k)
    (hcond : (d : ℝ) ≤ (1 / (Real.exp 3 * Real.sqrt k)) *
      (1 + Real.exp (-|βstar|)) ^ ((k : ℝ) / 2)) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ (Φ : KSATFormula n k), Φ.InClass d →
      ∀ {ε : ℝ}, 0 < ε →
        gibbsEventProb Φ βstar
          {σ | |mpleEst Φ σ - βstar| ≤ ε} ≥
          1 - C / ((n : ℝ) * ε ^ 2) := by
  obtain ⟨C, hC, hmse⟩ := thm_consistent_mse βstar hd hk hcond
  refine ⟨C, hC, fun {n} hn Φ hΦ {ε} hε ↦ ?_⟩
  exact eventProb_abs_le_of_mse (lem_flippable_sat βstar hd hk hcond hΦ) _
    (hmse hn Φ hΦ) hn hε

private lemma thm_algo_bound_chebyshev_of_steps {k d : ℕ} {B : ℝ} (hB : 0 < B)
    (hd : 3 ≤ d) (hk : 3 ≤ k)
    (hcond : (d : ℝ) ≤ (1 / (Real.exp 3 * Real.sqrt k)) *
      (1 + Real.exp (-B)) ^ ((k : ℝ) / 2))
    {δ : ℝ} (hδ : 0 < δ) (steps : ℕ → ℕ)
    (hclose : ∀ {n : ℕ} {Φ : KSATFormula n k} {σ : Fin n → Bool},
      Φ.Satisfies σ → HasUniqueMPLE Φ σ → |mpleEst Φ σ| ≤ 2 * B → 1 ≤ n →
        |binarySearchMPLE Φ B (steps n) σ - mpleEst Φ σ| ≤ 1 / Real.sqrt n) :
    ∃ c > 0, ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ (Φ : KSATFormula n k), Φ.InClass d →
      ∀ (βstar : ℝ), |βstar| ≤ B →
        gibbsEventProb Φ βstar
          {σ | |binarySearchMPLE Φ B (steps n) σ - βstar| ≤ C / Real.sqrt n} ≥
          1 - δ - Real.exp (-c * n) := by
  have hκpos : 0 < kappaBound B := kappaBound_pos B
  have hc₀pos : 0 < flipDensityConst d k := flipDensityConst_pos (by omega) (by omega)
  have hcpos : 0 < flipTailConst d k := flipTailConst_pos (by omega) (by omega)
  let thr : ℝ := (k : ℝ) * d / (δ * (kappaBound B * flipDensityConst d k * B) ^ 2)
  let N₀ : ℕ := Nat.ceil thr + 1
  have hN0_pos : 1 ≤ N₀ := by simp [N₀]
  set C : ℝ :=
    max (Real.sqrt ((k : ℝ) * d / δ) / (kappaBound B * flipDensityConst d k) + 1)
      (3 * B * Real.sqrt N₀)
  have hCpos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨flipTailConst d k, hcpos, C, hCpos, fun {n} hn Φ hΦ βstar hβ ↦ ?_⟩
  have hcondβ := cond_of_abs_le hβ hcond
  by_cases hn_ge : N₀ ≤ n
  · have hN0_lt : thr < (n : ℝ) := by
      have h1 : thr ≤ (Nat.ceil thr : ℝ) := Nat.le_ceil thr
      have h2 : (Nat.ceil thr : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn_ge
      linarith
    have hmain := estimator_chebyshev_large hd hk hB hβ hδ hcondβ hΦ hn hN0_lt
      (fun σ ↦ binarySearchMPLE Φ B (steps n) σ)
      (fun σ hsat hu hmb ↦ hclose hsat hu hmb hn)
    have hsub : {σ | HasUniqueMPLE Φ σ ∧ |mpleEst Φ σ| ≤ 2 * B ∧
          |binarySearchMPLE Φ B (steps n) σ - βstar| ≤
            (Real.sqrt ((k : ℝ) * d / δ) / (kappaBound B * flipDensityConst d k) + 1) /
              Real.sqrt n} ⊆
        {σ | |binarySearchMPLE Φ B (steps n) σ - βstar| ≤ C / Real.sqrt n} := by
      intro σ hσ
      have hle : (Real.sqrt ((k : ℝ) * d / δ) / (kappaBound B * flipDensityConst d k) + 1) /
            Real.sqrt n ≤ C / Real.sqrt n :=
        div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg n)
      exact hσ.2.2.trans hle
    exact hmain.trans (gibbsEventProb_mono hsub)
  · push Not at hn_ge
    have hsat := lem_flippable_sat βstar hd hk hcondβ hΦ
    have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    have hsqn_le : Real.sqrt n ≤ Real.sqrt N₀ := Real.sqrt_le_sqrt (by exact_mod_cast hn_ge.le)
    have hall : {σ | |binarySearchMPLE Φ B (steps n) σ - βstar| ≤ C / Real.sqrt n} =
        Set.univ := by
      ext σ
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hmem := binarySearchMPLE_mem_Icc Φ hB.le (steps n) σ
      have h3B : |binarySearchMPLE Φ B (steps n) σ - βstar| ≤ 3 * B := by
        rw [abs_le]
        exact ⟨by linarith [hmem.1, (abs_le.mp hβ).2], by linarith [hmem.2, (abs_le.mp hβ).1]⟩
      have h3B_le : 3 * B ≤ C / Real.sqrt n := by
        rw [le_div_iff₀ hsqn_pos]
        calc 3 * B * Real.sqrt n ≤ 3 * B * Real.sqrt N₀ :=
              mul_le_mul_of_nonneg_left hsqn_le (by positivity)
          _ ≤ C := le_max_right _ _
      exact h3B.trans h3B_le
    have huniv : gibbsEventProb Φ βstar Set.univ = 1 := by
      have h0 : gibbsEventProb Φ βstar (∅ : Set (Fin n → Bool)) = 0 := by
        classical
        rw [gibbsEventProb_def]
        simp
      have hc := gibbsEventProb_compl hsat βstar (∅ : Set (Fin n → Bool))
      simpa [h0] using hc
    rw [hall, huniv]
    linarith [Real.exp_pos (-flipTailConst d k * n)]

private lemma thm_algo_bound_mse_of_steps {k d : ℕ} {B : ℝ} (hB : 0 < B)
    (hd : 3 ≤ d) (hk : 3 ≤ k)
    (hcond : (d : ℝ) ≤ (1 / (Real.exp 3 * Real.sqrt k)) *
      (1 + Real.exp (-B)) ^ ((k : ℝ) / 2))
    (steps : ℕ → ℕ)
    (hclose : ∀ {n : ℕ} {Φ : KSATFormula n k} {σ : Fin n → Bool},
      Φ.Satisfies σ → HasUniqueMPLE Φ σ → |mpleEst Φ σ| ≤ 2 * B → 1 ≤ n →
        |binarySearchMPLE Φ B (steps n) σ - mpleEst Φ σ| ≤ 1 / Real.sqrt n) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ (Φ : KSATFormula n k), Φ.InClass d →
      ∀ (βstar : ℝ), |βstar| ≤ B →
        gibbsExpectation Φ βstar
          (fun σ ↦ (binarySearchMPLE Φ B (steps n) σ - βstar) ^ 2) ≤
          C / (n : ℝ) := by
  have hκpos : 0 < kappaBound B := kappaBound_pos B
  have hc₀pos : 0 < flipDensityConst d k := flipDensityConst_pos (by omega) (by omega)
  have hcpos : 0 < flipTailConst d k := flipTailConst_pos (by omega) (by omega)
  set C : ℝ := 2 * (1 : ℝ) ^ 2 +
    9 * (k : ℝ) * d / (kappaBound B * flipDensityConst d k) ^ 2 + 9 * B ^ 2 / flipTailConst d k
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun {n} hn Φ hΦ βstar hβ ↦ ?_⟩
  refine estimator_mse_core hd hk hB hβ (cond_of_abs_le hβ hcond) hΦ hn
    (fun σ ↦ binarySearchMPLE Φ B (steps n) σ) (fun σ ↦ ?_)
    (fun σ hsat hu hmb ↦ hclose hsat hu hmb hn)
  have hmem := binarySearchMPLE_mem_Icc Φ hB.le (steps n) σ
  rw [abs_le]
  exact ⟨by linarith [hmem.1, (abs_le.mp hβ).2], by linarith [hmem.2, (abs_le.mp hβ).1]⟩

/-- Repaired algorithmic Chebyshev theorem (`thm: algo bound`): for all `δ > 0`, there exist
constants `c, C > 0` independent of `n`, `Φ`, and `β*` (`|β*| ≤ B`) such that
`binarySearchMPLE Φ B (mpleSearchSteps B n) σ` is within `C / √n` of `β*` with probability
at least `1 - δ - exp (-c * n)`. -/
theorem thm_algo_bound_chebyshev {k d : ℕ} {B : ℝ} (hB : 0 < B) (hd : 3 ≤ d) (hk : 3 ≤ k)
    (hcond : (d : ℝ) ≤ (1 / (Real.exp 3 * Real.sqrt k)) *
      (1 + Real.exp (-B)) ^ ((k : ℝ) / 2))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c > 0, ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ (Φ : KSATFormula n k), Φ.InClass d →
      ∀ (βstar : ℝ), |βstar| ≤ B →
        gibbsEventProb Φ βstar
          {σ | |binarySearchMPLE Φ B (mpleSearchSteps B n) σ - βstar| ≤ C / Real.sqrt n} ≥
          1 - δ - Real.exp (-c * n) :=
  thm_algo_bound_chebyshev_of_steps hB hd hk hcond hδ (mpleSearchSteps B)
    (fun hsat hu hmb hn ↦ abs_binarySearchMPLE_mpleSearchSteps_sub_mpleEst_le hsat hu hmb hn)

/-- Repaired MSE bound for `binarySearchMPLE`: there exists `C > 0` independent of `n`, `Φ`, and
`β*` (`|β*| ≤ B`) such that `E[(binarySearchMPLE Φ B (mpleSearchSteps B n) σ - β*)^2] ≤ C / n`. -/
theorem thm_algo_bound_mse {k d : ℕ} {B : ℝ} (hB : 0 < B) (hd : 3 ≤ d) (hk : 3 ≤ k)
    (hcond : (d : ℝ) ≤ (1 / (Real.exp 3 * Real.sqrt k)) *
      (1 + Real.exp (-B)) ^ ((k : ℝ) / 2)) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ (Φ : KSATFormula n k), Φ.InClass d →
      ∀ (βstar : ℝ), |βstar| ≤ B →
        gibbsExpectation Φ βstar
          (fun σ ↦ (binarySearchMPLE Φ B (mpleSearchSteps B n) σ - βstar) ^ 2) ≤
          C / (n : ℝ) :=
  thm_algo_bound_mse_of_steps hB hd hk hcond (mpleSearchSteps B)
    (fun hsat hu hmb hn ↦ abs_binarySearchMPLE_mpleSearchSteps_sub_mpleEst_le hsat hu hmb hn)

/-- Fixed-`ε` Markov corollary of `thm_algo_bound_mse` for `binarySearchMPLE`. -/
theorem thm_algo_bound_eps {k d : ℕ} {B : ℝ} (hB : 0 < B) (hd : 3 ≤ d) (hk : 3 ≤ k)
    (hcond : (d : ℝ) ≤ (1 / (Real.exp 3 * Real.sqrt k)) *
      (1 + Real.exp (-B)) ^ ((k : ℝ) / 2)) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ (Φ : KSATFormula n k), Φ.InClass d →
      ∀ (βstar : ℝ), |βstar| ≤ B → ∀ {ε : ℝ}, 0 < ε →
        gibbsEventProb Φ βstar
          {σ | |binarySearchMPLE Φ B (mpleSearchSteps B n) σ - βstar| ≤ ε} ≥
          1 - C / ((n : ℝ) * ε ^ 2) := by
  obtain ⟨C, hC, hmse⟩ := thm_algo_bound_mse hB hd hk hcond
  refine ⟨C, hC, fun {n} hn Φ hΦ βstar hβ {ε} hε ↦ ?_⟩
  exact eventProb_abs_le_of_mse (lem_flippable_sat βstar hd hk (cond_of_abs_le hβ hcond) hΦ) _
    (hmse hn Φ hΦ βstar hβ) hn hε

/-- Repaired algorithmic Chebyshev theorem for `mpleStopSteps B n` (the exact stopping step
count of the `hi - lo ≤ 2 / √n` loop). -/
theorem thm_algo_bound_stop_chebyshev {k d : ℕ} {B : ℝ} (hB : 0 < B) (hd : 3 ≤ d) (hk : 3 ≤ k)
    (hcond : (d : ℝ) ≤ (1 / (Real.exp 3 * Real.sqrt k)) *
      (1 + Real.exp (-B)) ^ ((k : ℝ) / 2))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c > 0, ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ (Φ : KSATFormula n k), Φ.InClass d →
      ∀ (βstar : ℝ), |βstar| ≤ B →
        gibbsEventProb Φ βstar
          {σ | |binarySearchMPLE Φ B (mpleStopSteps B n) σ - βstar| ≤ C / Real.sqrt n} ≥
          1 - δ - Real.exp (-c * n) :=
  thm_algo_bound_chebyshev_of_steps hB hd hk hcond hδ (mpleStopSteps B)
    (fun hsat hu hmb hn ↦ abs_binarySearchMPLE_mpleStopSteps_sub_mpleEst_le hsat hu hmb hn)

/-- Repaired MSE bound for `binarySearchMPLE Φ B (mpleStopSteps B n)`. -/
theorem thm_algo_bound_stop_mse {k d : ℕ} {B : ℝ} (hB : 0 < B) (hd : 3 ≤ d) (hk : 3 ≤ k)
    (hcond : (d : ℝ) ≤ (1 / (Real.exp 3 * Real.sqrt k)) *
      (1 + Real.exp (-B)) ^ ((k : ℝ) / 2)) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ (Φ : KSATFormula n k), Φ.InClass d →
      ∀ (βstar : ℝ), |βstar| ≤ B →
        gibbsExpectation Φ βstar
          (fun σ ↦ (binarySearchMPLE Φ B (mpleStopSteps B n) σ - βstar) ^ 2) ≤
          C / (n : ℝ) :=
  thm_algo_bound_mse_of_steps hB hd hk hcond (mpleStopSteps B)
    (fun hsat hu hmb hn ↦ abs_binarySearchMPLE_mpleStopSteps_sub_mpleEst_le hsat hu hmb hn)

/-- Fixed-`ε` Markov corollary of `thm_algo_bound_stop_mse`. -/
theorem thm_algo_bound_stop_eps {k d : ℕ} {B : ℝ} (hB : 0 < B) (hd : 3 ≤ d) (hk : 3 ≤ k)
    (hcond : (d : ℝ) ≤ (1 / (Real.exp 3 * Real.sqrt k)) *
      (1 + Real.exp (-B)) ^ ((k : ℝ) / 2)) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ (Φ : KSATFormula n k), Φ.InClass d →
      ∀ (βstar : ℝ), |βstar| ≤ B → ∀ {ε : ℝ}, 0 < ε →
        gibbsEventProb Φ βstar
          {σ | |binarySearchMPLE Φ B (mpleStopSteps B n) σ - βstar| ≤ ε} ≥
          1 - C / ((n : ℝ) * ε ^ 2) := by
  obtain ⟨C, hC, hmse⟩ := thm_algo_bound_stop_mse hB hd hk hcond
  refine ⟨C, hC, fun {n} hn Φ hΦ βstar hβ {ε} hε ↦ ?_⟩
  exact eventProb_abs_le_of_mse (lem_flippable_sat βstar hd hk (cond_of_abs_le hβ hcond) hΦ) _
    (hmse hn Φ hΦ βstar hβ) hn hε

private lemma cond_64_1 :
    ((3 : ℕ) : ℝ) ≤ (1 / (Real.exp 3 * Real.sqrt ((64 : ℕ) : ℝ))) *
      (1 + Real.exp (-1)) ^ (((64 : ℕ) : ℝ) / 2) := by
  have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he3 : Real.exp 3 < 2.72 ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
  have hbase : (4 / 3 : ℝ) ≤ 1 + Real.exp (-1) := by
    rw [Real.exp_neg]
    have : (1 / 3 : ℝ) ≤ (Real.exp 1)⁻¹ := by
      rw [one_div]
      exact inv_anti₀ (Real.exp_pos 1) (by linarith)
    linarith
  have hpow : (4 / 3 : ℝ) ^ 32 ≤ (1 + Real.exp (-1)) ^ (((64 : ℕ) : ℝ) / 2) := by
    rw [show (((64 : ℕ) : ℝ) / 2) = (32 : ℕ) by norm_num, Real.rpow_natCast]
    exact pow_le_pow_left₀ (by norm_num) hbase 32
  have hsqrt : Real.sqrt ((64 : ℕ) : ℝ) = 8 := by
    rw [Nat.cast_ofNat, show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  have hnum : ((3 : ℕ) : ℝ) * (Real.exp 3 * 8) ≤ (4 / 3 : ℝ) ^ 32 := by
    have : (3 : ℝ) * (2.72 ^ 3 * 8) ≤ (4 / 3 : ℝ) ^ 32 := by norm_num
    nlinarith [he3]
  have hstep : ((3 : ℕ) : ℝ) * (Real.exp 3 * 8) ≤
      (1 + Real.exp (-1)) ^ (((64 : ℕ) : ℝ) / 2) := hnum.trans hpow
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact hstep

/-- Joint non-vacuity witness showing that all hypotheses of `thm_algo_bound_chebyshev`,
`thm_algo_bound_mse`, `thm_algo_bound_eps`, `thm_consistent_chebyshev`, and
`gkk_second_deriv_lower_bound` are simultaneously satisfied on a nontrivial parameter tuple. -/
theorem thm_algo_bound_nonvacuous :
    ∃ (B : ℝ) (k d n : ℕ) (Φ : KSATFormula n k) (βstar : ℝ),
      0 < B ∧ 3 ≤ d ∧ 3 ≤ k ∧ 1 ≤ n ∧ Φ.InClass d ∧ Φ.IsSatisfiable ∧ |βstar| ≤ B ∧
        (d : ℝ) ≤ (1 / (Real.exp 3 * Real.sqrt k)) * (1 + Real.exp (-B)) ^ ((k : ℝ) / 2) ∧
        (d : ℝ) ≤ (1 / (Real.exp 3 * Real.sqrt k)) *
          (1 + Real.exp (-|βstar|)) ^ ((k : ℝ) / 2) := by
  refine ⟨1, 64, 3, 64, KSATFormula.emptyFormula 64 64, 1 / 2,
    by norm_num, by decide, by decide, by decide,
    KSATFormula.emptyFormula_inClass 64 64 3,
    KSATFormula.isSatisfiable_emptyFormula 64 64, by norm_num, cond_64_1,
    cond_of_abs_le (by norm_num : |(1 / 2 : ℝ)| ≤ 1) cond_64_1⟩

end Papers.arxiv_2502_07135
