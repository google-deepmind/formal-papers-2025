module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Han, Moises Gomez Solis, "On the
   Ballistic Transport for limit-periodic Jacobi Matrices", arXiv:2509.16787 (v1),
   https://arxiv.org/abs/2509.16787. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16787.BallisticEstimate
public import Papers.arxiv_2509_16787.QuasiPeriodicComparison

import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Main Ballistic Transport Theorem for Exponential-Class Limit-Periodic Jacobi Matrices

Section 1 and Section 5 of Rui Han and Moises Gomez Solis, *On the Ballistic Transport for
limit-periodic Jacobi Matrices* (`arXiv:2509.16787v1`), proved under standard Lean axioms:
- Small-$\delta$ rescaling (`eventually_isPeriodicRBounded_of_gt`): if
  $\mathfrak{J}_{a,b} \in \mathcal{J}(R)$ and $\mathfrak{J}_{q_n} \to \mathfrak{J}_{a,b}$ in
  operator norm, then eventually $\mathfrak{J}_{q_n} \in \mathcal{J}_{q_n}(R')$ for every $R' > R$.
- Section 5.1 (`norm_groupVelocityOp_sub_succ_le`, `summable_norm_groupVelocityOp_sub_succ`,
  `limitingGroupVelocityOp`): Cauchy bound Eq. (84) on $\ell^1(\mathbb{Z}) \to \ell^2(\mathbb{Z})$,
  strong summability, and construction of the self-adjoint strong limit $Q_{\mathfrak{J}}$ on
  $\ell^2(\mathbb{Z})$.
- Section 5.2 (`tendsto_heisenbergPosition_limitingGroupVelocityOp`): strong convergence
  $t^{-1} X_{\mathfrak{J}}(t)\phi \to Q_{\mathfrak{J}}\phi$ on $\mathfrak{D}(X)$.
- Section 5.3 (`limitingGroupVelocityOp_ne_zero_of_mem_l1`): triviality of
  $\ker(Q_{\mathfrak{J}}) \cap \ell^1(\mathbb{Z})$.
- Headline Theorem 1.1 (`isStrongBallistic_of_gt_seven_c1Last`,
  `exists_eta_ballistic_of_exponentialClass`), degenerate periodic counterexample for Remark 1.3
  (`not_isStrongBallistic_of_periodic_zero`), and a genuinely non-periodic ballistic witness in
  $\mathcal{J}(2) \cap \mathrm{EC}(\eta)$ (`exists_nonperiodic_exponentialClass_ballistic`).

## Source correspondence

Corresponds to `Ballistic_paper.tex` (`arXiv:2509.16787v1`):
- Section 1 (Definition 1.2, Theorem 1.1, Remark 1.3):
  `isLimitPeriodic_of_isExponentialClass`, `isStrongBallistic_of_gt_seven_c1Last`,
  `exists_eta_ballistic_of_exponentialClass`, `not_isStrongBallistic_of_periodic_zero`.
- Section 2.1 (line 349): `eventually_isPeriodicRBounded_of_gt`.
- Section 5.1:
  `norm_groupVelocityOp_sub_succ_le`, `summable_norm_groupVelocityOp_sub_succ`,
  `limitingGroupVelocityOp`, `tendsto_limitingGroupVelocityOp`,
  `norm_limitingGroupVelocityOp_le`, `isSelfAdjoint_limitingGroupVelocityOp`.
- Section 5.2: `tendsto_heisenbergPosition_limitingGroupVelocityOp`.
- Section 5.3: `limitingGroupVelocityOp_ne_zero_of_mem_l1`.

## Formalization notes

None in this module; see `Papers/arxiv_2509_16787/README.md` (`## Formalization Notes`) for
paper-wide notes.
-/

public section

noncomputable section

open Filter Topology Complex
open scoped BigOperators ENNReal InnerProductSpace

namespace Papers.arxiv_2509_16787

/-! ### Section 2.1: Small-$\delta$ Rescaling and Shifted Approximants -/

/-- If $\mathfrak{J}_{a,b} \in \mathcal{J}(R)$ and $\mathfrak{J}_{q_n} \to \mathfrak{J}_{a,b}$ in
operator norm, then for every $R' > R$, eventually $\mathfrak{J}_{q_n} \in \mathcal{J}_{q_n}(R')$
(Section 2.1, line 349). -/
theorem eventually_isPeriodicRBounded_of_gt {R R' : ℝ} {a b : LInftyReal}
    (hR : isRBounded R a b) (hRR' : R < R') {q : ℕ → ℕ} {aPer bPer : ℕ → LInftyReal}
    (hper : ∀ n : ℕ, isPeriodic (q n) (aPer n) (bPer n))
    (hconv : Tendsto (fun n : ℕ ↦ ‖JacobiOperator.jacobiOperator a b -
      JacobiOperator.jacobiOperator (aPer n) (bPer n)‖) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, isPeriodicRBounded (q n) R' (aPer n) (bPer n) := by
  have hRpos : 0 < R := hR.1
  have hR'pos : 0 < R' := hRpos.trans hRR'
  let δ : ℝ := min (1 / R - 1 / R') (R' - R)
  have hδ : 0 < δ := lt_min (sub_pos.mpr (one_div_lt_one_div_of_lt hRpos hRR')) (sub_pos.mpr hRR')
  filter_upwards [hconv.eventually (Metric.ball_mem_nhds 0 hδ)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hn
  refine ⟨⟨hR'pos, fun m ↦ ?_⟩, hper n⟩
  have hcoeff := (norm_sub_coeff_le_norm_jacobiOperator_sub a b (aPer n) (bPer n) m).trans hn.le
  have ha_abs := abs_le.mp ((le_max_left _ _).trans hcoeff)
  have hb_diff : |b m - bPer n m| ≤ δ := (le_max_right _ _).trans hcoeff
  obtain ⟨ha_lo, ha_hi, hb_hi⟩ := hR.2 m
  have hδ₁ : δ ≤ 1 / R - 1 / R' := min_le_left _ _
  have hδ₂ : δ ≤ R' - R := min_le_right _ _
  refine ⟨by linarith [ha_abs.2], by linarith [ha_abs.1], ?_⟩
  have hb1 : |bPer n m| ≤ |b m| + |b m - bPer n m| := by
    simpa [abs_sub_comm] using abs_add_le (b m) (bPer n m - b m)
  linarith

private lemma period_lt_succ {q : ℕ → ℕ} (hq_pos : ∀ n : ℕ, 0 < q n)
    (hq_step : ∀ n : ℕ, q n ∣ q (n + 1) ∧ q n ≠ q (n + 1)) (n : ℕ) : q n < q (n + 1) :=
  lt_of_le_of_ne (Nat.le_of_dvd (hq_pos (n + 1)) (hq_step n).1) (hq_step n).2

private lemma two_mul_period_le_succ {q : ℕ → ℕ} (hq_pos : ∀ n : ℕ, 0 < q n)
    (hq_step : ∀ n : ℕ, q n ∣ q (n + 1) ∧ q n ≠ q (n + 1)) (n : ℕ) :
    2 * q n ≤ q (n + 1) := by
  obtain ⟨m, hm⟩ := (hq_step n).1
  have hm2 : 2 ≤ m := by
    by_contra hm_lt
    rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
    · exact (hq_pos (n + 1)).ne' (hm.trans (mul_zero _))
    · exact (hq_step n).2 (hm.trans (mul_one _)).symm
  calc 2 * q n = q n * 2 := by ring
    _ ≤ q n * m := Nat.mul_le_mul_left (q n) hm2
    _ = q (n + 1) := hm.symm

private lemma two_pow_le_period {q : ℕ → ℕ} (hq_pos : ∀ n : ℕ, 0 < q n)
    (hq_step : ∀ n : ℕ, q n ∣ q (n + 1) ∧ q n ≠ q (n + 1)) (n : ℕ) : 2 ^ n ≤ q n := by
  induction n with
  | zero => exact hq_pos 0
  | succ n ih =>
    calc 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      _ ≤ 2 * q n := Nat.mul_le_mul_left 2 ih
      _ ≤ q (n + 1) := two_mul_period_le_succ hq_pos hq_step n

private lemma period_add_le {q : ℕ → ℕ} (hq_pos : ∀ n : ℕ, 0 < q n)
    (hq_step : ∀ n : ℕ, q n ∣ q (n + 1) ∧ q n ≠ q (n + 1)) (n m : ℕ) :
    q n + m ≤ q (n + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hlt := period_lt_succ hq_pos hq_step (n + m)
    rw [show n + (m + 1) = n + m + 1 by omega]
    omega

private lemma tendsto_period_real_atTop {q : ℕ → ℕ} (hq_pos : ∀ n : ℕ, 0 < q n)
    (hq_step : ∀ n : ℕ, q n ∣ q (n + 1) ∧ q n ≠ q (n + 1)) :
    Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop
  have h0 := period_add_le hq_pos hq_step 0 n
  rw [zero_add] at h0
  exact_mod_cast (by omega : n ≤ q n)

private lemma tendsto_norm_jacobiOperator_sub_of_ec {η : ℝ} {a b : LInftyReal}
    {q : ℕ → ℕ} {aPer bPer : ℕ → LInftyReal} (hη : 0 < η)
    (hq : ∀ n : ℕ, isPeriodic (q n) (aPer n) (bPer n) ∧ q n ∣ q (n + 1) ∧ q n ≠ q (n + 1))
    (hlim : Tendsto (fun n : ℕ ↦ (q (n + 1) : ℝ) ^ 3 * Real.exp (η * (q n : ℝ)) *
      ‖JacobiOperator.jacobiOperator a b - JacobiOperator.jacobiOperator (aPer n) (bPer n)‖)
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      ‖JacobiOperator.jacobiOperator a b - JacobiOperator.jacobiOperator (aPer n) (bPer n)‖)
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
  have hq1 : (1 : ℝ) ≤ (q (n + 1) : ℝ) ^ 3 :=
    one_le_pow₀ (by exact_mod_cast (hq (n + 1)).1.1)
  have hexp : (1 : ℝ) ≤ Real.exp (η * (q n : ℝ)) := Real.one_le_exp (by positivity)
  exact le_mul_of_one_le_left (norm_nonneg _) (by nlinarith)

private lemma exists_rescaled_shifted_approximants {R η : ℝ} {a b : LInftyReal}
    (hR : isRBounded R a b) (hη : 7 * c1Last R < η) (hEC : IsExponentialClass η a b) :
    ∃ (R' : ℝ) (q : ℕ → ℕ) (aPer bPer : ℕ → LInftyReal),
      R < R' ∧ isRBounded R' a b ∧ 7 * c1Last R' < η ∧
      (∀ n : ℕ, isPeriodicRBounded (q n) R' (aPer n) (bPer n)) ∧
      (∀ n : ℕ, q n ∣ q (n + 1) ∧ q n ≠ q (n + 1)) ∧
      (∀ n : ℕ, ‖JacobiOperator.jacobiOperator a b -
        JacobiOperator.jacobiOperator (aPer n) (bPer n)‖ ≤
          (1 / 2 : ℝ) * Real.exp (-η * (q n : ℝ)) / (q (n + 1) : ℝ) ^ 3) ∧
      (∀ n : ℕ, ‖JacobiOperator.jacobiOperator (aPer (n + 1)) (bPer (n + 1)) -
        JacobiOperator.jacobiOperator (aPer n) (bPer n)‖ ≤ gammaSeq η q n) := by
  have hcont : ContinuousAt (fun x : ℝ ↦ 7 * c1Last x) R :=
    (continuous_c1Last.const_mul 7).continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (η - 7 * c1Last R) (sub_pos.mpr hη)
  let R' : ℝ := R + δ / 2
  have hRR' : R < R' := by dsimp only [R']; linarith
  have hR'c1 : 7 * c1Last R' < η := by
    have hdist : dist R' R < δ := by
      rw [Real.dist_eq, show R' - R = δ / 2 by dsimp only [R']; ring, abs_of_pos (half_pos hδ_pos)]
      linarith
    linarith [(abs_lt.mp (by simpa only [Real.dist_eq] using hδ hdist)).2]
  have hR'ab : isRBounded R' a b := ⟨hR.1.trans hRR', fun m ↦ by
    obtain ⟨ha_lo, ha_hi, hb_hi⟩ := hR.2 m
    exact ⟨(one_div_lt_one_div_of_lt hR.1 hRR').le.trans ha_lo, ha_hi.trans hRR'.le,
      hb_hi.trans hRR'.le⟩⟩
  obtain ⟨hη_pos, q₀, aPer₀, bPer₀, hq₀, hlim₀⟩ := (isExponentialClass_iff η a b).mp hEC
  have hR'ev := eventually_isPeriodicRBounded_of_gt hR hRR' (fun n ↦ (hq₀ n).1)
    (tendsto_norm_jacobiOperator_sub_of_ec hη_pos hq₀ hlim₀)
  have hev_rate : ∀ᶠ n : ℕ in atTop,
      ‖JacobiOperator.jacobiOperator a b - JacobiOperator.jacobiOperator (aPer₀ n) (bPer₀ n)‖ ≤
        (1 / 2 : ℝ) * Real.exp (-η * (q₀ n : ℝ)) / (q₀ (n + 1) : ℝ) ^ 3 := by
    filter_upwards [hlim₀.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))] with
      n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn
    have hq1_pos : (0 : ℝ) < (q₀ (n + 1) : ℝ) := Nat.cast_pos.mpr (hq₀ (n + 1)).1.1
    rw [le_div_iff₀ (by positivity)]
    have hcancel : Real.exp (-η * (q₀ n : ℝ)) * Real.exp (η * (q₀ n : ℝ)) = 1 := by
      rw [neg_mul, Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero _)]
    calc ‖JacobiOperator.jacobiOperator a b - JacobiOperator.jacobiOperator (aPer₀ n) (bPer₀ n)‖ *
          (q₀ (n + 1) : ℝ) ^ 3
        = Real.exp (-η * (q₀ n : ℝ)) * ((q₀ (n + 1) : ℝ) ^ 3 * Real.exp (η * (q₀ n : ℝ)) *
            ‖JacobiOperator.jacobiOperator a b -
              JacobiOperator.jacobiOperator (aPer₀ n) (bPer₀ n)‖) := by
          conv_lhs => rw [← one_mul (_ * _), ← hcancel]
          ring
      _ ≤ Real.exp (-η * (q₀ n : ℝ)) * (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hn.le (Real.exp_pos _).le
      _ = (1 / 2 : ℝ) * Real.exp (-η * (q₀ n : ℝ)) := mul_comm _ _
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hR'ev.and hev_rate)
  let q : ℕ → ℕ := fun n ↦ q₀ (n + N₀)
  let aPer : ℕ → LInftyReal := fun n ↦ aPer₀ (n + N₀)
  let bPer : ℕ → LInftyReal := fun n ↦ bPer₀ (n + N₀)
  have hstep : ∀ n : ℕ, q n ∣ q (n + 1) ∧ q n ≠ q (n + 1) := fun n ↦ by
    simpa [q, Nat.add_right_comm] using (hq₀ (n + N₀)).2
  have happrox : ∀ n : ℕ, ‖JacobiOperator.jacobiOperator a b -
      JacobiOperator.jacobiOperator (aPer n) (bPer n)‖ ≤
      (1 / 2 : ℝ) * Real.exp (-η * (q n : ℝ)) / (q (n + 1) : ℝ) ^ 3 := fun n ↦ by
    simpa [q, aPer, bPer, Nat.add_right_comm] using (hN₀ (n + N₀) (by omega)).2
  refine ⟨R', q, aPer, bPer, hRR', hR'ab, hR'c1,
    fun n ↦ (hN₀ (n + N₀) (by omega)).1, hstep, happrox, fun n ↦ ?_⟩
  have hq_lt := period_lt_succ (fun k ↦ (hq₀ (k + N₀)).1.1) hstep n
  have hq1_lt := period_lt_succ (fun k ↦ (hq₀ (k + N₀)).1.1) hstep (n + 1)
  have hq1_pos : (0 : ℝ) < (q (n + 1) : ℝ) := Nat.cast_pos.mpr (hq₀ (n + 1 + N₀)).1.1
  have hmono_bd : (1 / 2 : ℝ) * Real.exp (-η * (q (n + 1) : ℝ)) / (q (n + 2) : ℝ) ^ 3 ≤
      (1 / 2 : ℝ) * Real.exp (-η * (q n : ℝ)) / (q (n + 1) : ℝ) ^ 3 := by
    have hcast : (q n : ℝ) ≤ (q (n + 1) : ℝ) := Nat.cast_le.mpr hq_lt.le
    have hexp_le := Real.exp_le_exp.mpr (by nlinarith : -η * (q (n + 1) : ℝ) ≤ -η * (q n : ℝ))
    have hpow_le : (q (n + 1) : ℝ) ^ 3 ≤ (q (n + 2) : ℝ) ^ 3 :=
      pow_le_pow_left₀ hq1_pos.le (Nat.cast_le.mpr hq1_lt.le) 3
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hexp_le (by norm_num))
      (pow_pos hq1_pos 3) hpow_le
  have htri : ‖JacobiOperator.jacobiOperator (aPer (n + 1)) (bPer (n + 1)) -
        JacobiOperator.jacobiOperator (aPer n) (bPer n)‖ ≤
      ‖JacobiOperator.jacobiOperator a b -
          JacobiOperator.jacobiOperator (aPer (n + 1)) (bPer (n + 1))‖ +
      ‖JacobiOperator.jacobiOperator a b - JacobiOperator.jacobiOperator (aPer n) (bPer n)‖ := by
    rw [show JacobiOperator.jacobiOperator (aPer (n + 1)) (bPer (n + 1)) -
        JacobiOperator.jacobiOperator (aPer n) (bPer n) =
        (JacobiOperator.jacobiOperator a b - JacobiOperator.jacobiOperator (aPer n) (bPer n)) -
        (JacobiOperator.jacobiOperator a b -
          JacobiOperator.jacobiOperator (aPer (n + 1)) (bPer (n + 1))) by abel]
    exact (norm_sub_le _ _).trans_eq (add_comm _ _)
  have hhalf : (1 / 2 : ℝ) * Real.exp (-η * (q n : ℝ)) / (q (n + 1) : ℝ) ^ 3 +
      (1 / 2 : ℝ) * Real.exp (-η * (q n : ℝ)) / (q (n + 1) : ℝ) ^ 3 =
      Real.exp (-η * (q n : ℝ)) / (q (n + 1) : ℝ) ^ 3 := by ring
  rw [gammaSeq_def]
  linarith [happrox n, (happrox (n + 1)).trans hmono_bd, hhalf]

/-! ### Section 5.1: Eq. (84), Summability, and Strong Limit $Q_{\mathfrak{J}}$ -/

private def eta0Choice (R η : ℝ) : ℝ :=
  (5 * c1Last R + min η ((4 * η - 3 * c1Last R) / 5)) / 2

private lemma eta0Choice_bounds {R η : ℝ} (hη : 7 * c1Last R < η) :
    5 * c1Last R < eta0Choice R η ∧
    eta0Choice R η < (4 * η - 3 * c1Last R) / 5 ∧
    eta0Choice R η < η ∧
    c1Last R < eta0Choice R η := by
  have hc1 : 0 < c1Last R := c1Last_pos R
  have hmin : 5 * c1Last R < min η ((4 * η - 3 * c1Last R) / 5) :=
    lt_min (by linarith) (by linarith)
  have hlt : eta0Choice R η < min η ((4 * η - 3 * c1Last R) / 5) := by
    dsimp only [eta0Choice]; linarith
  exact ⟨by dsimp only [eta0Choice]; linarith, lt_of_lt_of_le hlt (min_le_right _ _),
    lt_of_lt_of_le hlt (min_le_left _ _), by dsimp only [eta0Choice]; linarith⟩

private def epsSeq (η₀ : ℝ) (q : ℕ → ℕ) (n : ℕ) : ℝ :=
  ((q n : ℝ) ^ 2)⁻¹ * Real.exp (-η₀ * (q n : ℝ))

private def epsTildeSeq (η₀ : ℝ) (q : ℕ → ℕ) (n : ℕ) : ℝ :=
  ((q (n + 1) : ℝ) ^ 2)⁻¹ * Real.exp (-η₀ * (q n : ℝ))

private def timeSeq (R η₀ : ℝ) (q : ℕ → ℕ) (n : ℕ) : ℝ :=
  (q (n + 1) : ℝ) ^ 3 * Real.exp (((5 * η₀ - c1Last R) / 4) * (q n : ℝ))

private lemma epsSeq_pos {η₀ : ℝ} {q : ℕ → ℕ} {n : ℕ} (hq : 0 < q n) : 0 < epsSeq η₀ q n := by
  have hqp : (0 : ℝ) < (q n : ℝ) := Nat.cast_pos.mpr hq
  dsimp only [epsSeq]; positivity

private lemma epsTildeSeq_pos {η₀ : ℝ} {q : ℕ → ℕ} {n : ℕ} (hq : 0 < q (n + 1)) :
    0 < epsTildeSeq η₀ q n := by
  have hqp : (0 : ℝ) < (q (n + 1) : ℝ) := Nat.cast_pos.mpr hq
  dsimp only [epsTildeSeq]; positivity

private lemma timeSeq_pos {R η₀ : ℝ} {q : ℕ → ℕ} {n : ℕ} (hq : 0 < q (n + 1)) :
    0 < timeSeq R η₀ q n := by
  have hqp : (0 : ℝ) < (q (n + 1) : ℝ) := Nat.cast_pos.mpr hq
  dsimp only [timeSeq]; positivity

private lemma one_le_timeSeq {R η₀ : ℝ} {q : ℕ → ℕ} {n : ℕ} (hq : 0 < q (n + 1))
    (hc1 : 0 < c1Last R) (hη₀ : c1Last R < η₀) : 1 ≤ timeSeq R η₀ q n := by
  have hq1 : (1 : ℝ) ≤ (q (n + 1) : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hq)
  have hexp : (1 : ℝ) ≤ Real.exp (((5 * η₀ - c1Last R) / 4) * (q n : ℝ)) :=
    Real.one_le_exp (mul_nonneg (by linarith) (Nat.cast_nonneg _))
  dsimp only [timeSeq]; nlinarith

private lemma gammaSeq_lt_epsTildeSeq {η η₀ : ℝ} {q : ℕ → ℕ} {n : ℕ}
    (hη : η₀ < η) (hqn : 0 < q n) (hq_lt : q n < q (n + 1)) :
    gammaSeq η q n < epsTildeSeq η₀ q n := by
  have hq1_ge : (2 : ℝ) ≤ (q (n + 1) : ℝ) := by exact_mod_cast (by omega : 2 ≤ q (n + 1))
  have hqn_pos : (0 : ℝ) < (q n : ℝ) := Nat.cast_pos.mpr hqn
  have hinv_le : ((q (n + 1) : ℝ) ^ 3)⁻¹ ≤ ((q (n + 1) : ℝ) ^ 2)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr (by nlinarith)
  have hexp_lt : Real.exp (-η * (q n : ℝ)) < Real.exp (-η₀ * (q n : ℝ)) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  rw [gammaSeq_def, div_eq_mul_inv, mul_comm (Real.exp _), epsTildeSeq]
  exact (mul_le_mul_of_nonneg_right hinv_le (Real.exp_pos _).le).trans_lt
    (mul_lt_mul_of_pos_left hexp_lt (by positivity))

private lemma norm_l2_le_norm_l1' (ϕ : L2Z) (hϕ1 : Memℓp (ϕ : ℤ → ℂ) 1) :
    ‖ϕ‖ ≤ ‖(⟨(ϕ : ℤ → ℂ), hϕ1⟩ : L1Z)‖ := by
  let ϕ₁ : L1Z := ⟨(ϕ : ℤ → ℂ), hϕ1⟩
  have hsum1 : Summable (fun n : ℤ ↦ ‖ϕ n‖) := by
    simpa [Real.rpow_one] using hϕ1.summable (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
  have hsum2 : Summable (fun n : ℤ ↦ ‖ϕ n‖ ^ 2) := by
    simpa [Real.rpow_two] using ϕ.2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have hle_sq : ‖ϕ‖ ^ 2 ≤ ‖ϕ₁‖ ^ 2 := by
    have h2 : ‖ϕ‖ ^ 2 = ∑' n : ℤ, ‖ϕ n‖ ^ 2 := by
      simpa [ENNReal.toReal_ofNat] using
        lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) ϕ
    have h1 : ‖ϕ₁‖ = ∑' n : ℤ, ‖ϕ n‖ := by
      simpa [ENNReal.toReal_one, ϕ₁] using
        lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal) ϕ₁
    rw [h2]
    have hpt : ∀ n : ℤ, ‖ϕ n‖ ^ 2 ≤ ‖ϕ n‖ * ‖ϕ₁‖ := fun n ↦ by
      have hn : ‖ϕ n‖ ≤ ‖ϕ₁‖ := by simpa [ϕ₁] using lp.norm_apply_le_norm one_ne_zero ϕ₁ n
      nlinarith [norm_nonneg (ϕ n)]
    calc ∑' n : ℤ, ‖ϕ n‖ ^ 2 ≤ ∑' n : ℤ, ‖ϕ n‖ * ‖ϕ₁‖ :=
          Summable.tsum_le_tsum hpt hsum2 (hsum1.mul_right _)
      _ = ‖ϕ₁‖ ^ 2 := by rw [tsum_mul_right, ← h1, sq]
  exact le_of_sq_le_sq hle_sq (norm_nonneg ϕ₁)

private lemma estimateI_algebra_le {R η₀ : ℝ} {q : ℕ → ℕ} {n : ℕ}
    (hR : 0 < R) (hq16 : 16 ≤ q n) (hq_lt : q n < q (n + 1)) :
    4 * R ^ 2 * (q n : ℝ) ^ 2 / ((timeSeq R η₀ q n) ^ 2 * (epsSeq η₀ q n) ^ 2) +
      64 * R ^ 2 * Real.exp (c1Last R * (q n : ℝ) / 2) * Real.sqrt (epsSeq η₀ q n) ≤
        9 * R ^ 2 * Real.exp (((c1Last R - η₀) / 2) * (q n : ℝ)) := by
  let x : ℝ := (q n : ℝ)
  let y : ℝ := (q (n + 1) : ℝ)
  have hx16 : (16 : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast hq16
  have hx_pos : 0 < x := by linarith
  have hxy : x ≤ y := by dsimp only [x, y]; exact_mod_cast hq_lt.le
  have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
  have hsqrt : Real.sqrt (epsSeq η₀ q n) = x⁻¹ * Real.exp (-(η₀ / 2) * x) := by
    have heq : epsSeq η₀ q n = (x⁻¹ * Real.exp (-(η₀ / 2) * x)) ^ 2 := by
      dsimp only [epsSeq, x]; rw [mul_pow, inv_pow, ← Real.exp_nat_mul]; congr 2; ring
    rw [heq, Real.sqrt_sq (by positivity)]
  have hprod : (timeSeq R η₀ q n) ^ 2 * (epsSeq η₀ q n) ^ 2 =
      (y ^ 6 / x ^ 4) * Real.exp (((η₀ - c1Last R) / 2) * x) := by
    dsimp only [timeSeq, epsSeq, x, y]
    rw [mul_pow, mul_pow, inv_pow, ← pow_mul, ← pow_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    push_cast
    rw [mul_mul_mul_comm, ← Real.exp_add, div_eq_mul_inv]
    congr 2; ring
  have hterm1 : 4 * R ^ 2 * x ^ 2 / ((timeSeq R η₀ q n) ^ 2 * (epsSeq η₀ q n) ^ 2) =
      4 * (x / y) ^ 6 * R ^ 2 * Real.exp (((c1Last R - η₀) / 2) * x) := by
    rw [hprod]
    have hexp_inv : (Real.exp (((η₀ - c1Last R) / 2) * x))⁻¹ =
        Real.exp (((c1Last R - η₀) / 2) * x) := by rw [← Real.exp_neg]; congr 1; ring
    rw [div_eq_mul_inv, mul_inv, hexp_inv]
    field_simp [hx_pos.ne', hy_pos.ne']
  have hterm2 : 64 * R ^ 2 * Real.exp (c1Last R * x / 2) * Real.sqrt (epsSeq η₀ q n) =
      (64 * x⁻¹) * R ^ 2 * Real.exp (((c1Last R - η₀) / 2) * x) := by
    rw [hsqrt]
    calc 64 * R ^ 2 * Real.exp (c1Last R * x / 2) * (x⁻¹ * Real.exp (-(η₀ / 2) * x))
        = (64 * x⁻¹) * R ^ 2 * (Real.exp (c1Last R * x / 2) * Real.exp (-(η₀ / 2) * x)) := by ring
      _ = (64 * x⁻¹) * R ^ 2 * Real.exp (((c1Last R - η₀) / 2) * x) := by
          rw [← Real.exp_add]; congr 2; ring
  have hfrac1 : (x / y) ^ 6 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hy_pos).mpr hxy)
  have hfrac2 : 64 * x⁻¹ ≤ 4 := by rw [← div_eq_mul_inv, div_le_iff₀ hx_pos]; linarith
  have hE_pos : 0 ≤ R ^ 2 * Real.exp (((c1Last R - η₀) / 2) * x) := by positivity
  calc 4 * R ^ 2 * x ^ 2 / ((timeSeq R η₀ q n) ^ 2 * (epsSeq η₀ q n) ^ 2) +
        64 * R ^ 2 * Real.exp (c1Last R * x / 2) * Real.sqrt (epsSeq η₀ q n)
      = (4 * (x / y) ^ 6 + 64 * x⁻¹) * (R ^ 2 * Real.exp (((c1Last R - η₀) / 2) * x)) := by
          rw [hterm1, hterm2]; ring
    _ ≤ 9 * (R ^ 2 * Real.exp (((c1Last R - η₀) / 2) * x)) :=
          mul_le_mul_of_nonneg_right (by linarith) hE_pos
    _ = 9 * R ^ 2 * Real.exp (((c1Last R - η₀) / 2) * x) := by ring

private lemma estimateII_algebra_le {R η₀ : ℝ} {q : ℕ → ℕ} {n : ℕ} {t : ℝ}
    (hR : 0 < R) (hq1 : 0 < q (n + 1)) (ht : timeSeq R η₀ q n ≤ t) :
    4 * R ^ 2 * (q (n + 1) : ℝ) ^ 2 / (t ^ 2 * (epsTildeSeq η₀ q n) ^ 2) +
      16 * R ^ 2 * (q (n + 1) : ℝ) * Real.exp (c1Last R * (q n : ℝ) / 2) *
        Real.sqrt (epsTildeSeq η₀ q n) ≤
      25 * R ^ 2 * Real.exp (((c1Last R - η₀) / 2) * (q n : ℝ)) := by
  let x : ℝ := (q n : ℝ)
  let y : ℝ := (q (n + 1) : ℝ)
  have hy_pos : 0 < y := Nat.cast_pos.mpr hq1
  have ht0_pos : 0 < timeSeq R η₀ q n := timeSeq_pos hq1
  have heps_pos : 0 < epsTildeSeq η₀ q n := epsTildeSeq_pos hq1
  have hden_le : (timeSeq R η₀ q n) ^ 2 * (epsTildeSeq η₀ q n) ^ 2 ≤
      t ^ 2 * (epsTildeSeq η₀ q n) ^ 2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht0_pos.le ht 2) (sq_nonneg _)
  have ht_mono : 4 * R ^ 2 * y ^ 2 / (t ^ 2 * (epsTildeSeq η₀ q n) ^ 2) ≤
      4 * R ^ 2 * y ^ 2 / ((timeSeq R η₀ q n) ^ 2 * (epsTildeSeq η₀ q n) ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
  have hsqrt : Real.sqrt (epsTildeSeq η₀ q n) = y⁻¹ * Real.exp (-(η₀ / 2) * x) := by
    have heq : epsTildeSeq η₀ q n = (y⁻¹ * Real.exp (-(η₀ / 2) * x)) ^ 2 := by
      dsimp only [epsTildeSeq, x, y]; rw [mul_pow, inv_pow, ← Real.exp_nat_mul]; congr 2; ring
    rw [heq, Real.sqrt_sq (by positivity)]
  have hprod : (timeSeq R η₀ q n) ^ 2 * (epsTildeSeq η₀ q n) ^ 2 =
      y ^ 2 * Real.exp (((η₀ - c1Last R) / 2) * x) := by
    dsimp only [timeSeq, epsTildeSeq, x, y]
    rw [mul_pow, mul_pow, inv_pow, ← pow_mul, ← pow_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    push_cast
    rw [mul_mul_mul_comm, ← Real.exp_add]
    congr 1
    · field_simp [hy_pos.ne']
    · congr 1; ring
  have hterm1 : 4 * R ^ 2 * y ^ 2 / ((timeSeq R η₀ q n) ^ 2 * (epsTildeSeq η₀ q n) ^ 2) =
      4 * R ^ 2 * Real.exp (((c1Last R - η₀) / 2) * x) := by
    rw [hprod]
    have hexp_inv : (Real.exp (((η₀ - c1Last R) / 2) * x))⁻¹ =
        Real.exp (((c1Last R - η₀) / 2) * x) := by rw [← Real.exp_neg]; congr 1; ring
    rw [div_eq_mul_inv, mul_inv, hexp_inv]
    field_simp [hy_pos.ne']
  have hterm2 : 16 * R ^ 2 * y * Real.exp (c1Last R * x / 2) * Real.sqrt (epsTildeSeq η₀ q n) =
      16 * R ^ 2 * Real.exp (((c1Last R - η₀) / 2) * x) := by
    rw [hsqrt]
    calc 16 * R ^ 2 * y * Real.exp (c1Last R * x / 2) * (y⁻¹ * Real.exp (-(η₀ / 2) * x))
        = 16 * R ^ 2 * (y * y⁻¹) * (Real.exp (c1Last R * x / 2) * Real.exp (-(η₀ / 2) * x)) := by
            ring
      _ = 16 * R ^ 2 * Real.exp (((c1Last R - η₀) / 2) * x) := by
          rw [mul_inv_cancel₀ hy_pos.ne', mul_one, ← Real.exp_add]; congr 2; ring
  have hE_pos : 0 ≤ R ^ 2 * Real.exp (((c1Last R - η₀) / 2) * x) := by positivity
  calc 4 * R ^ 2 * y ^ 2 / (t ^ 2 * (epsTildeSeq η₀ q n) ^ 2) +
        16 * R ^ 2 * y * Real.exp (c1Last R * x / 2) * Real.sqrt (epsTildeSeq η₀ q n)
      ≤ 4 * R ^ 2 * y ^ 2 / ((timeSeq R η₀ q n) ^ 2 * (epsTildeSeq η₀ q n) ^ 2) +
          16 * R ^ 2 * y * Real.exp (c1Last R * x / 2) * Real.sqrt (epsTildeSeq η₀ q n) :=
        add_le_add ht_mono le_rfl
    _ = 20 * (R ^ 2 * Real.exp (((c1Last R - η₀) / 2) * x)) := by rw [hterm1, hterm2]; ring
    _ ≤ 25 * R ^ 2 * Real.exp (((c1Last R - η₀) / 2) * x) := by linarith

/-- Eq. (84) (line 760): for any `n` with `16 ≤ q n` and every
$\phi \in \ell^1(\mathbb{Z})$,
$\|(Q_{q_n} - Q_{q_{n+1}})\phi\|_{\ell^2} \le
(8 R e^{(c_1(R) - \eta_0) q_n / 4} + 2(R + 1) e^{(5\eta_0 - c_1(R) - 4\eta) q_n / 4})
\|\phi\|_{\ell^1}$. -/
theorem norm_groupVelocityOp_sub_succ_le {R η η₀ : ℝ} {q : ℕ → ℕ}
    {aPer bPer : ℕ → LInftyReal}
    (hR_per : ∀ n : ℕ, isPeriodicRBounded (q n) R (aPer n) (bPer n))
    (hq_step : ∀ n : ℕ, q n ∣ q (n + 1) ∧ q n ≠ q (n + 1))
    (hη₀_lo : c1Last R < η₀) (hη₀_hi : η₀ < η)
    (hdiff : ∀ n : ℕ, ‖JacobiOperator.jacobiOperator (aPer (n + 1)) (bPer (n + 1)) -
      JacobiOperator.jacobiOperator (aPer n) (bPer n)‖ ≤ gammaSeq η q n)
    {n : ℕ} (hq16 : 16 ≤ q n) (ϕ : L2Z) (hϕ1 : Memℓp (ϕ : ℤ → ℂ) 1) :
    ‖(groupVelocityOp (hR_per n).2.1 (aPer n) (bPer n) (pos_of_isRBounded (hR_per n).1) -
        groupVelocityOp (hR_per (n + 1)).2.1 (aPer (n + 1)) (bPer (n + 1))
          (pos_of_isRBounded (hR_per (n + 1)).1)) ϕ‖ ≤
      (8 * R * Real.exp ((c1Last R - η₀) / 4 * (q n : ℝ)) +
        2 * (R + 1) * Real.exp ((5 * η₀ - c1Last R - 4 * η) / 4 * (q n : ℝ))) *
        ‖(⟨(ϕ : ℤ → ℂ), hϕ1⟩ : L1Z)‖ := by
  let Qn := groupVelocityOp (hR_per n).2.1 (aPer n) (bPer n) (pos_of_isRBounded (hR_per n).1)
  let Qn1 := groupVelocityOp (hR_per (n + 1)).2.1 (aPer (n + 1)) (bPer (n + 1))
    (pos_of_isRBounded (hR_per (n + 1)).1)
  let t := timeSeq R η₀ q n
  let ε := epsSeq η₀ q n
  let εT := epsTildeSeq η₀ q n
  let ϕ₁ : L1Z := ⟨(ϕ : ℤ → ℂ), hϕ1⟩
  have hR_pos : 0 < R := (hR_per n).1.1
  have hqn : 0 < q n := (hR_per n).2.1
  have hqn1 : 0 < q (n + 1) := (hR_per (n + 1)).2.1
  have hq_lt := period_lt_succ (fun k ↦ (hR_per k).2.1) hq_step n
  have ht_pos : 0 < t := timeSeq_pos hqn1
  have ht_ge1 : 1 ≤ t := one_le_timeSeq hqn1 (c1Last_pos R) hη₀_lo
  have hε_pos : 0 < ε := epsSeq_pos hqn
  have hγε : gammaSeq η q n < εT := gammaSeq_lt_epsTildeSeq hη₀_hi hqn hq_lt
  let Mn := (t⁻¹ : ℝ) • heisenbergMomentumIntegral (aPer n) (bPer n) t
  let Mn1 := (t⁻¹ : ℝ) • heisenbergMomentumIntegral (aPer (n + 1)) (bPer (n + 1)) t
  have hI_sq : ‖(Qn - Mn) ϕ‖ ^ 2 ≤
      (3 * R * Real.exp ((c1Last R - η₀) / 4 * (q n : ℝ)) * ‖ϕ₁‖) ^ 2 := by
    have h1 := norm_groupVelocityOp_sub_avg_sq_le_estimateI (hR_per n) ht_pos.ne' hε_pos ϕ hϕ1
    have h2 := estimateI_algebra_le (η₀ := η₀) hR_pos hq16 hq_lt
    have h3 : ‖ϕ₁‖ ^ 2 * (9 * R ^ 2 * Real.exp (((c1Last R - η₀) / 2) * (q n : ℝ))) =
        (3 * R * Real.exp ((c1Last R - η₀) / 4 * (q n : ℝ)) * ‖ϕ₁‖) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, ← Real.exp_nat_mul]
      have hexp : ((2 : ℕ) : ℝ) * ((c1Last R - η₀) / 4 * (q n : ℝ)) =
          ((c1Last R - η₀) / 2) * (q n : ℝ) := by push_cast; ring
      rw [hexp]; ring
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq h3)
  have hI : ‖(Qn - Mn) ϕ‖ ≤ 3 * R * Real.exp ((c1Last R - η₀) / 4 * (q n : ℝ)) * ‖ϕ₁‖ :=
    le_of_sq_le_sq hI_sq (by positivity)
  have hII_sq : ‖(Qn1 - Mn1) ϕ‖ ^ 2 ≤
      (5 * R * Real.exp ((c1Last R - η₀) / 4 * (q n : ℝ)) * ‖ϕ₁‖) ^ 2 := by
    have h1 := norm_groupVelocityOp_sub_avg_sq_le_estimateII (hR_per n) (hR_per (n + 1))
      (hq_step n).1 (hq_step n).2 (hdiff n) (gammaSeq_pos η q n hqn1).le hγε ht_pos.ne' ϕ hϕ1
    have h2 := estimateII_algebra_le (η₀ := η₀) hR_pos hqn1 (le_rfl : t ≤ t)
    have h3 : ‖ϕ₁‖ ^ 2 * (25 * R ^ 2 * Real.exp (((c1Last R - η₀) / 2) * (q n : ℝ))) =
        (5 * R * Real.exp ((c1Last R - η₀) / 4 * (q n : ℝ)) * ‖ϕ₁‖) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, ← Real.exp_nat_mul]
      have hexp : ((2 : ℕ) : ℝ) * ((c1Last R - η₀) / 4 * (q n : ℝ)) =
          ((c1Last R - η₀) / 2) * (q n : ℝ) := by push_cast; ring
      rw [hexp]; ring
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq h3)
  have hII : ‖(Qn1 - Mn1) ϕ‖ ≤ 5 * R * Real.exp ((c1Last R - η₀) / 4 * (q n : ℝ)) * ‖ϕ₁‖ :=
    le_of_sq_le_sq hII_sq (by positivity)
  have hmid : ‖(Mn - Mn1) ϕ‖ ≤
      2 * (R + 1) * Real.exp ((5 * η₀ - c1Last R - 4 * η) / 4 * (q n : ℝ)) * ‖ϕ₁‖ := by
    have havg := norm_heisenbergMomentumIntegral_sub_le (hR_per n).1 (hR_per (n + 1)).1 ht_ge1
    have hJ : ‖JacobiOperator.jacobiOperator (aPer n) (bPer n) -
        JacobiOperator.jacobiOperator (aPer (n + 1)) (bPer (n + 1))‖ ≤ gammaSeq η q n := by
      rw [norm_sub_rev]; exact hdiff n
    have hMn_eq : Mn - Mn1 = (t⁻¹ : ℝ) •
        (heisenbergMomentumIntegral (aPer n) (bPer n) t -
          heisenbergMomentumIntegral (aPer (n + 1)) (bPer (n + 1)) t) := by
      dsimp only [Mn, Mn1]; rw [smul_sub]
    have hq1_pos : (0 : ℝ) < (q (n + 1) : ℝ) := Nat.cast_pos.mpr hqn1
    have hmul_t : t * gammaSeq η q n =
        Real.exp ((5 * η₀ - c1Last R - 4 * η) / 4 * (q n : ℝ)) := by
      dsimp only [t, timeSeq]
      rw [gammaSeq_def]
      calc (q (n + 1) : ℝ) ^ 3 * Real.exp (((5 * η₀ - c1Last R) / 4) * (q n : ℝ)) *
            (Real.exp (-η * (q n : ℝ)) / (q (n + 1) : ℝ) ^ 3)
          = ((q (n + 1) : ℝ) ^ 3 / (q (n + 1) : ℝ) ^ 3) *
              (Real.exp (((5 * η₀ - c1Last R) / 4) * (q n : ℝ)) * Real.exp (-η * (q n : ℝ))) := by
            ring
        _ = Real.exp ((5 * η₀ - c1Last R - 4 * η) / 4 * (q n : ℝ)) := by
            rw [div_self (pow_ne_zero 3 hq1_pos.ne'), one_mul, ← Real.exp_add]; congr 1; ring
    have hprod_le : 2 * (R + 1) * t * ‖JacobiOperator.jacobiOperator (aPer n) (bPer n) -
        JacobiOperator.jacobiOperator (aPer (n + 1)) (bPer (n + 1))‖ ≤
        2 * (R + 1) * Real.exp ((5 * η₀ - c1Last R - 4 * η) / 4 * (q n : ℝ)) := by
      rw [← hmul_t, ← mul_assoc (2 * (R + 1)) t]
      exact mul_le_mul_of_nonneg_left hJ (by positivity)
    calc ‖(Mn - Mn1) ϕ‖ ≤ ‖Mn - Mn1‖ * ‖ϕ‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖Mn - Mn1‖ * ‖ϕ₁‖ := mul_le_mul_of_nonneg_left (norm_l2_le_norm_l1' ϕ hϕ1) (norm_nonneg _)
      _ ≤ (2 * (R + 1) * t * ‖JacobiOperator.jacobiOperator (aPer n) (bPer n) -
            JacobiOperator.jacobiOperator (aPer (n + 1)) (bPer (n + 1))‖) * ‖ϕ₁‖ :=
          mul_le_mul_of_nonneg_right (by rw [hMn_eq]; exact havg) (norm_nonneg _)
      _ ≤ 2 * (R + 1) * Real.exp ((5 * η₀ - c1Last R - 4 * η) / 4 * (q n : ℝ)) * ‖ϕ₁‖ :=
          mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)
  have hsplit : (Qn - Qn1) ϕ = (Qn - Mn) ϕ + (Mn - Mn1) ϕ - (Qn1 - Mn1) ϕ := by
    simp only [sub_apply]; abel
  have htri : ‖(Qn - Qn1) ϕ‖ ≤ ‖(Qn - Mn) ϕ‖ + ‖(Mn - Mn1) ϕ‖ + ‖(Qn1 - Mn1) ϕ‖ := by
    rw [hsplit]
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

/-- Strong summability (Eq. (70), line 706):
$\sum_{n=0}^\infty \|(Q_{q_n} - Q_{q_{n+1}})\phi\|_{\ell^2} < \infty$ for every
$\phi \in \ell^1(\mathbb{Z})$. -/
theorem summable_norm_groupVelocityOp_sub_succ {R η : ℝ} {q : ℕ → ℕ}
    {aPer bPer : ℕ → LInftyReal}
    (hR_per : ∀ n : ℕ, isPeriodicRBounded (q n) R (aPer n) (bPer n))
    (hq_step : ∀ n : ℕ, q n ∣ q (n + 1) ∧ q n ≠ q (n + 1))
    (hη : 7 * c1Last R < η)
    (hdiff : ∀ n : ℕ, ‖JacobiOperator.jacobiOperator (aPer (n + 1)) (bPer (n + 1)) -
      JacobiOperator.jacobiOperator (aPer n) (bPer n)‖ ≤ gammaSeq η q n)
    (ϕ : L2Z) (hϕ1 : Memℓp (ϕ : ℤ → ℂ) 1) :
    Summable (fun n : ℕ ↦
      ‖(groupVelocityOp (hR_per n).2.1 (aPer n) (bPer n) (pos_of_isRBounded (hR_per n).1) -
          groupVelocityOp (hR_per (n + 1)).2.1 (aPer (n + 1)) (bPer (n + 1))
            (pos_of_isRBounded (hR_per (n + 1)).1)) ϕ‖) := by
  let η₀ := eta0Choice R η
  obtain ⟨h5, hmid, hhi, h1⟩ := eta0Choice_bounds hη
  let α : ℝ := min ((η₀ - c1Last R) / 4) ((4 * η + c1Last R - 5 * η₀) / 4)
  have hα_pos : 0 < α :=
    lt_min (by dsimp only [η₀]; linarith [c1Last_pos R, h5])
      (by dsimp only [η₀]; linarith [c1Last_pos R, hmid])
  have hgeom : Summable (fun k : ℕ ↦ (10 * R + 2) * ‖(⟨(ϕ : ℤ → ℂ), hϕ1⟩ : L1Z)‖ *
      (Real.exp (-α)) ^ k) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _
  rw [← summable_nat_add_iff 4]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hgeom
  have hq16 : 16 ≤ q (k + 4) := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ q (k + 4) := two_pow_le_period (fun m ↦ (hR_per m).2.1) hq_step (k + 4)
  have h512 := norm_groupVelocityOp_sub_succ_le hR_per hq_step h1 hhi hdiff hq16 ϕ hϕ1
  have hk_le_q : (k : ℝ) ≤ (q (k + 4) : ℝ) := by
    have h0 := period_add_le (fun m ↦ (hR_per m).2.1) hq_step 4 k
    rw [Nat.add_comm 4 k] at h0
    exact_mod_cast (by omega : k ≤ q (k + 4))
  have hq_nn : (0 : ℝ) ≤ (q (k + 4) : ℝ) := Nat.cast_nonneg _
  have hexp_le : Real.exp (-α * (q (k + 4) : ℝ)) ≤ (Real.exp (-α)) ^ k := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hα₁ : α ≤ (η₀ - c1Last R) / 4 := min_le_left _ _
  have hα₂ : α ≤ (4 * η + c1Last R - 5 * η₀) / 4 := min_le_right _ _
  have hexp1 : Real.exp ((c1Last R - η₀) / 4 * (q (k + 4) : ℝ)) ≤
      Real.exp (-α * (q (k + 4) : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hexp2 : Real.exp ((5 * η₀ - c1Last R - 4 * η) / 4 * (q (k + 4) : ℝ)) ≤
      Real.exp (-α * (q (k + 4) : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hR_nn : 0 ≤ R := (hR_per 0).1.1.le
  have hϕ_nn : 0 ≤ ‖(⟨(ϕ : ℤ → ℂ), hϕ1⟩ : L1Z)‖ := norm_nonneg _
  have hsum_bd :
      (8 * R * Real.exp ((c1Last R - η₀) / 4 * (q (k + 4) : ℝ)) +
        2 * (R + 1) * Real.exp ((5 * η₀ - c1Last R - 4 * η) / 4 * (q (k + 4) : ℝ))) *
        ‖(⟨(ϕ : ℤ → ℂ), hϕ1⟩ : L1Z)‖ ≤
      (10 * R + 2) * ‖(⟨(ϕ : ℤ → ℂ), hϕ1⟩ : L1Z)‖ * (Real.exp (-α)) ^ k := by
    have h1' : 8 * R * Real.exp ((c1Last R - η₀) / 4 * (q (k + 4) : ℝ)) ≤
        8 * R * Real.exp (-α * (q (k + 4) : ℝ)) :=
      mul_le_mul_of_nonneg_left hexp1 (by positivity)
    have h2' : 2 * (R + 1) * Real.exp ((5 * η₀ - c1Last R - 4 * η) / 4 * (q (k + 4) : ℝ)) ≤
        2 * (R + 1) * Real.exp (-α * (q (k + 4) : ℝ)) :=
      mul_le_mul_of_nonneg_left hexp2 (by positivity)
    calc (8 * R * Real.exp ((c1Last R - η₀) / 4 * (q (k + 4) : ℝ)) +
            2 * (R + 1) * Real.exp ((5 * η₀ - c1Last R - 4 * η) / 4 * (q (k + 4) : ℝ))) *
            ‖(⟨(ϕ : ℤ → ℂ), hϕ1⟩ : L1Z)‖
        ≤ (8 * R * Real.exp (-α * (q (k + 4) : ℝ)) +
            2 * (R + 1) * Real.exp (-α * (q (k + 4) : ℝ))) *
            ‖(⟨(ϕ : ℤ → ℂ), hϕ1⟩ : L1Z)‖ :=
          mul_le_mul_of_nonneg_right (add_le_add h1' h2') hϕ_nn
      _ = (10 * R + 2) * ‖(⟨(ϕ : ℤ → ℂ), hϕ1⟩ : L1Z)‖ * Real.exp (-α * (q (k + 4) : ℝ)) := by ring
      _ ≤ (10 * R + 2) * ‖(⟨(ϕ : ℤ → ℂ), hϕ1⟩ : L1Z)‖ * (Real.exp (-α)) ^ k :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
  exact h512.trans hsum_bd

private lemma exists_strongLimit_of_uniform_bound_and_l1 {T : ℕ → L2Z →L[ℂ] L2Z}
    {C : ℝ} (hC : 0 ≤ C) (hnorm : ∀ n : ℕ, ‖T n‖ ≤ C)
    (hsum : ∀ (ϕ : L2Z), Memℓp (ϕ : ℤ → ℂ) 1 → Summable fun n : ℕ ↦ ‖T n ϕ - T (n + 1) ϕ‖)
    (ψ : L2Z) :
    ∃ y : L2Z, Tendsto (fun n : ℕ ↦ T n ψ) atTop (𝓝 y) := by
  have hcauchy_l1 : ∀ (ϕ : L2Z), Memℓp (ϕ : ℤ → ℂ) 1 → CauchySeq fun n : ℕ ↦ T n ϕ := by
    intro ϕ hϕ1
    refine cauchySeq_of_summable_dist ?_
    simpa only [dist_eq_norm] using hsum ϕ hϕ1
  have hcauchy_ψ : CauchySeq fun n : ℕ ↦ T n ψ := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let δ : ℝ := ε / (4 * (C + 1))
    have hδ_pos : 0 < δ := by positivity
    have hmem : ∀ᶠ s : Finset ℤ in atTop, dist (∑ m ∈ s, lp.single 2 m (ψ m)) ψ < δ :=
      (lp.hasSum_single ENNReal.ofNat_ne_top ψ).eventually (Metric.ball_mem_nhds ψ hδ_pos)
    obtain ⟨s, hs⟩ := hmem.exists
    let ϕ : L2Z := ∑ m ∈ s, lp.single 2 m (ψ m)
    have hϕ_diff : ‖ψ - ϕ‖ < δ := by rwa [norm_sub_rev, ← dist_eq_norm]
    have hϕ1 : Memℓp (ϕ : ℤ → ℂ) 1 := by
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
      refine summable_of_ne_finset_zero (s := s) fun m hm ↦ ?_
      have hcoord : ϕ m = 0 := by
        simp only [ϕ, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_single, Pi.single_apply]
        exact Finset.sum_eq_zero fun k hk ↦ ite_eq_right_iff.mpr fun hkm ↦
          absurd (by subst hkm; exact hk) hm
      simp [hcoord]
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hcauchy_l1 ϕ hϕ1) (ε / 2) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hT_bd : ∀ k : ℕ, ‖T k (ψ - ϕ)‖ ≤ ε / 4 := fun k ↦ by
      calc ‖T k (ψ - ϕ)‖ ≤ ‖T k‖ * ‖ψ - ϕ‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ C * δ := mul_le_mul (hnorm k) hϕ_diff.le (norm_nonneg _) hC
        _ ≤ (C + 1) * (ε / (4 * (C + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le
        _ = ε / 4 := by field_simp [(show (0 : ℝ) < C + 1 by linarith).ne']
    have hmid : ‖T m ϕ - T n ϕ‖ < ε / 2 := by simpa only [dist_eq_norm] using hN m hm n hn
    have hdecomp : T m ψ - T n ψ = T m (ψ - ϕ) + (T m ϕ - T n ϕ) - T n (ψ - ϕ) := by
      simp only [map_sub]; abel
    rw [dist_eq_norm, hdecomp]
    have htri : ‖T m (ψ - ϕ) + (T m ϕ - T n ϕ) - T n (ψ - ϕ)‖ ≤
        ‖T m (ψ - ϕ)‖ + ‖T m ϕ - T n ϕ‖ + ‖T n (ψ - ϕ)‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith [hT_bd m, hT_bd n]
  exact cauchySeq_tendsto_of_complete hcauchy_ψ

private def strongLimitCLM (T : ℕ → L2Z →L[ℂ] L2Z) {C : ℝ} (hC : 0 ≤ C)
    (hnorm : ∀ n : ℕ, ‖T n‖ ≤ C)
    (hsum : ∀ (ϕ : L2Z), Memℓp (ϕ : ℤ → ℂ) 1 → Summable fun n : ℕ ↦ ‖T n ϕ - T (n + 1) ϕ‖) :
    L2Z →L[ℂ] L2Z :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦
        Classical.choose (exists_strongLimit_of_uniform_bound_and_l1 hC hnorm hsum ψ)
      map_add' := fun x y ↦ by
        have hx :=
          Classical.choose_spec (exists_strongLimit_of_uniform_bound_and_l1 hC hnorm hsum x)
        have hy :=
          Classical.choose_spec (exists_strongLimit_of_uniform_bound_and_l1 hC hnorm hsum y)
        have hxy :=
          Classical.choose_spec (exists_strongLimit_of_uniform_bound_and_l1 hC hnorm hsum (x + y))
        exact tendsto_nhds_unique hxy (by simpa only [map_add] using hx.add hy)
      map_smul' := fun c x ↦ by
        have hx :=
          Classical.choose_spec (exists_strongLimit_of_uniform_bound_and_l1 hC hnorm hsum x)
        have hcx :=
          Classical.choose_spec (exists_strongLimit_of_uniform_bound_and_l1 hC hnorm hsum (c • x))
        exact tendsto_nhds_unique hcx
          (by simpa only [map_smul, RingHom.id_apply] using hx.const_smul c) }
    C
    (fun x ↦ by
      have hx :=
        Classical.choose_spec (exists_strongLimit_of_uniform_bound_and_l1 hC hnorm hsum x)
      refine le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hx) ?_
      exact Filter.Eventually.of_forall fun n ↦
        (ContinuousLinearMap.le_opNorm (T n) x).trans
          (mul_le_mul_of_nonneg_right (hnorm n) (norm_nonneg x)))

private lemma tendsto_strongLimitCLM (T : ℕ → L2Z →L[ℂ] L2Z) {C : ℝ} (hC : 0 ≤ C)
    (hnorm : ∀ n : ℕ, ‖T n‖ ≤ C)
    (hsum : ∀ (ϕ : L2Z), Memℓp (ϕ : ℤ → ℂ) 1 → Summable fun n : ℕ ↦ ‖T n ϕ - T (n + 1) ϕ‖)
    (ψ : L2Z) :
    Tendsto (fun n : ℕ ↦ T n ψ) atTop (𝓝 (strongLimitCLM T hC hnorm hsum ψ)) :=
  Classical.choose_spec (exists_strongLimit_of_uniform_bound_and_l1 hC hnorm hsum ψ)

private lemma norm_strongLimitCLM_le (T : ℕ → L2Z →L[ℂ] L2Z) {C : ℝ} (hC : 0 ≤ C)
    (hnorm : ∀ n : ℕ, ‖T n‖ ≤ C)
    (hsum : ∀ (ϕ : L2Z), Memℓp (ϕ : ℤ → ℂ) 1 → Summable fun n : ℕ ↦ ‖T n ϕ - T (n + 1) ϕ‖) :
    ‖strongLimitCLM T hC hnorm hsum‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

private lemma isSelfAdjoint_strongLimitCLM (T : ℕ → L2Z →L[ℂ] L2Z) {C : ℝ} (hC : 0 ≤ C)
    (hnorm : ∀ n : ℕ, ‖T n‖ ≤ C)
    (hsum : ∀ (ϕ : L2Z), Memℓp (ϕ : ℤ → ℂ) 1 → Summable fun n : ℕ ↦ ‖T n ϕ - T (n + 1) ϕ‖)
    (hsa : ∀ n : ℕ, IsSelfAdjoint (T n)) :
    IsSelfAdjoint (strongLimitCLM T hC hnorm hsum) := by
  let Q := strongLimitCLM T hC hnorm hsum
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  have hx := tendsto_strongLimitCLM T hC hnorm hsum x
  have hy := tendsto_strongLimitCLM T hC hnorm hsum y
  have h1 : Tendsto (fun n ↦ ⟪T n x, y⟫_ℂ) atTop (𝓝 ⟪Q x, y⟫_ℂ) :=
    Filter.Tendsto.inner hx tendsto_const_nhds
  have h2 : Tendsto (fun n ↦ ⟪x, T n y⟫_ℂ) atTop (𝓝 ⟪x, Q y⟫_ℂ) :=
    Filter.Tendsto.inner tendsto_const_nhds hy
  have heq : (fun n ↦ ⟪T n x, y⟫_ℂ) = (fun n ↦ ⟪x, T n y⟫_ℂ) := by
    ext n
    have hadj : ContinuousLinearMap.adjoint (T n) = T n :=
      ContinuousLinearMap.isSelfAdjoint_iff'.mp (hsa n)
    rw [← ContinuousLinearMap.adjoint_inner_right, hadj]
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-- The limiting ballistic group-velocity operator $Q_{\mathfrak{J}} = \text{s-}\lim_{n\to\infty}
Q_{q_n}$ on $\ell^2(\mathbb{Z}; \mathbb{C})$ (`Section 5.1`, line 763). -/
@[nolint defsWithUnderscore]
def limitingGroupVelocityOp {R η : ℝ} {q : ℕ → ℕ} {aPer bPer : ℕ → LInftyReal}
    (hR_per : ∀ n : ℕ, isPeriodicRBounded (q n) R (aPer n) (bPer n))
    (hq_step : ∀ n : ℕ, q n ∣ q (n + 1) ∧ q n ≠ q (n + 1))
    (hη : 7 * c1Last R < η)
    (hdiff : ∀ n : ℕ, ‖JacobiOperator.jacobiOperator (aPer (n + 1)) (bPer (n + 1)) -
      JacobiOperator.jacobiOperator (aPer n) (bPer n)‖ ≤ gammaSeq η q n) :
    L2Z →L[ℂ] L2Z :=
  strongLimitCLM
    (fun n ↦ groupVelocityOp (hR_per n).2.1 (aPer n) (bPer n) (pos_of_isRBounded (hR_per n).1))
    (mul_nonneg zero_le_two (hR_per 0).1.1.le)
    (fun n ↦ norm_groupVelocityOp_le_two_mul_R (hR_per n))
    (fun ϕ hϕ1 ↦ summable_norm_groupVelocityOp_sub_succ hR_per hq_step hη hdiff ϕ hϕ1)

/-- Strong convergence $Q_{q_n}\psi \to Q_{\mathfrak{J}}\psi$ in $\ell^2(\mathbb{Z})$ for every
$\psi \in \ell^2(\mathbb{Z})$ (`Section 5.1`, line 763). -/
theorem tendsto_limitingGroupVelocityOp {R η : ℝ} {q : ℕ → ℕ} {aPer bPer : ℕ → LInftyReal}
    (hR_per : ∀ n : ℕ, isPeriodicRBounded (q n) R (aPer n) (bPer n))
    (hq_step : ∀ n : ℕ, q n ∣ q (n + 1) ∧ q n ≠ q (n + 1))
    (hη : 7 * c1Last R < η)
    (hdiff : ∀ n : ℕ, ‖JacobiOperator.jacobiOperator (aPer (n + 1)) (bPer (n + 1)) -
      JacobiOperator.jacobiOperator (aPer n) (bPer n)‖ ≤ gammaSeq η q n)
    (ψ : L2Z) :
    Tendsto
      (fun n : ℕ ↦ groupVelocityOp (hR_per n).2.1 (aPer n) (bPer n)
        (pos_of_isRBounded (hR_per n).1) ψ)
      atTop (𝓝 (limitingGroupVelocityOp hR_per hq_step hη hdiff ψ)) :=
  tendsto_strongLimitCLM _ _ _ _ ψ

/-- Uniform operator-norm bound $\|Q_{\mathfrak{J}}\| \le 2R$. -/
theorem norm_limitingGroupVelocityOp_le {R η : ℝ} {q : ℕ → ℕ} {aPer bPer : ℕ → LInftyReal}
    (hR_per : ∀ n : ℕ, isPeriodicRBounded (q n) R (aPer n) (bPer n))
    (hq_step : ∀ n : ℕ, q n ∣ q (n + 1) ∧ q n ≠ q (n + 1))
    (hη : 7 * c1Last R < η)
    (hdiff : ∀ n : ℕ, ‖JacobiOperator.jacobiOperator (aPer (n + 1)) (bPer (n + 1)) -
      JacobiOperator.jacobiOperator (aPer n) (bPer n)‖ ≤ gammaSeq η q n) :
    ‖limitingGroupVelocityOp hR_per hq_step hη hdiff‖ ≤ 2 * R :=
  norm_strongLimitCLM_le _ _ _ _

/-- Self-adjointness of $Q_{\mathfrak{J}}$ on $\ell^2(\mathbb{Z}; \mathbb{C})$
(`Section 5.1`, line 763). -/
theorem isSelfAdjoint_limitingGroupVelocityOp {R η : ℝ} {q : ℕ → ℕ}
    {aPer bPer : ℕ → LInftyReal}
    (hR_per : ∀ n : ℕ, isPeriodicRBounded (q n) R (aPer n) (bPer n))
    (hq_step : ∀ n : ℕ, q n ∣ q (n + 1) ∧ q n ≠ q (n + 1))
    (hη : 7 * c1Last R < η)
    (hdiff : ∀ n : ℕ, ‖JacobiOperator.jacobiOperator (aPer (n + 1)) (bPer (n + 1)) -
      JacobiOperator.jacobiOperator (aPer n) (bPer n)‖ ≤ gammaSeq η q n) :
    IsSelfAdjoint (limitingGroupVelocityOp hR_per hq_step hη hdiff) :=
  isSelfAdjoint_strongLimitCLM _ _ _ _
    (fun n ↦ isSelfAdjoint_groupVelocityOp (hR_per n).2.1 (aPer n) (bPer n)
      (pos_of_isRBounded (hR_per n).1))

/-! ### Section 5.2: $Q_{\mathfrak{J}} = \lim_{t \to \infty} t^{-1} X_{\mathfrak{J}}(t)$ -/

private lemma strictMono_timeSeq {R η₀ : ℝ} {q : ℕ → ℕ}
    (hq_pos : ∀ n : ℕ, 0 < q n) (hq_step : ∀ n : ℕ, q n ∣ q (n + 1) ∧ q n ≠ q (n + 1))
    (hc1 : 0 < c1Last R) (hη₀ : c1Last R < η₀) :
    StrictMono (timeSeq R η₀ q) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have hq_lt1 := period_lt_succ hq_pos hq_step n
  have hq_lt2 := period_lt_succ hq_pos hq_step (n + 1)
  have hq1_pos : (0 : ℝ) < (q (n + 1) : ℝ) := Nat.cast_pos.mpr (hq_pos (n + 1))
  have hpow : (q (n + 1) : ℝ) ^ 3 < (q (n + 2) : ℝ) ^ 3 :=
    pow_lt_pow_left₀ (Nat.cast_lt.mpr hq_lt2) hq1_pos.le (by norm_num)
  have hexp : Real.exp (((5 * η₀ - c1Last R) / 4) * (q n : ℝ)) <
      Real.exp (((5 * η₀ - c1Last R) / 4) * (q (n + 1) : ℝ)) := by
    apply Real.exp_lt_exp.mpr
    have hlt : (q n : ℝ) < (q (n + 1) : ℝ) := Nat.cast_lt.mpr hq_lt1
    have hcoeff : 0 < (5 * η₀ - c1Last R) / 4 := by linarith
    nlinarith
  dsimp only [timeSeq]
  exact (mul_lt_mul_of_pos_right hpow (Real.exp_pos _)).trans
    (mul_lt_mul_of_pos_left hexp (pow_pos (Nat.cast_pos.mpr (hq_pos (n + 2))) 3))

private lemma tendsto_timeSeq_atTop {R η₀ : ℝ} {q : ℕ → ℕ}
    (hq_pos : ∀ n : ℕ, 0 < q n) (hq_step : ∀ n : ℕ, q n ∣ q (n + 1) ∧ q n ≠ q (n + 1))
    (hc1 : 0 < c1Last R) (hη₀ : c1Last R < η₀) :
    Tendsto (timeSeq R η₀ q) atTop atTop := by
  refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop
  have h0 := period_add_le hq_pos hq_step 0 (n + 1)
  rw [zero_add] at h0
  have hq1_ge : (1 : ℝ) ≤ (q (n + 1) : ℝ) := by exact_mod_cast (hq_pos (n + 1))
  have hpow : (q (n + 1) : ℝ) ≤ (q (n + 1) : ℝ) ^ 3 := le_self_pow₀ hq1_ge (by norm_num)
  have hexp : (1 : ℝ) ≤ Real.exp (((5 * η₀ - c1Last R) / 4) * (q n : ℝ)) :=
    Real.one_le_exp (mul_nonneg (by linarith) (Nat.cast_nonneg _))
  dsimp only [timeSeq]
  calc (n : ℝ) ≤ (q (n + 1) : ℝ) := by exact_mod_cast (by omega : n ≤ q (n + 1))
    _ ≤ (q (n + 1) : ℝ) ^ 3 := hpow
    _ ≤ (q (n + 1) : ℝ) ^ 3 * Real.exp (((5 * η₀ - c1Last R) / 4) * (q n : ℝ)) :=
        le_mul_of_one_le_right (by positivity) hexp

private lemma heisenberg_step_terms_le {R η η₀ : ℝ} {a b : LInftyReal}
    {q : ℕ → ℕ} {aPer bPer : ℕ → LInftyReal}
    (hR : isRBounded R a b)
    (hR_per : ∀ k : ℕ, isPeriodicRBounded (q k) R (aPer k) (bPer k))
    (hq_step : ∀ k : ℕ, q k ∣ q (k + 1) ∧ q k ≠ q (k + 1))
    (hη₀_lo : c1Last R < η₀) (hη₀_hi : η₀ < η)
    (happrox : ∀ k : ℕ, ‖JacobiOperator.jacobiOperator a b -
      JacobiOperator.jacobiOperator (aPer k) (bPer k)‖ ≤
        (1 / 2 : ℝ) * Real.exp (-η * (q k : ℝ)) / (q (k + 1) : ℝ) ^ 3)
    (hdiff : ∀ k : ℕ, ‖JacobiOperator.jacobiOperator (aPer (k + 1)) (bPer (k + 1)) -
      JacobiOperator.jacobiOperator (aPer k) (bPer k)‖ ≤ gammaSeq η q k)
    {ϕ : L2Z} (hϕ : inPositionDomain ϕ) {n : ℕ} (hn_pos : 0 < n) {t : ℝ}
    (ht_lo : timeSeq R η₀ q (n - 1) ≤ t) (ht_hi : t ≤ timeSeq R η₀ q n) :
    ‖(t⁻¹ : ℝ) • (heisenbergPosition a b t ϕ hϕ -
        heisenbergPosition (aPer n) (bPer n) t ϕ hϕ)‖ ≤
      2 * (R + 1) * Real.exp (((5 * η₀ - c1Last R - 4 * η) / 4) * (q n : ℝ)) *
        ‖toL1OfPositionDomain ϕ hϕ‖ ∧
    ‖(t⁻¹ : ℝ) • heisenbergPosition (aPer n) (bPer n) t ϕ hϕ -
        groupVelocityOp (hR_per n).2.1 (aPer n) (bPer n)
          (pos_of_isRBounded (hR_per n).1) ϕ‖ ≤
      (timeSeq R η₀ q (n - 1))⁻¹ * ‖positionOp ϕ hϕ‖ +
        5 * R * Real.exp (((c1Last R - η₀) / 4) * (q (n - 1) : ℝ)) *
          ‖toL1OfPositionDomain ϕ hϕ‖ := by
  let m : ℕ := n - 1
  have hm_succ : m + 1 = n := Nat.sub_add_cancel hn_pos
  have hR_pos : 0 < R := hR.1
  have ht_ge1 : 1 ≤ t := (one_le_timeSeq (hR_per (m + 1)).2.1 (c1Last_pos R) hη₀_lo).trans ht_lo
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge1
  refine ⟨?_, ?_⟩
  · have hpert := norm_heisenbergPosition_sub_le hR (hR_per n).1 ht_ge1 hϕ
    have hq1_pos : (0 : ℝ) < (q (n + 1) : ℝ) := Nat.cast_pos.mpr (hR_per (n + 1)).2.1
    have hJ : ‖JacobiOperator.jacobiOperator a b -
        JacobiOperator.jacobiOperator (aPer n) (bPer n)‖ ≤
        Real.exp (-η * (q n : ℝ)) / (q (n + 1) : ℝ) ^ 3 :=
      (happrox n).trans (by
        have hnn : 0 ≤ Real.exp (-η * (q n : ℝ)) / (q (n + 1) : ℝ) ^ 3 := by positivity
        linarith [show (1 / 2 : ℝ) * Real.exp (-η * (q n : ℝ)) / (q (n + 1) : ℝ) ^ 3 =
          (1 / 2 : ℝ) * (Real.exp (-η * (q n : ℝ)) / (q (n + 1) : ℝ) ^ 3) by ring])
    have hmul_tn : t * ‖JacobiOperator.jacobiOperator a b -
        JacobiOperator.jacobiOperator (aPer n) (bPer n)‖ ≤
        Real.exp (((5 * η₀ - c1Last R - 4 * η) / 4) * (q n : ℝ)) := by
      calc t * ‖JacobiOperator.jacobiOperator a b -
              JacobiOperator.jacobiOperator (aPer n) (bPer n)‖
          ≤ timeSeq R η₀ q n * (Real.exp (-η * (q n : ℝ)) / (q (n + 1) : ℝ) ^ 3) :=
            mul_le_mul ht_hi hJ (norm_nonneg _) (timeSeq_pos (hR_per (n + 1)).2.1).le
        _ = ((q (n + 1) : ℝ) ^ 3 / (q (n + 1) : ℝ) ^ 3) *
              (Real.exp (((5 * η₀ - c1Last R) / 4) * (q n : ℝ)) * Real.exp (-η * (q n : ℝ))) := by
            dsimp only [timeSeq]; ring
        _ = Real.exp (((5 * η₀ - c1Last R - 4 * η) / 4) * (q n : ℝ)) := by
            rw [div_self (pow_ne_zero 3 hq1_pos.ne'), one_mul, ← Real.exp_add]; congr 1; ring
    calc ‖(t⁻¹ : ℝ) • (heisenbergPosition a b t ϕ hϕ -
            heisenbergPosition (aPer n) (bPer n) t ϕ hϕ)‖
        ≤ 2 * (R + 1) * (t * ‖JacobiOperator.jacobiOperator a b -
            JacobiOperator.jacobiOperator (aPer n) (bPer n)‖) *
            ‖toL1OfPositionDomain ϕ hϕ‖ := by simpa only [mul_assoc] using hpert
      _ ≤ 2 * (R + 1) * Real.exp (((5 * η₀ - c1Last R - 4 * η) / 4) * (q n : ℝ)) *
            ‖toL1OfPositionDomain ϕ hϕ‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hmul_tn (by positivity)) (norm_nonneg _)
  · rw [norm_sub_rev]
    have hq_lt : q m < q n := by
      rw [← hm_succ]; exact period_lt_succ (fun k ↦ (hR_per k).2.1) hq_step m
    have hdist_m : ‖JacobiOperator.jacobiOperator (aPer n) (bPer n) -
        JacobiOperator.jacobiOperator (aPer m) (bPer m)‖ ≤ gammaSeq η q m := by
      simpa only [hm_succ] using hdiff m
    have hγε : gammaSeq η q m < epsTildeSeq η₀ q m :=
      gammaSeq_lt_epsTildeSeq hη₀_hi (hR_per m).2.1 (by rwa [hm_succ])
    have hcor := norm_groupVelocityOp_sub_heisenbergPosition_le (hR_per m) (hR_per n)
      (by simpa only [hm_succ] using (hq_step m).1)
      (by simpa only [hm_succ] using (hq_step m).2)
      hdist_m (gammaSeq_pos η q m (hR_per (m + 1)).2.1).le hγε ht_pos hϕ
    have hest : 4 * R ^ 2 * (q n : ℝ) ^ 2 / (t ^ 2 * (epsTildeSeq η₀ q m) ^ 2) +
        16 * R ^ 2 * (q n : ℝ) * Real.exp (c1Last R * (q m : ℝ) / 2) *
          Real.sqrt (epsTildeSeq η₀ q m) ≤
        25 * R ^ 2 * Real.exp (((c1Last R - η₀) / 2) * (q m : ℝ)) := by
      have hm_eq := hm_succ
      rw [← hm_eq]
      exact estimateII_algebra_le hR_pos (by rw [hm_eq]; exact (hR_per n).2.1) ht_lo
    have hsqrt_le : Real.sqrt (4 * R ^ 2 * (q n : ℝ) ^ 2 / (t ^ 2 * (epsTildeSeq η₀ q m) ^ 2) +
        16 * R ^ 2 * (q n : ℝ) * Real.exp (c1Last R * (q m : ℝ) / 2) *
          Real.sqrt (epsTildeSeq η₀ q m)) ≤
        5 * R * Real.exp (((c1Last R - η₀) / 4) * (q m : ℝ)) := by
      refine (Real.sqrt_le_sqrt hest).trans_eq ?_
      have heq : 25 * R ^ 2 * Real.exp (((c1Last R - η₀) / 2) * (q m : ℝ)) =
          (5 * R * Real.exp (((c1Last R - η₀) / 4) * (q m : ℝ))) ^ 2 := by
        rw [mul_pow, mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
      rw [heq, Real.sqrt_sq (by positivity)]
    have hinv_le : t⁻¹ ≤ (timeSeq R η₀ q m)⁻¹ :=
      (inv_le_inv₀ ht_pos (timeSeq_pos (hR_per (m + 1)).2.1)).mpr ht_lo
    have h1 := mul_le_mul_of_nonneg_right hinv_le (norm_nonneg (positionOp ϕ hϕ))
    have h2 := mul_le_mul_of_nonneg_left hsqrt_le (norm_nonneg (toL1OfPositionDomain ϕ hϕ))
    calc ‖groupVelocityOp (hR_per n).2.1 (aPer n) (bPer n) (pos_of_isRBounded (hR_per n).1) ϕ -
            (t⁻¹ : ℝ) • heisenbergPosition (aPer n) (bPer n) t ϕ hϕ‖
        ≤ t⁻¹ * ‖positionOp ϕ hϕ‖ +
            ‖toL1OfPositionDomain ϕ hϕ‖ * Real.sqrt (4 * R ^ 2 * (q n : ℝ) ^ 2 /
              (t ^ 2 * (epsTildeSeq η₀ q m) ^ 2) + 16 * R ^ 2 * (q n : ℝ) *
              Real.exp (c1Last R * (q m : ℝ) / 2) * Real.sqrt (epsTildeSeq η₀ q m)) := hcor
      _ ≤ (timeSeq R η₀ q m)⁻¹ * ‖positionOp ϕ hϕ‖ +
            ‖toL1OfPositionDomain ϕ hϕ‖ *
              (5 * R * Real.exp (((c1Last R - η₀) / 4) * (q m : ℝ))) := add_le_add h1 h2
      _ = (timeSeq R η₀ q (n - 1))⁻¹ * ‖positionOp ϕ hϕ‖ +
            5 * R * Real.exp (((c1Last R - η₀) / 4) * (q (n - 1) : ℝ)) *
              ‖toL1OfPositionDomain ϕ hϕ‖ := by dsimp only [m]; ring

/-- Strong convergence $Q_{\mathfrak{J}}\phi = \lim_{t \to \infty} t^{-1} X_{\mathfrak{J}}(t)\phi$
for every $\phi \in \mathfrak{D}(X)$ (`Section 5.2`, lines 765–789). -/
theorem tendsto_heisenbergPosition_limitingGroupVelocityOp {R η : ℝ} {a b : LInftyReal}
    {q : ℕ → ℕ} {aPer bPer : ℕ → LInftyReal}
    (hR : isRBounded R a b)
    (hR_per : ∀ n : ℕ, isPeriodicRBounded (q n) R (aPer n) (bPer n))
    (hq_step : ∀ n : ℕ, q n ∣ q (n + 1) ∧ q n ≠ q (n + 1))
    (hη : 7 * c1Last R < η)
    (happrox : ∀ n : ℕ, ‖JacobiOperator.jacobiOperator a b -
      JacobiOperator.jacobiOperator (aPer n) (bPer n)‖ ≤
        (1 / 2 : ℝ) * Real.exp (-η * (q n : ℝ)) / (q (n + 1) : ℝ) ^ 3)
    (hdiff : ∀ n : ℕ, ‖JacobiOperator.jacobiOperator (aPer (n + 1)) (bPer (n + 1)) -
      JacobiOperator.jacobiOperator (aPer n) (bPer n)‖ ≤ gammaSeq η q n)
    {ϕ : L2Z} (hϕ : inPositionDomain ϕ) :
    Tendsto (fun t : ℝ ↦ (t⁻¹ : ℝ) • heisenbergPosition a b t ϕ hϕ) atTop
      (𝓝 (limitingGroupVelocityOp hR_per hq_step hη hdiff ϕ)) := by
  let QJ := limitingGroupVelocityOp hR_per hq_step hη hdiff
  let η₀ := eta0Choice R η
  obtain ⟨h5, hmid, hhi, h1⟩ := eta0Choice_bounds hη
  have hc1_pos : 0 < c1Last R := c1Last_pos R
  let t_seq : ℕ → ℝ := timeSeq R η₀ q
  have ht_strict := strictMono_timeSeq (fun n ↦ (hR_per n).2.1) hq_step hc1_pos h1
  have ht_lim := tendsto_timeSeq_atTop (fun n ↦ (hR_per n).2.1) hq_step hc1_pos h1
  have hexists_t : ∀ t : ℝ, ∃ k : ℕ, t < t_seq k := fun t ↦
    ((tendsto_atTop.mp ht_lim (t + 1)).exists.imp fun _ hk ↦ by linarith)
  let idx : ℝ → ℕ := fun t ↦ Nat.find (hexists_t t)
  have hidx_gt : ∀ t : ℝ, t < t_seq (idx t) := fun t ↦ Nat.find_spec (hexists_t t)
  have hidx_lim : Tendsto idx atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro N
    exact Filter.eventually_atTop.mpr ⟨t_seq N, fun t ht ↦
      (ht_strict.lt_iff_lt.mp (ht.trans_lt (hidx_gt t))).le⟩
  have hidx_pred_lim : Tendsto (fun t : ℝ ↦ idx t - 1) atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp hidx_lim
  let B₁ : ℝ → ℝ := fun t ↦
    2 * (R + 1) * Real.exp (((5 * η₀ - c1Last R - 4 * η) / 4) * (q (idx t) : ℝ)) *
      ‖toL1OfPositionDomain ϕ hϕ‖
  let B₂ : ℝ → ℝ := fun t ↦
    (t_seq (idx t - 1))⁻¹ * ‖positionOp ϕ hϕ‖ +
      5 * R * Real.exp (((c1Last R - η₀) / 4) * (q (idx t - 1) : ℝ)) *
        ‖toL1OfPositionDomain ϕ hϕ‖
  let B₃ : ℝ → ℝ := fun t ↦
    ‖groupVelocityOp (hR_per (idx t)).2.1 (aPer (idx t)) (bPer (idx t))
        (pos_of_isRBounded (hR_per (idx t)).1) ϕ - QJ ϕ‖
  have hq_lim := tendsto_period_real_atTop (fun n ↦ (hR_per n).2.1) hq_step
  have hB₁_lim : Tendsto B₁ atTop (𝓝 0) := by
    have hcoeff : (5 * η₀ - c1Last R - 4 * η) / 4 < 0 := by dsimp only [η₀] at *; linarith
    have hexp := Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg hcoeff (hq_lim.comp hidx_lim))
    simpa [B₁] using (tendsto_const_nhds.mul hexp).mul tendsto_const_nhds
  have hB₂_lim : Tendsto B₂ atTop (𝓝 0) := by
    have hinv := tendsto_inv_atTop_zero.comp (ht_lim.comp hidx_pred_lim)
    have hcoeff : (c1Last R - η₀) / 4 < 0 := by dsimp only [η₀] at *; linarith
    have hexp := Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg hcoeff (hq_lim.comp hidx_pred_lim))
    simpa [B₂] using (hinv.mul tendsto_const_nhds).add
      ((tendsto_const_nhds.mul hexp).mul tendsto_const_nhds)
  have hB₃_lim : Tendsto B₃ atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp
      ((tendsto_limitingGroupVelocityOp hR_per hq_step hη hdiff ϕ).comp hidx_lim)
  have hB_lim : Tendsto (fun t : ℝ ↦ B₁ t + B₂ t + B₃ t) atTop (𝓝 0) := by
    simpa only [add_zero] using (hB₁_lim.add hB₂_lim).add hB₃_lim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB_lim
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [Filter.eventually_ge_atTop (t_seq 0)] with t ht0
  have hn_pos : 0 < idx t := by
    by_contra h0
    have hlt := hidx_gt t
    rw [Nat.eq_zero_of_not_pos h0] at hlt
    linarith
  have ht_lo : t_seq (idx t - 1) ≤ t := by
    by_contra hlt
    push Not at hlt
    exact Nat.find_min (hexists_t t) (by omega : idx t - 1 < idx t) hlt
  obtain ⟨hterm1, hterm2⟩ := heisenberg_step_terms_le hR hR_per hq_step h1 hhi happrox hdiff hϕ
    hn_pos ht_lo (hidx_gt t).le
  let Qnϕ := groupVelocityOp (hR_per (idx t)).2.1 (aPer (idx t)) (bPer (idx t))
    (pos_of_isRBounded (hR_per (idx t)).1) ϕ
  have hsplit : (t⁻¹ : ℝ) • heisenbergPosition a b t ϕ hϕ - QJ ϕ =
      (t⁻¹ : ℝ) • (heisenbergPosition a b t ϕ hϕ -
        heisenbergPosition (aPer (idx t)) (bPer (idx t)) t ϕ hϕ) +
      ((t⁻¹ : ℝ) • heisenbergPosition (aPer (idx t)) (bPer (idx t)) t ϕ hϕ - Qnϕ) +
      (Qnϕ - QJ ϕ) := by
    rw [smul_sub]; abel
  rw [hsplit]
  have htri : ‖(t⁻¹ : ℝ) • (heisenbergPosition a b t ϕ hϕ -
          heisenbergPosition (aPer (idx t)) (bPer (idx t)) t ϕ hϕ) +
        ((t⁻¹ : ℝ) • heisenbergPosition (aPer (idx t)) (bPer (idx t)) t ϕ hϕ - Qnϕ) +
        (Qnϕ - QJ ϕ)‖ ≤
      ‖(t⁻¹ : ℝ) • (heisenbergPosition a b t ϕ hϕ -
          heisenbergPosition (aPer (idx t)) (bPer (idx t)) t ϕ hϕ)‖ +
        ‖(t⁻¹ : ℝ) • heisenbergPosition (aPer (idx t)) (bPer (idx t)) t ϕ hϕ - Qnϕ‖ +
        ‖Qnϕ - QJ ϕ‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  exact htri.trans (add_le_add (add_le_add hterm1 hterm2) le_rfl)

/-! ### Section 5.3: Triviality of $\ker(Q_{\mathfrak{J}}) \cap \ell^1(\mathbb{Z})$ -/

/-- For every nonzero $\phi \in \ell^1(\mathbb{Z})$, $Q_{\mathfrak{J}} \phi \neq 0$
(`Section 5.3`, lines 790–804). -/
theorem limitingGroupVelocityOp_ne_zero_of_mem_l1 {R η : ℝ} {q : ℕ → ℕ}
    {aPer bPer : ℕ → LInftyReal}
    (hR_per : ∀ n : ℕ, isPeriodicRBounded (q n) R (aPer n) (bPer n))
    (hq_step : ∀ n : ℕ, q n ∣ q (n + 1) ∧ q n ≠ q (n + 1))
    (hη : 7 * c1Last R < η)
    (hdiff : ∀ n : ℕ, ‖JacobiOperator.jacobiOperator (aPer (n + 1)) (bPer (n + 1)) -
      JacobiOperator.jacobiOperator (aPer n) (bPer n)‖ ≤ gammaSeq η q n)
    {ϕ : L2Z} (hϕ1 : Memℓp (ϕ : ℤ → ℂ) 1) (hϕ0 : ϕ ≠ 0) :
    limitingGroupVelocityOp hR_per hq_step hη hdiff ϕ ≠ 0 := by
  let QJ := limitingGroupVelocityOp hR_per hq_step hη hdiff
  let Qn : ℕ → L2Z := fun n ↦
    groupVelocityOp (hR_per n).2.1 (aPer n) (bPer n) (pos_of_isRBounded (hR_per n).1) ϕ
  let η₀ := eta0Choice R η
  obtain ⟨h5, hmid, hhi, h1⟩ := eta0Choice_bounds hη
  let α : ℝ := min ((η₀ - c1Last R) / 4) ((4 * η + c1Last R - 5 * η₀) / 4)
  have hc1_lt_α : c1Last R < α :=
    lt_min (by dsimp only [η₀] at *; linarith) (by dsimp only [η₀] at *; linarith)
  have hα_pos : 0 < α := (c1Last_pos R).trans hc1_lt_α
  have hexp_lt1 : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1m_pos : 0 < 1 - Real.exp (-α) := sub_pos.mpr hexp_lt1
  let ϕ₁ : L1Z := ⟨(ϕ : ℤ → ℂ), hϕ1⟩
  have hϕ_pos : 0 < ‖ϕ‖ := norm_pos_iff.mpr hϕ0
  have hϕ₁_pos : 0 < ‖ϕ₁‖ := lt_of_lt_of_le hϕ_pos (norm_l2_le_norm_l1' ϕ hϕ1)
  let C_low : ℝ := ‖ϕ‖ ^ 3 / (Real.sqrt 2 * ‖ϕ₁‖ ^ 2)
  have hC_low_pos : 0 < C_low := by positivity
  let C_tail : ℝ := (10 * R + 2) * ‖ϕ₁‖ * (1 - Real.exp (-α))⁻¹
  have hR_nn : 0 ≤ R := (hR_per 0).1.1.le
  have hC_tail_nn : 0 ≤ C_tail := by positivity
  have htail_le : ∀ n : ℕ, 4 ≤ n → ‖Qn n - QJ ϕ‖ ≤ C_tail * Real.exp (-α * (q n : ℝ)) := by
    intro n hn4
    have hsum_shift : Summable (fun m : ℕ ↦ ‖Qn (n + m) - Qn (n + m + 1)‖) := by
      have h0 := (summable_nat_add_iff n).mpr
        (summable_norm_groupVelocityOp_sub_succ hR_per hq_step hη hdiff ϕ hϕ1)
      exact h0.congr fun m ↦ by simp [Qn, sub_apply, Nat.add_comm m n]
    have hlim_tail : Tendsto (fun N : ℕ ↦ ‖Qn n - Qn (n + N)‖) atTop (𝓝 ‖Qn n - QJ ϕ‖) := by
      have hQ_lim : Tendsto (fun N : ℕ ↦ Qn (n + N)) atTop (𝓝 (QJ ϕ)) :=
        ((tendsto_limitingGroupVelocityOp hR_per hq_step hη hdiff ϕ).comp
          (tendsto_add_atTop_nat n)).congr fun N ↦ by simp [Qn, Nat.add_comm]
      exact (continuous_norm.tendsto _).comp (tendsto_const_nhds.sub hQ_lim)
    have hle_tsum : ‖Qn n - QJ ϕ‖ ≤ ∑' m : ℕ, ‖Qn (n + m) - Qn (n + m + 1)‖ := by
      refine le_of_tendsto hlim_tail (Filter.Eventually.of_forall fun N ↦ ?_)
      have htele : Qn n - Qn (n + N) = ∑ m ∈ Finset.range N, (Qn (n + m) - Qn (n + m + 1)) := by
        induction N with
        | zero => simp
        | succ N ih => rw [Finset.sum_range_succ, ← ih, show n + (N + 1) = n + N + 1 by omega]; abel
      rw [htele]
      exact (norm_sum_le _ _).trans (Summable.sum_le_tsum _ (fun _ _ ↦ norm_nonneg _) hsum_shift)
    have hgeom : Summable (fun m : ℕ ↦ (10 * R + 2) * ‖ϕ₁‖ *
        Real.exp (-α * (q n : ℝ)) * (Real.exp (-α)) ^ m) :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le hexp_lt1).mul_left _
    have hterm_le : ∀ m : ℕ, ‖Qn (n + m) - Qn (n + m + 1)‖ ≤
        (10 * R + 2) * ‖ϕ₁‖ * Real.exp (-α * (q n : ℝ)) * (Real.exp (-α)) ^ m := by
      intro m
      have hq16 : 16 ≤ q (n + m) := by
        calc 16 = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ (n + m) := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ ≤ q (n + m) := two_pow_le_period (fun k ↦ (hR_per k).2.1) hq_step (n + m)
      have h512 := norm_groupVelocityOp_sub_succ_le hR_per hq_step h1 hhi hdiff hq16 ϕ hϕ1
      have hadd : (q n : ℝ) + (m : ℝ) ≤ (q (n + m) : ℝ) := by
        exact_mod_cast period_add_le (fun k ↦ (hR_per k).2.1) hq_step n m
      have hexp_m : Real.exp (-α * (q (n + m) : ℝ)) ≤
          Real.exp (-α * (q n : ℝ)) * (Real.exp (-α)) ^ m := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      have hα₁ : α ≤ (η₀ - c1Last R) / 4 := min_le_left _ _
      have hα₂ : α ≤ (4 * η + c1Last R - 5 * η₀) / 4 := min_le_right _ _
      have hqnm_nn : (0 : ℝ) ≤ (q (n + m) : ℝ) := Nat.cast_nonneg _
      have hexp1 : Real.exp ((c1Last R - η₀) / 4 * (q (n + m) : ℝ)) ≤
          Real.exp (-α * (q (n + m) : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
      have hexp2 : Real.exp ((5 * η₀ - c1Last R - 4 * η) / 4 * (q (n + m) : ℝ)) ≤
          Real.exp (-α * (q (n + m) : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
      have h1' : 8 * R * Real.exp ((c1Last R - η₀) / 4 * (q (n + m) : ℝ)) ≤
          8 * R * Real.exp (-α * (q (n + m) : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp1 (by positivity)
      have h2' : 2 * (R + 1) * Real.exp ((5 * η₀ - c1Last R - 4 * η) / 4 * (q (n + m) : ℝ)) ≤
          2 * (R + 1) * Real.exp (-α * (q (n + m) : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp2 (by positivity)
      calc ‖Qn (n + m) - Qn (n + m + 1)‖
          ≤ (8 * R * Real.exp ((c1Last R - η₀) / 4 * (q (n + m) : ℝ)) +
              2 * (R + 1) * Real.exp ((5 * η₀ - c1Last R - 4 * η) / 4 * (q (n + m) : ℝ))) *
              ‖ϕ₁‖ := by simpa [Qn, sub_apply] using h512
        _ ≤ (8 * R * Real.exp (-α * (q (n + m) : ℝ)) +
              2 * (R + 1) * Real.exp (-α * (q (n + m) : ℝ))) * ‖ϕ₁‖ :=
            mul_le_mul_of_nonneg_right (add_le_add h1' h2') (norm_nonneg _)
        _ = (10 * R + 2) * ‖ϕ₁‖ * Real.exp (-α * (q (n + m) : ℝ)) := by ring
        _ ≤ (10 * R + 2) * ‖ϕ₁‖ * (Real.exp (-α * (q n : ℝ)) * (Real.exp (-α)) ^ m) :=
            mul_le_mul_of_nonneg_left hexp_m (by positivity)
        _ = (10 * R + 2) * ‖ϕ₁‖ * Real.exp (-α * (q n : ℝ)) * (Real.exp (-α)) ^ m := by ring
    calc ‖Qn n - QJ ϕ‖
        ≤ ∑' m : ℕ, ‖Qn (n + m) - Qn (n + m + 1)‖ := hle_tsum
      _ ≤ ∑' m : ℕ, (10 * R + 2) * ‖ϕ₁‖ * Real.exp (-α * (q n : ℝ)) * (Real.exp (-α)) ^ m :=
          hsum_shift.tsum_le_tsum hterm_le hgeom
      _ = C_tail * Real.exp (-α * (q n : ℝ)) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hexp_lt1]
          dsimp only [C_tail]; ring
  have hq_lim := tendsto_period_real_atTop (fun n ↦ (hR_per n).2.1) hq_step
  have hratio_lim : Tendsto (fun n : ℕ ↦ C_tail * Real.exp ((c1Last R - α) * (q n : ℝ)))
      atTop (𝓝 0) := by
    have harg : Tendsto (fun n : ℕ ↦ (c1Last R - α) * (q n : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) hq_lim
    simpa only [mul_zero, Function.comp_apply] using
      tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp harg)
  have hev_n : ∀ᶠ n : ℕ in atTop,
      4 ≤ n ∧ C_tail * Real.exp ((c1Last R - α) * (q n : ℝ)) ≤ C_low / 2 := by
    filter_upwards [Filter.eventually_ge_atTop 4,
      hratio_lim.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < C_low / 2))] with
      n hn4 hn_r
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn_r
    exact ⟨hn4, hn_r.le⟩
  obtain ⟨n, hn4, hsmall⟩ := hev_n.exists
  have hlow : C_low * Real.exp (-c1Last R * (q n : ℝ)) ≤ ‖Qn n‖ := by
    have h1 := norm_groupVelocityOp_ge_of_mem_l1 (hR_per n) hϕ1 hϕ0
    have hq_ge1 : (1 : ℝ) ≤ (q n : ℝ) := by exact_mod_cast (hR_per n).2.1
    have hexp6 : (1 : ℝ) ≤ Real.exp (6 * (q n : ℝ)) := Real.one_le_exp (by positivity)
    have h12 : (1 : ℝ) ≤ (q n : ℝ) * Real.exp (6 * (q n : ℝ)) := by nlinarith
    have hcl : 0 ≤ C_low * Real.exp (-c1Last R * (q n : ℝ)) := by positivity
    calc C_low * Real.exp (-c1Last R * (q n : ℝ))
        ≤ (C_low * Real.exp (-c1Last R * (q n : ℝ))) * ((q n : ℝ) * Real.exp (6 * (q n : ℝ))) :=
          le_mul_of_one_le_right hcl h12
      _ ≤ ‖Qn n‖ := by
          simpa only [C_low, Qn, mul_assoc, mul_comm (Real.exp (-c1Last R * _))] using h1
  have hrev : ‖Qn n‖ - ‖Qn n - QJ ϕ‖ ≤ ‖QJ ϕ‖ := by
    have heq : Qn n - (Qn n - QJ ϕ) = QJ ϕ := by abel
    simpa only [heq] using norm_sub_norm_le (Qn n) (Qn n - QJ ϕ)
  have hexp_split : Real.exp (-α * (q n : ℝ)) =
      Real.exp (-c1Last R * (q n : ℝ)) * Real.exp ((c1Last R - α) * (q n : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpos_norm : 0 < ‖QJ ϕ‖ := by
    calc 0 < (C_low / 2) * Real.exp (-c1Last R * (q n : ℝ)) := by positivity
      _ ≤ (C_low - C_tail * Real.exp ((c1Last R - α) * (q n : ℝ))) *
            Real.exp (-c1Last R * (q n : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = C_low * Real.exp (-c1Last R * (q n : ℝ)) - C_tail * Real.exp (-α * (q n : ℝ)) := by
          rw [hexp_split]; ring
      _ ≤ ‖Qn n‖ - ‖Qn n - QJ ϕ‖ := sub_le_sub hlow (htail_le n hn4)
      _ ≤ ‖QJ ϕ‖ := hrev
  exact norm_pos_iff.mp hpos_norm

/-! ### Section 1: Main Theorem, Remark 1.3, and Non-Periodic Witness -/

/-- Sharp quantitative Theorem 1.1 (`Section 1`, lines 321–322): for every $R > 0$ and every
$\eta > 7 c_1(R)$, any $\mathfrak{J}_{a,b} \in \mathcal{J}(R) \cap \mathrm{EC}(\eta)$ exhibits
strong ballistic transport and has $\beta_\phi^+(p) = \beta_\phi^-(p) = 1$ for every nonzero
$\phi \in \mathcal{S}(\mathbb{Z})$ and every $p > 0$. -/
theorem isStrongBallistic_of_gt_seven_c1Last {R η : ℝ} {a b : LInftyReal}
    (hR : isRBounded R a b) (hη : 7 * c1Last R < η) (hEC : IsExponentialClass η a b) :
    IsStrongBallistic a b ∧
      ∀ (ϕ : L2Z), inDiscreteSchwartz ϕ → ϕ ≠ 0 → ∀ p : ℝ, 0 < p →
        upperTransportExp (JacobiOperator.jacobiOperator a b) p ϕ = 1 ∧
          lowerTransportExp (JacobiOperator.jacobiOperator a b) p ϕ = 1 := by
  obtain ⟨R', q, aPer, bPer, _, hR'ab, hR'c1, hR'per, hq_step, happrox, hdiff⟩ :=
    exists_rescaled_shifted_approximants hR hη hEC
  let QJ := limitingGroupVelocityOp hR'per hq_step hR'c1 hdiff
  have hbal : IsStrongBallistic a b := by
    rw [isStrongBallistic_iff]
    refine ⟨QJ, isSelfAdjoint_limitingGroupVelocityOp hR'per hq_step hR'c1 hdiff, ?_, ?_⟩
    · intro ϕ hϕ1 hQ0
      by_contra hϕ0
      exact limitingGroupVelocityOp_ne_zero_of_mem_l1 hR'per hq_step hR'c1 hdiff hϕ1 hϕ0 hQ0
    · exact fun ϕ hϕ ↦ tendsto_heisenbergPosition_limitingGroupVelocityOp hR'ab hR'per hq_step
        hR'c1 happrox hdiff hϕ
  refine ⟨hbal, fun ϕ hϕ hϕ0 p hp ↦ ?_⟩
  exact ⟨upperTransportExp_eq_one_of_isStrongBallistic hbal hϕ hϕ0 hp,
    lowerTransportExp_eq_one_of_isStrongBallistic hbal hϕ hϕ0 hp⟩

/-- Every Jacobi matrix in $\mathrm{EC}(\eta)$ is limit-periodic. -/
theorem isLimitPeriodic_of_isExponentialClass {η : ℝ} {a b : LInftyReal}
    (hEC : IsExponentialClass η a b) : IsLimitPeriodic a b := by
  rw [isExponentialClass_iff] at hEC
  rw [isLimitPeriodic_iff]
  rcases hEC with ⟨hη, q, aPer, bPer, hper, hlim⟩
  refine ⟨q, aPer, bPer, fun n ↦ (hper n).1, tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hlim (fun _ ↦ norm_nonneg _) fun n ↦ ?_⟩
  have hq1_pos : 0 < q (n + 1) := ((isPeriodic_iff _ _ _).mp (hper (n + 1)).1).1
  have hq1 : (1 : ℝ) ≤ (q (n + 1) : ℝ) := by exact_mod_cast hq1_pos
  have hfac : (1 : ℝ) ≤ (q (n + 1) : ℝ) ^ 3 * Real.exp (η * (q n : ℝ)) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hq1)
      (Real.one_le_exp (mul_nonneg hη.le (Nat.cast_nonneg _)))
  simpa using mul_le_mul_of_nonneg_right hfac
    (norm_nonneg (JacobiOperator.jacobiOperator a b -
      JacobiOperator.jacobiOperator (aPer n) (bPer n)))

/-- Theorem 1.1 (`Section 1`, lines 310–320): for every $R > 0$, there exists $\eta > 0$
such that every $\mathfrak{J}_{a,b} \in \mathcal{J}(R) \cap \mathrm{EC}(\eta)$ exhibits strong
ballistic transport and satisfies $\beta_\phi^\pm(p) = 1$ for all nonzero
$\phi \in \mathcal{S}(\mathbb{Z})$ and $p > 0$. -/
theorem exists_eta_ballistic_of_exponentialClass (R : ℝ) (_hR_pos : 0 < R) :
    ∃ η : ℝ, 0 < η ∧ ∀ a b : LInftyReal,
      isRBounded R a b → IsExponentialClass η a b →
        IsStrongBallistic a b ∧
          ∀ (ϕ : L2Z), inDiscreteSchwartz ϕ → ϕ ≠ 0 → ∀ p : ℝ, 0 < p →
            upperTransportExp (JacobiOperator.jacobiOperator a b) p ϕ = 1 ∧
              lowerTransportExp (JacobiOperator.jacobiOperator a b) p ϕ = 1 :=
  ⟨7 * c1Last R + 1, by linarith [c1Last_pos R],
    fun _ _ hR hEC ↦ isStrongBallistic_of_gt_seven_c1Last hR (by linarith) hEC⟩

/-- Remark 1.3 (`line 328`): the uniform positivity assumption $\inf_n a_n \ge 1/R > 0$ cannot be
omitted; if a $q$-periodic Jacobi matrix has $a_{n_0} = 0$ at some site $n_0$, strong ballistic
transport fails. -/
theorem not_isStrongBallistic_of_periodic_zero {q : ℕ} {a b : LInftyReal}
    (hp : isPeriodic q a b) {n₀ : ℤ} (ha0 : a n₀ = 0) :
    ¬ IsStrongBallistic a b := by
  intro hbal
  obtain ⟨ϕ, _, hϕ0, _, hschwartz, _, _, _, htransp⟩ :=
    exists_localized_eigenstate_of_periodic_zero hp ha0
  have h0 := (htransp 1 zero_lt_one).1
  have h1 := upperTransportExp_eq_one_of_isStrongBallistic hbal hschwartz hϕ0 zero_lt_one
  linarith

/-! ### Non-Periodic Intended-Domain Non-Vacuity Witness -/

private def nonperDelta (η : ℝ) (k : ℕ) : ℝ :=
  (1 / 4 : ℝ) * ((2 ^ (k + 2) : ℝ) ^ 3 + 1)⁻¹ * Real.exp (-2 * η * (2 ^ (k + 1) : ℝ))

private lemma nonperDelta_pos {η : ℝ} (k : ℕ) : 0 < nonperDelta η k := by
  dsimp only [nonperDelta]; positivity

private lemma nonperDelta_succ_le {η : ℝ} (hη : 1 ≤ η) (k : ℕ) :
    nonperDelta η (k + 1) ≤ (1 / 4 : ℝ) * nonperDelta η k := by
  dsimp only [nonperDelta]
  have hpow : (2 ^ (k + 2) : ℝ) ≤ (2 ^ (k + 1 + 2) : ℝ) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hinv : ((2 ^ (k + 1 + 2) : ℝ) ^ 3 + 1)⁻¹ ≤ ((2 ^ (k + 2) : ℝ) ^ 3 + 1)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr (by gcongr)
  have hexp_eq : Real.exp (-2 * η * (2 ^ (k + 1 + 1) : ℝ)) =
      Real.exp (-2 * η * (2 ^ (k + 1) : ℝ)) * Real.exp (-2 * η * (2 ^ (k + 1) : ℝ)) := by
    rw [← Real.exp_add]; congr 1
    rw [show k + 1 + 1 = (k + 1) + 1 by omega, pow_succ (2 : ℝ) (k + 1)]; ring
  have hexp_le : Real.exp (-2 * η * (2 ^ (k + 1) : ℝ)) ≤ 1 / 4 := by
    have hpow2 : (2 : ℝ) ≤ (2 ^ (k + 1) : ℝ) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ k + 1)
    have hexp4 : (4 : ℝ) ≤ Real.exp (2 * η * (2 ^ (k + 1) : ℝ)) := by
      have harg : (4 : ℝ) ≤ 2 * η * (2 ^ (k + 1) : ℝ) := by nlinarith
      linarith [Real.add_one_le_exp (2 * η * (2 ^ (k + 1) : ℝ))]
    rw [neg_mul, neg_mul, Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) hexp4
  rw [hexp_eq]
  calc (1 / 4 : ℝ) * ((2 ^ (k + 1 + 2) : ℝ) ^ 3 + 1)⁻¹ *
        (Real.exp (-2 * η * (2 ^ (k + 1) : ℝ)) * Real.exp (-2 * η * (2 ^ (k + 1) : ℝ)))
      ≤ (1 / 4 : ℝ) * ((2 ^ (k + 2) : ℝ) ^ 3 + 1)⁻¹ *
          ((1 / 4 : ℝ) * Real.exp (-2 * η * (2 ^ (k + 1) : ℝ))) := by gcongr
    _ = (1 / 4 : ℝ) * ((1 / 4 : ℝ) * ((2 ^ (k + 2) : ℝ) ^ 3 + 1)⁻¹ *
          Real.exp (-2 * η * (2 ^ (k + 1) : ℝ))) := by ring

private lemma nonperDelta_add_le {η : ℝ} (hη : 1 ≤ η) (n j : ℕ) :
    nonperDelta η (n + j) ≤ (1 / 4 : ℝ) ^ j * nonperDelta η n := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc nonperDelta η (n + (j + 1)) = nonperDelta η ((n + j) + 1) := by rw [add_assoc]
      _ ≤ (1 / 4 : ℝ) * nonperDelta η (n + j) := nonperDelta_succ_le hη (n + j)
      _ ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ j * nonperDelta η n) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1 / 4 : ℝ) ^ (j + 1) * nonperDelta η n := by rw [pow_succ]; ring

private lemma summable_nonperDelta {η : ℝ} (hη : 1 ≤ η) : Summable (nonperDelta η) := by
  have hgeom : Summable (fun k : ℕ ↦ (1 / 4 : ℝ) ^ k * nonperDelta η 0) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  refine Summable.of_nonneg_of_le (fun k ↦ (nonperDelta_pos k).le) (fun k ↦ ?_) hgeom
  simpa using nonperDelta_add_le hη 0 k

private lemma tsum_nonperDelta_le_one {η : ℝ} (hη : 1 ≤ η) : ∑' k : ℕ, nonperDelta η k ≤ 1 := by
  have hgeom : Summable (fun k : ℕ ↦ (1 / 4 : ℝ) ^ k * nonperDelta η 0) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  have htsum : ∑' k : ℕ, nonperDelta η k ≤ ∑' k : ℕ, (1 / 4 : ℝ) ^ k * nonperDelta η 0 :=
    (summable_nonperDelta hη).tsum_le_tsum
      (fun k ↦ by simpa using nonperDelta_add_le hη 0 k) hgeom
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at htsum
  have hd0 : nonperDelta η 0 ≤ 1 / 4 := by
    dsimp only [nonperDelta]
    have hinv : ((2 ^ (0 + 2) : ℝ) ^ 3 + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by norm_num)
    have hexp : Real.exp (-2 * η * (2 ^ (0 + 1) : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [show (0 : ℝ) ≤ (2 ^ (0 + 1) : ℝ) by positivity])
    calc (1 / 4 : ℝ) * ((2 ^ (0 + 2) : ℝ) ^ 3 + 1)⁻¹ * Real.exp (-2 * η * (2 ^ (0 + 1) : ℝ))
        ≤ (1 / 4 : ℝ) * 1 * 1 := by gcongr
      _ = 1 / 4 := by ring
  linarith

private def nonperTerm (η : ℝ) (m : ℤ) (k : ℕ) : ℝ :=
  nonperDelta η k * if ((2 ^ (k + 1) : ℕ) : ℤ) ∣ m then 1 else 0

private lemma nonperTerm_nonneg {η : ℝ} (m : ℤ) (k : ℕ) : 0 ≤ nonperTerm η m k := by
  dsimp only [nonperTerm]; split_ifs <;> linarith [nonperDelta_pos (η := η) k]

private lemma nonperTerm_le_delta {η : ℝ} (m : ℤ) (k : ℕ) :
    nonperTerm η m k ≤ nonperDelta η k := by
  dsimp only [nonperTerm]; split_ifs <;> linarith [nonperDelta_pos (η := η) k]

private lemma summable_nonperTerm {η : ℝ} (hη : 1 ≤ η) (m : ℤ) : Summable (nonperTerm η m) :=
  Summable.of_nonneg_of_le (nonperTerm_nonneg m) (nonperTerm_le_delta m) (summable_nonperDelta hη)

private def nonperPot {η : ℝ} (hη : 1 ≤ η) : LInftyReal :=
  ⟨fun m : ℤ ↦ ∑' k : ℕ, nonperTerm η m k, by
    refine memℓp_infty_iff.mpr ⟨2, ?_⟩
    rintro _ ⟨m, rfl⟩; dsimp only
    have hnn : 0 ≤ ∑' k : ℕ, nonperTerm η m k := tsum_nonneg (nonperTerm_nonneg m)
    have hle : ∑' k : ℕ, nonperTerm η m k ≤ ∑' k : ℕ, nonperDelta η k :=
      (summable_nonperTerm hη m).tsum_le_tsum (nonperTerm_le_delta m) (summable_nonperDelta hη)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]; linarith [tsum_nonperDelta_le_one hη]⟩

private def nonperPotApprox (η : ℝ) (n : ℕ) : LInftyReal :=
  ⟨fun m : ℤ ↦ ∑ k ∈ Finset.range (n + 1), nonperTerm η m k, by
    refine memℓp_infty_iff.mpr ⟨∑ k ∈ Finset.range (n + 1), nonperDelta η k, ?_⟩
    rintro _ ⟨m, rfl⟩; dsimp only
    have hnn : 0 ≤ ∑ k ∈ Finset.range (n + 1), nonperTerm η m k :=
      Finset.sum_nonneg fun k _ ↦ nonperTerm_nonneg m k
    have hle : ∑ k ∈ Finset.range (n + 1), nonperTerm η m k ≤
        ∑ k ∈ Finset.range (n + 1), nonperDelta η k :=
      Finset.sum_le_sum fun k _ ↦ nonperTerm_le_delta m k
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]; exact hle⟩

/-- Intended-domain non-vacuity (`docs/DESIGN.md` §3): for every $\eta > 7 c_1(2)$, there exists
a genuinely non-periodic Jacobi pair $(a, b) \in \mathcal{J}(2) \cap \mathrm{EC}(\eta)$ and a
nonzero discrete Schwartz state $\phi \in \mathcal{S}(\mathbb{Z})$ witnessing strong ballistic
transport and $\beta_\phi^+(2) = 1$. -/
theorem exists_nonperiodic_exponentialClass_ballistic {η : ℝ} (hη : 7 * c1Last 2 < η) :
    ∃ (a b : LInftyReal) (ϕ : L2Z),
      (∀ q : ℕ, ¬ isPeriodic q a b) ∧ isRBounded 2 a b ∧ IsExponentialClass η a b ∧
      IsStrongBallistic a b ∧ inDiscreteSchwartz ϕ ∧ ϕ ≠ 0 ∧
      upperTransportExp (JacobiOperator.jacobiOperator a b) 2 ϕ = 1 := by
  have hc1_ge6 : 6 ≤ c1Last 2 := by
    rw [c1Last_def]
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 6 * max (2 : ℝ) 1 ^ 2)]
  have hη1 : 1 ≤ η := by linarith
  let a : LInftyReal := 1
  let b : LInftyReal := nonperPot hη1
  let ϕ : L2Z := lp.single 2 (0 : ℤ) (1 : ℂ)
  have hnot_per : ∀ q : ℕ, ¬ isPeriodic q a b := by
    intro q hp
    have hq_pos : 0 < q := hp.1
    have hbq : b (q : ℤ) = b 0 := by simpa using (hp.2 0).2
    let k : ℕ := q
    have hq_lt_pow : q < 2 ^ (k + 1) :=
      (Nat.lt_two_pow_self (n := q)).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hnot_dvd : ¬ ((2 ^ (k + 1) : ℕ) : ℤ) ∣ (q : ℤ) := fun hdvd ↦
      absurd (Nat.le_of_dvd hq_pos (Int.natCast_dvd_natCast.mp hdvd)) (not_le_of_gt hq_lt_pow)
    have hb0_eq : b 0 = ∑' j : ℕ, nonperDelta η j := by
      change ∑' j : ℕ, nonperTerm η 0 j = ∑' j : ℕ, nonperDelta η j
      exact tsum_congr fun j ↦ by dsimp only [nonperTerm]; simp [dvd_zero]
    have hsum_rhs : Summable (fun j : ℕ ↦ if j = k then (0 : ℝ) else nonperDelta η j) :=
      Summable.of_nonneg_of_le (fun j ↦ by split_ifs <;> linarith [nonperDelta_pos (η := η) j])
        (fun j ↦ by split_ifs <;> linarith [nonperDelta_pos (η := η) j]) (summable_nonperDelta hη1)
    have hbq_le : b (q : ℤ) ≤ ∑' j : ℕ, (if j = k then 0 else nonperDelta η j) := by
      change ∑' j : ℕ, nonperTerm η (q : ℤ) j ≤ _
      refine (summable_nonperTerm hη1 (q : ℤ)).tsum_le_tsum (fun j ↦ ?_) hsum_rhs
      split_ifs with hjk
      · subst hjk; dsimp only [nonperTerm]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_dvd), mul_zero]
      · exact nonperTerm_le_delta (q : ℤ) j
    have hdiff_eq : (∑' j : ℕ, nonperDelta η j) =
        (∑' j : ℕ, if j = k then (0 : ℝ) else nonperDelta η j) + nonperDelta η k := by
      have hsum_single : Summable (fun j : ℕ ↦ if j = k then nonperDelta η k else 0) :=
        (hasSum_ite_eq k (nonperDelta η k)).summable
      rw [← (hasSum_ite_eq k (nonperDelta η k)).tsum_eq, ← hsum_rhs.tsum_add hsum_single]
      exact tsum_congr fun j ↦ by by_cases hjk : j = k <;> simp [hjk]
    linarith [nonperDelta_pos (η := η) k]
  have hR : isRBounded 2 a b := by
    refine ⟨by norm_num, fun n ↦ ?_⟩
    have ha1 : a n = 1 := by simp [a, lp.infty_coeFn_one]
    have hbn : |b n| ≤ 2 := by
      have hbn' := lp.norm_apply_le_norm ENNReal.top_ne_zero b n
      have hnorm_b : ‖b‖ ≤ 2 := lp.norm_le_of_forall_le (by norm_num) fun m ↦ by
        change ‖∑' k : ℕ, nonperTerm η m k‖ ≤ 2
        have hnn : 0 ≤ ∑' k : ℕ, nonperTerm η m k := tsum_nonneg (nonperTerm_nonneg m)
        have hle : ∑' k : ℕ, nonperTerm η m k ≤ ∑' k : ℕ, nonperDelta η k :=
          (summable_nonperTerm hη1 m).tsum_le_tsum
            (nonperTerm_le_delta m) (summable_nonperDelta hη1)
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]; linarith [tsum_nonperDelta_le_one hη1]
      simpa [Real.norm_eq_abs] using hbn'.trans hnorm_b
    rw [ha1]; exact ⟨by norm_num, by norm_num, hbn⟩
  have hEC : IsExponentialClass η a b := by
    rw [isExponentialClass_iff]
    let q : ℕ → ℕ := fun n ↦ 2 ^ (n + 1)
    let aPer : ℕ → LInftyReal := fun _ ↦ 1
    let bPer : ℕ → LInftyReal := fun n ↦ nonperPotApprox η n
    refine ⟨by linarith, q, aPer, bPer, fun n ↦ ⟨⟨Nat.pow_pos (by norm_num), fun m ↦ ⟨rfl, ?_⟩⟩,
        ⟨2, by dsimp only [q]; ring⟩, (Nat.pow_lt_pow_right (by norm_num) (by omega)).ne⟩, ?_⟩
    · change ∑ k ∈ Finset.range (n + 1), nonperTerm η (m + ((2 ^ (n + 1) : ℕ) : ℤ)) k =
          ∑ k ∈ Finset.range (n + 1), nonperTerm η m k
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk; dsimp only [nonperTerm]
      have hdvd_k : ((2 ^ (k + 1) : ℕ) : ℤ) ∣ ((2 ^ (n + 1) : ℕ) : ℤ) := by
        exact_mod_cast Nat.pow_dvd_pow 2 (by omega : k + 1 ≤ n + 1)
      simp only [dvd_add_left hdvd_k]
    · have hnorm_le : ∀ n : ℕ, (q (n + 1) : ℝ) ^ 3 * Real.exp (η * (q n : ℝ)) *
          ‖JacobiOperator.jacobiOperator a b - JacobiOperator.jacobiOperator (aPer n) (bPer n)‖ ≤
          Real.exp (-η * (q n : ℝ)) := by
        intro n
        have hJ_le : ‖JacobiOperator.jacobiOperator a b -
            JacobiOperator.jacobiOperator (aPer n) (bPer n)‖ ≤ ‖b - bPer n‖ := by
          have hJ_diff : JacobiOperator.jacobiOperator a b -
              JacobiOperator.jacobiOperator (aPer n) (bPer n) =
              JacobiOperator.jacobiOperator 0 (b - bPer n) := by
            ext ψ m; simp [JacobiOperator.jacobiOperator_apply, a, aPer]; ring
          rw [hJ_diff]; simpa using JacobiOperator.norm_jacobiOperator_le 0 (b - bPer n)
        have hb_diff : ‖b - bPer n‖ ≤ (4 / 3 : ℝ) * nonperDelta η (n + 1) := by
          refine lp.norm_le_of_forall_le
            (mul_nonneg (by norm_num) (nonperDelta_pos (η := η) (n + 1)).le) fun m ↦ ?_
          change |(∑' k : ℕ, nonperTerm η m k) -
              ∑ k ∈ Finset.range (n + 1), nonperTerm η m k| ≤ _
          have hsub : (∑' k : ℕ, nonperTerm η m k) -
              ∑ k ∈ Finset.range (n + 1), nonperTerm η m k =
              ∑' j : ℕ, nonperTerm η m (j + (n + 1)) := by
            linarith [((summable_nonperTerm hη1 m).sum_add_tsum_nat_add (n + 1)).symm]
          rw [hsub, abs_of_nonneg (tsum_nonneg fun j ↦ nonperTerm_nonneg m _)]
          have hsum_j : Summable (fun j : ℕ ↦ nonperTerm η m (j + (n + 1))) :=
            (summable_nat_add_iff (n + 1)).mpr (summable_nonperTerm hη1 m)
          have hgeom_j : Summable (fun j : ℕ ↦ (1 / 4 : ℝ) ^ j * nonperDelta η (n + 1)) :=
            (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
          calc ∑' j : ℕ, nonperTerm η m (j + (n + 1))
              ≤ ∑' j : ℕ, (1 / 4 : ℝ) ^ j * nonperDelta η (n + 1) :=
                hsum_j.tsum_le_tsum (fun j ↦ by
                  rw [Nat.add_comm j (n + 1)]
                  exact (nonperTerm_le_delta m (n + 1 + j)).trans
                    (nonperDelta_add_le hη1 (n + 1) j)) hgeom_j
            _ = (4 / 3 : ℝ) * nonperDelta η (n + 1) := by
                rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
        have hd_le : (4 / 3 : ℝ) * nonperDelta η (n + 1) ≤
            ((q (n + 1) : ℝ) ^ 3)⁻¹ * Real.exp (-2 * η * (q n : ℝ)) := by
          dsimp only [nonperDelta, q]
          have hpow1 : (2 ^ (n + 2) : ℝ) ≤ (2 ^ (n + 1 + 2) : ℝ) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have hinv : ((2 ^ (n + 1 + 2) : ℝ) ^ 3 + 1)⁻¹ ≤ ((2 ^ (n + 2) : ℝ) ^ 3)⁻¹ :=
            (inv_le_inv₀ (by positivity) (by positivity)).mpr
              ((pow_le_pow_left₀ (by positivity) hpow1 3).trans
                (le_add_of_nonneg_right zero_le_one))
          have hexp : Real.exp (-2 * η * (2 ^ (n + 1 + 1) : ℝ)) ≤
              Real.exp (-2 * η * (2 ^ (n + 1) : ℝ)) := by
            have hpow0 : (2 ^ (n + 1) : ℝ) ≤ (2 ^ (n + 1 + 1) : ℝ) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            exact Real.exp_le_exp.mpr (by nlinarith)
          rw [show ((2 ^ (n + 1 + 1) : ℕ) : ℝ) = (2 ^ (n + 2) : ℝ) by norm_cast,
            show ((2 ^ (n + 1) : ℕ) : ℝ) = (2 ^ (n + 1) : ℝ) by norm_cast]
          calc (4 / 3 : ℝ) * ((1 / 4 : ℝ) * ((2 ^ (n + 1 + 2) : ℝ) ^ 3 + 1)⁻¹ *
                Real.exp (-2 * η * (2 ^ (n + 1 + 1) : ℝ)))
              = (1 / 3 : ℝ) * (((2 ^ (n + 1 + 2) : ℝ) ^ 3 + 1)⁻¹ *
                  Real.exp (-2 * η * (2 ^ (n + 1 + 1) : ℝ))) := by ring
            _ ≤ 1 * (((2 ^ (n + 2) : ℝ) ^ 3)⁻¹ * Real.exp (-2 * η * (2 ^ (n + 1) : ℝ))) := by
                gcongr; norm_num
            _ = ((2 ^ (n + 2) : ℝ) ^ 3)⁻¹ * Real.exp (-2 * η * (2 ^ (n + 1) : ℝ)) := one_mul _
        have hq1_pos : (0 : ℝ) < (q (n + 1) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by norm_num))
        calc (q (n + 1) : ℝ) ^ 3 * Real.exp (η * (q n : ℝ)) *
              ‖JacobiOperator.jacobiOperator a b - JacobiOperator.jacobiOperator (aPer n) (bPer n)‖
            ≤ (q (n + 1) : ℝ) ^ 3 * Real.exp (η * (q n : ℝ)) *
                (((q (n + 1) : ℝ) ^ 3)⁻¹ * Real.exp (-2 * η * (q n : ℝ))) :=
              mul_le_mul_of_nonneg_left (hJ_le.trans (hb_diff.trans hd_le)) (by positivity)
          _ = ((q (n + 1) : ℝ) ^ 3 * ((q (n + 1) : ℝ) ^ 3)⁻¹) *
                (Real.exp (η * (q n : ℝ)) * Real.exp (-2 * η * (q n : ℝ))) := by ring
          _ = Real.exp (-η * (q n : ℝ)) := by
              rw [mul_inv_cancel₀ (pow_ne_zero 3 hq1_pos.ne'), one_mul, ← Real.exp_add]
              congr 1; ring
      have hq_lim : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop atTop :=
        tendsto_atTop_mono (fun n ↦ by
          exact_mod_cast (Nat.le_succ n).trans (Nat.lt_two_pow_self (n := n + 1)).le)
          tendsto_natCast_atTop_atTop
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) hq_lim))
        (fun _ ↦ by positivity) hnorm_le
  have hbal_res := isStrongBallistic_of_gt_seven_c1Last hR hη hEC
  have hϕ_sch : inDiscreteSchwartz ϕ := by
    rw [inDiscreteSchwartz_iff]
    intro p _
    refine summable_of_ne_finset_zero (s := {(0 : ℤ)}) fun m hm ↦ ?_
    simp [ϕ, (by simpa using hm : m ≠ 0)]
  have hϕ_ne : ϕ ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun ψ : L2Z ↦ ψ 0) h0; simp [ϕ] at hval
  exact ⟨a, b, ϕ, hnot_per, hR, hEC, hbal_res.1, hϕ_sch, hϕ_ne,
    (hbal_res.2 ϕ hϕ_sch hϕ_ne 2 (by norm_num)).1⟩

end Papers.arxiv_2509_16787
