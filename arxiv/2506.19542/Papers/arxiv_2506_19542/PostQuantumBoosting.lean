module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoyuki Morimae, Yuki Shirakawa, Takashi
   Yamakawa, "From Worst-Case Hardness of $\mathsf{NP}$ to Quantum Cryptography via Quantum
   Indistinguishability Obfuscation", arXiv:2506.19542, https://arxiv.org/abs/2506.19542, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2026.143. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19542.PostQuantumBoostingLearner
import CslibFrontier.Crypto.Computational.Pseudoentropy.Boosting.Clipped
import CslibFrontier.Crypto.Computational.Pseudoentropy.Boosting.Progress
import CslibFrontier.Languages.Probabilistic.Notation
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Post-Quantum Holenstein Hard-Core Boosting and Dense Masks

This module completes the post-quantum Holenstein hard-core boosting proof using the weak-learner
guarantee from `PostQuantumBoostingLearner.lean`, establishing
`PQHasGap.eventually_exists_indexed_mask`: every uniformly efficient polynomial-size family of
`ClassicalQPT` sequence tests eventually admits dense dyadic soft masks with an explicit
inverse-polynomial minimum positive weight and small distinguishing advantage.

## Main definitions

* `Papers.arxiv_2506_19542.BoostSpec.GoodState`: clocked boosting round invariant tracking
  either early majority stopping or shifted-density + potential decrease.

## Main results

* `Papers.arxiv_2506_19542.BoostSpec.roundPMF_failure_le`: single-round invariant failure bound.
* `Papers.arxiv_2506_19542.BoostSpec.finish_model_error_le`: final clipped-predictor error bound.
* `Papers.arxiv_2506_19542.PQHasGap.eventually_exists_indexed_mask`: main post-quantum dense-mask
  theorem for uniformly efficient families of `ClassicalQPT` sequence distinguishers.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Quantum Cslib.Probability Cslib.Probability.PMF Cslib.Crypto ProbComp
open Cslib.Crypto.Pseudoentropy Cslib.Crypto.Pseudoentropy.Boosting BitString
open Turing.MultiTapeTM Filter
open scoped NNReal BigOperators

namespace BoostSpec

variable (S : BoostSpec)

/-! ### Round Invariant and Full Training + Finishing Error Bound -/

/-- Loop invariant after `r` boosting rounds: either stopped early with majority error `≤ 7δ/16`,
or still active with shifted density `≥ δ` and amortized potential decrease `r * 5γδ²/64`. -/
def GoodState (n i : ℕ) [Fintype (S.pair.Observation n)] (r : ℕ) (st : BoostState) : Prop :=
  let rate : ℝ := 1 / (S.invRate n : ℝ)
  let δ : ℝ := (S.numerator n i : ℝ) / S.D n
  let γ : ℝ := rate / δ
  st.1.length ≤ r ∧
    if st.2.2 then
      (((ProbComp.eval (S.pair.sample n)).bind fun xb =>
        (S.evalVotesPMF n i st.1 xb.1).map fun votes =>
          decide (listStrictMajority votes ≠ xb.2)) true).toReal ≤ 7 * δ / 16
    else
      δ ≤ density (S.pair.joint n) rate (fun x => S.shiftedMargin n i st x - 1) ∧
      averagePotential (S.pair.joint n) rate (S.shiftedMargin n i st) ≤
        1 / (2 * rate) + δ * (st.2.1 : ℝ) - (r : ℝ) * (5 * γ * δ ^ 2 / 64)

/-- The initial empty boosting state satisfies `GoodState` at round `0`. -/
theorem goodState_zero (n i : ℕ) [Fintype (S.pair.Observation n)]
    (hnum_le : S.numerator n i ≤ S.D n) :
    S.GoodState n i 0 ([], (0, false)) := by
  dsimp only [GoodState]
  have hD_pos : (0 : ℝ) < S.D n := Nat.cast_pos.mpr (S.D_pos n)
  have hδ_le : (S.numerator n i : ℝ) / S.D n ≤ 1 :=
    (div_le_one hD_pos).mpr (Nat.cast_le.mpr hnum_le)
  have hrate_nn : (0 : ℝ) ≤ 1 / (S.invRate n : ℝ) := by positivity
  refine ⟨le_rfl, ?_⟩
  have hsm0 : S.shiftedMargin n i ([], (0, false)) = fun _ => 0 :=
    funext fun x => by simp [shiftedMargin_eq, stateMargin_nil]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_mul, mul_zero, add_zero, sub_zero]
  rw [hsm0]
  refine ⟨?_, by rw [averagePotential_zero]⟩
  have h1 : density (S.pair.joint n) (1 / (S.invRate n : ℝ)) (fun _ => 0) ≤
      density (S.pair.joint n) (1 / (S.invRate n : ℝ)) (fun _ => (-1 : ℝ)) :=
    density_antitone (S.pair.joint n) hrate_nn (fun _ => by norm_num)
  rw [density_zero] at h1
  simpa only [zero_sub] using hδ_le.trans h1

/-- One round preserves `GoodState` except with probability `(3 + poolSize n) * (1/2)^n`. -/
theorem roundPMF_failure_le (n i : ℕ) [Fintype (S.pair.Observation n)]
    (hnum_pos : 0 < S.numerator n i) (hnum_le : S.numerator n i ≤ S.D n)
    (hno_mask : ∀ mask : S.pair.Observation n × Bool → ProbComp Bool,
      (S.numerator n i : ℝ) / S.D n ≤ Pr[S.pair.latentSample n >>= mask] →
      (∀ value, 0 < Pr[mask value] →
        1 / (dyadicSize (S.invEps n) : ℝ) ≤ Pr[mask value]) →
      (dyadicSize (S.count n) : ℝ) / S.inverseGap n ≤
        (Game.advantage
          ((ProbComp.eval (OracleComp.replicate (S.count n) (S.pair.sample n))).bind fun s =>
            S.test.evalBit (encPair encNI encLabeledSamples ((n, i), s)))
          ((ProbComp.eval (OracleComp.replicate (S.count n) (maskedSample (S.pair.latentSample n)
            (fun value => S.pair.encode n value.1) Prod.snd mask))).bind fun s =>
            S.test.evalBit (encPair encNI encLabeledSamples ((n, i), s))) : ℝ))
    {r : ℕ} (hr : r < S.clock n) {st : BoostState} (hst : S.GoodState n i r st) :
    ((S.roundPMF n i st).toOuterMeasure {st' | ¬ S.GoodState n i (r + 1) st'}).toReal ≤
      (3 + (S.poolSize n : ℝ)) * (1 / 2 : ℝ) ^ n := by
  set rate : ℝ := 1 / (S.invRate n : ℝ)
  set δ : ℝ := (S.numerator n i : ℝ) / S.D n
  set γ : ℝ := rate / δ
  have hD_pos : (0 : ℝ) < S.D n := Nat.cast_pos.mpr (S.D_pos n)
  have hG_pos : (0 : ℝ) < S.inverseGap n := Nat.cast_pos.mpr (S.hgap_pos n)
  have hR_pos : (0 : ℝ) < S.invRate n := Nat.cast_pos.mpr (S.invRate_pos n)
  have hE_pos : (0 : ℝ) < S.invEps n := Nat.cast_pos.mpr (S.invEps_pos n)
  have hδ_ge : 1 / (S.D n : ℝ) ≤ δ :=
    div_le_div_of_nonneg_right (by exact_mod_cast hnum_pos) hD_pos.le
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ_ge
  have hδ_le : δ ≤ 1 := (div_le_one hD_pos).mpr (Nat.cast_le.mpr hnum_le)
  have hrate_pos : 0 < rate := by positivity
  have hrate_le_half : rate ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ S.invRate n := Nat.cast_le.mpr (two_le_dyadicSize _)
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2
  have hγ_pos : 0 < γ := div_pos hrate_pos hδ_pos
  have hγδ : γ * δ = rate := div_mul_cancel₀ rate hδ_pos.ne'
  rw [roundPMF_eq]
  cases hsp : st.2.2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hlen_r, hdens_m1, hpot⟩ :=
      show st.1.length ≤ r ∧
        δ ≤ density (S.pair.joint n) rate (fun x => S.shiftedMargin n i st x - 1) ∧
        averagePotential (S.pair.joint n) rate (S.shiftedMargin n i st) ≤
          1 / (2 * rate) + δ * (st.2.1 : ℝ) - (r : ℝ) * (5 * γ * δ ^ 2 / 64) by
        simpa only [GoodState, hsp, Bool.false_eq_true, ↓reduceIte] using hst
    have hlen_cl : st.1.length ≤ S.clock n := hlen_r.trans hr.le
    have h2eps_shift : 2 / (S.invEps n : ℝ) ≤ δ / (128 * S.invRate n) := by
      have h1 : 2 / (S.invEps n : ℝ) ≤ 1 / (128 * S.invRate n * S.D n) := by
        rw [div_le_div_iff₀ hE_pos (by positivity)]
        have hinvE : (S.invEps n : ℝ) =
            1024 * ((S.count n : ℝ) + 1) * S.inverseGap n * S.invRate n * (S.D n : ℝ) ^ 2 := by
          rw [invEps_eq]; push_cast; ring
        have hge : (1 : ℝ) ≤ ((S.count n : ℝ) + 1) * S.inverseGap n * S.D n := by
          have ha : 1 ≤ S.count n + 1 := Nat.succ_pos _
          have hb : 1 ≤ S.inverseGap n := S.hgap_pos n
          have hc : 1 ≤ S.D n := S.D_pos n
          exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
        rw [hinvE]; nlinarith
      calc 2 / (S.invEps n : ℝ)
          ≤ 1 / (128 * S.invRate n * S.D n) := h1
        _ = (1 / S.D n) / (128 * S.invRate n) := by ring
        _ ≤ δ / (128 * S.invRate n) := div_le_div_of_nonneg_right hδ_ge (by positivity)
    have hshift_err :
        ((S.shiftTestPMF n i st).toOuterMeasure
          {shift | ¬ if shift then
            density (S.pair.joint n) rate (S.shiftedMargin n i st) ≤ δ * (1 + rate / 16)
          else δ ≤ density (S.pair.joint n) rate (S.shiftedMargin n i st)}).toReal ≤
        (1 / 2 : ℝ) ^ n := by
      have htol := pmfTestProbLT_error_pow_of_bounds n (64 * S.invRate n * S.D n)
        (S.numerator n i * (32 * S.invRate n + 1)) (32 * S.invRate n * S.D n)
        (Nat.mul_pos (Nat.mul_pos (by decide) (S.invRate_pos n)) (S.D_pos n))
        (Nat.mul_pos (Nat.mul_pos (by decide) (S.invRate_pos n)) (S.D_pos n))
        ((ProbComp.eval (S.pair.sample n)).bind fun xb => S.approxMaskPMF n i st xb)
        (lower := δ + δ / (64 * S.invRate n))
        (upper := δ + 3 * δ / (64 * S.invRate n))
        (by
          have hfrac :
              ((S.numerator n i * (32 * S.invRate n + 1) : ℕ) : ℝ) /
                ((32 * S.invRate n * S.D n : ℕ) : ℝ) =
              δ + δ / (32 * S.invRate n) := by
            dsimp only [δ]; push_cast; field_simp
          have hstep : 1 / ((64 * S.invRate n * S.D n : ℕ) : ℝ) ≤ δ / (64 * S.invRate n) := by
            push_cast
            calc 1 / (64 * (S.invRate n : ℝ) * S.D n)
                = (1 / S.D n) / (64 * S.invRate n) := by ring
              _ ≤ δ / (64 * S.invRate n) := div_le_div_of_nonneg_right hδ_ge (by positivity)
          have h2 : δ / (32 * (S.invRate n : ℝ)) = 2 * (δ / (64 * S.invRate n)) := by ring
          rw [hfrac, h2]; linarith)
        (by
          have hfrac :
              ((S.numerator n i * (32 * S.invRate n + 1) : ℕ) : ℝ) /
                ((32 * S.invRate n * S.D n : ℕ) : ℝ) =
              δ + δ / (32 * S.invRate n) := by
            dsimp only [δ]; push_cast; field_simp
          have hstep : 1 / ((64 * S.invRate n * S.D n : ℕ) : ℝ) ≤ δ / (64 * S.invRate n) := by
            push_cast
            calc 1 / (64 * (S.invRate n : ℝ) * S.D n)
                = (1 / S.D n) / (64 * S.invRate n) := by ring
              _ ≤ δ / (64 * S.invRate n) := div_le_div_of_nonneg_right hδ_ge (by positivity)
          have h2 : δ / (32 * (S.invRate n : ℝ)) = 2 * (δ / (64 * S.invRate n)) := by ring
          have h3 : 3 * δ / (64 * (S.invRate n : ℝ)) = 3 * (δ / (64 * S.invRate n)) := by ring
          rw [hfrac, h2, h3]; linarith)
      refine le_trans ?_ htol
      refine Probability.PMF.toOuterMeasure_toReal_mono _ fun shift hbad hok => ?_
      apply hbad
      have hclose := abs_le.mp (S.approxMask_density_abs_sub_le n i hlen_cl)
      change -(2 / (S.invEps n : ℝ)) ≤ _ - density (S.pair.joint n) rate (S.shiftedMargin n i st) ∧
        _ - density (S.pair.joint n) rate (S.shiftedMargin n i st) ≤ 2 / (S.invEps n : ℝ) at hclose
      have h128 : δ / (128 * (S.invRate n : ℝ)) = (δ / (64 * S.invRate n)) / 2 := by ring
      have hnn64 : 0 ≤ δ / (64 * (S.invRate n : ℝ)) := by positivity
      cases shift
      · simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
        linarith
      · simp only [↓reduceIte] at hok ⊢
        have hr16 : δ * (1 + rate / 16) = δ + 4 * (δ / (64 * S.invRate n)) := by
          dsimp only [rate]; field_simp; ring
        have h3 : 3 * δ / (64 * (S.invRate n : ℝ)) = 3 * (δ / (64 * S.invRate n)) := by ring
        rw [hr16]; rw [h3] at hok; linarith
    have hbind1 := Probability.PMF.toOuterMeasure_bind_failure_toReal_le
      (S.shiftTestPMF n i st)
      (fun shift =>
        (if shift then S.stopTestPMF n i st else PMF.pure false).bind fun stop =>
          if stop then PMF.pure (st.1, (st.2.1, true))
          else
            let s' := st.2.1 + if shift then 1 else 0
            (S.learnPMF n i (st.1, (s', false))).map fun code => (st.1 ++ [code], (s', false)))
      {shift | if shift then
        density (S.pair.joint n) rate (S.shiftedMargin n i st) ≤ δ * (1 + rate / 16)
      else δ ≤ density (S.pair.joint n) rate (S.shiftedMargin n i st)}
      {st' | ¬ S.GoodState n i (r + 1) st'}
      (error := (2 + (S.poolSize n : ℝ)) * (1 / 2 : ℝ) ^ n) (by positivity)
      (fun shift _ hshift => by
        simp only [Set.mem_ofPred_eq] at hshift
        cases shift
        · simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_bind, add_zero] at hshift ⊢
          have hst_eq : (st.1, (st.2.1, false)) = st := by
            rcases st with ⟨c, t, s⟩; cases hsp; rfl
          rw [hst_eq, PMF.toOuterMeasure_map_apply]
          have hl := S.learnPMF_correlation_failure_le n i hlen_cl hnum_pos hshift hno_mask
          refine le_trans ?_ (hl.trans (by
            have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
            linarith))
          refine Probability.PMF.toOuterMeasure_toReal_mono _ fun code hbad hcorr => ?_
          apply hbad
          change S.GoodState n i (r + 1) (st.1 ++ [code], (st.2.1, false))
          dsimp only [GoodState]
          refine ⟨by simp; omega, ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hsm_eq :
              S.shiftedMargin n i (st.1 ++ [code], (st.2.1, false)) =
              fun x => S.shiftedMargin n i st x + S.codeMargin n i code x := by
            funext x; simp only [shiftedMargin_eq, stateMargin_append_singleton]; ring
          rw [hsm_eq]
          refine ⟨?_, ?_⟩
          · exact hshift.trans (density_vote_shift_ge (S.pair.joint n) hrate_pos.le
              (S.shiftedMargin n i st) (S.codeMargin n i code)
              (fun x => (abs_le.mp (S.abs_codeMargin_le_one n i code x)).2))
          · have hprog := add_predictor_progress (S.pair.joint n) hγ_pos hδ_pos
              (S.shiftedMargin n i st) (S.codeMargin n i code)
              (S.abs_codeMargin_le_one n i code)
              (by simpa only [hγδ] using hshift) (by simpa only [hγδ] using hcorr)
            rw [hγδ] at hprog
            have hstep_le : 5 * γ * δ ^ 2 / 64 ≤ rate / 2 := by
              have hnn : 0 ≤ rate := hrate_pos.le
              rw [show 5 * γ * δ ^ 2 / 64 = 5 * (γ * δ) * δ / 64 by ring, hγδ]
              nlinarith
            push_cast
            change averagePotential (S.pair.joint n) rate
                (fun x => S.shiftedMargin n i st x + S.codeMargin n i code x) ≤
              1 / (2 * rate) + δ * (st.2.1 : ℝ) - ((r : ℝ) + 1) * (5 * γ * δ ^ 2 / 64)
            linarith
        · simp only [↓reduceIte] at hshift ⊢
          have h1eps_stop : 1 / (S.invEps n : ℝ) ≤ δ / 64 := by
            have h1 : 1 / (S.invEps n : ℝ) ≤ 1 / (64 * S.D n) := by
              rw [div_le_div_iff₀ hE_pos (by positivity)]
              have hinvE : (S.invEps n : ℝ) =
                  1024 * ((S.count n : ℝ) +
                    1) * S.inverseGap n * S.invRate n * (S.D n : ℝ) ^ 2 := by
                rw [invEps_eq]; push_cast; ring
              have hge : (1 : ℝ) ≤
                  ((S.count n : ℝ) + 1) * S.inverseGap n * S.invRate n * S.D n := by
                have ha : 1 ≤ S.count n + 1 := Nat.succ_pos _
                have hb : 1 ≤ S.inverseGap n := S.hgap_pos n
                have hc : 1 ≤ S.invRate n := S.invRate_pos n
                have hd : 1 ≤ S.D n := S.D_pos n
                exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc) hd
              rw [hinvE]; nlinarith
            calc 1 / (S.invEps n : ℝ) ≤ 1 / (64 * S.D n) := h1
              _ = (1 / S.D n) / 64 := by ring
              _ ≤ δ / 64 := div_le_div_of_nonneg_right hδ_ge (by norm_num)
          have hstop_err :
              ((S.stopTestPMF n i st).toOuterMeasure
                {stop | ¬ if stop then
                  (((ProbComp.eval (S.pair.sample n)).bind fun xb =>
                    (S.evalVotesPMF n i st.1 xb.1).map fun votes =>
                      decide (listStrictMajority votes ≠ xb.2)) true).toReal ≤ 7 * δ / 16
                else
                  3 * δ / 8 ≤ ((S.pair.joint n).toOuterMeasure
                    {x | S.shiftedMargin n i st x ≤ 1 / 8}).toReal}).toReal ≤
              (1 / 2 : ℝ) ^ n := by
            have htol := pmfTestProbLT_error_pow_of_bounds n (64 * S.D n)
              (13 * S.numerator n i) (32 * S.D n)
              (Nat.mul_pos (by decide) (S.D_pos n))
              (Nat.mul_pos (by decide) (S.D_pos n))
              ((ProbComp.eval (S.pair.sample n)).bind fun xb =>
                (S.evalVotesPMF n i st.1 xb.1).map fun votes =>
                  decide (listStrictMajority votes ≠ xb.2))
              (lower := 25 * δ / 64) (upper := 7 * δ / 16)
              (by
                have hfrac : ((13 * S.numerator n i : ℕ) : ℝ) / ((32 * S.D n : ℕ) : ℝ) =
                    13 * δ / 32 := by push_cast; ring
                have hstep : 1 / ((64 * S.D n : ℕ) : ℝ) ≤ δ / 64 := by
                  push_cast
                  calc 1 / (64 * (S.D n : ℝ)) = (1 / S.D n) / 64 := by ring
                    _ ≤ δ / 64 := div_le_div_of_nonneg_right hδ_ge (by norm_num)
                rw [hfrac]; linarith)
              (by
                have hfrac : ((13 * S.numerator n i : ℕ) : ℝ) / ((32 * S.D n : ℕ) : ℝ) =
                    13 * δ / 32 := by push_cast; ring
                have hstep : 1 / ((64 * S.D n : ℕ) : ℝ) ≤ δ / 64 := by
                  push_cast
                  calc 1 / (64 * (S.D n : ℝ)) = (1 / S.D n) / 64 := by ring
                    _ ≤ δ / 64 := div_le_div_of_nonneg_right hδ_ge (by norm_num)
                rw [hfrac]; linarith)
            refine le_trans ?_ htol
            refine Probability.PMF.toOuterMeasure_toReal_mono _ fun stop hbad hok => ?_
            apply hbad
            cases stop
            · simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
              linarith [S.empMajority_err_le_below_add n i hlen_cl]
            · simpa only [↓reduceIte] using hok
          have hbind2 := Probability.PMF.toOuterMeasure_bind_failure_toReal_le
            (S.stopTestPMF n i st)
            (fun stop =>
              if stop then PMF.pure (st.1, (st.2.1, true))
              else (S.learnPMF n i (st.1, (st.2.1 + 1, false))).map fun code =>
                (st.1 ++ [code], (st.2.1 + 1, false)))
            {stop | if stop then
              (((ProbComp.eval (S.pair.sample n)).bind fun xb =>
                (S.evalVotesPMF n i st.1 xb.1).map fun votes =>
                  decide (listStrictMajority votes ≠ xb.2)) true).toReal ≤ 7 * δ / 16
            else
              3 * δ / 8 ≤ ((S.pair.joint n).toOuterMeasure
                {x | S.shiftedMargin n i st x ≤ 1 / 8}).toReal}
            {st' | ¬ S.GoodState n i (r + 1) st'}
            (error := (1 + (S.poolSize n : ℝ)) * (1 / 2 : ℝ) ^ n) (by positivity)
            (fun stop _ hstop => by
              simp only [Set.mem_ofPred_eq] at hstop
              cases stop
              · simp only [Bool.false_eq_true, ↓reduceIte, PMF.toOuterMeasure_map_apply] at hstop ⊢
                let stShift : BoostState := (st.1, (st.2.1 + 1, false))
                have hsm_sh : S.shiftedMargin n i stShift =
                    fun x => S.shiftedMargin n i st x - 1 := by
                  funext x; simp only [stShift, shiftedMargin_eq, Nat.cast_add, Nat.cast_one]; ring
                have hdens_sh : δ ≤
                  density (S.pair.joint n) rate (S.shiftedMargin n i stShift) := by
                  rw [hsm_sh]; exact hdens_m1
                have hl := S.learnPMF_correlation_failure_le n i (st := stShift) hlen_cl
                  hnum_pos hdens_sh hno_mask
                refine le_trans ?_ hl
                refine Probability.PMF.toOuterMeasure_toReal_mono _ fun code hbad hcorr => ?_
                apply hbad
                change S.GoodState n i (r + 1) (st.1 ++ [code], (st.2.1 + 1, false))
                dsimp only [GoodState]
                refine ⟨by simp; omega, ?_⟩
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hsm_eq :
                    S.shiftedMargin n i (st.1 ++ [code], (st.2.1 + 1, false)) =
                    fun x => S.shiftedMargin n i stShift x + S.codeMargin n i code x := by
                  funext x
                  simp only [stShift, shiftedMargin_eq, stateMargin_append_singleton,
                    Nat.cast_add, Nat.cast_one]
                  ring
                rw [hsm_eq]
                refine ⟨?_, ?_⟩
                · exact hdens_sh.trans (density_vote_shift_ge (S.pair.joint n) hrate_pos.le
                    (S.shiftedMargin n i stShift) (S.codeMargin n i code)
                    (fun x => (abs_le.mp (S.abs_codeMargin_le_one n i code x)).2))
                · have hsh_prog := shift_progress_eighth (S.pair.joint n) hγ_pos hδ_pos
                    (by simpa only [hγδ] using hrate_le_half) (S.shiftedMargin n i st)
                    (by simpa only [hγδ] using hshift) hstop
                  rw [hγδ] at hsh_prog
                  have hadd := add_predictor_progress (S.pair.joint n) hγ_pos hδ_pos
                    (S.shiftedMargin n i stShift) (S.codeMargin n i code)
                    (S.abs_codeMargin_le_one n i code)
                    (by simpa only [hγδ] using hdens_sh) (by simpa only [hγδ] using hcorr)
                  rw [hγδ] at hadd
                  have hsh_eq_pot :
                      averagePotential (S.pair.joint n) rate (S.shiftedMargin n i stShift) =
                      averagePotential (S.pair.joint n) rate (fun x => S.shiftedMargin n i st x -
                        1) :=
                    by rw [hsm_sh]
                  push_cast
                  change averagePotential (S.pair.joint n) rate
                      (fun x => S.shiftedMargin n i stShift x + S.codeMargin n i code x) ≤
                    1 / (2 * rate) + δ * ((st.2.1 : ℝ) + 1) - ((r : ℝ) + 1) * (5 * γ * δ ^ 2 / 64)
                  linarith
              · simp only [↓reduceIte, PMF.toOuterMeasure_pure_apply] at hstop ⊢
                have hgs : S.GoodState n i (r + 1) (st.1, (st.2.1, true)) := by
                  dsimp only [GoodState]
                  refine ⟨by omega, ?_⟩
                  simpa only [↓reduceIte] using hstop
                simp only [Set.mem_ofPred_eq, hgs, not_true_eq_false, ↓reduceIte,
                  ENNReal.toReal_zero]
                positivity)
          simp only [Set.compl_ofPred] at hbind2
          linarith)
    simp only [Set.compl_ofPred] at hbind1
    linarith
  · simp only [↓reduceIte, PMF.toOuterMeasure_pure_apply]
    obtain ⟨hlen_r, hmaj⟩ := by simpa only [GoodState, hsp, ↓reduceIte] using hst
    have hgs : S.GoodState n i (r + 1) st := by
      dsimp only [GoodState]
      refine ⟨by omega, ?_⟩
      simpa only [hsp, ↓reduceIte] using hmaj
    simp only [Set.mem_ofPred_eq, hgs, not_true_eq_false, ↓reduceIte, ENNReal.toReal_zero]
    positivity

/-- For any state satisfying `GoodState n i (S.clock n) st`, `finishPMF` + `modelPredictPMF`
achieves prediction error at most `δ / 2 - (1 / 32) * rate * δ ^ 2 + (invPrec + 1) * (1/2)^n`. -/
theorem finish_model_error_le (n i : ℕ) [Fintype (S.pair.Observation n)]
    (hnum_pos : 0 < S.numerator n i) (hnum_le : S.numerator n i ≤ S.D n)
    {st : BoostState} (hst : S.GoodState n i (S.clock n) st) :
    let rate : ℝ := 1 / (S.invRate n : ℝ)
    let δ : ℝ := (S.numerator n i : ℝ) / S.D n
    (((ProbComp.eval (S.pair.sample n)).bind fun xb =>
      ((S.finishPMF n i st).bind fun model => S.modelPredictPMF n i model xb.1).map
        fun b => b == xb.2) false).toReal ≤
      δ / 2 - rate * δ ^ 2 / 32 + ((S.invPrec n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n := by
  intro rate δ
  have hD_pos : (0 : ℝ) < S.D n := Nat.cast_pos.mpr (S.D_pos n)
  have hR_pos : (0 : ℝ) < S.invRate n := Nat.cast_pos.mpr (S.invRate_pos n)
  have hP_pos : (0 : ℝ) < S.invPrec n := Nat.cast_pos.mpr (S.invPrec_pos n)
  have hE_pos : (0 : ℝ) < S.invEps n := Nat.cast_pos.mpr (S.invEps_pos n)
  have hδ_ge : 1 / (S.D n : ℝ) ≤ δ :=
    div_le_div_of_nonneg_right (by exact_mod_cast hnum_pos) hD_pos.le
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ_ge
  have hδ_le : δ ≤ 1 := (div_le_one hD_pos).mpr (Nat.cast_le.mpr hnum_le)
  have hrate_pos : 0 < rate := by positivity
  have hrate_le_one : rate ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast (S.invRate_pos n).nat_succ_le) hR_pos.le
  rw [finishPMF_eq]
  cases hsp : st.2.2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hlen, -, hpot⟩ := by
      simpa only [GoodState, hsp, Bool.false_eq_true, ↓reduceIte] using hst
    let γ : ℝ := rate / δ
    have hγδ : γ * δ = rate := div_mul_cancel₀ rate hδ_pos.ne'
    let budget : ℝ := (S.clock n : ℝ) * (5 * γ * δ ^ 2 / 64)
    have hclock_pos : (0 : ℝ) < S.clock n := Nat.cast_pos.mpr (S.clock_pos n)
    have hclock_rate : (S.clock n : ℝ) * (γ * δ ^ 2) ≥ 7 * (S.invRate n : ℝ) := by
      have hcl : (S.clock n : ℝ) = 7 * (S.invRate n : ℝ) ^ 2 * S.D n := by
        rw [clock_eq]; push_cast; ring
      have h1 : (S.clock n : ℝ) * (γ * δ ^ 2) = 7 * (S.invRate n : ℝ) * (S.D n * δ) := by
        rw [hcl, show γ * δ ^ 2 = (γ * δ) * δ by ring, hγδ]; dsimp only [rate]; field_simp
      have hDδ : (1 : ℝ) ≤ S.D n * δ := by
        dsimp only [δ]; rw [mul_div_cancel₀ _ hD_pos.ne']; exact_mod_cast hnum_pos
      rw [h1]; nlinarith
    have hbudget_ge_pot : 1 / (2 * rate) ≤ budget := by
      have hinv : 1 / (2 * rate) = (S.invRate n : ℝ) / 2 := by dsimp only [rate]; field_simp
      dsimp only [budget]
      rw [hinv]; linarith
    have hbudget_ge_one : 1 ≤ budget := by
      have hR2 : (2 : ℝ) ≤ S.invRate n := Nat.cast_le.mpr (two_le_dyadicSize _)
      have hinv : 1 / (2 * rate) = (S.invRate n : ℝ) / 2 := by dsimp only [rate]; field_simp
      linarith
    have hdense : ∀ softSet : S.pair.Observation n × Bool → ℝ,
        (∀ x, softSet x ∈ Set.Icc 0 1) →
        δ ≤ (∑ x, (S.pair.joint n x).toReal * softSet x) →
        (∑ x, (S.pair.joint n x).toReal * softSet x) * budget ≤
          ∑ x, (S.pair.joint n x).toReal * (softSet x * S.stateMargin n i st.1 x) :=
      fun softSet hsoft hmass =>
        dense_margin_of_budget (S.pair.joint n) hrate_pos (Nat.cast_nonneg _)
          (S.stateMargin n i st.1) softSet hsoft hmass hbudget_ge_pot hpot
    obtain ⟨slopeNum, hslope_le, hclip_err⟩ := exists_dyadic_clippedError_le (S.pair.joint n)
      (S.stateMargin n i st.1) (S.precBound n) hδ_pos hδ_le hbudget_ge_one
      (fun x => (S.abs_stateMargin_le n i st.1 x).trans (Nat.cast_le.mpr hlen)) hdense
    change slopeNum ≤ S.invPrec n at hslope_le
    change clippedError (S.pair.joint n) (S.stateMargin n i st.1)
      ((slopeNum : ℝ) / S.invPrec n) ≤
      δ / 2 - δ * budget / (2 * S.clock n) + S.clock n / (2 * S.invPrec n) at hclip_err
    let test (slope : ℕ) : PMF Bool :=
      (ProbComp.eval (S.pair.sample n)).bind fun xb =>
        (S.evalVotesPMF n i st.1 xb.1).bind fun votes =>
          (ProbComp.eval (clippedPredict (S.K n * S.invPrec n) (2 * slope) votes)).map
            fun b => b == xb.2
    have hlhs_eq :
        (((ProbComp.eval (S.pair.sample n)).bind fun xb =>
          (((pmfSelectBest (S.invPrec n +
            1) (S.slopeTrials n) test).map fun best => (st, best)).bind
            fun model => S.modelPredictPMF n i model xb.1).map fun b => b == xb.2) false).toReal =
        (((pmfSelectBest (S.invPrec n + 1) (S.slopeTrials n) test).bind test) false).toReal := by
      congr 1
      have h1 :
          ((ProbComp.eval (S.pair.sample n)).bind fun xb =>
            (((pmfSelectBest (S.invPrec n + 1) (S.slopeTrials n) test).map fun best =>
                (st, best)).bind fun model => S.modelPredictPMF n i model xb.1).map
              fun b => b == xb.2) =
          (ProbComp.eval (S.pair.sample n)).bind fun xb =>
            (pmfSelectBest (S.invPrec n + 1) (S.slopeTrials n) test).bind fun slope =>
              (S.evalVotesPMF n i st.1 xb.1).bind fun votes =>
                (ProbComp.eval (clippedPredict (S.K n * S.invPrec n) (2 * slope) votes)).map
                  fun b => b == xb.2 := by
        congr 1; funext xb
        rw [PMF.bind_map, PMF.map_bind]
        congr 1; funext slope
        simp only [Function.comp_apply, modelPredictPMF_eq, hsp, Bool.false_eq_true, ↓reduceIte,
          PMF.map_bind]
      rw [h1, PMF.bind_comm]
    rw [hlhs_eq]
    have hsel := pmfSelectBest_test_error_le (S.invPrec n + 1) n
      (512 * S.invRate n * S.D n ^ 2)
      (Nat.mul_pos (Nat.mul_pos (by decide) (S.invRate_pos n)) (Nat.pow_pos (S.D_pos n)))
      test slopeNum (Nat.lt_succ_of_le hslope_le)
    have htest_le :
        (test slopeNum false).toReal ≤
          clippedError (S.pair.joint n) (S.stateMargin n i st.1) ((slopeNum : ℝ) / S.invPrec n) +
            2 / (S.invEps n : ℝ) := by
      dsimp only [test]
      rw [S.pair.eval_sample, PMF.bind_map, Probability.PMF.bind_apply_toReal]
      dsimp only [clippedError, Function.comp_apply]
      have hpt (x : S.pair.Observation n × Bool) :
          (((S.evalVotesPMF n i st.1 (S.pair.encode n x.1)).bind fun votes =>
            (ProbComp.eval (clippedPredict (S.K n * S.invPrec n) (2 * slopeNum) votes)).map
              fun b => b == x.2) false).toReal ≤
          (1 - clippedProbability ((slopeNum : ℝ) / S.invPrec n) (S.stateMargin n i st.1 x)) +
            2 / (S.invEps n : ℝ) := by
        have heq_f :
            ((S.evalVotesPMF n i st.1 (S.pair.encode n x.1)).bind fun votes =>
              (ProbComp.eval (clippedPredict (S.K n * S.invPrec n) (2 * slopeNum) votes)).map
                fun b => b == x.2) false =
            ((S.evalVotesPMF n i st.1 (S.pair.encode n x.1)).bind fun votes =>
              ProbComp.eval (clippedPredict (S.K n * S.invPrec n) (2 * slopeNum) votes)) (!x.2)
                := by
          rw [PMF.bind_apply, PMF.bind_apply]
          refine tsum_congr fun votes => congrArg _ ?_
          rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
          cases x.2 <;> simp
        rw [heq_f]
        linarith [(abs_le.mp (S.clippedPredict_abs_sub_le n i hlen hslope_le x)).2]
      calc ∑ x : S.pair.Observation n × Bool,
            (S.pair.joint n x).toReal *
              (((S.evalVotesPMF n i st.1 (S.pair.encode n x.1)).bind fun votes =>
                (ProbComp.eval (clippedPredict (S.K n * S.invPrec n) (2 * slopeNum) votes)).map
                  fun b => b == x.2) false).toReal
          ≤ ∑ x : S.pair.Observation n × Bool,
            (S.pair.joint n x).toReal *
              ((1 - clippedProbability ((slopeNum : ℝ) / S.invPrec n) (S.stateMargin n i st.1 x)) +
                2 / (S.invEps n : ℝ)) :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) ENNReal.toReal_nonneg
        _ = _ := by simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal, one_mul]
    have hgain : δ * budget / (2 * S.clock n) = 5 * rate * δ ^ 2 / 128 := by
      dsimp only [budget]
      rw [show δ * ((S.clock n : ℝ) * (5 * γ * δ ^ 2 / 64)) / (2 * S.clock n) =
        ((S.clock n : ℝ) / S.clock n) * (5 * (γ * δ) * δ ^ 2 / 128) by ring,
        div_self hclock_pos.ne', one_mul, hγδ]
    have hround : (S.clock n : ℝ) / (2 * S.invPrec n) ≤ rate * δ ^ 2 / 512 := by
      have hP_ge : (256 * S.clock n * S.invRate n * S.D n ^ 2 : ℝ) ≤ S.invPrec n := by
        simpa only [invPrec_eq, precBound_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
          (Nat.cast_le (α := ℝ)).mpr (lt_dyadicSize (S.precBound n)).le
      have h1 : (S.clock n : ℝ) / (2 * S.invPrec n) ≤ 1 / (512 * S.invRate n * S.D n ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hδ2 : 1 / (S.D n : ℝ) ^ 2 ≤ δ ^ 2 := by
        have h := mul_self_le_mul_self (by positivity) hδ_ge
        simpa only [sq, one_div_mul_one_div] using h
      calc (S.clock n : ℝ) / (2 * S.invPrec n)
          ≤ 1 / (512 * S.invRate n * S.D n ^ 2) := h1
        _ = rate * (1 / (S.D n : ℝ) ^ 2) / 512 := by dsimp only [rate]; ring
        _ ≤ rate * δ ^ 2 / 512 := by gcongr
    have heps_le : 2 / (S.invEps n : ℝ) ≤ rate * δ ^ 2 / 512 := by
      have h1 : 2 / (S.invEps n : ℝ) ≤ 1 / (512 * S.invRate n * S.D n ^ 2) := by
        rw [div_le_div_iff₀ hE_pos (by positivity)]
        have hinvE : (S.invEps n : ℝ) =
            1024 * ((S.count n : ℝ) + 1) * S.inverseGap n * S.invRate n * (S.D n : ℝ) ^ 2 := by
          rw [invEps_eq]; push_cast; ring
        have hge : (1 : ℝ) ≤ ((S.count n : ℝ) + 1) * S.inverseGap n := by
          exact_mod_cast Nat.mul_le_mul (Nat.succ_pos _) (S.hgap_pos n)
        rw [hinvE]; nlinarith [show (0 : ℝ) ≤ S.invRate n * (S.D n : ℝ) ^ 2 by positivity]
      have hδ2 : 1 / (S.D n : ℝ) ^ 2 ≤ δ ^ 2 := by
        have h := mul_self_le_mul_self (by positivity) hδ_ge
        simpa only [sq, one_div_mul_one_div] using h
      calc 2 / (S.invEps n : ℝ)
          ≤ 1 / (512 * S.invRate n * S.D n ^ 2) := h1
        _ = rate * (1 / (S.D n : ℝ) ^ 2) / 512 := by dsimp only [rate]; ring
        _ ≤ rate * δ ^ 2 / 512 := by gcongr
    have htol_le : 2 / ((512 * S.invRate n * S.D n ^ 2 : ℕ) : ℝ) ≤ rate * δ ^ 2 / 256 := by
      have hδ2 : 1 / (S.D n : ℝ) ^ 2 ≤ δ ^ 2 := by
        have h := mul_self_le_mul_self (by positivity) hδ_ge
        simpa only [sq, one_div_mul_one_div] using h
      push_cast
      calc 2 / (512 * (S.invRate n : ℝ) * (S.D n : ℝ) ^ 2)
          = rate * (1 / (S.D n : ℝ) ^ 2) / 256 := by dsimp only [rate]; ring
        _ ≤ rate * δ ^ 2 / 256 := by gcongr
    have hsel' :
        (((pmfSelectBest (S.invPrec n + 1) (S.slopeTrials n) test).bind test) false).toReal ≤
        (test slopeNum false).toReal + 2 / ((512 * S.invRate n * S.D n ^ 2 : ℕ) : ℝ) +
          ((S.invPrec n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n := by
      simpa only [slopeTrials_eq] using hsel
    linarith
  · simp only [hsp, ↓reduceIte, PMF.pure_bind, modelPredictPMF_eq]
    obtain ⟨-, hmaj⟩ := by simpa only [GoodState, hsp, ↓reduceIte] using hst
    have heq_err :
        ((ProbComp.eval (S.pair.sample n)).bind fun xb =>
          ((S.evalVotesPMF n i st.1 xb.1).bind fun votes =>
            PMF.pure (listStrictMajority votes)).map fun b => b == xb.2) false =
        ((ProbComp.eval (S.pair.sample n)).bind fun xb =>
          (S.evalVotesPMF n i st.1 xb.1).map fun votes =>
            decide (listStrictMajority votes ≠ xb.2)) true := by
      rw [PMF.bind_apply, PMF.bind_apply]
      refine tsum_congr fun xb => congrArg _ ?_
      rw [PMF.map_bind, PMF.bind_apply, PMF.map_apply]
      refine tsum_congr fun votes => ?_
      rw [PMF.pure_map, PMF.pure_apply]
      cases listStrictMajority votes <;> cases xb.2 <;> simp
    rw [heq_err]
    have hterm1 : rate * δ ^ 2 / 32 ≤ δ / 16 := by
      have h1 : rate * δ ^ 2 ≤ 1 * δ := by
        nlinarith [mul_le_mul_of_nonneg_right hrate_le_one (sq_nonneg δ)]
      linarith
    have hterm2 : (0 : ℝ) ≤ ((S.invPrec n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n := by positivity
    linarith

end BoostSpec

/-! ### Main Post-Quantum Dense-Mask Theorem -/

/-- Every uniformly efficient polynomial-size family of `ClassicalQPT` sequence distinguishers
eventually admits dense dyadic soft masks with small distinguishing gap and an explicit
inverse-polynomial minimum positive-mass lower bound. -/
theorem PQHasGap.eventually_exists_indexed_mask {pair : SamplablePair} {gap : ℕ → ℝ}
    (hpair : PQHasGap pair gap) (test : ClassicalQPT)
    {candidates count densityBound inverseGap : ℕ → ℕ} {numerator : ℕ → ℕ → ℕ}
    (hcandidates : ComputableInPolyTime candidates encUnary encUnary)
    (hcount : ComputableInPolyTime count encUnary encUnary)
    (hnumerator : ComputableInPolyTime (fun input : ℕ × ℕ => numerator input.1 input.2)
      (encPair encUnary encUnary) encUnary)
    (hdensity : ComputableInPolyTime densityBound encUnary encUnary)
    (hinverseGap : ComputableInPolyTime inverseGap encUnary encUnary)
    (hgap : ∀ n, 0 < inverseGap n) :
    ∀ᶠ n in atTop, ∀ i < candidates n,
      0 < numerator n i → numerator n i ≤ dyadicSize (densityBound n) →
      (numerator n i : ℝ) / dyadicSize (densityBound n) ≤
        PMF.conditionalEntropy (pair.joint n) + gap n →
      ∃ mask : pair.Observation n × Bool → ProbComp Bool,
        (numerator n i : ℝ) / dyadicSize (densityBound n) ≤
          Pr[pair.latentSample n >>= mask] ∧
        (∀ value, 0 < Pr[mask value] →
          1 / (dyadicSize (1024 * (count n + 1) * inverseGap n *
            dyadicSize (8 * inverseGap n * dyadicSize (densityBound n)) *
            dyadicSize (densityBound n) ^ 2) : ℝ) ≤ Pr[mask value]) ∧
        (Game.advantage
          ((ProbComp.eval (OracleComp.replicate (count n) (pair.sample n))).bind fun samples =>
            test.evalBit (encPair encNI encLabeledSamples ((n, i), samples)))
          ((ProbComp.eval (OracleComp.replicate (count n) (maskedSample (pair.latentSample n)
            (fun value => pair.encode n value.1) Prod.snd mask))).bind fun samples =>
            test.evalBit (encPair encNI encLabeledSamples ((n, i), samples))) : ℝ) <
          (dyadicSize (count n) : ℝ) / inverseGap n := by
  classical
  let S : BoostSpec :=
    { pair := pair
      test := test
      count := count
      densityBound := densityBound
      inverseGap := inverseGap
      numerator := numerator
      hcount := hcount
      hnumerator := hnumerator
      hdensity := hdensity
      hinverseGap := hinverseGap
      hgap_pos := hgap }
  let invTol (n : ℕ) : ℕ := 128 * S.invRate n * S.D n ^ 2
  have hinvTol : ComputableInPolyTime invTol encUnary encUnary :=
    ((ComputableInPolyTime.const 128).unary_mul' S.polyTime_invRate).unary_mul'
      ((ComputableInPolyTime.unary_pow 2).comp S.polyTime_D)
  have hinvTol_pos (n : ℕ) : 0 < invTol n :=
    Nat.mul_pos (Nat.mul_pos (by decide) (S.invRate_pos n)) (Nat.pow_pos (S.D_pos n))
  have hhard := hpair.eventually_indexed_error_ge S.predictQPT hcandidates hinvTol hinvTol_pos
  let failCoeff (n : ℕ) : ℕ := S.clock n * (3 + S.poolSize n) + (S.invPrec n + 1)
  have hfail_pb : PolynomiallyBounded failCoeff :=
    (S.polyTime_clock.polynomiallyBounded.mul
      ((PolynomiallyBounded.const 3).add S.polyTime_poolSize.polynomiallyBounded)).add
      (S.polyTime_invPrec.polynomiallyBounded.add (.const 1))
  have hneg : Negligible (fun n =>
      (failCoeff n : ℝ≥0) * (invTol n : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n) :=
    ((negligible_geometric (ratio := (1 / 2 : ℝ≥0)) (by norm_num)).polynomiallyBounded_mul
      (hfail_pb.mul hinvTol.polynomiallyBounded)).congr (fun n => by push_cast; ring)
  have hsmall : ∀ᶠ n in atTop,
      (failCoeff n : ℝ) * (1 / 2 : ℝ) ^ n ≤ 1 / (invTol n : ℝ) := by
    have h0 := (negligible_iff_coe.mp hneg 0).eventually_le_const (by norm_num : (0 : ℝ) < 1)
    filter_upwards [h0] with n hn
    have ht : (0 : ℝ) < invTol n := Nat.cast_pos.mpr (hinvTol_pos n)
    rw [le_div_iff₀ ht]
    simp only [pow_zero, one_mul, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow,
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hn
    linarith
  filter_upwards [hhard, hsmall] with n hhard hsmall
  intro i hi hnum_pos hnum_le hthresh
  have : Fintype (pair.Observation n) := Fintype.ofFinite (pair.Observation n)
  by_contra hnone
  push Not at hnone
  have hno_mask : ∀ mask : S.pair.Observation n × Bool → ProbComp Bool,
      (S.numerator n i : ℝ) / S.D n ≤ Pr[S.pair.latentSample n >>= mask] →
      (∀ value, 0 < Pr[mask value] →
        1 / (dyadicSize (S.invEps n) : ℝ) ≤ Pr[mask value]) →
      (dyadicSize (S.count n) : ℝ) / S.inverseGap n ≤
        (Game.advantage
          ((ProbComp.eval (OracleComp.replicate (S.count n) (S.pair.sample n))).bind fun s =>
            S.test.evalBit (encPair encNI encLabeledSamples ((n, i), s)))
          ((ProbComp.eval (OracleComp.replicate (S.count n) (maskedSample (S.pair.latentSample n)
            (fun value => S.pair.encode n value.1) Prod.snd mask))).bind fun s =>
            S.test.evalBit (encPair encNI encLabeledSamples ((n, i), s))) : ℝ) :=
    fun mask hd hm => hnone mask hd hm
  have htrain_fail :
      ((S.trainPMF n i).toOuterMeasure {st | ¬ S.GoodState n i (S.clock n) st}).toReal ≤
        (S.clock n : ℝ) * ((3 + (S.poolSize n : ℝ)) * (1 / 2 : ℝ) ^ n) :=
    bindIterate_failure_toReal_le_mul (S.clock n) (S.roundPMF n i) ([], (0, false))
      (S.GoodState n i) (S.goodState_zero n i hnum_le) (by positivity)
      (fun r hr st hst => S.roundPMF_failure_le n i hnum_pos hnum_le hno_mask hr hst)
  set rate : ℝ := 1 / (S.invRate n : ℝ)
  set δ : ℝ := (S.numerator n i : ℝ) / S.D n
  have hD_pos : (0 : ℝ) < S.D n := Nat.cast_pos.mpr (S.D_pos n)
  have hR_pos : (0 : ℝ) < S.invRate n := Nat.cast_pos.mpr (S.invRate_pos n)
  have hδ_ge : 1 / (S.D n : ℝ) ≤ δ :=
    div_le_div_of_nonneg_right (by exact_mod_cast hnum_pos) hD_pos.le
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ_ge
  have hrate_pos : 0 < rate := by positivity
  have hδ2 : 1 / (S.D n : ℝ) ^ 2 ≤ δ ^ 2 := by
    have h := mul_self_le_mul_self (by positivity) hδ_ge
    simpa only [sq, one_div_mul_one_div] using h
  have hinvTol_le : (1 : ℝ) / invTol n ≤ rate * δ ^ 2 / 128 := by
    dsimp only [invTol]
    push_cast
    calc 1 / (128 * (S.invRate n : ℝ) * (S.D n : ℝ) ^ 2)
        = rate * (1 / (S.D n : ℝ) ^ 2) / 128 := by dsimp only [rate]; ring
      _ ≤ rate * δ ^ 2 / 128 := by gcongr
  have herr_upper :
      (((ProbComp.eval (pair.sample n)).bind fun xb =>
        (S.predictQPT.evalBit (encPair encNI encBits ((n, i), xb.1))).map
          fun b => b == xb.2) false).toReal ≤
        δ / 2 - rate * δ ^ 2 / 32 + (failCoeff n : ℝ) * (1 / 2 : ℝ) ^ n := by
    have hrew :
        ((ProbComp.eval (S.pair.sample n)).bind fun xb =>
          (S.predictQPT.evalBit (encPair encNI encBits ((n, i), xb.1))).map
            fun b => b == xb.2) =
        (S.trainPMF n i).bind fun st =>
          (ProbComp.eval (S.pair.sample n)).bind fun xb =>
            ((S.finishPMF n i st).bind fun model => S.modelPredictPMF n i model xb.1).map
              fun b => b == xb.2 := by
      have h1 :
          ((ProbComp.eval (S.pair.sample n)).bind fun xb =>
            (S.predictQPT.evalBit (encPair encNI encBits ((n, i), xb.1))).map
              fun b => b == xb.2) =
          (ProbComp.eval (S.pair.sample n)).bind fun xb =>
            (S.trainPMF n i).bind fun st =>
              ((S.finishPMF n i st).bind fun model => S.modelPredictPMF n i model xb.1).map
                fun b => b == xb.2 := by
        congr 1; funext xb
        rw [S.evalBit_predictQPT, BoostSpec.boostPredictPMF_eq, PMF.map_bind]
      rw [h1, PMF.bind_comm]
    change (((ProbComp.eval (S.pair.sample n)).bind fun xb =>
      (S.predictQPT.evalBit (encPair encNI encBits ((n, i), xb.1))).map
        fun b => b == xb.2) false).toReal ≤ _
    rw [hrew]
    have hbind := Probability.PMF.toOuterMeasure_bind_failure_toReal_le
      (S.trainPMF n i)
      (fun st => (ProbComp.eval (S.pair.sample n)).bind fun xb =>
        ((S.finishPMF n i st).bind fun model => S.modelPredictPMF n i model xb.1).map
          fun b => b == xb.2)
      {st | S.GoodState n i (S.clock n) st} {false}
      (error := δ / 2 - rate * δ ^ 2 / 32 + ((S.invPrec n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n)
      (by
        have hδ_le : δ ≤ 1 := (div_le_one hD_pos).mpr (Nat.cast_le.mpr hnum_le)
        have hrate_le : rate ≤ 1 :=
          div_le_one_of_le₀ (by exact_mod_cast (S.invRate_pos n).nat_succ_le) hR_pos.le
        have h1 : rate * δ ^ 2 / 32 ≤ δ / 2 := by
          nlinarith [mul_le_mul_of_nonneg_right hrate_le (sq_nonneg δ)]
        have h2 : (0 : ℝ) ≤ ((S.invPrec n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n := by positivity
        linarith)
      (fun st _ hst => by
        simpa only [PMF.toOuterMeasure_apply_singleton] using
          S.finish_model_error_le n i hnum_pos hnum_le hst)
    simp only [Set.compl_ofPred, PMF.toOuterMeasure_apply_singleton] at hbind
    have hcoeff :
        (failCoeff n : ℝ) * (1 / 2 : ℝ) ^ n =
        (S.clock n : ℝ) * ((3 + (S.poolSize n : ℝ)) * (1 / 2 : ℝ) ^ n) +
          ((S.invPrec n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n := by
      dsimp only [failCoeff]; push_cast; ring
    linarith
  have hhard_i :
      (PMF.conditionalEntropy (pair.joint n) + gap n) / 2 ≤
        (((ProbComp.eval (pair.sample n)).bind fun xb =>
          (S.predictQPT.evalBit (encPair encNI encBits ((n, i), xb.1))).map
            fun b => b == xb.2) false).toReal + 1 / (invTol n : ℝ) := hhard i hi
  have hthresh' : δ ≤ PMF.conditionalEntropy (pair.joint n) + gap n := hthresh
  have hrate_δ2_pos : 0 < rate * δ ^ 2 := mul_pos hrate_pos (sq_pos_of_pos hδ_pos)
  linarith

end Papers.arxiv_2506_19542
