module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Smayan Agarwal, Shobhit Singh, Aalok
   Thakkar, "Identity Testing for Stochastic Languages", arXiv:2508.03826v1,
   https://arxiv.org/abs/2508.03826v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Computability.PropertyTesting.Distribution.Basic
public import CslibFrontier.Computability.PropertyTesting.Distribution.IdentityReduction
public import CslibFrontier.Probability.IID
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2508_03826.Defs
public import Papers.arxiv_2508_03826.SRE
public import Papers.arxiv_2508_03826.TolerantL1
public import Papers.arxiv_2508_03826.Truncation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# `ℓ₁`-Identity Testing for Stochastic Languages

Formalization of Section 6 (`sec:testing`, `main.tex:625-727`) of Smayan Agarwal, Shobhit Singh,
and Aalok Thakkar, *Identity Testing for Stochastic Languages* (`arXiv:2508.03826`), including
disproofs of the zero-gap statement of `thm:correctness` and the tail `ℓ₁` bound at
`main.tex:716`, together with the general truncation-lifting theorem and two unconditional
concrete `ℓ₁` identity testers at confidence `0.8 = 4 / 5` on standard Lean axioms.

## Main definitions

- `Papers.arxiv_2508_03826.liftTruncTester`: lifts a finite-domain tester on `TruncDomain A θ`
  to an infinite-domain tester on `NonemptyWord A`.
- `Papers.arxiv_2508_03826.IsTolerantL1Tester` and `Papers.arxiv_2508_03826.IsExactL1Tester`:
  tolerant and exact `ℓ₁` identity tester specifications on `Stoch(A)`.
- `Papers.arxiv_2508_03826.majorityTester`: `2r`-trial majority confidence amplification.
- `Papers.arxiv_2508_03826.sreExactIdentityTester`: `O(√k / ε²)` exact `ℓ₁` identity tester
  wrapping `Cslib.DistributionTesting.identityTester`.
- `Papers.arxiv_2508_03826.sreTolerantIdentityTester`: `O(k / (ε² log k))` `(ε, 5ε / 3)`-tolerant
  `ℓ₁` identity tester wrapping `valiantL1Tester`.

## Main results

- `Papers.arxiv_2508_03826.no_zero_gap_l1_identity_tester_strict` and
  `Papers.arxiv_2508_03826.no_zero_gap_l1_identity_tester`: impossibility of zero-gap `ℓ₁`
  testing (`main.tex:632-633, 703-704`).
- `Papers.arxiv_2508_03826.tail_l1_exceeds_max_counterexample`: refutation of the tail `ℓ₁`
  bound `≤ max(P_{> θ}, Q_{> θ})` (`main.tex:716`).
- `Papers.arxiv_2508_03826.isTolerantL1Tester_liftTrunc`: general truncation-lifting theorem.
- `Papers.arxiv_2508_03826.sreExactIdentityTester_correct`: unconditional `O(√k / ε²)` exact
  identity testing for any SRE at confidence `0.8`.
- `Papers.arxiv_2508_03826.sreTolerantSamples_le` and
  `Papers.arxiv_2508_03826.sreTolerantIdentityTester_correct`: unconditional `(ε, 5ε / 3)`
  tolerant identity testing for any SRE at confidence `0.8` in `O(k / (ε² log k))` samples
  (`alg:l1-identity-tester`, `thm:correctness`).
-/

namespace Papers.arxiv_2508_03826

open scoped BigOperators ENNReal
open Cslib.DistributionTesting Cslib.Probability.PMF Filter Topology

public section

section ImpossibilityAndTailRefutation

variable {A : Type*}

private theorem abs_bind_true_sub_le_half_l1 {β : Type*} (μ ν : PMF β) (K : β → PMF Bool) :
    |((μ.bind K) true).toReal - ((ν.bind K) true).toReal| ≤
      (1 / 2 : ℝ) * ∑' x : β, |(μ x).toReal - (ν x).toReal| := by
  have hμ_summ : Summable (fun x ↦ (μ x).toReal) :=
    ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)
  have hν_summ : Summable (fun x ↦ (ν x).toReal) :=
    ENNReal.summable_toReal (by rw [ν.tsum_coe]; exact ENNReal.one_ne_top)
  have hμ_one : ∑' x, (μ x).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun x ↦ μ.apply_ne_top x), μ.tsum_coe, ENNReal.toReal_one]
  have hν_one : ∑' x, (ν x).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun x ↦ ν.apply_ne_top x), ν.tsum_coe, ENNReal.toReal_one]
  have hK_le : ∀ x, (K x true).toReal ≤ 1 := fun x ↦ by
    have hle : K x true ≤ 1 := PMF.coe_le_one (K x) true
    exact (ENNReal.toReal_le_toReal (K x |>.apply_ne_top true) ENNReal.one_ne_top).mpr hle
  have hμK_eq : ((μ.bind K) true).toReal = ∑' x, (μ x).toReal * (K x true).toReal := by
    rw [PMF.bind_apply, ENNReal.tsum_toReal_eq (fun x ↦ ENNReal.mul_ne_top (μ.apply_ne_top x)
      ((K x).apply_ne_top true))]
    congr 1; ext x; exact ENNReal.toReal_mul
  have hνK_eq : ((ν.bind K) true).toReal = ∑' x, (ν x).toReal * (K x true).toReal := by
    rw [PMF.bind_apply, ENNReal.tsum_toReal_eq (fun x ↦ ENNReal.mul_ne_top (ν.apply_ne_top x)
      ((K x).apply_ne_top true))]
    congr 1; ext x; exact ENNReal.toReal_mul
  have hμK_summ : Summable (fun x ↦ (μ x).toReal * (K x true).toReal) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun x ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (hK_le x)) hμ_summ
  have hνK_summ : Summable (fun x ↦ (ν x).toReal * (K x true).toReal) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun x ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (hK_le x)) hν_summ
  have habs_summ : Summable (fun x ↦ |(μ x).toReal - (ν x).toReal|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (fun x ↦ (abs_sub _ _).trans (by
        rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg]))
      (hμ_summ.add hν_summ)
  have hdiff : ((μ.bind K) true).toReal - ((ν.bind K) true).toReal =
      ∑' x, ((μ x).toReal - (ν x).toReal) * ((K x true).toReal - 1 / 2) := by
    have hzero : ∑' x, ((μ x).toReal - (ν x).toReal) * (1 / 2 : ℝ) = 0 := by
      rw [tsum_mul_right, hμ_summ.tsum_sub hν_summ, hμ_one, hν_one, sub_self, zero_mul]
    have h1 : Summable (fun x ↦ ((μ x).toReal - (ν x).toReal) * (K x true).toReal) :=
      (hμK_summ.sub hνK_summ).congr fun x ↦ by ring
    have h2 : Summable (fun x ↦ ((μ x).toReal - (ν x).toReal) * (1 / 2 : ℝ)) :=
      (hμ_summ.sub hν_summ).mul_right (1 / 2)
    rw [hμK_eq, hνK_eq, ← hμK_summ.tsum_sub hνK_summ]
    have heq : ∑' x, ((μ x).toReal * (K x true).toReal - (ν x).toReal * (K x true).toReal) =
        (∑' x, ((μ x).toReal - (ν x).toReal) * (K x true).toReal) -
          ∑' x, ((μ x).toReal - (ν x).toReal) * (1 / 2 : ℝ) := by
      rw [hzero, sub_zero]
      congr 1; ext x; ring
    rw [heq, ← h1.tsum_sub h2]
    congr 1; ext x; ring
  rw [hdiff]
  have hterm_summ :
      Summable (fun x ↦ |((μ x).toReal - (ν x).toReal) * ((K x true).toReal - 1 / 2)|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun x ↦ by
      rw [abs_mul]
      have hhalf : |(K x true).toReal - 1 / 2| ≤ 1 / 2 :=
        abs_le.mpr ⟨by linarith [ENNReal.toReal_nonneg (a := K x true)], by linarith [hK_le x]⟩
      calc |(μ x).toReal - (ν x).toReal| * |(K x true).toReal - 1 / 2|
          ≤ |(μ x).toReal - (ν x).toReal| * (1 / 2) :=
            mul_le_mul_of_nonneg_left hhalf (abs_nonneg _)
        _ = (1 / 2) * |(μ x).toReal - (ν x).toReal| := mul_comm _ _)
      (habs_summ.mul_left (1 / 2))
  have hnorm := norm_tsum_le_tsum_norm
    (f := fun x ↦ ((μ x).toReal - (ν x).toReal) * ((K x true).toReal - 1 / 2))
    (by simpa [Real.norm_eq_abs] using hterm_summ)
  simp only [Real.norm_eq_abs] at hnorm
  calc |∑' x, ((μ x).toReal - (ν x).toReal) * ((K x true).toReal - 1 / 2)|
      ≤ ∑' x, |((μ x).toReal - (ν x).toReal) * ((K x true).toReal - 1 / 2)| := hnorm
    _ ≤ ∑' x, (1 / 2 : ℝ) * |(μ x).toReal - (ν x).toReal| :=
        hterm_summ.tsum_le_tsum (fun x ↦ by
          rw [abs_mul]
          have hhalf : |(K x true).toReal - 1 / 2| ≤ 1 / 2 :=
            abs_le.mpr ⟨by linarith [ENNReal.toReal_nonneg (a := K x true)], by linarith [hK_le x]⟩
          calc |(μ x).toReal - (ν x).toReal| * |(K x true).toReal - 1 / 2|
              ≤ |(μ x).toReal - (ν x).toReal| * (1 / 2) :=
                mul_le_mul_of_nonneg_left hhalf (abs_nonneg _)
            _ = (1 / 2) * |(μ x).toReal - (ν x).toReal| := mul_comm _ _)
          (habs_summ.mul_left (1 / 2))
    _ = (1 / 2 : ℝ) * ∑' x, |(μ x).toReal - (ν x).toReal| := tsum_mul_left

private theorem tsum_abs_iid_sub_le {β : Type*} (μ ν : PMF β) :
    ∀ N : ℕ, (∑' v : Fin N → β, |(iid μ N v).toReal - (iid ν N v).toReal|) ≤
      (N : ℝ) * ∑' x : β, |(μ x).toReal - (ν x).toReal|
  | 0 => by
    simp [iid_apply]
  | N + 1 => by
    have hμ_summ : Summable (fun x ↦ (μ x).toReal) :=
      ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)
    have hν_summ : Summable (fun x ↦ (ν x).toReal) :=
      ENNReal.summable_toReal (by rw [ν.tsum_coe]; exact ENNReal.one_ne_top)
    have hμN_summ : Summable (fun v : Fin N → β ↦ (iid μ N v).toReal) :=
      ENNReal.summable_toReal (by rw [(iid μ N).tsum_coe]; exact ENNReal.one_ne_top)
    have hνN_summ : Summable (fun v : Fin N → β ↦ (iid ν N v).toReal) :=
      ENNReal.summable_toReal (by rw [(iid ν N).tsum_coe]; exact ENNReal.one_ne_top)
    have hμN_one : ∑' v : Fin N → β, (iid μ N v).toReal = 1 := by
      rw [← ENNReal.tsum_toReal_eq (fun v ↦ (iid μ N).apply_ne_top v), (iid μ N).tsum_coe,
        ENNReal.toReal_one]
    have hν_one : ∑' x : β, (ν x).toReal = 1 := by
      rw [← ENNReal.tsum_toReal_eq (fun x ↦ ν.apply_ne_top x), ν.tsum_coe, ENNReal.toReal_one]
    have habs1 : Summable (fun x : β ↦ |(μ x).toReal - (ν x).toReal|) :=
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
        (fun x ↦ (abs_sub _ _).trans (by
          rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg]))
        (hμ_summ.add hν_summ)
    have habsN : Summable (fun v : Fin N → β ↦ |(iid μ N v).toReal - (iid ν N v).toReal|) :=
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
        (fun v ↦ (abs_sub _ _).trans (by
          rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg]))
        (hμN_summ.add hνN_summ)
    let e : (β × (Fin N → β)) ≃ (Fin (N + 1) → β) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun v ↦ (v 0, fun i ↦ v i.succ)
        left_inv := fun ⟨a, v⟩ ↦ by ext <;> simp
        right_inv := fun v ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp }
    have hprod_eq : ∀ p : β × (Fin N → β),
        (iid μ (N + 1) (e p)).toReal = (μ p.1).toReal * (iid μ N p.2).toReal := by
      intro ⟨a, v⟩
      rw [iid_apply, Fin.prod_univ_succ, ENNReal.toReal_mul]
      simp [e, iid_apply]
    have hprod_eq' : ∀ p : β × (Fin N → β),
        (iid ν (N + 1) (e p)).toReal = (ν p.1).toReal * (iid ν N p.2).toReal := by
      intro ⟨a, v⟩
      rw [iid_apply, Fin.prod_univ_succ, ENNReal.toReal_mul]
      simp [e, iid_apply]
    have hterm1 : Summable (fun p : β × (Fin N → β) ↦
        |(μ p.1).toReal - (ν p.1).toReal| * (iid μ N p.2).toReal) :=
      Summable.mul_of_nonneg habs1 hμN_summ (fun _ ↦ abs_nonneg _) (fun _ ↦ ENNReal.toReal_nonneg)
    have hterm2 : Summable (fun p : β × (Fin N → β) ↦
        (ν p.1).toReal * |(iid μ N p.2).toReal - (iid ν N p.2).toReal|) :=
      Summable.mul_of_nonneg hν_summ habsN (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ abs_nonneg _)
    have hpw : ∀ p : β × (Fin N → β),
        |(iid μ (N + 1) (e p)).toReal - (iid ν (N + 1) (e p)).toReal| ≤
          |(μ p.1).toReal - (ν p.1).toReal| * (iid μ N p.2).toReal +
            (ν p.1).toReal * |(iid μ N p.2).toReal - (iid ν N p.2).toReal| := by
      intro p
      rw [hprod_eq p, hprod_eq' p]
      have hdecomp : (μ p.1).toReal * (iid μ N p.2).toReal - (ν p.1).toReal * (iid ν N p.2).toReal =
          ((μ p.1).toReal - (ν p.1).toReal) * (iid μ N p.2).toReal +
            (ν p.1).toReal * ((iid μ N p.2).toReal - (iid ν N p.2).toReal) := by ring
      rw [hdecomp]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
        abs_of_nonneg ENNReal.toReal_nonneg]
    have habs_succ : Summable (fun p : β × (Fin N → β) ↦
        |(iid μ (N + 1) (e p)).toReal - (iid ν (N + 1) (e p)).toReal|) :=
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hpw (hterm1.add hterm2)
    have hsum1 :
        (∑' p : β × (Fin N → β), |(μ p.1).toReal - (ν p.1).toReal| * (iid μ N p.2).toReal) =
        ∑' x : β, |(μ x).toReal - (ν x).toReal| := by
      have h := (habs1.hasSum.mul hμN_summ.hasSum hterm1).tsum_eq
      rw [hμN_one, mul_one] at h
      exact h
    have hsum2 : (∑' p : β × (Fin N → β),
        (ν p.1).toReal * |(iid μ N p.2).toReal - (iid ν N p.2).toReal|) =
        ∑' v : Fin N → β, |(iid μ N v).toReal - (iid ν N v).toReal| := by
      have h := (hν_summ.hasSum.mul habsN.hasSum hterm2).tsum_eq
      rw [hν_one, one_mul] at h
      exact h
    calc ∑' v : Fin (N + 1) → β, |(iid μ (N + 1) v).toReal - (iid ν (N + 1) v).toReal|
        = ∑' p : β × (Fin N → β),
            |(iid μ (N + 1) (e p)).toReal - (iid ν (N + 1) (e p)).toReal| :=
          (e.tsum_eq _).symm
      _ ≤ ∑' p : β × (Fin N → β),
            (|(μ p.1).toReal - (ν p.1).toReal| * (iid μ N p.2).toReal +
              (ν p.1).toReal * |(iid μ N p.2).toReal - (iid ν N p.2).toReal|) :=
          habs_succ.tsum_le_tsum hpw (hterm1.add hterm2)
      _ = (∑' x : β, |(μ x).toReal - (ν x).toReal|) +
            ∑' v : Fin N → β, |(iid μ N v).toReal - (iid ν N v).toReal| := by
          rw [hterm1.tsum_add hterm2, hsum1, hsum2]
      _ ≤ (∑' x : β, |(μ x).toReal - (ν x).toReal|) +
            (N : ℝ) * ∑' x : β, |(μ x).toReal - (ν x).toReal| := by
          linarith [tsum_abs_iid_sub_le μ ν N]
      _ = ((N + 1 : ℕ) : ℝ) * ∑' x : β, |(μ x).toReal - (ν x).toReal| := by
          push_cast; ring

/-- Lipschitz continuity of acceptance probability for any `N`-sample randomized tester on `A⁺`:
`|acceptProb T P₁ - acceptProb T P₂| ≤ (N / 2) * ‖P₁ - P₂‖₁`. -/
theorem abs_acceptProb_sub_le_mul_l1Dist {N : ℕ}
    (T : (Fin N → NonemptyWord A) → PMF Bool) (P₁ P₂ : StochasticLanguage A) :
    |acceptProb T P₁.toPMF - acceptProb T P₂.toPMF| ≤ (N : ℝ) / 2 * l1Dist P₁ P₂ := by
  rw [acceptProb_eq, acceptProb_eq]
  have h1 := abs_bind_true_sub_le_half_l1 (iid P₁.toPMF N) (iid P₂.toPMF N) T
  have h2 := tsum_abs_iid_sub_le P₁.toPMF P₂.toPMF N
  have hl1 :
      (∑' w : NonemptyWord A, |(P₁.toPMF w).toReal - (P₂.toPMF w).toReal|) = l1Dist P₁ P₂ := by
    rw [l1Dist_eq]
    congr 1; ext w
    rw [StochasticLanguage.toReal_toPMF_apply, StochasticLanguage.toReal_toPMF_apply]
  rw [hl1] at h2
  nlinarith

private theorem l1Dist_diracDist (w : NonemptyWord A) (Q : StochasticLanguage A) :
    l1Dist (diracDist w) Q = 2 * (1 - Q w) := by
  classical
  rw [l1Dist_eq]
  have hle1 : Q w ≤ 1 := by
    have h := le_hasSum Q.hasSum_one w (fun u _ ↦ Q.nonneg u)
    simpa [StochasticLanguage.apply_eq_prob] using h
  have hrest : HasSum (fun u : NonemptyWord A ↦ if u = w then 0 else Q u) (1 - Q w) := by
    have hw : HasSum (fun u : NonemptyWord A ↦ if u = w then Q u else 0) (Q w) := by
      have h := hasSum_ite_eq w (Q w)
      exact h.congr_fun fun u ↦ by by_cases hu : u = w <;> simp [hu]
    have hsub := Q.hasSum_one.sub hw
    exact hsub.congr_fun fun u ↦ by
      rw [StochasticLanguage.apply_eq_prob]
      by_cases hu : u = w <;> simp [hu]
  have hpt : HasSum (fun u : NonemptyWord A ↦ if u = w then 1 - Q w else 0) (1 - Q w) :=
    hasSum_ite_eq w (1 - Q w)
  have htot := hpt.add hrest
  have hcongr : (fun u : NonemptyWord A ↦
      (if u = w then 1 - Q w else 0) + (if u = w then 0 else Q u)) =
      fun u ↦ |diracDist w u - Q u| := by
    ext u
    by_cases hu : u = w
    · subst hu
      simp only [↓reduceIte, add_zero, diracDist_self, abs_of_nonneg (sub_nonneg.mpr hle1)]
    · simp only [hu, ↓reduceIte, zero_add, diracDist_of_ne hu, zero_sub, abs_neg,
        abs_of_nonneg (Q.apply_nonneg u)]
  rw [hcongr] at htot
  rw [htot.tsum_eq]
  ring

private theorem l1Dist_convexComb_right (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (P Q : StochasticLanguage A) :
    l1Dist (convexComb t h0 h1 P Q) Q = t * l1Dist P Q := by
  simp only [l1Dist_eq, convexComb_apply, ← tsum_mul_left]
  congr 1; ext w
  have heq : t * P w + (1 - t) * Q w - Q w = t * (P w - Q w) := by ring
  rw [heq, abs_mul, abs_of_nonneg h0]

private theorem l1Dist_convexComb_convexComb {t₁ t₂ : ℝ} (h10 : 0 ≤ t₁) (h11 : t₁ ≤ 1)
    (h20 : 0 ≤ t₂) (h21 : t₂ ≤ 1) (P Q : StochasticLanguage A) :
    l1Dist (convexComb t₁ h10 h11 P Q) (convexComb t₂ h20 h21 P Q) =
      |t₁ - t₂| * l1Dist P Q := by
  simp only [l1Dist_eq, convexComb_apply, ← tsum_mul_left]
  congr 1; ext w
  have heq :
      t₁ * P w + (1 - t₁) * Q w - (t₂ * P w + (1 - t₂) * Q w) = (t₁ - t₂) * (P w - Q w) := by
    ring
  rw [heq, abs_mul]

/-- **Impossibility of zero-gap `ℓ₁` identity testing (strict, refuting `main.tex:632-633`)**:
for any nonempty alphabet `A`, any reference distribution `Q ∈ Stoch(A)`, any `0 < ε < 2`, any
sample budget `N`, and any `N`-sample randomized tester `T`, `T` cannot accept all `P` with
`‖P - Q‖₁ < ε` with probability `≥ 4 / 5` while accepting all `P` with `‖P - Q‖₁ > ε` with
probability `≤ 1 / 5`. -/
theorem no_zero_gap_l1_identity_tester_strict [Nonempty A] (Q : StochasticLanguage A)
    {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2) {N : ℕ}
    (T : (Fin N → NonemptyWord A) → PMF Bool) :
    ¬ ((∀ P : StochasticLanguage A, l1Dist P Q < ε → 4 / 5 ≤ acceptProb T P.toPMF) ∧
       (∀ P : StochasticLanguage A, ε < l1Dist P Q → acceptProb T P.toPMF ≤ 1 / 5)) := by
  rintro ⟨hacc, hrej⟩
  obtain ⟨a₀⟩ := ‹Nonempty A›
  let u := NonemptyWord.singleton a₀
  have hcomp : Summable (fun k : ℕ ↦ Q (u.powSucc k)) :=
    Q.summable.comp_injective (NonemptyWord.powSucc_injective u)
  have htend : Tendsto (fun k : ℕ ↦ Q (u.powSucc k)) atTop (𝓝 0) :=
    hcomp.tendsto_atTop_zero
  have hev := htend.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < 1 - ε / 2))
  rcases hev.exists with ⟨k, hk⟩
  let w₀ := u.powSucc k
  set D := l1Dist (diracDist w₀) Q
  have hD_gt : ε < D := by
    dsimp only [D]
    rw [l1Dist_diracDist]
    linarith
  have hD_pos : 0 < D := hε0.trans hD_gt
  let tstar : ℝ := ε / D
  have htstar0 : 0 < tstar := div_pos hε0 hD_pos
  have htstar1 : tstar < 1 := (div_lt_one hD_pos).mpr hD_gt
  let δ : ℝ := min (tstar / 2) (min ((1 - tstar) / 2) (1 / (2 * ((N : ℝ) + 1) * D)))
  have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by positivity))
  have ht1_0 : 0 ≤ tstar - δ := by
    have : δ ≤ tstar / 2 := min_le_left _ _
    linarith
  have ht1_1 : tstar - δ ≤ 1 := by linarith
  have ht2_0 : 0 ≤ tstar + δ := by linarith
  have ht2_1 : tstar + δ ≤ 1 := by
    have : δ ≤ (1 - tstar) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  let P₁ := convexComb (tstar - δ) ht1_0 ht1_1 (diracDist w₀) Q
  let P₂ := convexComb (tstar + δ) ht2_0 ht2_1 (diracDist w₀) Q
  have hd1 : l1Dist P₁ Q < ε := by
    rw [l1Dist_convexComb_right]
    have htD : tstar * D = ε := div_mul_cancel₀ ε hD_pos.ne'
    nlinarith
  have hd2 : ε < l1Dist P₂ Q := by
    rw [l1Dist_convexComb_right]
    have htD : tstar * D = ε := div_mul_cancel₀ ε hD_pos.ne'
    nlinarith
  have h1 := hacc P₁ hd1
  have h2 := hrej P₂ hd2
  have hlip := abs_acceptProb_sub_le_mul_l1Dist T P₁ P₂
  have hd12 : l1Dist P₁ P₂ = 2 * δ * D := by
    rw [l1Dist_convexComb_convexComb]
    have : |(tstar - δ) - (tstar + δ)| = 2 * δ := by
      rw [show (tstar - δ) - (tstar + δ) = -(2 * δ) by ring, abs_neg, abs_of_pos (by linarith)]
    rw [this]
  rw [hd12] at hlip
  have hδ_bound : δ ≤ 1 / (2 * ((N : ℝ) + 1) * D) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hsmall : (N : ℝ) / 2 * (2 * δ * D) < 1 / 2 := by
    have hmul : δ * D ≤ 1 / (2 * ((N : ℝ) + 1)) := by
      have h := mul_le_mul_of_nonneg_right hδ_bound hD_pos.le
      have heq : 1 / (2 * ((N : ℝ) + 1) * D) * D = 1 / (2 * ((N : ℝ) + 1)) := by field_simp
      rwa [heq] at h
    have hstep : (N : ℝ) * (δ * D) ≤ (N : ℝ) / (2 * ((N : ℝ) + 1)) := by
      calc (N : ℝ) * (δ * D) ≤ (N : ℝ) * (1 / (2 * ((N : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg N)
        _ = (N : ℝ) / (2 * ((N : ℝ) + 1)) := by ring
    have hfrac : (N : ℝ) / (2 * ((N : ℝ) + 1)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hgap : 3 / 5 ≤ |acceptProb T P₁.toPMF - acceptProb T P₂.toPMF| :=
    (by linarith : (3 / 5 : ℝ) ≤ acceptProb T P₁.toPMF - acceptProb T P₂.toPMF).trans
      (le_abs_self _)
  linarith

/-- **Disproof of literal `thm:correctness` (`main.tex:703-704`)**:
no finite-sample randomized tester can accept whenever `‖P - Q‖₁ < ε` and reject whenever
`‖P - Q‖₁ ≥ ε` with probability `≥ 0.8`. -/
theorem no_zero_gap_l1_identity_tester [Nonempty A] (Q : StochasticLanguage A)
    {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2) {N : ℕ}
    (T : (Fin N → NonemptyWord A) → PMF Bool) :
    ¬ ((∀ P : StochasticLanguage A, l1Dist P Q < ε → 4 / 5 ≤ acceptProb T P.toPMF) ∧
       (∀ P : StochasticLanguage A, ε ≤ l1Dist P Q → acceptProb T P.toPMF ≤ 1 / 5)) := by
  rintro ⟨hacc, hrej⟩
  exact no_zero_gap_l1_identity_tester_strict Q hε0 hε2 T ⟨hacc, fun P hP ↦ hrej P hP.le⟩

/-- **Counterexample to the tail `ℓ₁` bound (`main.tex:716`)**:
even when `‖P - Q‖₁ < ε` (here `ε = 1`, `‖P - Q‖₁ = 1 / 2`), the tail `ℓ₁` sum
`∑_{|w| > θ} |P(w) - Q(w)|` can equal `2 * max(P_{> θ}, Q_{> θ}) > max(P_{> θ}, Q_{> θ})`. -/
theorem tail_l1_exceeds_max_counterexample :
    ∃ (P Q : StochasticLanguage Unit) (θ : ℕ) (ε : ℝ),
      0 < ε ∧ l1Dist P Q < ε ∧
        max (tailMass P θ) (tailMass Q θ) <
          ∑' w : NonemptyWord Unit, if θ < w.length then |P w - Q w| else 0 := by
  let u1 : NonemptyWord Unit := NonemptyWord.singleton ()
  let u2 : NonemptyWord Unit := u1.powSucc 1
  let u3 : NonemptyWord Unit := u1.powSucc 2
  let P := convexComb (1 / 4) (by norm_num) (by norm_num) (diracDist u2) (diracDist u1)
  let Q := convexComb (1 / 4) (by norm_num) (by norm_num) (diracDist u3) (diracDist u1)
  refine ⟨P, Q, 1, 1, zero_lt_one, ?_, ?_⟩
  · have h23 : u2 ≠ u3 := fun h ↦ by
      have := NonemptyWord.powSucc_injective u1 h; omega
    have hdiff : ∀ w : NonemptyWord Unit,
        |P w - Q w| = (1 / 4 : ℝ) * |diracDist u2 w - diracDist u3 w| := by
      intro w
      simp only [P, Q, convexComb_apply]
      have : (1 / 4 : ℝ) * diracDist u2 w + (1 - 1 / 4) * diracDist u1 w -
          ((1 / 4 : ℝ) * diracDist u3 w + (1 - 1 / 4) * diracDist u1 w) =
          (1 / 4 : ℝ) * (diracDist u2 w - diracDist u3 w) := by ring
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have hl1 : l1Dist P Q = 1 / 2 := by
      rw [l1Dist_eq]
      simp_rw [hdiff, tsum_mul_left, ← l1Dist_eq, l1Dist_diracDist, diracDist_of_ne h23]
      norm_num
    linarith
  · have h12 : u1 ≠ u2 := fun h ↦ by
      have := NonemptyWord.powSucc_injective u1 (show u1.powSucc 0 = u1.powSucc 1 from h); omega
    have h13 : u1 ≠ u3 := fun h ↦ by
      have := NonemptyWord.powSucc_injective u1 (show u1.powSucc 0 = u1.powSucc 2 from h); omega
    have h23 : u2 ≠ u3 := fun h ↦ by
      have := NonemptyWord.powSucc_injective u1 h; omega
    have htail_u : ∀ w : NonemptyWord Unit, 1 < w.length → tailMass (diracDist w) 1 = 1 := by
      intro w hw
      rw [tailMass_eq, tsum_eq_single w]
      · simp [hw]
      · intro u hu; simp [diracDist_of_ne hu]
    have hPtail : tailMass P 1 = 1 / 4 := by
      rw [tailMass_convexComb, tailMass_diracDist_of_le u1 (by simp [u1]),
        htail_u u2 (by simp [u2, u1])]
      norm_num
    have hQtail : tailMass Q 1 = 1 / 4 := by
      rw [tailMass_convexComb, tailMass_diracDist_of_le u1 (by simp [u1]),
        htail_u u3 (by simp [u3, u1])]
      norm_num
    have hsum : (∑' w : NonemptyWord Unit, if 1 < w.length then |P w - Q w| else 0) = 1 / 2 := by
      rw [tsum_eq_sum (s := {u2, u3})]
      · rw [Finset.sum_pair h23]
        have hl2 : 1 < u2.length := by simp [u2, u1]
        have hl3 : 1 < u3.length := by simp [u3, u1]
        simp only [hl2, hl3, ↓reduceIte, P, Q, convexComb_apply, diracDist_self,
          diracDist_of_ne h23, diracDist_of_ne h23.symm, diracDist_of_ne h12.symm,
          diracDist_of_ne h13.symm]
        norm_num
      · intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        simp only [P, Q, convexComb_apply, diracDist_of_ne hw.1, diracDist_of_ne hw.2]
        simp
    rw [hPtail, hQtail, hsum]
    norm_num

end ImpossibilityAndTailRefutation

section TruncationLiftingAndAmplification

/-- Lift a finite-domain tester on `TruncDomain A θ` to an infinite-domain tester on `A⁺` by
mapping each sample `w` through `truncMap θ`. -/
noncomputable def liftTruncTester {A : Type*} {N : ℕ} (θ : ℕ)
    (T : (Fin N → TruncDomain A θ) → PMF Bool) : (Fin N → NonemptyWord A) → PMF Bool :=
  fun x ↦ T (fun i ↦ truncMap θ (x i))

/-- Acceptance probability of a lifted tester equals the acceptance probability of the underlying
finite-domain tester on `truncPMF θ P`. -/
theorem acceptProb_liftTruncTester {A : Type*} {N : ℕ} (θ : ℕ)
    (T : (Fin N → TruncDomain A θ) → PMF Bool) (P : StochasticLanguage A) :
    acceptProb (liftTruncTester θ T) P.toPMF = acceptProb T (truncPMF θ P) := by
  rw [acceptProb_eq, acceptProb_eq, truncPMF_eq θ P, iid_map, PMF.bind_map]
  rfl

/-- An `(ε₁, ε₂)`-tolerant `ℓ₁` identity tester for `Q ∈ Stoch(A)` with failure probability
`≤ δ`. -/
structure IsTolerantL1Tester {A : Type*} {N : ℕ}
    (T : (Fin N → NonemptyWord A) → PMF Bool)
    (Q : StochasticLanguage A) (ε₁ ε₂ δ : ℝ) : Prop where
  accept : ∀ P : StochasticLanguage A, l1Dist P Q < ε₁ → 1 - δ ≤ acceptProb T P.toPMF
  reject : ∀ P : StochasticLanguage A, ε₂ ≤ l1Dist P Q → acceptProb T P.toPMF ≤ δ

/-- An exact `ℓ₁` identity tester for `Q ∈ Stoch(A)` at proximity `ε` and failure probability
`≤ δ`. -/
structure IsExactL1Tester {A : Type*} {N : ℕ}
    (T : (Fin N → NonemptyWord A) → PMF Bool)
    (Q : StochasticLanguage A) (ε δ : ℝ) : Prop where
  accept : 1 - δ ≤ acceptProb T Q.toPMF
  reject : ∀ P : StochasticLanguage A, ε ≤ l1Dist P Q → acceptProb T P.toPMF ≤ δ

/-- **General truncation lifting theorem (`alg:l1-identity-tester`, `main.tex:662-692`)**:
any finite-domain `(ε₁, ε₂, δ)`-tolerant `ℓ₁` tester on `TruncDomain A θ` lifts to an
`(ε₁, ε₂ + 2 * tailMass Q θ, δ)`-tolerant `ℓ₁` tester on `Stoch(A)`. -/
theorem isTolerantL1Tester_liftTrunc {A : Type*} [Fintype A] {N : ℕ} (θ : ℕ)
    (T : (Fin N → TruncDomain A θ) → PMF Bool) (Q : StochasticLanguage A) {ε₁ ε₂ δ : ℝ}
    (hacc : ∀ p : PMF (TruncDomain A θ), 2 * dist p (truncPMF θ Q) < ε₁ → 1 - δ ≤ acceptProb T p)
    (hrej : ∀ p : PMF (TruncDomain A θ), ε₂ ≤ 2 * dist p (truncPMF θ Q) → acceptProb T p ≤ δ) :
    IsTolerantL1Tester (liftTruncTester θ T) Q ε₁ (ε₂ + 2 * tailMass Q θ) δ where
  accept P hP := by
    rw [acceptProb_liftTruncTester]
    exact hacc (truncPMF θ P) ((two_mul_dist_truncPMF_le_l1Dist θ P Q).trans_lt hP)
  reject P hP := by
    rw [acceptProb_liftTruncTester]
    exact hrej (truncPMF θ P)
      (by linarith [l1Dist_le_two_mul_dist_truncPMF_add_two_tail θ P Q])

/-- Majority amplification of a `k`-sample tester over `2 * r` independent trials. -/
noncomputable def majorityTester {α : Type*} {k : ℕ} (r : ℕ)
    (T : (Fin k → α) → PMF Bool) : (Fin (2 * r * k) → α) → PMF Bool :=
  fun x ↦
    (piFin fun j : Fin (2 * r) ↦ T fun i : Fin k ↦ x (finProdFinEquiv (j, i))).map fun v ↦
      decide (r ≤ (Finset.univ.filter fun j : Fin (2 * r) ↦ v j = true).card)

private theorem acceptProb_majorityTester {α : Type*} {k : ℕ} (r : ℕ)
    (T : (Fin k → α) → PMF Bool) (p : PMF α) :
    acceptProb (majorityTester r T) p =
      ((iid ((iid p k).bind T) (2 * r)).toOuterMeasure
        {v | r ≤ (Finset.univ.filter fun j : Fin (2 * r) ↦ v j = true).card}).toReal := by
  let splitBlock : (Fin (2 * r * k) → α) ≃ (Fin (2 * r) → Fin k → α) :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl α)).trans (Equiv.curry _ _ _)
  have hmap : (iid p (2 * r * k)).map splitBlock = iid (iid p k) (2 * r) := by
    ext y
    rw [PMF.map_apply, tsum_eq_single (splitBlock.symm y)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, iid_apply]
      rw [← Fintype.prod_equiv finProdFinEquiv (fun q : Fin (2 * r) × Fin k ↦ p (y q.1 q.2))
        (fun t : Fin (2 * r * k) ↦ p (splitBlock.symm y t))]
      · exact Fintype.prod_prod_type (fun q : Fin (2 * r) × Fin k ↦ p (y q.1 q.2))
      · intro ⟨j, i⟩
        simp [splitBlock]
    · intro x hx
      have hne : y ≠ splitBlock x := fun h ↦ hx (splitBlock.injective (by simp [h])).symm
      simp [hne]
  have hbind : (iid p (2 * r * k)).bind (majorityTester r T) =
      (iid ((iid p k).bind T) (2 * r)).map (fun v ↦
        decide (r ≤ (Finset.univ.filter fun j : Fin (2 * r) ↦ v j = true).card)) := by
    have h1 : (iid p (2 * r * k)).bind (majorityTester r T) =
        ((iid p (2 * r * k)).map splitBlock).bind (fun y ↦
          (piFin fun j : Fin (2 * r) ↦ T (y j)).map fun v ↦
            decide (r ≤ (Finset.univ.filter fun j : Fin (2 * r) ↦ v j = true).card)) := by
      rw [PMF.bind_map]
      rfl
    rw [h1, hmap, ← PMF.map_bind, ← piFin_const, piFin_bind, piFin_const]
  rw [acceptProb_eq, hbind, PMF.map_apply, PMF.toOuterMeasure_apply]
  congr 1
  refine tsum_congr fun v ↦ ?_
  by_cases hv : r ≤ (Finset.univ.filter fun j : Fin (2 * r) ↦ v j = true).card
  · simp [hv]
  · simp [hv]

/-- Amplification of soundness from `≤ 1 / 3` to `≤ 1 / 5` using `2 * 14 = 28` trials
(reusing `Cslib.Probability.PMF.iid_card_ge_le`). -/
theorem acceptProb_majorityTester_le_one_fifth {α : Type*} {k : ℕ}
    (T : (Fin k → α) → PMF Bool) (p : PMF α) (h : acceptProb T p ≤ 1 / 3) :
    acceptProb (majorityTester 14 T) p ≤ 1 / 5 := by
  rw [acceptProb_majorityTester]
  have hq : (((iid p k).bind T) true).toReal ≤ 1 / 3 := by rwa [← acceptProb_eq]
  have hbound := iid_card_ge_le hq (by norm_num) 14
  exact hbound.trans (by norm_num)

/-- Amplification of completeness from `≥ 2 / 3` to `≥ 4 / 5` using `2 * 14 = 28` trials
(reusing `Cslib.Probability.PMF.iid_card_ge_le`). -/
theorem four_fifths_le_acceptProb_majorityTester {α : Type*} {k : ℕ}
    (T : (Fin k → α) → PMF Bool) (p : PMF α) (h : 2 / 3 ≤ acceptProb T p) :
    4 / 5 ≤ acceptProb (majorityTester 14 T) p := by
  let q : PMF Bool := (iid p k).bind T
  let q' : PMF Bool := q.map Bool.not
  have hq_sum : (q true).toReal + (q false).toReal = 1 := by
    have hts : q true + q false = 1 := by
      have := q.tsum_coe
      rw [tsum_bool, add_comm] at this
      exact this
    rw [← ENNReal.toReal_add (q.apply_ne_top true) (q.apply_ne_top false), hts, ENNReal.toReal_one]
  have hq'_true : (q' true).toReal ≤ 1 / 3 := by
    have heq : q' true = q false := by
      rw [PMF.map_apply, tsum_bool]
      simp
    rw [heq]
    have hqt : 2 / 3 ≤ (q true).toReal := by rwa [← acceptProb_eq]
    linarith
  have hbound := iid_card_ge_le hq'_true (by norm_num) 14
  have hmap_iid : iid q' (2 * 14) = (iid q (2 * 14)).map (fun v i ↦ !(v i)) := iid_map q Bool.not _
  have hne_top : ∀ s : Set (Fin (2 * 14) → Bool), (iid q (2 * 14)).toOuterMeasure s ≠ ⊤ := by
    intro s
    have hle : (iid q (2 * 14)).toOuterMeasure s ≤ 1 := by
      rw [PMF.toOuterMeasure_apply, ← (iid q (2 * 14)).tsum_coe]
      exact tsum_le_tsum (fun v ↦ Set.indicator_le_self s (iid q (2 * 14)) v)
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hcompl :
      ((iid q (2 * 14)).toOuterMeasure
        {v | (Finset.univ.filter fun j : Fin (2 * 14) ↦ v j = true).card < 14}).toReal ≤
      ((iid q' (2 * 14)).toOuterMeasure
        {v | 14 ≤ (Finset.univ.filter fun j : Fin (2 * 14) ↦ v j = true).card}).toReal := by
    rw [hmap_iid]
    let e : (Fin (2 * 14) → Bool) ≃ (Fin (2 * 14) → Bool) :=
      { toFun := fun v i ↦ !(v i)
        invFun := fun v i ↦ !(v i)
        left_inv := fun v ↦ by ext i; simp
        right_inv := fun v ↦ by ext i; simp }
    have houter : ((iid q (2 * 14)).map e).toOuterMeasure
        {v | 14 ≤ (Finset.univ.filter fun j : Fin (2 * 14) ↦ v j = true).card} =
        (iid q (2 * 14)).toOuterMeasure
          {v | 14 ≤ (Finset.univ.filter fun j : Fin (2 * 14) ↦ !(v j) = true).card} := by
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← e.tsum_eq]
      refine tsum_congr fun v ↦ ?_
      have hev : (iid q (2 * 14)).map e (e v) = iid q (2 * 14) v := by
        rw [PMF.map_apply, tsum_eq_single v]
        · simp
        · intro u hu; have : e v ≠ e u := fun h' ↦ hu (e.injective h').symm; simp [this]
      by_cases hv : 14 ≤ (Finset.univ.filter fun j : Fin (2 * 14) ↦ !(v j) = true).card
      · have hv' : e v ∈ {w | 14 ≤ (Finset.univ.filter fun j : Fin (2 * 14) ↦ w j = true).card} :=
          hv
        have hv2 :
            v ∈ {w | 14 ≤ (Finset.univ.filter fun j : Fin (2 * 14) ↦ !(w j) = true).card} := hv
        simp only [Set.indicator_of_mem hv', Set.indicator_of_mem hv2, hev]
      · have hv' : e v ∉ {w | 14 ≤ (Finset.univ.filter fun j : Fin (2 * 14) ↦ w j = true).card} :=
          hv
        have hv2 :
            v ∉ {w | 14 ≤ (Finset.univ.filter fun j : Fin (2 * 14) ↦ !(w j) = true).card} := hv
        simp only [Set.indicator_of_notMem hv', Set.indicator_of_notMem hv2]
    change _ ≤ (((iid q (2 * 14)).map e).toOuterMeasure _).toReal
    rw [houter]
    refine ENNReal.toReal_mono (hne_top _) ?_
    refine (iid q (2 * 14)).toOuterMeasure.mono fun v hv ↦ ?_
    change (Finset.univ.filter fun j : Fin (2 * 14) ↦ v j = true).card < 14 at hv
    change 14 ≤ (Finset.univ.filter fun j : Fin (2 * 14) ↦ !(v j) = true).card
    have hcard := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun j : Fin (2 * 14) ↦ v j = true)
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    have heq_f : (Finset.univ.filter fun j : Fin (2 * 14) ↦ !(v j) = true) =
        Finset.univ.filter (fun j : Fin (2 * 14) ↦ ¬ v j = true) := by
      ext j; cases v j <;> simp
    rw [heq_f]
    omega
  have hadd :
      ((iid q (2 * 14)).toOuterMeasure
        {v | 14 ≤ (Finset.univ.filter fun j : Fin (2 * 14) ↦ v j = true).card}).toReal +
      ((iid q (2 * 14)).toOuterMeasure
        {v | (Finset.univ.filter fun j : Fin (2 * 14) ↦ v j = true).card < 14}).toReal = 1 := by
    rw [← ENNReal.toReal_add (hne_top _) (hne_top _), PMF.toOuterMeasure_apply,
      PMF.toOuterMeasure_apply, ← tsum_add]
    have hpt : (fun v : Fin (2 * 14) → Bool ↦
        Set.indicator {v | 14 ≤ (Finset.univ.filter fun j ↦ v j = true).card} (iid q (2 * 14)) v +
        Set.indicator {v | (Finset.univ.filter fun j ↦ v j = true).card < 14} (iid q (2 * 14)) v) =
        fun v ↦ iid q (2 * 14) v := by
      ext v
      by_cases hlt : 14 ≤ (Finset.univ.filter fun j : Fin (2 * 14) ↦ v j = true).card
      · have hnot : ¬ (Finset.univ.filter fun j : Fin (2 * 14) ↦ v j = true).card < 14 := by omega
        simp [Set.indicator, hlt, hnot]
      · have hlt' : (Finset.univ.filter fun j : Fin (2 * 14) ↦ v j = true).card < 14 := by omega
        simp [Set.indicator, hlt, hlt']
    rw [hpt, (iid q (2 * 14)).tsum_coe, ENNReal.toReal_one]
  rw [acceptProb_majorityTester]
  have hpow : (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ 14 ≤ 1 / 5 := by norm_num
  linarith

end TruncationLiftingAndAmplification

section ConcreteL1Testers

/-- Sample count per majority trial for the exact `O(√k / ε²)` SRE identity tester. -/
noncomputable def sreExactBlockSamples {A : Type*} [Fintype A] (r : SRE A) (ε : ℝ) : ℕ :=
  Nat.ceil (720 * Real.sqrt (Fintype.card (TruncDomain A (sreTruncLen r (ε / 3)))) /
    (ε / 6) ^ 2) + 1

/-- Unconditional exact `ℓ₁` identity tester for an SRE `r` at confidence `0.8 = 4 / 5` with
`28 * sreExactBlockSamples r ε = O(√k / ε²)` samples, built by lifting
`Cslib.DistributionTesting.identityTester` over `TruncDomain A (sreTruncLen r (ε / 3))` and
amplifying confidence via `majorityTester 14`. -/
noncomputable def sreExactIdentityTester {A : Type*} [Fintype A] [DecidableEq A]
    (r : SRE A) (ε : ℝ) :
    (Fin (2 * 14 * sreExactBlockSamples r ε) → NonemptyWord A) → PMF Bool :=
  majorityTester 14 (liftTruncTester (sreTruncLen r (ε / 3))
    (identityTester (truncPMF (sreTruncLen r (ε / 3)) r.eval)
      (sreExactBlockSamples r ε) (ε / 6)))

/-- **Exact `O(√k / ε²)` identity testing for SREs (`thm:correctness`, exact completeness)**:
for any finite alphabet `A`, any SRE `r : SRE A`, and any `ε > 0`, `sreExactIdentityTester r ε`
accepts `r.eval` with probability `≥ 4 / 5 = 0.8` and accepts any `P` with `‖P - ⟦r⟧‖₁ ≥ ε` with
probability `≤ 1 / 5 = 0.2`. -/
theorem sreExactIdentityTester_correct {A : Type*} [Fintype A] [DecidableEq A]
    (r : SRE A) {ε : ℝ} (hε : 0 < ε) :
    IsExactL1Tester (sreExactIdentityTester r ε) r.eval ε (1 / 5) := by
  set θ := sreTruncLen r (ε / 3)
  set N₀ := sreExactBlockSamples r ε
  have hhk : 720 * Real.sqrt (Fintype.card (TruncDomain A θ)) ≤
      ((N₀ : ℝ) - 1) * (ε / 6) ^ 2 := by
    have hceil : 720 * Real.sqrt (Fintype.card (TruncDomain A θ)) / (ε / 6) ^ 2 ≤
        (Nat.ceil (720 * Real.sqrt (Fintype.card (TruncDomain A θ)) / (ε / 6) ^ 2) : ℝ) :=
      Nat.le_ceil _
    have hN₀ : ((N₀ : ℝ) - 1) =
        (Nat.ceil (720 * Real.sqrt (Fintype.card (TruncDomain A θ)) / (ε / 6) ^ 2) : ℝ) := by
      simp [N₀, sreExactBlockSamples, θ]
    rw [hN₀]
    exact (div_le_iff₀ (by positivity)).mp hceil
  have hT := isTester_identityTester (q := truncPMF θ r.eval) (by positivity : 0 < ε / 6) hhk
  have htail : tailMass r.eval θ < ε / 3 := tailMass_sreTruncLen_lt r (by linarith)
  refine ⟨?_, ?_⟩
  · have h1 : (4 / 5 : ℝ) ≤ acceptProb (sreExactIdentityTester r ε) r.eval.toPMF := by
      refine four_fifths_le_acceptProb_majorityTester _ _ ?_
      rw [acceptProb_liftTruncTester]
      exact hT.accept (truncPMF θ r.eval) rfl
    linarith
  · intro P hP
    refine acceptProb_majorityTester_le_one_fifth _ _ ?_
    rw [acceptProb_liftTruncTester]
    refine hT.reject (truncPMF θ P) ?_
    rintro q rfl
    have hrev := l1Dist_le_two_mul_dist_truncPMF_add_two_tail θ P r.eval
    linarith

/-- Sample count for the `(ε, 5ε / 3)`-tolerant SRE identity tester (`O(k / (ε² log k))`
samples). -/
noncomputable def sreTolerantSamples {A : Type*} [Fintype A] (r : SRE A) (ε : ℝ) : ℕ :=
  valiantSamples (TruncDomain A (sreTruncLen r (ε / 6))) ε (4 * ε / 3)

/-- Unconditional sublinear sample-complexity bound `O(k / (ε² log k))` for
`sreTolerantSamples r ε`, where `k = |TruncDomain A (sreTruncLen r (ε / 6))|`. -/
theorem sreTolerantSamples_le {A : Type*} [Fintype A] (r : SRE A) {ε : ℝ} (hε : 0 < ε) :
    (sreTolerantSamples r ε : ℝ) ≤
      (36 * 10 ^ 16 : ℝ) * (Fintype.card (TruncDomain A (sreTruncLen r (ε / 6))) : ℝ) /
        (ε ^ 2 * max (Real.log (Fintype.card (TruncDomain A (sreTruncLen r (ε / 6))) : ℝ)) 1) +
        4 := by
  have h := valiantSamples_le (TruncDomain A (sreTruncLen r (ε / 6)))
    (show ε < 4 * ε / 3 by linarith)
  have hsub : (4 * ε / 3 - ε) ^ 2 = ε ^ 2 / 9 := by ring
  rw [hsub] at h
  exact h.trans_eq (by ring)

/-- Unconditional `(ε, 5ε / 3)`-tolerant `ℓ₁` identity tester for an SRE `r` at confidence
`0.8 = 4 / 5` (`alg:l1-identity-tester`, `main.tex:645-646, 675`), using
`sreTolerantSamples r ε = O(k / (ε² log k))` samples. -/
noncomputable def sreTolerantIdentityTester {A : Type*} [Fintype A] [DecidableEq A]
    (r : SRE A) (ε : ℝ) :
    (Fin (sreTolerantSamples r ε) → NonemptyWord A) → PMF Bool :=
  liftTruncTester (sreTruncLen r (ε / 6))
    (valiantL1Tester (truncPMF (sreTruncLen r (ε / 6)) r.eval) ε (4 * ε / 3))

/-- **Repaired `thm:correctness` / Algorithm 1 (`alg:l1-identity-tester`, `main.tex:645-646`)**:
for any finite alphabet `A`, any SRE `r : SRE A`, and any `ε > 0`, `sreTolerantIdentityTester r ε`
is an unconditional `(ε, 5ε / 3)`-tolerant `ℓ₁` identity tester at confidence `0.8 = 4 / 5`
with `O(k / (ε² log k))` samples (`k = |TruncDomain A (sreTruncLen r (ε / 6))|`, see
`sreTolerantSamples_le`). -/
theorem sreTolerantIdentityTester_correct {A : Type*} [Fintype A] [DecidableEq A]
    (r : SRE A) {ε : ℝ} (hε : 0 < ε) :
    IsTolerantL1Tester (sreTolerantIdentityTester r ε) r.eval ε (5 * ε / 3) (1 / 5) := by
  set θ := sreTruncLen r (ε / 6)
  have hfin := valiantL1Tester_tolerant (truncPMF θ r.eval) (ε₁ := ε) (ε₂ := 4 * ε / 3)
    (by linarith)
  have hlift := isTolerantL1Tester_liftTrunc θ
    (valiantL1Tester (truncPMF θ r.eval) ε (4 * ε / 3)) r.eval
    (ε₁ := ε) (ε₂ := 4 * ε / 3) (δ := 1 / 5)
    (fun p hp ↦ by linarith [hfin.1 p hp]) hfin.2
  have htail : tailMass r.eval θ < ε / 6 := tailMass_sreTruncLen_lt r (by linarith)
  refine ⟨hlift.accept, fun P hP ↦ hlift.reject P (by linarith)⟩

end ConcreteL1Testers

end

end Papers.arxiv_2508_03826
