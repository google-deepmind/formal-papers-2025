module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sibo Zhang, Bruno Clerckx, David Vargas,
"SIC-Free Rate-Splitting Multiple Access: Constellation-Constrained Optimization and Application
to Large-Scale Systems", arXiv:2506.12668 (v2), https://arxiv.org/abs/2506.12668v2.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2506_12668.SystemModel

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Achievable Rates of SIC-Based and SIC-Free RSMA (`arXiv:2506.12668v2`)

Formalization of Section III-B (`Achievable Rate of RSMA`, Eqs. (7)–(19),
`main.tex` lines 171–274) of Sibo Zhang, Bruno Clerckx, and David
Vargas, *SIC-Free Rate-Splitting Multiple Access: Constellation-Constrained Optimization and
Application to Large-Scale Systems* (`arXiv:2506.12668v2`). All results are proved under standard
Lean axioms on top of `Papers.arxiv_2506_12668.SystemModel` and
`PaperLib.InformationTheory.Entropy.ConstellationChannel`.

## Main declarations and source correspondence

- **Exact & approximate RSMA achievable rates (Eqs. (7)–(16))**:
  `commonRateUser`, `commonRate`, `privateRateSIC`, `privateRateSICFree`, `commonRateUserApprox`,
  `commonRateApprox`, `privateRateSICApprox`, `privateRateSICFreeApprox`, with full
  Gaussian-expectation, conditional-entropy, and mutual-information expansions.
- **Sharp alphabet upper bounds and exact non-negativity**:
  `constellationCondEntropyApprox_le_prod_add`, `constellationCondEntropy_le_prod_add`,
  `constellationMutualInfo_le_prod_add`, `commonRateUser_le_log2`, `commonRate_le_log2`,
  `privateRateSIC_le_log2`, `privateRateSICFree_le_log2`, `commonRateUserApprox_le_log2`,
  `commonRateApprox_le_log2`, `privateRateSICApprox_le_log2`, `privateRateSICFreeApprox_le_log2`,
  `commonRateUser_nonneg`, `commonRate_nonneg`, `privateRateSIC_nonneg`,
  `privateRateSICFree_nonneg`.
- **User rate loss, exact SIC dominance, and Eq. (18) counterexample (Eqs. (17)–(18))**:
  `userRateSIC_sub_userRateSICFree`, `userRateSICApprox_sub_userRateSICFreeApprox`,
  `privateRateSICFree_le_privateRateSIC`, and `eq18_printed_order_counterexample`.
- **SDMA specialization**: `commonRateUserApprox_eq_zero_of_pc_eq_zero`,
  `privateRateSICFreeApprox_eq_privateRateSICApprox_of_pc_eq_zero`,
  `commonRateUser_eq_zero_of_pc_eq_zero`, `privateRateSICFree_eq_privateRateSIC_of_pc_eq_zero`.
- **Strong common-interference limit (Eq. (19))**:
  `tendsto_privateRateSICFreeApprox_atTop` and `tendsto_privateRateSICFree_atTop`.
- **Non-vacuity witness**: `rsma_achievable_rates_witness`.

## Formalization Notes

- **Eq. (18) (`main.tex` lines 258–262, `arXiv:2506.12668v2`)**: The printed expansion swaps the
  two mutual information terms, writing $R_k^{\mathrm{SIC}} - R_k^{\mathrm{SIC\text{-}free}} =
  I(s_k; y_k) - I(s_k; y_k \mid s_{\mathrm{c}}) \le 0$ instead of $I(s_k; y_k \mid s_{\mathrm{c}})
  - I(s_k; y_k) \ge 0$. Theorem `privateRateSICFree_le_privateRateSIC` proves exact dominance
  $R_{\mathrm{p}, k}^{\mathrm{SIC\text{-}free}} \le R_{\mathrm{p}, k}^{\mathrm{SIC}}$, and
  `eq18_printed_order_counterexample` refutes the printed swapped order strictly on a concrete
  single-user BPSK system for both exact and approximate rates.
-/

public section

open Filter MeasureTheory Real Finset InformationTheory
open scoped BigOperators Topology

namespace Papers.arxiv_2506_12668

/-! ### Section 1: Exact and Approximate RSMA Achievable Rates (Eqs. (7)–(16)) -/

section RateDefinitions

variable {nT K : ℕ}

/-- Exact achievable rate $R_{\mathrm{c}, k}$ of the common stream decoded at user $k$. -/
noncomputable def commonRateUser (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ) (Xc : Finset ℂ)
    (Xp : Fin K → Finset ℂ) (σ : ℝ) (k : Fin K) : ℝ :=
  log2 (Xc.card : ℝ) -
    constellationCondEntropy (Xc ×ˢ piConstellation univ Xp) (jointEffSignal P h univ k) σ +
    constellationCondEntropy (piConstellation univ Xp) (privateEffSignal P h univ k) σ
theorem commonRateUser_def (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ) (Xc : Finset ℂ)
    (Xp : Fin K → Finset ℂ) (σ : ℝ) (k : Fin K) :
    commonRateUser P h Xc Xp σ k = log2 (Xc.card : ℝ) -
      constellationCondEntropy (Xc ×ˢ piConstellation univ Xp) (jointEffSignal P h univ k) σ +
      constellationCondEntropy (piConstellation univ Xp) (privateEffSignal P h univ k) σ := by rfl

/-- Exact common stream achievable rate $R_{\mathrm{c}} = \min_k R_{\mathrm{c}, k}$. -/
noncomputable def commonRate [NeZero K] (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    (Xc : Finset ℂ) (Xp : Fin K → Finset ℂ) (σ : ℝ) : ℝ :=
  univ.inf' univ_nonempty (commonRateUser P h Xc Xp σ)
theorem commonRate_def [NeZero K] (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    (Xc : Finset ℂ) (Xp : Fin K → Finset ℂ) (σ : ℝ) :
    commonRate P h Xc Xp σ = univ.inf' univ_nonempty (commonRateUser P h Xc Xp σ) := by rfl
theorem commonRate_le_commonRateUser [NeZero K] (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    (Xc : Finset ℂ) (Xp : Fin K → Finset ℂ) (σ : ℝ) (k : Fin K) :
    commonRate P h Xc Xp σ ≤ commonRateUser P h Xc Xp σ k :=
  inf'_le (commonRateUser P h Xc Xp σ) (mem_univ k)
@[simp, grind =]
theorem le_commonRate_iff [NeZero K] {P : RSMAPrecoder nT K} {h : Fin K → Fin nT → ℂ}
    {Xc : Finset ℂ} {Xp : Fin K → Finset ℂ} {σ r : ℝ} :
    r ≤ commonRate P h Xc Xp σ ↔ ∀ k : Fin K, r ≤ commonRateUser P h Xc Xp σ k := by
  simp [commonRate]
theorem exists_eq_commonRate [NeZero K] (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    (Xc : Finset ℂ) (Xp : Fin K → Finset ℂ) (σ : ℝ) :
    ∃ k : Fin K, commonRateUser P h Xc Xp σ k = commonRate P h Xc Xp σ :=
  let ⟨k, _, hk⟩ := exists_mem_eq_inf' univ_nonempty (commonRateUser P h Xc Xp σ); ⟨k, hk.symm⟩

/-- Exact private stream achievable rate $R_{\mathrm{p}, k}^{\mathrm{SIC}}$ at user $k$. -/
noncomputable def privateRateSIC (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    (Xp : Fin K → Finset ℂ) (σ : ℝ) (k : Fin K) : ℝ :=
  log2 ((Xp k).card : ℝ) -
    constellationCondEntropy (piConstellation univ Xp) (privateEffSignal P h univ k) σ +
    constellationCondEntropy (piConstellation (univ.erase k) Xp)
      (privateEffSignal P h (univ.erase k) k) σ
theorem privateRateSIC_def (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    (Xp : Fin K → Finset ℂ) (σ : ℝ) (k : Fin K) :
    privateRateSIC P h Xp σ k = log2 ((Xp k).card : ℝ) -
      constellationCondEntropy (piConstellation univ Xp) (privateEffSignal P h univ k) σ +
      constellationCondEntropy (piConstellation (univ.erase k) Xp)
        (privateEffSignal P h (univ.erase k) k) σ := by rfl

/-- Exact private stream achievable rate $R_{\mathrm{p}, k}^{\mathrm{SIC\text{-}free}}$. -/
noncomputable def privateRateSICFree (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    (Xc : Finset ℂ) (Xp : Fin K → Finset ℂ) (σ : ℝ) (k : Fin K) : ℝ :=
  log2 ((Xp k).card : ℝ) -
    constellationCondEntropy (Xc ×ˢ piConstellation univ Xp) (jointEffSignal P h univ k) σ +
    constellationCondEntropy (Xc ×ˢ piConstellation (univ.erase k) Xp)
      (jointEffSignal P h (univ.erase k) k) σ
theorem privateRateSICFree_def (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ) (Xc : Finset ℂ)
    (Xp : Fin K → Finset ℂ) (σ : ℝ) (k : Fin K) :
    privateRateSICFree P h Xc Xp σ k = log2 ((Xp k).card : ℝ) -
      constellationCondEntropy (Xc ×ˢ piConstellation univ Xp) (jointEffSignal P h univ k) σ +
      constellationCondEntropy (Xc ×ˢ piConstellation (univ.erase k) Xp)
        (jointEffSignal P h (univ.erase k) k) σ := by rfl

/-- Jensen-approximated common-stream achievable rate $R_{\mathrm{c}, k}^{\mathrm{approx.}}$. -/
noncomputable def commonRateUserApprox (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    (Xc : Finset ℂ) (Xp : Fin K → Finset ℂ) (σ : ℝ) (k : Fin K) : ℝ :=
  log2 (Xc.card : ℝ) -
    constellationCondEntropyApprox (Xc ×ˢ piConstellation univ Xp) (jointEffSignal P h univ k) σ +
    constellationCondEntropyApprox (piConstellation univ Xp) (privateEffSignal P h univ k) σ
theorem commonRateUserApprox_def (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ) (Xc : Finset ℂ)
    (Xp : Fin K → Finset ℂ) (σ : ℝ) (k : Fin K) :
    commonRateUserApprox P h Xc Xp σ k = log2 (Xc.card : ℝ) -
      constellationCondEntropyApprox (Xc ×ˢ piConstellation univ Xp) (jointEffSignal P h univ k) σ +
      constellationCondEntropyApprox (piConstellation univ Xp) (privateEffSignal P h univ k) σ := by
  rfl

/-- Jensen-approximated common stream achievable rate $R_{\mathrm{c}}^{\mathrm{approx.}}$. -/
noncomputable def commonRateApprox [NeZero K] (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    (Xc : Finset ℂ) (Xp : Fin K → Finset ℂ) (σ : ℝ) : ℝ :=
  univ.inf' univ_nonempty (commonRateUserApprox P h Xc Xp σ)
theorem commonRateApprox_def [NeZero K] (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    (Xc : Finset ℂ) (Xp : Fin K → Finset ℂ) (σ : ℝ) :
    commonRateApprox P h Xc Xp σ =
      univ.inf' univ_nonempty (commonRateUserApprox P h Xc Xp σ) := by rfl
theorem commonRateApprox_le_commonRateUserApprox [NeZero K] (P : RSMAPrecoder nT K)
    (h : Fin K → Fin nT → ℂ) (Xc : Finset ℂ) (Xp : Fin K → Finset ℂ) (σ : ℝ) (k : Fin K) :
    commonRateApprox P h Xc Xp σ ≤ commonRateUserApprox P h Xc Xp σ k :=
  inf'_le (commonRateUserApprox P h Xc Xp σ) (mem_univ k)
@[simp, grind =]
theorem le_commonRateApprox_iff [NeZero K] {P : RSMAPrecoder nT K} {h : Fin K → Fin nT → ℂ}
    {Xc : Finset ℂ} {Xp : Fin K → Finset ℂ} {σ r : ℝ} :
    r ≤ commonRateApprox P h Xc Xp σ ↔ ∀ k : Fin K, r ≤ commonRateUserApprox P h Xc Xp σ k := by
  simp [commonRateApprox]
theorem exists_eq_commonRateApprox [NeZero K] (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    (Xc : Finset ℂ) (Xp : Fin K → Finset ℂ) (σ : ℝ) :
    ∃ k : Fin K, commonRateUserApprox P h Xc Xp σ k = commonRateApprox P h Xc Xp σ :=
  let ⟨k, _, hk⟩ := exists_mem_eq_inf' univ_nonempty (commonRateUserApprox P h Xc Xp σ)
  ⟨k, hk.symm⟩

/-- Jensen-approximated SIC private stream achievable rate at user $k$. -/
noncomputable def privateRateSICApprox (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    (Xp : Fin K → Finset ℂ) (σ : ℝ) (k : Fin K) : ℝ :=
  log2 ((Xp k).card : ℝ) -
    constellationCondEntropyApprox (piConstellation univ Xp) (privateEffSignal P h univ k) σ +
    constellationCondEntropyApprox (piConstellation (univ.erase k) Xp)
      (privateEffSignal P h (univ.erase k) k) σ
theorem privateRateSICApprox_def (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    (Xp : Fin K → Finset ℂ) (σ : ℝ) (k : Fin K) :
    privateRateSICApprox P h Xp σ k = log2 ((Xp k).card : ℝ) -
      constellationCondEntropyApprox (piConstellation univ Xp) (privateEffSignal P h univ k) σ +
      constellationCondEntropyApprox (piConstellation (univ.erase k) Xp)
        (privateEffSignal P h (univ.erase k) k) σ := by rfl

/-- Jensen-approximated SIC-free private stream achievable rate at user $k$. -/
noncomputable def privateRateSICFreeApprox (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    (Xc : Finset ℂ) (Xp : Fin K → Finset ℂ) (σ : ℝ) (k : Fin K) : ℝ :=
  log2 ((Xp k).card : ℝ) -
    constellationCondEntropyApprox (Xc ×ˢ piConstellation univ Xp) (jointEffSignal P h univ k) σ +
    constellationCondEntropyApprox (Xc ×ˢ piConstellation (univ.erase k) Xp)
      (jointEffSignal P h (univ.erase k) k) σ
theorem privateRateSICFreeApprox_def (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    (Xc : Finset ℂ) (Xp : Fin K → Finset ℂ) (σ : ℝ) (k : Fin K) :
    privateRateSICFreeApprox P h Xc Xp σ k = log2 ((Xp k).card : ℝ) -
      constellationCondEntropyApprox (Xc ×ˢ piConstellation univ Xp) (jointEffSignal P h univ k) σ +
      constellationCondEntropyApprox (Xc ×ˢ piConstellation (univ.erase k) Xp)
        (jointEffSignal P h (univ.erase k) k) σ := by rfl

/-! #### Explicit Formula Expansions (Eqs. (7)–(16)) -/

/-- Exact full Gaussian-expectation expression for `commonRateUser`. -/
theorem commonRateUser_eq_paper_eq7 (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    (Xc : Finset ℂ) (Xp : Fin K → Finset ℂ) (σ : ℝ) (k : Fin K) :
    commonRateUser P h Xc Xp σ k = log2 (Xc.card : ℝ) -
      (1 / ((Xc ×ˢ piConstellation univ Xp).card : ℝ)) *
        ∑ m ∈ Xc ×ˢ piConstellation univ Xp, complexGaussianExpect σ (fun n ↦ log2
          (∑ l ∈ Xc ×ˢ piConstellation univ Xp, exp (-Complex.normSq
            (symDiff (jointEffSignal P h univ k m) (jointEffSignal P h univ k l) + n) / σ ^ 2))) +
      (1 / ((piConstellation univ Xp).card : ℝ)) *
        ∑ m ∈ piConstellation univ Xp, complexGaussianExpect σ (fun n ↦ log2
          (∑ l ∈ piConstellation univ Xp, exp (-Complex.normSq
            (symDiff (privateEffSignal P h univ k m) (privateEffSignal P h univ k l) + n) /
              σ ^ 2))) := by
  rw [commonRateUser_def, constellationCondEntropy_eq_paper_eq5,
    constellationCondEntropy_eq_paper_eq5]; ring

/-- Exact full Gaussian-expectation expression for `privateRateSIC`. -/
theorem privateRateSIC_eq_paper_eq8 (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    (Xp : Fin K → Finset ℂ) (σ : ℝ) (k : Fin K) :
    privateRateSIC P h Xp σ k = log2 ((Xp k).card : ℝ) -
      (1 / ((piConstellation univ Xp).card : ℝ)) *
        ∑ m ∈ piConstellation univ Xp, complexGaussianExpect σ (fun n ↦ log2
          (∑ l ∈ piConstellation univ Xp, exp (-Complex.normSq
            (symDiff (privateEffSignal P h univ k m) (privateEffSignal P h univ k l) + n) /
              σ ^ 2))) +
      (1 / ((piConstellation (univ.erase k) Xp).card : ℝ)) *
        ∑ m ∈ piConstellation (univ.erase k) Xp, complexGaussianExpect σ (fun n ↦ log2
          (∑ l ∈ piConstellation (univ.erase k) Xp, exp (-Complex.normSq
            (symDiff (privateEffSignal P h (univ.erase k) k m)
              (privateEffSignal P h (univ.erase k) k l) + n) / σ ^ 2))) := by
  rw [privateRateSIC_def, constellationCondEntropy_eq_paper_eq5,
    constellationCondEntropy_eq_paper_eq5]; ring

/-- Exact full Gaussian-expectation expression for `privateRateSICFree`. -/
theorem privateRateSICFree_eq_paper_eq9 (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    (Xc : Finset ℂ) (Xp : Fin K → Finset ℂ) (σ : ℝ) (k : Fin K) :
    privateRateSICFree P h Xc Xp σ k = log2 ((Xp k).card : ℝ) -
      (1 / ((Xc ×ˢ piConstellation univ Xp).card : ℝ)) *
        ∑ m ∈ Xc ×ˢ piConstellation univ Xp, complexGaussianExpect σ (fun n ↦ log2
          (∑ l ∈ Xc ×ˢ piConstellation univ Xp, exp (-Complex.normSq
            (symDiff (jointEffSignal P h univ k m) (jointEffSignal P h univ k l) + n) / σ ^ 2))) +
      (1 / ((Xc ×ˢ piConstellation (univ.erase k) Xp).card : ℝ)) *
        ∑ m ∈ Xc ×ˢ piConstellation (univ.erase k) Xp, complexGaussianExpect σ (fun n ↦ log2
          (∑ l ∈ Xc ×ˢ piConstellation (univ.erase k) Xp, exp (-Complex.normSq
            (symDiff (jointEffSignal P h (univ.erase k) k m)
              (jointEffSignal P h (univ.erase k) k l) + n) / σ ^ 2))) := by
  rw [privateRateSICFree_def, constellationCondEntropy_eq_paper_eq5,
    constellationCondEntropy_eq_paper_eq5]; ring

private lemma log2_card_pi_sub_erase {Xp : Fin K → Finset ℂ}
    (hXp : ∀ a : Fin K, (Xp a).Nonempty) (k : Fin K) :
    log2 ((piConstellation univ Xp).card : ℝ) -
      log2 ((piConstellation (univ.erase k) Xp).card : ℝ) = log2 ((Xp k).card : ℝ) := by
  have h1 : (piConstellation univ Xp).card =
      (Xp k).card * (piConstellation (univ.erase k) Xp).card := by
    simp only [card_piConstellation]
    exact (mul_prod_erase univ (fun a ↦ (Xp a).card) (mem_univ k)).symm
  rw [h1, Nat.cast_mul, log2_mul (Nat.cast_ne_zero.mpr (hXp k).card_ne_zero)
    (Nat.cast_ne_zero.mpr (piConstellation_nonempty _ fun a _ ↦ hXp a).card_ne_zero)]; ring

private lemma log2_card_prod_pi {Xc : Finset ℂ} {Xp : Fin K → Finset ℂ} (hXc : Xc.Nonempty)
    (hXp : ∀ a, (Xp a).Nonempty) (M : Finset (Fin K)) :
    log2 ((Xc ×ˢ piConstellation M Xp).card : ℝ) =
      log2 (Xc.card : ℝ) + log2 ((piConstellation M Xp).card : ℝ) := by
  rw [card_product, Nat.cast_mul, log2_mul (Nat.cast_ne_zero.mpr hXc.card_ne_zero)
    (Nat.cast_ne_zero.mpr (piConstellation_nonempty _ fun a _ ↦ hXp a).card_ne_zero)]

/-- Entropy-difference expansion for `commonRateUser`. -/
theorem commonRateUser_eq_condEntropy_sub (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    {Xc : Finset ℂ} {Xp : Fin K → Finset ℂ} (hXc : Xc.Nonempty) (hXp : ∀ a, (Xp a).Nonempty)
    (σ : ℝ) (k : Fin K) :
    commonRateUser P h Xc Xp σ k = log2 ((Xc ×ˢ piConstellation univ Xp).card : ℝ) -
      constellationCondEntropy (Xc ×ˢ piConstellation univ Xp) (jointEffSignal P h univ k) σ -
      log2 ((piConstellation univ Xp).card : ℝ) +
      constellationCondEntropy (piConstellation univ Xp) (privateEffSignal P h univ k) σ := by
  rw [commonRateUser_def, log2_card_prod_pi hXc hXp]; ring

/-- Chain-rule mutual information difference identity for `commonRateUser`. -/
theorem commonRateUser_eq_mutualInfo_sub (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    {Xc : Finset ℂ} {Xp : Fin K → Finset ℂ} (hXc : Xc.Nonempty) (hXp : ∀ a, (Xp a).Nonempty)
    (σ : ℝ) (k : Fin K) :
    commonRateUser P h Xc Xp σ k =
      constellationMutualInfo (Xc ×ˢ piConstellation univ Xp) (jointEffSignal P h univ k) σ -
      constellationMutualInfo (piConstellation univ Xp) (privateEffSignal P h univ k) σ := by
  rw [commonRateUser_eq_condEntropy_sub P h hXc hXp σ k, constellationMutualInfo_eq_paper_eq4,
    constellationMutualInfo_eq_paper_eq4]; ring

/-- Entropy-difference expansion for `privateRateSIC`. -/
theorem privateRateSIC_eq_condEntropy_sub (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    {Xp : Fin K → Finset ℂ} (hXp : ∀ a, (Xp a).Nonempty) (σ : ℝ) (k : Fin K) :
    privateRateSIC P h Xp σ k = log2 ((piConstellation univ Xp).card : ℝ) -
      constellationCondEntropy (piConstellation univ Xp) (privateEffSignal P h univ k) σ -
      log2 ((piConstellation (univ.erase k) Xp).card : ℝ) +
      constellationCondEntropy (piConstellation (univ.erase k) Xp)
        (privateEffSignal P h (univ.erase k) k) σ := by
  rw [privateRateSIC_def, ← log2_card_pi_sub_erase hXp k]; ring

/-- Mutual information difference identity for `privateRateSIC`. -/
theorem privateRateSIC_eq_mutualInfo_sub (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    {Xp : Fin K → Finset ℂ} (hXp : ∀ a, (Xp a).Nonempty) (σ : ℝ) (k : Fin K) :
    privateRateSIC P h Xp σ k =
      constellationMutualInfo (piConstellation univ Xp) (privateEffSignal P h univ k) σ -
      constellationMutualInfo (piConstellation (univ.erase k) Xp)
        (privateEffSignal P h (univ.erase k) k) σ := by
  rw [privateRateSIC_eq_condEntropy_sub P h hXp σ k, constellationMutualInfo_eq_paper_eq4,
    constellationMutualInfo_eq_paper_eq4]; ring

/-- Entropy-difference expansion for `privateRateSICFree`. -/
theorem privateRateSICFree_eq_condEntropy_sub (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    {Xc : Finset ℂ} {Xp : Fin K → Finset ℂ} (hXc : Xc.Nonempty) (hXp : ∀ a, (Xp a).Nonempty)
    (σ : ℝ) (k : Fin K) :
    privateRateSICFree P h Xc Xp σ k = log2 ((Xc ×ˢ piConstellation univ Xp).card : ℝ) -
      constellationCondEntropy (Xc ×ˢ piConstellation univ Xp) (jointEffSignal P h univ k) σ -
      log2 ((Xc ×ˢ piConstellation (univ.erase k) Xp).card : ℝ) +
      constellationCondEntropy (Xc ×ˢ piConstellation (univ.erase k) Xp)
        (jointEffSignal P h (univ.erase k) k) σ := by
  rw [privateRateSICFree_def, log2_card_prod_pi hXc hXp, log2_card_prod_pi hXc hXp,
    ← log2_card_pi_sub_erase hXp k]; ring

/-- Mutual information difference identity for `privateRateSICFree`. -/
theorem privateRateSICFree_eq_mutualInfo_sub (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    {Xc : Finset ℂ} {Xp : Fin K → Finset ℂ} (hXc : Xc.Nonempty) (hXp : ∀ a, (Xp a).Nonempty)
    (σ : ℝ) (k : Fin K) :
    privateRateSICFree P h Xc Xp σ k =
      constellationMutualInfo (Xc ×ˢ piConstellation univ Xp) (jointEffSignal P h univ k) σ -
      constellationMutualInfo (Xc ×ˢ piConstellation (univ.erase k) Xp)
        (jointEffSignal P h (univ.erase k) k) σ := by
  rw [privateRateSICFree_eq_condEntropy_sub P h hXc hXp σ k, constellationMutualInfo_eq_paper_eq4,
    constellationMutualInfo_eq_paper_eq4]; ring

/-- Approximate entropy-difference expansion for `commonRateUserApprox`. -/
theorem commonRateUserApprox_eq_condEntropyApprox_sub (P : RSMAPrecoder nT K)
    (h : Fin K → Fin nT → ℂ) {Xc : Finset ℂ} {Xp : Fin K → Finset ℂ} (hXc : Xc.Nonempty)
    (hXp : ∀ a, (Xp a).Nonempty) (σ : ℝ) (k : Fin K) :
    commonRateUserApprox P h Xc Xp σ k = log2 ((Xc ×ˢ piConstellation univ Xp).card : ℝ) -
      constellationCondEntropyApprox (Xc ×ˢ piConstellation univ Xp) (jointEffSignal P h univ k) σ -
      log2 ((piConstellation univ Xp).card : ℝ) +
      constellationCondEntropyApprox (piConstellation univ Xp) (privateEffSignal P h univ k) σ := by
  rw [commonRateUserApprox_def, log2_card_prod_pi hXc hXp]; ring

/-- Approximate entropy-difference expansion for `privateRateSICApprox`. -/
theorem privateRateSICApprox_eq_condEntropyApprox_sub (P : RSMAPrecoder nT K)
    (h : Fin K → Fin nT → ℂ) {Xp : Fin K → Finset ℂ} (hXp : ∀ a, (Xp a).Nonempty) (σ : ℝ)
    (k : Fin K) :
    privateRateSICApprox P h Xp σ k = log2 ((piConstellation univ Xp).card : ℝ) -
      constellationCondEntropyApprox (piConstellation univ Xp) (privateEffSignal P h univ k) σ -
      log2 ((piConstellation (univ.erase k) Xp).card : ℝ) +
      constellationCondEntropyApprox (piConstellation (univ.erase k) Xp)
        (privateEffSignal P h (univ.erase k) k) σ := by
  rw [privateRateSICApprox_def, ← log2_card_pi_sub_erase hXp k]; ring

/-- Approximate entropy-difference expansion for `privateRateSICFreeApprox`. -/
theorem privateRateSICFreeApprox_eq_condEntropyApprox_sub (P : RSMAPrecoder nT K)
    (h : Fin K → Fin nT → ℂ) {Xc : Finset ℂ} {Xp : Fin K → Finset ℂ} (hXc : Xc.Nonempty)
    (hXp : ∀ a, (Xp a).Nonempty) (σ : ℝ) (k : Fin K) :
    privateRateSICFreeApprox P h Xc Xp σ k = log2 ((Xc ×ˢ piConstellation univ Xp).card : ℝ) -
      constellationCondEntropyApprox (Xc ×ˢ piConstellation univ Xp) (jointEffSignal P h univ k) σ -
      log2 ((Xc ×ˢ piConstellation (univ.erase k) Xp).card : ℝ) +
      constellationCondEntropyApprox (Xc ×ˢ piConstellation (univ.erase k) Xp)
        (jointEffSignal P h (univ.erase k) k) σ := by
  rw [privateRateSICFreeApprox_def, log2_card_prod_pi hXc hXp, log2_card_prod_pi hXc hXp,
    ← log2_card_pi_sub_erase hXp k]; ring

end RateDefinitions

/-! ### Section 2: Product Monotonicity, Sharp Upper Bounds, and Exact Non-Negativity -/

section BoundsAndNonnegativity

private structure FinsetBij {α β : Type*} (X : Finset α) (Y : Finset β) where
  toFun : α → β
  mem : ∀ a ∈ X, toFun a ∈ Y
  inj : ∀ a₁ ∈ X, ∀ a₂ ∈ X, toFun a₁ = toFun a₂ → a₁ = a₂
  surj : ∀ b ∈ Y, ∃ a ∈ X, toFun a = b

private lemma FinsetBij.card_eq {α β : Type*} {X : Finset α} {Y : Finset β}
    (e : FinsetBij X Y) : X.card = Y.card :=
  card_nbij e.toFun e.mem e.inj fun b hb ↦ by
    rcases e.surj b (mem_coe.mp hb) with ⟨a, ha, rfl⟩; exact ⟨a, mem_coe.mpr ha, rfl⟩

private lemma FinsetBij.sum_eq {α β M : Type*} [AddCommMonoid M] {X : Finset α} {Y : Finset β}
    (e : FinsetBij X Y) (f : α → M) (g : β → M) (hfg : ∀ a ∈ X, f a = g (e.toFun a)) :
    ∑ a ∈ X, f a = ∑ b ∈ Y, g b :=
  sum_nbij e.toFun e.mem e.inj (fun b hb ↦ by
    rcases e.surj b (mem_coe.mp hb) with ⟨a, ha, rfl⟩; exact ⟨a, mem_coe.mpr ha, rfl⟩) hfg

private lemma condEntropy_congr_bij {α β : Type*} {X : Finset α} {Y : Finset β}
    {effX : α → ℂ} {effY : β → ℂ} (e : FinsetBij X Y)
    (heff : ∀ a ∈ X, effY (e.toFun a) = effX a) (σ : ℝ) :
    constellationCondEntropy X effX σ = constellationCondEntropy Y effY σ := by
  rw [constellationCondEntropy_def, constellationCondEntropy_def, e.card_eq]; congr 2
  refine e.sum_eq _ _ fun a ha ↦ ?_
  congr 1; ext n; congr 1; exact e.sum_eq _ _ fun a' ha' ↦ by rw [heff a ha, heff a' ha']

private lemma condEntropyApprox_congr_bij {α β : Type*} {X : Finset α} {Y : Finset β}
    {effX : α → ℂ} {effY : β → ℂ} (e : FinsetBij X Y)
    (heff : ∀ a ∈ X, effY (e.toFun a) = effX a) (σ : ℝ) :
    constellationCondEntropyApprox X effX σ = constellationCondEntropyApprox Y effY σ := by
  rw [constellationCondEntropyApprox_def, constellationCondEntropyApprox_def, e.card_eq]; congr 1
  refine e.sum_eq _ _ fun a ha ↦ ?_
  congr 1; exact e.sum_eq _ _ fun a' ha' ↦ by rw [heff a ha, heff a' ha']

private lemma mutualInfo_congr_bij {α β : Type*} {X : Finset α} {Y : Finset β}
    {effX : α → ℂ} {effY : β → ℂ} (e : FinsetBij X Y)
    (heff : ∀ a ∈ X, effY (e.toFun a) = effX a) (σ : ℝ) :
    constellationMutualInfo X effX σ = constellationMutualInfo Y effY σ := by
  rw [constellationMutualInfo_def, constellationMutualInfo_def, e.card_eq,
    condEntropy_congr_bij e heff σ]

private lemma norm_logb_sum_exp_mul_pdf_le {ι : Type*} {X : Finset ι} (eff : ι → ℂ) {σ : ℝ}
    (hσ : 0 < σ) {m : ι} (hm : m ∈ X) (n : ℂ) :
    ‖logb 2 (∑ l ∈ X, exp (-Complex.normSq (eff m - eff l + n) / σ ^ 2)) *
        complexGaussianPDF (σ ^ 2) n‖ ≤
      (log 2)⁻¹ * (log (X.card : ℝ) * complexGaussianPDF (σ ^ 2) n +
        complexGaussianPDF (σ ^ 2) n * (Complex.normSq n / σ ^ 2)) := by
  have hv : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  have hcard_ge : (1 : ℝ) ≤ X.card := by exact_mod_cast card_pos.mpr ⟨m, hm⟩
  set S : ℝ := ∑ l ∈ X, exp (-Complex.normSq (eff m - eff l + n) / σ ^ 2)
  have hS_pos : 0 < S := sum_pos (fun _ _ ↦ exp_pos _) ⟨m, hm⟩
  have h_upper : log S ≤ log (X.card : ℝ) := log_le_log hS_pos <| by
    have hle : ∀ l ∈ X, exp (-Complex.normSq (eff m - eff l + n) / σ ^ 2) ≤ (1 : ℝ) := fun _ _ ↦
      exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Complex.normSq_nonneg _)) hv.le)
    simpa only [sum_const, nsmul_eq_mul, mul_one] using sum_le_sum hle
  have h_lower : -(Complex.normSq n / σ ^ 2) ≤ log S := by
    have h1 := single_le_sum (s := X)
      (fun l _ ↦ (exp_pos (-Complex.normSq (eff m - eff l + n) / σ ^ 2)).le) hm
    rw [sub_self, zero_add, neg_div] at h1
    simpa only [log_exp] using log_le_log (exp_pos _) h1
  have habs : |log S| ≤ log (X.card : ℝ) + Complex.normSq n / σ ^ 2 := abs_le.mpr
    ⟨by linarith [log_nonneg hcard_ge, div_nonneg (Complex.normSq_nonneg n) hv.le],
      by linarith [div_nonneg (Complex.normSq_nonneg n) hv.le]⟩
  have hgp : 0 ≤ complexGaussianPDF (σ ^ 2) n := complexGaussianPDF_nonneg hv.le n
  rw [norm_eq_abs, abs_mul, abs_of_nonneg hgp, logb, abs_div, abs_of_pos hlog2]
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right habs hlog2.le) hgp).trans_eq
    (by ring)

private lemma integrable_logb_sum_exp_mul_pdf {ι : Type*} {X : Finset ι} (eff : ι → ℂ)
    {σ : ℝ} (hσ : 0 < σ) {m : ι} (hm : m ∈ X) :
    Integrable (fun n : ℂ ↦ logb 2 (∑ l ∈ X, exp (-Complex.normSq (eff m - eff l + n) / σ ^ 2)) *
        complexGaussianPDF (σ ^ 2) n) := by
  have hv : 0 < σ ^ 2 := sq_pos_of_pos hσ
  let S : ℂ → ℝ := fun n ↦ ∑ l ∈ X, exp (-Complex.normSq (eff m - eff l + n) / σ ^ 2)
  have hS_pos : ∀ n, 0 < S n := fun n ↦ sum_pos (fun _ _ ↦ exp_pos _) ⟨m, hm⟩
  have hS_cont : Continuous S := continuous_finsetSum _ fun _ _ ↦ continuous_exp.comp
    ((Complex.continuous_normSq.comp (continuous_const.add continuous_id)).neg.div_const _)
  have hae : AEStronglyMeasurable (fun n : ℂ ↦ logb 2 (S n) * complexGaussianPDF (σ ^ 2) n)
      volume :=
    ((((hS_cont.log fun n ↦ (hS_pos n).ne').div_const (log 2)).mul
      (continuous_complexGaussianPDF (σ ^ 2)))).aestronglyMeasurable
  exact ((((integrable_complexGaussianPDF hv.le).const_mul _).add
      (integrable_complexGaussianPDF_mul_normSq_div hv)).const_mul _).mono' hae
    (ae_of_all _ fun n ↦ norm_logb_sum_exp_mul_pdf_le eff hσ hm n)

private lemma logb_sum_exp_le_prod_add {α β : Type*} {A : Finset α} {B : Finset β}
    (f : α → ℂ) (g : β → ℂ) {a : α} (ha : a ∈ A) {b : β} (hb : b ∈ B) (n : ℂ) (d : ℝ) :
    logb 2 (∑ b' ∈ B, exp (-Complex.normSq (g b - g b' + n) / d)) ≤
      logb 2 (∑ q ∈ A ×ˢ B,
        exp (-Complex.normSq ((f a + g b) - (f q.1 + g q.2) + n) / d)) := by
  refine logb_le_logb_of_le one_lt_two (sum_pos (fun _ _ ↦ exp_pos _) ⟨b, hb⟩) ?_
  rw [sum_product, show ∑ b' ∈ B, exp (-Complex.normSq (g b - g b' + n) / d) = ∑ b' ∈ B,
    exp (-Complex.normSq ((f a + g b) - (f a + g b') + n) / d) from
    sum_congr rfl fun _ _ ↦ by congr 4; ring]
  exact single_le_sum (f := fun a' ↦ ∑ b' ∈ B,
      exp (-Complex.normSq ((f a + g b) - (f a' + g b') + n) / d))
    (fun _ _ ↦ sum_nonneg fun _ _ ↦ (exp_pos _).le) ha

/-- Product-constellation monotonicity for `constellationCondEntropyApprox`: adding an independent
additive constellation factor `A` with map `f` cannot decrease approximate conditional entropy. -/
theorem constellationCondEntropyApprox_le_prod_add {α β : Type*} {A : Finset α} {B : Finset β}
    (hA : A.Nonempty) (hB : B.Nonempty) (f : α → ℂ) (g : β → ℂ) (σ : ℝ) :
    constellationCondEntropyApprox B g σ ≤
      constellationCondEntropyApprox (A ×ˢ B) (fun x ↦ f x.1 + g x.2) σ := by
  have hA_p : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  have hB_p : (0 : ℝ) < B.card := Nat.cast_pos.mpr hB.card_pos
  rw [constellationCondEntropyApprox_def, constellationCondEntropyApprox_def, card_product,
    Nat.cast_mul, sum_product]
  have hsum : (A.card : ℝ) * ∑ b ∈ B,
      logb 2 (∑ b' ∈ B, exp (-Complex.normSq (g b - g b') / (2 * σ ^ 2))) ≤
      ∑ a ∈ A, ∑ b ∈ B, logb 2 (∑ q ∈ A ×ˢ B,
        exp (-Complex.normSq ((f a + g b) - (f q.1 + g q.2)) / (2 * σ ^ 2))) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun a ha ↦ sum_le_sum fun b hb ↦ by
      simpa only [add_zero] using logb_sum_exp_le_prod_add f g ha hb 0 (2 * σ ^ 2)
  have hmul : ∀ x : ℝ, (1 / (B.card : ℝ)) * x =
      1 / ((A.card : ℝ) * (B.card : ℝ)) * ((A.card : ℝ) * x) :=
    fun x ↦ by field_simp [hA_p.ne', hB_p.ne']
  rw [hmul]; exact mul_le_mul_of_nonneg_left hsum (by positivity)

/-- Product-constellation monotonicity for exact `constellationCondEntropy`: adding an independent
additive constellation factor `A` with map `f` cannot decrease conditional entropy for `0 < σ`. -/
theorem constellationCondEntropy_le_prod_add {α β : Type*} {A : Finset α} {B : Finset β}
    (hA : A.Nonempty) (hB : B.Nonempty) (f : α → ℂ) (g : β → ℂ) {σ : ℝ} (hσ : 0 < σ) :
    constellationCondEntropy B g σ ≤
      constellationCondEntropy (A ×ˢ B) (fun x ↦ f x.1 + g x.2) σ := by
  have hA_p : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  have hB_p : (0 : ℝ) < B.card := Nat.cast_pos.mpr hB.card_pos
  rw [constellationCondEntropy_def, constellationCondEntropy_def, card_product, Nat.cast_mul,
    sum_product]
  dsimp only; refine add_le_add le_rfl ?_
  have hsum : (A.card : ℝ) * ∑ b ∈ B, complexGaussianExpect σ (fun n ↦
      logb 2 (∑ b' ∈ B, exp (-Complex.normSq (g b - g b' + n) / σ ^ 2))) ≤
      ∑ a ∈ A, ∑ b ∈ B, complexGaussianExpect σ (fun n ↦ logb 2 (∑ q ∈ A ×ˢ B,
        exp (-Complex.normSq ((f a + g b) - (f q.1 + g q.2) + n) / σ ^ 2))) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun a ha ↦ sum_le_sum fun b hb ↦
      complexGaussianExpect_mono (integrable_logb_sum_exp_mul_pdf g hσ hb)
        (integrable_logb_sum_exp_mul_pdf (X := A ×ˢ B) (m := (a, b))
          (fun x : α × β ↦ f x.1 + g x.2) hσ (mem_product.mpr ⟨ha, hb⟩))
        fun n ↦ logb_sum_exp_le_prod_add f g ha hb n (σ ^ 2)
  have hmul : ∀ x : ℝ, (1 / (B.card : ℝ)) * x =
      1 / ((A.card : ℝ) * (B.card : ℝ)) * ((A.card : ℝ) * x) :=
    fun x ↦ by field_simp [hA_p.ne', hB_p.ne']
  rw [hmul]; exact mul_le_mul_of_nonneg_left hsum (by positivity)

private lemma mutualInfo_subtype_eq {ι : Type*} (X : Finset ι) (eff : ι → ℂ) (σ : ℝ) :
    constellationMutualInfo X eff σ =
      constellationMutualInfo (univ : Finset ↥X) (fun m : ↥X ↦ eff m.1) σ :=
  (mutualInfo_congr_bij ⟨fun m : ↥X ↦ m.1, fun m _ ↦ m.2, fun _ _ _ _ h ↦ Subtype.ext h,
    fun a ha ↦ ⟨⟨a, ha⟩, mem_univ _, rfl⟩⟩ (fun _ _ ↦ rfl) σ).symm

private lemma mutualInfo_eq_neg_integral_log {ι : Type*} [Fintype ι] [Nonempty ι]
    (eff : ι → ℂ) {σ : ℝ} (hσ : 0 < σ) :
    constellationMutualInfo univ eff σ =
      (-(∫ z : ℂ, constellationMixtureDensity eff (σ ^ 2) z *
          log (constellationMixtureDensity eff (σ ^ 2) z)) - (1 + log (π * σ ^ 2))) / log 2 := by
  rw [constellationMutualInfo_eq_constellationAWGNMutualInfoBits eff hσ,
    constellationAWGNMutualInfoBits_apply,
    constellationAWGNMutualInfoNat_eq_entropy eff (inv_pos.mpr (sq_pos_of_pos hσ)), inv_inv]

/-- Product-constellation monotonicity for exact `constellationMutualInfo`: adding an independent
additive constellation factor `A` with map `f` cannot decrease exact mutual information for
`0 < σ`. -/
theorem constellationMutualInfo_le_prod_add {α β : Type*} {A : Finset α} {B : Finset β}
    (hA : A.Nonempty) (hB : B.Nonempty) (f : α → ℂ) (g : β → ℂ) {σ : ℝ} (hσ : 0 < σ) :
    constellationMutualInfo B g σ ≤
      constellationMutualInfo (A ×ˢ B) (fun x ↦ f x.1 + g x.2) σ := by
  have hv : 0 < σ ^ 2 := sq_pos_of_pos hσ
  let : Nonempty ↥A := hA.to_subtype
  let : Nonempty ↥B := hB.to_subtype
  have hprod_bij : constellationMutualInfo (A ×ˢ B) (fun x ↦ f x.1 + g x.2) σ =
      constellationMutualInfo (univ : Finset (↥A × ↥B)) (fun p ↦ f p.1.1 + g p.2.1) σ :=
    (mutualInfo_congr_bij ⟨fun p : ↥A × ↥B ↦ (p.1.1, p.2.1), fun p _ ↦ mem_product.mpr ⟨p.1.2,
      p.2.2⟩,
      fun _ _ _ _ h ↦ Prod.ext (Subtype.ext (congrArg Prod.fst h))
        (Subtype.ext (congrArg Prod.snd h)),
      fun q hq ↦ by rcases mem_product.mp hq with ⟨ha, hb⟩
                    exact ⟨(⟨q.1, ha⟩, ⟨q.2, hb⟩), mem_univ _, rfl⟩⟩ (fun _ _ ↦ rfl) σ).symm
  rw [mutualInfo_subtype_eq B g σ, hprod_bij, mutualInfo_eq_neg_integral_log _ hσ,
    mutualInfo_eq_neg_integral_log _ hσ]
  refine div_le_div_of_nonneg_right ?_ (log_pos one_lt_two).le
  let MA : ℂ → ℝ := constellationMixtureDensity (fun p : ↥A × ↥B ↦ f p.1.1 + g p.2.1) (σ ^ 2)
  let MB : ℂ → ℝ := constellationMixtureDensity (fun b : ↥B ↦ g b.1) (σ ^ 2)
  have hA_pos : (0 : ℝ) < Fintype.card ↥A := Nat.cast_pos.mpr Fintype.card_pos
  have hmix : ∀ z : ℂ, MA z = (Fintype.card ↥A : ℝ)⁻¹ * ∑ a : ↥A, MB (z - f a.1) := fun z ↦ by
    simp only [MA, MB, constellationMixtureDensity_apply, Fintype.card_prod, Nat.cast_mul, mul_inv,
      Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
    rw [show z - (f a.1 + g b.1) = z - f a.1 - g b.1 by ring]; ring
  have hpt : ∀ z : ℂ, MA z * log (MA z) ≤
      (Fintype.card ↥A : ℝ)⁻¹ * ∑ a : ↥A, MB (z - f a.1) * log (MB (z - f a.1)) := fun z ↦ by
    have hsum_w : ∑ _a : ↥A, (Fintype.card ↥A : ℝ)⁻¹ = 1 := by
      rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hA_pos.ne']
    have hconv := convexOn_mul_log.map_sum_le (t := univ)
      (w := fun _ : ↥A ↦ (Fintype.card ↥A : ℝ)⁻¹) (p := fun a : ↥A ↦ MB (z - f a.1))
      (fun _ _ ↦ inv_nonneg.mpr hA_pos.le) hsum_w
      (fun a _ ↦ Set.mem_Ici.mpr (constellationMixtureDensity_nonneg _ hv.le _))
    simp only [smul_eq_mul, ← mul_sum] at hconv
    rwa [← hmix z] at hconv
  have hint_term : ∀ a : ↥A, Integrable (fun z : ℂ ↦ MB (z - f a.1) * log (MB (z - f a.1))) :=
    fun a ↦ (integrable_mixture_mul_log (fun b : ↥B ↦ g b.1) hv).comp_sub_right (f a.1)
  have hmono := integral_mono (integrable_mixture_mul_log _ hv)
    ((integrable_finsetSum univ fun a _ ↦ hint_term a).const_mul _) hpt
  rw [integral_const_mul, integral_finsetSum univ fun a _ ↦ hint_term a] at hmono
  have hshift : ∀ a : ↥A, ∫ z : ℂ, MB (z - f a.1) * log (MB (z - f a.1)) =
      ∫ z : ℂ, MB z * log (MB z) := fun a ↦
    integral_sub_right_eq_self (fun z : ℂ ↦ MB z * log (MB z)) (f a.1)
  simp_rw [hshift, sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hA_pos.ne',
    one_mul] at hmono
  linarith

/-! #### Coordinate-Splitting Reductions and Sharp Rate Bounds -/

private def piSplitBij {K : ℕ} (Xp : Fin K → Finset ℂ) (k : Fin K) :
    FinsetBij (piConstellation univ Xp) (Xp k ×ˢ piConstellation (univ.erase k) Xp) where
  toFun s := (s k, Function.update s k 0)
  mem s hs := by
    rw [mem_piConstellation] at hs; rw [mem_product, mem_piConstellation]
    refine ⟨by simpa using hs k, fun a ↦ ?_⟩
    by_cases h : a = k
    · subst h; simp
    · simpa [h] using hs a
  inj s₁ _ s₂ _ heq := funext fun a ↦ by
    by_cases h : a = k
    · subst h; exact congrArg Prod.fst heq
    · simpa [h] using congrFun (congrArg Prod.snd heq) a
  surj p hp := by
    rw [mem_product, mem_piConstellation] at hp
    refine ⟨Function.update p.2 k p.1, mem_piConstellation.mpr fun a ↦ ?_,
      Prod.ext (by simp) (funext fun a ↦ ?_)⟩
    · by_cases h : a = k
      · subst h; simp [hp.1]
      · simpa [h] using hp.2 a
    · by_cases h : a = k
      · subst h; have hpk := hp.2 a
        simp only [mem_erase, ne_eq, not_true_eq_false, false_and, ite_false] at hpk
        simpa using hpk.symm
      · simp [h]

private lemma piSplit_eff {nT K : ℕ} (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    (Xp : Fin K → Finset ℂ) (k : Fin K) (s : Fin K → ℂ) :
    (fun p : ℂ × (Fin K → ℂ) ↦ misoInner (h k) (P.p k) * p.1 +
        privateEffSignal P h (univ.erase k) k p.2) ((piSplitBij Xp k).toFun s) =
      privateEffSignal P h univ k s := by
  dsimp only [piSplitBij]
  rw [privateEffSignal_def, privateEffSignal_def, ← add_sum_erase univ _ (mem_univ k)]
  congr 1; exact sum_congr rfl fun a ha ↦ by simp [(mem_erase.mp ha).1]

private def jointSplitBij {K : ℕ} (Xc : Finset ℂ) (Xp : Fin K → Finset ℂ) (k : Fin K) :
    FinsetBij (Xc ×ˢ piConstellation univ Xp)
      (Xp k ×ˢ (Xc ×ˢ piConstellation (univ.erase k) Xp)) where
  toFun x := (x.2 k, (x.1, Function.update x.2 k 0))
  mem x hx := by
    have h2 := mem_product.mp ((piSplitBij Xp k).mem x.2 (mem_product.mp hx).2)
    exact mem_product.mpr ⟨h2.1, mem_product.mpr ⟨(mem_product.mp hx).1, h2.2⟩⟩
  inj x₁ hx₁ x₂ hx₂ heq := Prod.ext (Prod.ext_iff.mp (Prod.ext_iff.mp heq).2).1
    ((piSplitBij Xp k).inj x₁.2 (mem_product.mp hx₁).2 x₂.2 (mem_product.mp hx₂).2
      (Prod.ext (Prod.ext_iff.mp heq).1 (Prod.ext_iff.mp (Prod.ext_iff.mp heq).2).2))
  surj p hp := by
    rw [mem_product, mem_product] at hp
    rcases (piSplitBij Xp k).surj (p.1, p.2.2) (mem_product.mpr ⟨hp.1, hp.2.2⟩) with ⟨s, hs, hse⟩
    exact ⟨(p.2.1, s), mem_product.mpr ⟨hp.2.1, hs⟩,
      Prod.ext (Prod.ext_iff.mp hse).1 (Prod.ext rfl (Prod.ext_iff.mp hse).2)⟩

private lemma jointSplit_eff {nT K : ℕ} (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    (Xc : Finset ℂ) (Xp : Fin K → Finset ℂ) (k : Fin K) (x : ℂ × (Fin K → ℂ)) :
    (fun p : ℂ × (ℂ × (Fin K → ℂ)) ↦ misoInner (h k) (P.p k) * p.1 +
        jointEffSignal P h (univ.erase k) k p.2) ((jointSplitBij Xc Xp k).toFun x) =
      jointEffSignal P h univ k x := by
  dsimp only [jointSplitBij]
  rw [jointEffSignal_def, jointEffSignal_def, ← piSplit_eff P h Xp k x.2]; dsimp [piSplitBij]; ring

variable {nT K : ℕ}

private lemma jointEff_eq_add (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    (M : Finset (Fin K)) (k : Fin K) :
    jointEffSignal P h M k = fun x ↦ misoInner (h k) P.pc * x.1 + privateEffSignal P h M k x.2 :=
  funext fun x ↦ jointEffSignal_def P h M k x

/-- Exact user common rate is bounded above by $\log_2 |\mathcal{X}_{\mathrm{c}}|$. -/
theorem commonRateUser_le_log2 (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ) {Xc : Finset ℂ}
    {Xp : Fin K → Finset ℂ} (hXc : Xc.Nonempty) (hXp : ∀ a, (Xp a).Nonempty) {σ : ℝ} (hσ : 0 < σ)
    (k : Fin K) : commonRateUser P h Xc Xp σ k ≤ log2 (Xc.card : ℝ) := by
  rw [commonRateUser_def, jointEff_eq_add]
  linarith [constellationCondEntropy_le_prod_add hXc (piConstellation_nonempty univ fun a _ ↦ hXp a)
    (fun sc ↦ misoInner (h k) P.pc * sc) (privateEffSignal P h univ k) hσ]

/-- Exact common rate $R_{\mathrm{c}}$ is bounded above by $\log_2 |\mathcal{X}_{\mathrm{c}}|$. -/
theorem commonRate_le_log2 [NeZero K] (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    {Xc : Finset ℂ} {Xp : Fin K → Finset ℂ} (hXc : Xc.Nonempty) (hXp : ∀ a, (Xp a).Nonempty)
    {σ : ℝ} (hσ : 0 < σ) : commonRate P h Xc Xp σ ≤ log2 (Xc.card : ℝ) :=
  (commonRate_le_commonRateUser P h Xc Xp σ 0).trans (commonRateUser_le_log2 P h hXc hXp hσ 0)

/-- Exact SIC private rate is bounded above by $\log_2 |\mathcal{X}_k|$. -/
theorem privateRateSIC_le_log2 (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    {Xp : Fin K → Finset ℂ} (hXp : ∀ a, (Xp a).Nonempty) {σ : ℝ} (hσ : 0 < σ) (k : Fin K) :
    privateRateSIC P h Xp σ k ≤ log2 ((Xp k).card : ℝ) := by
  rw [privateRateSIC_def, condEntropy_congr_bij (piSplitBij Xp k)
    (effY := fun p ↦ misoInner (h k) (P.p k) * p.1 + privateEffSignal P h (univ.erase k) k p.2)
    (fun s _ ↦ piSplit_eff P h Xp k s) σ]
  linarith [constellationCondEntropy_le_prod_add (hXp k)
    (piConstellation_nonempty (univ.erase k) fun a _ ↦ hXp a)
    (fun sk ↦ misoInner (h k) (P.p k) * sk) (privateEffSignal P h (univ.erase k) k) hσ]

/-- Exact SIC-free private rate is bounded above by $\log_2 |\mathcal{X}_k|$. -/
theorem privateRateSICFree_le_log2 (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    {Xc : Finset ℂ} {Xp : Fin K → Finset ℂ} (hXc : Xc.Nonempty) (hXp : ∀ a, (Xp a).Nonempty)
    {σ : ℝ} (hσ : 0 < σ) (k : Fin K) : privateRateSICFree P h Xc Xp σ k ≤
      log2 ((Xp k).card : ℝ) := by
  rw [privateRateSICFree_def, condEntropy_congr_bij (jointSplitBij Xc Xp k)
    (effY := fun p ↦ misoInner (h k) (P.p k) * p.1 + jointEffSignal P h (univ.erase k) k p.2)
    (fun x _ ↦ jointSplit_eff P h Xc Xp k x) σ]
  linarith [constellationCondEntropy_le_prod_add (hXp k)
    (hXc.product (piConstellation_nonempty (univ.erase k) fun a _ ↦ hXp a))
    (fun sk ↦ misoInner (h k) (P.p k) * sk) (jointEffSignal P h (univ.erase k) k) hσ]

/-- Approximate user common rate is bounded above by $\log_2 |\mathcal{X}_{\mathrm{c}}|$. -/
theorem commonRateUserApprox_le_log2 (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    {Xc : Finset ℂ} {Xp : Fin K → Finset ℂ} (hXc : Xc.Nonempty) (hXp : ∀ a, (Xp a).Nonempty)
    (σ : ℝ) (k : Fin K) : commonRateUserApprox P h Xc Xp σ k ≤ log2 (Xc.card : ℝ) := by
  rw [commonRateUserApprox_def, jointEff_eq_add]
  linarith [constellationCondEntropyApprox_le_prod_add hXc
    (piConstellation_nonempty univ fun a _ ↦ hXp a)
    (fun sc ↦ misoInner (h k) P.pc * sc) (privateEffSignal P h univ k) σ]

/-- Approximate common rate is bounded above by $\log_2 |\mathcal{X}_{\mathrm{c}}|$. -/
theorem commonRateApprox_le_log2 [NeZero K] (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    {Xc : Finset ℂ} {Xp : Fin K → Finset ℂ} (hXc : Xc.Nonempty) (hXp : ∀ a, (Xp a).Nonempty)
    (σ : ℝ) : commonRateApprox P h Xc Xp σ ≤ log2 (Xc.card : ℝ) :=
  (commonRateApprox_le_commonRateUserApprox P h Xc Xp σ 0).trans
    (commonRateUserApprox_le_log2 P h hXc hXp σ 0)

/-- Approximate SIC private rate is bounded above by $\log_2 |\mathcal{X}_k|$. -/
theorem privateRateSICApprox_le_log2 (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    {Xp : Fin K → Finset ℂ} (hXp : ∀ a, (Xp a).Nonempty) (σ : ℝ) (k : Fin K) :
    privateRateSICApprox P h Xp σ k ≤ log2 ((Xp k).card : ℝ) := by
  rw [privateRateSICApprox_def, condEntropyApprox_congr_bij (piSplitBij Xp k)
    (effY := fun p ↦ misoInner (h k) (P.p k) * p.1 + privateEffSignal P h (univ.erase k) k p.2)
    (fun s _ ↦ piSplit_eff P h Xp k s) σ]
  linarith [constellationCondEntropyApprox_le_prod_add (hXp k)
    (piConstellation_nonempty (univ.erase k) fun a _ ↦ hXp a)
    (fun sk ↦ misoInner (h k) (P.p k) * sk) (privateEffSignal P h (univ.erase k) k) σ]

/-- Approximate SIC-free private rate is bounded above by $\log_2 |\mathcal{X}_k|$. -/
theorem privateRateSICFreeApprox_le_log2 (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    {Xc : Finset ℂ} {Xp : Fin K → Finset ℂ} (hXc : Xc.Nonempty) (hXp : ∀ a, (Xp a).Nonempty)
    (σ : ℝ) (k : Fin K) :
    privateRateSICFreeApprox P h Xc Xp σ k ≤ log2 ((Xp k).card : ℝ) := by
  rw [privateRateSICFreeApprox_def, condEntropyApprox_congr_bij (jointSplitBij Xc Xp k)
    (effY := fun p ↦ misoInner (h k) (P.p k) * p.1 + jointEffSignal P h (univ.erase k) k p.2)
    (fun x _ ↦ jointSplit_eff P h Xc Xp k x) σ]
  linarith [constellationCondEntropyApprox_le_prod_add (hXp k)
    (hXc.product (piConstellation_nonempty (univ.erase k) fun a _ ↦ hXp a))
    (fun sk ↦ misoInner (h k) (P.p k) * sk) (jointEffSignal P h (univ.erase k) k) σ]

/-- Exact user common rate is non-negative for `0 < σ`. -/
theorem commonRateUser_nonneg (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ) {Xc : Finset ℂ}
    {Xp : Fin K → Finset ℂ} (hXc : Xc.Nonempty) (hXp : ∀ a, (Xp a).Nonempty) {σ : ℝ} (hσ : 0 < σ)
    (k : Fin K) : 0 ≤ commonRateUser P h Xc Xp σ k := by
  rw [commonRateUser_eq_mutualInfo_sub P h hXc hXp σ k, jointEff_eq_add, sub_nonneg]
  exact constellationMutualInfo_le_prod_add hXc (piConstellation_nonempty univ fun a _ ↦ hXp a)
    (fun sc ↦ misoInner (h k) P.pc * sc) (privateEffSignal P h univ k) hσ

/-- Exact common rate $R_{\mathrm{c}}$ is non-negative for `0 < σ`. -/
theorem commonRate_nonneg [NeZero K] (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    {Xc : Finset ℂ} {Xp : Fin K → Finset ℂ} (hXc : Xc.Nonempty) (hXp : ∀ a, (Xp a).Nonempty)
    {σ : ℝ} (hσ : 0 < σ) : 0 ≤ commonRate P h Xc Xp σ :=
  le_commonRate_iff.mpr fun k ↦ commonRateUser_nonneg P h hXc hXp hσ k

/-- Exact SIC private rate is non-negative for `0 < σ`. -/
theorem privateRateSIC_nonneg (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    {Xp : Fin K → Finset ℂ} (hXp : ∀ a, (Xp a).Nonempty) {σ : ℝ} (hσ : 0 < σ) (k : Fin K) :
    0 ≤ privateRateSIC P h Xp σ k := by
  rw [privateRateSIC_eq_mutualInfo_sub P h hXp σ k, mutualInfo_congr_bij (piSplitBij Xp k)
    (effY := fun p ↦ misoInner (h k) (P.p k) * p.1 + privateEffSignal P h (univ.erase k) k p.2)
    (fun s _ ↦ piSplit_eff P h Xp k s) σ, sub_nonneg]
  exact constellationMutualInfo_le_prod_add (hXp k)
    (piConstellation_nonempty (univ.erase k) fun a _ ↦ hXp a)
    (fun sk ↦ misoInner (h k) (P.p k) * sk) (privateEffSignal P h (univ.erase k) k) hσ

/-- Exact SIC-free private rate is non-negative for `0 < σ`. -/
theorem privateRateSICFree_nonneg (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ) {Xc : Finset ℂ}
    {Xp : Fin K → Finset ℂ} (hXc : Xc.Nonempty) (hXp : ∀ a, (Xp a).Nonempty) {σ : ℝ} (hσ : 0 < σ)
    (k : Fin K) : 0 ≤ privateRateSICFree P h Xc Xp σ k := by
  rw [privateRateSICFree_eq_mutualInfo_sub P h hXc hXp σ k,
    mutualInfo_congr_bij (jointSplitBij Xc Xp k)
      (effY := fun p ↦ misoInner (h k) (P.p k) * p.1 + jointEffSignal P h (univ.erase k) k p.2)
      (fun x _ ↦ jointSplit_eff P h Xc Xp k x) σ, sub_nonneg]
  exact constellationMutualInfo_le_prod_add (hXp k)
    (hXc.product (piConstellation_nonempty (univ.erase k) fun a _ ↦ hXp a))
    (fun sk ↦ misoInner (h k) (P.p k) * sk) (jointEffSignal P h (univ.erase k) k) hσ

end BoundsAndNonnegativity

/-! ### Section 3: Eqs. (17)–(18) Rate Loss, Exact SIC Dominance, and Eq. (18) Counterexample -/

section SICDominance

variable {nT K : ℕ}

/-- Exact user rate loss from removing SIC equals the private-stream rate difference
$R_{\mathrm{p}, k}^{\mathrm{SIC}} - R_{\mathrm{p}, k}^{\mathrm{SIC\text{-}free}}$. -/
theorem userRateSIC_sub_userRateSICFree (c : Fin K → ℝ) (P : RSMAPrecoder nT K)
    (h : Fin K → Fin nT → ℂ) (Xc : Finset ℂ) (Xp : Fin K → Finset ℂ) (σ : ℝ) (k : Fin K) :
    userRate c (privateRateSIC P h Xp σ) k - userRate c (privateRateSICFree P h Xc Xp σ) k =
      privateRateSIC P h Xp σ k - privateRateSICFree P h Xc Xp σ k := by
  simp only [userRate_apply]; ring

/-- Approximate user rate loss from removing SIC equals
$R_{\mathrm{p}, k}^{\mathrm{SIC, approx.}} -
R_{\mathrm{p}, k}^{\mathrm{SIC\text{-}free, approx.}}$. -/
theorem userRateSICApprox_sub_userRateSICFreeApprox (c : Fin K → ℝ) (P : RSMAPrecoder nT K)
    (h : Fin K → Fin nT → ℂ) (Xc : Finset ℂ) (Xp : Fin K → Finset ℂ) (σ : ℝ) (k : Fin K) :
    userRate c (privateRateSICApprox P h Xp σ) k -
      userRate c (privateRateSICFreeApprox P h Xc Xp σ) k =
      privateRateSICApprox P h Xp σ k - privateRateSICFreeApprox P h Xc Xp σ k := by
  simp only [userRate_apply]; ring

private lemma sub_le_mul_log_div {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : u - v ≤ u * log (u / v) := by
  have h := one_sub_inv_le_log_of_pos (div_pos hu hv); rw [inv_div] at h
  have hm := mul_le_mul_of_nonneg_left h hu.le
  rwa [mul_sub, mul_one, mul_div_cancel₀ _ hu.ne'] at hm

private lemma sub_lt_mul_log_div {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hne : u ≠ v) :
    u - v < u * log (u / v) := by
  have h := log_lt_sub_one_of_pos (div_pos hv hu)
    (fun h1 ↦ hne ((div_eq_one_iff_eq hu.ne').mp h1).symm)
  rw [log_div hv.ne' hu.ne'] at h
  have hm := mul_lt_mul_of_pos_left (show 1 -
    v / u < log (u / v) by rw [log_div hu.ne' hv.ne']; linarith) hu
  rwa [mul_sub, mul_one, mul_div_cancel₀ _ hu.ne'] at hm

private lemma continuous_mixture_mul_log {ι : Type*} [Fintype ι] [Nonempty ι] (e : ι → ℂ) {v : ℝ}
    (hv : 0 < v) :
    Continuous (fun z : ℂ ↦ constellationMixtureDensity e v z *
      log (constellationMixtureDensity e v z)) :=
  (continuous_constellationMixtureDensity e v).mul
    ((continuous_constellationMixtureDensity e v).log fun z ↦
      (constellationMixtureDensity_pos e hv z).ne')

private lemma integrable_avg_shift_mix {κ ι : Type*} [Fintype κ] [Fintype ι] [Nonempty ι]
    (s : κ → ℂ) (e : ι → ℂ) {v : ℝ} (hv : 0 < v) :
    Integrable (fun z : ℂ ↦ (Fintype.card κ : ℝ)⁻¹ * ∑ a : κ,
      constellationMixtureDensity e v (z - s a) * log (constellationMixtureDensity e v (z -
        s a))) :=
  (integrable_finsetSum univ fun a _ ↦
    (integrable_mixture_mul_log e hv).comp_sub_right (s a)).const_mul _

private lemma integral_avg_shift_mix {κ ι : Type*} [Fintype κ] [Fintype ι] [Nonempty κ]
    [Nonempty ι] (s : κ → ℂ) (e : ι → ℂ) {v : ℝ} (hv : 0 < v) :
    ∫ z : ℂ, (Fintype.card κ : ℝ)⁻¹ * ∑ a : κ, constellationMixtureDensity e v (z - s a) *
        log (constellationMixtureDensity e v (z - s a)) =
      ∫ z : ℂ, constellationMixtureDensity e v z * log (constellationMixtureDensity e v z) := by
  have hK : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  rw [integral_const_mul, integral_finsetSum univ fun a _ ↦
    (integrable_mixture_mul_log e hv).comp_sub_right (s a)]
  have hsh : ∀ a : κ, ∫ z : ℂ, constellationMixtureDensity e v (z - s a) *
      log (constellationMixtureDensity e v (z - s a)) =
      ∫ z : ℂ, constellationMixtureDensity e v z * log (constellationMixtureDensity e v z) :=
    fun a ↦ integral_sub_right_eq_self
      (fun z : ℂ ↦ constellationMixtureDensity e v z * log (constellationMixtureDensity e v z))
      (s a)
  simp_rw [hsh, sum_const, card_univ, nsmul_eq_mul]; field_simp [hK.ne']

private noncomputable def threeFactorGibbs {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → ℂ) (g : β → ℂ) (r : γ → ℂ) (v : ℝ) (z : ℂ) : ℝ :=
  let MC := constellationMixtureDensity r v
  let MBC := constellationMixtureDensity (fun q : β × γ ↦ g q.1 + r q.2) v
  let MAC := constellationMixtureDensity (fun q : α × γ ↦ f q.1 + r q.2) v
  let MABC := constellationMixtureDensity (fun q : (α × β) × γ ↦ f q.1.1 + g q.1.2 + r q.2) v
  (Fintype.card (α × β) : ℝ)⁻¹ *
      (∑ p : α × β, MC (z - (f p.1 + g p.2)) * log (MC (z - (f p.1 + g p.2)))) -
    (Fintype.card α : ℝ)⁻¹ * (∑ a : α, MBC (z - f a) * log (MBC (z - f a))) -
    (Fintype.card β : ℝ)⁻¹ * (∑ b : β, MAC (z - g b) * log (MAC (z - g b))) +
    MABC z * log (MABC z)

private lemma threeFactorGibbs_eq_sum {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Nonempty α] [Nonempty β] [Nonempty γ] (f : α → ℂ) (g : β → ℂ) (r : γ → ℂ) {v : ℝ} (hv : 0 < v)
    (z : ℂ) :
    let MC := constellationMixtureDensity r v
    let MBC := constellationMixtureDensity (fun q : β × γ ↦ g q.1 + r q.2) v
    let MAC := constellationMixtureDensity (fun q : α × γ ↦ f q.1 + r q.2) v
    let MABC := constellationMixtureDensity (fun q : (α × β) × γ ↦ f q.1.1 + g q.1.2 + r q.2) v
    threeFactorGibbs f g r v z =
      ((Fintype.card α : ℝ) * (Fintype.card β : ℝ))⁻¹ * ∑ a : α, ∑ b : β,
        (MC (z - (f a + g b)) *
            log (MC (z - (f a + g b)) / (MBC (z - f a) * MAC (z - g b) / MABC z)) -
          (MC (z - (f a + g b)) - MBC (z - f a) * MAC (z - g b) / MABC z)) := by
  intro MC MBC MAC MABC
  have hA : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hB : (0 : ℝ) < Fintype.card β := Nat.cast_pos.mpr Fintype.card_pos
  have hMBC_eq : ∀ a : α, MBC (z - f a) = (Fintype.card β : ℝ)⁻¹ * ∑ b : β, MC (z - (f a + g b)) :=
    fun a ↦ by
      simp only [MBC, MC, constellationMixtureDensity_apply, Fintype.card_prod, Nat.cast_mul,
        mul_inv, Fintype.sum_prod_type, mul_sum]
      refine sum_congr rfl fun b _ ↦ sum_congr rfl fun c _ ↦ ?_
      rw [show z - f a - (g b + r c) = z - (f a + g b) - r c by ring]; ring
  have hMAC_eq : ∀ b : β, MAC (z - g b) = (Fintype.card α : ℝ)⁻¹ * ∑ a : α, MC (z - (f a + g b)) :=
    fun b ↦ by
      simp only [MAC, MC, constellationMixtureDensity_apply, Fintype.card_prod, Nat.cast_mul,
        mul_inv, Fintype.sum_prod_type, mul_sum]
      refine sum_congr rfl fun a _ ↦ sum_congr rfl fun c _ ↦ ?_
      rw [show z - g b - (f a + r c) = z - (f a + g b) - r c by ring]; ring
  have hMABC_eq : MABC z = ((Fintype.card α : ℝ) * (Fintype.card β : ℝ))⁻¹ *
      ∑ a : α, ∑ b : β, MC (z - (f a + g b)) := by
    simp only [MABC, MC, constellationMixtureDensity_apply, Fintype.card_prod, Nat.cast_mul,
      mul_inv, Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ sum_congr rfl fun c _ ↦ ?_
    rw [show z - (f a + g b + r c) = z - (f a + g b) - r c by ring]; ring
  have hSA : ∑ a : α, MBC (z - f a) = (Fintype.card α : ℝ) * MABC z := by
    rw [hMABC_eq]; simp_rw [hMBC_eq, ← mul_sum]; field_simp [hA.ne', hB.ne']
  have hSB : ∑ b : β, MAC (z - g b) = (Fintype.card β : ℝ) * MABC z := by
    rw [hMABC_eq, sum_comm]; simp_rw [hMAC_eq, ← mul_sum]; field_simp [hA.ne', hB.ne']
  have hzero : ((Fintype.card α : ℝ) * (Fintype.card β : ℝ))⁻¹ *
      ∑ a : α, ∑ b : β, (MC (z - (f a + g b)) - MBC (z - f a) * MAC (z - g b) / MABC z) = 0 := by
    simp_rw [sum_sub_distrib, mul_sub, ← hMABC_eq, ← sum_div, ← mul_sum, ← sum_mul, hSA, hSB]
    have hMABC_p : 0 < MABC z := constellationMixtureDensity_pos _ hv z
    field_simp [hA.ne', hB.ne', hMABC_p.ne']; ring
  have hlog : ∀ a : α, ∀ b : β,
      log (MC (z - (f a + g b)) / (MBC (z - f a) * MAC (z - g b) / MABC z)) =
        log (MC (z - (f a + g b))) - log (MBC (z - f a)) - log (MAC (z - g b)) + log (MABC z) :=
    fun a b ↦ by
      have h1 := constellationMixtureDensity_pos r hv (z - (f a + g b))
      have h2 := constellationMixtureDensity_pos (fun q : β × γ ↦ g q.1 + r q.2) hv (z - f a)
      have h3 := constellationMixtureDensity_pos (fun q : α × γ ↦ f q.1 + r q.2) hv (z - g b)
      have h4 := constellationMixtureDensity_pos
        (fun q : (α × β) × γ ↦ f q.1.1 + g q.1.2 + r q.2) hv z
      rw [log_div h1.ne' (div_pos (mul_pos h2 h3) h4).ne', log_div (mul_pos h2 h3).ne' h4.ne',
        log_mul h2.ne' h3.ne']; ring
  have h1 : ((Fintype.card α : ℝ) * (Fintype.card β : ℝ))⁻¹ *
      ∑ a : α, ∑ b : β, MC (z - (f a + g b)) * log (MBC (z - f a)) =
      (Fintype.card α : ℝ)⁻¹ * ∑ a : α, MBC (z - f a) * log (MBC (z - f a)) := by
    have hi : ∀ a : α, ∑ b : β, MC (z - (f a + g b)) * log (MBC (z - f a)) =
        (Fintype.card β : ℝ) * (MBC (z - f a) * log (MBC (z - f a))) := fun a ↦ by
      rw [← sum_mul, hMBC_eq a]; field_simp [hB.ne']
    simp_rw [hi, ← mul_sum]; field_simp [hA.ne', hB.ne']
  have h2 : ((Fintype.card α : ℝ) * (Fintype.card β : ℝ))⁻¹ *
      ∑ a : α, ∑ b : β, MC (z - (f a + g b)) * log (MAC (z - g b)) =
      (Fintype.card β : ℝ)⁻¹ * ∑ b : β, MAC (z - g b) * log (MAC (z - g b)) := by
    rw [sum_comm]
    have hi : ∀ b : β, ∑ a : α, MC (z - (f a + g b)) * log (MAC (z - g b)) =
        (Fintype.card α : ℝ) * (MAC (z - g b) * log (MAC (z - g b))) := fun b ↦ by
      rw [← sum_mul, hMAC_eq b]; field_simp [hA.ne']
    simp_rw [hi, ← mul_sum]; field_simp [hA.ne', hB.ne']
  have h3 : ((Fintype.card α : ℝ) * (Fintype.card β : ℝ))⁻¹ *
      ∑ a : α, ∑ b : β, MC (z - (f a + g b)) * log (MABC z) = MABC z * log (MABC z) := by
    simp_rw [← sum_mul, ← mul_assoc, ← hMABC_eq]
  have hsub : ∀ F G : α → β → ℝ, (∑ a : α, ∑ b : β, (F a b - G a b)) =
      (∑ a : α, ∑ b : β, F a b) - ∑ a : α, ∑ b : β, G a b := fun _ _ ↦ by simp_rw [sum_sub_distrib]
  rw [hsub, mul_sub, hzero, sub_zero]
  simp_rw [hlog, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, mul_add, mul_sub, h1, h2, h3]
  simp only [threeFactorGibbs, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]; rfl

private lemma threeFactorGibbs_nonneg {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Nonempty α] [Nonempty β] [Nonempty γ] (f : α → ℂ) (g : β → ℂ) (r : γ → ℂ) {v : ℝ} (hv : 0 < v)
    (z : ℂ) : 0 ≤ threeFactorGibbs f g r v z := by
  rw [threeFactorGibbs_eq_sum f g r hv z]
  refine mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sub_nonneg.mpr ?_)
  exact sub_le_mul_log_div (constellationMixtureDensity_pos r hv _)
    (div_pos (mul_pos (constellationMixtureDensity_pos _ hv _)
      (constellationMixtureDensity_pos _ hv _)) (constellationMixtureDensity_pos _ hv z))

private lemma threeFactorGibbs_pos_of_ne {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Nonempty α] [Nonempty β] [Nonempty γ] (f : α → ℂ) (g : β → ℂ) (r : γ → ℂ) {v : ℝ} (hv : 0 < v)
    (z : ℂ) (a0 : α) (b0 : β)
    (hne : constellationMixtureDensity r v (z - (f a0 + g b0)) ≠
      constellationMixtureDensity (fun q : β × γ ↦ g q.1 + r q.2) v (z - f a0) *
      constellationMixtureDensity (fun q : α × γ ↦ f q.1 + r q.2) v (z - g b0) /
      constellationMixtureDensity (fun q : (α × β) × γ ↦ f q.1.1 + g q.1.2 + r q.2) v z) :
    0 < threeFactorGibbs f g r v z := by
  rw [threeFactorGibbs_eq_sum f g r hv z]; refine mul_pos (by positivity) ?_
  have hnn : ∀ a b, (0 : ℝ) ≤ _ := fun a b ↦ sub_nonneg.mpr (sub_le_mul_log_div
    (constellationMixtureDensity_pos r hv (z - (f a + g b))) (div_pos (mul_pos
      (constellationMixtureDensity_pos (fun q : β × γ ↦ g q.1 + r q.2) hv (z - f a))
      (constellationMixtureDensity_pos (fun q : α × γ ↦ f q.1 + r q.2) hv (z - g b)))
      (constellationMixtureDensity_pos (fun q : (α × β) × γ ↦ f q.1.1 + g q.1.2 + r q.2) hv z)))
  refine sum_pos' (fun a _ ↦ sum_nonneg fun b _ ↦ hnn a b)
    ⟨a0, mem_univ a0, sum_pos' (fun b _ ↦ hnn a0 b)
      ⟨b0, mem_univ b0, sub_pos.mpr (sub_lt_mul_log_div (constellationMixtureDensity_pos r hv _)
        (div_pos (mul_pos (constellationMixtureDensity_pos _ hv _)
          (constellationMixtureDensity_pos _ hv _)) (constellationMixtureDensity_pos _ hv z)) hne)⟩⟩

private lemma integrable_threeFactorGibbs {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Nonempty α] [Nonempty β] [Nonempty γ] (f : α → ℂ) (g : β → ℂ) (r : γ → ℂ) {v : ℝ}
    (hv : 0 < v) : Integrable (threeFactorGibbs f g r v) :=
  (((integrable_avg_shift_mix (fun p : α × β ↦ f p.1 + g p.2) r hv).sub
    (integrable_avg_shift_mix f (fun q : β × γ ↦ g q.1 + r q.2) hv)).sub
    (integrable_avg_shift_mix g (fun q : α × γ ↦ f q.1 + r q.2) hv)).add
    (integrable_mixture_mul_log (fun q : (α × β) × γ ↦ f q.1.1 + g q.1.2 + r q.2) hv)

private lemma continuous_threeFactorGibbs {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Nonempty α] [Nonempty β] [Nonempty γ] (f : α → ℂ) (g : β → ℂ) (r : γ → ℂ) {v : ℝ}
    (hv : 0 < v) : Continuous (threeFactorGibbs f g r v) :=
  (((continuous_const.mul (continuous_finsetSum _ fun _ _ ↦
        (continuous_mixture_mul_log r hv).comp (continuous_id.sub continuous_const))).sub
      (continuous_const.mul (continuous_finsetSum _ fun _ _ ↦
        (continuous_mixture_mul_log (fun q : β × γ ↦ g q.1 + r q.2) hv).comp
          (continuous_id.sub continuous_const)))).sub
    (continuous_const.mul (continuous_finsetSum _ fun _ _ ↦
      (continuous_mixture_mul_log (fun q : α × γ ↦ f q.1 + r q.2) hv).comp
        (continuous_id.sub continuous_const)))).add
    (continuous_mixture_mul_log (fun q : (α × β) × γ ↦ f q.1.1 + g q.1.2 + r q.2) hv)

private lemma integral_threeFactorGibbs_eq {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Nonempty α] [Nonempty β] [Nonempty γ] (f : α → ℂ) (g : β → ℂ) (r : γ → ℂ) {σ : ℝ}
    (hσ : 0 < σ) :
    ∫ z : ℂ, threeFactorGibbs f g r (σ ^ 2) z =
      log 2 * ((constellationMutualInfo univ (fun q : β × γ ↦ g q.1 + r q.2) σ -
          constellationMutualInfo univ r σ) -
        (constellationMutualInfo univ (fun q : (α × β) × γ ↦ f q.1.1 + g q.1.2 + r q.2) σ -
          constellationMutualInfo univ (fun q : α × γ ↦ f q.1 + r q.2) σ)) := by
  have hv : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have h1 := integrable_avg_shift_mix (fun p : α × β ↦ f p.1 + g p.2) r hv
  have h2 := integrable_avg_shift_mix f (fun q : β × γ ↦ g q.1 + r q.2) hv
  have h3 := integrable_avg_shift_mix g (fun q : α × γ ↦ f q.1 + r q.2) hv
  have h4 := integrable_mixture_mul_log (fun q : (α × β) × γ ↦ f q.1.1 + g q.1.2 + r q.2) hv
  have hadd : ∫ z : ℂ, threeFactorGibbs f g r (σ ^ 2) z =
      (∫ z : ℂ, (Fintype.card (α × β) : ℝ)⁻¹ * ∑ p : α × β,
        constellationMixtureDensity r (σ ^ 2) (z - (f p.1 + g p.2)) *
          log (constellationMixtureDensity r (σ ^ 2) (z - (f p.1 + g p.2)))) -
      (∫ z : ℂ, (Fintype.card α : ℝ)⁻¹ * ∑ a : α,
        constellationMixtureDensity (fun q : β × γ ↦ g q.1 + r q.2) (σ ^ 2) (z - f a) *
          log (constellationMixtureDensity (fun q : β × γ ↦ g q.1 + r q.2) (σ ^ 2) (z - f a))) -
      (∫ z : ℂ, (Fintype.card β : ℝ)⁻¹ * ∑ b : β,
        constellationMixtureDensity (fun q : α × γ ↦ f q.1 + r q.2) (σ ^ 2) (z - g b) *
          log (constellationMixtureDensity (fun q : α × γ ↦ f q.1 + r q.2) (σ ^ 2) (z - g b))) +
      ∫ z : ℂ, constellationMixtureDensity (fun q : (α × β) × γ ↦ f q.1.1 + g q.1.2 + r q.2)
        (σ ^ 2) z * log (constellationMixtureDensity
          (fun q : (α × β) × γ ↦ f q.1.1 + g q.1.2 + r q.2) (σ ^ 2) z) :=
    (integral_add ((h1.sub h2).sub h3) h4).trans <| by
      congr 1; exact (integral_sub (h1.sub h2) h3).trans <| by congr 1; exact integral_sub h1 h2
  rw [hadd, integral_avg_shift_mix _ r hv, integral_avg_shift_mix f _ hv,
    integral_avg_shift_mix g _ hv, mutualInfo_eq_neg_integral_log _ hσ,
    mutualInfo_eq_neg_integral_log _ hσ, mutualInfo_eq_neg_integral_log _ hσ,
    mutualInfo_eq_neg_integral_log _ hσ]
  field_simp [(log_pos one_lt_two).ne']; ring

private lemma rsma_sic_sub_sicFree_eq_threeFactor (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    {Xc : Finset ℂ} {Xp : Fin K → Finset ℂ} (hXc : Xc.Nonempty) (hXp : ∀ a, (Xp a).Nonempty)
    {σ : ℝ} (hσ : 0 < σ) (k : Fin K) :
    let : Nonempty ↥Xc := hXc.to_subtype
    let : Nonempty ↥(Xp k) := (hXp k).to_subtype
    let : Nonempty ↥(piConstellation (univ.erase k) Xp) :=
      (piConstellation_nonempty _ fun a _ ↦ hXp a).to_subtype
    log 2 * (privateRateSIC P h Xp σ k - privateRateSICFree P h Xc Xp σ k) =
      ∫ z : ℂ, threeFactorGibbs (fun a : ↥Xc ↦ misoInner (h k) P.pc * a.1)
        (fun b : ↥(Xp k) ↦ misoInner (h k) (P.p k) * b.1)
        (fun c : ↥(piConstellation (univ.erase k) Xp) ↦ privateEffSignal P h (univ.erase k) k c.1)
        (σ ^ 2) z := by
  let : Nonempty ↥Xc := hXc.to_subtype
  let : Nonempty ↥(Xp k) := (hXp k).to_subtype
  let Bminus := piConstellation (univ.erase k) Xp
  let : Nonempty ↥Bminus := (piConstellation_nonempty _ fun a _ ↦ hXp a).to_subtype
  let fc : ↥Xc → ℂ := fun a ↦ misoInner (h k) P.pc * a.1
  let fk : ↥(Xp k) → ℂ := fun b ↦ misoInner (h k) (P.p k) * b.1
  let fr : ↥Bminus → ℂ := fun c ↦ privateEffSignal P h (univ.erase k) k c.1
  rw [integral_threeFactorGibbs_eq fc fk fr hσ, privateRateSIC_eq_mutualInfo_sub P h hXp σ k,
    privateRateSICFree_eq_mutualInfo_sub P h hXc hXp σ k,
    mutualInfo_congr_bij (piSplitBij Xp k)
      (effY := fun p ↦ misoInner (h k) (P.p k) * p.1 + privateEffSignal P h (univ.erase k) k p.2)
      (fun s _ ↦ piSplit_eff P h Xp k s) σ,
    mutualInfo_congr_bij (jointSplitBij Xc Xp k)
      (effY := fun p ↦ misoInner (h k) (P.p k) * p.1 + jointEffSignal P h (univ.erase k) k p.2)
      (fun x _ ↦ jointSplit_eff P h Xc Xp k x) σ]
  have hprod : ∀ {α β : Type} (X : Finset α) (Y : Finset β) (e : α × β → ℂ),
      constellationMutualInfo (X ×ˢ Y) e σ =
        constellationMutualInfo (univ : Finset (↥X × ↥Y)) (fun q ↦ e (q.1.1, q.2.1)) σ :=
    fun X Y e ↦ (mutualInfo_congr_bij ⟨fun q : ↥X × ↥Y ↦ (q.1.1, q.2.1),
      fun q _ ↦ mem_product.mpr ⟨q.1.2, q.2.2⟩,
      fun _ _ _ _ heq ↦ Prod.ext (Subtype.ext (congrArg Prod.fst heq))
        (Subtype.ext (congrArg Prod.snd heq)),
      fun p hp ↦ by rcases mem_product.mp hp with ⟨h1, h2⟩
                    exact ⟨(⟨p.1, h1⟩, ⟨p.2, h2⟩), mem_univ _, rfl⟩⟩ (fun _ _ ↦ rfl) σ).symm
  have h1 := hprod (Xp k) Bminus
    (fun p : ℂ × (Fin K → ℂ) ↦ misoInner (h k) (P.p k) * p.1 +
      privateEffSignal P h (univ.erase k) k p.2)
  have h2 := mutualInfo_subtype_eq Bminus (privateEffSignal P h (univ.erase k) k) σ
  have h3 : constellationMutualInfo (Xp k ×ˢ (Xc ×ˢ Bminus))
      (fun p ↦ misoInner (h k) (P.p k) * p.1 + jointEffSignal P h (univ.erase k) k p.2) σ =
      constellationMutualInfo univ (fun q : (↥Xc × ↥(Xp k)) × ↥Bminus ↦ fc q.1.1 + fk q.1.2 +
        fr q.2)
        σ := (mutualInfo_congr_bij ⟨fun q : (↥Xc × ↥(Xp k)) × ↥Bminus ↦ (q.1.2.1, (q.1.1.1, q.2.1)),
      fun q _ ↦ mem_product.mpr ⟨q.1.2.2, mem_product.mpr ⟨q.1.1.2, q.2.2⟩⟩,
      fun _ _ _ _ heq ↦ Prod.ext (Prod.ext (Subtype.ext (congrArg (fun p ↦ p.2.1) heq))
        (Subtype.ext (congrArg Prod.fst heq))) (Subtype.ext (congrArg (fun p ↦ p.2.2) heq)),
      fun p hp ↦ by rcases mem_product.mp hp with ⟨hb, hca⟩; rcases mem_product.mp hca with ⟨ha, hc⟩
                    exact ⟨((⟨p.2.1, ha⟩, ⟨p.1, hb⟩), ⟨p.2.2, hc⟩), mem_univ _, rfl⟩⟩
      (fun q _ ↦ by dsimp only [fc, fk, fr]; rw [jointEffSignal_def]; ring) σ).symm
  have h4 : constellationMutualInfo (Xc ×ˢ Bminus) (jointEffSignal P h (univ.erase k) k) σ =
      constellationMutualInfo univ (fun q : ↥Xc × ↥Bminus ↦ fc q.1 + fr q.2) σ := by
    rw [hprod Xc Bminus (jointEffSignal P h (univ.erase k) k)]
    congr 1; ext q; exact jointEffSignal_def P h (univ.erase k) k (q.1.1, q.2.1)
  rw [h1, h2, h3, h4]

/-- Exact SIC dominance: for any nonempty constellations and `0 < σ`, cancelling the common stream
via SIC never decreases the exact achievable private rate,
$R_{\mathrm{p}, k}^{\mathrm{SIC\text{-}free}} \le R_{\mathrm{p}, k}^{\mathrm{SIC}}$. -/
theorem privateRateSICFree_le_privateRateSIC (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    {Xc : Finset ℂ} {Xp : Fin K → Finset ℂ} (hXc : Xc.Nonempty) (hXp : ∀ a, (Xp a).Nonempty)
    {σ : ℝ} (hσ : 0 < σ) (k : Fin K) :
    privateRateSICFree P h Xc Xp σ k ≤ privateRateSIC P h Xp σ k := by
  let : Nonempty ↥Xc := hXc.to_subtype
  let : Nonempty ↥(Xp k) := (hXp k).to_subtype
  let : Nonempty ↥(piConstellation (univ.erase k) Xp) :=
    (piConstellation_nonempty _ fun a _ ↦ hXp a).to_subtype
  have hnn : 0 ≤ log 2 * (privateRateSIC P h Xp σ k - privateRateSICFree P h Xc Xp σ k) := by
    rw [rsma_sic_sub_sicFree_eq_threeFactor P h hXc hXp hσ k]
    exact integral_nonneg fun z ↦ threeFactorGibbs_nonneg _ _ _ (sq_pos_of_pos hσ) z
  linarith [nonneg_of_mul_nonneg_right hnn (log_pos one_lt_two)]

/-- Concrete 1-antenna, 1-user BPSK counterexample showing that both exact and approximate SIC
private rates strictly exceed the SIC-free private rates, refuting the swapped mutual-information
difference order $I(s_k; y_k) - I(s_k; y_k \mid s_{\mathrm{c}})$. -/
theorem eq18_printed_order_counterexample :
    ∃ (P : RSMAPrecoder 1 1) (h : Fin 1 → Fin 1 → ℂ) (Xc : Finset ℂ) (Xp : Fin 1 → Finset ℂ),
      IsNormalizedConstellation Xc ∧ (∀ a, IsNormalizedConstellation (Xp a)) ∧
      privateRateSICFree P h Xc Xp 1 0 < privateRateSIC P h Xp 1 0 ∧
      privateRateSIC P h Xp 1 0 - privateRateSICFree P h Xc Xp 1 0 ≠
        privateRateSICFree P h Xc Xp 1 0 - privateRateSIC P h Xp 1 0 ∧
      privateRateSICFreeApprox P h Xc Xp 1 0 < privateRateSICApprox P h Xp 1 0 ∧
      privateRateSICApprox P h Xp 1 0 - privateRateSICFreeApprox P h Xc Xp 1 0 ≠
        privateRateSICFreeApprox P h Xc Xp 1 0 - privateRateSICApprox P h Xp 1 0 := by
  let P : RSMAPrecoder 1 1 := { pc := fun _ ↦ 1, p := fun _ _ ↦ 1 }
  let h : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
  let Xc : Finset ℂ := {1, -1}
  let Xp : Fin 1 → Finset ℂ := fun _ ↦ {1, -1}
  have hB : IsNormalizedConstellation Xc := isNormalizedConstellation_bpsk
  have hXc : Xc.Nonempty := (isNormalizedConstellation_iff.mp hB).1
  have hXp : ∀ a : Fin 1, (Xp a).Nonempty := fun _ ↦ hXc
  have h1ne : (1 : ℂ) ≠ -1 := by norm_num
  have hpc1 : misoInner (h 0) P.pc = 1 := by simp [misoInner_def, h, P]
  have hp1 : misoInner (h 0) (P.p 0) = 1 := by simp [misoInner_def, h, P]
  have hn2 : Complex.normSq (2 : ℂ) = 4 := by norm_num [Complex.normSq_apply]
  have hnm2 : Complex.normSq (-2 : ℂ) = 4 := by norm_num [Complex.normSq_apply]
  have hexact_lt : privateRateSICFree P h Xc Xp 1 0 < privateRateSIC P h Xp 1 0 := by
    let : Nonempty ↥Xc := hXc.to_subtype
    let : Nonempty ↥(Xp 0) := (hXp 0).to_subtype
    let Bminus := piConstellation (univ.erase (0 : Fin 1)) Xp
    let : Nonempty ↥Bminus := (piConstellation_nonempty _ fun a _ ↦ hXp a).to_subtype
    let fc : ↥Xc → ℂ := fun a ↦ misoInner (h 0) P.pc * a.1
    let fk : ↥(Xp 0) → ℂ := fun b ↦ misoInner (h 0) (P.p 0) * b.1
    let fr : ↥Bminus → ℂ := fun c ↦ privateEffSignal P h (univ.erase 0) 0 c.1
    have hv : (0 : ℝ) < (1 : ℝ) ^ 2 := by positivity
    have hpos0 : 0 < threeFactorGibbs fc fk fr ((1 : ℝ) ^ 2) 0 := by
      let a0 : ↥Xc := ⟨1, by simp [Xc]⟩
      let b0 : ↥(Xp 0) := ⟨-1, by simp [Xp]⟩
      refine threeFactorGibbs_pos_of_ne fc fk fr hv 0 a0 b0 ?_
      have hfc : ∀ a : ↥Xc, fc a = a.1 := fun a ↦ by simp [fc, hpc1]
      have hfk : ∀ b : ↥(Xp 0), fk b = b.1 := fun b ↦ by simp [fk, hp1]
      have hfr : ∀ c : ↥Bminus, fr c = 0 := fun c ↦ by simp [fr]
      have hcardC : Fintype.card ↥Bminus = 1 := by simp [Bminus]
      have hcardB : Fintype.card ↥Xc = 2 := by rw [Fintype.card_coe]; exact card_pair h1ne
      have hcardBp : Fintype.card ↥(Xp 0) = 2 := hcardB
      have hsumB : ∀ F : ℂ → ℝ, (∑ a : ↥Xc, F a.1) = F 1 + F (-1) := fun F ↦ by
        rw [sum_coe_sort Xc F]; exact sum_pair h1ne
      have hMC0 : constellationMixtureDensity fr ((1 : ℝ) ^ 2) (0 - (fc a0 + fk b0)) = π⁻¹ := by
        simp only [constellationMixtureDensity_apply, hcardC, Nat.cast_one, inv_one, one_mul, hfr,
          hfc, hfk, a0, b0, add_neg_cancel, sub_zero, complexAWGNKernelDensity_apply, one_pow,
          mul_one, div_one, Complex.normSq_zero, neg_zero, exp_zero, sum_const, card_univ, one_smul]
      have hMBC_v : constellationMixtureDensity (fun q : ↥(Xp 0) × ↥Bminus ↦ fk q.1 + fr q.2)
          ((1 : ℝ) ^ 2) (0 - fc a0) = (2 * π)⁻¹ * (1 + exp (-4)) := by
        simp only [constellationMixtureDensity_apply, Fintype.card_prod, hcardBp, hcardC, mul_one,
          Nat.cast_ofNat, Fintype.sum_prod_type, hfr, add_zero, hfk, hfc, a0, zero_sub,
          complexAWGNKernelDensity_apply, one_pow, mul_one, div_one, sum_const, card_univ, one_smul]
        rw [hsumB (fun z ↦ π⁻¹ * exp (-Complex.normSq (-1 - z))),
          show (-1 : ℂ) - 1 = -2 by ring, hnm2, show (-1 : ℂ) - -1 = 0 by ring,
          Complex.normSq_zero, neg_zero, exp_zero]; ring
      have hMAC_v : constellationMixtureDensity (fun q : ↥Xc × ↥Bminus ↦ fc q.1 + fr q.2)
          ((1 : ℝ) ^ 2) (0 - fk b0) = (2 * π)⁻¹ * (1 + exp (-4)) := by
        simp only [constellationMixtureDensity_apply, Fintype.card_prod, hcardB, hcardC, mul_one,
          Nat.cast_ofNat, Fintype.sum_prod_type, hfr, add_zero, hfc, hfk, b0, zero_sub, neg_neg,
          complexAWGNKernelDensity_apply, one_pow, mul_one, div_one, sum_const, card_univ, one_smul]
        rw [hsumB (fun z ↦ π⁻¹ * exp (-Complex.normSq (1 - z))),
          show (1 : ℂ) - 1 = 0 by ring, Complex.normSq_zero, show (1 : ℂ) - -1 = 2 by ring,
          hn2, neg_zero, exp_zero]; ring
      have hMABC_v : constellationMixtureDensity
          (fun q : (↥Xc × ↥(Xp 0)) × ↥Bminus ↦ fc q.1.1 + fk q.1.2 + fr q.2) ((1 : ℝ) ^ 2) 0 =
          (2 * π)⁻¹ * (1 + exp (-4)) := by
        simp only [constellationMixtureDensity_apply, Fintype.card_prod, hcardB, hcardBp, hcardC,
          mul_one, Fintype.sum_prod_type, hfr, add_zero, hfc, hfk, zero_sub,
          complexAWGNKernelDensity_apply, one_pow, mul_one, div_one, Complex.normSq_neg,
          sum_const, card_univ, one_smul]
        rw [hsumB (fun x ↦ ∑ b : ↥(Xp 0), π⁻¹ * exp (-Complex.normSq (x + b.1))),
          hsumB (fun y ↦ π⁻¹ * exp (-Complex.normSq (1 + y))),
          hsumB (fun y ↦ π⁻¹ * exp (-Complex.normSq (-1 + y))),
          show (1 : ℂ) + 1 = 2 by ring, hn2, show (1 : ℂ) + -1 = 0 by ring,
          show (-1 : ℂ) + 1 = 0 by ring, show (-1 : ℂ) + -1 = -2 by ring, hnm2,
          Complex.normSq_zero, neg_zero, exp_zero]; push_cast; ring
      rw [hMC0, hMBC_v, hMAC_v, hMABC_v, mul_div_cancel_right₀ _ (by positivity)]
      intro heq_val
      have hmul := congrArg (fun x ↦ 2 * π * x) heq_val
      have h1 : 2 * π * π⁻¹ = 2 := by field_simp [pi_pos.ne']
      have h2 : 2 * π * ((2 * π)⁻¹ * (1 + exp (-4))) = 1 + exp (-4) := by field_simp [pi_pos.ne']
      linarith [exp_lt_one_iff.mpr (show (-4 : ℝ) < 0 by norm_num)]
    have hint_pos : 0 < ∫ z : ℂ, threeFactorGibbs fc fk fr ((1 : ℝ) ^ 2) z := by
      rw [integral_pos_iff_support_of_nonneg (threeFactorGibbs_nonneg fc fk fr hv)
        (integrable_threeFactorGibbs fc fk fr hv)]
      exact (isOpen_ne_fun (continuous_threeFactorGibbs fc fk fr hv)
        continuous_const).measure_pos volume ⟨0, hpos0.ne'⟩
    rw [← rsma_sic_sub_sicFree_eq_threeFactor P h hXc hXp zero_lt_one 0] at hint_pos
    linarith [pos_of_mul_pos_right hint_pos (log_pos one_lt_two).le]
  have happrox_lt : privateRateSICFreeApprox P h Xc Xp 1 0 < privateRateSICApprox P h Xp 1 0 := by
    let a : ℝ := exp (-2)
    have ha_pos : 0 < a := exp_pos (-2)
    have ha_le : a ≤ 1 / 3 := by
      simpa only [a, exp_neg, one_div] using
        inv_anti₀ (by norm_num) (show (3 : ℝ) ≤ exp 2 by linarith [add_one_le_exp (2 : ℝ)])
    have hbpsk : constellationCondEntropyApprox Xc id 1 = logb 2 (1 + a) := by
      rw [constellationCondEntropyApprox_def, card_pair h1ne, sum_pair h1ne, sum_pair h1ne,
        sum_pair h1ne]
      simp only [id_eq, sub_self, Complex.normSq_zero, neg_zero, zero_div, exp_zero, one_pow,
        mul_one, show (1 : ℂ) - -1 = 2 by ring, hn2, show (-1 : ℂ) - 1 = -2 by ring, hnm2,
        show -(4 : ℝ) / 2 = -2 by norm_num, add_comm (exp (-2)) 1]
      change (1 / (2 : ℝ)) * (logb 2 (1 + a) + logb 2 (1 + a)) = logb 2 (1 + a); ring
    let bijK : FinsetBij (piConstellation univ Xp) Xc :=
      ⟨fun s ↦ s 0, fun s hs ↦ by simpa [Xp, Xc] using (mem_piConstellation.mp hs) 0,
        fun _ _ _ _ h0 ↦ funext fun i ↦ by fin_cases i; exact h0,
        fun z hz ↦ ⟨fun _ ↦ z,
          mem_piConstellation.mpr fun i ↦ by fin_cases i; simpa [Xp, Xc] using hz, rfl⟩⟩
    let bijcKm : FinsetBij (Xc ×ˢ piConstellation (univ.erase 0) Xp) Xc :=
      ⟨fun x ↦ x.1, fun x hx ↦ (mem_product.mp hx).1,
        fun x₁ hx₁ x₂ hx₂ h1 ↦ Prod.ext h1 (funext fun i ↦ by
          fin_cases i
          have h10 := (mem_piConstellation.mp (mem_product.mp hx₁).2) 0
          have h20 := (mem_piConstellation.mp (mem_product.mp hx₂).2) 0
          simp only [mem_erase, ne_eq, not_true_eq_false, false_and, ite_false] at h10 h20
          change x₁.2 0 = x₂.2 0; rw [h10, h20]),
        fun z hz ↦ ⟨(z, 0), mem_product.mpr ⟨hz, mem_piConstellation.mpr fun i ↦ by
          fin_cases i; simp⟩, rfl⟩⟩
    let bijcK : FinsetBij (Xc ×ˢ piConstellation univ Xp) (Xc ×ˢ Xc) :=
      ⟨fun x ↦ (x.1, x.2 0), fun x hx ↦ mem_product.mpr ⟨(mem_product.mp hx).1,
          bijK.mem x.2 (mem_product.mp hx).2⟩,
        fun x₁ hx₁ x₂ hx₂ he ↦ Prod.ext (Prod.ext_iff.mp he).1
          (bijK.inj x₁.2 (mem_product.mp hx₁).2 x₂.2 (mem_product.mp hx₂).2 (Prod.ext_iff.mp he).2),
        fun q hq ↦ by
          rcases mem_product.mp hq with ⟨h1, h2⟩; rcases bijK.surj q.2 h2 with ⟨s, hs, hs0⟩
          exact ⟨(q.1, s), mem_product.mpr ⟨h1, hs⟩, Prod.ext rfl hs0⟩⟩
    have hH_K : constellationCondEntropyApprox (piConstellation univ Xp)
        (privateEffSignal P h univ 0) 1 = logb 2 (1 + a) := by
      rw [condEntropyApprox_congr_bij bijK (effY := id) (fun _ _ ↦ by simp [bijK, hp1]) 1, hbpsk]
    have hH_Km : constellationCondEntropyApprox (piConstellation (univ.erase 0) Xp)
        (privateEffSignal P h (univ.erase 0) 0) 1 = 0 := by
      rw [show privateEffSignal P h (univ.erase 0) 0 = fun _ ↦ 0 from funext fun _ ↦ by simp,
        constellationCondEntropyApprox_const (piConstellation_nonempty _ fun a _ ↦ hXp a) 0 1]; simp
    have hH_cKm : constellationCondEntropyApprox (Xc ×ˢ piConstellation (univ.erase 0) Xp)
        (jointEffSignal P h (univ.erase 0) 0) 1 = logb 2 (1 + a) := by
      rw [condEntropyApprox_congr_bij bijcKm (effY := id) (fun _ _ ↦ by simp [bijcKm, hpc1]) 1,
        hbpsk]
    have hH_cK : constellationCondEntropyApprox (Xc ×ˢ piConstellation univ Xp)
        (jointEffSignal P h univ 0) 1 =
        (1 / 2) * logb 2 (1 + 2 * a + a ^ 4) + (1 / 2) * logb 2 (2 * (1 + a)) := by
      rw [condEntropyApprox_congr_bij bijcK (effY := fun q : ℂ × ℂ ↦ q.1 + q.2)
          (fun _ _ ↦ by simp [bijcK, hpc1, hp1]) 1, constellationCondEntropyApprox_def,
        card_product, card_pair h1ne, sum_product, sum_pair h1ne, sum_pair h1ne, sum_pair h1ne]
      have hinner : ∀ u : ℂ, ∑ q ∈ Xc ×ˢ Xc, exp (-Complex.normSq (u - (q.1 + q.2)) / (2 * 1 ^ 2)) =
          exp (-Complex.normSq (u - 2) / 2) + 2 * exp (-Complex.normSq u / 2) +
            exp (-Complex.normSq (u + 2) / 2) := fun u ↦ by
        rw [sum_product, sum_pair h1ne, sum_pair h1ne, sum_pair h1ne,
          show (1 : ℂ) + 1 = 2 by ring, show (1 : ℂ) + -1 = 0 by ring,
          show (-1 : ℂ) + 1 = 0 by ring, show (-1 : ℂ) + -1 = -2 by ring, sub_zero,
          sub_neg_eq_add]; norm_num; ring
      simp_rw [hinner]
      rw [show (1 : ℂ) + 1 = 2 by ring, show (1 : ℂ) + -1 = 0 by ring,
        show (-1 : ℂ) + 1 = 0 by ring, show (-1 : ℂ) + -1 = -2 by ring]
      simp only [sub_self, zero_sub, zero_add, show (2 : ℂ) + 2 = 4 by ring,
        show (-2 : ℂ) - 2 = -4 by ring, neg_add_cancel, Complex.normSq_zero, hn2, hnm2,
        show Complex.normSq (4 : ℂ) = 16 by norm_num [Complex.normSq_apply],
        show Complex.normSq (-4 : ℂ) = 16 by norm_num [Complex.normSq_apply], neg_zero, zero_div,
        exp_zero, show -(4 : ℝ) / 2 = -2 by norm_num, show -(16 : ℝ) / 2 = 4 * (-2) by norm_num,
        show exp (4 * (-2 : ℝ)) = a ^ 4 by simpa [a] using exp_nat_mul (-2) 4]
      push_cast
      change (1 / 4 : ℝ) * ((logb 2 (1 + 2 * a + a ^ 4) + logb 2 (a + 2 * 1 + a)) +
        (logb 2 (a + 2 * 1 + a) + logb 2 (a ^ 4 + 2 * a + 1))) = _
      rw [show a + 2 * 1 + a = 2 * (1 + a) by ring,
        show a ^ 4 + 2 * a + 1 = 1 + 2 * a + a ^ 4 by ring]; ring
    rw [privateRateSICApprox_def, privateRateSICFreeApprox_def, hH_K, hH_Km, hH_cKm, hH_cK]
    have hlog_ineq : logb 2 ((1 + a) ^ 3) < logb 2 (2 * (1 + 2 * a + a ^ 4)) :=
      logb_lt_logb one_lt_two (by positivity) (by nlinarith [sq_nonneg a, sq_nonneg (a ^ 2)])
    have hpow : logb 2 ((1 + a) ^ 3) = 3 * logb 2 (1 + a) := by rw [logb_pow]; norm_num
    have hmul : logb 2 (2 * (1 + 2 * a + a ^ 4)) =
        logb 2 (1 + 2 * a + a ^ 4) + logb 2 (2 * (1 + a)) - logb 2 (1 + a) := by
      rw [logb_mul (by norm_num) (by positivity), logb_mul (by norm_num) (by positivity)]; ring
    linarith
  exact ⟨P, h, Xc, Xp, hB, fun _ ↦ hB, hexact_lt, by linarith, happrox_lt, by linarith⟩

end SICDominance

/-! ### Section 4: SDMA Specialization Theorems -/

section SDMASpecialization

variable {nT K : ℕ}

private lemma jointEff_of_pc_zero {P : RSMAPrecoder nT K} (hpc : P.pc = 0)
    (h : Fin K → Fin nT → ℂ) (M : Finset (Fin K)) (k : Fin K) :
    jointEffSignal P h M k = fun x ↦ privateEffSignal P h M k x.2 :=
  funext fun x ↦ jointEffSignal_of_pc_eq_zero hpc h M k x

/-- Under SDMA (`P.pc = 0`), the approximate user common rate vanishes identically. -/
theorem commonRateUserApprox_eq_zero_of_pc_eq_zero {P : RSMAPrecoder nT K} (hpc : P.pc = 0)
    (h : Fin K → Fin nT → ℂ) {Xc : Finset ℂ} {Xp : Fin K → Finset ℂ} (hXc : Xc.Nonempty)
    (hXp : ∀ a, (Xp a).Nonempty) (σ : ℝ) (k : Fin K) : commonRateUserApprox P h Xc Xp σ k = 0 := by
  rw [commonRateUserApprox_def, jointEff_of_pc_zero hpc, constellationCondEntropyApprox_prod_snd hXc
    (piConstellation_nonempty univ fun a _ ↦ hXp a) _ σ, log2_eq_logb]; ring

/-- Under SDMA (`P.pc = 0`), the approximate SIC-free and SIC private rates coincide. -/
theorem privateRateSICFreeApprox_eq_privateRateSICApprox_of_pc_eq_zero {P : RSMAPrecoder nT K}
    (hpc : P.pc = 0) (h : Fin K → Fin nT → ℂ) {Xc : Finset ℂ} {Xp : Fin K → Finset ℂ}
    (hXc : Xc.Nonempty) (hXp : ∀ a, (Xp a).Nonempty) (σ : ℝ) (k : Fin K) :
    privateRateSICFreeApprox P h Xc Xp σ k = privateRateSICApprox P h Xp σ k := by
  rw [privateRateSICFreeApprox_def, privateRateSICApprox_def, jointEff_of_pc_zero hpc,
    jointEff_of_pc_zero hpc, constellationCondEntropyApprox_prod_snd hXc
      (piConstellation_nonempty univ fun a _ ↦ hXp a) _ σ,
    constellationCondEntropyApprox_prod_snd hXc
      (piConstellation_nonempty (univ.erase k) fun a _ ↦ hXp a) _ σ]; ring

/-- Under SDMA (`P.pc = 0`), the exact user common rate vanishes identically for `0 < σ`. -/
theorem commonRateUser_eq_zero_of_pc_eq_zero {P : RSMAPrecoder nT K} (hpc : P.pc = 0)
    (h : Fin K → Fin nT → ℂ) {Xc : Finset ℂ} {Xp : Fin K → Finset ℂ} (hXc : Xc.Nonempty)
    (hXp : ∀ a, (Xp a).Nonempty) {σ : ℝ} (hσ : 0 < σ) (k : Fin K) :
    commonRateUser P h Xc Xp σ k = 0 := by
  rw [commonRateUser_def, jointEff_of_pc_zero hpc, constellationCondEntropy_prod_snd hXc
    (piConstellation_nonempty univ fun a _ ↦ hXp a) _ hσ, log2_eq_logb]; ring

/-- Under SDMA (`P.pc = 0`), the exact SIC-free and SIC private rates coincide for `0 < σ`. -/
theorem privateRateSICFree_eq_privateRateSIC_of_pc_eq_zero {P : RSMAPrecoder nT K}
    (hpc : P.pc = 0) (h : Fin K → Fin nT → ℂ) {Xc : Finset ℂ} {Xp : Fin K → Finset ℂ}
    (hXc : Xc.Nonempty) (hXp : ∀ a, (Xp a).Nonempty) {σ : ℝ} (hσ : 0 < σ) (k : Fin K) :
    privateRateSICFree P h Xc Xp σ k = privateRateSIC P h Xp σ k := by
  rw [privateRateSICFree_def, privateRateSIC_def, jointEff_of_pc_zero hpc, jointEff_of_pc_zero hpc,
    constellationCondEntropy_prod_snd hXc (piConstellation_nonempty univ fun a _ ↦ hXp a) _ hσ,
    constellationCondEntropy_prod_snd hXc
      (piConstellation_nonempty (univ.erase k) fun a _ ↦ hXp a) _ hσ]; ring

end SDMASpecialization

/-! ### Section 5: Eq. (19) Strong Common-Interference Limit -/

section StrongInterferenceLimit

private lemma tendsto_exp_neg_normSq_linear_atTop {v : ℂ} (hv : v ≠ 0) (w : ℂ) {d : ℝ}
    (hd : 0 < d) :
    Tendsto (fun t : ℝ ↦ exp (-Complex.normSq ((t : ℂ) * v + w) / d)) atTop (𝓝 0) := by
  have hlin : Tendsto (fun t : ℝ ↦ t * ‖v‖ - ‖w‖) atTop atTop :=
    (tendsto_id.atTop_mul_const (norm_pos_iff.mpr hv)).atTop_add tendsto_const_nhds
  have hnorm : Tendsto (fun t : ℝ ↦ ‖(t : ℂ) * v + w‖) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hlin
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have h1 := norm_sub_norm_le ((t : ℂ) * v) (-w)
    rwa [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_real, norm_of_nonneg ht] at h1
  have hsq : Tendsto (fun t : ℝ ↦ Complex.normSq ((t : ℂ) * v + w)) atTop atTop := by
    rw [show (fun t : ℝ ↦ Complex.normSq ((t : ℂ) * v + w)) =
        fun t : ℝ ↦ ‖(t : ℂ) * v + w‖ * ‖(t : ℂ) * v + w‖ from
      funext fun t ↦ by rw [Complex.normSq_eq_norm_sq, sq]]
    exact hnorm.atTop_mul_atTop₀ hnorm
  have hdiv : Tendsto (fun t : ℝ ↦ -Complex.normSq ((t : ℂ) * v + w) / d) atTop atBot := by
    rw [show (fun t : ℝ ↦ -Complex.normSq ((t : ℂ) * v + w) / d) =
        fun t : ℝ ↦ -(Complex.normSq ((t : ℂ) * v + w) * d⁻¹) from funext fun _ ↦ by ring]
    exact tendsto_neg_atTop_atBot.comp (hsq.atTop_mul_const (inv_pos.mpr hd))
  exact tendsto_exp_atBot.comp hdiv

private lemma tendsto_sum_exp_prod_add_atTop {β : Type*} {A : Finset ℂ} {B : Finset β}
    {c : ℂ} (hc : c ≠ 0) (g : β → ℂ) {d : ℝ} (hd : 0 < d) (a : ℂ) (ha : a ∈ A) (b : β) (n : ℂ) :
    Tendsto (fun t : ℝ ↦ ∑ q ∈ A ×ˢ B,
        exp (-Complex.normSq (((t : ℂ) * c * a + g b) - ((t : ℂ) * c * q.1 + g q.2) + n) / d))
      atTop (𝓝 (∑ b' ∈ B, exp (-Complex.normSq (g b - g b' + n) / d))) := by
  have hsplit : ∀ t : ℝ, (∑ q ∈ A ×ˢ B, exp
        (-Complex.normSq (((t : ℂ) * c * a + g b) - ((t : ℂ) * c * q.1 + g q.2) + n) / d)) =
      (∑ b' ∈ B, exp (-Complex.normSq (g b - g b' + n) / d)) +
      ∑ a' ∈ A.erase a, ∑ b' ∈ B, exp
        (-Complex.normSq ((t : ℂ) * (c * (a - a')) + (g b - g b' + n)) / d) := fun t ↦ by
    rw [sum_product, ← add_sum_erase A _ ha]
    congr 1
    · exact sum_congr rfl fun _ _ ↦ by congr 4; ring
    · exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by congr 4; ring
  simp_rw [hsplit]
  have htail : Tendsto (fun t : ℝ ↦ ∑ a' ∈ A.erase a, ∑ b' ∈ B, exp
      (-Complex.normSq ((t : ℂ) * (c * (a - a')) + (g b - g b' + n)) / d)) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _a' ∈ A.erase a, ∑ _b' ∈ B, (0 : ℝ) by simp]
    refine tendsto_finsetSum _ fun a' ha' ↦ tendsto_finsetSum _ fun b' _ ↦
      tendsto_exp_neg_normSq_linear_atTop
        (mul_ne_zero hc (sub_ne_zero.mpr (Ne.symm (mem_erase.mp ha').1))) (g b - g b' + n) hd
  simpa only [add_zero] using tendsto_const_nhds.add htail

private lemma tendsto_condEntropyApprox_prod_add_atTop {β : Type*} {A : Finset ℂ} {B : Finset β}
    (hA : A.Nonempty) (hB : B.Nonempty) {c : ℂ} (hc : c ≠ 0) (g : β → ℂ) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun t : ℝ ↦
        constellationCondEntropyApprox (A ×ˢ B) (fun x ↦ (t : ℂ) * c * x.1 + g x.2) σ)
      atTop (𝓝 (constellationCondEntropyApprox B g σ)) := by
  have hA_p : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  have hB_p : (0 : ℝ) < B.card := Nat.cast_pos.mpr hB.card_pos
  simp only [constellationCondEntropyApprox_def, card_product, Nat.cast_mul]
  rw [show 1 / (B.card : ℝ) * ∑ b ∈ B,
      logb 2 (∑ b' ∈ B, exp (-Complex.normSq (g b - g b') / (2 * σ ^ 2))) =
    1 / ((A.card : ℝ) * (B.card : ℝ)) * ∑ p ∈ A ×ˢ B,
      logb 2 (∑ b' ∈ B, exp (-Complex.normSq (g p.2 - g b') / (2 * σ ^ 2))) from by
    rw [sum_product]; dsimp only; rw [sum_const, nsmul_eq_mul]; field_simp [hA_p.ne', hB_p.ne']]
  refine (tendsto_finsetSum (A ×ˢ B) fun p hp ↦ ?_).const_mul _
  rcases mem_product.mp hp with ⟨ha, hb⟩
  have ht := tendsto_sum_exp_prod_add_atTop (B :=
    B) hc g (by positivity : 0 < 2 * σ ^ 2) p.1 ha p.2 0
  simp only [add_zero] at ht; simp only [logb]
  exact ((continuousAt_log (sum_pos (fun _ _ ↦ exp_pos _) ⟨p.2,
    hb⟩).ne').tendsto.comp ht).div_const _

private lemma tendsto_condEntropy_prod_add_atTop {β : Type*} {A : Finset ℂ} {B : Finset β}
    (hA : A.Nonempty) (hB : B.Nonempty) {c : ℂ} (hc : c ≠ 0) (g : β → ℂ) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun t : ℝ ↦
        constellationCondEntropy (A ×ˢ B) (fun x ↦ (t : ℂ) * c * x.1 + g x.2) σ)
      atTop (𝓝 (constellationCondEntropy B g σ)) := by
  have hv : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hA_p : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  have hB_p : (0 : ℝ) < B.card := Nat.cast_pos.mpr hB.card_pos
  simp only [constellationCondEntropy_def, card_product, Nat.cast_mul]
  rw [show 1 / (B.card : ℝ) * ∑ b ∈ B, complexGaussianExpect σ
      (fun n ↦ logb 2 (∑ b' ∈ B, exp (-Complex.normSq (g b - g b' + n) / σ ^ 2))) =
    1 / ((A.card : ℝ) * (B.card : ℝ)) * ∑ p ∈ A ×ˢ B, complexGaussianExpect σ
      (fun n ↦ logb 2 (∑ b' ∈ B, exp (-Complex.normSq (g p.2 - g b' + n) / σ ^ 2))) from by
    rw [sum_product]; dsimp only; rw [sum_const, nsmul_eq_mul]; field_simp [hA_p.ne', hB_p.ne']]
  refine tendsto_const_nhds.add ((tendsto_finsetSum (A ×ˢ B) fun p hp ↦ ?_).const_mul _)
  rcases mem_product.mp hp with ⟨ha, hb⟩; simp only [complexGaussianExpect_def]
  let bound : ℂ → ℝ := fun n ↦ (log 2)⁻¹ * (log ((A ×ˢ B).card : ℝ) * complexGaussianPDF (σ ^ 2) n +
    complexGaussianPDF (σ ^ 2) n * (Complex.normSq n / σ ^ 2))
  refine tendsto_integral_filter_of_dominated_convergence bound
    (Filter.Eventually.of_forall fun t ↦ (integrable_logb_sum_exp_mul_pdf
      (fun x : ℂ × β ↦ (t : ℂ) * c * x.1 + g x.2) hσ hp).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t ↦ ae_of_all _ fun n ↦ norm_logb_sum_exp_mul_pdf_le
      (fun x : ℂ × β ↦ (t : ℂ) * c * x.1 + g x.2) hσ hp n)
    ((((integrable_complexGaussianPDF hv.le).const_mul _).add
      (integrable_complexGaussianPDF_mul_normSq_div hv)).const_mul _) (ae_of_all _ fun n ↦ ?_)
  simp only [logb]
  exact (((continuousAt_log (sum_pos (fun _ _ ↦ exp_pos _) ⟨p.2, hb⟩).ne').tendsto.comp
    (tendsto_sum_exp_prod_add_atTop hc g hv p.1 ha p.2 n)).div_const _).mul_const _

variable {nT K : ℕ}

private lemma jointEffSignal_scale_pc (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    (M : Finset (Fin K)) (k : Fin K) (t : ℝ) :
    jointEffSignal { pc := fun i ↦ (t : ℂ) * P.pc i, p := P.p } h M k =
      fun x ↦ (t : ℂ) * misoInner (h k) P.pc * x.1 + privateEffSignal P h M k x.2 := by
  ext x; rw [jointEffSignal_def, misoInner_const_mul_right, privateEffSignal_def,
    privateEffSignal_def]

/-- Approximate strong common-interference limit as the common precoder scales by `t → +∞`. -/
theorem tendsto_privateRateSICFreeApprox_atTop (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    {Xc : Finset ℂ} {Xp : Fin K → Finset ℂ} (hXc : Xc.Nonempty) (hXp : ∀ a, (Xp a).Nonempty)
    {σ : ℝ} (hσ : 0 < σ) (k : Fin K) (hg : misoInner (h k) P.pc ≠ 0) :
    Tendsto (fun t : ℝ ↦
        privateRateSICFreeApprox { pc := fun i ↦ (t : ℂ) * P.pc i, p := P.p } h Xc Xp σ k)
      atTop (𝓝 (privateRateSICApprox P h Xp σ k)) := by
  simp_rw [privateRateSICFreeApprox_def, jointEffSignal_scale_pc]; rw [privateRateSICApprox_def]
  exact (tendsto_const_nhds.sub (tendsto_condEntropyApprox_prod_add_atTop hXc
    (piConstellation_nonempty univ fun a _ ↦ hXp a) hg (privateEffSignal P h univ k) hσ)).add
    (tendsto_condEntropyApprox_prod_add_atTop hXc
      (piConstellation_nonempty (univ.erase k) fun a _ ↦ hXp a) hg
      (privateEffSignal P h (univ.erase k) k) hσ)

/-- Exact strong common-interference limit as the common precoder scales by `t → +∞`. -/
theorem tendsto_privateRateSICFree_atTop (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    {Xc : Finset ℂ} {Xp : Fin K → Finset ℂ} (hXc : Xc.Nonempty) (hXp : ∀ a, (Xp a).Nonempty)
    {σ : ℝ} (hσ : 0 < σ) (k : Fin K) (hg : misoInner (h k) P.pc ≠ 0) :
    Tendsto (fun t : ℝ ↦
        privateRateSICFree { pc := fun i ↦ (t : ℂ) * P.pc i, p := P.p } h Xc Xp σ k)
      atTop (𝓝 (privateRateSIC P h Xp σ k)) := by
  simp_rw [privateRateSICFree_def, jointEffSignal_scale_pc]; rw [privateRateSIC_def]
  exact (tendsto_const_nhds.sub (tendsto_condEntropy_prod_add_atTop hXc
    (piConstellation_nonempty univ fun a _ ↦ hXp a) hg (privateEffSignal P h univ k) hσ)).add
    (tendsto_condEntropy_prod_add_atTop hXc
      (piConstellation_nonempty (univ.erase k) fun a _ ↦ hXp a) hg
      (privateEffSignal P h (univ.erase k) k) hσ)

end StrongInterferenceLimit

/-! ### Section 6: Concrete Non-Vacuity Witness -/

/-- Concrete 2-antenna, 2-user BPSK witness verifying exact non-negativity, alphabet upper bounds,
exact SIC dominance, and SDMA reduction simultaneously. -/
theorem rsma_achievable_rates_witness :
    ∃ (P Psdma : RSMAPrecoder 2 2) (h : Fin 2 → Fin 2 → ℂ) (Xc : Finset ℂ) (Xp : Fin 2 → Finset ℂ),
      IsNormalizedConstellation Xc ∧ (∀ a, IsNormalizedConstellation (Xp a)) ∧
      0 ≤ commonRate P h Xc Xp 1 ∧ commonRate P h Xc Xp 1 ≤ log2 (Xc.card : ℝ) ∧
      (∀ k : Fin 2, 0 ≤ privateRateSICFree P h Xc Xp 1 k ∧
        privateRateSICFree P h Xc Xp 1 k ≤ privateRateSIC P h Xp 1 k ∧
        privateRateSIC P h Xp 1 k ≤ log2 ((Xp k).card : ℝ)) ∧
      (∀ k : Fin 2, commonRateUser Psdma h Xc Xp 1 k = 0 ∧
        privateRateSICFree Psdma h Xc Xp 1 k = privateRateSIC Psdma h Xp 1 k) := by
  let P : RSMAPrecoder 2 2 := { pc := ![1, 1], p := ![![1, 0], ![0, 1]] }
  let Psdma : RSMAPrecoder 2 2 := { pc := 0, p := ![![1, 0], ![0, 1]] }
  let h : Fin 2 → Fin 2 → ℂ := ![![1, 0], ![0, 1]]
  let Xc : Finset ℂ := {1, -1}
  let Xp : Fin 2 → Finset ℂ := fun _ ↦ {1, -1}
  have hB : IsNormalizedConstellation Xc := isNormalizedConstellation_bpsk
  have hXc : Xc.Nonempty := (isNormalizedConstellation_iff.mp hB).1
  have hXp : ∀ a : Fin 2, (Xp a).Nonempty := fun _ ↦ hXc
  refine ⟨P, Psdma, h, Xc, Xp, hB, fun _ ↦ hB, commonRate_nonneg P h hXc hXp zero_lt_one,
    commonRate_le_log2 P h hXc hXp zero_lt_one,
    fun k ↦ ⟨privateRateSICFree_nonneg P h hXc hXp zero_lt_one k,
      privateRateSICFree_le_privateRateSIC P h hXc hXp zero_lt_one k,
      privateRateSIC_le_log2 P h hXp zero_lt_one k⟩,
    fun k ↦ ⟨commonRateUser_eq_zero_of_pc_eq_zero rfl h hXc hXp zero_lt_one k,
      privateRateSICFree_eq_privateRateSIC_of_pc_eq_zero rfl h hXc hXp zero_lt_one k⟩⟩

end Papers.arxiv_2506_12668

end
