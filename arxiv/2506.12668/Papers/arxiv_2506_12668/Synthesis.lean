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

public import Papers.arxiv_2506_12668.AchievableRates
public import Papers.arxiv_2506_12668.LargeScale

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cross-Module End-to-End RSMA Synthesis (`arXiv:2506.12668v2`)

End-to-end specialization of Propositions 1–3, Algorithms 1 and 4 convergence, and Section V
inter-group rate reduction directly onto the concrete `RSMAPrecoder`, `GroupedRSMAPrecoder`, and
exact/approximate achievable-rate carriers from `AchievableRates`, `WSROptimization`,
`MMFOptimization`, and `LargeScale`, using standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_12668.rsma_wsr_prop_sic`, `Papers.arxiv_2506_12668.rsma_wsr_prop_sicFree`,
  `Papers.arxiv_2506_12668.rsma_wsr_prop_sicFreeApprox`,
  `Papers.arxiv_2506_12668.rsma_wsr_p1_iff_p2_sic`,
  `Papers.arxiv_2506_12668.rsma_wsr_p1_iff_p2_sicFree`,
  `Papers.arxiv_2506_12668.rsma_c_opt_prop_sic`,
  `Papers.arxiv_2506_12668.rsma_c_opt_prop_sicFree`: Propositions 1 and 2 on RSMA rates.
- `Papers.arxiv_2506_12668.rsma_psga_wsr_sicFreeApprox_tendsto`,
  `Papers.arxiv_2506_12668.rsma_psga_wsr_sicApprox_tendsto`,
  `Papers.arxiv_2506_12668.rsma_mmf_lse_altOpt_sicFree_tendsto`,
  `Papers.arxiv_2506_12668.rsma_mmf_lse_altOpt_sic_tendsto`: constructive Algorithms 1 and 4
  convergence instantiated directly on upper-bounded RSMA WSR and MMF objectives, with
  unconditional non-degenerate witnesses
  `Papers.arxiv_2506_12668.rsma_psga_wsr_sicFreeApprox_nonvacuity_witness`,
  `Papers.arxiv_2506_12668.rsma_psga_wsr_sicApprox_nonvacuity_witness`, and
  `Papers.arxiv_2506_12668.rsma_mmf_lse_altOpt_sicFree_nonvacuity_witness`.
- `Papers.arxiv_2506_12668.commonRateUser_projectChannelSubspace`,
  `Papers.arxiv_2506_12668.privateRateSIC_projectChannelSubspace`,
  `Papers.arxiv_2506_12668.privateRateSICFree_projectChannelSubspace`,
  `Papers.arxiv_2506_12668.lsp_rates_invariant_and_power_strictly_decreased`: Proposition 3 (LSP)
  invariance of all exact and approximate RSMA rates under orthogonal projection onto the channel
  subspace paired with strict transmit-power reduction.
- `Papers.arxiv_2506_12668.groupedCommonRateUserApprox_eq_intraGroup`,
  `Papers.arxiv_2506_12668.groupedPrivateRateSICApprox_eq_intraGroup`,
  `Papers.arxiv_2506_12668.groupedPrivateRateSICFreeApprox_eq_intraGroup`,
  `Papers.arxiv_2506_12668.groupedCommonRateUser_eq_intraGroup`,
  `Papers.arxiv_2506_12668.groupedPrivateRateSIC_eq_intraGroup`,
  `Papers.arxiv_2506_12668.groupedPrivateRateSICFree_eq_intraGroup`: exact and approximate
  intra-group reductions of all six grouped RSMA achievable rates (Eqs. (7)–(9) and (14)–(16))
  under inter-group interference nulling (`main.tex:558`).
-/

public section

open scoped BigOperators
open Finset InformationTheory

namespace Papers.arxiv_2506_12668

section WSRAndMMFSynthesis

variable {nT K : ℕ}

/-- End-to-end specialization of Proposition 1 to exact SIC RSMA rates. -/
theorem rsma_wsr_prop_sic [NeZero K] {u : Fin K → ℝ} {PT : ℝ} {h : Fin K → Fin nT → ℂ}
    {Xc : Finset ℂ} {Xp : Fin K → Finset ℂ} {σ : ℝ} {Pstar : RSMAPrecoder nT K}
    {cstar : Fin K → ℝ} {i : Fin K} (hu : ∀ k : Fin K, u k ≤ u i)
    (hopt : IsWSROptimal u RSMAPrecoder.frobNormSq PT (fun P ↦ commonRate P h Xc Xp σ)
      (fun P ↦ privateRateSIC P h Xp σ) Pstar cstar) :
    IsWSROptimal u RSMAPrecoder.frobNormSq PT (fun P ↦ commonRate P h Xc Xp σ)
      (fun P ↦ privateRateSIC P h Xp σ) Pstar
      (singleUserCommonAlloc (commonRate Pstar h Xc Xp σ) i) ∧
    wsrObj u (privateRateSIC Pstar h Xp σ)
      (singleUserCommonAlloc (commonRate Pstar h Xc Xp σ) i) =
    wsrObj u (privateRateSIC Pstar h Xp σ) cstar :=
  wsr_prop hu hopt

/-- End-to-end specialization of Proposition 1 to exact SIC-free RSMA rates. -/
theorem rsma_wsr_prop_sicFree [NeZero K] {u : Fin K → ℝ} {PT : ℝ} {h : Fin K → Fin nT → ℂ}
    {Xc : Finset ℂ} {Xp : Fin K → Finset ℂ} {σ : ℝ} {Pstar : RSMAPrecoder nT K}
    {cstar : Fin K → ℝ} {i : Fin K} (hu : ∀ k : Fin K, u k ≤ u i)
    (hopt : IsWSROptimal u RSMAPrecoder.frobNormSq PT (fun P ↦ commonRate P h Xc Xp σ)
      (fun P ↦ privateRateSICFree P h Xc Xp σ) Pstar cstar) :
    IsWSROptimal u RSMAPrecoder.frobNormSq PT (fun P ↦ commonRate P h Xc Xp σ)
      (fun P ↦ privateRateSICFree P h Xc Xp σ) Pstar
      (singleUserCommonAlloc (commonRate Pstar h Xc Xp σ) i) ∧
    wsrObj u (privateRateSICFree Pstar h Xc Xp σ)
      (singleUserCommonAlloc (commonRate Pstar h Xc Xp σ) i) =
    wsrObj u (privateRateSICFree Pstar h Xc Xp σ) cstar :=
  wsr_prop hu hopt

/-- End-to-end specialization of Proposition 1 to approximate SIC-free RSMA
rates. -/
theorem rsma_wsr_prop_sicFreeApprox [NeZero K] {u : Fin K → ℝ} {PT : ℝ} {h : Fin K → Fin nT → ℂ}
    {Xc : Finset ℂ} {Xp : Fin K → Finset ℂ} {σ : ℝ} {Pstar : RSMAPrecoder nT K}
    {cstar : Fin K → ℝ} {i : Fin K} (hu : ∀ k : Fin K, u k ≤ u i)
    (hopt : IsWSROptimal u RSMAPrecoder.frobNormSq PT (fun P ↦ commonRateApprox P h Xc Xp σ)
      (fun P ↦ privateRateSICFreeApprox P h Xc Xp σ) Pstar cstar) :
    IsWSROptimal u RSMAPrecoder.frobNormSq PT (fun P ↦ commonRateApprox P h Xc Xp σ)
      (fun P ↦ privateRateSICFreeApprox P h Xc Xp σ) Pstar
      (singleUserCommonAlloc (commonRateApprox Pstar h Xc Xp σ) i) ∧
    wsrObj u (privateRateSICFreeApprox Pstar h Xc Xp σ)
      (singleUserCommonAlloc (commonRateApprox Pstar h Xc Xp σ) i) =
    wsrObj u (privateRateSICFreeApprox Pstar h Xc Xp σ) cstar :=
  wsr_prop hu hopt

/-- End-to-end equivalence between $\mathcal{P}_1$ and $\mathcal{P}_2$ on exact SIC RSMA rates,
discharging common-rate non-negativity automatically via `commonRate_nonneg`. -/
theorem rsma_wsr_p1_iff_p2_sic [NeZero K] {u : Fin K → ℝ} {i : Fin K} {PT : ℝ}
    {h : Fin K → Fin nT → ℂ} {Xc : Finset ℂ} {Xp : Fin K → Finset ℂ} {σ : ℝ}
    {Pstar : RSMAPrecoder nT K} (hXc : Xc.Nonempty) (hXp : ∀ a, (Xp a).Nonempty) (hσ : 0 < σ)
    (hu : ∀ k : Fin K, u k ≤ u i) :
    IsWSROptimal u RSMAPrecoder.frobNormSq PT (fun P ↦ commonRate P h Xc Xp σ)
      (fun P ↦ privateRateSIC P h Xp σ) Pstar
      (singleUserCommonAlloc (commonRate Pstar h Xc Xp σ) i) ↔
    IsReducedWSROptimal u i RSMAPrecoder.frobNormSq PT (fun P ↦ commonRate P h Xc Xp σ)
      (fun P ↦ privateRateSIC P h Xp σ) Pstar :=
  isWSROptimal_singleUserCommonAlloc_iff_isReducedWSROptimal hu
    (fun P _ ↦ commonRate_nonneg P h hXc hXp hσ)

/-- End-to-end equivalence between $\mathcal{P}_1$ and $\mathcal{P}_2$ on exact SIC-free RSMA
rates. -/
theorem rsma_wsr_p1_iff_p2_sicFree [NeZero K] {u : Fin K → ℝ} {i : Fin K} {PT : ℝ}
    {h : Fin K → Fin nT → ℂ} {Xc : Finset ℂ} {Xp : Fin K → Finset ℂ} {σ : ℝ}
    {Pstar : RSMAPrecoder nT K} (hXc : Xc.Nonempty) (hXp : ∀ a, (Xp a).Nonempty) (hσ : 0 < σ)
    (hu : ∀ k : Fin K, u k ≤ u i) :
    IsWSROptimal u RSMAPrecoder.frobNormSq PT (fun P ↦ commonRate P h Xc Xp σ)
      (fun P ↦ privateRateSICFree P h Xc Xp σ) Pstar
      (singleUserCommonAlloc (commonRate Pstar h Xc Xp σ) i) ↔
    IsReducedWSROptimal u i RSMAPrecoder.frobNormSq PT (fun P ↦ commonRate P h Xc Xp σ)
      (fun P ↦ privateRateSICFree P h Xc Xp σ) Pstar :=
  isWSROptimal_singleUserCommonAlloc_iff_isReducedWSROptimal hu
    (fun P _ ↦ commonRate_nonneg P h hXc hXp hσ)

/-- End-to-end specialization of Proposition 2 to arbitrary unsorted exact
SIC private rates, automatically discharging `0 ≤ commonRate`. -/
theorem rsma_c_opt_prop_sic [NeZero K] (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    {Xc : Finset ℂ} {Xp : Fin K → Finset ℂ} {σ : ℝ} {c : Fin K → ℝ} (hXc : Xc.Nonempty)
    (hXp : ∀ a, (Xp a).Nonempty) (hσ : 0 < σ)
    (hc : IsFeasibleCommonAlloc (commonRate P h Xc Xp σ) c) :
    mmfObj (privateRateSIC P h Xp σ) c ≤
      mmfObj (privateRateSIC P h Xp σ)
        (commonRateAllocGeneral (commonRate P h Xc Xp σ) (privateRateSIC P h Xp σ)
          (commonRate_nonneg P h hXc hXp hσ)) :=
  c_opt_prop_general (commonRate_nonneg P h hXc hXp hσ) hc

/-- End-to-end specialization of Proposition 2 to arbitrary unsorted exact
SIC-free private rates. -/
theorem rsma_c_opt_prop_sicFree [NeZero K] (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    {Xc : Finset ℂ} {Xp : Fin K → Finset ℂ} {σ : ℝ} {c : Fin K → ℝ} (hXc : Xc.Nonempty)
    (hXp : ∀ a, (Xp a).Nonempty) (hσ : 0 < σ)
    (hc : IsFeasibleCommonAlloc (commonRate P h Xc Xp σ) c) :
    mmfObj (privateRateSICFree P h Xc Xp σ) c ≤
      mmfObj (privateRateSICFree P h Xc Xp σ)
        (commonRateAllocGeneral (commonRate P h Xc Xp σ) (privateRateSICFree P h Xc Xp σ)
          (commonRate_nonneg P h hXc hXp hσ)) :=
  c_opt_prop_general (commonRate_nonneg P h hXc hXp hσ) hc

/-- Concrete alphabet-cardinality upper bound on the reduced WSR approximate SIC-free objective. -/
theorem reducedWSRObj_sicFreeApprox_le_bound [NeZero K] {u : Fin K → ℝ} (hu : ∀ k, 0 ≤ u k)
    (i : Fin K) (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ) {Xc : Finset ℂ}
    {Xp : Fin K → Finset ℂ} (hXc : Xc.Nonempty) (hXp : ∀ a, (Xp a).Nonempty) (σ : ℝ) :
    reducedWSRObj u i (commonRateApprox P h Xc Xp σ) (privateRateSICFreeApprox P h Xc Xp σ) ≤
      u i * log2 (Xc.card : ℝ) + ∑ k : Fin K, u k * log2 ((Xp k).card : ℝ) := by
  rw [reducedWSRObj_def]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (commonRateApprox_le_log2 P h hXc hXp σ) (hu i))
    (Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (privateRateSICFreeApprox_le_log2 P h hXc hXp σ k) (hu k))

/-- Concrete alphabet-cardinality upper bound on the reduced WSR approximate SIC objective. -/
theorem reducedWSRObj_sicApprox_le_bound [NeZero K] {u : Fin K → ℝ} (hu : ∀ k, 0 ≤ u k) (i : Fin K)
    (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ) {Xc : Finset ℂ} {Xp : Fin K → Finset ℂ}
    (hXc : Xc.Nonempty) (hXp : ∀ a, (Xp a).Nonempty) (σ : ℝ) :
    reducedWSRObj u i (commonRateApprox P h Xc Xp σ) (privateRateSICApprox P h Xp σ) ≤
      u i * log2 (Xc.card : ℝ) + ∑ k : Fin K, u k * log2 ((Xp k).card : ℝ) := by
  rw [reducedWSRObj_def]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (commonRateApprox_le_log2 P h hXc hXp σ) (hu i))
    (Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (privateRateSICApprox_le_log2 P h hXp σ k) (hu k))

/-- End-to-end Algorithm 1 (PSGA) convergence and finite-time $\varepsilon$-stopping on the actual
SIC-free approximate reduced WSR objective. -/
theorem rsma_psga_wsr_sicFreeApprox_tendsto [NeZero K] {u : Fin K → ℝ} (hu : ∀ k, 0 ≤ u k)
    (i : Fin K) (h : Fin K → Fin nT → ℂ) {Xc : Finset ℂ} {Xp : Fin K → Finset ℂ}
    (hXc : Xc.Nonempty) (hXp : ∀ a, (Xp a).Nonempty) (σ : ℝ)
    {PT αArmijo β tMin ε : ℝ} {m : ℕ}
    (subgrad : EuclideanSpace ℂ (Fin nT × Option (Fin K)) →
      EuclideanSpace ℂ (Fin nT × Option (Fin K)))
    (P0 : RSMAPrecoder nT K) (hPT : 0 < PT) (hP0 : P0.frobNormSq = PT) (hα : 0 ≤ αArmijo)
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hm : β ^ m ≤ tMin) (hε : 0 < ε)
    (hnondeg : ∀ v : ℕ,
      let f : RSMAPrecoder nT K → ℝ :=
        fun P ↦ reducedWSRObj u i (commonRateApprox P h Xc Xp σ)
          (privateRateSICFreeApprox P h Xc Xp σ)
      let fE : EuclideanSpace ℂ (Fin nT × Option (Fin K)) → ℝ :=
        fun x ↦ f (RSMAPrecoder.ofEuclidean x)
      let Pv := psgaSeq fE PT norm αArmijo β tMin m subgrad P0.toEuclidean v
      let ΔP := subgrad Pv
      let t := backtrackingStepSize fE PT norm αArmijo β tMin Pv ΔP m
      norm (Pv + t • ΔP) ≠ 0) :
    let f : RSMAPrecoder nT K → ℝ :=
      fun P ↦ reducedWSRObj u i (commonRateApprox P h Xc Xp σ)
        (privateRateSICFreeApprox P h Xc Xp σ)
    let fE : EuclideanSpace ℂ (Fin nT × Option (Fin K)) → ℝ :=
      fun x ↦ f (RSMAPrecoder.ofEuclidean x)
    let B : ℝ := u i * log2 (Xc.card : ℝ) + ∑ k : Fin K, u k * log2 ((Xp k).card : ℝ)
    let seq : ℕ → RSMAPrecoder nT K := fun v ↦
      RSMAPrecoder.ofEuclidean (psgaSeq fE PT norm αArmijo β tMin m subgrad P0.toEuclidean v)
    Monotone (fun v ↦ f (seq v)) ∧
      (∃ L : ℝ, L ≤ B ∧ (∀ v : ℕ, f (seq v) ≤ L) ∧
        Filter.Tendsto (fun v ↦ f (seq v)) Filter.atTop (nhds L)) ∧
      (∃ V : ℕ, ∀ v ≥ V, |f (seq (v + 1)) - f (seq v)| < ε) := by
  exact (psga_rsma_precoder_tendsto
    (f := fun P ↦ reducedWSRObj u i (commonRateApprox P h Xc Xp σ)
      (privateRateSICFreeApprox P h Xc Xp σ))
    subgrad P0 hPT hP0 hα hβ₀ hβ₁ hm
    (fun v ↦ (norm_nonneg _).lt_of_ne' (hnondeg v))
    (fun Q ↦ reducedWSRObj_sicFreeApprox_le_bound hu i Q h hXc hXp σ) hε).2

/-- End-to-end Algorithm 1 (PSGA) convergence and finite-time $\varepsilon$-stopping on the actual
SIC approximate reduced WSR objective. -/
theorem rsma_psga_wsr_sicApprox_tendsto [NeZero K] {u : Fin K → ℝ} (hu : ∀ k, 0 ≤ u k) (i : Fin K)
    (h : Fin K → Fin nT → ℂ) {Xc : Finset ℂ} {Xp : Fin K → Finset ℂ} (hXc : Xc.Nonempty)
    (hXp : ∀ a, (Xp a).Nonempty) (σ : ℝ) {PT αArmijo β tMin ε : ℝ} {m : ℕ}
    (subgrad : EuclideanSpace ℂ (Fin nT × Option (Fin K)) →
      EuclideanSpace ℂ (Fin nT × Option (Fin K)))
    (P0 : RSMAPrecoder nT K) (hPT : 0 < PT) (hP0 : P0.frobNormSq = PT) (hα : 0 ≤ αArmijo)
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hm : β ^ m ≤ tMin) (hε : 0 < ε)
    (hnondeg : ∀ v : ℕ,
      let f : RSMAPrecoder nT K → ℝ :=
        fun P ↦ reducedWSRObj u i (commonRateApprox P h Xc Xp σ) (privateRateSICApprox P h Xp σ)
      let fE : EuclideanSpace ℂ (Fin nT × Option (Fin K)) → ℝ :=
        fun x ↦ f (RSMAPrecoder.ofEuclidean x)
      let Pv := psgaSeq fE PT norm αArmijo β tMin m subgrad P0.toEuclidean v
      let ΔP := subgrad Pv
      let t := backtrackingStepSize fE PT norm αArmijo β tMin Pv ΔP m
      norm (Pv + t • ΔP) ≠ 0) :
    let f : RSMAPrecoder nT K → ℝ :=
      fun P ↦ reducedWSRObj u i (commonRateApprox P h Xc Xp σ) (privateRateSICApprox P h Xp σ)
    let fE : EuclideanSpace ℂ (Fin nT × Option (Fin K)) → ℝ :=
      fun x ↦ f (RSMAPrecoder.ofEuclidean x)
    let B : ℝ := u i * log2 (Xc.card : ℝ) + ∑ k : Fin K, u k * log2 ((Xp k).card : ℝ)
    let seq : ℕ → RSMAPrecoder nT K := fun v ↦
      RSMAPrecoder.ofEuclidean (psgaSeq fE PT norm αArmijo β tMin m subgrad P0.toEuclidean v)
    Monotone (fun v ↦ f (seq v)) ∧
      (∃ L : ℝ, L ≤ B ∧ (∀ v : ℕ, f (seq v) ≤ L) ∧
        Filter.Tendsto (fun v ↦ f (seq v)) Filter.atTop (nhds L)) ∧
      (∃ V : ℕ, ∀ v ≥ V, |f (seq (v + 1)) - f (seq v)| < ε) := by
  exact (psga_rsma_precoder_tendsto
    (f := fun P ↦ reducedWSRObj u i (commonRateApprox P h Xc Xp σ) (privateRateSICApprox P h Xp σ))
    subgrad P0 hPT hP0 hα hβ₀ hβ₁ hm
    (fun v ↦ (norm_nonneg _).lt_of_ne' (hnondeg v))
    (fun Q ↦ reducedWSRObj_sicApprox_le_bound hu i Q h hXc hXp σ) hε).2

/-- Alphabet-cardinality upper bound on the LSE-smoothed MMF objective for exact SIC-free RSMA rates
with smoothing parameter $\gamma < 0$. -/
theorem lseMinApprox_sicFree_le_bound [NeZero K] {γ : ℝ} (hγ : γ < 0) (P : RSMAPrecoder nT K)
    (h : Fin K → Fin nT → ℂ) {Xc : Finset ℂ} {Xp : Fin K → Finset ℂ} (hXc : Xc.Nonempty)
    (hXp : ∀ a, (Xp a).Nonempty) {σ : ℝ} (hσ : 0 < σ) {c : Fin K → ℝ}
    (hc : IsFeasibleCommonAlloc (commonRate P h Xc Xp σ) c) :
    lseMinApprox γ (fun k ↦ c k + privateRateSICFree P h Xc Xp σ k) ≤
      log2 (Xc.card : ℝ) + log2 ((Xp ⟨0, NeZero.pos K⟩).card : ℝ) := by
  have hgap := (lseMinApprox_gap_bounds (fun k ↦ c k + privateRateSICFree P h Xc Xp σ k) hγ).1
  have hmin : pointwiseMin (fun k ↦ c k + privateRateSICFree P h Xc Xp σ k) ≤
      c ⟨0, NeZero.pos K⟩ + privateRateSICFree P h Xc Xp σ ⟨0, NeZero.pos K⟩ :=
    pointwiseMin_le _ ⟨0, NeZero.pos K⟩
  have hc0 : c ⟨0, NeZero.pos K⟩ ≤ log2 (Xc.card : ℝ) :=
    (hc.le_rate ⟨0, NeZero.pos K⟩).trans (commonRate_le_log2 P h hXc hXp hσ)
  have hp0 : privateRateSICFree P h Xc Xp σ ⟨0, NeZero.pos K⟩ ≤
      log2 ((Xp ⟨0, NeZero.pos K⟩).card : ℝ) :=
    privateRateSICFree_le_log2 P h hXc hXp hσ ⟨0, NeZero.pos K⟩
  linarith

/-- Alphabet-cardinality upper bound on the LSE-smoothed MMF objective for exact SIC RSMA rates
with smoothing parameter $\gamma < 0$. -/
theorem lseMinApprox_sic_le_bound [NeZero K] {γ : ℝ} (hγ : γ < 0) (P : RSMAPrecoder nT K)
    (h : Fin K → Fin nT → ℂ) {Xc : Finset ℂ} {Xp : Fin K → Finset ℂ} (hXc : Xc.Nonempty)
    (hXp : ∀ a, (Xp a).Nonempty) {σ : ℝ} (hσ : 0 < σ) {c : Fin K → ℝ}
    (hc : IsFeasibleCommonAlloc (commonRate P h Xc Xp σ) c) :
    lseMinApprox γ (fun k ↦ c k + privateRateSIC P h Xp σ k) ≤
      log2 (Xc.card : ℝ) + log2 ((Xp ⟨0, NeZero.pos K⟩).card : ℝ) := by
  have hgap := (lseMinApprox_gap_bounds (fun k ↦ c k + privateRateSIC P h Xp σ k) hγ).1
  have hmin : pointwiseMin (fun k ↦ c k + privateRateSIC P h Xp σ k) ≤
      c ⟨0, NeZero.pos K⟩ + privateRateSIC P h Xp σ ⟨0, NeZero.pos K⟩ :=
    pointwiseMin_le _ ⟨0, NeZero.pos K⟩
  have hc0 : c ⟨0, NeZero.pos K⟩ ≤ log2 (Xc.card : ℝ) :=
    (hc.le_rate ⟨0, NeZero.pos K⟩).trans (commonRate_le_log2 P h hXc hXp hσ)
  have hp0 : privateRateSIC P h Xp σ ⟨0, NeZero.pos K⟩ ≤
      log2 ((Xp ⟨0, NeZero.pos K⟩).card : ℝ) :=
    privateRateSIC_le_log2 P h hXp hσ ⟨0, NeZero.pos K⟩
  linarith

/-- End-to-end constructive Algorithm 4 alternating MMF convergence on the actual exact SIC-free
RSMA log-sum-exp objective with explicit alphabet upper bound and freely varying common rate. -/
theorem rsma_mmf_lse_altOpt_sicFree_tendsto [NeZero K] {γ : ℝ} (hγ : γ < 0)
    (h : Fin K → Fin nT → ℂ) {Xc : Finset ℂ} {Xp : Fin K → Finset ℂ} (hXc : Xc.Nonempty)
    (hXp : ∀ a, (Xp a).Nonempty) {σ : ℝ} (hσ : 0 < σ)
    {PT αArmijo β tMin ε : ℝ} {m : ℕ}
    (subgrad : RSMAPrecoder nT K → (Fin K → ℝ) → EuclideanSpace ℂ (Fin nT × Option (Fin K)))
    (P0 : RSMAPrecoder nT K) (c0 : Fin K → ℝ)
    (hPT : 0 < PT) (hP0 : P0.frobNormSq = PT)
    (hc0 : IsFeasibleCommonAlloc (commonRate P0 h Xc Xp σ) c0)
    (hα : 0 ≤ αArmijo) (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hm : β ^ m ≤ tMin) (hε : 0 < ε)
    (hpos : ∀ v : ℕ,
      let Rc : RSMAPrecoder nT K → ℝ := fun Q ↦ commonRate Q h Xc Xp σ
      let Rp : RSMAPrecoder nT K → Fin K → ℝ := fun Q ↦ privateRateSICFree Q h Xc Xp σ
      let hRc : ∀ Q, 0 ≤ Rc Q := fun Q ↦ commonRate_nonneg Q h hXc hXp hσ
      let Pv := (mmfAltOptSeq γ PT αArmijo β tMin m Rc Rp hRc subgrad P0 c0 v).1
      let cMid := commonRateAllocGeneral (Rc Pv) (Rp Pv) (hRc Pv)
      let α := commonRateShare cMid (Rc Pv)
      let gE : EuclideanSpace ℂ (Fin nT × Option (Fin K)) → ℝ :=
        fun x ↦ lseMinApprox γ
          (fun k ↦ α k * Rc (RSMAPrecoder.ofEuclidean x) + Rp (RSMAPrecoder.ofEuclidean x) k)
      let ΔP := subgrad Pv α
      let t := backtrackingStepSize gE PT (fun x ↦ ‖x‖) αArmijo β tMin Pv.toEuclidean ΔP m
      0 < ‖Pv.toEuclidean + t • ΔP‖) :
    let Rc : RSMAPrecoder nT K → ℝ := fun Q ↦ commonRate Q h Xc Xp σ
    let Rp : RSMAPrecoder nT K → Fin K → ℝ := fun Q ↦ privateRateSICFree Q h Xc Xp σ
    let hRc : ∀ Q, 0 ≤ Rc Q := fun Q ↦ commonRate_nonneg Q h hXc hXp hσ
    let seq := mmfAltOptSeq γ PT αArmijo β tMin m Rc Rp hRc subgrad P0 c0
    let obj : ℕ → ℝ := fun v ↦ lseMinApprox γ (fun k ↦ (seq v).2 k + Rp (seq v).1 k)
    let B : ℝ := log2 (Xc.card : ℝ) + log2 ((Xp ⟨0, NeZero.pos K⟩).card : ℝ)
    (∀ v : ℕ, (seq v).1.frobNormSq = PT) ∧
      (∀ v : ℕ, IsFeasibleCommonAlloc (Rc (seq v).1) (seq v).2) ∧
      Monotone obj ∧
      (∃ L : ℝ, L ≤ B ∧ (∀ v : ℕ, obj v ≤ L) ∧
        Filter.Tendsto obj Filter.atTop (nhds L)) ∧
      (∃ V : ℕ, ∀ v ≥ V, |obj (v + 1) - obj v| < ε) :=
  mmf_lse_altOpt_tendsto hγ (fun Q ↦ commonRate_nonneg Q h hXc hXp hσ) subgrad P0 c0
    hPT hP0 hc0 hα hβ₀ hβ₁ hm hpos
    (fun P _ _ hc ↦ lseMinApprox_sicFree_le_bound hγ P h hXc hXp hσ hc) hε

/-- End-to-end constructive Algorithm 4 alternating MMF convergence on the actual exact SIC RSMA
log-sum-exp objective with explicit alphabet upper bound and freely varying common rate. -/
theorem rsma_mmf_lse_altOpt_sic_tendsto [NeZero K] {γ : ℝ} (hγ : γ < 0)
    (h : Fin K → Fin nT → ℂ) {Xc : Finset ℂ} {Xp : Fin K → Finset ℂ} (hXc : Xc.Nonempty)
    (hXp : ∀ a, (Xp a).Nonempty) {σ : ℝ} (hσ : 0 < σ)
    {PT αArmijo β tMin ε : ℝ} {m : ℕ}
    (subgrad : RSMAPrecoder nT K → (Fin K → ℝ) → EuclideanSpace ℂ (Fin nT × Option (Fin K)))
    (P0 : RSMAPrecoder nT K) (c0 : Fin K → ℝ)
    (hPT : 0 < PT) (hP0 : P0.frobNormSq = PT)
    (hc0 : IsFeasibleCommonAlloc (commonRate P0 h Xc Xp σ) c0)
    (hα : 0 ≤ αArmijo) (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hm : β ^ m ≤ tMin) (hε : 0 < ε)
    (hpos : ∀ v : ℕ,
      let Rc : RSMAPrecoder nT K → ℝ := fun Q ↦ commonRate Q h Xc Xp σ
      let Rp : RSMAPrecoder nT K → Fin K → ℝ := fun Q ↦ privateRateSIC Q h Xp σ
      let hRc : ∀ Q, 0 ≤ Rc Q := fun Q ↦ commonRate_nonneg Q h hXc hXp hσ
      let Pv := (mmfAltOptSeq γ PT αArmijo β tMin m Rc Rp hRc subgrad P0 c0 v).1
      let cMid := commonRateAllocGeneral (Rc Pv) (Rp Pv) (hRc Pv)
      let α := commonRateShare cMid (Rc Pv)
      let gE : EuclideanSpace ℂ (Fin nT × Option (Fin K)) → ℝ :=
        fun x ↦ lseMinApprox γ
          (fun k ↦ α k * Rc (RSMAPrecoder.ofEuclidean x) + Rp (RSMAPrecoder.ofEuclidean x) k)
      let ΔP := subgrad Pv α
      let t := backtrackingStepSize gE PT (fun x ↦ ‖x‖) αArmijo β tMin Pv.toEuclidean ΔP m
      0 < ‖Pv.toEuclidean + t • ΔP‖) :
    let Rc : RSMAPrecoder nT K → ℝ := fun Q ↦ commonRate Q h Xc Xp σ
    let Rp : RSMAPrecoder nT K → Fin K → ℝ := fun Q ↦ privateRateSIC Q h Xp σ
    let hRc : ∀ Q, 0 ≤ Rc Q := fun Q ↦ commonRate_nonneg Q h hXc hXp hσ
    let seq := mmfAltOptSeq γ PT αArmijo β tMin m Rc Rp hRc subgrad P0 c0
    let obj : ℕ → ℝ := fun v ↦ lseMinApprox γ (fun k ↦ (seq v).2 k + Rp (seq v).1 k)
    let B : ℝ := log2 (Xc.card : ℝ) + log2 ((Xp ⟨0, NeZero.pos K⟩).card : ℝ)
    (∀ v : ℕ, (seq v).1.frobNormSq = PT) ∧
      (∀ v : ℕ, IsFeasibleCommonAlloc (Rc (seq v).1) (seq v).2) ∧
      Monotone obj ∧
      (∃ L : ℝ, L ≤ B ∧ (∀ v : ℕ, obj v ≤ L) ∧
        Filter.Tendsto obj Filter.atTop (nhds L)) ∧
      (∃ V : ℕ, ∀ v ≥ V, |obj (v + 1) - obj v| < ε) :=
  mmf_lse_altOpt_tendsto hγ (fun Q ↦ commonRate_nonneg Q h hXc hXp hσ) subgrad P0 c0
    hPT hP0 hc0 hα hβ₀ hβ₁ hm hpos
    (fun P _ _ hc ↦ lseMinApprox_sic_le_bound hγ P h hXc hXp hσ hc) hε

private lemma witness2x2_facts :
    let h : Fin 2 → Fin 2 → ℂ := ![![1, 0], ![0, 1]]
    let Xc : Finset ℂ := {-1, 1}
    let P0 : RSMAPrecoder 2 2 :=
      ⟨![(1 / 2 : ℂ), (1 / 2 : ℂ)], ![![(1 / 2 : ℂ), 0], ![0, (1 / 2 : ℂ)]]⟩
    Xc.Nonempty ∧ Xc.card = 2 ∧ (∀ k : Fin 2, h k ≠ 0) ∧
      P0.frobNormSq = 1 ∧ P0.pc ≠ 0 ∧ (∀ k : Fin 2, P0.p k ≠ 0) ∧ P0.toEuclidean ≠ 0 := by
  intro h Xc P0
  have hP0 : P0.frobNormSq = 1 := by
    rw [RSMAPrecoder.frobNormSq_def, Fin.sum_univ_two]
    simp only [vecNormSq_def, Fin.sum_univ_two, P0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Complex.normSq_zero, add_zero, zero_add]
    norm_num [Complex.normSq_apply]
  refine ⟨⟨1, by simp [Xc]⟩, by rw [Finset.card_pair]; norm_num,
    Fin.forall_fin_two.mpr ⟨fun h0 ↦ by have := congrFun h0 0; simp [h] at this,
      fun h0 ↦ by have := congrFun h0 1; simp [h] at this⟩,
    hP0, fun h0 ↦ by have := congrFun h0 0; simp [P0] at this,
    Fin.forall_fin_two.mpr ⟨fun h0 ↦ by have := congrFun h0 0; simp [P0] at this,
      fun h0 ↦ by have := congrFun h0 1; simp [P0] at this⟩,
    fun h0 ↦ by
      have hsq : ‖P0.toEuclidean‖ ^ 2 = 1 := by rw [RSMAPrecoder.norm_toEuclidean_sq, hP0]
      have hn : ‖P0.toEuclidean‖ = 0 := by simpa using congrArg norm h0
      linarith [show (0 : ℝ) ^ 2 = 0 by norm_num, hn ▸ hsq]⟩

private lemma psgaSeq_id_subgrad_nondeg (f : RSMAPrecoder 2 2 → ℝ) (P0 : RSMAPrecoder 2 2)
    (hP0 : P0.frobNormSq = 1) :
    let fE : EuclideanSpace ℂ (Fin 2 × Option (Fin 2)) → ℝ :=
      fun x ↦ f (RSMAPrecoder.ofEuclidean x)
    ∀ v : ℕ,
      let Pv := psgaSeq fE 1 norm (1 / 2) (1 / 2) (1 / 2) 1 (fun x ↦ x) P0.toEuclidean v
      let t := backtrackingStepSize fE 1 norm (1 / 2) (1 / 2) (1 / 2) Pv Pv 1
      norm (Pv + t • Pv) ≠ 0 := by
  intro fE
  have hP0_norm : ‖P0.toEuclidean‖ = 1 := by
    have hsq : ‖P0.toEuclidean‖ ^ 2 = 1 := by rw [RSMAPrecoder.norm_toEuclidean_sq, hP0]
    nlinarith [norm_nonneg P0.toEuclidean]
  have hhom : ∀ (c : ℝ) (Q : EuclideanSpace ℂ (Fin 2 × Option (Fin 2))),
      ‖c • Q‖ = |c| * ‖Q‖ :=
    fun c Q ↦ by simpa [Real.norm_eq_abs] using norm_smul c Q
  have hstep : ∀ x : EuclideanSpace ℂ (Fin 2 × Option (Fin 2)), ‖x‖ = 1 →
      0 < ‖x + backtrackingStepSize fE 1 norm (1 / 2) (1 / 2) (1 / 2) x x 1 • x‖ := by
    intro x hx
    have ht : 0 ≤ backtrackingStepSize fE 1 norm (1 / 2) (1 / 2) (1 / 2) x x 1 :=
      (backtrackingStepSize_satisfies fE 1 norm (1 / 2) (1 / 2) (1 / 2) x x 1
        (by norm_num) (by norm_num) (by norm_num)).1.nonneg
    set t := backtrackingStepSize fE 1 norm (1 / 2) (1 / 2) (1 / 2) x x 1
    have hcomb : x + t • x = (1 + t) • x := by rw [add_smul, one_smul]
    rw [hcomb, hhom, abs_of_pos (by linarith), hx, mul_one]; linarith
  have hnorm : ∀ v : ℕ,
      ‖psgaSeq fE 1 norm (1 / 2) (1 / 2) (1 / 2) 1 (fun x ↦ x) P0.toEuclidean v‖ = 1 := by
    intro v; induction v with
    | zero => exact hP0_norm
    | succ v ih =>
      rw [psgaSeq_succ, psgaUpdate_def]
      simpa only [Real.sqrt_one] using normF_frobProject 1 hhom (hstep _ ih)
  exact fun v ↦ (hstep _ (hnorm v)).ne'

/-- Unconditional non-degenerate joint-hypothesis witness for `rsma_psga_wsr_sicFreeApprox_tendsto`
on a two-antenna, two-user BPSK RSMA system (`nT = 2`, `K = 2`, `PT = 1`, `σ = 1`). -/
theorem rsma_psga_wsr_sicFreeApprox_nonvacuity_witness :
    ∃ (u : Fin 2 → ℝ) (i : Fin 2) (h : Fin 2 → Fin 2 → ℂ) (Xc : Finset ℂ)
      (Xp : Fin 2 → Finset ℂ) (σ PT αArmijo β tMin ε : ℝ) (m : ℕ)
      (subgrad : EuclideanSpace ℂ (Fin 2 × Option (Fin 2)) →
        EuclideanSpace ℂ (Fin 2 × Option (Fin 2)))
      (P0 : RSMAPrecoder 2 2),
      (∀ k, 0 ≤ u k) ∧ (∀ k, u k ≤ u i) ∧
        Xc.Nonempty ∧ Xc.card = 2 ∧
        (∀ a, (Xp a).Nonempty) ∧ (∀ a, (Xp a).card = 2) ∧
        0 < σ ∧ (∀ k, h k ≠ 0) ∧
        0 < PT ∧ P0.frobNormSq = PT ∧ P0.pc ≠ 0 ∧ (∀ k, P0.p k ≠ 0) ∧
        0 < αArmijo ∧ 0 < β ∧ β < 1 ∧ 0 < tMin ∧ β ^ m ≤ tMin ∧ 0 < ε ∧
        subgrad P0.toEuclidean ≠ 0 ∧
        (∀ v : ℕ,
          let f : RSMAPrecoder 2 2 → ℝ :=
            fun P ↦ reducedWSRObj u i (commonRateApprox P h Xc Xp σ)
              (privateRateSICFreeApprox P h Xc Xp σ)
          let fE : EuclideanSpace ℂ (Fin 2 × Option (Fin 2)) → ℝ :=
            fun x ↦ f (RSMAPrecoder.ofEuclidean x)
          let Pv := psgaSeq fE PT norm αArmijo β tMin m subgrad P0.toEuclidean v
          let ΔP := subgrad Pv
          let t := backtrackingStepSize fE PT norm αArmijo β tMin Pv ΔP m
          norm (Pv + t • ΔP) ≠ 0) ∧
        (let f : RSMAPrecoder 2 2 → ℝ :=
          fun P ↦ reducedWSRObj u i (commonRateApprox P h Xc Xp σ)
            (privateRateSICFreeApprox P h Xc Xp σ)
        let fE : EuclideanSpace ℂ (Fin 2 × Option (Fin 2)) → ℝ :=
          fun x ↦ f (RSMAPrecoder.ofEuclidean x)
        let B : ℝ := u i * log2 (Xc.card : ℝ) + ∑ k : Fin 2, u k * log2 ((Xp k).card : ℝ)
        let seq : ℕ → RSMAPrecoder 2 2 := fun v ↦
          RSMAPrecoder.ofEuclidean (psgaSeq fE PT norm αArmijo β tMin m subgrad P0.toEuclidean v)
        Monotone (fun v ↦ f (seq v)) ∧
          (∃ L : ℝ, L ≤ B ∧ (∀ v : ℕ, f (seq v) ≤ L) ∧
            Filter.Tendsto (fun v ↦ f (seq v)) Filter.atTop (nhds L)) ∧
          (∃ V : ℕ, ∀ v ≥ V, |f (seq (v + 1)) - f (seq v)| < ε)) := by
  let u : Fin 2 → ℝ := ![2, 1]
  let h : Fin 2 → Fin 2 → ℂ := ![![1, 0], ![0, 1]]
  let Xc : Finset ℂ := {-1, 1}
  let Xp : Fin 2 → Finset ℂ := fun _ ↦ {-1, 1}
  let subgrad : EuclideanSpace ℂ (Fin 2 × Option (Fin 2)) →
      EuclideanSpace ℂ (Fin 2 × Option (Fin 2)) := fun x ↦ x
  let P0 : RSMAPrecoder 2 2 :=
    ⟨![(1 / 2 : ℂ), (1 / 2 : ℂ)], ![![(1 / 2 : ℂ), 0], ![0, (1 / 2 : ℂ)]]⟩
  rcases witness2x2_facts with ⟨hXc, hXc_card, hh_ne, hP0, hP0_pc, hP0_p, hP0_eucl⟩
  have hu : ∀ k : Fin 2, 0 ≤ u k := Fin.forall_fin_two.mpr ⟨by norm_num [u], by norm_num [u]⟩
  have humax : ∀ k : Fin 2, u k ≤ u 0 :=
    Fin.forall_fin_two.mpr ⟨by norm_num [u], by norm_num [u]⟩
  have hnondeg := psgaSeq_id_subgrad_nondeg
    (fun P ↦ reducedWSRObj u 0 (commonRateApprox P h Xc Xp 1)
      (privateRateSICFreeApprox P h Xc Xp 1)) P0 hP0
  have hconc := rsma_psga_wsr_sicFreeApprox_tendsto hu 0 h hXc (fun _ ↦ hXc) 1
    (PT := 1) (αArmijo := 1 / 2) (β := 1 / 2) (tMin := 1 / 2) (ε := 1 / 10) (m := 1) subgrad P0
    (by norm_num) hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hnondeg
  exact ⟨u, 0, h, Xc, Xp, 1, 1, 1 / 2, 1 / 2, 1 / 2, 1 / 10, 1, subgrad, P0,
    hu, humax, hXc, hXc_card, fun _ ↦ hXc, fun _ ↦ hXc_card, by norm_num, hh_ne, by norm_num, hP0,
    hP0_pc, hP0_p, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hP0_eucl, hnondeg, hconc⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `rsma_psga_wsr_sicApprox_tendsto`
on a two-antenna, two-user BPSK RSMA system (`nT = 2`, `K = 2`, `PT = 1`, `σ = 1`). -/
theorem rsma_psga_wsr_sicApprox_nonvacuity_witness :
    ∃ (u : Fin 2 → ℝ) (i : Fin 2) (h : Fin 2 → Fin 2 → ℂ) (Xc : Finset ℂ)
      (Xp : Fin 2 → Finset ℂ) (σ PT αArmijo β tMin ε : ℝ) (m : ℕ)
      (subgrad : EuclideanSpace ℂ (Fin 2 × Option (Fin 2)) →
        EuclideanSpace ℂ (Fin 2 × Option (Fin 2)))
      (P0 : RSMAPrecoder 2 2),
      (∀ k, 0 ≤ u k) ∧ (∀ k, u k ≤ u i) ∧
        Xc.Nonempty ∧ Xc.card = 2 ∧
        (∀ a, (Xp a).Nonempty) ∧ (∀ a, (Xp a).card = 2) ∧
        0 < σ ∧ (∀ k, h k ≠ 0) ∧
        0 < PT ∧ P0.frobNormSq = PT ∧ P0.pc ≠ 0 ∧ (∀ k, P0.p k ≠ 0) ∧
        0 < αArmijo ∧ 0 < β ∧ β < 1 ∧ 0 < tMin ∧ β ^ m ≤ tMin ∧ 0 < ε ∧
        subgrad P0.toEuclidean ≠ 0 ∧
        (∀ v : ℕ,
          let f : RSMAPrecoder 2 2 → ℝ :=
            fun P ↦ reducedWSRObj u i (commonRateApprox P h Xc Xp σ)
              (privateRateSICApprox P h Xp σ)
          let fE : EuclideanSpace ℂ (Fin 2 × Option (Fin 2)) → ℝ :=
            fun x ↦ f (RSMAPrecoder.ofEuclidean x)
          let Pv := psgaSeq fE PT norm αArmijo β tMin m subgrad P0.toEuclidean v
          let ΔP := subgrad Pv
          let t := backtrackingStepSize fE PT norm αArmijo β tMin Pv ΔP m
          norm (Pv + t • ΔP) ≠ 0) ∧
        (let f : RSMAPrecoder 2 2 → ℝ :=
          fun P ↦ reducedWSRObj u i (commonRateApprox P h Xc Xp σ)
            (privateRateSICApprox P h Xp σ)
        let fE : EuclideanSpace ℂ (Fin 2 × Option (Fin 2)) → ℝ :=
          fun x ↦ f (RSMAPrecoder.ofEuclidean x)
        let B : ℝ := u i * log2 (Xc.card : ℝ) + ∑ k : Fin 2, u k * log2 ((Xp k).card : ℝ)
        let seq : ℕ → RSMAPrecoder 2 2 := fun v ↦
          RSMAPrecoder.ofEuclidean (psgaSeq fE PT norm αArmijo β tMin m subgrad P0.toEuclidean v)
        Monotone (fun v ↦ f (seq v)) ∧
          (∃ L : ℝ, L ≤ B ∧ (∀ v : ℕ, f (seq v) ≤ L) ∧
            Filter.Tendsto (fun v ↦ f (seq v)) Filter.atTop (nhds L)) ∧
          (∃ V : ℕ, ∀ v ≥ V, |f (seq (v + 1)) - f (seq v)| < ε)) := by
  let u : Fin 2 → ℝ := ![2, 1]
  let h : Fin 2 → Fin 2 → ℂ := ![![1, 0], ![0, 1]]
  let Xc : Finset ℂ := {-1, 1}
  let Xp : Fin 2 → Finset ℂ := fun _ ↦ {-1, 1}
  let subgrad : EuclideanSpace ℂ (Fin 2 × Option (Fin 2)) →
      EuclideanSpace ℂ (Fin 2 × Option (Fin 2)) := fun x ↦ x
  let P0 : RSMAPrecoder 2 2 :=
    ⟨![(1 / 2 : ℂ), (1 / 2 : ℂ)], ![![(1 / 2 : ℂ), 0], ![0, (1 / 2 : ℂ)]]⟩
  rcases witness2x2_facts with ⟨hXc, hXc_card, hh_ne, hP0, hP0_pc, hP0_p, hP0_eucl⟩
  have hu : ∀ k : Fin 2, 0 ≤ u k := Fin.forall_fin_two.mpr ⟨by norm_num [u], by norm_num [u]⟩
  have humax : ∀ k : Fin 2, u k ≤ u 0 :=
    Fin.forall_fin_two.mpr ⟨by norm_num [u], by norm_num [u]⟩
  have hnondeg := psgaSeq_id_subgrad_nondeg
    (fun P ↦ reducedWSRObj u 0 (commonRateApprox P h Xc Xp 1) (privateRateSICApprox P h Xp 1))
    P0 hP0
  have hconc := rsma_psga_wsr_sicApprox_tendsto hu 0 h hXc (fun _ ↦ hXc) 1
    (PT := 1) (αArmijo := 1 / 2) (β := 1 / 2) (tMin := 1 / 2) (ε := 1 / 10) (m := 1) subgrad P0
    (by norm_num) hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hnondeg
  exact ⟨u, 0, h, Xc, Xp, 1, 1, 1 / 2, 1 / 2, 1 / 2, 1 / 10, 1, subgrad, P0,
    hu, humax, hXc, hXc_card, fun _ ↦ hXc, fun _ ↦ hXc_card, by norm_num, hh_ne, by norm_num, hP0,
    hP0_pc, hP0_p, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hP0_eucl, hnondeg, hconc⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `rsma_mmf_lse_altOpt_sicFree_tendsto`
on a two-antenna, two-user BPSK RSMA system (`nT = 2`, `K = 2`, `PT = 1`, `γ = -1`, `σ = 1`). -/
theorem rsma_mmf_lse_altOpt_sicFree_nonvacuity_witness :
    ∃ (γ : ℝ) (h : Fin 2 → Fin 2 → ℂ) (Xc : Finset ℂ) (Xp : Fin 2 → Finset ℂ)
      (σ PT αArmijo β tMin ε : ℝ) (m : ℕ)
      (subgrad : RSMAPrecoder 2 2 → (Fin 2 → ℝ) → EuclideanSpace ℂ (Fin 2 × Option (Fin 2)))
      (P0 : RSMAPrecoder 2 2) (c0 : Fin 2 → ℝ)
      (hXc : Xc.Nonempty) (hXp : ∀ a, (Xp a).Nonempty) (hσ : 0 < σ),
      γ < 0 ∧ Xc.card = 2 ∧ (∀ a, (Xp a).card = 2) ∧ (∀ k, h k ≠ 0) ∧
        0 < PT ∧ P0.frobNormSq = PT ∧ P0.pc ≠ 0 ∧ (∀ k, P0.p k ≠ 0) ∧
        IsFeasibleCommonAlloc (commonRate P0 h Xc Xp σ) c0 ∧
        0 < αArmijo ∧ 0 < β ∧ β < 1 ∧ 0 < tMin ∧ β ^ m ≤ tMin ∧ 0 < ε ∧
        subgrad P0 c0 ≠ 0 ∧
        (∀ v : ℕ,
          let Rc : RSMAPrecoder 2 2 → ℝ := fun Q ↦ commonRate Q h Xc Xp σ
          let Rp : RSMAPrecoder 2 2 → Fin 2 → ℝ := fun Q ↦ privateRateSICFree Q h Xc Xp σ
          let hRc : ∀ Q, 0 ≤ Rc Q := fun Q ↦ commonRate_nonneg Q h hXc hXp hσ
          let Pv := (mmfAltOptSeq γ PT αArmijo β tMin m Rc Rp hRc subgrad P0 c0 v).1
          let cMid := commonRateAllocGeneral (Rc Pv) (Rp Pv) (hRc Pv)
          let α := commonRateShare cMid (Rc Pv)
          let gE : EuclideanSpace ℂ (Fin 2 × Option (Fin 2)) → ℝ :=
            fun x ↦ lseMinApprox γ
              (fun k ↦ α k * Rc (RSMAPrecoder.ofEuclidean x) + Rp (RSMAPrecoder.ofEuclidean x) k)
          let ΔP := subgrad Pv α
          let t := backtrackingStepSize gE PT (fun x ↦ ‖x‖) αArmijo β tMin Pv.toEuclidean ΔP m
          0 < ‖Pv.toEuclidean + t • ΔP‖) ∧
        (let Rc : RSMAPrecoder 2 2 → ℝ := fun Q ↦ commonRate Q h Xc Xp σ
        let Rp : RSMAPrecoder 2 2 → Fin 2 → ℝ := fun Q ↦ privateRateSICFree Q h Xc Xp σ
        let hRc : ∀ Q, 0 ≤ Rc Q := fun Q ↦ commonRate_nonneg Q h hXc hXp hσ
        let seq := mmfAltOptSeq γ PT αArmijo β tMin m Rc Rp hRc subgrad P0 c0
        let obj : ℕ → ℝ := fun v ↦ lseMinApprox γ (fun k ↦ (seq v).2 k + Rp (seq v).1 k)
        let B : ℝ := log2 (Xc.card : ℝ) + log2 ((Xp 0).card : ℝ)
        (∀ v : ℕ, (seq v).1.frobNormSq = PT) ∧
          (∀ v : ℕ, IsFeasibleCommonAlloc (Rc (seq v).1) (seq v).2) ∧
          Monotone obj ∧
          (∃ L : ℝ, L ≤ B ∧ (∀ v : ℕ, obj v ≤ L) ∧
            Filter.Tendsto obj Filter.atTop (nhds L)) ∧
          (∃ V : ℕ, ∀ v ≥ V, |obj (v + 1) - obj v| < ε)) := by
  let h : Fin 2 → Fin 2 → ℂ := ![![1, 0], ![0, 1]]
  let Xc : Finset ℂ := {-1, 1}
  let Xp : Fin 2 → Finset ℂ := fun _ ↦ {-1, 1}
  let subgrad : RSMAPrecoder 2 2 → (Fin 2 → ℝ) →
      EuclideanSpace ℂ (Fin 2 × Option (Fin 2)) := fun P _ ↦ P.toEuclidean
  let P0 : RSMAPrecoder 2 2 :=
    ⟨![(1 / 2 : ℂ), (1 / 2 : ℂ)], ![![(1 / 2 : ℂ), 0], ![0, (1 / 2 : ℂ)]]⟩
  let c0 : Fin 2 → ℝ := singleUserCommonAlloc (commonRate P0 h Xc Xp 1) 0
  rcases witness2x2_facts with ⟨hXc, hXc_card, hh_ne, hP0, hP0_pc, hP0_p, hP0_eucl⟩
  have hXp : ∀ a : Fin 2, (Xp a).Nonempty := fun _ ↦ hXc
  have hσ : (0 : ℝ) < 1 := zero_lt_one
  have hc0 : IsFeasibleCommonAlloc (commonRate P0 h Xc Xp 1) c0 :=
    isFeasibleCommonAlloc_singleUserCommonAlloc (commonRate_nonneg P0 h hXc hXp hσ) 0
  let Rc : RSMAPrecoder 2 2 → ℝ := fun Q ↦ commonRate Q h Xc Xp 1
  let Rp : RSMAPrecoder 2 2 → Fin 2 → ℝ := fun Q ↦ privateRateSICFree Q h Xc Xp 1
  let hRc : ∀ Q, 0 ≤ Rc Q := fun Q ↦ commonRate_nonneg Q h hXc hXp hσ
  have hhom : ∀ (a : ℝ) (Q : EuclideanSpace ℂ (Fin 2 × Option (Fin 2))),
      ‖a • Q‖ = |a| * ‖Q‖ :=
    fun a Q ↦ by simpa [Real.norm_eq_abs] using norm_smul a Q
  have hstep_pos : ∀ (P : RSMAPrecoder 2 2), P.frobNormSq = 1 →
      let cMid := commonRateAllocGeneral (Rc P) (Rp P) (hRc P)
      let α := commonRateShare cMid (Rc P)
      let gE : EuclideanSpace ℂ (Fin 2 × Option (Fin 2)) → ℝ :=
        fun x ↦ lseMinApprox (-1)
          (fun k ↦ α k * Rc (RSMAPrecoder.ofEuclidean x) + Rp (RSMAPrecoder.ofEuclidean x) k)
      let t := backtrackingStepSize gE 1 (fun x ↦ ‖x‖) (1 / 2) (1 / 2) (1 / 2)
        P.toEuclidean P.toEuclidean 1
      0 < ‖P.toEuclidean + t • P.toEuclidean‖ ∧
        (mmfAltOptStep (-1) 1 (1 / 2) (1 / 2) (1 / 2) 1 Rc Rp hRc subgrad P).1.frobNormSq = 1 := by
    intro P hPsq; dsimp only
    set cMid := commonRateAllocGeneral (Rc P) (Rp P) (hRc P)
    set α := commonRateShare cMid (Rc P)
    let gE : EuclideanSpace ℂ (Fin 2 × Option (Fin 2)) → ℝ :=
      fun x ↦ lseMinApprox (-1)
        (fun k ↦ α k * Rc (RSMAPrecoder.ofEuclidean x) + Rp (RSMAPrecoder.ofEuclidean x) k)
    have ht : 0 ≤ backtrackingStepSize gE 1 (fun x ↦ ‖x‖) (1 / 2) (1 / 2) (1 / 2)
        P.toEuclidean P.toEuclidean 1 :=
      (backtrackingStepSize_satisfies gE 1 (fun x ↦ ‖x‖) (1 / 2) (1 / 2) (1 / 2)
        P.toEuclidean P.toEuclidean 1 (by norm_num) (by norm_num) (by norm_num)).1.nonneg
    set t := backtrackingStepSize gE 1 (fun x ↦ ‖x‖) (1 / 2) (1 / 2) (1 / 2)
      P.toEuclidean P.toEuclidean 1
    have hPnorm : ‖P.toEuclidean‖ = 1 := by
      have hsq : ‖P.toEuclidean‖ ^ 2 = 1 := by rw [RSMAPrecoder.norm_toEuclidean_sq, hPsq]
      nlinarith [norm_nonneg P.toEuclidean]
    have hposP : 0 < ‖P.toEuclidean + t • P.toEuclidean‖ := by
      have hcomb : P.toEuclidean + t • P.toEuclidean = (1 + t) • P.toEuclidean := by
        rw [add_smul, one_smul]
      rw [hcomb, hhom, abs_of_pos (by linarith), hPnorm, mul_one]; linarith
    refine ⟨hposP, ?_⟩
    rw [mmfAltOptStep_def]; dsimp only [subgrad]
    rw [RSMAPrecoder.frobNormSq_ofEuclidean, psgaUpdate_def]
    exact normF_frobProject_sq hhom zero_le_one hposP.ne'
  have hfrob : ∀ v : ℕ,
      (mmfAltOptSeq (-1) 1 (1 / 2) (1 / 2) (1 / 2) 1 Rc Rp hRc subgrad P0 c0 v).1.frobNormSq =
        1 := fun v ↦ by
    induction v with
    | zero => rw [mmfAltOptSeq_zero]; exact hP0
    | succ v ih => rw [mmfAltOptSeq_succ]; exact (hstep_pos _ ih).2
  have hpos : ∀ v : ℕ,
      let Pv := (mmfAltOptSeq (-1) 1 (1 / 2) (1 / 2) (1 / 2) 1 Rc Rp hRc subgrad P0 c0 v).1
      let cMid := commonRateAllocGeneral (Rc Pv) (Rp Pv) (hRc Pv)
      let α := commonRateShare cMid (Rc Pv)
      let gE : EuclideanSpace ℂ (Fin 2 × Option (Fin 2)) → ℝ :=
        fun x ↦ lseMinApprox (-1)
          (fun k ↦ α k * Rc (RSMAPrecoder.ofEuclidean x) + Rp (RSMAPrecoder.ofEuclidean x) k)
      let ΔP := subgrad Pv α
      let t := backtrackingStepSize gE 1 (fun x ↦ ‖x‖) (1 / 2) (1 / 2) (1 / 2) Pv.toEuclidean ΔP 1
      0 < ‖Pv.toEuclidean + t • ΔP‖ := fun v ↦ (hstep_pos _ (hfrob v)).1
  have hconc := rsma_mmf_lse_altOpt_sicFree_tendsto (γ := -1) (by norm_num) h hXc hXp hσ
    (PT := 1) (αArmijo := 1 / 2) (β := 1 / 2) (tMin := 1 / 2) (ε := 1 / 10) (m := 1)
    subgrad P0 c0 (by norm_num) hP0 hc0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hpos
  exact ⟨-1, h, Xc, Xp, 1, 1, 1 / 2, 1 / 2, 1 / 2, 1 / 10, 1, subgrad, P0, c0, hXc, hXp, hσ,
    by norm_num, hXc_card, fun _ ↦ hXc_card, hh_ne, by norm_num, hP0, hP0_pc, hP0_p, hc0,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hP0_eucl,
    hpos, hconc⟩

end WSRAndMMFSynthesis

/-! ### End-to-End Proposition 3 (LSP) Invariance on Actual RSMA Achievable Rates -/

section LSPRateInvariance

variable {nT K : ℕ}

/-- Projecting an RSMA precoder orthogonally onto `channelSubspace h` leaves every user's exact
common-stream achievable rate identically unchanged. -/
theorem commonRateUser_projectChannelSubspace (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    (Xc : Finset ℂ) (Xp : Fin K → Finset ℂ) (σ : ℝ) (k : Fin K) :
    commonRateUser (P.projectChannelSubspace h) h Xc Xp σ k = commonRateUser P h Xc Xp σ k := by
  simp only [commonRateUser_def]
  rw [show jointEffSignal (P.projectChannelSubspace h) h Finset.univ k =
        jointEffSignal P h Finset.univ k from
      funext fun x ↦ jointEffSignal_projectChannelSubspace h P Finset.univ k x,
    show privateEffSignal (P.projectChannelSubspace h) h Finset.univ k =
        privateEffSignal P h Finset.univ k from
      funext fun s ↦ privateEffSignal_projectChannelSubspace h P Finset.univ k s]

/-- Projecting an RSMA precoder orthogonally onto `channelSubspace h` leaves the exact common
stream rate `commonRate` unchanged. -/
theorem commonRate_projectChannelSubspace [NeZero K] (P : RSMAPrecoder nT K)
    (h : Fin K → Fin nT → ℂ) (Xc : Finset ℂ) (Xp : Fin K → Finset ℂ) (σ : ℝ) :
    commonRate (P.projectChannelSubspace h) h Xc Xp σ = commonRate P h Xc Xp σ := by
  simp only [commonRate_def]
  congr 1; ext k; exact commonRateUser_projectChannelSubspace P h Xc Xp σ k

/-- Projecting an RSMA precoder orthogonally onto `channelSubspace h` leaves every user's exact SIC
private rate unchanged. -/
theorem privateRateSIC_projectChannelSubspace (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    (Xp : Fin K → Finset ℂ) (σ : ℝ) (k : Fin K) :
    privateRateSIC (P.projectChannelSubspace h) h Xp σ k = privateRateSIC P h Xp σ k := by
  simp only [privateRateSIC_def]
  rw [show privateEffSignal (P.projectChannelSubspace h) h Finset.univ k =
        privateEffSignal P h Finset.univ k from
      funext fun s ↦ privateEffSignal_projectChannelSubspace h P Finset.univ k s,
    show privateEffSignal (P.projectChannelSubspace h) h (Finset.univ.erase k) k =
        privateEffSignal P h (Finset.univ.erase k) k from
      funext fun s ↦ privateEffSignal_projectChannelSubspace h P (Finset.univ.erase k) k s]

/-- Projecting an RSMA precoder orthogonally onto `channelSubspace h` leaves every user's exact
SIC-free private rate unchanged. -/
theorem privateRateSICFree_projectChannelSubspace (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    (Xc : Finset ℂ) (Xp : Fin K → Finset ℂ) (σ : ℝ) (k : Fin K) :
    privateRateSICFree (P.projectChannelSubspace h) h Xc Xp σ k =
      privateRateSICFree P h Xc Xp σ k := by
  simp only [privateRateSICFree_def]
  rw [show jointEffSignal (P.projectChannelSubspace h) h Finset.univ k =
        jointEffSignal P h Finset.univ k from
      funext fun x ↦ jointEffSignal_projectChannelSubspace h P Finset.univ k x,
    show jointEffSignal (P.projectChannelSubspace h) h (Finset.univ.erase k) k =
        jointEffSignal P h (Finset.univ.erase k) k from
      funext fun x ↦ jointEffSignal_projectChannelSubspace h P (Finset.univ.erase k) k x]

/-- Projecting an RSMA precoder orthogonally onto `channelSubspace h` leaves every user's
approximate common rate unchanged. -/
theorem commonRateUserApprox_projectChannelSubspace (P : RSMAPrecoder nT K)
    (h : Fin K → Fin nT → ℂ) (Xc : Finset ℂ) (Xp : Fin K → Finset ℂ) (σ : ℝ) (k : Fin K) :
    commonRateUserApprox (P.projectChannelSubspace h) h Xc Xp σ k =
      commonRateUserApprox P h Xc Xp σ k := by
  simp only [commonRateUserApprox_def]
  rw [show jointEffSignal (P.projectChannelSubspace h) h Finset.univ k =
        jointEffSignal P h Finset.univ k from
      funext fun x ↦ jointEffSignal_projectChannelSubspace h P Finset.univ k x,
    show privateEffSignal (P.projectChannelSubspace h) h Finset.univ k =
        privateEffSignal P h Finset.univ k from
      funext fun s ↦ privateEffSignal_projectChannelSubspace h P Finset.univ k s]

/-- Projecting an RSMA precoder orthogonally onto `channelSubspace h` leaves the approximate common
rate unchanged. -/
theorem commonRateApprox_projectChannelSubspace [NeZero K] (P : RSMAPrecoder nT K)
    (h : Fin K → Fin nT → ℂ) (Xc : Finset ℂ) (Xp : Fin K → Finset ℂ) (σ : ℝ) :
    commonRateApprox (P.projectChannelSubspace h) h Xc Xp σ = commonRateApprox P h Xc Xp σ := by
  simp only [commonRateApprox_def]
  congr 1; ext k; exact commonRateUserApprox_projectChannelSubspace P h Xc Xp σ k

/-- Projecting an RSMA precoder orthogonally onto `channelSubspace h` leaves every user's
approximate SIC private rate unchanged. -/
theorem privateRateSICApprox_projectChannelSubspace (P : RSMAPrecoder nT K)
    (h : Fin K → Fin nT → ℂ) (Xp : Fin K → Finset ℂ) (σ : ℝ) (k : Fin K) :
    privateRateSICApprox (P.projectChannelSubspace h) h Xp σ k =
      privateRateSICApprox P h Xp σ k := by
  simp only [privateRateSICApprox_def]
  rw [show privateEffSignal (P.projectChannelSubspace h) h Finset.univ k =
        privateEffSignal P h Finset.univ k from
      funext fun s ↦ privateEffSignal_projectChannelSubspace h P Finset.univ k s,
    show privateEffSignal (P.projectChannelSubspace h) h (Finset.univ.erase k) k =
        privateEffSignal P h (Finset.univ.erase k) k from
      funext fun s ↦ privateEffSignal_projectChannelSubspace h P (Finset.univ.erase k) k s]

/-- Projecting an RSMA precoder orthogonally onto `channelSubspace h` leaves every user's
approximate SIC-free private rate unchanged. -/
theorem privateRateSICFreeApprox_projectChannelSubspace (P : RSMAPrecoder nT K)
    (h : Fin K → Fin nT → ℂ) (Xc : Finset ℂ) (Xp : Fin K → Finset ℂ) (σ : ℝ) (k : Fin K) :
    privateRateSICFreeApprox (P.projectChannelSubspace h) h Xc Xp σ k =
      privateRateSICFreeApprox P h Xc Xp σ k := by
  simp only [privateRateSICFreeApprox_def]
  rw [show jointEffSignal (P.projectChannelSubspace h) h Finset.univ k =
        jointEffSignal P h Finset.univ k from
      funext fun x ↦ jointEffSignal_projectChannelSubspace h P Finset.univ k x,
    show jointEffSignal (P.projectChannelSubspace h) h (Finset.univ.erase k) k =
        jointEffSignal P h (Finset.univ.erase k) k from
      funext fun x ↦ jointEffSignal_projectChannelSubspace h P (Finset.univ.erase k) k x]

/-- Full Proposition 3 (LSP) invariance and strict power-reduction theorem: whenever any column of
`P` lies outside `channelSubspace h`, its orthogonal projection `P.projectChannelSubspace h` lies
entirely in `channelSubspace h`, achieves identically the same WSR and MMF objectives (for both
SIC and SIC-free receivers), and uses strictly less Frobenius transmit power. -/
theorem lsp_rates_invariant_and_power_strictly_decreased [NeZero K]
    (h : Fin K → Fin nT → ℂ) (Xc : Finset ℂ) (Xp : Fin K → Finset ℂ) (σ : ℝ)
    (u c : Fin K → ℝ) {P : RSMAPrecoder nT K}
    (hnot : P.pc ∉ channelSubspace h ∨ ∃ k : Fin K, P.p k ∉ channelSubspace h) :
    let Ppar := P.projectChannelSubspace h
    Ppar.pc ∈ channelSubspace h ∧ (∀ k : Fin K, Ppar.p k ∈ channelSubspace h) ∧
      Ppar.frobNormSq < P.frobNormSq ∧
      commonRate Ppar h Xc Xp σ = commonRate P h Xc Xp σ ∧
      wsrObj u (privateRateSICFree Ppar h Xc Xp σ) c =
        wsrObj u (privateRateSICFree P h Xc Xp σ) c ∧
      mmfObj (privateRateSICFree Ppar h Xc Xp σ) c =
        mmfObj (privateRateSICFree P h Xc Xp σ) c := by
  dsimp only
  have hpriv : privateRateSICFree (P.projectChannelSubspace h) h Xc Xp σ =
      privateRateSICFree P h Xc Xp σ :=
    funext fun k ↦ privateRateSICFree_projectChannelSubspace P h Xc Xp σ k
  exact ⟨(P.projectChannelSubspace_mem h).1, (P.projectChannelSubspace_mem h).2,
    frobNormSq_projectChannelSubspace_lt h hnot, commonRate_projectChannelSubspace P h Xc Xp σ,
    by rw [hpriv], by rw [hpriv]⟩

end LSPRateInvariance

/-! ### Grouped RSMA Intra-Group Rate Reduction (`main.tex:558`) -/

section GroupedRateReduction

variable {nT K G : ℕ}

/-- Effective noiseless private-stream sum signal for a grouped RSMA precoder over user subset
`M`. -/
def groupedPrivateEffSignal (P : GroupedRSMAPrecoder nT K G) (h : Fin K → Fin nT → ℂ)
    (M : Finset (Fin K)) (k : Fin K) (s : Fin K → ℂ) : ℂ :=
  ∑ a ∈ M, misoInner (h k) (P.pPriv a) * s a

theorem groupedPrivateEffSignal_def (P : GroupedRSMAPrecoder nT K G) (h : Fin K → Fin nT → ℂ)
    (M : Finset (Fin K)) (k : Fin K) (s : Fin K → ℂ) :
    groupedPrivateEffSignal P h M k s = ∑ a ∈ M, misoInner (h k) (P.pPriv a) * s a := by rfl

/-- Effective noiseless joint common-and-private signal for a grouped RSMA precoder over user subset
`M`. -/
def groupedJointEffSignal (P : GroupedRSMAPrecoder nT K G) (h : Fin K → Fin nT → ℂ)
    (M : Finset (Fin K)) (k : Fin K) (x : (Fin G → ℂ) × (Fin K → ℂ)) : ℂ :=
  (∑ g : Fin G, misoInner (h k) (P.pGroup g) * x.1 g) + groupedPrivateEffSignal P h M k x.2
theorem groupedJointEffSignal_def (P : GroupedRSMAPrecoder nT K G) (h : Fin K → Fin nT → ℂ)
    (M : Finset (Fin K)) (k : Fin K) (x : (Fin G → ℂ) × (Fin K → ℂ)) :
    groupedJointEffSignal P h M k x =
      (∑ g : Fin G, misoInner (h k) (P.pGroup g) * x.1 g) +
        groupedPrivateEffSignal P h M k x.2 := by rfl

/-- Intra-group effective joint signal at user `k`, retaining only user `k`'s group common stream
and the private streams of subset `M` within group `grp k`. -/
def intraGroupJointEffSignal (P : GroupedRSMAPrecoder nT K G) (grp : Fin K → Fin G)
    (h : Fin K → Fin nT → ℂ) (M : Finset (Fin K)) (k : Fin K) (x : ℂ × (Fin K → ℂ)) : ℂ :=
  misoInner (h k) (P.pGroup (grp k)) * x.1 + groupedPrivateEffSignal P h M k x.2
theorem intraGroupJointEffSignal_def (P : GroupedRSMAPrecoder nT K G) (grp : Fin K → Fin G)
    (h : Fin K → Fin nT → ℂ) (M : Finset (Fin K)) (k : Fin K) (x : ℂ × (Fin K → ℂ)) :
    intraGroupJointEffSignal P grp h M k x =
      misoInner (h k) (P.pGroup (grp k)) * x.1 + groupedPrivateEffSignal P h M k x.2 := by rfl

/-- Full grouped approximate common-stream rate at user `k` over all $G$ group common streams and
all $K$ private streams. -/
noncomputable def groupedCommonRateUserApprox (P : GroupedRSMAPrecoder nT K G)
    (grp : Fin K → Fin G) (h : Fin K → Fin nT → ℂ) (Xg : Fin G → Finset ℂ) (Xp : Fin K → Finset ℂ)
    (σ : ℝ) (k : Fin K) : ℝ :=
  log2 ((Xg (grp k)).card : ℝ) -
    constellationCondEntropyApprox (Fintype.piFinset Xg ×ˢ piConstellation Finset.univ Xp)
      (groupedJointEffSignal P h Finset.univ k) σ +
    constellationCondEntropyApprox
      (Fintype.piFinset (fun g ↦ if g = grp k then {0} else Xg g) ×ˢ
        piConstellation Finset.univ Xp)
      (groupedJointEffSignal P h Finset.univ k) σ
theorem groupedCommonRateUserApprox_def (P : GroupedRSMAPrecoder nT K G) (grp : Fin K → Fin G)
    (h : Fin K → Fin nT → ℂ) (Xg : Fin G → Finset ℂ) (Xp : Fin K → Finset ℂ) (σ : ℝ) (k : Fin K) :
    groupedCommonRateUserApprox P grp h Xg Xp σ k = log2 ((Xg (grp k)).card : ℝ) -
      constellationCondEntropyApprox (Fintype.piFinset Xg ×ˢ piConstellation Finset.univ Xp)
        (groupedJointEffSignal P h Finset.univ k) σ +
      constellationCondEntropyApprox
        (Fintype.piFinset (fun g ↦ if g = grp k then {0} else Xg g) ×ˢ
          piConstellation Finset.univ Xp) (groupedJointEffSignal P h Finset.univ k) σ := by rfl

/-- Intra-group approximate common-stream rate at user `k`, evaluating only the intra-group common
stream `Xg (grp k)` and intra-group private product constellation `memberSet grp (grp k)`. -/
noncomputable def intraGroupCommonRateUserApprox (P : GroupedRSMAPrecoder nT K G)
    (grp : Fin K → Fin G) (h : Fin K → Fin nT → ℂ) (Xg : Fin G → Finset ℂ) (Xp : Fin K → Finset ℂ)
    (σ : ℝ) (k : Fin K) : ℝ :=
  log2 ((Xg (grp k)).card : ℝ) -
    constellationCondEntropyApprox (Xg (grp k) ×ˢ piConstellation (memberSet grp (grp k)) Xp)
      (intraGroupJointEffSignal P grp h (memberSet grp (grp k)) k) σ +
    constellationCondEntropyApprox (piConstellation (memberSet grp (grp k)) Xp)
      (groupedPrivateEffSignal P h (memberSet grp (grp k)) k) σ
theorem intraGroupCommonRateUserApprox_def (P : GroupedRSMAPrecoder nT K G) (grp : Fin K → Fin G)
    (h : Fin K → Fin nT → ℂ) (Xg : Fin G → Finset ℂ) (Xp : Fin K → Finset ℂ) (σ : ℝ) (k : Fin K) :
    intraGroupCommonRateUserApprox P grp h Xg Xp σ k = log2 ((Xg (grp k)).card : ℝ) -
      constellationCondEntropyApprox (Xg (grp k) ×ˢ piConstellation (memberSet grp (grp k)) Xp)
        (intraGroupJointEffSignal P grp h (memberSet grp (grp k)) k) σ +
      constellationCondEntropyApprox (piConstellation (memberSet grp (grp k)) Xp)
        (groupedPrivateEffSignal P h (memberSet grp (grp k)) k) σ := by rfl

/-- Full grouped approximate SIC private rate at user `k`. -/
noncomputable def groupedPrivateRateSICApprox (P : GroupedRSMAPrecoder nT K G)
    (h : Fin K → Fin nT → ℂ) (Xp : Fin K → Finset ℂ) (σ : ℝ) (k : Fin K) : ℝ :=
  log2 ((Xp k).card : ℝ) -
    constellationCondEntropyApprox (piConstellation Finset.univ Xp)
      (groupedPrivateEffSignal P h Finset.univ k) σ +
    constellationCondEntropyApprox (piConstellation (Finset.univ.erase k) Xp)
      (groupedPrivateEffSignal P h (Finset.univ.erase k) k) σ
theorem groupedPrivateRateSICApprox_def (P : GroupedRSMAPrecoder nT K G) (h : Fin K → Fin nT → ℂ)
    (Xp : Fin K → Finset ℂ) (σ : ℝ) (k : Fin K) :
    groupedPrivateRateSICApprox P h Xp σ k = log2 ((Xp k).card : ℝ) -
      constellationCondEntropyApprox (piConstellation Finset.univ Xp)
        (groupedPrivateEffSignal P h Finset.univ k) σ +
      constellationCondEntropyApprox (piConstellation (Finset.univ.erase k) Xp)
        (groupedPrivateEffSignal P h (Finset.univ.erase k) k) σ := by rfl

/-- Intra-group approximate SIC private rate at user `k`, retaining only `memberSet grp (grp k)`. -/
noncomputable def intraGroupPrivateRateSICApprox (P : GroupedRSMAPrecoder nT K G)
    (grp : Fin K → Fin G) (h : Fin K → Fin nT → ℂ) (Xp : Fin K → Finset ℂ) (σ : ℝ)
    (k : Fin K) : ℝ :=
  log2 ((Xp k).card : ℝ) -
    constellationCondEntropyApprox (piConstellation (memberSet grp (grp k)) Xp)
      (groupedPrivateEffSignal P h (memberSet grp (grp k)) k) σ +
    constellationCondEntropyApprox (piConstellation ((memberSet grp (grp k)).erase k) Xp)
      (groupedPrivateEffSignal P h ((memberSet grp (grp k)).erase k) k) σ
theorem intraGroupPrivateRateSICApprox_def (P : GroupedRSMAPrecoder nT K G) (grp : Fin K → Fin G)
    (h : Fin K → Fin nT → ℂ) (Xp : Fin K → Finset ℂ) (σ : ℝ) (k : Fin K) :
    intraGroupPrivateRateSICApprox P grp h Xp σ k = log2 ((Xp k).card : ℝ) -
      constellationCondEntropyApprox (piConstellation (memberSet grp (grp k)) Xp)
        (groupedPrivateEffSignal P h (memberSet grp (grp k)) k) σ +
      constellationCondEntropyApprox (piConstellation ((memberSet grp (grp k)).erase k) Xp)
        (groupedPrivateEffSignal P h ((memberSet grp (grp k)).erase k) k) σ := by rfl

/-- Full grouped approximate SIC-free private rate at user `k` over all $G$ group common streams
and all $K$ private streams. -/
noncomputable def groupedPrivateRateSICFreeApprox (P : GroupedRSMAPrecoder nT K G)
    (h : Fin K → Fin nT → ℂ) (Xg : Fin G → Finset ℂ) (Xp : Fin K → Finset ℂ) (σ : ℝ)
    (k : Fin K) : ℝ :=
  log2 ((Xp k).card : ℝ) -
    constellationCondEntropyApprox (Fintype.piFinset Xg ×ˢ piConstellation Finset.univ Xp)
      (groupedJointEffSignal P h Finset.univ k) σ +
    constellationCondEntropyApprox (Fintype.piFinset Xg ×ˢ piConstellation (Finset.univ.erase k) Xp)
      (groupedJointEffSignal P h (Finset.univ.erase k) k) σ
theorem groupedPrivateRateSICFreeApprox_def (P : GroupedRSMAPrecoder nT K G)
    (h : Fin K → Fin nT → ℂ) (Xg : Fin G → Finset ℂ) (Xp : Fin K → Finset ℂ) (σ : ℝ) (k : Fin K) :
    groupedPrivateRateSICFreeApprox P h Xg Xp σ k = log2 ((Xp k).card : ℝ) -
      constellationCondEntropyApprox (Fintype.piFinset Xg ×ˢ piConstellation Finset.univ Xp)
        (groupedJointEffSignal P h Finset.univ k) σ +
      constellationCondEntropyApprox
        (Fintype.piFinset Xg ×ˢ piConstellation (Finset.univ.erase k) Xp)
        (groupedJointEffSignal P h (Finset.univ.erase k) k) σ := by rfl

/-- Intra-group approximate SIC-free private rate at user `k`, evaluating only the intra-group
common stream `Xg (grp k)` and intra-group private product constellation `memberSet grp (grp k)`. -/
noncomputable def intraGroupPrivateRateSICFreeApprox (P : GroupedRSMAPrecoder nT K G)
    (grp : Fin K → Fin G) (h : Fin K → Fin nT → ℂ) (Xg : Fin G → Finset ℂ)
    (Xp : Fin K → Finset ℂ) (σ : ℝ) (k : Fin K) : ℝ :=
  log2 ((Xp k).card : ℝ) -
    constellationCondEntropyApprox (Xg (grp k) ×ˢ piConstellation (memberSet grp (grp k)) Xp)
      (intraGroupJointEffSignal P grp h (memberSet grp (grp k)) k) σ +
    constellationCondEntropyApprox
      (Xg (grp k) ×ˢ piConstellation ((memberSet grp (grp k)).erase k) Xp)
      (intraGroupJointEffSignal P grp h ((memberSet grp (grp k)).erase k) k) σ
theorem intraGroupPrivateRateSICFreeApprox_def (P : GroupedRSMAPrecoder nT K G)
    (grp : Fin K → Fin G) (h : Fin K → Fin nT → ℂ) (Xg : Fin G → Finset ℂ) (Xp : Fin K → Finset ℂ)
    (σ : ℝ) (k : Fin K) :
    intraGroupPrivateRateSICFreeApprox P grp h Xg Xp σ k = log2 ((Xp k).card : ℝ) -
      constellationCondEntropyApprox (Xg (grp k) ×ˢ piConstellation (memberSet grp (grp k)) Xp)
        (intraGroupJointEffSignal P grp h (memberSet grp (grp k)) k) σ +
      constellationCondEntropyApprox
        (Xg (grp k) ×ˢ piConstellation ((memberSet grp (grp k)).erase k) Xp)
        (intraGroupJointEffSignal P grp h ((memberSet grp (grp k)).erase k) k) σ := by rfl

/-- Full grouped exact common-stream rate at user `k` over all $G$ group common streams and all
$K$ private streams. -/
noncomputable def groupedCommonRateUser (P : GroupedRSMAPrecoder nT K G) (grp : Fin K → Fin G)
    (h : Fin K → Fin nT → ℂ) (Xg : Fin G → Finset ℂ) (Xp : Fin K → Finset ℂ) (σ : ℝ)
    (k : Fin K) : ℝ :=
  log2 ((Xg (grp k)).card : ℝ) -
    constellationCondEntropy (Fintype.piFinset Xg ×ˢ piConstellation Finset.univ Xp)
      (groupedJointEffSignal P h Finset.univ k) σ +
    constellationCondEntropy
      (Fintype.piFinset (fun g ↦ if g = grp k then {0} else Xg g) ×ˢ
        piConstellation Finset.univ Xp)
      (groupedJointEffSignal P h Finset.univ k) σ
theorem groupedCommonRateUser_def (P : GroupedRSMAPrecoder nT K G) (grp : Fin K → Fin G)
    (h : Fin K → Fin nT → ℂ) (Xg : Fin G → Finset ℂ) (Xp : Fin K → Finset ℂ) (σ : ℝ) (k : Fin K) :
    groupedCommonRateUser P grp h Xg Xp σ k = log2 ((Xg (grp k)).card : ℝ) -
      constellationCondEntropy (Fintype.piFinset Xg ×ˢ piConstellation Finset.univ Xp)
        (groupedJointEffSignal P h Finset.univ k) σ +
      constellationCondEntropy
        (Fintype.piFinset (fun g ↦ if g = grp k then {0} else Xg g) ×ˢ
          piConstellation Finset.univ Xp) (groupedJointEffSignal P h Finset.univ k) σ := by rfl

/-- Intra-group exact common-stream rate at user `k`, evaluating only the intra-group common stream
`Xg (grp k)` and intra-group private product constellation `memberSet grp (grp k)`. -/
noncomputable def intraGroupCommonRateUser (P : GroupedRSMAPrecoder nT K G) (grp : Fin K → Fin G)
    (h : Fin K → Fin nT → ℂ) (Xg : Fin G → Finset ℂ) (Xp : Fin K → Finset ℂ) (σ : ℝ)
    (k : Fin K) : ℝ :=
  log2 ((Xg (grp k)).card : ℝ) -
    constellationCondEntropy (Xg (grp k) ×ˢ piConstellation (memberSet grp (grp k)) Xp)
      (intraGroupJointEffSignal P grp h (memberSet grp (grp k)) k) σ +
    constellationCondEntropy (piConstellation (memberSet grp (grp k)) Xp)
      (groupedPrivateEffSignal P h (memberSet grp (grp k)) k) σ
theorem intraGroupCommonRateUser_def (P : GroupedRSMAPrecoder nT K G) (grp : Fin K → Fin G)
    (h : Fin K → Fin nT → ℂ) (Xg : Fin G → Finset ℂ) (Xp : Fin K → Finset ℂ) (σ : ℝ) (k : Fin K) :
    intraGroupCommonRateUser P grp h Xg Xp σ k = log2 ((Xg (grp k)).card : ℝ) -
      constellationCondEntropy (Xg (grp k) ×ˢ piConstellation (memberSet grp (grp k)) Xp)
        (intraGroupJointEffSignal P grp h (memberSet grp (grp k)) k) σ +
      constellationCondEntropy (piConstellation (memberSet grp (grp k)) Xp)
        (groupedPrivateEffSignal P h (memberSet grp (grp k)) k) σ := by rfl

/-- Full grouped exact SIC private rate at user `k`. -/
noncomputable def groupedPrivateRateSIC (P : GroupedRSMAPrecoder nT K G) (h : Fin K → Fin nT → ℂ)
    (Xp : Fin K → Finset ℂ) (σ : ℝ) (k : Fin K) : ℝ :=
  log2 ((Xp k).card : ℝ) -
    constellationCondEntropy (piConstellation Finset.univ Xp)
      (groupedPrivateEffSignal P h Finset.univ k) σ +
    constellationCondEntropy (piConstellation (Finset.univ.erase k) Xp)
      (groupedPrivateEffSignal P h (Finset.univ.erase k) k) σ
theorem groupedPrivateRateSIC_def (P : GroupedRSMAPrecoder nT K G) (h : Fin K → Fin nT → ℂ)
    (Xp : Fin K → Finset ℂ) (σ : ℝ) (k : Fin K) :
    groupedPrivateRateSIC P h Xp σ k = log2 ((Xp k).card : ℝ) -
      constellationCondEntropy (piConstellation Finset.univ Xp)
        (groupedPrivateEffSignal P h Finset.univ k) σ +
      constellationCondEntropy (piConstellation (Finset.univ.erase k) Xp)
        (groupedPrivateEffSignal P h (Finset.univ.erase k) k) σ := by rfl

/-- Intra-group exact SIC private rate at user `k`, retaining only `memberSet grp (grp k)`. -/
noncomputable def intraGroupPrivateRateSIC (P : GroupedRSMAPrecoder nT K G) (grp : Fin K → Fin G)
    (h : Fin K → Fin nT → ℂ) (Xp : Fin K → Finset ℂ) (σ : ℝ) (k : Fin K) : ℝ :=
  log2 ((Xp k).card : ℝ) -
    constellationCondEntropy (piConstellation (memberSet grp (grp k)) Xp)
      (groupedPrivateEffSignal P h (memberSet grp (grp k)) k) σ +
    constellationCondEntropy (piConstellation ((memberSet grp (grp k)).erase k) Xp)
      (groupedPrivateEffSignal P h ((memberSet grp (grp k)).erase k) k) σ
theorem intraGroupPrivateRateSIC_def (P : GroupedRSMAPrecoder nT K G) (grp : Fin K → Fin G)
    (h : Fin K → Fin nT → ℂ) (Xp : Fin K → Finset ℂ) (σ : ℝ) (k : Fin K) :
    intraGroupPrivateRateSIC P grp h Xp σ k = log2 ((Xp k).card : ℝ) -
      constellationCondEntropy (piConstellation (memberSet grp (grp k)) Xp)
        (groupedPrivateEffSignal P h (memberSet grp (grp k)) k) σ +
      constellationCondEntropy (piConstellation ((memberSet grp (grp k)).erase k) Xp)
        (groupedPrivateEffSignal P h ((memberSet grp (grp k)).erase k) k) σ := by rfl

/-- Full grouped exact SIC-free private rate at user `k` over all $G$ group common streams and all
$K$ private streams. -/
noncomputable def groupedPrivateRateSICFree (P : GroupedRSMAPrecoder nT K G)
    (h : Fin K → Fin nT → ℂ) (Xg : Fin G → Finset ℂ) (Xp : Fin K → Finset ℂ) (σ : ℝ)
    (k : Fin K) : ℝ :=
  log2 ((Xp k).card : ℝ) -
    constellationCondEntropy (Fintype.piFinset Xg ×ˢ piConstellation Finset.univ Xp)
      (groupedJointEffSignal P h Finset.univ k) σ +
    constellationCondEntropy (Fintype.piFinset Xg ×ˢ piConstellation (Finset.univ.erase k) Xp)
      (groupedJointEffSignal P h (Finset.univ.erase k) k) σ
theorem groupedPrivateRateSICFree_def (P : GroupedRSMAPrecoder nT K G) (h : Fin K → Fin nT → ℂ)
    (Xg : Fin G → Finset ℂ) (Xp : Fin K → Finset ℂ) (σ : ℝ) (k : Fin K) :
    groupedPrivateRateSICFree P h Xg Xp σ k = log2 ((Xp k).card : ℝ) -
      constellationCondEntropy (Fintype.piFinset Xg ×ˢ piConstellation Finset.univ Xp)
        (groupedJointEffSignal P h Finset.univ k) σ +
      constellationCondEntropy (Fintype.piFinset Xg ×ˢ piConstellation (Finset.univ.erase k) Xp)
        (groupedJointEffSignal P h (Finset.univ.erase k) k) σ := by rfl

/-- Intra-group exact SIC-free private rate at user `k`, evaluating only the intra-group common
stream `Xg (grp k)` and intra-group private product constellation `memberSet grp (grp k)`. -/
noncomputable def intraGroupPrivateRateSICFree (P : GroupedRSMAPrecoder nT K G)
    (grp : Fin K → Fin G) (h : Fin K → Fin nT → ℂ) (Xg : Fin G → Finset ℂ)
    (Xp : Fin K → Finset ℂ) (σ : ℝ) (k : Fin K) : ℝ :=
  log2 ((Xp k).card : ℝ) -
    constellationCondEntropy (Xg (grp k) ×ˢ piConstellation (memberSet grp (grp k)) Xp)
      (intraGroupJointEffSignal P grp h (memberSet grp (grp k)) k) σ +
    constellationCondEntropy (Xg (grp k) ×ˢ piConstellation ((memberSet grp (grp k)).erase k) Xp)
      (intraGroupJointEffSignal P grp h ((memberSet grp (grp k)).erase k) k) σ
theorem intraGroupPrivateRateSICFree_def (P : GroupedRSMAPrecoder nT K G) (grp : Fin K → Fin G)
    (h : Fin K → Fin nT → ℂ) (Xg : Fin G → Finset ℂ) (Xp : Fin K → Finset ℂ) (σ : ℝ) (k : Fin K) :
    intraGroupPrivateRateSICFree P grp h Xg Xp σ k = log2 ((Xp k).card : ℝ) -
      constellationCondEntropy (Xg (grp k) ×ˢ piConstellation (memberSet grp (grp k)) Xp)
        (intraGroupJointEffSignal P grp h (memberSet grp (grp k)) k) σ +
      constellationCondEntropy (Xg (grp k) ×ˢ piConstellation ((memberSet grp (grp k)).erase k) Xp)
        (intraGroupJointEffSignal P grp h ((memberSet grp (grp k)).erase k) k) σ := by rfl

private theorem constellationCondEntropyApprox_equiv {α β : Type*} {A : Finset α} {B : Finset β}
    (e : ∀ a ∈ A, β) (he_mem : ∀ a (ha : a ∈ A), e a ha ∈ B)
    (he_inj : ∀ a₁ ha₁ a₂ ha₂, e a₁ ha₁ = e a₂ ha₂ → a₁ = a₂)
    (he_surj : ∀ b ∈ B, ∃ a, ∃ ha : a ∈ A, e a ha = b)
    (effA : α → ℂ) (effB : β → ℂ) (heff : ∀ a (ha : a ∈ A), effB (e a ha) = effA a) (σ : ℝ) :
    constellationCondEntropyApprox A effA σ = constellationCondEntropyApprox B effB σ := by
  rw [constellationCondEntropyApprox_def, constellationCondEntropyApprox_def,
    Finset.card_bij e he_mem he_inj he_surj]
  congr 1; refine Finset.sum_bij e he_mem he_inj he_surj fun a ha ↦ ?_
  congr 1; refine Finset.sum_bij e he_mem he_inj he_surj fun l hl ↦ ?_; rw [heff a ha, heff l hl]

private theorem constellationCondEntropy_equiv {α β : Type*} {A : Finset α} {B : Finset β}
    (e : ∀ a ∈ A, β) (he_mem : ∀ a (ha : a ∈ A), e a ha ∈ B)
    (he_inj : ∀ a₁ ha₁ a₂ ha₂, e a₁ ha₁ = e a₂ ha₂ → a₁ = a₂)
    (he_surj : ∀ b ∈ B, ∃ a, ∃ ha : a ∈ A, e a ha = b)
    (effA : α → ℂ) (effB : β → ℂ) (heff : ∀ a (ha : a ∈ A), effB (e a ha) = effA a) (σ : ℝ) :
    constellationCondEntropy A effA σ = constellationCondEntropy B effB σ := by
  rw [constellationCondEntropy_def, constellationCondEntropy_def,
    Finset.card_bij e he_mem he_inj he_surj]
  congr 2; refine Finset.sum_bij e he_mem he_inj he_surj fun a ha ↦ ?_
  congr 1; ext n; congr 1
  refine Finset.sum_bij e he_mem he_inj he_surj fun l hl ↦ ?_; rw [heff a ha, heff l hl]

private lemma condEntropy_factor_dummy {α β γ : Type*} {S : Finset α} {B : Finset β} {A : Finset γ}
    (hB : B.Nonempty) (hA : A.Nonempty) (e : α → β × γ)
    (he_mem : ∀ x ∈ S, e x ∈ B ×ˢ A)
    (he_inj : ∀ x₁ ∈ S, ∀ x₂ ∈ S, e x₁ = e x₂ → x₁ = x₂)
    (he_surj : ∀ p ∈ B ×ˢ A, ∃ x ∈ S, e x = p)
    (effS : α → ℂ) (effA : γ → ℂ) (heff : ∀ x ∈ S, effA (e x).2 = effS x) (σ : ℝ) :
    constellationCondEntropyApprox S effS σ =
      Real.logb 2 (B.card : ℝ) + constellationCondEntropyApprox A effA σ ∧
    (0 < σ → constellationCondEntropy S effS σ =
      Real.logb 2 (B.card : ℝ) + constellationCondEntropy A effA σ) := by
  refine ⟨?_, fun hσ ↦ ?_⟩
  · rw [constellationCondEntropyApprox_equiv (fun x _ ↦ e x) he_mem he_inj
      (fun p hp ↦ let ⟨x, hx, hxe⟩ := he_surj p hp; ⟨x, hx, hxe⟩) effS (fun p ↦ effA p.2) heff σ,
      constellationCondEntropyApprox_prod_snd hB hA effA σ]
  · rw [constellationCondEntropy_equiv (fun x _ ↦ e x) he_mem he_inj
      (fun p hp ↦ let ⟨x, hx, hxe⟩ := he_surj p hp; ⟨x, hx, hxe⟩) effS (fun p ↦ effA p.2) heff σ,
      constellationCondEntropy_prod_snd hB hA effA hσ]

private lemma piConstellation_split_bij {M₁ M₂ : Finset (Fin K)} (hdisj : Disjoint M₁ M₂)
    (Xp : Fin K → Finset ℂ) :
    let φ : (Fin K → ℂ) → (Fin K → ℂ) × (Fin K → ℂ) :=
      fun s ↦ (fun a ↦ if a ∈ M₂ then s a else 0, fun a ↦ if a ∈ M₁ then s a else 0)
    (∀ s ∈ piConstellation (M₁ ∪ M₂) Xp,
        φ s ∈ piConstellation M₂ Xp ×ˢ piConstellation M₁ Xp) ∧
      (∀ s₁ ∈ piConstellation (M₁ ∪ M₂) Xp, ∀ s₂ ∈ piConstellation (M₁ ∪ M₂) Xp,
        φ s₁ = φ s₂ → s₁ = s₂) ∧
      (∀ p ∈ piConstellation M₂ Xp ×ˢ piConstellation M₁ Xp,
        ∃ s ∈ piConstellation (M₁ ∪ M₂) Xp, φ s = p) := by
  intro φ
  refine ⟨fun s hs ↦ ?_, fun s₁ hs₁ s₂ hs₂ hEq ↦ ?_, fun p hp ↦ ?_⟩
  · rw [mem_piConstellation] at hs
    rw [Finset.mem_product, mem_piConstellation, mem_piConstellation]
    refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
    · by_cases ha : a ∈ M₂
      · simpa [φ, ha] using (by simpa [Finset.mem_union, ha] using hs a : s a ∈ Xp a)
      · simp [φ, ha]
    · by_cases ha : a ∈ M₁
      · simpa [φ, ha] using (by simpa [Finset.mem_union, ha] using hs a : s a ∈ Xp a)
      · simp [φ, ha]
  · rw [mem_piConstellation] at hs₁ hs₂
    have h1 := congrArg Prod.fst hEq; have h2 := congrArg Prod.snd hEq; ext a
    by_cases ha₁ : a ∈ M₁
    · simpa [φ, ha₁] using congrFun h2 a
    · by_cases ha₂ : a ∈ M₂
      · simpa [φ, ha₂] using congrFun h1 a
      · have h1a := hs₁ a; have h2a := hs₂ a
        simp only [Finset.mem_union, ha₁, ha₂, or_self, ↓reduceIte] at h1a h2a; rw [h1a, h2a]
  · rw [Finset.mem_product, mem_piConstellation, mem_piConstellation] at hp
    refine ⟨fun a ↦ if a ∈ M₁ then p.2 a else p.1 a, ?_, ?_⟩
    · rw [mem_piConstellation]; intro a
      by_cases ha₁ : a ∈ M₁
      · simpa [Finset.mem_union, ha₁] using hp.2 a
      · by_cases ha₂ : a ∈ M₂
        · simpa [Finset.mem_union, ha₁, ha₂] using hp.1 a
        · simpa [Finset.mem_union, ha₁, ha₂] using hp.1 a
    · ext a
      · by_cases ha₂ : a ∈ M₂
        · simp [φ, ha₂, Finset.disjoint_right.mp hdisj ha₂]
        · have h1a := hp.1 a; simp only [ha₂, ↓reduceIte] at h1a; simp [φ, ha₂, h1a]
      · by_cases ha₁ : a ∈ M₁
        · simp [φ, ha₁]
        · have h2a := hp.2 a; simp only [ha₁, ↓reduceIte] at h2a; simp [φ, ha₁, h2a]

private lemma piFinset_split_bij (Xg : Fin G → Finset ℂ) (g₀ : Fin G) :
    let XgOut : Fin G → Finset ℂ := fun g ↦ if g = g₀ then {0} else Xg g
    let ψ : (Fin G → ℂ) → (Fin G → ℂ) × ℂ := fun sc ↦ (fun g ↦ if g = g₀ then 0 else sc g, sc g₀)
    (∀ sc ∈ Fintype.piFinset Xg, ψ sc ∈ Fintype.piFinset XgOut ×ˢ Xg g₀) ∧
      (∀ sc₁ ∈ Fintype.piFinset Xg, ∀ sc₂ ∈ Fintype.piFinset Xg, ψ sc₁ = ψ sc₂ → sc₁ = sc₂) ∧
      (∀ q ∈ Fintype.piFinset XgOut ×ˢ Xg g₀, ∃ sc ∈ Fintype.piFinset Xg, ψ sc = q) := by
  intro XgOut ψ
  refine ⟨fun sc hsc ↦ ?_, fun sc₁ _ sc₂ _ hEq ↦ ?_, fun q hq ↦ ?_⟩
  · rw [Fintype.mem_piFinset] at hsc; rw [Finset.mem_product, Fintype.mem_piFinset]
    refine ⟨fun g ↦ ?_, hsc g₀⟩
    by_cases hg : g = g₀
    · simp [ψ, XgOut, hg]
    · simp only [ψ, XgOut, hg, ↓reduceIte]; exact hsc g
  · have h1 := congrArg Prod.fst hEq; have h2 := congrArg Prod.snd hEq; ext g
    by_cases hg : g = g₀
    · subst hg; exact h2
    · simpa [ψ, hg] using congrFun h1 g
  · rw [Finset.mem_product, Fintype.mem_piFinset] at hq
    refine ⟨fun g ↦ if g = g₀ then q.2 else q.1 g, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]; intro g
      by_cases hg : g = g₀
      · subst hg; simpa using hq.2
      · have h1g := hq.1 g; simp only [XgOut, hg, ↓reduceIte] at h1g; simpa [hg] using h1g
    · apply Prod.ext
      · ext g; by_cases hg : g = g₀
        · subst hg
          have h0 := hq.1 g; simp only [XgOut, ↓reduceIte, Finset.mem_singleton] at h0
          simp [ψ, h0]
        · simp [ψ, hg]
      · simp [ψ]

private lemma piFinset_out_nonempty {Xg : Fin G → Finset ℂ} (hXg : ∀ g, (Xg g).Nonempty)
    (g₀ : Fin G) :
    (Fintype.piFinset (fun g ↦ if g = g₀ then ({0} : Finset ℂ) else Xg g)).Nonempty := by
  refine ⟨fun g ↦ if g = g₀ then 0 else (hXg g).choose, Fintype.mem_piFinset.mpr fun g ↦ ?_⟩
  by_cases hg : g = g₀
  · simp [hg]
  · simp only [hg, ↓reduceIte]; exact (hXg g).choose_spec

private lemma groupedJoint_split_condEntropy {M₁ M₂ : Finset (Fin K)} (hdisj : Disjoint M₁ M₂)
    {Xg : Fin G → Finset ℂ} (hXg : ∀ g, (Xg g).Nonempty) (g₀ : Fin G)
    {Xp : Fin K → Finset ℂ} (hXp₁ : ∀ a ∈ M₁, (Xp a).Nonempty) (hXp₂ : ∀ a ∈ M₂, (Xp a).Nonempty)
    (effS : (Fin G → ℂ) × (Fin K → ℂ) → ℂ) (effA : ℂ × (Fin K → ℂ) → ℂ)
    (heff : ∀ x ∈ Fintype.piFinset Xg ×ˢ piConstellation (M₁ ∪ M₂) Xp,
      effA (x.1 g₀, fun a ↦ if a ∈ M₁ then x.2 a else 0) = effS x) (σ : ℝ) :
    let B := Fintype.piFinset (fun g ↦ if g = g₀ then ({0} : Finset ℂ) else Xg g) ×ˢ
      piConstellation M₂ Xp
    constellationCondEntropyApprox (Fintype.piFinset Xg ×ˢ piConstellation (M₁ ∪ M₂) Xp) effS σ =
      Real.logb 2 (B.card : ℝ) +
        constellationCondEntropyApprox (Xg g₀ ×ˢ piConstellation M₁ Xp) effA σ ∧
    (0 < σ →
      constellationCondEntropy (Fintype.piFinset Xg ×ˢ piConstellation (M₁ ∪ M₂) Xp) effS σ =
        Real.logb 2 (B.card : ℝ) +
          constellationCondEntropy (Xg g₀ ×ˢ piConstellation M₁ Xp) effA σ) := by
  intro B
  rcases piFinset_split_bij Xg g₀ with ⟨hψ_mem, hψ_inj, hψ_surj⟩
  rcases piConstellation_split_bij hdisj Xp with ⟨hφ_mem, hφ_inj, hφ_surj⟩
  let e : (Fin G → ℂ) × (Fin K → ℂ) → ((Fin G → ℂ) × (Fin K → ℂ)) × (ℂ × (Fin K → ℂ)) :=
    fun x ↦ ((fun g ↦ if g = g₀ then 0 else x.1 g, fun a ↦ if a ∈ M₂ then x.2 a else 0),
      (x.1 g₀, fun a ↦ if a ∈ M₁ then x.2 a else 0))
  refine condEntropy_factor_dummy
    ((piFinset_out_nonempty hXg g₀).product (piConstellation_nonempty M₂ hXp₂))
    ((hXg g₀).product (piConstellation_nonempty M₁ hXp₁)) e ?_ ?_ ?_ effS effA heff σ
  · intro x hx
    rcases Finset.mem_product.mp hx with ⟨hx1, hx2⟩
    rcases Finset.mem_product.mp (hψ_mem x.1 hx1) with ⟨h1a, h1b⟩
    rcases Finset.mem_product.mp (hφ_mem x.2 hx2) with ⟨h2a, h2b⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨h1a, h2a⟩,
      Finset.mem_product.mpr ⟨h1b, h2b⟩⟩
  · intro x₁ hx₁ x₂ hx₂ hEq
    rcases Finset.mem_product.mp hx₁ with ⟨hx₁1, hx₁2⟩
    rcases Finset.mem_product.mp hx₂ with ⟨hx₂1, hx₂2⟩
    simp only [e, Prod.mk.injEq] at hEq
    exact Prod.ext (hψ_inj x₁.1 hx₁1 x₂.1 hx₂1 (Prod.ext hEq.1.1 hEq.2.1))
      (hφ_inj x₁.2 hx₁2 x₂.2 hx₂2 (Prod.ext hEq.1.2 hEq.2.2))
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rcases Finset.mem_product.mp hp1 with ⟨hpa, hpb⟩
    rcases Finset.mem_product.mp hp2 with ⟨hpc, hpd⟩
    rcases hψ_surj (p.1.1, p.2.1) (Finset.mem_product.mpr ⟨hpa, hpc⟩) with ⟨sc, hsc, hsc_eq⟩
    rcases hφ_surj (p.1.2, p.2.2) (Finset.mem_product.mpr ⟨hpb, hpd⟩) with ⟨s, hs, hs_eq⟩
    simp only [Prod.mk.injEq] at hsc_eq hs_eq
    exact ⟨(sc, s), Finset.mem_product.mpr ⟨hsc, hs⟩,
      Prod.ext (Prod.ext hsc_eq.1 hs_eq.1) (Prod.ext hsc_eq.2 hs_eq.2)⟩

private lemma groupedCondCommon_split_condEntropy {M₁ M₂ : Finset (Fin K)} (hdisj : Disjoint M₁ M₂)
    {Xg : Fin G → Finset ℂ} (hXg : ∀ g, (Xg g).Nonempty) (g₀ : Fin G)
    {Xp : Fin K → Finset ℂ} (hXp₁ : ∀ a ∈ M₁, (Xp a).Nonempty) (hXp₂ : ∀ a ∈ M₂, (Xp a).Nonempty)
    (effS : (Fin G → ℂ) × (Fin K → ℂ) → ℂ) (effA : (Fin K → ℂ) → ℂ)
    (heff : ∀ x ∈ Fintype.piFinset (fun g ↦ if g = g₀ then ({0} : Finset ℂ) else Xg g) ×ˢ
        piConstellation (M₁ ∪ M₂) Xp,
      effA (fun a ↦ if a ∈ M₁ then x.2 a else 0) = effS x) (σ : ℝ) :
    let XgOut : Fin G → Finset ℂ := fun g ↦ if g = g₀ then {0} else Xg g
    let B := Fintype.piFinset XgOut ×ˢ piConstellation M₂ Xp
    constellationCondEntropyApprox (Fintype.piFinset XgOut ×ˢ piConstellation (M₁ ∪ M₂) Xp)
        effS σ =
      Real.logb 2 (B.card : ℝ) +
        constellationCondEntropyApprox (piConstellation M₁ Xp) effA σ ∧
    (0 < σ →
      constellationCondEntropy (Fintype.piFinset XgOut ×ˢ piConstellation (M₁ ∪ M₂) Xp) effS σ =
        Real.logb 2 (B.card : ℝ) +
          constellationCondEntropy (piConstellation M₁ Xp) effA σ) := by
  intro XgOut B
  rcases piConstellation_split_bij hdisj Xp with ⟨hφ_mem, hφ_inj, hφ_surj⟩
  let e : (Fin G → ℂ) × (Fin K → ℂ) → ((Fin G → ℂ) × (Fin K → ℂ)) × (Fin K → ℂ) :=
    fun x ↦ ((x.1, fun a ↦ if a ∈ M₂ then x.2 a else 0), fun a ↦ if a ∈ M₁ then x.2 a else 0)
  refine condEntropy_factor_dummy
    ((piFinset_out_nonempty hXg g₀).product (piConstellation_nonempty M₂ hXp₂))
    (piConstellation_nonempty M₁ hXp₁) e ?_ ?_ ?_ effS effA heff σ
  · intro x hx
    rcases Finset.mem_product.mp hx with ⟨hx1, hx2⟩
    rcases Finset.mem_product.mp (hφ_mem x.2 hx2) with ⟨h2a, h2b⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hx1, h2a⟩, h2b⟩
  · intro x₁ hx₁ x₂ hx₂ hEq
    rcases Finset.mem_product.mp hx₁ with ⟨_, hx₁2⟩
    rcases Finset.mem_product.mp hx₂ with ⟨_, hx₂2⟩
    simp only [e, Prod.mk.injEq] at hEq
    exact Prod.ext hEq.1.1 (hφ_inj x₁.2 hx₁2 x₂.2 hx₂2 (Prod.ext hEq.1.2 hEq.2))
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rcases Finset.mem_product.mp hp1 with ⟨hpa, hpb⟩
    rcases hφ_surj (p.1.2, p.2) (Finset.mem_product.mpr ⟨hpb, hp2⟩) with ⟨s, hs, hs_eq⟩
    simp only [Prod.mk.injEq] at hs_eq
    exact ⟨(p.1.1, s), Finset.mem_product.mpr ⟨hpa, hs⟩, Prod.ext (Prod.ext rfl hs_eq.1) hs_eq.2⟩

private lemma groupedPrivateEffSignal_eq_intraGroup {grp : Fin K → Fin G}
    {h : Fin K → Fin nT → ℂ} {P : GroupedRSMAPrecoder nT K G}
    (hPriv : HasPrivateInterGroupNulling grp h P) {k : Fin K} {M₁ : Finset (Fin K)}
    (hsub : M₁ ⊆ memberSet grp (grp k)) (s : Fin K → ℂ) :
    groupedPrivateEffSignal P h (M₁ ∪ (memberSet grp (grp k))ᶜ) k s =
      groupedPrivateEffSignal P h M₁ k (fun a ↦ if a ∈ M₁ then s a else 0) := by
  have hPriv' := (hasPrivateInterGroupNulling_def grp h P).mp hPriv
  have hdisj : Disjoint M₁ (memberSet grp (grp k))ᶜ := disjoint_compl_right.mono_left hsub
  rw [groupedPrivateEffSignal_def, groupedPrivateEffSignal_def, Finset.sum_union hdisj]
  have hzero : (∑ a ∈ (memberSet grp (grp k))ᶜ, misoInner (h k) (P.pPriv a) * s a) = 0 :=
    Finset.sum_eq_zero fun a ha ↦ by
      have hne : grp k ≠ grp a := fun heq ↦
        (Finset.mem_compl.mp ha) ((mem_memberSet grp (grp k) a).mpr heq.symm)
      rw [hPriv' k a hne, zero_mul]
  rw [hzero, add_zero]
  exact Finset.sum_congr rfl fun a ha ↦ by simp [ha]

private lemma groupedJointEffSignal_eq_intraGroup {grp : Fin K → Fin G}
    {h : Fin K → Fin nT → ℂ} {P : GroupedRSMAPrecoder nT K G}
    (hPriv : HasPrivateInterGroupNulling grp h P) (hComm : HasCommonInterGroupNulling grp h P)
    {k : Fin K} {M₁ : Finset (Fin K)} (hsub : M₁ ⊆ memberSet grp (grp k))
    (x : (Fin G → ℂ) × (Fin K → ℂ)) :
    groupedJointEffSignal P h (M₁ ∪ (memberSet grp (grp k))ᶜ) k x =
      intraGroupJointEffSignal P grp h M₁ k (x.1 (grp k), fun a ↦ if a ∈ M₁ then x.2 a else 0) := by
  have hComm' := (hasCommonInterGroupNulling_def grp h P).mp hComm
  rw [groupedJointEffSignal_def, intraGroupJointEffSignal_def,
    groupedPrivateEffSignal_eq_intraGroup hPriv hsub]
  congr 1
  rw [Finset.sum_eq_single (grp k)]
  · intro g _ hg; rw [hComm' k g hg.symm, zero_mul]
  · intro hm; exact absurd (Finset.mem_univ (grp k)) hm

private lemma memberSet_erase_union_compl (grp : Fin K → Fin G) (k : Fin K) :
    (memberSet grp (grp k)).erase k ∪ (memberSet grp (grp k))ᶜ = Finset.univ.erase k := by
  have hkGi : k ∈ memberSet grp (grp k) := (mem_memberSet grp (grp k) k).mpr rfl
  ext a
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_compl]
  by_cases ha : a = k
  · subst ha; simp [hkGi]
  · simp [ha, em]

private lemma groupedCommonRateUser_eq_intraGroup_both {grp : Fin K → Fin G}
    {h : Fin K → Fin nT → ℂ} {P : GroupedRSMAPrecoder nT K G}
    (hPriv : HasPrivateInterGroupNulling grp h P) (hComm : HasCommonInterGroupNulling grp h P)
    {Xg : Fin G → Finset ℂ} (hXg : ∀ g, (Xg g).Nonempty)
    {Xp : Fin K → Finset ℂ} (hXp : ∀ a, (Xp a).Nonempty) (σ : ℝ) (k : Fin K) :
    groupedCommonRateUserApprox P grp h Xg Xp σ k =
      intraGroupCommonRateUserApprox P grp h Xg Xp σ k ∧
    (0 < σ → groupedCommonRateUser P grp h Xg Xp σ k =
      intraGroupCommonRateUser P grp h Xg Xp σ k) := by
  set Gi := memberSet grp (grp k)
  have hunion : Gi ∪ Giᶜ = Finset.univ := Finset.union_compl Gi
  have hs₁ := groupedJoint_split_condEntropy (disjoint_compl_right : Disjoint Gi Giᶜ) hXg (grp k)
    (fun a _ ↦ hXp a) (fun a _ ↦ hXp a)
    (groupedJointEffSignal P h Finset.univ k) (intraGroupJointEffSignal P grp h Gi k)
    (fun x _ ↦ by
      rw [← hunion]; exact (groupedJointEffSignal_eq_intraGroup hPriv hComm subset_rfl x).symm) σ
  have hs₂ := groupedCondCommon_split_condEntropy (disjoint_compl_right : Disjoint Gi Giᶜ) hXg
    (grp k) (fun a _ ↦ hXp a) (fun a _ ↦ hXp a)
    (groupedJointEffSignal P h Finset.univ k) (groupedPrivateEffSignal P h Gi k)
    (fun x hx ↦ by
      have hx0 : x.1 (grp k) = 0 := by
        have hmem := Fintype.mem_piFinset.mp (Finset.mem_product.mp hx).1 (grp k); simpa using hmem
      rw [← hunion, groupedJointEffSignal_eq_intraGroup hPriv hComm subset_rfl x,
        intraGroupJointEffSignal_def, hx0, mul_zero, zero_add]) σ
  rw [hunion] at hs₁ hs₂
  refine ⟨by rw [groupedCommonRateUserApprox_def, intraGroupCommonRateUserApprox_def, hs₁.1, hs₂.1]
             ring,
    fun hσ ↦ by rw [groupedCommonRateUser_def, intraGroupCommonRateUser_def, hs₁.2 hσ, hs₂.2 hσ]
                ring⟩

private lemma groupedPrivateRateSIC_eq_intraGroup_both {grp : Fin K → Fin G}
    {h : Fin K → Fin nT → ℂ} {P : GroupedRSMAPrecoder nT K G}
    (hPriv : HasPrivateInterGroupNulling grp h P) {Xp : Fin K → Finset ℂ}
    (hXp : ∀ a, (Xp a).Nonempty) (σ : ℝ) (k : Fin K) :
    groupedPrivateRateSICApprox P h Xp σ k = intraGroupPrivateRateSICApprox P grp h Xp σ k ∧
    (0 < σ → groupedPrivateRateSIC P h Xp σ k = intraGroupPrivateRateSIC P grp h Xp σ k) := by
  set Gi := memberSet grp (grp k)
  have hdisj₁ : Disjoint Gi Giᶜ := disjoint_compl_right
  have hdisj₂ : Disjoint (Gi.erase k) Giᶜ := hdisj₁.mono_left (Finset.erase_subset k Gi)
  have hunion₁ : Gi ∪ Giᶜ = Finset.univ := Finset.union_compl Gi
  have hunion₂ : Gi.erase k ∪ Giᶜ = Finset.univ.erase k := memberSet_erase_union_compl grp k
  rcases piConstellation_split_bij hdisj₁ Xp with ⟨h1_mem, h1_inj, h1_surj⟩
  rcases piConstellation_split_bij hdisj₂ Xp with ⟨h2_mem, h2_inj, h2_surj⟩
  have hs₁ := condEntropy_factor_dummy (piConstellation_nonempty Giᶜ fun a _ ↦ hXp a)
    (piConstellation_nonempty Gi fun a _ ↦ hXp a) _ h1_mem h1_inj h1_surj
    (groupedPrivateEffSignal P h Finset.univ k) (groupedPrivateEffSignal P h Gi k)
    (fun s _ ↦ by
      rw [← hunion₁]; exact (groupedPrivateEffSignal_eq_intraGroup hPriv subset_rfl s).symm) σ
  have hs₂ := condEntropy_factor_dummy (piConstellation_nonempty Giᶜ fun a _ ↦ hXp a)
    (piConstellation_nonempty (Gi.erase k) fun a _ ↦ hXp a) _ h2_mem h2_inj h2_surj
    (groupedPrivateEffSignal P h (Finset.univ.erase k) k)
    (groupedPrivateEffSignal P h (Gi.erase k) k)
    (fun s _ ↦ by
      rw [← hunion₂]
      exact (groupedPrivateEffSignal_eq_intraGroup hPriv (Finset.erase_subset k Gi) s).symm) σ
  rw [hunion₁] at hs₁; rw [hunion₂] at hs₂
  refine ⟨by rw [groupedPrivateRateSICApprox_def, intraGroupPrivateRateSICApprox_def, hs₁.1, hs₂.1]
             ring,
    fun hσ ↦ by rw [groupedPrivateRateSIC_def, intraGroupPrivateRateSIC_def, hs₁.2 hσ, hs₂.2 hσ]
                ring⟩

private lemma groupedPrivateRateSICFree_eq_intraGroup_both {grp : Fin K → Fin G}
    {h : Fin K → Fin nT → ℂ} {P : GroupedRSMAPrecoder nT K G}
    (hPriv : HasPrivateInterGroupNulling grp h P) (hComm : HasCommonInterGroupNulling grp h P)
    {Xg : Fin G → Finset ℂ} (hXg : ∀ g, (Xg g).Nonempty)
    {Xp : Fin K → Finset ℂ} (hXp : ∀ a, (Xp a).Nonempty) (σ : ℝ) (k : Fin K) :
    groupedPrivateRateSICFreeApprox P h Xg Xp σ k =
      intraGroupPrivateRateSICFreeApprox P grp h Xg Xp σ k ∧
    (0 < σ → groupedPrivateRateSICFree P h Xg Xp σ k =
      intraGroupPrivateRateSICFree P grp h Xg Xp σ k) := by
  set Gi := memberSet grp (grp k)
  have hdisj₁ : Disjoint Gi Giᶜ := disjoint_compl_right
  have hdisj₂ : Disjoint (Gi.erase k) Giᶜ := hdisj₁.mono_left (Finset.erase_subset k Gi)
  have hunion₁ : Gi ∪ Giᶜ = Finset.univ := Finset.union_compl Gi
  have hunion₂ : Gi.erase k ∪ Giᶜ = Finset.univ.erase k := memberSet_erase_union_compl grp k
  have hs₁ := groupedJoint_split_condEntropy hdisj₁ hXg (grp k)
    (fun a _ ↦ hXp a) (fun a _ ↦ hXp a)
    (groupedJointEffSignal P h Finset.univ k) (intraGroupJointEffSignal P grp h Gi k)
    (fun x _ ↦ by
      rw [← hunion₁]; exact (groupedJointEffSignal_eq_intraGroup hPriv hComm subset_rfl x).symm) σ
  have hs₂ := groupedJoint_split_condEntropy hdisj₂ hXg (grp k)
    (fun a _ ↦ hXp a) (fun a _ ↦ hXp a)
    (groupedJointEffSignal P h (Finset.univ.erase k) k)
    (intraGroupJointEffSignal P grp h (Gi.erase k) k)
    (fun x _ ↦ by
      rw [← hunion₂]
      exact (groupedJointEffSignal_eq_intraGroup hPriv hComm (Finset.erase_subset k Gi) x).symm) σ
  rw [hunion₁] at hs₁; rw [hunion₂] at hs₂
  refine ⟨by rw [groupedPrivateRateSICFreeApprox_def, intraGroupPrivateRateSICFreeApprox_def, hs₁.1,
                 hs₂.1]; ring,
    fun hσ ↦ by rw [groupedPrivateRateSICFree_def, intraGroupPrivateRateSICFree_def, hs₁.2 hσ,
                    hs₂.2 hσ]; ring⟩

/-- Under inter-group private and common nulling, the grouped approximate common-stream rate at
user `k` equals the intra-group common-stream rate over `memberSet grp (grp k)` (`main.tex:558`). -/
theorem groupedCommonRateUserApprox_eq_intraGroup {grp : Fin K → Fin G}
    {h : Fin K → Fin nT → ℂ} {P : GroupedRSMAPrecoder nT K G}
    (hPriv : HasPrivateInterGroupNulling grp h P) (hComm : HasCommonInterGroupNulling grp h P)
    {Xg : Fin G → Finset ℂ} (hXg : ∀ g, (Xg g).Nonempty)
    {Xp : Fin K → Finset ℂ} (hXp : ∀ a, (Xp a).Nonempty) (σ : ℝ) (k : Fin K) :
    groupedCommonRateUserApprox P grp h Xg Xp σ k =
      intraGroupCommonRateUserApprox P grp h Xg Xp σ k :=
  (groupedCommonRateUser_eq_intraGroup_both hPriv hComm hXg hXp σ k).1

/-- Under inter-group private nulling, the grouped approximate SIC private rate at user `k` equals
the intra-group SIC private rate over `memberSet grp (grp k)` (`main.tex:558`). -/
theorem groupedPrivateRateSICApprox_eq_intraGroup {grp : Fin K → Fin G}
    {h : Fin K → Fin nT → ℂ} {P : GroupedRSMAPrecoder nT K G}
    (hPriv : HasPrivateInterGroupNulling grp h P) {Xp : Fin K → Finset ℂ}
    (hXp : ∀ a, (Xp a).Nonempty) (σ : ℝ) (k : Fin K) :
    groupedPrivateRateSICApprox P h Xp σ k =
      intraGroupPrivateRateSICApprox P grp h Xp σ k :=
  (groupedPrivateRateSIC_eq_intraGroup_both hPriv hXp σ k).1

/-- Under inter-group private and common nulling, the grouped approximate SIC-free private rate at
user `k` equals the intra-group SIC-free private rate over `memberSet grp (grp k)`
(`main.tex:558`). -/
theorem groupedPrivateRateSICFreeApprox_eq_intraGroup {grp : Fin K → Fin G}
    {h : Fin K → Fin nT → ℂ} {P : GroupedRSMAPrecoder nT K G}
    (hPriv : HasPrivateInterGroupNulling grp h P) (hComm : HasCommonInterGroupNulling grp h P)
    {Xg : Fin G → Finset ℂ} (hXg : ∀ g, (Xg g).Nonempty)
    {Xp : Fin K → Finset ℂ} (hXp : ∀ a, (Xp a).Nonempty) (σ : ℝ) (k : Fin K) :
    groupedPrivateRateSICFreeApprox P h Xg Xp σ k =
      intraGroupPrivateRateSICFreeApprox P grp h Xg Xp σ k :=
  (groupedPrivateRateSICFree_eq_intraGroup_both hPriv hComm hXg hXp σ k).1

/-- Under inter-group private and common nulling, the grouped exact common-stream rate at user `k`
equals the intra-group exact common-stream rate over `memberSet grp (grp k)` (`main.tex:558`). -/
theorem groupedCommonRateUser_eq_intraGroup {grp : Fin K → Fin G}
    {h : Fin K → Fin nT → ℂ} {P : GroupedRSMAPrecoder nT K G}
    (hPriv : HasPrivateInterGroupNulling grp h P) (hComm : HasCommonInterGroupNulling grp h P)
    {Xg : Fin G → Finset ℂ} (hXg : ∀ g, (Xg g).Nonempty)
    {Xp : Fin K → Finset ℂ} (hXp : ∀ a, (Xp a).Nonempty) {σ : ℝ} (hσ : 0 < σ) (k : Fin K) :
    groupedCommonRateUser P grp h Xg Xp σ k = intraGroupCommonRateUser P grp h Xg Xp σ k :=
  (groupedCommonRateUser_eq_intraGroup_both hPriv hComm hXg hXp σ k).2 hσ

/-- Under inter-group private nulling, the grouped exact SIC private rate at user `k` equals the
intra-group exact SIC private rate over `memberSet grp (grp k)` (`main.tex:558`). -/
theorem groupedPrivateRateSIC_eq_intraGroup {grp : Fin K → Fin G}
    {h : Fin K → Fin nT → ℂ} {P : GroupedRSMAPrecoder nT K G}
    (hPriv : HasPrivateInterGroupNulling grp h P) {Xp : Fin K → Finset ℂ}
    (hXp : ∀ a, (Xp a).Nonempty) {σ : ℝ} (hσ : 0 < σ) (k : Fin K) :
    groupedPrivateRateSIC P h Xp σ k = intraGroupPrivateRateSIC P grp h Xp σ k :=
  (groupedPrivateRateSIC_eq_intraGroup_both hPriv hXp σ k).2 hσ

/-- Under inter-group private and common nulling, the grouped exact SIC-free private rate at user
`k` equals the intra-group exact SIC-free private rate over `memberSet grp (grp k)`
(`main.tex:558`). -/
theorem groupedPrivateRateSICFree_eq_intraGroup {grp : Fin K → Fin G}
    {h : Fin K → Fin nT → ℂ} {P : GroupedRSMAPrecoder nT K G}
    (hPriv : HasPrivateInterGroupNulling grp h P) (hComm : HasCommonInterGroupNulling grp h P)
    {Xg : Fin G → Finset ℂ} (hXg : ∀ g, (Xg g).Nonempty)
    {Xp : Fin K → Finset ℂ} (hXp : ∀ a, (Xp a).Nonempty) {σ : ℝ} (hσ : 0 < σ) (k : Fin K) :
    groupedPrivateRateSICFree P h Xg Xp σ k =
      intraGroupPrivateRateSICFree P grp h Xg Xp σ k :=
  (groupedPrivateRateSICFree_eq_intraGroup_both hPriv hComm hXg hXp σ k).2 hσ

end GroupedRateReduction

end Papers.arxiv_2506_12668

end
