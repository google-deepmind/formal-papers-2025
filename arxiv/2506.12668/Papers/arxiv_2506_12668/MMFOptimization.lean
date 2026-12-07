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

public import Papers.arxiv_2506_12668.Defs
public import Papers.arxiv_2506_12668.WSROptimization
public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Optimization.VariationalAnalysis.FiniteMinSubdiff
public import Mathlib.Data.Fin.Tuple.Sort

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Max-Min Fairness Optimization for SIC-Free and SIC-Based RSMA (`arXiv:2506.12668v2`)

Formalization of Section IV-B (`\label{Section_precoding_opt}` / Max-Min Fairness Optimization)
and Appendix B of Sibo Zhang, Bruno Clerckx, and David Vargas,
*SIC-Free Rate-Splitting Multiple Access: Constellation-Constrained Optimization and Application
to Large-Scale Systems* (`arXiv:2506.12668v2`, `main.tex`).

## Main declarations

- `Papers.arxiv_2506_12668.IsMMFSlackFeasible`: slack-variable linear-programming feasibility
  for Problems $\mathcal{P}_4$, $\mathcal{P}_9$, and $\mathcal{P}_{10}$.
- `Papers.arxiv_2506_12668.waterLevel`, `Papers.arxiv_2506_12668.prefixCommonAlloc`,
  `Papers.arxiv_2506_12668.IsValidPrefix`, `Papers.arxiv_2506_12668.optPrefixIdx`,
  `Papers.arxiv_2506_12668.commonRateAlloc`, `Papers.arxiv_2506_12668.commonRateAllocGeneral`:
  closed-form descending prefix water-filling common rate allocation (Algorithm 3
  `\label{c_opt alg}`) for sorted and arbitrary unsorted private rates.
- `Papers.arxiv_2506_12668.c_opt_prop`, `Papers.arxiv_2506_12668.common_allocation_lemma`,
  `Papers.arxiv_2506_12668.c_opt_prop_general`,
  `Papers.arxiv_2506_12668.common_allocation_lemma_general`,
  `Papers.arxiv_2506_12668.c_opt_prop_witness`: Proposition 2,
  Appendix B Lemma 2, permutation-invariant generalizations,
  and a 3-user partial-active-set witness.
- `Papers.arxiv_2506_12668.pointwiseMin`, `Papers.arxiv_2506_12668.lseMinApprox`,
  `Papers.arxiv_2506_12668.lseMinApprox_eq_softmin`,
  `Papers.arxiv_2506_12668.lseMinApprox_gap_bounds`,
  `Papers.arxiv_2506_12668.lseMinApprox_gap_le_abs`,
  `Papers.arxiv_2506_12668.pointwiseMin_sub_lseMinApprox_const`,
  `Papers.arxiv_2506_12668.lseMinApprox_printed_upper_bound_counterexample`: smooth log-sum-exp
  approximation ($\mathcal{P}_6$), bridge to `Finset.softmin`, sharp repaired gap bounds for Eq.
  (29), and counterexample to the printed sign typo.
- `Papers.arxiv_2506_12668.lseSoftmaxWeight`, `Papers.arxiv_2506_12668.userRateSubgradient`,
  `Papers.arxiv_2506_12668.mmfLSESubgradient`,
  `Papers.arxiv_2506_12668.hasStrictFDerivAt_lseMinApprox`,
  `Papers.arxiv_2506_12668.mem_clarkeGradSubdiff_userRate`,
  `Papers.arxiv_2506_12668.mem_clarkeGradSubdiff_mmfLSE`,
  `Papers.arxiv_2506_12668.lseMinApprox_c_opt`,
  `Papers.arxiv_2506_12668.commonRateShare`,
  `Papers.arxiv_2506_12668.mmfAltOptStep`,
  `Papers.arxiv_2506_12668.mmfAltOptSeq`,
  `Papers.arxiv_2506_12668.mmf_altOpt_step_le`,
  `Papers.arxiv_2506_12668.mmf_altOpt_lse_step_le`,
  `Papers.arxiv_2506_12668.mmf_altOpt_monotone_and_tendsto`,
  `Papers.arxiv_2506_12668.mmf_lse_altOpt_tendsto`,
  `Papers.arxiv_2506_12668.mmf_lse_altOpt_nonvacuity_witness`: Eqs. (30)–(31) Clarke
  subgradient membership, global $\mathbf{c}$-step optimality for $\mathcal{P}_6$, constructive
  Algorithm 4 alternating optimization sequence, convergence theorem, and non-vacuity witness.
-/

public section

open scoped BigOperators InnerProductSpace
open Finset

namespace Papers.arxiv_2506_12668

variable {K L : ℕ} {α V H : Type*}

/-! ### Slack-Variable LP Reformulation ($\mathcal{P}_4$, $\mathcal{P}_9$, $\mathcal{P}_{10}$) -/

/-- Feasibility predicate for the slack-variable LP reformulation ($\mathcal{P}_{10}$)
of the MMF common rate allocation subproblem ($\mathcal{P}_4$, $\mathcal{P}_9$). -/
def IsMMFSlackFeasible (Rc : ℝ) (Rp c : Fin K → ℝ) (η : ℝ) : Prop :=
  IsFeasibleCommonAlloc Rc c ∧ ∀ k : Fin K, η ≤ c k + Rp k

theorem isMMFSlackFeasible_def (Rc : ℝ) (Rp c : Fin K → ℝ) (η : ℝ) :
    IsMMFSlackFeasible Rc Rp c η = (IsFeasibleCommonAlloc Rc c ∧ ∀ k : Fin K, η ≤ c k + Rp k) := by
  rfl

@[simp, grind =]
theorem isMMFSlackFeasible_iff [NeZero K] {Rc : ℝ} {Rp c : Fin K → ℝ} {η : ℝ} :
    IsMMFSlackFeasible Rc Rp c η ↔ IsFeasibleCommonAlloc Rc c ∧ η ≤ mmfObj Rp c := by
  rw [isMMFSlackFeasible_def, le_mmfObj_iff]

/-! ### Closed-Form Water-Filling Common Rate Allocation (Algorithm 3 & Proposition 2) -/

/-- The filtered prefix finset `Finset.univ.filter (· ≤ m)` coincides with `Finset.Iic m`. -/
theorem filter_le_eq_Iic (m : Fin K) :
    Finset.univ.filter (· ≤ m) = Finset.Iic m := by
  ext k
  simp

/-- The cardinality of the prefix `{k : Fin K | k ≤ m}` is `m.val + 1`. -/
@[simp]
theorem card_filter_le (m : Fin K) :
    (Finset.univ.filter (· ≤ m)).card = m.val + 1 := by
  rw [filter_le_eq_Iic, Fin.card_Iic]

/-- Candidate water-filling level
$\eta_m = \frac{R_{\mathrm{c}} + \sum_{k \le m} R_{\mathrm{p}, k}}{m + 1}$ for active user prefix
`{k : Fin K | k ≤ m}` of size `m.val + 1`. -/
noncomputable def waterLevel (Rc : ℝ) (Rp : Fin K → ℝ) (m : Fin K) : ℝ :=
  (Rc + ∑ k ∈ Finset.univ.filter (· ≤ m), Rp k) / ((m.val + 1 : ℕ) : ℝ)

theorem waterLevel_def (Rc : ℝ) (Rp : Fin K → ℝ) (m : Fin K) :
    waterLevel Rc Rp m =
      (Rc + ∑ k ∈ Finset.univ.filter (· ≤ m), Rp k) / ((m.val + 1 : ℕ) : ℝ) := by
  rfl

/-- Clearing the denominator `(m.val + 1 : ℝ)` in `waterLevel Rc Rp m`. -/
theorem mul_waterLevel (Rc : ℝ) (Rp : Fin K → ℝ) (m : Fin K) :
    ((m.val + 1 : ℕ) : ℝ) * waterLevel Rc Rp m =
      Rc + ∑ k ∈ Finset.univ.filter (· ≤ m), Rp k := by
  rw [waterLevel, mul_div_cancel₀]
  positivity

/-- Candidate prefix common rate allocation assigning `waterLevel Rc Rp m - Rp k` to active users
`k ≤ m` and `0` to inactive users `k > m`. -/
noncomputable def prefixCommonAlloc (Rc : ℝ) (Rp : Fin K → ℝ) (m : Fin K) (k : Fin K) : ℝ :=
  if k ≤ m then waterLevel Rc Rp m - Rp k else 0

theorem prefixCommonAlloc_def (Rc : ℝ) (Rp : Fin K → ℝ) (m : Fin K) (k : Fin K) :
    prefixCommonAlloc Rc Rp m k = if k ≤ m then waterLevel Rc Rp m - Rp k else 0 := by
  rfl

@[simp, grind =]
theorem prefixCommonAlloc_of_le (Rc : ℝ) (Rp : Fin K → ℝ) {m k : Fin K} (h : k ≤ m) :
    prefixCommonAlloc Rc Rp m k = waterLevel Rc Rp m - Rp k := by
  simp [prefixCommonAlloc, h]

@[simp, grind =]
theorem prefixCommonAlloc_of_not_le (Rc : ℝ) (Rp : Fin K → ℝ) {m k : Fin K} (h : ¬k ≤ m) :
    prefixCommonAlloc Rc Rp m k = 0 := by
  simp [prefixCommonAlloc, h]

/-- For every active user `k ≤ m`, the total rate under `prefixCommonAlloc Rc Rp m` equals
the prefix water level `waterLevel Rc Rp m`. -/
@[grind =]
theorem prefixCommonAlloc_add_eq_waterLevel (Rc : ℝ) (Rp : Fin K → ℝ) {m k : Fin K}
    (h : k ≤ m) :
    prefixCommonAlloc Rc Rp m k + Rp k = waterLevel Rc Rp m := by
  rw [prefixCommonAlloc_of_le Rc Rp h, sub_add_cancel]

/-- For every prefix index `m : Fin K`, `prefixCommonAlloc Rc Rp m` sums over all users to `Rc`. -/
@[simp]
theorem sum_prefixCommonAlloc (Rc : ℝ) (Rp : Fin K → ℝ) (m : Fin K) :
    ∑ k : Fin K, prefixCommonAlloc Rc Rp m k = Rc := by
  simp only [prefixCommonAlloc, ← Finset.sum_filter]
  rw [Finset.sum_sub_distrib, Finset.sum_const, card_filter_le, nsmul_eq_mul,
    mul_waterLevel, add_sub_cancel_right]

/-- A prefix index `m : Fin K` is valid for common rate water-filling if every active user `k ≤ m`
receives a non-negative common rate allocation (`Rp k ≤ waterLevel Rc Rp m`). -/
def IsValidPrefix (Rc : ℝ) (Rp : Fin K → ℝ) (m : Fin K) : Prop :=
  ∀ k : Fin K, k ≤ m → Rp k ≤ waterLevel Rc Rp m

theorem isValidPrefix_def (Rc : ℝ) (Rp : Fin K → ℝ) (m : Fin K) :
    IsValidPrefix Rc Rp m = (∀ k : Fin K, k ≤ m → Rp k ≤ waterLevel Rc Rp m) := by rfl

@[simp, grind =]
theorem isValidPrefix_iff {Rc : ℝ} {Rp : Fin K → ℝ} {m : Fin K} :
    IsValidPrefix Rc Rp m ↔ ∀ k : Fin K, k ≤ m → Rp k ≤ waterLevel Rc Rp m := by rfl

noncomputable instance instDecidablePredIsValidPrefix (Rc : ℝ) (Rp : Fin K → ℝ) :
    DecidablePred (IsValidPrefix Rc Rp) :=
  fun m ↦ inferInstanceAs (Decidable (∀ k : Fin K, k ≤ m → Rp k ≤ waterLevel Rc Rp m))

/-- Under `Monotone Rp`, a prefix `m` is valid if and only if `Rp m ≤ waterLevel Rc Rp m`. -/
theorem isValidPrefix_iff_le_waterLevel_of_monotone {Rc : ℝ} {Rp : Fin K → ℝ}
    (hmono : Monotone Rp) (m : Fin K) :
    IsValidPrefix Rc Rp m ↔ Rp m ≤ waterLevel Rc Rp m :=
  ⟨fun h ↦ h m le_rfl, fun hm _ hk ↦ le_trans (hmono hk) hm⟩

/-- A prefix `m` is valid if and only if `prefixCommonAlloc Rc Rp m` is feasible. -/
theorem isFeasibleCommonAlloc_prefixCommonAlloc_iff {Rc : ℝ} {Rp : Fin K → ℝ} {m : Fin K} :
    IsFeasibleCommonAlloc Rc (prefixCommonAlloc Rc Rp m) ↔ IsValidPrefix Rc Rp m := by
  rw [isFeasibleCommonAlloc_iff, isValidPrefix_iff]
  simp only [sum_prefixCommonAlloc, and_true]
  refine ⟨fun h k hk ↦ ?_, fun h k ↦ ?_⟩
  · have hk0 := h k
    rw [prefixCommonAlloc_of_le Rc Rp hk] at hk0
    linarith
  · by_cases hk : k ≤ m
    · rw [prefixCommonAlloc_of_le Rc Rp hk]
      linarith [h k hk]
    · rw [prefixCommonAlloc_of_not_le Rc Rp hk]

/-- For the single-user prefix `m = ⟨0, NeZero.pos K⟩`, the water level is
`Rc + Rp ⟨0, NeZero.pos K⟩`. -/
@[grind =]
theorem waterLevel_zero [NeZero K] (Rc : ℝ) (Rp : Fin K → ℝ) :
    waterLevel Rc Rp ⟨0, NeZero.pos K⟩ = Rc + Rp ⟨0, NeZero.pos K⟩ := by
  have hfilter : Finset.univ.filter (· ≤ (⟨0, NeZero.pos K⟩ : Fin K)) =
      {⟨0, NeZero.pos K⟩} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hk ↦ Fin.ext (Nat.eq_zero_of_le_zero hk), fun hk ↦ by rw [hk]⟩
  rw [waterLevel, hfilter, Finset.sum_singleton]
  simp

/-- Whenever `0 ≤ Rc`, the single-user prefix `⟨0, NeZero.pos K⟩` is always valid. -/
theorem isValidPrefix_zero [NeZero K] {Rc : ℝ} (Rp : Fin K → ℝ) (hRc : 0 ≤ Rc) :
    IsValidPrefix Rc Rp ⟨0, NeZero.pos K⟩ := by
  intro k hk
  have hk0 : k = ⟨0, NeZero.pos K⟩ := Fin.ext (Nat.eq_zero_of_le_zero hk)
  rw [hk0, waterLevel_zero]
  linarith

/-- The finset of valid water-filling prefixes is nonempty whenever `0 ≤ Rc` and `[NeZero K]`. -/
theorem validPrefixFinset_nonempty [NeZero K] {Rc : ℝ} (Rp : Fin K → ℝ) (hRc : 0 ≤ Rc) :
    (Finset.univ.filter (IsValidPrefix Rc Rp)).Nonempty :=
  ⟨⟨0, NeZero.pos K⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isValidPrefix_zero Rp hRc⟩⟩

/-- Optimal active prefix index $k'^\star$ found by descending water-filling prefix search. -/
noncomputable def optPrefixIdx [NeZero K] (Rc : ℝ) (Rp : Fin K → ℝ) (hRc : 0 ≤ Rc) : Fin K :=
  (Finset.univ.filter (IsValidPrefix Rc Rp)).max' (validPrefixFinset_nonempty Rp hRc)

theorem optPrefixIdx_def [NeZero K] (Rc : ℝ) (Rp : Fin K → ℝ) (hRc : 0 ≤ Rc) :
    optPrefixIdx Rc Rp hRc =
      (Finset.univ.filter (IsValidPrefix Rc Rp)).max' (validPrefixFinset_nonempty Rp hRc) := by
  rfl

/-- The optimal prefix index `optPrefixIdx Rc Rp hRc` is always a valid prefix. -/
theorem isValidPrefix_optPrefixIdx [NeZero K] (Rc : ℝ) (Rp : Fin K → ℝ) (hRc : 0 ≤ Rc) :
    IsValidPrefix Rc Rp (optPrefixIdx Rc Rp hRc) :=
  (Finset.mem_filter.mp (Finset.max'_mem _ (validPrefixFinset_nonempty Rp hRc))).2

/-- Any valid prefix `m` is at most `optPrefixIdx Rc Rp hRc`. -/
theorem le_optPrefixIdx_of_isValidPrefix [NeZero K] {Rc : ℝ} {Rp : Fin K → ℝ}
    (hRc : 0 ≤ Rc) {m : Fin K} (hm : IsValidPrefix Rc Rp m) :
    m ≤ optPrefixIdx Rc Rp hRc :=
  Finset.le_max' _ m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩)

/-- Any prefix index strictly larger than `optPrefixIdx Rc Rp hRc` is not valid. -/
theorem not_isValidPrefix_of_optPrefixIdx_lt [NeZero K] {Rc : ℝ} {Rp : Fin K → ℝ}
    (hRc : 0 ≤ Rc) {m : Fin K} (hm : optPrefixIdx Rc Rp hRc < m) :
    ¬IsValidPrefix Rc Rp m :=
  fun hvalid ↦ not_le_of_gt hm (le_optPrefixIdx_of_isValidPrefix hRc hvalid)

/-- Closed-form water-filling optimal common stream rate allocation $\mathbf{c}^\star$ (sorted). -/
noncomputable def commonRateAlloc [NeZero K] (Rc : ℝ) (Rp : Fin K → ℝ) (hRc : 0 ≤ Rc) :
    Fin K → ℝ :=
  prefixCommonAlloc Rc Rp (optPrefixIdx Rc Rp hRc)

theorem commonRateAlloc_def [NeZero K] (Rc : ℝ) (Rp : Fin K → ℝ) (hRc : 0 ≤ Rc) :
    commonRateAlloc Rc Rp hRc = prefixCommonAlloc Rc Rp (optPrefixIdx Rc Rp hRc) := by
  rfl

/-- The water-filling allocation `commonRateAlloc Rc Rp hRc` is always feasible. -/
theorem isFeasibleCommonAlloc_commonRateAlloc [NeZero K] (Rc : ℝ) (Rp : Fin K → ℝ)
    (hRc : 0 ≤ Rc) :
    IsFeasibleCommonAlloc Rc (commonRateAlloc Rc Rp hRc) :=
  isFeasibleCommonAlloc_prefixCommonAlloc_iff.mpr (isValidPrefix_optPrefixIdx Rc Rp hRc)

@[simp]
theorem sum_commonRateAlloc [NeZero K] (Rc : ℝ) (Rp : Fin K → ℝ) (hRc : 0 ≤ Rc) :
    ∑ k : Fin K, commonRateAlloc Rc Rp hRc k = Rc :=
  sum_prefixCommonAlloc Rc Rp (optPrefixIdx Rc Rp hRc)

/-- For adjacent prefix indices `m, m' : Fin K` with `m'.val = m.val + 1`, the prefix finset
for `m'` is obtained by inserting `m'` into the prefix finset for `m`. -/
theorem filter_le_succ_eq_insert {m m' : Fin K} (h : m'.val = m.val + 1) :
    Finset.univ.filter (· ≤ m') = insert m' (Finset.univ.filter (· ≤ m)) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  rw [Fin.le_iff_val_le_val, Fin.le_iff_val_le_val, Fin.ext_iff, h]
  omega

/-- Adjacent-prefix recurrence for `waterLevel`: when `m'.val = m.val + 1`,
$(m + 2) \eta_{m'} = (m + 1) \eta_m + R_{\mathrm{p}, m'}$. -/
theorem mul_waterLevel_succ_eq (Rc : ℝ) (Rp : Fin K → ℝ) {m m' : Fin K}
    (h : m'.val = m.val + 1) :
    ((m.val + 2 : ℕ) : ℝ) * waterLevel Rc Rp m' =
      ((m.val + 1 : ℕ) : ℝ) * waterLevel Rc Rp m + Rp m' := by
  have hm'_not_mem : m' ∉ Finset.univ.filter (· ≤ m) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val, h]
    omega
  have hcard : ((m.val + 2 : ℕ) : ℝ) = ((m'.val + 1 : ℕ) : ℝ) := by
    exact_mod_cast congrArg (· + 1) h.symm
  rw [hcard, mul_waterLevel, mul_waterLevel, filter_le_succ_eq_insert h,
    Finset.sum_insert hm'_not_mem]
  ring

/-- Difference identity for adjacent prefix water levels: when `m'.val = m.val + 1`,
$\eta_{m'} - R_{\mathrm{p}, m'} = \frac{m + 1}{m + 2} (\eta_m - R_{\mathrm{p}, m'})$. -/
theorem waterLevel_succ_sub_eq_div_mul (Rc : ℝ) (Rp : Fin K → ℝ) {m m' : Fin K}
    (h : m'.val = m.val + 1) :
    waterLevel Rc Rp m' - Rp m' =
      (((m.val + 1 : ℕ) : ℝ) / ((m.val + 2 : ℕ) : ℝ)) * (waterLevel Rc Rp m - Rp m') := by
  have hpos : (0 : ℝ) < ((m.val + 2 : ℕ) : ℝ) := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hpos)]
  have hrec := mul_waterLevel_succ_eq Rc Rp h
  push_cast at hrec ⊢
  linarith

/-- Under `Monotone Rp`, for every inactive user `k > optPrefixIdx Rc Rp hRc`, the optimal prefix
water level is strictly smaller than `Rp k`. -/
theorem waterLevel_optPrefixIdx_lt_of_lt [NeZero K] {Rc : ℝ} {Rp : Fin K → ℝ}
    (hRc : 0 ≤ Rc) (hmono : Monotone Rp) {k : Fin K} (hk : optPrefixIdx Rc Rp hRc < k) :
    waterLevel Rc Rp (optPrefixIdx Rc Rp hRc) < Rp k := by
  set mstar := optPrefixIdx Rc Rp hRc
  have hk_val : mstar.val < k.val := Fin.lt_def.mp hk
  have hm'_lt : mstar.val + 1 < K := by
    have := k.isLt
    omega
  let m' : Fin K := ⟨mstar.val + 1, hm'_lt⟩
  have hmstar_lt_m' : mstar < m' := Fin.lt_def.mpr (Nat.lt_succ_self mstar.val)
  have hm'_le_k : m' ≤ k := Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hk_val)
  have hnot_valid : ¬IsValidPrefix Rc Rp m' :=
    not_isValidPrefix_of_optPrefixIdx_lt hRc hmstar_lt_m'
  rw [isValidPrefix_iff_le_waterLevel_of_monotone hmono] at hnot_valid
  have hlt_m' : waterLevel Rc Rp m' < Rp m' := lt_of_not_ge hnot_valid
  have hdiff := waterLevel_succ_sub_eq_div_mul Rc Rp (m := mstar) (m' := m') rfl
  have hfrac_pos : (0 : ℝ) < (((mstar.val + 1 : ℕ) : ℝ) / ((mstar.val + 2 : ℕ) : ℝ)) := by
    positivity
  have hlt_mstar : waterLevel Rc Rp mstar < Rp m' := by
    by_contra hge
    have hnonneg : 0 ≤ waterLevel Rc Rp m' - Rp m' := by
      rw [hdiff]
      exact mul_nonneg (le_of_lt hfrac_pos) (sub_nonneg.mpr (not_lt.mp hge))
    linarith
  exact lt_of_lt_of_le hlt_mstar (hmono hm'_le_k)

/-- Under `Monotone Rp`, every user's total rate under `commonRateAlloc Rc Rp hRc` is at least the
optimal prefix water level `waterLevel Rc Rp (optPrefixIdx Rc Rp hRc)`. -/
theorem waterLevel_optPrefixIdx_le_commonRateAlloc_add [NeZero K] {Rc : ℝ} {Rp : Fin K → ℝ}
    (hRc : 0 ≤ Rc) (hmono : Monotone Rp) (k : Fin K) :
    waterLevel Rc Rp (optPrefixIdx Rc Rp hRc) ≤ commonRateAlloc Rc Rp hRc k + Rp k := by
  by_cases hk : k ≤ optPrefixIdx Rc Rp hRc
  · rw [commonRateAlloc, prefixCommonAlloc_add_eq_waterLevel Rc Rp hk]
  · rw [commonRateAlloc, prefixCommonAlloc_of_not_le Rc Rp hk, zero_add]
    exact le_of_lt (waterLevel_optPrefixIdx_lt_of_lt hRc hmono (not_le.mp hk))

/-- Under `Monotone Rp`, the MMF objective value achieved by `commonRateAlloc Rc Rp hRc` equals
the optimal prefix water level `waterLevel Rc Rp (optPrefixIdx Rc Rp hRc)`. -/
@[simp, grind =]
theorem mmfObj_commonRateAlloc_eq_waterLevel [NeZero K] {Rc : ℝ} {Rp : Fin K → ℝ}
    (hRc : 0 ≤ Rc) (hmono : Monotone Rp) :
    mmfObj Rp (commonRateAlloc Rc Rp hRc) = waterLevel Rc Rp (optPrefixIdx Rc Rp hRc) := by
  apply le_antisymm
  · have hle := mmfObj_le Rp (commonRateAlloc Rc Rp hRc) (optPrefixIdx Rc Rp hRc)
    rwa [commonRateAlloc, prefixCommonAlloc_add_eq_waterLevel Rc Rp le_rfl] at hle
  · rw [le_mmfObj_iff]
    exact waterLevel_optPrefixIdx_le_commonRateAlloc_add hRc hmono

/-- For any feasible common rate allocation `c` (`IsFeasibleCommonAlloc Rc c`) and any prefix index
`m : Fin K`, the MMF objective `mmfObj Rp c` is bounded above by `waterLevel Rc Rp m`. -/
theorem mmfObj_le_waterLevel_of_isFeasibleCommonAlloc [NeZero K] {Rc : ℝ} {Rp c : Fin K → ℝ}
    (hc : IsFeasibleCommonAlloc Rc c) (m : Fin K) :
    mmfObj Rp c ≤ waterLevel Rc Rp m := by
  have hpos : (0 : ℝ) < ((m.val + 1 : ℕ) : ℝ) := by positivity
  have hsum_c : ∑ k ∈ Finset.univ.filter (· ≤ m), c k ≤ Rc := by
    rw [← hc.sum_eq]
    exact Finset.sum_le_univ_sum_of_nonneg hc.nonneg
  rw [waterLevel, le_div_iff₀' hpos]
  calc
    ((m.val + 1 : ℕ) : ℝ) * mmfObj Rp c
      = ∑ _k ∈ Finset.univ.filter (· ≤ m), mmfObj Rp c := by
        rw [Finset.sum_const, card_filter_le, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.univ.filter (· ≤ m), (c k + Rp k) :=
        Finset.sum_le_sum fun k _ ↦ mmfObj_le Rp c k
    _ = (∑ k ∈ Finset.univ.filter (· ≤ m), c k) +
          ∑ k ∈ Finset.univ.filter (· ≤ m), Rp k := Finset.sum_add_distrib
    _ ≤ Rc + ∑ k ∈ Finset.univ.filter (· ≤ m), Rp k := by linarith

/-- Proposition 2: under `Monotone Rp` and `0 ≤ Rc`, the closed-form
water-filling allocation `commonRateAlloc Rc Rp hRc` globally maximizes `mmfObj Rp c`. -/
theorem c_opt_prop [NeZero K] {Rc : ℝ} {Rp c : Fin K → ℝ}
    (hRc : 0 ≤ Rc) (hmono : Monotone Rp) (hc : IsFeasibleCommonAlloc Rc c) :
    mmfObj Rp c ≤ mmfObj Rp (commonRateAlloc Rc Rp hRc) := by
  rw [mmfObj_commonRateAlloc_eq_waterLevel hRc hmono]
  exact mmfObj_le_waterLevel_of_isFeasibleCommonAlloc hc (optPrefixIdx Rc Rp hRc)

/-- Appendix B Lemma 2: under `0 ≤ Rc`, any feasible
allocation `c` attaining `mmfObj Rp c = waterLevel Rc Rp (optPrefixIdx Rc Rp hRc)` equalizes
active user rates at `waterLevel Rc Rp mstar`, sets inactive rates to `0`, and equals
`commonRateAlloc Rc Rp hRc`. -/
theorem common_allocation_lemma [NeZero K] {Rc : ℝ} {Rp c : Fin K → ℝ}
    (hRc : 0 ≤ Rc) (hc : IsFeasibleCommonAlloc Rc c)
    (hopt : mmfObj Rp c = waterLevel Rc Rp (optPrefixIdx Rc Rp hRc)) :
    (∀ k ≤ optPrefixIdx Rc Rp hRc,
      c k + Rp k = waterLevel Rc Rp (optPrefixIdx Rc Rp hRc)) ∧
    (∀ k : Fin K, ¬k ≤ optPrefixIdx Rc Rp hRc → c k = 0) ∧
    c = commonRateAlloc Rc Rp hRc := by
  set mstar := optPrefixIdx Rc Rp hRc
  set S := Finset.univ.filter (· ≤ mstar)
  have hsum_le : ∑ k ∈ S, c k ≤ Rc := by
    rw [← hc.sum_eq]
    exact Finset.sum_le_univ_sum_of_nonneg hc.nonneg
  have hchain : ((mstar.val + 1 : ℕ) : ℝ) * mmfObj Rp c ≤
      (∑ k ∈ S, c k) + ∑ k ∈ S, Rp k := by
    calc
      ((mstar.val + 1 : ℕ) : ℝ) * mmfObj Rp c
        = ∑ _k ∈ S, mmfObj Rp c := by
          rw [Finset.sum_const, card_filter_le, nsmul_eq_mul]
      _ ≤ ∑ k ∈ S, (c k + Rp k) := Finset.sum_le_sum fun k _ ↦ mmfObj_le Rp c k
      _ = (∑ k ∈ S, c k) + ∑ k ∈ S, Rp k := Finset.sum_add_distrib
  have hmul_eq : ((mstar.val + 1 : ℕ) : ℝ) * mmfObj Rp c =
      Rc + ∑ k ∈ S, Rp k := by
    rw [hopt, mul_waterLevel]
  have hsum_c_eq : ∑ k ∈ S, c k = Rc := by
    linarith
  have hsum_rate_eq : ∑ k ∈ S, ((c k + Rp k) - mmfObj Rp c) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, card_filter_le,
      nsmul_eq_mul, hsum_c_eq, hmul_eq, sub_self]
  have hactive : ∀ k ≤ mstar, c k + Rp k = waterLevel Rc Rp mstar := by
    intro k hk
    have hk_mem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      sub_nonneg.mpr (mmfObj_le Rp c j)).mp hsum_rate_eq k hk_mem
    linarith
  have hcompl_sum : ∑ k ∈ Sᶜ, c k = 0 := by
    have hsplit := Finset.sum_add_sum_compl S c
    linarith [hc.sum_eq]
  have hinactive : ∀ k : Fin K, ¬k ≤ mstar → c k = 0 := by
    intro k hk
    have hk_mem : k ∈ Sᶜ := Finset.mem_compl.mpr
      (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact hk)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hc.nonneg j).mp hcompl_sum k hk_mem
  refine ⟨hactive, hinactive, ?_⟩
  ext k
  rw [commonRateAlloc, prefixCommonAlloc]
  split_ifs with hk
  · linarith [hactive k hk]
  · exact hinactive k hk

/-! ### Unsorted Private Rates Generalization and Concrete 3-User Witness -/

/-- Closed-form water-filling optimal common rate allocation for arbitrary (possibly unsorted)
private rates `Rp : Fin K → ℝ`, obtained by sorting `Rp` via `Tuple.sort Rp` and pulling back
along `(Tuple.sort Rp).symm`. -/
noncomputable def commonRateAllocGeneral [NeZero K] (Rc : ℝ) (Rp : Fin K → ℝ) (hRc : 0 ≤ Rc) :
    Fin K → ℝ :=
  fun k ↦ commonRateAlloc Rc (Rp ∘ Tuple.sort Rp) hRc ((Tuple.sort Rp).symm k)

theorem commonRateAllocGeneral_def [NeZero K] (Rc : ℝ) (Rp : Fin K → ℝ) (hRc : 0 ≤ Rc) :
    commonRateAllocGeneral Rc Rp hRc =
      fun k ↦ commonRateAlloc Rc (Rp ∘ Tuple.sort Rp) hRc ((Tuple.sort Rp).symm k) := by
  rfl

/-- Pullback of `IsFeasibleCommonAlloc` along any permutation `σ : Equiv.Perm (Fin K)`. -/
theorem isFeasibleCommonAlloc_comp_perm {Rc : ℝ} {c : Fin K → ℝ} (σ : Equiv.Perm (Fin K))
    (hc : IsFeasibleCommonAlloc Rc c) :
    IsFeasibleCommonAlloc Rc (fun i ↦ c (σ i)) := by
  rw [isFeasibleCommonAlloc_iff]
  refine ⟨fun i ↦ hc.nonneg (σ i), ?_⟩
  simpa using (Equiv.sum_comp σ c).trans hc.sum_eq

/-- Permutation invariance of `mmfObj`: for any `σ : Equiv.Perm (Fin K)`,
`mmfObj (Rp ∘ σ) (fun i ↦ c (σ i)) = mmfObj Rp c`. -/
theorem mmfObj_comp_perm [NeZero K] (Rp c : Fin K → ℝ) (σ : Equiv.Perm (Fin K)) :
    mmfObj (Rp ∘ σ) (fun i ↦ c (σ i)) = mmfObj Rp c := by
  apply le_antisymm
  · rw [le_mmfObj_iff]
    intro k
    have hle := mmfObj_le (Rp ∘ σ) (fun i ↦ c (σ i)) (σ.symm k)
    simpa [Function.comp_apply] using hle
  · rw [le_mmfObj_iff]
    intro i
    exact mmfObj_le Rp c (σ i)

/-- For any unsorted `Rp : Fin K → ℝ` and `0 ≤ Rc`, `commonRateAllocGeneral Rc Rp hRc`
is feasible. -/
theorem isFeasibleCommonAlloc_commonRateAllocGeneral [NeZero K] (Rc : ℝ) (Rp : Fin K → ℝ)
    (hRc : 0 ≤ Rc) :
    IsFeasibleCommonAlloc Rc (commonRateAllocGeneral Rc Rp hRc) := by
  have hfeas := isFeasibleCommonAlloc_commonRateAlloc Rc (Rp ∘ Tuple.sort Rp) hRc
  simpa [commonRateAllocGeneral] using
    isFeasibleCommonAlloc_comp_perm (Tuple.sort Rp).symm hfeas

/-- Global MMF optimality (`c_opt_prop`) for arbitrary (unsorted) private rates `Rp : Fin K → ℝ`. -/
theorem c_opt_prop_general [NeZero K] {Rc : ℝ} {Rp c : Fin K → ℝ}
    (hRc : 0 ≤ Rc) (hc : IsFeasibleCommonAlloc Rc c) :
    mmfObj Rp c ≤ mmfObj Rp (commonRateAllocGeneral Rc Rp hRc) := by
  set σ := Tuple.sort Rp
  have hmono : Monotone (Rp ∘ σ) := Tuple.monotone_sort Rp
  have hc' : IsFeasibleCommonAlloc Rc (fun i ↦ c (σ i)) :=
    isFeasibleCommonAlloc_comp_perm σ hc
  have hopt := c_opt_prop hRc hmono hc'
  have heq_c : mmfObj (Rp ∘ σ) (fun i ↦ c (σ i)) = mmfObj Rp c := mmfObj_comp_perm Rp c σ
  have heq_gen : mmfObj (Rp ∘ σ) (commonRateAlloc Rc (Rp ∘ σ) hRc) =
      mmfObj Rp (commonRateAllocGeneral Rc Rp hRc) := by
    have hcomp : commonRateAlloc Rc (Rp ∘ σ) hRc =
        fun i ↦ commonRateAllocGeneral Rc Rp hRc (σ i) := by
      ext i
      simp [commonRateAllocGeneral, σ]
    rw [hcomp]
    exact mmfObj_comp_perm Rp (commonRateAllocGeneral Rc Rp hRc) σ
  linarith

/-- Active-set equalization and uniqueness (`common_allocation_lemma`) for arbitrary unsorted
private rates `Rp : Fin K → ℝ`. -/
theorem common_allocation_lemma_general [NeZero K] {Rc : ℝ} {Rp c : Fin K → ℝ}
    (hRc : 0 ≤ Rc) (hc : IsFeasibleCommonAlloc Rc c)
    (hopt : mmfObj Rp c = mmfObj Rp (commonRateAllocGeneral Rc Rp hRc)) :
    (∀ k : Fin K, (Tuple.sort Rp).symm k ≤ optPrefixIdx Rc (Rp ∘ Tuple.sort Rp) hRc →
      c k + Rp k = waterLevel Rc (Rp ∘ Tuple.sort Rp)
        (optPrefixIdx Rc (Rp ∘ Tuple.sort Rp) hRc)) ∧
    (∀ k : Fin K, ¬(Tuple.sort Rp).symm k ≤ optPrefixIdx Rc (Rp ∘ Tuple.sort Rp) hRc →
      c k = 0) ∧
    c = commonRateAllocGeneral Rc Rp hRc := by
  set σ := Tuple.sort Rp
  have hmono : Monotone (Rp ∘ σ) := Tuple.monotone_sort Rp
  have hc' : IsFeasibleCommonAlloc Rc (fun i ↦ c (σ i)) :=
    isFeasibleCommonAlloc_comp_perm σ hc
  have hgen_eq : mmfObj Rp (commonRateAllocGeneral Rc Rp hRc) =
      waterLevel Rc (Rp ∘ σ) (optPrefixIdx Rc (Rp ∘ σ) hRc) := by
    have hcomp : commonRateAlloc Rc (Rp ∘ σ) hRc =
        fun i ↦ commonRateAllocGeneral Rc Rp hRc (σ i) := by
      ext i
      simp [commonRateAllocGeneral, σ]
    rw [← mmfObj_comp_perm Rp (commonRateAllocGeneral Rc Rp hRc) σ, ← hcomp,
      mmfObj_commonRateAlloc_eq_waterLevel hRc hmono]
  have hopt' : mmfObj (Rp ∘ σ) (fun i ↦ c (σ i)) =
      waterLevel Rc (Rp ∘ σ) (optPrefixIdx Rc (Rp ∘ σ) hRc) := by
    rw [mmfObj_comp_perm Rp c σ, hopt, hgen_eq]
  rcases common_allocation_lemma hRc hc' hopt' with ⟨hact, hinact, heq⟩
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, ?_⟩
  · simpa [σ] using hact (σ.symm k) hk
  · simpa [σ] using hinact (σ.symm k) hk
  · ext k
    have hk_eq := congrFun heq (σ.symm k)
    simpa [commonRateAllocGeneral, σ] using hk_eq

/-- When `Monotone Rp`, `commonRateAllocGeneral Rc Rp hRc` coincides with
`commonRateAlloc Rc Rp hRc`. -/
theorem commonRateAllocGeneral_eq_of_monotone [NeZero K] (Rc : ℝ) {Rp : Fin K → ℝ}
    (hRc : 0 ≤ Rc) (hmono : Monotone Rp) :
    commonRateAllocGeneral Rc Rp hRc = commonRateAlloc Rc Rp hRc := by
  have hsort : Tuple.sort Rp = Equiv.refl (Fin K) :=
    (Tuple.sort_eq_refl_iff_monotone).mpr hmono
  ext k
  simp [commonRateAllocGeneral, hsort]

/-- Non-vacuity witness for Proposition 2: with $K = 3$ users having sorted
private rates $R_{\mathrm{p}} = (1, 2, 5)$ and common rate $R_{\mathrm{c}} = 3$, the optimal
active prefix is $k'^\star = 1$ (2 active users) with water level $\eta^\star = 3$, optimal
allocation $\mathbf{c}^\star = (2, 1, 0)$, and user 2 receiving $C_2^\star = 0$ because
$R_{\mathrm{p}, 2} = 5 > 3$. -/
theorem c_opt_prop_witness :
    let Rp : Fin 3 → ℝ := ![1, 2, 5]
    let hRc : (0 : ℝ) ≤ 3 := by norm_num
    optPrefixIdx 3 Rp hRc = 1 ∧
      commonRateAlloc 3 Rp hRc = ![2, 1, 0] ∧
      mmfObj Rp (commonRateAlloc 3 Rp hRc) = 3 := by
  intro Rp hRc
  have hmono : Monotone Rp := Fin.monotone_iff_le_succ.mpr fun i ↦ by
    fin_cases i <;> norm_num [Rp]
  have hw0 : waterLevel 3 Rp (0 : Fin 3) = 4 := by
    change waterLevel 3 Rp ⟨0, NeZero.pos 3⟩ = 4
    rw [waterLevel_zero]
    norm_num [Rp]
  have hw1 : waterLevel 3 Rp 1 = 3 := by
    have hrec := mul_waterLevel_succ_eq 3 Rp (m := (0 : Fin 3)) (m' := (1 : Fin 3)) rfl
    rw [hw0] at hrec
    norm_num [Rp] at hrec
    linarith
  have hw2 : waterLevel 3 Rp 2 = 11 / 3 := by
    have hrec := mul_waterLevel_succ_eq 3 Rp (m := (1 : Fin 3)) (m' := (2 : Fin 3)) rfl
    rw [hw1] at hrec
    norm_num [Rp] at hrec
    linarith
  have hv1 : IsValidPrefix 3 Rp 1 := by
    rw [isValidPrefix_iff_le_waterLevel_of_monotone hmono, hw1]
    norm_num [Rp]
  have hnv2 : ¬IsValidPrefix 3 Rp 2 := by
    rw [isValidPrefix_iff_le_waterLevel_of_monotone hmono, hw2]
    norm_num [Rp]
  have hmstar : optPrefixIdx 3 Rp hRc = 1 := by
    apply le_antisymm
    · by_contra hgt
      have hm2 : optPrefixIdx 3 Rp hRc = 2 := by omega
      exact hnv2 (hm2 ▸ isValidPrefix_optPrefixIdx 3 Rp hRc)
    · exact le_optPrefixIdx_of_isValidPrefix hRc hv1
  refine ⟨hmstar, ?_, ?_⟩
  · ext k
    rw [commonRateAlloc, hmstar]
    fin_cases k <;> simp [prefixCommonAlloc, hw1, Rp] <;> norm_num
  · rw [mmfObj_commonRateAlloc_eq_waterLevel hRc hmono, hmstar, hw1]

/-! ### Log-Sum-Exp Smooth Approximation ($\mathcal{P}_6$, Eq. (29) Counterexample & Repair) -/

/-- Point-wise minimum $\min_{1 \le i \le L} f_i$ of a finite vector `f : Fin L → ℝ`. -/
def pointwiseMin [NeZero L] (f : Fin L → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty f

theorem pointwiseMin_def [NeZero L] (f : Fin L → ℝ) :
    pointwiseMin f = Finset.univ.inf' Finset.univ_nonempty f := by
  rfl

/-- `pointwiseMin f` is a lower bound for every component `f i`. -/
theorem pointwiseMin_le [NeZero L] (f : Fin L → ℝ) (i : Fin L) :
    pointwiseMin f ≤ f i :=
  Finset.inf'_le f (Finset.mem_univ i)

@[simp, grind =]
theorem le_pointwiseMin_iff [NeZero L] {f : Fin L → ℝ} {c : ℝ} :
    c ≤ pointwiseMin f ↔ ∀ i : Fin L, c ≤ f i := by
  simp [pointwiseMin]

/-- There exists an index `i : Fin L` attaining `f i = pointwiseMin f`. -/
theorem exists_eq_pointwiseMin [NeZero L] (f : Fin L → ℝ) :
    ∃ i : Fin L, f i = pointwiseMin f := by
  rcases Finset.exists_mem_eq_inf' Finset.univ_nonempty f with ⟨i, _, hi⟩
  exact ⟨i, hi.symm⟩

/-- Log-sum-exp smooth approximation $\frac{1}{\gamma} \log \sum_{i=1}^L \exp(\gamma f_i)$ of the
point-wise minimum with smoothing parameter `γ`. -/
noncomputable def lseMinApprox (γ : ℝ) (f : Fin L → ℝ) : ℝ :=
  (1 / γ) * Real.log (∑ i : Fin L, Real.exp (γ * f i))

theorem lseMinApprox_def (γ : ℝ) (f : Fin L → ℝ) :
    lseMinApprox γ f = (1 / γ) * Real.log (∑ i : Fin L, Real.exp (γ * f i)) := by
  rfl

/-- Canonical bridge identifying `lseMinApprox γ f` with `Finset.univ.softmin (-γ) f` from
`PaperLib.Analysis.GibbsMeasuresAs.LogSumExp`. -/
theorem lseMinApprox_eq_softmin (γ : ℝ) (f : Fin L → ℝ) :
    lseMinApprox γ f = (Finset.univ : Finset (Fin L)).softmin (-γ) f := by
  rw [lseMinApprox_def, Finset.softmin_def, Finset.logSumExp_def]
  simp only [neg_mul, neg_neg]
  ring

/-- Sharp repaired Eq. (29) gap bounds between the point-wise minimum and its log-sum-exp
approximation for $\gamma < 0$, derived from `Finset.softmin_le_inf'` and
`Finset.inf'_sub_log_card_div_le_softmin`:
$$0 \le \min_{1 \le i \le L} f_i - \frac{1}{\gamma}\log\sum_{i=1}^L \exp(\gamma f_i)
  \le -\frac{1}{\gamma}\log L.$$ -/
theorem lseMinApprox_gap_bounds [NeZero L] (f : Fin L → ℝ) {γ : ℝ} (hγ : γ < 0) :
    0 ≤ pointwiseMin f - lseMinApprox γ f ∧
      pointwiseMin f - lseMinApprox γ f ≤ -(1 / γ) * Real.log (L : ℝ) := by
  have hpos : 0 < -γ := neg_pos.mpr hγ
  rw [lseMinApprox_eq_softmin, pointwiseMin_def]
  have hup := (Finset.univ : Finset (Fin L)).softmin_le_inf' Finset.univ_nonempty hpos f
  have hlo := (Finset.univ : Finset (Fin L)).inf'_sub_log_card_div_le_softmin
    Finset.univ_nonempty hpos f
  simp only [Finset.card_univ, Fintype.card_fin] at hlo
  refine ⟨sub_nonneg.mpr hup, ?_⟩
  have heq : Real.log (L : ℝ) / (-γ) = -(1 / γ) * Real.log (L : ℝ) := by ring
  linarith

/-- Absolute-value form of the log-sum-exp approximation upper bound for $\gamma < 0$:
$$\min_{1 \le i \le L} f_i - \frac{1}{\gamma}\log\sum_{i=1}^L \exp(\gamma f_i)
  \le \frac{1}{|\gamma|}\log L.$$ -/
theorem lseMinApprox_gap_le_abs [NeZero L] (f : Fin L → ℝ) {γ : ℝ} (hγ : γ < 0) :
    pointwiseMin f - lseMinApprox γ f ≤ (1 / |γ|) * Real.log (L : ℝ) := by
  rw [abs_of_neg hγ, one_div_neg_eq_neg_one_div]
  exact (lseMinApprox_gap_bounds f hγ).2

/-- On any constant vector `fun _ : Fin L ↦ c` with `γ ≠ 0`, the gap between `pointwiseMin` and
`lseMinApprox` attains `-(1 / γ) * Real.log (L : ℝ)` with exact equality. -/
theorem pointwiseMin_sub_lseMinApprox_const [NeZero L] {γ : ℝ} (hγ : γ ≠ 0) (c : ℝ) :
    pointwiseMin (fun _ : Fin L ↦ c) - lseMinApprox γ (fun _ : Fin L ↦ c) =
      -(1 / γ) * Real.log (L : ℝ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hmin : pointwiseMin (fun _ : Fin L ↦ c) = c := by simp [pointwiseMin]
  have hlse : lseMinApprox γ (fun _ : Fin L ↦ c) = (1 / γ) * Real.log (L : ℝ) + c := by
    rw [lseMinApprox]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Real.log_mul (ne_of_gt hL_pos) (ne_of_gt (Real.exp_pos _)), Real.log_exp, mul_add]
    congr 1
    field_simp
  rw [hmin, hlse]
  ring

/-- Case-1 counterexample refuting the sign-inverted upper bound in `main.tex:446` (Eq. (29)): for
$L = 2$, $f = 0$, and $\gamma = -1 < 0$, the printed inequality
$\min_i f_i - \frac{1}{\gamma}\log\sum_i \exp(\gamma f_i) \le \frac{1}{\gamma}\log L$ fails
because the left-hand side equals $\log 2 > 0$ whereas the right-hand side equals $-\log 2 < 0$. -/
theorem lseMinApprox_printed_upper_bound_counterexample :
    ¬(pointwiseMin (0 : Fin 2 → ℝ) - lseMinApprox (-1) (0 : Fin 2 → ℝ) ≤
      (1 / (-1 : ℝ)) * Real.log (2 : ℝ)) := by
  have hval : pointwiseMin (0 : Fin 2 → ℝ) - lseMinApprox (-1) (0 : Fin 2 → ℝ) =
      Real.log (2 : ℝ) := by
    have h := pointwiseMin_sub_lseMinApprox_const (L := 2) (by norm_num : (-1 : ℝ) ≠ 0) 0
    change pointwiseMin (fun _ : Fin 2 ↦ (0 : ℝ)) -
        lseMinApprox (-1) (fun _ : Fin 2 ↦ (0 : ℝ)) = Real.log (2 : ℝ)
    simpa using h
  rw [hval]
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  linarith

/-! ### MMF Log-Sum-Exp Subgradient (Eqs. (30)–(31)) & Clarke Subdifferential -/

/-- Softmax weight $\frac{\exp(\gamma R_k)}{\sum_{j \in \mathcal{K}} \exp(\gamma R_j)}$ of user `k`
in the subgradient of the log-sum-exp MMF objective. -/
noncomputable def lseSoftmaxWeight (γ : ℝ) (R : Fin K → ℝ) (k : Fin K) : ℝ :=
  Real.exp (γ * R k) / ∑ j : Fin K, Real.exp (γ * R j)

theorem lseSoftmaxWeight_def (γ : ℝ) (R : Fin K → ℝ) (k : Fin K) :
    lseSoftmaxWeight γ R k = Real.exp (γ * R k) / ∑ j : Fin K, Real.exp (γ * R j) := by
  rfl

/-- Bridge expressing `lseSoftmaxWeight γ R k` as `Finset.univ.softmax (fun j ↦ γ * R j) k`. -/
theorem lseSoftmaxWeight_eq_softmax (γ : ℝ) (R : Fin K → ℝ) (k : Fin K) :
    lseSoftmaxWeight γ R k = (Finset.univ : Finset (Fin K)).softmax (fun j ↦ γ * R j) k := by
  rfl

/-- Every softmax weight in the MMF log-sum-exp subgradient is strictly positive when
`[NeZero K]`. -/
theorem lseSoftmaxWeight_pos [NeZero K] (γ : ℝ) (R : Fin K → ℝ) (k : Fin K) :
    0 < lseSoftmaxWeight γ R k :=
  Finset.softmax_pos Finset.univ_nonempty (fun j ↦ γ * R j) k

@[simp]
theorem sum_lseSoftmaxWeight [NeZero K] (γ : ℝ) (R : Fin K → ℝ) :
    ∑ k : Fin K, lseSoftmaxWeight γ R k = 1 :=
  Finset.sum_softmax Finset.univ_nonempty (fun j ↦ γ * R j)

/-- Clarke subgradient
$g(R_k(\mathbf{P}; \mathbf{c})) = c_k \nabla_{\mathbf{P}} R_{\mathrm{c}, k^\circ} +
\nabla_{\mathbf{P}} R_{\mathrm{p}, k}$ of user `k`'s rate with respect to `P`, where `kCirc` is
an active bottleneck user attaining `RcUser kCirc P = Rc P`. -/
def userRateSubgradient [AddCommMonoid V] [Module ℝ V]
    (c : Fin K → ℝ) (kCirc : Fin K) (gradRc gradRp : Fin K → V) (k : Fin K) : V :=
  c k • gradRc kCirc + gradRp k

theorem userRateSubgradient_def [AddCommMonoid V] [Module ℝ V]
    (c : Fin K → ℝ) (kCirc : Fin K) (gradRc gradRp : Fin K → V) (k : Fin K) :
    userRateSubgradient c kCirc gradRc gradRp k = c k • gradRc kCirc + gradRp k := by
  rfl

/-- Softmax-weighted Clarke subgradient
$g(R_{\mathrm{max\text{-}min}}) =
\frac{\sum_{k \in \mathcal{K}} \exp(\gamma R_k) g(R_k)}{\sum_{k \in \mathcal{K}} \exp(\gamma R_k)}$
of the log-sum-exp MMF objective (Eqs. (30)–(31)). -/
noncomputable def mmfLSESubgradient [AddCommMonoid V] [Module ℝ V]
    (γ : ℝ) (R c : Fin K → ℝ) (kCirc : Fin K) (gradRc gradRp : Fin K → V) : V :=
  ∑ k : Fin K, lseSoftmaxWeight γ R k • userRateSubgradient c kCirc gradRc gradRp k

theorem mmfLSESubgradient_def [AddCommMonoid V] [Module ℝ V]
    (γ : ℝ) (R c : Fin K → ℝ) (kCirc : Fin K) (gradRc gradRp : Fin K → V) :
    mmfLSESubgradient γ R c kCirc gradRc gradRp =
      ∑ k : Fin K, lseSoftmaxWeight γ R k • userRateSubgradient c kCirc gradRc gradRp k := by
  rfl

/-- If every user's common-rate and private-rate gradients lie in a submodule `W`, then
`mmfLSESubgradient` also lies in `W`. -/
theorem mmfLSESubgradient_mem [AddCommMonoid V] [Module ℝ V]
    {γ : ℝ} {R c : Fin K → ℝ} {kCirc : Fin K} {gradRc gradRp : Fin K → V}
    {W : Submodule ℝ V} (hRc : ∀ k : Fin K, gradRc k ∈ W) (hRp : ∀ k : Fin K, gradRp k ∈ W) :
    mmfLSESubgradient γ R c kCirc gradRc gradRp ∈ W :=
  W.sum_mem fun k _ ↦ W.smul_mem (lseSoftmaxWeight γ R k)
    (W.add_mem (W.smul_mem (c k) (hRc kCirc)) (hRp k))

/-- Monotonicity of `lseMinApprox γ` for `γ < 0`: if `u k ≤ v k` for all `k`, then
`lseMinApprox γ u ≤ lseMinApprox γ v`. -/
theorem lseMinApprox_mono [NeZero K] {γ : ℝ} (hγ : γ < 0) {u v : Fin K → ℝ}
    (huv : ∀ k : Fin K, u k ≤ v k) :
    lseMinApprox γ u ≤ lseMinApprox γ v := by
  have hinv_neg : 1 / γ ≤ 0 := le_of_lt (one_div_neg.mpr hγ)
  rw [lseMinApprox_def, lseMinApprox_def]
  refine mul_le_mul_of_nonpos_left ?_ hinv_neg
  exact Finset.logSumExp_mono Finset.univ_nonempty fun k _ ↦
    mul_le_mul_of_nonpos_left (huv k) (le_of_lt hγ)

/-- Strict Fréchet derivative of `fun P ↦ lseMinApprox γ (fun k ↦ f k P)` whenever `γ ≠ 0` and
each component `f k : H → ℝ` has strict Fréchet derivative `f' k : H →L[ℝ] ℝ` at `P`. -/
theorem hasStrictFDerivAt_lseMinApprox [NeZero K] {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {γ : ℝ} (hγ : γ ≠ 0)
    {f : Fin K → H → ℝ} {f' : Fin K → H →L[ℝ] ℝ} {P : H}
    (hf : ∀ k : Fin K, HasStrictFDerivAt (f k) (f' k) P) :
    HasStrictFDerivAt (fun Q ↦ lseMinApprox γ (fun k ↦ f k Q))
      (∑ k : Fin K, lseSoftmaxWeight γ (fun j ↦ f j P) k • f' k) P := by
  set S : ℝ := ∑ j : Fin K, Real.exp (γ * f j P)
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun j _ ↦ Real.exp_pos (γ * f j P)) Finset.univ_nonempty
  have hexp : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      HasStrictFDerivAt (fun Q ↦ Real.exp (γ * f k Q))
        ((γ * Real.exp (γ * f k P)) • f' k) P := by
    intro k _
    have hmul : HasStrictFDerivAt (fun Q ↦ γ * f k Q) (γ • f' k) P := (hf k).const_mul γ
    convert hmul.exp using 1
    rw [smul_smul, mul_comm]
  have hsum : HasStrictFDerivAt (fun Q ↦ ∑ k : Fin K, Real.exp (γ * f k Q))
      (∑ k : Fin K, (γ * Real.exp (γ * f k P)) • f' k) P := by
    simpa [Finset.sum_fn] using HasStrictFDerivAt.sum hexp
  have hlog : HasStrictFDerivAt (fun Q ↦ Real.log (∑ k : Fin K, Real.exp (γ * f k Q)))
      (S⁻¹ • ∑ k : Fin K, (γ * Real.exp (γ * f k P)) • f' k) P :=
    hsum.log hS_pos.ne'
  have hconst := hlog.const_mul (1 / γ)
  have hderiv_eq : ((1 / γ) • (S⁻¹ • ∑ k : Fin K, (γ * Real.exp (γ * f k P)) • f' k)) =
      ∑ k : Fin K, lseSoftmaxWeight γ (fun j ↦ f j P) k • f' k := by
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul, smul_smul, lseSoftmaxWeight_def]
    congr 1
    dsimp only [S]
    field_simp
  rw [hderiv_eq] at hconst
  exact hconst

/-- Fréchet derivative of `fun P ↦ lseMinApprox γ (fun k ↦ f k P)` whenever `γ ≠ 0` and each
component `f k : H → ℝ` has Fréchet derivative `f' k : H →L[ℝ] ℝ` at `P`. -/
theorem hasFDerivAt_lseMinApprox [NeZero K] {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {γ : ℝ} (hγ : γ ≠ 0)
    {f : Fin K → H → ℝ} {f' : Fin K → H →L[ℝ] ℝ} {P : H}
    (hf : ∀ k : Fin K, HasFDerivAt (f k) (f' k) P) :
    HasFDerivAt (fun Q ↦ lseMinApprox γ (fun k ↦ f k Q))
      (∑ k : Fin K, lseSoftmaxWeight γ (fun j ↦ f j P) k • f' k) P := by
  set S : ℝ := ∑ j : Fin K, Real.exp (γ * f j P)
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun j _ ↦ Real.exp_pos (γ * f j P)) Finset.univ_nonempty
  have hexp : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      HasFDerivAt (fun Q ↦ Real.exp (γ * f k Q))
        ((γ * Real.exp (γ * f k P)) • f' k) P := by
    intro k _
    have hmul : HasFDerivAt (fun Q ↦ γ * f k Q) (γ • f' k) P := (hf k).const_mul γ
    convert hmul.exp using 1
    rw [smul_smul, mul_comm]
  have hsum : HasFDerivAt (fun Q ↦ ∑ k : Fin K, Real.exp (γ * f k Q))
      (∑ k : Fin K, (γ * Real.exp (γ * f k P)) • f' k) P := by
    simpa [Finset.sum_fn] using HasFDerivAt.sum hexp
  have hlog : HasFDerivAt (fun Q ↦ Real.log (∑ k : Fin K, Real.exp (γ * f k Q)))
      (S⁻¹ • ∑ k : Fin K, (γ * Real.exp (γ * f k P)) • f' k) P :=
    hsum.log hS_pos.ne'
  have hconst := hlog.const_mul (1 / γ)
  have hderiv_eq : ((1 / γ) • (S⁻¹ • ∑ k : Fin K, (γ * Real.exp (γ * f k P)) • f' k)) =
      ∑ k : Fin K, lseSoftmaxWeight γ (fun j ↦ f j P) k • f' k := by
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul, smul_smul, lseSoftmaxWeight_def]
    congr 1
    dsimp only [S]
    field_simp
  rw [hderiv_eq] at hconst
  exact hconst

/-- Clarke generalized gradient membership for user `k`'s total rate
$R_k(Q) = c_k \min_j R_{\mathrm{c}, j}(Q) + R_{\mathrm{p}, k}(Q)$ when $c_k \ge 0$ and
$k^\circ$ is an active common-rate user. -/
theorem mem_clarkeGradSubdiff_userRate [NeZero K] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {RcUser Rp : Fin K → H → ℝ} {gRc gRp : Fin K → H} {P : H}
    {c : Fin K → ℝ} {k kCirc : Fin K} (hck : 0 ≤ c k)
    (hRc : ∀ j : Fin K, HasStrictFDerivAt (RcUser j) (innerSL ℝ (gRc j)) P)
    (hRp : HasStrictFDerivAt (Rp k) (innerSL ℝ (gRp k)) P)
    (hact : RcUser kCirc P = Finset.univ.inf' Finset.univ_nonempty (fun j ↦ RcUser j P)) :
    userRateSubgradient c kCirc gRc gRp k ∈
      VariationalAnalysis.clarkeGradSubdiff
        (fun Q ↦ c k * Finset.univ.inf' Finset.univ_nonempty (fun j ↦ RcUser j Q) + Rp k Q) P := by
  have hmin_eq : (fun Q ↦ c k * Finset.univ.inf' Finset.univ_nonempty (fun j ↦ RcUser j Q) +
      Rp k Q) =
      fun Q ↦ Finset.univ.inf' Finset.univ_nonempty (fun j ↦ c k * RcUser j Q + Rp k Q) := by
    ext Q
    apply le_antisymm
    · refine Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ ?_
      exact add_le_add_left
        (mul_le_mul_of_nonneg_left (Finset.inf'_le (fun i ↦ RcUser i Q) (Finset.mem_univ j)) hck)
        (Rp k Q)
    · rcases Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ RcUser j Q) with ⟨j₀, _, hj₀⟩
      exact (Finset.inf'_le (fun j ↦ c k * RcUser j Q + Rp k Q) (Finset.mem_univ j₀)).trans_eq
        (by rw [hj₀])
  rw [hmin_eq]
  have hkCirc_act : c k * RcUser kCirc P + Rp k P =
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ c k * RcUser j P + Rp k P) := by
    have h0 := congrFun hmin_eq P
    change c k * Finset.univ.inf' Finset.univ_nonempty (fun j ↦ RcUser j P) + Rp k P =
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ c k * RcUser j P + Rp k P) at h0
    rw [← h0, ← hact]
  have hsfd : HasStrictFDerivAt (fun Q ↦ c k * RcUser kCirc Q + Rp k Q)
      (innerSL ℝ (userRateSubgradient c kCirc gRc gRp k)) P := by
    have h1 := ((hRc kCirc).const_mul (c k)).add hRp
    convert h1 using 1
    ext v
    simp [userRateSubgradient, innerSL_apply_apply]
  exact VariationalAnalysis.mem_clarkeGradSubdiff_inf'_of_active
    Finset.univ Finset.univ_nonempty (Finset.mem_univ kCirc) hkCirc_act hsfd

/-- Clarke generalized gradient membership (Eqs. (30)–(31)) for the smooth log-sum-exp MMF
objective $Q \mapsto \frac{1}{\gamma} \log \sum_k \exp(\gamma (c_k \min_j R_{\mathrm{c}, j}(Q) +
R_{\mathrm{p}, k}(Q)))$ when $\gamma < 0$, $c_k \ge 0$, and $k^\circ$ attains the minimum
common stream rate at $P$. -/
theorem mem_clarkeGradSubdiff_mmfLSE [NeZero K] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {γ : ℝ} (hγ : γ < 0) {RcUser Rp : Fin K → H → ℝ} {gRc gRp : Fin K → H} {P : H}
    {c : Fin K → ℝ} (hc : ∀ k : Fin K, 0 ≤ c k) {kCirc : Fin K}
    (hRc : ∀ j : Fin K, HasStrictFDerivAt (RcUser j) (innerSL ℝ (gRc j)) P)
    (hRp : ∀ k : Fin K, HasStrictFDerivAt (Rp k) (innerSL ℝ (gRp k)) P)
    (hact : RcUser kCirc P = Finset.univ.inf' Finset.univ_nonempty (fun j ↦ RcUser j P)) :
    mmfLSESubgradient γ
        (fun k ↦ c k * Finset.univ.inf' Finset.univ_nonempty (fun j ↦ RcUser j P) + Rp k P)
        c kCirc gRc gRp ∈
      VariationalAnalysis.clarkeGradSubdiff
        (fun Q ↦ lseMinApprox γ
          (fun k ↦ c k * Finset.univ.inf' Finset.univ_nonempty (fun j ↦ RcUser j Q) + Rp k Q))
        P := by
  let Rc : H → ℝ := fun Q ↦ Finset.univ.inf' Finset.univ_nonempty (fun j ↦ RcUser j Q)
  let φ : Fin K → H → ℝ := fun j Q ↦
    lseMinApprox γ (fun k ↦ c k * RcUser j Q + Rp k Q)
  have hcomm : (fun Q ↦ lseMinApprox γ (fun k ↦ c k * Rc Q + Rp k Q)) =
      fun Q ↦ Finset.univ.inf' Finset.univ_nonempty (fun j ↦ φ j Q) := by
    ext Q
    apply le_antisymm
    · refine Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ ?_
      refine lseMinApprox_mono hγ fun k ↦ add_le_add_left ?_ (Rp k Q)
      exact mul_le_mul_of_nonneg_left
        (Finset.inf'_le (fun i ↦ RcUser i Q) (Finset.mem_univ j)) (hc k)
    · rcases Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ RcUser j Q) with ⟨j₀, _, hj₀⟩
      exact (Finset.inf'_le (fun j ↦ φ j Q) (Finset.mem_univ j₀)).trans_eq (by simp [φ, Rc, hj₀])
  rw [hcomm]
  have hkCirc_act : φ kCirc P = Finset.univ.inf' Finset.univ_nonempty (fun j ↦ φ j P) := by
    have h0 := congrFun hcomm P
    change lseMinApprox γ (fun k ↦ c k * Rc P + Rp k P) =
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ φ j P) at h0
    rw [← h0]
    simp only [φ, Rc, ← hact]
  have hcomp_sfd : ∀ k : Fin K, HasStrictFDerivAt (fun Q ↦ c k * RcUser kCirc Q + Rp k Q)
      (innerSL ℝ (userRateSubgradient c kCirc gRc gRp k)) P := by
    intro k
    have h1 := ((hRc kCirc).const_mul (c k)).add (hRp k)
    convert h1 using 1
    ext v
    simp [userRateSubgradient, innerSL_apply_apply]
  have hsfd : HasStrictFDerivAt (φ kCirc)
      (innerSL ℝ (mmfLSESubgradient γ (fun k ↦ c k * Rc P + Rp k P) c kCirc gRc gRp)) P := by
    have h1 := hasStrictFDerivAt_lseMinApprox hγ.ne hcomp_sfd
    have hR_eq : (fun j ↦ c j * RcUser kCirc P + Rp j P) = (fun k ↦ c k * Rc P + Rp k P) := by
      ext j
      simp only [Rc, ← hact]
    rw [hR_eq] at h1
    convert h1 using 1
    ext v
    simp only [mmfLSESubgradient, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_smul_left]
  exact VariationalAnalysis.mem_clarkeGradSubdiff_inf'_of_active
    Finset.univ Finset.univ_nonempty (Finset.mem_univ kCirc) hkCirc_act hsfd

/-! ### Global $\mathbf{c}$-Step Optimality for $\mathcal{P}_6$ & Algorithm 4 Convergence -/

private lemma lseMinApprox_c_opt_sorted [NeZero K] {Rc : ℝ} {Rp c : Fin K → ℝ}
    (hRc : 0 ≤ Rc) (hmono : Monotone Rp) (hc : IsFeasibleCommonAlloc Rc c)
    {γ : ℝ} (hγ : γ < 0) :
    lseMinApprox γ (fun k ↦ c k + Rp k) ≤
      lseMinApprox γ (fun k ↦ commonRateAlloc Rc Rp hRc k + Rp k) := by
  set cstar := commonRateAlloc Rc Rp hRc
  set mstar := optPrefixIdx Rc Rp hRc
  set η := waterLevel Rc Rp mstar
  have hsum_pos : 0 < ∑ k : Fin K, Real.exp (γ * (cstar k + Rp k)) :=
    Finset.sum_pos (fun k _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hpoint : ∀ k : Fin K,
      Real.exp (γ * (cstar k + Rp k)) + Real.exp (γ * η) * γ * (c k - cstar k) ≤
        Real.exp (γ * (c k + Rp k)) := by
    intro k
    by_cases hk : k ≤ mstar
    · have hrate : cstar k + Rp k = η := prefixCommonAlloc_add_eq_waterLevel Rc Rp hk
      have harg : γ * (c k + Rp k) = γ * η + γ * (c k - cstar k) := by
        linear_combination γ * hrate
      have hexp := Real.add_one_le_exp (γ * (c k - cstar k))
      have hmul := mul_le_mul_of_nonneg_left hexp (Real.exp_pos (γ * η)).le
      rw [harg, Real.exp_add, hrate]
      nlinarith
    · have hcstar0 : cstar k = 0 := prefixCommonAlloc_of_not_le Rc Rp hk
      have hη_lt : η < Rp k := waterLevel_optPrefixIdx_lt_of_lt hRc hmono (not_le.mp hk)
      have hexp_le : Real.exp (γ * Rp k) ≤ Real.exp (γ * η) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hη_lt.le hγ.le)
      have hnonpos : γ * c k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hγ.le (hc.nonneg k)
      have hcross : Real.exp (γ * η) * (γ * c k) ≤ Real.exp (γ * Rp k) * (γ * c k) :=
        mul_le_mul_of_nonpos_right hexp_le hnonpos
      have hexp := Real.add_one_le_exp (γ * c k)
      have hmul := mul_le_mul_of_nonneg_left hexp (Real.exp_pos (γ * Rp k)).le
      have harg : γ * (c k + Rp k) = γ * Rp k + γ * c k := by ring
      rw [harg, Real.exp_add, hcstar0, zero_add, sub_zero]
      linarith
  have hsum_le : ∑ k : Fin K, Real.exp (γ * (cstar k + Rp k)) ≤
      ∑ k : Fin K, Real.exp (γ * (c k + Rp k)) := by
    have hsum1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hpoint k
    rw [Finset.sum_add_distrib] at hsum1
    have hzero : ∑ k : Fin K, Real.exp (γ * η) * γ * (c k - cstar k) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hc.sum_eq, sum_commonRateAlloc,
        sub_self, mul_zero]
    linarith
  have hlog : Real.log (∑ k : Fin K, Real.exp (γ * (cstar k + Rp k))) ≤
      Real.log (∑ k : Fin K, Real.exp (γ * (c k + Rp k))) :=
    Real.log_le_log hsum_pos hsum_le
  rw [lseMinApprox_def, lseMinApprox_def]
  exact mul_le_mul_of_nonpos_left hlog (one_div_neg.mpr hγ).le

/-- Permutation invariance of `lseMinApprox`: for any `σ : Equiv.Perm (Fin K)`,
`lseMinApprox γ (f ∘ σ) = lseMinApprox γ f`. -/
theorem lseMinApprox_comp_perm (γ : ℝ) (f : Fin K → ℝ) (σ : Equiv.Perm (Fin K)) :
    lseMinApprox γ (f ∘ σ) = lseMinApprox γ f := by
  rw [lseMinApprox_def, lseMinApprox_def]
  congr 2
  exact Equiv.sum_comp σ (fun k ↦ Real.exp (γ * f k))

/-- Global $\mathbf{c}$-step optimality for Problem $\mathcal{P}_6$: for EVERY $\gamma < 0$,
`0 ≤ Rc`, and arbitrary unsorted `Rp : Fin K → ℝ`, the water-filling allocation
`commonRateAllocGeneral Rc Rp hRc` globally maximizes the smooth log-sum-exp MMF objective
`c ↦ lseMinApprox γ (fun k ↦ c k + Rp k)` over all feasible allocations `c`. -/
theorem lseMinApprox_c_opt [NeZero K] {Rc : ℝ} {Rp c : Fin K → ℝ}
    (hRc : 0 ≤ Rc) (hc : IsFeasibleCommonAlloc Rc c) {γ : ℝ} (hγ : γ < 0) :
    lseMinApprox γ (fun k ↦ c k + Rp k) ≤
      lseMinApprox γ (fun k ↦ commonRateAllocGeneral Rc Rp hRc k + Rp k) := by
  set σ := Tuple.sort Rp
  have hmono : Monotone (Rp ∘ σ) := Tuple.monotone_sort Rp
  have hc' : IsFeasibleCommonAlloc Rc (fun i ↦ c (σ i)) :=
    isFeasibleCommonAlloc_comp_perm σ hc
  have hopt := lseMinApprox_c_opt_sorted hRc hmono hc' hγ
  have heq_c : lseMinApprox γ (fun i ↦ c (σ i) + (Rp ∘ σ) i) =
      lseMinApprox γ (fun k ↦ c k + Rp k) :=
    lseMinApprox_comp_perm γ (fun k ↦ c k + Rp k) σ
  have heq_gen : lseMinApprox γ (fun i ↦ commonRateAlloc Rc (Rp ∘ σ) hRc i + (Rp ∘ σ) i) =
      lseMinApprox γ (fun k ↦ commonRateAllocGeneral Rc Rp hRc k + Rp k) := by
    have hfn : (fun i ↦ commonRateAlloc Rc (Rp ∘ σ) hRc i + (Rp ∘ σ) i) =
        (fun k ↦ commonRateAllocGeneral Rc Rp hRc k + Rp k) ∘ σ := by
      ext i
      simp [commonRateAllocGeneral, σ]
    rw [hfn]
    exact lseMinApprox_comp_perm γ (fun k ↦ commonRateAllocGeneral Rc Rp hRc k + Rp k) σ
  linarith

/-- One alternating optimization iteration for $\mathcal{P}_3$ (updating `c` via
`commonRateAllocGeneral` and updating `P` via a non-decreasing step) never decreases `mmfObj`. -/
theorem mmf_altOpt_step_le [NeZero K] {Rc : α → ℝ} {Rp : α → Fin K → ℝ}
    {P PNext : α} {cPrev : Fin K → ℝ}
    (hRc : 0 ≤ Rc P) (hcPrev : IsFeasibleCommonAlloc (Rc P) cPrev)
    (hPstep : mmfObj (Rp P) (commonRateAllocGeneral (Rc P) (Rp P) hRc) ≤
      mmfObj (Rp PNext) (commonRateAllocGeneral (Rc P) (Rp P) hRc)) :
    mmfObj (Rp P) cPrev ≤ mmfObj (Rp PNext) (commonRateAllocGeneral (Rc P) (Rp P) hRc) :=
  le_trans (c_opt_prop_general hRc hcPrev) hPstep

/-- One alternating optimization iteration for Algorithm 4 with
smoothing parameter $\gamma < 0$ (updating `c` via `commonRateAllocGeneral` and updating `P` via
Algorithm 2 backtracking line search on $\mathcal{P}_6$) never decreases `lseMinApprox γ`. -/
theorem mmf_altOpt_lse_step_le [NeZero K] {γ : ℝ} (hγ : γ < 0)
    {Rc : α → ℝ} {Rp : α → Fin K → ℝ} {P PNext : α} {cPrev : Fin K → ℝ}
    (hRc : 0 ≤ Rc P) (hcPrev : IsFeasibleCommonAlloc (Rc P) cPrev)
    (hPstep : lseMinApprox γ (fun k ↦ commonRateAllocGeneral (Rc P) (Rp P) hRc k + Rp P k) ≤
      lseMinApprox γ (fun k ↦ commonRateAllocGeneral (Rc P) (Rp P) hRc k + Rp PNext k)) :
    lseMinApprox γ (fun k ↦ cPrev k + Rp P k) ≤
      lseMinApprox γ (fun k ↦ commonRateAllocGeneral (Rc P) (Rp P) hRc k + Rp PNext k) :=
  le_trans (lseMinApprox_c_opt hRc hcPrev hγ) hPstep

/-- Monotonicity and finite-limit convergence of Algorithm 4: for any
sequence of iterates `(P v, c v)` where each `c`-step and `P`-step is non-decreasing and the
objective `obj v` is bounded above by `B`, `obj` is monotone non-decreasing and converges to a
finite limit `L ≤ B` as `v → ∞`. -/
theorem mmf_altOpt_monotone_and_tendsto {obj : ℕ → ℝ} {B : ℝ}
    (hstep : ∀ v : ℕ, obj v ≤ obj (v + 1)) (hB : ∀ v : ℕ, obj v ≤ B) :
    Monotone obj ∧ ∃ L : ℝ, L ≤ B ∧ (∀ v : ℕ, obj v ≤ L) ∧
      Filter.Tendsto obj Filter.atTop (nhds L) := by
  have hmono : Monotone obj := monotone_nat_of_le_succ hstep
  have hbdd : BddAbove (Set.range obj) := ⟨B, by rintro _ ⟨v, rfl⟩; exact hB v⟩
  refine ⟨hmono, ⨆ v : ℕ, obj v, ciSup_le hB, le_ciSup hbdd, tendsto_atTop_ciSup hmono hbdd⟩

section ConstructiveAlgorithm4

variable {nT : ℕ}

/-- Normalized common-rate share $\alpha_k = c_k / R_{\mathrm{c}}$ for user `k` (falling back to
the uniform share $1 / K$ when $R_{\mathrm{c}} = 0$). -/
noncomputable def commonRateShare (c : Fin K → ℝ) (rc : ℝ) (k : Fin K) : ℝ :=
  if rc = 0 then (1 : ℝ) / K else c k / rc

theorem commonRateShare_def (c : Fin K → ℝ) (rc : ℝ) :
    commonRateShare c rc = fun k ↦ if rc = 0 then (1 : ℝ) / K else c k / rc := by rfl

@[simp, grind =]
theorem commonRateShare_apply (c : Fin K → ℝ) (rc : ℝ) (k : Fin K) :
    commonRateShare c rc k = if rc = 0 then (1 : ℝ) / K else c k / rc := by rfl

/-- Every component of `commonRateShare c rc` is non-negative when `0 ≤ rc` and `∀ k, 0 ≤ c k`. -/
theorem commonRateShare_nonneg {c : Fin K → ℝ} {rc : ℝ}
    (hrc : 0 ≤ rc) (hc : ∀ k : Fin K, 0 ≤ c k) (k : Fin K) :
    0 ≤ commonRateShare c rc k := by
  rw [commonRateShare_apply]; split_ifs
  · positivity
  · exact div_nonneg (hc k) hrc

/-- For any feasible common-rate allocation `c` and `[NeZero K]`, the normalized shares
`commonRateShare c rc` sum to `1`. -/
theorem sum_commonRateShare [NeZero K] {c : Fin K → ℝ} {rc : ℝ}
    (hc : IsFeasibleCommonAlloc rc c) :
    ∑ k : Fin K, commonRateShare c rc k = 1 := by
  simp_rw [commonRateShare_apply]; split_ifs with h0
  · have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
    simp [hK]
  · rw [← Finset.sum_div, hc.sum_eq, div_self h0]

/-- Multiplying `commonRateShare c rc k` by `rc` recovers `c k` whenever
`IsFeasibleCommonAlloc rc c`. -/
theorem commonRateShare_mul {c : Fin K → ℝ} {rc : ℝ}
    (hc : IsFeasibleCommonAlloc rc c) (k : Fin K) :
    commonRateShare c rc k * rc = c k := by
  rw [commonRateShare_apply]; split_ifs with h0
  · rw [h0, mul_zero]; exact (le_antisymm (h0 ▸ hc.le_rate k) (hc.nonneg k)).symm
  · exact div_mul_cancel₀ (c k) h0

/-- Scaling the normalized shares `commonRateShare c rc` by any non-negative target common rate
`rcNext` yields a feasible common-rate allocation for `rcNext`. -/
theorem isFeasibleCommonAlloc_mul_commonRateShare [NeZero K] {c : Fin K → ℝ} {rc rcNext : ℝ}
    (hc : IsFeasibleCommonAlloc rc c) (hrcNext : 0 ≤ rcNext) :
    IsFeasibleCommonAlloc rcNext (fun k ↦ commonRateShare c rc k * rcNext) := by
  rw [isFeasibleCommonAlloc_iff]
  refine ⟨fun k ↦ mul_nonneg (commonRateShare_nonneg hc.rate_nonneg hc.nonneg k) hrcNext, ?_⟩
  rw [← Finset.sum_mul, sum_commonRateShare hc, one_mul]

/-- Single iteration of constructive Algorithm 4 alternating
optimization on `RSMAPrecoder nT K`: updates `cMid` via `commonRateAllocGeneral`, extracts
normalized common-rate shares `α := commonRateShare cMid (Rc P)`, performs one projected
subgradient ascent update with Algorithm 2 backtracking line search (`backtrackingStepSize`,
`psgaUpdate`) on the share-parametrized smooth LSE objective `gE`, and rescales the common-rate
allocation to `fun k ↦ α k * Rc PNext`. -/
noncomputable def mmfAltOptStep [NeZero K] (γ PT αArmijo β tMin : ℝ) (m : ℕ)
    (Rc : RSMAPrecoder nT K → ℝ) (Rp : RSMAPrecoder nT K → Fin K → ℝ)
    (hRc : ∀ Q : RSMAPrecoder nT K, 0 ≤ Rc Q)
    (subgrad : RSMAPrecoder nT K → (Fin K → ℝ) → EuclideanSpace ℂ (Fin nT × Option (Fin K)))
    (P : RSMAPrecoder nT K) : RSMAPrecoder nT K × (Fin K → ℝ) :=
  let cMid := commonRateAllocGeneral (Rc P) (Rp P) (hRc P)
  let α := commonRateShare cMid (Rc P)
  let gE : EuclideanSpace ℂ (Fin nT × Option (Fin K)) → ℝ :=
    fun x ↦ lseMinApprox γ
      (fun k ↦ α k * Rc (RSMAPrecoder.ofEuclidean x) + Rp (RSMAPrecoder.ofEuclidean x) k)
  let ΔP := subgrad P α
  let t := backtrackingStepSize gE PT (fun x ↦ ‖x‖) αArmijo β tMin P.toEuclidean ΔP m
  let PNext := RSMAPrecoder.ofEuclidean (psgaUpdate PT (fun x ↦ ‖x‖) P.toEuclidean ΔP t)
  (PNext, fun k ↦ α k * Rc PNext)

theorem mmfAltOptStep_def [NeZero K] (γ PT αArmijo β tMin : ℝ) (m : ℕ)
    (Rc : RSMAPrecoder nT K → ℝ) (Rp : RSMAPrecoder nT K → Fin K → ℝ)
    (hRc : ∀ Q : RSMAPrecoder nT K, 0 ≤ Rc Q)
    (subgrad : RSMAPrecoder nT K → (Fin K → ℝ) → EuclideanSpace ℂ (Fin nT × Option (Fin K)))
    (P : RSMAPrecoder nT K) :
    mmfAltOptStep γ PT αArmijo β tMin m Rc Rp hRc subgrad P =
      (let cMid := commonRateAllocGeneral (Rc P) (Rp P) (hRc P)
      let α := commonRateShare cMid (Rc P)
      let gE : EuclideanSpace ℂ (Fin nT × Option (Fin K)) → ℝ :=
        fun x ↦ lseMinApprox γ
          (fun k ↦ α k * Rc (RSMAPrecoder.ofEuclidean x) + Rp (RSMAPrecoder.ofEuclidean x) k)
      let ΔP := subgrad P α
      let t := backtrackingStepSize gE PT (fun x ↦ ‖x‖) αArmijo β tMin P.toEuclidean ΔP m
      let PNext := RSMAPrecoder.ofEuclidean (psgaUpdate PT (fun x ↦ ‖x‖) P.toEuclidean ΔP t)
      (PNext, fun k ↦ α k * Rc PNext)) := by rfl

/-- Constructive Algorithm 4 alternating optimization sequence
`v ↦ (P v, c v)` starting from `(P0, c0)` and iteratively applying `mmfAltOptStep`. -/
noncomputable def mmfAltOptSeq [NeZero K] (γ PT αArmijo β tMin : ℝ) (m : ℕ)
    (Rc : RSMAPrecoder nT K → ℝ) (Rp : RSMAPrecoder nT K → Fin K → ℝ)
    (hRc : ∀ Q : RSMAPrecoder nT K, 0 ≤ Rc Q)
    (subgrad : RSMAPrecoder nT K → (Fin K → ℝ) → EuclideanSpace ℂ (Fin nT × Option (Fin K)))
    (P0 : RSMAPrecoder nT K) (c0 : Fin K → ℝ) :
    ℕ → RSMAPrecoder nT K × (Fin K → ℝ)
  | 0 => (P0, c0)
  | v + 1 => mmfAltOptStep γ PT αArmijo β tMin m Rc Rp hRc subgrad
      (mmfAltOptSeq γ PT αArmijo β tMin m Rc Rp hRc subgrad P0 c0 v).1

theorem mmfAltOptSeq_zero [NeZero K] (γ PT αArmijo β tMin : ℝ) (m : ℕ)
    (Rc : RSMAPrecoder nT K → ℝ) (Rp : RSMAPrecoder nT K → Fin K → ℝ)
    (hRc : ∀ Q : RSMAPrecoder nT K, 0 ≤ Rc Q)
    (subgrad : RSMAPrecoder nT K → (Fin K → ℝ) → EuclideanSpace ℂ (Fin nT × Option (Fin K)))
    (P0 : RSMAPrecoder nT K) (c0 : Fin K → ℝ) :
    mmfAltOptSeq γ PT αArmijo β tMin m Rc Rp hRc subgrad P0 c0 0 = (P0, c0) := by rfl

theorem mmfAltOptSeq_succ [NeZero K] (γ PT αArmijo β tMin : ℝ) (m : ℕ)
    (Rc : RSMAPrecoder nT K → ℝ) (Rp : RSMAPrecoder nT K → Fin K → ℝ)
    (hRc : ∀ Q : RSMAPrecoder nT K, 0 ≤ Rc Q)
    (subgrad : RSMAPrecoder nT K → (Fin K → ℝ) → EuclideanSpace ℂ (Fin nT × Option (Fin K)))
    (P0 : RSMAPrecoder nT K) (c0 : Fin K → ℝ) (v : ℕ) :
    mmfAltOptSeq γ PT αArmijo β tMin m Rc Rp hRc subgrad P0 c0 (v + 1) =
      mmfAltOptStep γ PT αArmijo β tMin m Rc Rp hRc subgrad
        (mmfAltOptSeq γ PT αArmijo β tMin m Rc Rp hRc subgrad P0 c0 v).1 := by rfl

/-- Constructive Algorithm 4 convergence theorem on
`RSMAPrecoder nT K`: starting from a sphere-feasible precoder `P0` (`P0.frobNormSq = PT > 0`) and
feasible common-rate allocation `c0` (`IsFeasibleCommonAlloc (Rc P0) c0`), the explicit alternating
sequence `mmfAltOptSeq` preserves both transmit-power feasibility and common-rate feasibility at
every iteration, yields monotone non-decreasing smooth MMF objective values converging to a finite
limit `L ≤ B`, and satisfies the finite-time `ε`-stopping criterion. -/
theorem mmf_lse_altOpt_tendsto [NeZero K] {γ : ℝ} (hγ : γ < 0)
    {Rc : RSMAPrecoder nT K → ℝ} {Rp : RSMAPrecoder nT K → Fin K → ℝ}
    (hRc : ∀ Q : RSMAPrecoder nT K, 0 ≤ Rc Q)
    {PT αArmijo β tMin B ε : ℝ} {m : ℕ}
    (subgrad : RSMAPrecoder nT K → (Fin K → ℝ) → EuclideanSpace ℂ (Fin nT × Option (Fin K)))
    (P0 : RSMAPrecoder nT K) (c0 : Fin K → ℝ)
    (hPT : 0 < PT) (hP0 : P0.frobNormSq = PT) (hc0 : IsFeasibleCommonAlloc (Rc P0) c0)
    (hα : 0 ≤ αArmijo) (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hm : β ^ m ≤ tMin)
    (hpos : ∀ v : ℕ,
      let Pv := (mmfAltOptSeq γ PT αArmijo β tMin m Rc Rp hRc subgrad P0 c0 v).1
      let cMid := commonRateAllocGeneral (Rc Pv) (Rp Pv) (hRc Pv)
      let α := commonRateShare cMid (Rc Pv)
      let gE : EuclideanSpace ℂ (Fin nT × Option (Fin K)) → ℝ :=
        fun x ↦ lseMinApprox γ
          (fun k ↦ α k * Rc (RSMAPrecoder.ofEuclidean x) + Rp (RSMAPrecoder.ofEuclidean x) k)
      let ΔP := subgrad Pv α
      let t := backtrackingStepSize gE PT (fun x ↦ ‖x‖) αArmijo β tMin Pv.toEuclidean ΔP m
      0 < ‖Pv.toEuclidean + t • ΔP‖)
    (hB : ∀ (P : RSMAPrecoder nT K) (c : Fin K → ℝ),
      P.frobNormSq = PT → IsFeasibleCommonAlloc (Rc P) c →
        lseMinApprox γ (fun k ↦ c k + Rp P k) ≤ B)
    (hε : 0 < ε) :
    let seq := mmfAltOptSeq γ PT αArmijo β tMin m Rc Rp hRc subgrad P0 c0
    let obj : ℕ → ℝ := fun v ↦ lseMinApprox γ (fun k ↦ (seq v).2 k + Rp (seq v).1 k)
    (∀ v : ℕ, (seq v).1.frobNormSq = PT) ∧
      (∀ v : ℕ, IsFeasibleCommonAlloc (Rc (seq v).1) (seq v).2) ∧
      Monotone obj ∧
      (∃ L : ℝ, L ≤ B ∧ (∀ v : ℕ, obj v ≤ L) ∧
        Filter.Tendsto obj Filter.atTop (nhds L)) ∧
      (∃ V : ℕ, ∀ v ≥ V, |obj (v + 1) - obj v| < ε) := by
  intro seq obj
  have hhom : ∀ (a : ℝ) (Q : EuclideanSpace ℂ (Fin nT × Option (Fin K))), ‖a • Q‖ = |a| * ‖Q‖ :=
    fun a Q ↦ by simpa [Real.norm_eq_abs] using norm_smul a Q
  have hfrob : ∀ v : ℕ, (seq v).1.frobNormSq = PT := fun v ↦ by
    cases v with
    | zero => exact hP0
    | succ v =>
      dsimp only [seq]; rw [mmfAltOptSeq_succ, mmfAltOptStep_def]; dsimp only
      rw [RSMAPrecoder.frobNormSq_ofEuclidean, psgaUpdate_def]
      exact normF_frobProject_sq hhom hPT.le (hpos v).ne'
  have hfeas : ∀ v : ℕ, IsFeasibleCommonAlloc (Rc (seq v).1) (seq v).2 := fun v ↦ by
    cases v with
    | zero => exact hc0
    | succ v =>
      dsimp only [seq]; rw [mmfAltOptSeq_succ, mmfAltOptStep_def]; dsimp only
      exact isFeasibleCommonAlloc_mul_commonRateShare
        (isFeasibleCommonAlloc_commonRateAllocGeneral _ _ (hRc _)) (hRc _)
  have hstep : ∀ v : ℕ, obj v ≤ obj (v + 1) := fun v ↦ by
    set Pv := (seq v).1
    set cMid := commonRateAllocGeneral (Rc Pv) (Rp Pv) (hRc Pv)
    set α := commonRateShare cMid (Rc Pv)
    let gE : EuclideanSpace ℂ (Fin nT × Option (Fin K)) → ℝ := fun x ↦ lseMinApprox γ
      (fun k ↦ α k * Rc (RSMAPrecoder.ofEuclidean x) + Rp (RSMAPrecoder.ofEuclidean x) k)
    set ΔP := subgrad Pv α
    set t := backtrackingStepSize gE PT (fun x ↦ ‖x‖) αArmijo β tMin Pv.toEuclidean ΔP m
    have hc_opt := lseMinApprox_c_opt (Rp := Rp Pv) (hRc Pv) (hfeas v) hγ
    have hcmid_feas := isFeasibleCommonAlloc_commonRateAllocGeneral (Rc Pv) (Rp Pv) (hRc Pv)
    have hmid_eq : lseMinApprox γ (fun k ↦ cMid k + Rp Pv k) = gE Pv.toEuclidean := by
      dsimp only [gE]; rw [RSMAPrecoder.ofEuclidean_toEuclidean]
      congr 1; ext k; rw [commonRateShare_mul hcmid_feas k]
    have hPv_norm : ‖Pv.toEuclidean‖ = Real.sqrt PT := by
      have hsq : ‖Pv.toEuclidean‖ ^ 2 = PT := by rw [RSMAPrecoder.norm_toEuclidean_sq, hfrob v]
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hbt := (backtrackingStepSize_satisfies gE PT (fun x ↦ ‖x‖) αArmijo β tMin
      Pv.toEuclidean ΔP m hβ₀ hβ₁ hm).1
    have hP_step := hbt.le_psgaUpdate hPT hPv_norm hα
    have hnext_eq : gE (psgaUpdate PT (fun x ↦ ‖x‖) Pv.toEuclidean ΔP t) = obj (v + 1) := by
      dsimp only [obj, seq, gE]; rw [mmfAltOptSeq_succ, mmfAltOptStep_def]
    linarith
  have hB_obj : ∀ v : ℕ, obj v ≤ B := fun v ↦ hB (seq v).1 (seq v).2 (hfrob v) (hfeas v)
  rcases mmf_altOpt_monotone_and_tendsto hstep hB_obj with ⟨hmono, L, hLB, hleL, hlim⟩
  exact ⟨hfrob, hfeas, hmono, ⟨L, hLB, hleL, hlim⟩,
    psga_stopping_criterion_eventually (f := obj) (P := id) hstep hB_obj hε⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `mmf_lse_altOpt_tendsto` on a
two-antenna, two-user RSMA system (`nT = 2`, `K = 2`, `PT = 1`, `γ = -1`) with strictly varying
common-rate function `Rc P = ‖P.pc 0‖^2 + 1`, nonzero initial precoder `P0`, nonzero subgradient
direction `subgrad`, and strict common-rate variation `Rc (seq 0).1 < Rc (seq 1).1` (proving that
the constructive Algorithm 4 sequence does not collapse `Rc` to a constant). -/
theorem mmf_lse_altOpt_nonvacuity_witness :
    ∃ (γ PT αArmijo β tMin B ε : ℝ) (m : ℕ)
      (Rc : RSMAPrecoder 2 2 → ℝ) (Rp : RSMAPrecoder 2 2 → Fin 2 → ℝ)
      (hRc : ∀ Q : RSMAPrecoder 2 2, 0 ≤ Rc Q)
      (subgrad : RSMAPrecoder 2 2 → (Fin 2 → ℝ) → EuclideanSpace ℂ (Fin 2 × Option (Fin 2)))
      (P0 : RSMAPrecoder 2 2) (c0 : Fin 2 → ℝ),
      γ < 0 ∧ 0 < PT ∧ P0.frobNormSq = PT ∧ IsFeasibleCommonAlloc (Rc P0) c0 ∧
        0 < αArmijo ∧ 0 < β ∧ β < 1 ∧ 0 < tMin ∧ β ^ m ≤ tMin ∧
        (∀ v : ℕ,
          let Pv := (mmfAltOptSeq γ PT αArmijo β tMin m Rc Rp hRc subgrad P0 c0 v).1
          let cMid := commonRateAllocGeneral (Rc Pv) (Rp Pv) (hRc Pv)
          let α := commonRateShare cMid (Rc Pv)
          let gE : EuclideanSpace ℂ (Fin 2 × Option (Fin 2)) → ℝ := fun x ↦ lseMinApprox γ
            (fun k ↦ α k * Rc (RSMAPrecoder.ofEuclidean x) + Rp (RSMAPrecoder.ofEuclidean x) k)
          let ΔP := subgrad Pv α
          let t := backtrackingStepSize gE PT (fun x ↦ ‖x‖) αArmijo β tMin Pv.toEuclidean ΔP m
          0 < ‖Pv.toEuclidean + t • ΔP‖) ∧
        (∀ (P : RSMAPrecoder 2 2) (c : Fin 2 → ℝ),
          P.frobNormSq = PT → IsFeasibleCommonAlloc (Rc P) c →
            lseMinApprox γ (fun k ↦ c k + Rp P k) ≤ B) ∧
        0 < ε ∧
        subgrad P0 (commonRateShare (commonRateAllocGeneral (Rc P0) (Rp P0) (hRc P0)) (Rc P0)) ≠
          0 ∧
        (let seq := mmfAltOptSeq γ PT αArmijo β tMin m Rc Rp hRc subgrad P0 c0
        let obj : ℕ → ℝ := fun v ↦ lseMinApprox γ (fun k ↦ (seq v).2 k + Rp (seq v).1 k)
        Rc (seq 0).1 < Rc (seq 1).1 ∧ Rc (seq 0).1 ≠ Rc (seq 1).1 ∧
          (∀ v : ℕ, (seq v).1.frobNormSq = PT) ∧
          (∀ v : ℕ, IsFeasibleCommonAlloc (Rc (seq v).1) (seq v).2) ∧
          Monotone obj ∧
          (∃ L : ℝ, L ≤ B ∧ (∀ v : ℕ, obj v ≤ L) ∧ Filter.Tendsto obj Filter.atTop (nhds L)) ∧
          (∃ V : ℕ, ∀ v ≥ V, |obj (v + 1) - obj v| < ε)) := by
  let γ : ℝ := -1; let PT : ℝ := 1; let αArmijo : ℝ := 1 / 8; let β : ℝ := 1 / 2
  let tMin : ℝ := 1 / 2; let B : ℝ := 3; let ε : ℝ := 1 / 10; let m : ℕ := 1
  let Rc : RSMAPrecoder 2 2 → ℝ := fun P ↦ Complex.normSq (P.pc 0) + 1
  let Rp : RSMAPrecoder 2 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  let hRc : ∀ Q : RSMAPrecoder 2 2, 0 ≤ Rc Q := fun Q ↦ by
    dsimp only [Rc]; linarith [Complex.normSq_nonneg (Q.pc 0)]
  let e0Vec : RSMAPrecoder 2 2 := ⟨![(1 : ℂ), 0], fun _ _ ↦ 0⟩
  let e0 : EuclideanSpace ℂ (Fin 2 × Option (Fin 2)) := e0Vec.toEuclidean
  let subgrad : RSMAPrecoder 2 2 → (Fin 2 → ℝ) →
      EuclideanSpace ℂ (Fin 2 × Option (Fin 2)) := fun _ _ ↦ e0
  let P0 : RSMAPrecoder 2 2 := ⟨![(0 : ℂ), 1], fun _ _ ↦ 0⟩
  let c0 : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hP0 : P0.frobNormSq = 1 := by
    rw [RSMAPrecoder.frobNormSq_def, vecNormSq_def, Fin.sum_univ_two]; simp [P0, vecNormSq_def]
  have hRcP0 : Rc P0 = 1 := by simp [Rc, P0]
  have hc0 : IsFeasibleCommonAlloc (Rc P0) c0 := by
    rw [isFeasibleCommonAlloc_iff, hRcP0]; refine ⟨fun _ ↦ by norm_num, ?_⟩; simp [c0]
  have he0_sq : ‖e0‖ ^ 2 = 1 := by
    dsimp only [e0]
    rw [RSMAPrecoder.norm_toEuclidean_sq, RSMAPrecoder.frobNormSq_def, vecNormSq_def,
      Fin.sum_univ_two]
    simp [e0Vec, vecNormSq_def]
  have he0_norm : ‖e0‖ = 1 := by nlinarith [norm_nonneg e0]
  have he0_1 : e0 (1, none) = 0 := by
    dsimp only [e0]; rw [RSMAPrecoder.toEuclidean_apply_none]; simp [e0Vec]
  have hstep_pos : ∀ (P : RSMAPrecoder 2 2) (t : ℝ), 0 < (P.pc 1).re →
      0 < ‖P.toEuclidean + t • e0‖ ∧ 0 < ((RSMAPrecoder.ofEuclidean
        (psgaUpdate 1 (fun x ↦ ‖x‖) P.toEuclidean e0 t)).pc 1).re := by
    intro P t hPre
    let z := P.toEuclidean + t • e0
    have hz1 : z (1, none) = P.pc 1 := by
      dsimp only [z]
      rw [PiLp.add_apply, PiLp.smul_apply, RSMAPrecoder.toEuclidean_apply_none, he0_1, smul_zero,
        add_zero]
    have hz_ne : z ≠ 0 := fun h0 ↦ by
      have hcoord : z (1, none) = 0 := by rw [h0]; rfl
      rw [hz1] at hcoord
      have hre : (P.pc 1).re = 0 := by rw [hcoord, Complex.zero_re]
      linarith
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    refine ⟨hz_pos, ?_⟩
    rw [RSMAPrecoder.ofEuclidean_pc, psgaUpdate_def, frobProject_def, PiLp.smul_apply, hz1,
      Real.sqrt_one]
    change 0 < ((1 / ‖z‖ : ℝ) • P.pc 1).re
    rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos (div_pos one_pos hz_pos) hPre
  have hpc1_re_pos : ∀ v : ℕ,
      0 < ((mmfAltOptSeq γ PT αArmijo β tMin m Rc Rp hRc subgrad P0 c0 v).1.pc 1).re := by
    intro v; induction v with
    | zero => rw [mmfAltOptSeq_zero]; simp [P0]
    | succ v ih => rw [mmfAltOptSeq_succ, mmfAltOptStep_def]; exact (hstep_pos _ _ ih).2
  have hpos : ∀ v : ℕ,
      let Pv := (mmfAltOptSeq γ PT αArmijo β tMin m Rc Rp hRc subgrad P0 c0 v).1
      let cMid := commonRateAllocGeneral (Rc Pv) (Rp Pv) (hRc Pv)
      let α := commonRateShare cMid (Rc Pv)
      let gE : EuclideanSpace ℂ (Fin 2 × Option (Fin 2)) → ℝ := fun x ↦ lseMinApprox γ
        (fun k ↦ α k * Rc (RSMAPrecoder.ofEuclidean x) + Rp (RSMAPrecoder.ofEuclidean x) k)
      let ΔP := subgrad Pv α
      let t := backtrackingStepSize gE PT (fun x ↦ ‖x‖) αArmijo β tMin Pv.toEuclidean ΔP m
      0 < ‖Pv.toEuclidean + t • ΔP‖ := fun v ↦ (hstep_pos _ _ (hpc1_re_pos v)).1
  have hB : ∀ (P : RSMAPrecoder 2 2) (c : Fin 2 → ℝ),
      P.frobNormSq = 1 → IsFeasibleCommonAlloc (Rc P) c →
        lseMinApprox (-1) (fun k ↦ c k + Rp P k) ≤ 3 := fun P c hPsq hc ↦ by
    have hgap := (lseMinApprox_gap_bounds (fun k ↦ c k + Rp P k) (by norm_num : (-1 : ℝ) < 0)).1
    have hmin := pointwiseMin_le (fun k ↦ c k + Rp P k) 0
    have hc_le := hc.le_rate 0
    have hnormSq : Complex.normSq (P.pc 0) ≤ P.frobNormSq := by
      rw [RSMAPrecoder.frobNormSq_def, vecNormSq_def, Fin.sum_univ_two]
      have h1 := Complex.normSq_nonneg (P.pc 1)
      have h2 : 0 ≤ ∑ k : Fin 2, vecNormSq (P.p k) := Finset.sum_nonneg fun _ _ ↦ vecNormSq_nonneg _
      linarith
    have hRp0 : Rp P 0 = 1 := rfl
    have hRc_le : Rc P ≤ 2 := by dsimp only [Rc]; linarith
    linarith
  have hsubgrad_ne :
      subgrad P0 (commonRateShare (commonRateAllocGeneral (Rc P0) (Rp P0) (hRc P0)) (Rc P0)) ≠
        0 := fun h0 ↦ by
    have hn : ‖e0‖ = 0 := by simpa [subgrad] using congrArg norm h0
    linarith [he0_norm]
  have hcMid0 : commonRateAllocGeneral (Rc P0) (Rp P0) (hRc P0) = fun _ ↦ 1 / 2 := by
    have hmono : Monotone (Rp P0) := fun _ _ _ ↦ le_rfl
    rw [commonRateAllocGeneral_eq_of_monotone (Rc P0) (hRc P0) hmono]
    have hw1 : waterLevel (Rc P0) (Rp P0) (1 : Fin 2) = 3 / 2 := by
      have hfilt : Finset.univ.filter (· ≤ (1 : Fin 2)) = Finset.univ := by
        ext k; simp [Fin.le_iff_val_le_val]; omega
      rw [waterLevel_def, hfilt, hRcP0]; simp [Rp]; norm_num
    have hval1 : IsValidPrefix (Rc P0) (Rp P0) 1 := by
      rw [isValidPrefix_iff_le_waterLevel_of_monotone hmono, hw1]; norm_num [Rp]
    have hm1 : optPrefixIdx (Rc P0) (Rp P0) (hRc P0) = 1 := le_antisymm
      (Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp (optPrefixIdx (Rc P0) (Rp P0) (hRc P0)).isLt))
      (le_optPrefixIdx_of_isValidPrefix (hRc P0) hval1)
    ext k; rw [commonRateAlloc_def, hm1, prefixCommonAlloc_of_le _ _ (by omega : k ≤ 1), hw1]
    norm_num [Rp]
  have hα0 : commonRateShare (commonRateAllocGeneral (Rc P0) (Rp P0) (hRc P0)) (Rc P0) =
      fun _ ↦ 1 / 2 := by ext k; rw [hcMid0, commonRateShare_apply, hRcP0]; norm_num
  let gE0 : EuclideanSpace ℂ (Fin 2 × Option (Fin 2)) → ℝ := fun x ↦ lseMinApprox (-1)
    (fun k ↦ (1 / 2 : ℝ) * Rc (RSMAPrecoder.ofEuclidean x) + Rp (RSMAPrecoder.ofEuclidean x) k)
  have hgE0_eq : ∀ x : EuclideanSpace ℂ (Fin 2 × Option (Fin 2)),
      gE0 x = (1 / 2 : ℝ) * Rc (RSMAPrecoder.ofEuclidean x) + 1 - Real.log 2 := fun x ↦ by
    have hconst := pointwiseMin_sub_lseMinApprox_const (L := 2) (by norm_num : (-1 : ℝ) ≠ 0)
      ((1 / 2 : ℝ) * Rc (RSMAPrecoder.ofEuclidean x) + 1)
    have hmin : pointwiseMin (fun _ : Fin 2 ↦ (1 / 2 : ℝ) * Rc (RSMAPrecoder.ofEuclidean x) + 1) =
        (1 / 2 : ℝ) * Rc (RSMAPrecoder.ofEuclidean x) + 1 := by simp [pointwiseMin]
    rw [hmin] at hconst; dsimp only [gE0, Rp]; linarith
  let z0 := P0.toEuclidean + ((1 / 2 : ℝ) ^ 0) • e0
  have hz0_0 : z0 (0, none) = 1 := by simp [z0, P0, e0, e0Vec]
  have hz0_1 : z0 (1, none) = 1 := by simp [z0, P0, e0, e0Vec]
  have hz0_p : ∀ k i : Fin 2, z0 (i, some k) = 0 := fun k i ↦ by simp [z0, P0, e0, e0Vec]
  have hz0_sq : ‖z0‖ ^ 2 = 2 := by
    rw [← RSMAPrecoder.frobNormSq_ofEuclidean z0, RSMAPrecoder.frobNormSq_def]
    simp [vecNormSq_def, Fin.sum_univ_two, hz0_0, hz0_1, hz0_p]; norm_num
  have hz0_norm : ‖z0‖ = Real.sqrt 2 := by rw [← hz0_sq, Real.sqrt_sq (norm_nonneg _)]
  have hRc_next : Rc (RSMAPrecoder.ofEuclidean (psgaUpdate 1 (fun x ↦ ‖x‖) P0.toEuclidean e0
      ((1 / 2 : ℝ) ^ 0))) = 3 / 2 := by
    dsimp only [Rc]
    rw [RSMAPrecoder.ofEuclidean_pc, psgaUpdate_def, frobProject_def, PiLp.smul_apply,
      Real.sqrt_one]
    change Complex.normSq ((1 / ‖z0‖ : ℝ) • z0 (0, none)) + 1 = 3 / 2
    rw [hz0_0, hz0_norm, Complex.real_smul, mul_one, Complex.normSq_ofReal, div_mul_div_comm,
      one_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  let t0 := backtrackingStepSize gE0 1 (fun x ↦ ‖x‖) (1 / 8) (1 / 2) (1 / 2) P0.toEuclidean e0 1
  have ht0_spec := backtrackingStepSize_satisfies gE0 1 (fun x ↦ ‖x‖) (1 / 8) (1 / 2) (1 / 2)
    P0.toEuclidean e0 1 (by norm_num) (by norm_num) (by norm_num)
  have harm : gE0 P0.toEuclidean + (1 / 8 : ℝ) * ((1 / 2 : ℝ) ^ 0) * ‖e0‖ ^ 2 <
      gE0 (psgaUpdate 1 (fun x ↦ ‖x‖) P0.toEuclidean e0 ((1 / 2 : ℝ) ^ 0)) := by
    rw [hgE0_eq, hgE0_eq, RSMAPrecoder.ofEuclidean_toEuclidean, hRcP0, hRc_next, he0_sq]; linarith
  have ht0_pos : 0 < t0 :=
    ((isBacktrackingStepSize_iff.mp ht0_spec.1).resolve_right
      (fun h0 ↦ ht0_spec.2 h0 0 (by norm_num) harm)).1
  have he0_0 : e0 (0, none) = 1 := by
    dsimp only [e0]; rw [RSMAPrecoder.toEuclidean_apply_none]; simp [e0Vec]
  have hRc_seq1_gt :
      1 < Rc (mmfAltOptSeq γ PT αArmijo β tMin m Rc Rp hRc subgrad P0 c0 1).1 := by
    rw [mmfAltOptSeq_succ, mmfAltOptSeq_zero, mmfAltOptStep_def]; dsimp only; rw [hα0]
    change 1 < Rc (RSMAPrecoder.ofEuclidean (psgaUpdate 1 (fun x ↦ ‖x‖) P0.toEuclidean e0 t0))
    dsimp only [Rc]
    rw [RSMAPrecoder.ofEuclidean_pc, psgaUpdate_def, frobProject_def, PiLp.smul_apply,
      Real.sqrt_one]
    let zt := P0.toEuclidean + t0 • e0
    have hzt_pos : 0 < ‖zt‖ := (hstep_pos P0 t0 (by simp [P0])).1
    have hzt0 : zt (0, none) = (t0 : ℂ) := by
      dsimp only [zt]
      rw [PiLp.add_apply, PiLp.smul_apply, RSMAPrecoder.toEuclidean_apply_none, he0_0,
        Complex.real_smul, mul_one]
      simp [P0]
    change 1 < Complex.normSq ((1 / ‖zt‖ : ℝ) • zt (0, none)) + 1
    rw [hzt0, Complex.real_smul, ← Complex.ofReal_mul, Complex.normSq_ofReal]
    have hq_pos : 0 < 1 / ‖zt‖ * t0 := mul_pos (div_pos one_pos hzt_pos) ht0_pos
    linarith [mul_pos hq_pos hq_pos]
  have hRc_seq0 : Rc (mmfAltOptSeq γ PT αArmijo β tMin m Rc Rp hRc subgrad P0 c0 0).1 = 1 := by
    rw [mmfAltOptSeq_zero]; exact hRcP0
  have hRc_lt : Rc (mmfAltOptSeq γ PT αArmijo β tMin m Rc Rp hRc subgrad P0 c0 0).1 <
      Rc (mmfAltOptSeq γ PT αArmijo β tMin m Rc Rp hRc subgrad P0 c0 1).1 := by
    rw [hRc_seq0]; exact hRc_seq1_gt
  have hRc_ne : Rc (mmfAltOptSeq γ PT αArmijo β tMin m Rc Rp hRc subgrad P0 c0 0).1 ≠
      Rc (mmfAltOptSeq γ PT αArmijo β tMin m Rc Rp hRc subgrad P0 c0 1).1 := ne_of_lt hRc_lt
  have hconc := mmf_lse_altOpt_tendsto (γ := γ) (by norm_num : γ < 0) hRc (PT := PT)
    (αArmijo := αArmijo) (β := β) (tMin := tMin) (B := B) (ε := ε) (m := m)
    subgrad P0 c0 (by norm_num) hP0 hc0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hpos hB (by norm_num)
  exact ⟨γ, PT, αArmijo, β, tMin, B, ε, m, Rc, Rp, hRc, subgrad, P0, c0,
    by norm_num, by norm_num, hP0, hc0, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, hpos, hB, by norm_num, hsubgrad_ne, hRc_lt, hRc_ne, hconc⟩

end ConstructiveAlgorithm4

end Papers.arxiv_2506_12668

end
