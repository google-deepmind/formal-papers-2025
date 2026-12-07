module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangcheng Zhang, Yige Hong, Weina Wang,
   "Projection-based Lyapunov method for fully heterogeneous weakly-coupled MDPs",
   arXiv:2502.06072 (v6), https://arxiv.org/abs/2502.06072v6. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06072.FiniteTimeBound

import TauCeti.Probability.Kernel.IonescuTulcea.Traj

/-!
# Generalization to Unbounded-Mixing Arm Fractions (Remark 1)

This module formalizes Remark 1 of Section 4 of `arXiv:2502.06072v6`: when a fraction
$g(N) = (N - |G|) / N$ of arms have unbounded mixing times while the remaining arms $i \in G$
satisfy Assumption 1 with mixing-time bound $\tau$ (possibly scaling with $N$), reassigning the
unbounded-mixing arms to the ignored tail (playing `zeroAction`) and applying Theorem 1 to the
sub-WCMDP on $G$ yields
$$R^*(N, \bm{S}_0) - R(\pi, \bm{S}_0) \le
10^{11} \frac{K^5 \max\{r_{\max}, c_{\max}\}^7 \tau^4}{\alpha_{\min}^6 \sqrt{N}}
+ 2 r_{\max} g(N).$$
In particular, this modified policy is asymptotically optimal whenever $g(N) \to 0$ and
$\tau(N) = o(N^{1/8})$ (equivalently $\tau(N)^4 / \sqrt{N} \to 0$).

## Main declarations

* `Papers.arxiv_2502_06072.WCMDP.subWCMDP`,
  `Papers.arxiv_2502_06072.WCMDP.liftStationaryPolicy`,
  `Papers.arxiv_2502_06072.WCMDP.subsetIDPolicy`: restricted WCMDP on an arm subset, policy
  lifting (padding excluded arms with `zeroAction`), and modified ID policy for Remark 1.
* `Papers.arxiv_2502_06072.WCMDP.pathLaw_map_restrictPath`: marginal trajectory projection of
  a lifted stationary policy onto the sub-WCMDP trajectory law.
* `Papers.arxiv_2502_06072.WCMDP.subsetIDPolicy_optimalityGap_le`: explicit optimality-gap bound
  with a fraction `(N - G.card : ℝ) / N` of unbounded-mixing arms (Remark 1).
* `Papers.arxiv_2502_06072.WCMDP.tendsto_subsetIDPolicy_optimalityGap_zero`,
  `Papers.arxiv_2502_06072.WCMDP.tendsto_subsetIDPolicy_optimalityGap_zero_of_pow_eight`:
  asymptotic optimality when $g(N) \to 0$ and $\tau(N) = o(N^{1/8})$.

## Source correspondence

Corresponds to Section 4 (Remark 1, `main.tex` lines 497–499) of `arXiv:2502.06072v6`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Preorder ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2502_06072

namespace WCMDP

/-! ### 1. Subset WCMDP, LP Restriction, and Policy Lifting -/

section SubWCMDPDefs

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
  {N K : ℕ} [NeZero N] [NeZero K]

/-- Sub-WCMDP obtained by restricting `M` along an embedding `incl : Fin N₁ → Fin N`, scaling
per-arm budget limits to preserve the total system budget `M.budget k * N = M_sub.budget k * N₁`. -/
noncomputable def subWCMDP (M : WCMDP S A N K) {N₁ : ℕ} [NeZero N₁]
    (incl : Fin N₁ → Fin N) : WCMDP S A N₁ K where
  kernel j := M.kernel (incl j)
  isMDPKernel j := M.isMDPKernel (incl j)
  reward j := M.reward (incl j)
  cost k j := M.cost k (incl j)
  cost_nonneg k j := M.cost_nonneg k (incl j)
  zeroAction := M.zeroAction
  cost_zeroAction k j := M.cost_zeroAction k (incl j)
  budget k := M.budget k * ((N : ℝ) / N₁)
  budget_pos k :=
    mul_pos (M.budget_pos k) (div_pos (Nat.cast_pos.mpr (NeZero.pos N))
      (Nat.cast_pos.mpr (NeZero.pos N₁)))

lemma subWCMDP_rMax_le (M : WCMDP S A N K) {N₁ : ℕ} [NeZero N₁] (incl : Fin N₁ → Fin N) :
    (M.subWCMDP incl).rMax ≤ M.rMax := by
  rw [rMax_def, ← NNReal.coe_mk M.rMax M.rMax_nonneg, NNReal.coe_le_coe]
  refine Finset.sup_le fun p _ ↦ ?_
  rw [← NNReal.coe_le_coe, NNReal.coe_mk]
  exact M.abs_reward_le_rMax (incl p.1) p.2.1 p.2.2

lemma subWCMDP_cMax_le (M : WCMDP S A N K) {N₁ : ℕ} [NeZero N₁] (incl : Fin N₁ → Fin N) :
    (M.subWCMDP incl).cMax ≤ M.cMax := by
  rw [cMax_def, ← NNReal.coe_mk M.cMax M.cMax_nonneg, NNReal.coe_le_coe]
  refine Finset.sup_le fun p _ ↦ ?_
  rw [← NNReal.coe_le_coe, NNReal.coe_mk]
  change |M.cost p.1 (incl p.2.1) p.2.2.1 p.2.2.2| ≤ M.cMax
  rw [abs_of_nonneg (M.cost_nonneg p.1 (incl p.2.1) p.2.2.1 p.2.2.2)]
  exact M.cost_le_cMax p.1 (incl p.2.1) p.2.2.1 p.2.2.2

lemma alphaMin_le_subWCMDP (M : WCMDP S A N K) {N₁ : ℕ} [NeZero N₁]
    {incl : Fin N₁ → Fin N} (hinj : Function.Injective incl) :
    M.αMin ≤ (M.subWCMDP incl).αMin := by
  have hcard : N₁ ≤ N := by simpa using Fintype.card_le_of_injective incl hinj
  have hN₁pos : (0 : ℝ) < N₁ := Nat.cast_pos.mpr (NeZero.pos N₁)
  have hratio : 1 ≤ (N : ℝ) / N₁ := (one_le_div hN₁pos).mpr (Nat.cast_le.mpr hcard)
  rw [αMin_def]
  exact (Finset.le_inf'_iff _ _).mpr fun k _ ↦
    (M.αMin_le_budget k).trans (le_mul_of_one_le_right (M.budget_pos k).le hratio)

/-- Restrict a fluid LP variable `y` along `incl : Fin N₁ → Fin N`. -/
def subLPSol {N₁ N : ℕ} (y : Fin N → S → A → ℝ) (incl : Fin N₁ → Fin N) :
    Fin N₁ → S → A → ℝ :=
  fun j ↦ y (incl j)

lemma isLPFeasible_subLPSol {M : WCMDP S A N K} {y : Fin N → S → A → ℝ} (hy : M.IsLPFeasible y)
    {N₁ : ℕ} [NeZero N₁] {incl : Fin N₁ → Fin N} (hinj : Function.Injective incl) :
    (M.subWCMDP incl).IsLPFeasible (subLPSol y incl) := by
  refine ⟨fun j s a ↦ hy.nonneg (incl j) s a, fun j ↦ hy.sum_eq_one (incl j),
    fun j s ↦ hy.stationarity (incl j) s, fun k ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hN₁pos : (0 : ℝ) < N₁ := Nat.cast_pos.mpr (NeZero.pos N₁)
  have hsum_img : (∑ j : Fin N₁, ∑ s : S, ∑ a : A, y (incl j) s a * M.cost k (incl j) s a) =
      ∑ i ∈ Finset.univ.image incl, ∑ s : S, ∑ a : A, y i s a * M.cost k i s a := by
    rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ hinj h)]
  have hsum_le : (∑ j : Fin N₁, ∑ s : S, ∑ a : A, y (incl j) s a * M.cost k (incl j) s a) ≤
      M.budget k * N := by
    rw [hsum_img]
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun i : Fin N ↦ ∑ s : S, ∑ a : A, y i s a * M.cost k i s a)
      (Finset.subset_univ (Finset.univ.image incl))
      (fun i _ _ ↦ Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun a _ ↦
        mul_nonneg (hy.nonneg i s a) (M.cost_nonneg k i s a))
    have hbud := hy.budget_le k
    rw [one_div, inv_mul_le_iff₀ hNpos, mul_comm] at hbud
    exact hsub.trans hbud
  change (1 / (N₁ : ℝ)) * ∑ j : Fin N₁, ∑ s : S, ∑ a : A,
      y (incl j) s a * M.cost k (incl j) s a ≤ M.budget k * ((N : ℝ) / N₁)
  rw [one_div, inv_mul_le_iff₀ hN₁pos]
  calc
    (∑ j : Fin N₁, ∑ s : S, ∑ a : A, y (incl j) s a * M.cost k (incl j) s a)
        ≤ M.budget k * N := hsum_le
    _ = (N₁ : ℝ) * (M.budget k * ((N : ℝ) / N₁)) := by field_simp [hN₁pos.ne']

lemma singleArmPolicy_subWCMDP (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    (hy : M.IsLPFeasible y) {N₁ : ℕ} [NeZero N₁] {incl : Fin N₁ → Fin N}
    (hinj : Function.Injective incl) (j : Fin N₁) (s : S) :
    (M.subWCMDP incl).singleArmPolicy (subLPSol y incl) (isLPFeasible_subLPSol hy hinj) j s =
      M.singleArmPolicy y hy (incl j) s := by
  ext a
  apply (ENNReal.toReal_eq_toReal_iff'
    ((M.subWCMDP incl).singleArmPolicy _ _ j s |>.apply_ne_top a)
    (M.singleArmPolicy y hy (incl j) s |>.apply_ne_top a)).mp
  rw [singleArmPolicy_apply_toReal, singleArmPolicy_apply_toReal]
  rfl

lemma armTransitionMatrix_subWCMDP (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    (hy : M.IsLPFeasible y) {N₁ : ℕ} [NeZero N₁] {incl : Fin N₁ → Fin N}
    (hinj : Function.Injective incl) (j : Fin N₁) :
    (M.subWCMDP incl).armTransitionMatrix (subLPSol y incl) (isLPFeasible_subLPSol hy hinj) j =
      M.armTransitionMatrix y hy (incl j) := by
  ext s s'
  rw [armTransitionMatrix_apply, armTransitionMatrix_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [M.singleArmPolicy_subWCMDP hy hinj j s]
  rfl

lemma isUniformlyMixingUnichain_subWCMDP (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    {hy : M.IsLPFeasible y} {N₁ : ℕ} [NeZero N₁] {incl : Fin N₁ → Fin N}
    (hinj : Function.Injective incl) {τ : ℕ} (hτ : 1 ≤ τ)
    (hu : ∀ j : Fin N₁, (M.armTransitionMatrix y hy (incl j)).IsUnichain)
    (hap : ∀ j : Fin N₁,
      IsClosedClassAperiodic (M.armTransitionMatrix y hy (incl j)) (hu j))
    (hmix : ∀ j : Fin N₁,
      (M.armTransitionMatrix y hy (incl j)).mixingTime
        (armStationaryDist y (incl j)) (1 / (2 * Real.exp 1)) ≤ τ) :
    (M.subWCMDP incl).IsUniformlyMixingUnichain (subLPSol y incl)
      (isLPFeasible_subLPSol hy hinj) τ where
  tau_pos := hτ
  unichain j := by
    rw [M.armTransitionMatrix_subWCMDP hy hinj j]
    exact hu j
  aperiodic j := by
    have heq := M.armTransitionMatrix_subWCMDP hy hinj j
    intro x hx
    have hx' : x ∈ (hu j).uniqueClosedClass := by
      have hU : (hu j).uniqueClosedClass = (heq ▸ hu j).uniqueClosedClass := by
        cases heq; rfl
      rwa [hU]
    obtain ⟨N₀, hN₀⟩ := hap j x hx'
    exact ⟨N₀, fun k hk ↦ by rw [heq]; exact hN₀ k hk⟩
  mixingTime_le j := by
    rw [M.armTransitionMatrix_subWCMDP hy hinj j]
    exact hmix j

lemma lpObj_sub_subWCMDP_le (M : WCMDP S A N K) {y : Fin N → S → A → ℝ} (hy : M.IsLPFeasible y)
    {N₁ : ℕ} [NeZero N₁] {incl : Fin N₁ → Fin N} (hinj : Function.Injective incl) :
    M.lpObj y - ((N₁ : ℝ) / N) * (M.subWCMDP incl).lpObj (subLPSol y incl) ≤
      M.rMax * ((N - N₁ : ℕ) : ℝ) / N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hN₁pos : (0 : ℝ) < N₁ := Nat.cast_pos.mpr (NeZero.pos N₁)
  have hcard : N₁ ≤ N := by simpa using Fintype.card_le_of_injective incl hinj
  let armExp : Fin N → ℝ := fun i ↦ ∑ s : S, ∑ a : A, y i s a * M.reward i s a
  have harm_le : ∀ i : Fin N, armExp i ≤ M.rMax := fun i ↦ by
    calc
      armExp i ≤ ∑ s : S, ∑ a : A, y i s a * M.rMax :=
        Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (M.abs_reward_le_rMax i s a))
            (hy.nonneg i s a)
      _ = M.rMax := by simp_rw [← Finset.sum_mul, hy.sum_eq_one i, one_mul]
  let img : Finset (Fin N) := Finset.univ.image incl
  have himg_card : img.card = N₁ := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hcompl_card : (Finset.univ \ img).card = N - N₁ := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      himg_card]
  have hsub_lp : ((N₁ : ℝ) / N) * (M.subWCMDP incl).lpObj (subLPSol y incl) =
      (1 / (N : ℝ)) * ∑ i ∈ img, armExp i := by
    rw [lpObj_def]
    have hsum_eq : (∑ j : Fin N₁, ∑ s : S, ∑ a : A,
        subLPSol y incl j s a * (M.subWCMDP incl).reward j s a) = ∑ i ∈ img, armExp i := by
      simpa [img, armExp, subLPSol, subWCMDP] using
        (Finset.sum_image (f := armExp) (g := incl) fun j₁ _ j₂ _ h ↦ hinj h).symm
    rw [hsum_eq]
    field_simp [hNpos.ne', hN₁pos.ne']
  have hsplit : (∑ i : Fin N, armExp i) =
      (∑ i ∈ img, armExp i) + ∑ i ∈ Finset.univ \ img, armExp i := by
    rw [← Finset.sum_sdiff (Finset.subset_univ img), add_comm]
  rw [hsub_lp, lpObj_def, hsplit, mul_add, add_sub_cancel_left]
  calc
    (1 / (N : ℝ)) * ∑ i ∈ Finset.univ \ img, armExp i
        ≤ (1 / (N : ℝ)) * ∑ _i ∈ Finset.univ \ img, M.rMax :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ harm_le i)
            (one_div_nonneg.mpr hNpos.le)
    _ = M.rMax * ((N - N₁ : ℕ) : ℝ) / N := by
          rw [Finset.sum_const, hcompl_card, nsmul_eq_mul]
          ring

end SubWCMDPDefs

section LiftActionDefs

/-- Extend an action profile `a₁ : Fin N₁ → A` to `Fin N → A` by setting `z` outside
`Set.range incl`. -/
noncomputable def liftAction {A : Type*} {N₁ N : ℕ} (incl : Fin N₁ → Fin N) (z : A)
    (a₁ : Fin N₁ → A) : Fin N → A := fun i ↦
  by
    classical
    exact if h : ∃ j : Fin N₁, incl j = i then a₁ h.choose else z

@[simp]
lemma liftAction_incl {A : Type*} {N₁ N : ℕ} {incl : Fin N₁ → Fin N}
    (hinj : Function.Injective incl) (z : A) (a₁ : Fin N₁ → A) (j : Fin N₁) :
    liftAction incl z a₁ (incl j) = a₁ j := by
  classical
  have h : ∃ j' : Fin N₁, incl j' = incl j := ⟨j, rfl⟩
  simp only [liftAction, h, ↓reduceDIte]
  exact congrArg a₁ (hinj h.choose_spec)

lemma liftAction_of_notMem {A : Type*} {N₁ N : ℕ} (incl : Fin N₁ → Fin N) (z : A)
    (a₁ : Fin N₁ → A) {i : Fin N} (hi : i ∉ Finset.univ.image incl) :
    liftAction incl z a₁ i = z := by
  classical
  have hnot : ¬ ∃ j : Fin N₁, incl j = i := fun ⟨j, hj⟩ ↦
    hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
  simp [liftAction, hnot]

end LiftActionDefs

section SubWCMDPLift

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
  {N K : ℕ} [NeZero N] [NeZero K]

/-- Lift a stationary Markov policy `π₁` on `M.subWCMDP incl` to `M` by playing `M.zeroAction`
on all arms outside `Set.range incl`. -/
noncomputable def liftStationaryPolicy (M : WCMDP S A N K) {N₁ : ℕ} [NeZero N₁]
    (incl : Fin N₁ → Fin N) (hinj : Function.Injective incl)
    (π₁ : StationaryPolicy (M.subWCMDP incl)) : StationaryPolicy M where
  actionPMF s := (π₁.actionPMF fun j ↦ s (incl j)).map (liftAction incl M.zeroAction)
  feasible s a ha k := by
    rw [PMF.support_map, Set.mem_image] at ha
    rcases ha with ⟨a₁, ha₁, rfl⟩
    have hfeas := π₁.feasible (fun j ↦ s (incl j)) a₁ ha₁ k
    let img : Finset (Fin N) := Finset.univ.image incl
    have hsplit : (∑ i : Fin N, M.cost k i (s i) (liftAction incl M.zeroAction a₁ i)) =
        (∑ i ∈ img, M.cost k i (s i) (liftAction incl M.zeroAction a₁ i)) +
          ∑ i ∈ Finset.univ \ img, M.cost k i (s i) (liftAction incl M.zeroAction a₁ i) := by
      rw [← Finset.sum_sdiff (Finset.subset_univ img), add_comm]
    have htail : (∑ i ∈ Finset.univ \ img,
        M.cost k i (s i) (liftAction incl M.zeroAction a₁ i)) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [liftAction_of_notMem incl M.zeroAction a₁ (Finset.mem_sdiff.mp hi).2, M.cost_zeroAction]
    have himg : (∑ i ∈ img, M.cost k i (s i) (liftAction incl M.zeroAction a₁ i)) =
        ∑ j : Fin N₁, (M.subWCMDP incl).cost k j (s (incl j)) (a₁ j) := by
      rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ hinj h)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [liftAction_incl hinj]
      rfl
    have hN₁ne : ((N₁ : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N₁)
    rw [hsplit, htail, add_zero, himg]
    refine hfeas.trans_eq ?_
    change M.budget k * ((N : ℝ) / N₁) * N₁ = M.budget k * N
    field_simp [hN₁ne]

/-- Modified ID policy for Remark 1: if `G` is nonempty, runs `idPolicyWithReassignment` on the
sub-WCMDP on `G` and plays `M.zeroAction` on the remaining arms; if `G = ∅`, plays `M.zeroAction`
on all arms. -/
noncomputable def subsetIDPolicy (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (G : Finset (Fin N)) : StationaryPolicy M :=
  if hG : G.Nonempty then
    have : NeZero G.card := ⟨hG.card_pos.ne'⟩
    let incl : Fin G.card → Fin N := fun j ↦ (G.orderIsoOfFin rfl j).1
    have hinj : Function.Injective incl :=
      Subtype.val_injective.comp (G.orderIsoOfFin rfl).injective
    M.liftStationaryPolicy incl hinj
      ((M.subWCMDP incl).idPolicyWithReassignment (subLPSol y incl)
        (isLPFeasible_subLPSol hy hinj))
  else
    ⟨fun _ ↦ PMF.pure (fun _ ↦ M.zeroAction), fun s a ha ↦ by
      rw [PMF.support_pure, Set.mem_singleton_iff] at ha
      subst ha
      exact M.isFeasibleAction_zeroAction s⟩

end SubWCMDPLift

/-! ### 2. Trajectory Marginal Projection onto Sub-WCMDP -/

section MarginalProjection

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
  {N K : ℕ} [NeZero N] [NeZero K]

/-- Restrict a system vector `x : Fin N → α` to the coordinates indexed by `incl`. -/
def restrictProfile {α : Type*} {N₁ N : ℕ} (incl : Fin N₁ → Fin N)
    (x : Fin N → α) : Fin N₁ → α :=
  fun j ↦ x (incl j)

/-- Restrict a state-action profile pair along `incl`. -/
def restrictPair {S A : Type*} {N₁ N : ℕ} (incl : Fin N₁ → Fin N) :
    (Fin N → S) × (Fin N → A) → (Fin N₁ → S) × (Fin N₁ → A) :=
  fun p ↦ (restrictProfile incl p.1, restrictProfile incl p.2)

/-- Restrict an infinite state-action trajectory along `incl`. -/
def restrictPath {S A : Type*} {N₁ N : ℕ} (incl : Fin N₁ → Fin N) :
    (ℕ → (Fin N → S) × (Fin N → A)) → (ℕ → (Fin N₁ → S) × (Fin N₁ → A)) :=
  fun ω t ↦ restrictPair incl (ω t)

private def prefixRestrict {S A : Type*} {N₁ N : ℕ} (incl : Fin N₁ → Fin N) (n : ℕ) :
    (Finset.Iic n → (Fin N → S) × (Fin N → A)) →
      (Finset.Iic n → (Fin N₁ → S) × (Fin N₁ → A)) :=
  fun h k ↦ restrictPair incl (h k)

private lemma measurable_restrictPair {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {N₁ N : ℕ} (incl : Fin N₁ → Fin N) :
    Measurable (restrictPair (S := S) (A := A) incl) :=
  ((Measurable.of_eval fun j ↦ measurable_pi_apply (incl j)).comp measurable_fst).prodMk
    ((Measurable.of_eval fun j ↦ measurable_pi_apply (incl j)).comp measurable_snd)

private lemma measurable_restrictPath {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {N₁ N : ℕ} (incl : Fin N₁ → Fin N) :
    Measurable (restrictPath (S := S) (A := A) incl) :=
  Measurable.of_eval fun t ↦ (measurable_restrictPair incl).comp (measurable_pi_apply t)

private lemma measurable_prefixRestrict {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {N₁ N : ℕ} (incl : Fin N₁ → Fin N) (n : ℕ) :
    Measurable (prefixRestrict (S := S) (A := A) incl n) :=
  Measurable.of_eval fun k ↦ (measurable_restrictPair incl).comp (measurable_pi_apply k)

private lemma nextStatePMF_restrict (M : WCMDP S A N K) {N₁ : ℕ} [NeZero N₁]
    {incl : Fin N₁ → Fin N} (hinj : Function.Injective incl)
    (s : Fin N → S) (a : Fin N → A) :
    (M.nextStatePMF s a).map (restrictProfile incl) =
      (M.subWCMDP incl).nextStatePMF (restrictProfile incl s) (restrictProfile incl a) := by
  classical
  ext u
  rw [PMF.map_apply, tsum_fintype]
  let g : (i : Fin N) → S → ℝ≥0∞ := fun i s' ↦
    if h : ∃ j : Fin N₁, incl j = i then
      if s' = u h.choose then ENNReal.ofReal (M.kernel i (s i) (a i) s') else 0
    else ENNReal.ofReal (M.kernel i (s i) (a i) s')
  have hterm : ∀ s' : Fin N → S,
      (if u = restrictProfile incl s' then M.nextStatePMF s a s' else 0) =
        ∏ i : Fin N, g i (s' i) := fun s' ↦ by
    by_cases hu : u = restrictProfile incl s'
    · simp only [hu, ↓reduceIte, nextStatePMF_apply]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only [g]
      split_ifs with h heq
      · rfl
      · exfalso
        have hi : s' i = s' (incl h.choose) := congrArg s' h.choose_spec.symm
        exact heq (hi.trans (congrFun hu h.choose).symm)
      · rfl
    · simp only [hu, ↓reduceIte]
      have hne : ∃ j : Fin N₁, s' (incl j) ≠ u j := by
        by_contra hall
        push Not at hall
        exact hu (funext fun j ↦ (hall j).symm)
      rcases hne with ⟨j, hj⟩
      refine (Finset.prod_eq_zero (Finset.mem_univ (incl j)) ?_).symm
      have hdom : ∃ j' : Fin N₁, incl j' = incl j := ⟨j, rfl⟩
      have hch : hdom.choose = j := hinj hdom.choose_spec
      simp only [g, hdom, ↓reduceDIte, hch, hj, ↓reduceIte]
  trans ∑ s' : Fin N → S, ∏ i : Fin N, g i (s' i)
  · refine Finset.sum_congr rfl fun s' _ ↦ by convert hterm s'
  rw [← Fintype.prod_sum g]
  let img : Finset (Fin N) := Finset.univ.image incl
  have hsplit : (∏ i : Fin N, ∑ s' : S, g i s') =
      (∏ i ∈ img, ∑ s' : S, g i s') * ∏ i ∈ Finset.univ \ img, ∑ s' : S, g i s' := by
    rw [← Finset.prod_sdiff (Finset.subset_univ img), mul_comm]
  have htail : (∏ i ∈ Finset.univ \ img, ∑ s' : S, g i s') = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hnot : ¬ ∃ j : Fin N₁, incl j = i := fun ⟨j, hj⟩ ↦
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
    simp only [g, hnot, ↓reduceDIte]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s' _ ↦ M.kernel_nonneg i (s i) (a i) s'),
      M.kernel_sum_eq_one, ENNReal.ofReal_one]
  have himg : (∏ i ∈ img, ∑ s' : S, g i s') =
      (M.subWCMDP incl).nextStatePMF (restrictProfile incl s) (restrictProfile incl a) u := by
    rw [Finset.prod_image (fun j₁ _ j₂ _ h ↦ hinj h), nextStatePMF_apply]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hdom : ∃ j' : Fin N₁, incl j' = incl j := ⟨j, rfl⟩
    have hch : hdom.choose = j := hinj hdom.choose_spec
    simp only [g, hdom, ↓reduceDIte, hch]
    rw [Finset.sum_eq_single (u j)]
    · simp; rfl
    · intro s' _ hs'; simp [hs']
    · intro hmem; exact absurd (Finset.mem_univ (u j)) hmem
  rw [hsplit, htail, mul_one, himg]

private lemma initPMF_lift_map (M : WCMDP S A N K) {N₁ : ℕ} [NeZero N₁]
    {incl : Fin N₁ → Fin N} (hinj : Function.Injective incl)
    (π₁ : StationaryPolicy (M.subWCMDP incl)) (s₀ : Fin N → S) :
    ((((M.liftStationaryPolicy incl hinj π₁).toHistoryPolicy.actionPMF 0 Fin.elim0 s₀).map
        fun a₀ ↦ (s₀, a₀)).map (restrictPair incl)) =
      (π₁.toHistoryPolicy.actionPMF 0 Fin.elim0 (restrictProfile incl s₀)).map
        fun a₀ ↦ (restrictProfile incl s₀, a₀) := by
  rw [StationaryPolicy.toHistoryPolicy_actionPMF, StationaryPolicy.toHistoryPolicy_actionPMF]
  dsimp only [liftStationaryPolicy]
  rw [PMF.map_comp, PMF.map_comp]
  congr 1
  funext a₁
  ext <;> simp [restrictPair, restrictProfile, hinj]

private lemma stepPMF_lift_map (M : WCMDP S A N K) {N₁ : ℕ} [NeZero N₁]
    {incl : Fin N₁ → Fin N} (hinj : Function.Injective incl)
    (π₁ : StationaryPolicy (M.subWCMDP incl)) (t : ℕ)
    (h : Finset.Iic t → (Fin N → S) × (Fin N → A)) :
    (let last := h ⟨t, Finset.mem_Iic.2 le_rfl⟩
     let hist : Fin (t + 1) → (Fin N → S) × (Fin N → A) :=
       fun k ↦ h ⟨k.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 k.2)⟩
     (M.nextStatePMF last.1 last.2).bind fun s' ↦
       ((M.liftStationaryPolicy incl hinj π₁).toHistoryPolicy.actionPMF (t + 1) hist s').map
         fun a' ↦ (s', a')).map (restrictPair incl) =
      let h₁ : Finset.Iic t → (Fin N₁ → S) × (Fin N₁ → A) := prefixRestrict incl t h
      let last₁ := h₁ ⟨t, Finset.mem_Iic.2 le_rfl⟩
      let hist₁ : Fin (t + 1) → (Fin N₁ → S) × (Fin N₁ → A) :=
        fun k ↦ h₁ ⟨k.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 k.2)⟩
      ((M.subWCMDP incl).nextStatePMF last₁.1 last₁.2).bind fun s₁' ↦
        (π₁.toHistoryPolicy.actionPMF (t + 1) hist₁ s₁').map fun a₁' ↦ (s₁', a₁') := by
  simp only [StationaryPolicy.toHistoryPolicy_actionPMF]
  dsimp only [liftStationaryPolicy]
  rw [PMF.map_bind]
  have hsub : ∀ s' : Fin N → S,
      PMF.map (restrictPair incl)
        (((π₁.actionPMF (fun j ↦ s' (incl j))).map (liftAction incl M.zeroAction)).map
          fun a' ↦ (s', a')) =
      (π₁.actionPMF (restrictProfile incl s')).map
        fun a₁' ↦ (restrictProfile incl s', a₁') := fun s' ↦ by
    rw [PMF.map_comp, PMF.map_comp]
    congr 1
    funext a₁'
    ext <;> simp [restrictPair, restrictProfile, hinj]
  change (M.nextStatePMF (h ⟨t, Finset.mem_Iic.2 le_rfl⟩).1
      (h ⟨t, Finset.mem_Iic.2 le_rfl⟩).2).bind
    (fun s' ↦ PMF.map (restrictPair incl)
      (((π₁.actionPMF (fun j ↦ s' (incl j))).map (liftAction incl M.zeroAction)).map
        fun a' ↦ (s', a'))) = _
  simp_rw [hsub]
  have hbm := (PMF.bind_map
    (M.nextStatePMF (h ⟨t, Finset.mem_Iic.2 le_rfl⟩).1
      (h ⟨t, Finset.mem_Iic.2 le_rfl⟩).2)
    (restrictProfile incl)
    (fun s₁' ↦ (π₁.actionPMF s₁').map fun a₁' ↦ (s₁', a₁'))).symm
  refine hbm.trans ?_
  rw [M.nextStatePMF_restrict hinj]
  rfl

private lemma measure_eq_of_map_frestrictLe' {α : Type*} [MeasurableSpace α]
    (μ ν : Measure (ℕ → α)) [IsFiniteMeasure μ] (huniv : μ Set.univ = ν Set.univ)
    (h : ∀ n : ℕ, μ.map (frestrictLe n) = ν.map (frestrictLe n)) : μ = ν := by
  refine MeasureTheory.ext_of_generate_finite (measurableCylinders fun _ : ℕ ↦ α)
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (fun s hs ↦ ?_) huniv
  obtain ⟨N, S, mS, rfl⟩ : ∃ N S, MeasurableSet S ∧ s = cylinder (Finset.Iic N) S := by
    simpa [measurableCylinders_nat] using hs
  have hcyl : cylinder (Finset.Iic N) S = frestrictLe (π := fun _ : ℕ ↦ α) N ⁻¹' S := rfl
  rw [hcyl, ← Measure.map_apply (measurable_frestrictLe N) mS,
    ← Measure.map_apply (measurable_frestrictLe N) mS, h N]

private lemma frestrictLe_succ_factor {α : Type*} (n : ℕ) :
    let glue : (Finset.Iic n → α) × α → (Finset.Iic (n + 1) → α) := fun p k ↦
      if hk : k.1 ≤ n then p.1 (⟨k.1, Finset.mem_Iic.2 hk⟩ : Finset.Iic n) else p.2
    frestrictLe (π := fun _ : ℕ ↦ α) (n + 1) =
      glue ∘ (fun ω : ℕ → α ↦ (frestrictLe n ω, ω (n + 1))) := by
  intro glue
  funext ω k
  rcases k with ⟨k, hk⟩
  dsimp only [Function.comp_apply, frestrictLe_apply]
  by_cases hkn : k ≤ n
  · simp only [glue, hkn, ↓reduceDIte]; rfl
  · have hkeq : k = n + 1 := by
      have := Finset.mem_Iic.mp hk
      omega
    subst hkeq
    simp only [glue, hkn, ↓reduceDIte]

private lemma measurable_glue {α : Type*} [MeasurableSpace α] (n : ℕ) :
    Measurable (fun (p : (Finset.Iic n → α) × α) (k : Finset.Iic (n + 1)) ↦
      if hk : k.1 ≤ n then p.1 (⟨k.1, Finset.mem_Iic.2 hk⟩ : Finset.Iic n) else p.2) :=
  Measurable.of_eval fun k ↦ by
    by_cases hk : k.1 ≤ n
    · simp only [hk, ↓reduceDIte]
      exact (measurable_pi_apply (⟨k.1, Finset.mem_Iic.2 hk⟩ : Finset.Iic n)).comp measurable_fst
    · simp only [hk, ↓reduceDIte]
      exact measurable_snd

/-- Pushing forward the path law of a lifted stationary policy on `M` along `restrictPath incl`
recovers the exact path law of `π₁` on `M.subWCMDP incl`. -/
theorem pathLaw_map_restrictPath (M : WCMDP S A N K) {N₁ : ℕ} [NeZero N₁]
    {incl : Fin N₁ → Fin N} (hinj : Function.Injective incl)
    (π₁ : StationaryPolicy (M.subWCMDP incl)) (s₀ : Fin N → S)
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] :
    (M.pathLaw (M.liftStationaryPolicy incl hinj π₁).toHistoryPolicy s₀).map
        (restrictPath incl) =
      (M.subWCMDP incl).pathLaw π₁.toHistoryPolicy (restrictProfile incl s₀) := by
  let π := M.liftStationaryPolicy incl hinj π₁
  have hfin : IsFiniteMeasure ((M.pathLaw π.toHistoryPolicy s₀).map (restrictPath incl)) :=
    ⟨by rw [Measure.map_apply (measurable_restrictPath incl) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]; exact ENNReal.one_lt_top⟩
  have huniv : ((M.pathLaw π.toHistoryPolicy s₀).map (restrictPath incl)) Set.univ =
      ((M.subWCMDP incl).pathLaw π₁.toHistoryPolicy (restrictProfile incl s₀)) Set.univ := by
    rw [Measure.map_apply (measurable_restrictPath incl) MeasurableSet.univ, Set.preimage_univ,
      measure_univ, measure_univ]
  refine measure_eq_of_map_frestrictLe' _ _ huniv fun n ↦ ?_
  have hpref : ∀ m : ℕ,
      ((M.pathLaw π.toHistoryPolicy s₀).map (restrictPath incl)).map (frestrictLe m) =
        ((M.pathLaw π.toHistoryPolicy s₀).map (frestrictLe m)).map
          (prefixRestrict incl m) := fun m ↦ by
    rw [Measure.map_map (measurable_frestrictLe m) (measurable_restrictPath incl),
      Measure.map_map (measurable_prefixRestrict incl m) (measurable_frestrictLe m)]
    rfl
  rw [hpref n]
  induction n with
  | zero =>
    simp_rw [pathLaw_def, Kernel.trajMeasure]
    rw [Measure.map_comp _ _ (measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp,
      Measure.map_comp _ _ (measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp,
      Measure.map_map (measurable_prefixRestrict incl 0) (MeasurableEquiv.measurable _)]
    have h0 : (prefixRestrict (S := S) (A := A) incl 0 ∘
        (MeasurableEquiv.piUnique fun _ : ↥(Finset.Iic (0 : ℕ)) ↦
          (Fin N → S) × (Fin N → A)).symm) =
        ((MeasurableEquiv.piUnique fun _ : ↥(Finset.Iic (0 : ℕ)) ↦
          (Fin N₁ → S) × (Fin N₁ → A)).symm ∘ restrictPair incl) := by
      funext p k
      rcases k with ⟨k, hk⟩
      have hk0 : k = 0 := Nat.le_zero.mp (Finset.mem_Iic.mp hk)
      subst hk0
      rfl
    rw [h0, ← Measure.map_map (MeasurableEquiv.measurable _) (measurable_restrictPair incl),
      PMF.toMeasure_map (restrictPair (S := S) (A := A) incl) _ (measurable_restrictPair incl),
      initPMF_lift_map]
  | succ n ih =>
    let stepL : (t : ℕ) → (Finset.Iic t → (Fin N → S) × (Fin N → A)) →
        PMF ((Fin N → S) × (Fin N → A)) := fun t h ↦
      let last := h ⟨t, Finset.mem_Iic.2 le_rfl⟩
      let hist : Fin (t + 1) → (Fin N → S) × (Fin N → A) :=
        fun k ↦ h ⟨k.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 k.2)⟩
      (M.nextStatePMF last.1 last.2).bind fun s' ↦
        (π.toHistoryPolicy.actionPMF (t + 1) hist s').map fun a' ↦ (s', a')
    let stepR : (t : ℕ) → (Finset.Iic t → (Fin N₁ → S) × (Fin N₁ → A)) →
        PMF ((Fin N₁ → S) × (Fin N₁ → A)) := fun t h ↦
      let last := h ⟨t, Finset.mem_Iic.2 le_rfl⟩
      let hist : Fin (t + 1) → (Fin N₁ → S) × (Fin N₁ → A) :=
        fun k ↦ h ⟨k.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 k.2)⟩
      ((M.subWCMDP incl).nextStatePMF last.1 last.2).bind fun s' ↦
        (π₁.toHistoryPolicy.actionPMF (t + 1) hist s').map fun a' ↦ (s', a')
    have hcompL := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure_of_sFinite
      (X := fun _ ↦ (Fin N → S) × (Fin N → A))
      (μ₀ := ((π.toHistoryPolicy.actionPMF 0 Fin.elim0 s₀).map fun a₀ ↦ (s₀, a₀)).toMeasure)
      (κ := fun t ↦ Kernel.ofPMF (stepL t)) n
    have hcompR := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure_of_sFinite
      (X := fun _ ↦ (Fin N₁ → S) × (Fin N₁ → A))
      (μ₀ := ((π₁.toHistoryPolicy.actionPMF 0 Fin.elim0 (restrictProfile incl s₀)).map
        fun a₀ ↦ (restrictProfile incl s₀, a₀)).toMeasure)
      (κ := fun t ↦ Kernel.ofPMF (stepR t)) n
    change (((M.pathLaw π.toHistoryPolicy s₀).map (frestrictLe (n + 1))).map
        (prefixRestrict incl (n + 1))) =
      ((M.subWCMDP incl).pathLaw π₁.toHistoryPolicy (restrictProfile incl s₀)).map
        (frestrictLe (n + 1))
    rw [Measure.map_map (measurable_prefixRestrict incl (n + 1)) (measurable_frestrictLe (n + 1))]
    let glue : (Finset.Iic n → (Fin N₁ → S) × (Fin N₁ → A)) × ((Fin N₁ → S) × (Fin N₁ → A)) →
        (Finset.Iic (n + 1) → (Fin N₁ → S) × (Fin N₁ → A)) := fun p k ↦
      if hk : k.1 ≤ n then p.1 (⟨k.1, Finset.mem_Iic.2 hk⟩ : Finset.Iic n) else p.2
    have hgluem : Measurable glue := measurable_glue n
    have hfacL : (prefixRestrict (S := S) (A := A) incl (n + 1) ∘
        frestrictLe (π := fun _ : ℕ ↦ (Fin N → S) × (Fin N → A)) (n + 1)) =
        glue ∘ (Prod.map (prefixRestrict incl n) (restrictPair incl)) ∘
          (fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦ (frestrictLe n ω, ω (n + 1))) := by
      funext ω k
      rcases k with ⟨k, hk⟩
      dsimp only [Function.comp_apply, prefixRestrict, frestrictLe_apply, Prod.map_apply]
      by_cases hkn : k ≤ n
      · simp only [glue, hkn, ↓reduceDIte]; rfl
      · have hkeq : k = n + 1 := by
          have := Finset.mem_Iic.mp hk
          omega
        subst hkeq
        simp only [glue, hkn, ↓reduceDIte]
    have hfacR := frestrictLe_succ_factor (α := (Fin N₁ → S) × (Fin N₁ → A)) n
    have hpairm : Measurable (fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦
        (frestrictLe n ω, ω (n + 1))) :=
      (measurable_frestrictLe (X := fun _ : ℕ ↦ (Fin N → S) × (Fin N → A)) n).prodMk
        (measurable_pi_apply (n + 1))
    rw [hfacL, ← Measure.map_map hgluem
      ((measurable_prefixRestrict incl n).prodMap (measurable_restrictPair incl) |>.comp hpairm),
      ← Measure.map_map
        ((measurable_prefixRestrict incl n).prodMap (measurable_restrictPair incl)) hpairm]
    change (((M.pathLaw π.toHistoryPolicy s₀).map (fun ω ↦ (frestrictLe n ω, ω (n + 1)))).map
        (Prod.map (prefixRestrict incl n) (restrictPair incl))).map glue = _
    have hpathL : (M.pathLaw π.toHistoryPolicy s₀).map (fun ω ↦ (frestrictLe n ω, ω (n + 1))) =
        (M.pathLaw π.toHistoryPolicy s₀).map (frestrictLe n) ⊗ₘ Kernel.ofPMF (stepL n) := by
      simpa [pathLaw_def, stepL] using hcompL.symm
    have hpathR : ((M.subWCMDP incl).pathLaw π₁.toHistoryPolicy (restrictProfile incl s₀)).map
        (fun ω ↦ (frestrictLe n ω, ω (n + 1))) =
        ((M.subWCMDP incl).pathLaw π₁.toHistoryPolicy (restrictProfile incl s₀)).map
          (frestrictLe n) ⊗ₘ Kernel.ofPMF (stepR n) := by
      simpa [pathLaw_def, stepR] using hcompR.symm
    rw [hpathL]
    have hmap_compProd :
        (((M.pathLaw π.toHistoryPolicy s₀).map (frestrictLe n) ⊗ₘ Kernel.ofPMF (stepL n)).map
          (Prod.map (prefixRestrict incl n) (restrictPair incl))) =
        (((M.subWCMDP incl).pathLaw π₁.toHistoryPolicy (restrictProfile incl s₀)).map
          (frestrictLe n) ⊗ₘ Kernel.ofPMF (stepR n)) := by
      refine Measure.ext_prod fun {E₁ E₂} hE₁ hE₂ ↦ ?_
      have hpre : Prod.map (prefixRestrict (S := S) (A := A) incl n) (restrictPair incl) ⁻¹'
          (E₁ ×ˢ E₂) =
          (prefixRestrict (S := S) (A := A) incl n ⁻¹' E₁) ×ˢ (restrictPair incl ⁻¹' E₂) := by
        ext ⟨x, y⟩; simp
      rw [Measure.map_apply
        ((measurable_prefixRestrict incl n).prodMap (measurable_restrictPair incl))
        (hE₁.prod hE₂), hpre, Measure.compProd_apply_prod
        (hE₁.preimage (measurable_prefixRestrict incl n))
        (hE₂.preimage (measurable_restrictPair incl)),
        Measure.compProd_apply_prod hE₁ hE₂, ← ih,
        setLIntegral_map hE₁ (Kernel.measurable_coe _ hE₂) (measurable_prefixRestrict incl n)]
      refine setLIntegral_congr_fun (by measurability) fun h _ ↦ ?_
      rw [Kernel.ofPMF_apply, Kernel.ofPMF_apply,
        ← Measure.map_apply (measurable_restrictPair incl) hE₂,
        PMF.toMeasure_map (restrictPair (S := S) (A := A) incl) _ (measurable_restrictPair incl)]
      exact congrArg (fun q : PMF _ ↦ q.toMeasure E₂) (stepPMF_lift_map M hinj π₁ n h)
    rw [hmap_compProd, ← hpathR]
    change (((M.subWCMDP incl).pathLaw π₁.toHistoryPolicy (restrictProfile incl s₀)).map
        (fun ω ↦ (frestrictLe n ω, ω (n + 1)))).map glue = _
    rw [Measure.map_map hgluem
      ((measurable_frestrictLe (X := fun _ : ℕ ↦ (Fin N₁ → S) × (Fin N₁ → A)) n).prodMk
        (measurable_pi_apply (n + 1)))]
    exact congrArg (fun f ↦
      ((M.subWCMDP incl).pathLaw π₁.toHistoryPolicy (restrictProfile incl s₀)).map f) hfacR.symm

end MarginalProjection

/-! ### 3. Optimality Gap and Asymptotic Optimality Under Unbounded-Mixing Fractions -/

section Remark1

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
  {N K : ℕ} [NeZero N] [NeZero K]
  [MeasurableSpace S] [DiscreteMeasurableSpace S]
  [MeasurableSpace A] [DiscreteMeasurableSpace A]

private lemma finiteHorizonAvgReward_lift_ge (M : WCMDP S A N K) {N₁ : ℕ} [NeZero N₁]
    {incl : Fin N₁ → Fin N} (hinj : Function.Injective incl)
    (π₁ : StationaryPolicy (M.subWCMDP incl)) (s₀ : Fin N → S) {T : ℕ} (hT : 1 ≤ T) :
    ((N₁ : ℝ) / N) * (M.subWCMDP incl).finiteHorizonAvgReward π₁.toHistoryPolicy
        (restrictProfile incl s₀) T -
      M.finiteHorizonAvgReward (M.liftStationaryPolicy incl hinj π₁).toHistoryPolicy s₀ T ≤
      M.rMax * ((N - N₁ : ℕ) : ℝ) / N := by
  let π := M.liftStationaryPolicy incl hinj π₁
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hN₁pos : (0 : ℝ) < N₁ := Nat.cast_pos.mpr (NeZero.pos N₁)
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  let img : Finset (Fin N) := Finset.univ.image incl
  have himg_card : img.card = N₁ := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hcompl_card : (Finset.univ \ img).card = N - N₁ := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      himg_card]
  have hsub_step : ∀ t : ℕ,
      (∑ j : Fin N₁, ∫ ω, (M.subWCMDP incl).reward j ((ω t).1 j) ((ω t).2 j)
        ∂(M.subWCMDP incl).pathLaw π₁.toHistoryPolicy (restrictProfile incl s₀)) =
      ∑ i ∈ img, ∫ ω, M.reward i ((ω t).1 i) ((ω t).2 i) ∂M.pathLaw π.toHistoryPolicy s₀ := by
    intro t
    rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ hinj h)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcoord : Measurable (fun ω : ℕ → (Fin N₁ → S) × (Fin N₁ → A) ↦ ((ω t).1 j, (ω t).2 j)) :=
      ((measurable_pi_apply j).comp (measurable_fst.comp (measurable_pi_apply t))).prodMk
        ((measurable_pi_apply j).comp (measurable_snd.comp (measurable_pi_apply t)))
    have hm : Measurable (fun ω : ℕ → (Fin N₁ → S) × (Fin N₁ → A) ↦
        (M.subWCMDP incl).reward j ((ω t).1 j) ((ω t).2 j)) :=
      (measurable_of_countable (fun p : S × A ↦ (M.subWCMDP incl).reward j p.1 p.2)).comp hcoord
    rw [← M.pathLaw_map_restrictPath hinj π₁ s₀,
      integral_map (measurable_restrictPath incl).aemeasurable hm.aestronglyMeasurable]
    rfl
  have hstep_diff : ∀ t : ℕ,
      ((N₁ : ℝ) / N) * ((1 / (N₁ : ℝ)) *
          ∑ j : Fin N₁, ∫ ω, (M.subWCMDP incl).reward j ((ω t).1 j) ((ω t).2 j)
            ∂(M.subWCMDP incl).pathLaw π₁.toHistoryPolicy (restrictProfile incl s₀)) -
        (1 / (N : ℝ)) *
          ∑ i : Fin N, ∫ ω, M.reward i ((ω t).1 i) ((ω t).2 i) ∂M.pathLaw π.toHistoryPolicy s₀ ≤
      M.rMax * ((N - N₁ : ℕ) : ℝ) / N := fun t ↦ by
    have hsplit : (∑ i : Fin N, ∫ ω, M.reward i ((ω t).1 i) ((ω t).2 i)
          ∂M.pathLaw π.toHistoryPolicy s₀) =
        (∑ i ∈ img, ∫ ω, M.reward i ((ω t).1 i) ((ω t).2 i) ∂M.pathLaw π.toHistoryPolicy s₀) +
          ∑ i ∈ Finset.univ \ img,
            ∫ ω, M.reward i ((ω t).1 i) ((ω t).2 i) ∂M.pathLaw π.toHistoryPolicy s₀ := by
      rw [← Finset.sum_sdiff (Finset.subset_univ img), add_comm]
    have hcoeff : ((N₁ : ℝ) / N) * (1 / (N₁ : ℝ)) = 1 / (N : ℝ) := by
      field_simp [hNpos.ne', hN₁pos.ne']
    rw [← mul_assoc, hcoeff, hsub_step t, hsplit, mul_add, sub_add_eq_sub_sub, sub_self, zero_sub,
      ← mul_neg]
    have hneg_le : ∀ i : Fin N,
        -(∫ ω, M.reward i ((ω t).1 i) ((ω t).2 i) ∂M.pathLaw π.toHistoryPolicy s₀) ≤
          M.rMax := fun i ↦ by
      have hint : |∫ ω, M.reward i ((ω t).1 i) ((ω t).2 i) ∂M.pathLaw π.toHistoryPolicy s₀| ≤
          M.rMax := by
        have hle : (∫ ω, |M.reward i ((ω t).1 i) ((ω t).2 i)| ∂M.pathLaw π.toHistoryPolicy s₀) ≤
            ∫ _ω, M.rMax ∂M.pathLaw π.toHistoryPolicy s₀ :=
          integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) (integrable_const M.rMax)
            (.of_forall fun ω ↦ M.abs_reward_le_rMax i ((ω t).1 i) ((ω t).2 i))
        have hc : (∫ _ω, M.rMax ∂M.pathLaw π.toHistoryPolicy s₀) = M.rMax := by simp
        exact abs_integral_le_integral_abs.trans (hle.trans_eq hc)
      linarith [(abs_le.mp hint).1]
    calc
      (1 / (N : ℝ)) * -∑ i ∈ Finset.univ \ img,
          ∫ ω, M.reward i ((ω t).1 i) ((ω t).2 i) ∂M.pathLaw π.toHistoryPolicy s₀
          = (1 / (N : ℝ)) * ∑ i ∈ Finset.univ \ img,
              -(∫ ω, M.reward i ((ω t).1 i) ((ω t).2 i) ∂M.pathLaw π.toHistoryPolicy s₀) := by
            rw [Finset.sum_neg_distrib]
      _ ≤ (1 / (N : ℝ)) * ∑ _i ∈ Finset.univ \ img, M.rMax :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hneg_le i)
              (one_div_nonneg.mpr hNpos.le)
      _ = M.rMax * ((N - N₁ : ℕ) : ℝ) / N := by
            rw [Finset.sum_const, hcompl_card, nsmul_eq_mul]; ring
  rw [finiteHorizonAvgReward_def, finiteHorizonAvgReward_def,
    mul_left_comm ((N₁ : ℝ) / N), ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        (((N₁ : ℝ) / N) * ((1 / (N₁ : ℝ)) *
          ∑ j : Fin N₁, ∫ ω, (M.subWCMDP incl).reward j ((ω t).1 j) ((ω t).2 j)
            ∂(M.subWCMDP incl).pathLaw π₁.toHistoryPolicy (restrictProfile incl s₀)) -
          (1 / (N : ℝ)) *
            ∑ i : Fin N, ∫ ω, M.reward i ((ω t).1 i) ((ω t).2 i) ∂M.pathLaw π.toHistoryPolicy s₀)
        ≤ (1 / (T : ℝ)) * ∑ _t ∈ Finset.range T, M.rMax * ((N - N₁ : ℕ) : ℝ) / N :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ hstep_diff t)
            (one_div_nonneg.mpr hTpos.le)
    _ = M.rMax * ((N - N₁ : ℕ) : ℝ) / N := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← mul_assoc, one_div_mul_cancel hTpos.ne', one_mul]

/-- **Remark 1 (`main.tex`, Generalization of result)**:
Suppose a subset $G \subseteq \mathrm{Fin}\, N$ of arms satisfies Assumption 1 with uniform mixing
time bound $\tau \ge 1$ under an optimal LP solution `y`, while the remaining $N - |G|$ arms have
arbitrary (possibly unbounded) mixing times. Then the modified ID policy `M.subsetIDPolicy y hy.1 G`
admits a well-defined long-run average reward and satisfies
$$R^*(N, \bm{S}_0) - R(\pi, \bm{S}_0) \le
10^{11} \frac{K^5 \max\{r_{\max}, c_{\max}\}^7 \tau^4}{\alpha_{\min}^6 \sqrt{N}}
+ 2 r_{\max} \frac{N - |G|}{N}.$$ -/
theorem subsetIDPolicy_optimalityGap_le (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    (hy : M.IsOptimalLPSolution y) (G : Finset (Fin N)) {τ : ℕ} (hτ : 1 ≤ τ)
    (hu : ∀ i ∈ G, (M.armTransitionMatrix y hy.1 i).IsUnichain)
    (hap : ∀ (i : Fin N) (hi : i ∈ G),
      IsClosedClassAperiodic (M.armTransitionMatrix y hy.1 i) (hu i hi))
    (hmix : ∀ i ∈ G,
      (M.armTransitionMatrix y hy.1 i).mixingTime
        (armStationaryDist y i) (1 / (2 * Real.exp 1)) ≤ τ)
    (s₀ : Fin N → S) :
    M.HasAvgReward (M.subsetIDPolicy y hy.1 G).toHistoryPolicy s₀ ∧
      M.optimalAvgReward s₀ -
          M.avgReward (M.subsetIDPolicy y hy.1 G).toHistoryPolicy s₀ ≤
        (10 ^ 11 : ℝ) * (K : ℝ) ^ 5 * (max M.rMax M.cMax) ^ 7 * (τ : ℝ) ^ 4 /
            (M.αMin ^ 6 * Real.sqrt N) +
          2 * M.rMax * ((N - G.card : ℕ) : ℝ) / N := by
  let π := M.subsetIDPolicy y hy.1 G
  have hhas : M.HasAvgReward π.toHistoryPolicy s₀ := M.stationaryPolicy_hasAvgReward π s₀
  refine ⟨hhas, ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hopt_le : M.optimalAvgReward s₀ ≤ M.lpObj y :=
    (M.optimalAvgReward_le_lpOptimalValue s₀).trans_eq hy.lpObj_eq.symm
  by_cases hG : G.Nonempty
  · have : NeZero G.card := ⟨hG.card_pos.ne'⟩
    let incl : Fin G.card → Fin N := fun j ↦ (G.orderIsoOfFin rfl j).1
    have hinj : Function.Injective incl :=
      Subtype.val_injective.comp (G.orderIsoOfFin rfl).injective
    have hmem : ∀ j : Fin G.card, incl j ∈ G := fun j ↦ (G.orderIsoOfFin rfl j).2
    let M₁ := M.subWCMDP incl
    let y₁ := subLPSol y incl
    have hy₁ : M₁.IsLPFeasible y₁ := isLPFeasible_subLPSol hy.1 hinj
    have hAss₁ : M₁.IsUniformlyMixingUnichain y₁ hy₁ τ :=
      M.isUniformlyMixingUnichain_subWCMDP hinj hτ (fun j ↦ hu (incl j) (hmem j))
        (fun j ↦ hap (incl j) (hmem j)) (fun j ↦ hmix (incl j) (hmem j))
    let π₁ := M₁.idPolicyWithReassignment y₁ hy₁
    have hπ_eq : π = M.liftStationaryPolicy incl hinj π₁ := by
      simp [π, subsetIDPolicy, hG, M₁, y₁, π₁, incl]
    let s₁ := restrictProfile incl s₀
    have hhas₁ : M₁.HasAvgReward π₁.toHistoryPolicy s₁ := M₁.stationaryPolicy_hasAvgReward π₁ s₁
    have hlim : Tendsto (M.finiteHorizonAvgReward π.toHistoryPolicy s₀) atTop
        (𝓝 (M.avgReward π.toHistoryPolicy s₀)) := by
      rw [hhas.avgReward_eq_limsup]
      exact tendsto_of_liminf_eq_limsup hhas.symm rfl
        (M.finiteHorizonAvgReward_isBoundedUnder π.toHistoryPolicy s₀).1
        (M.finiteHorizonAvgReward_isBoundedUnder π.toHistoryPolicy s₀).2
    have hlim₁ : Tendsto (M₁.finiteHorizonAvgReward π₁.toHistoryPolicy s₁) atTop
        (𝓝 (M₁.avgReward π₁.toHistoryPolicy s₁)) := by
      rw [hhas₁.avgReward_eq_limsup]
      exact tendsto_of_liminf_eq_limsup hhas₁.symm rfl
        (M₁.finiteHorizonAvgReward_isBoundedUnder π₁.toHistoryPolicy s₁).1
        (M₁.finiteHorizonAvgReward_isBoundedUnder π₁.toHistoryPolicy s₁).2
    have havg_diff : ((G.card : ℝ) / N) * M₁.avgReward π₁.toHistoryPolicy s₁ -
        M.avgReward π.toHistoryPolicy s₀ ≤ M.rMax * ((N - G.card : ℕ) : ℝ) / N := by
      have hdiff_lim := (hlim₁.const_mul ((G.card : ℝ) / N)).sub hlim
      refine le_of_tendsto hdiff_lim (eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩)
      rw [hπ_eq]
      exact M.finiteHorizonAvgReward_lift_ge hinj π₁ s₀ hT
    have hlp_diff : M.lpObj y - ((G.card : ℝ) / N) * M₁.lpObj y₁ ≤
        M.rMax * ((N - G.card : ℕ) : ℝ) / N := M.lpObj_sub_subWCMDP_le hy.1 hinj
    have hsub_gap : M₁.lpObj y₁ - M₁.avgReward π₁.toHistoryPolicy s₁ ≤
        (10 ^ 11 : ℝ) * (K : ℝ) ^ 5 * (max M.rMax M.cMax) ^ 7 * (τ : ℝ) ^ 4 /
          (M.αMin ^ 6 * Real.sqrt G.card) := by
      have hN₁pos : (0 : ℝ) < G.card := Nat.cast_pos.mpr hG.card_pos
      have hsqrt₁ : 0 < Real.sqrt G.card := Real.sqrt_pos.mpr hN₁pos
      by_cases hc₁ : M₁.cMax ≤ M₁.αMin
      · have heq := M₁.avgReward_idPolicyWithReassignment_eq_lpObj_of_cMax_le_alphaMin
          hy₁ hc₁ hAss₁.unichain s₁
        rw [heq, sub_self]
        have hR : 0 ≤ max M.rMax M.cMax := le_max_of_le_left M.rMax_nonneg
        have hα := M.αMin_pos
        positivity
      · have hc₁' : M₁.αMin ≤ M₁.cMax := (not_le.mp hc₁).le
        have hgap := M₁.lpObj_sub_avgReward_idPolicyWithReassignment_le hAss₁ s₁
        have hpoly := M₁.idGapConst_le_poly hτ hc₁'
        have hr_le : M₁.rMax ≤ M.rMax := M.subWCMDP_rMax_le incl
        have hc_le : M₁.cMax ≤ M.cMax := M.subWCMDP_cMax_le incl
        have hα_le : M.αMin ≤ M₁.αMin := M.alphaMin_le_subWCMDP hinj
        have hR_le : max M₁.rMax M₁.cMax ≤ max M.rMax M.cMax := max_le_max hr_le hc_le
        have hR₁_nn : 0 ≤ max M₁.rMax M₁.cMax := le_max_of_le_left M₁.rMax_nonneg
        have hα := M.αMin_pos
        have hα₁ := M₁.αMin_pos
        have hpoly' : M₁.idGapConst τ ≤
            (10 ^ 11 : ℝ) * (K : ℝ) ^ 5 * (max M.rMax M.cMax) ^ 7 * (τ : ℝ) ^ 4 / M.αMin ^ 6 := by
          refine hpoly.trans ?_
          have hpowR : (max M₁.rMax M₁.cMax) ^ 7 ≤ (max M.rMax M.cMax) ^ 7 :=
            pow_le_pow_left₀ hR₁_nn hR_le 7
          have hpowα : M.αMin ^ 6 ≤ M₁.αMin ^ 6 := pow_le_pow_left₀ hα.le hα_le 6
          have hR_nn : 0 ≤ max M.rMax M.cMax := hR₁_nn.trans hR_le
          have hnum : (10 ^ 11 : ℝ) * (K : ℝ) ^ 5 * (max M₁.rMax M₁.cMax) ^ 7 * (τ : ℝ) ^ 4 ≤
              (10 ^ 11 : ℝ) * (K : ℝ) ^ 5 * (max M.rMax M.cMax) ^ 7 * (τ : ℝ) ^ 4 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpowR (by positivity))
              (by positivity)
          exact (div_le_div_of_nonneg_right hnum (pow_pos hα₁ 6).le).trans
            (div_le_div_of_nonneg_left (by positivity) (pow_pos hα 6) hpowα)
        calc
          M₁.lpObj y₁ - M₁.avgReward π₁.toHistoryPolicy s₁
              ≤ M₁.idGapConst τ / Real.sqrt G.card := hgap
          _ ≤ ((10 ^ 11 : ℝ) * (K : ℝ) ^ 5 * (max M.rMax M.cMax) ^ 7 * (τ : ℝ) ^ 4 /
                M.αMin ^ 6) / Real.sqrt G.card := div_le_div_of_nonneg_right hpoly' hsqrt₁.le
          _ = (10 ^ 11 : ℝ) * (K : ℝ) ^ 5 * (max M.rMax M.cMax) ^ 7 * (τ : ℝ) ^ 4 /
                (M.αMin ^ 6 * Real.sqrt G.card) := div_div _ _ _
    have hcard_le : G.card ≤ N := by simpa using Fintype.card_le_of_injective incl hinj
    have hN₁pos : (0 : ℝ) < G.card := Nat.cast_pos.mpr hG.card_pos
    have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
    have hsqrt₁_pos : 0 < Real.sqrt G.card := Real.sqrt_pos.mpr hN₁pos
    have hratio : ((G.card : ℝ) / N) *
        ((10 ^ 11 : ℝ) * (K : ℝ) ^ 5 * (max M.rMax M.cMax) ^ 7 * (τ : ℝ) ^ 4 /
          (M.αMin ^ 6 * Real.sqrt G.card)) ≤
        (10 ^ 11 : ℝ) * (K : ℝ) ^ 5 * (max M.rMax M.cMax) ^ 7 * (τ : ℝ) ^ 4 /
          (M.αMin ^ 6 * Real.sqrt N) := by
      have hR : 0 ≤ max M.rMax M.cMax := le_max_of_le_left M.rMax_nonneg
      have hα := M.αMin_pos
      have hcoeff_nn : 0 ≤ (10 ^ 11 : ℝ) * (K : ℝ) ^ 5 * (max M.rMax M.cMax) ^ 7 * (τ : ℝ) ^ 4 /
          M.αMin ^ 6 := by positivity
      have hid1 : ((G.card : ℝ) / N) * (1 / Real.sqrt G.card) = Real.sqrt G.card / N := by
        calc
          ((G.card : ℝ) / N) * (1 / Real.sqrt G.card)
              = (Real.sqrt G.card * Real.sqrt G.card / N) * (1 / Real.sqrt G.card) := by
                rw [Real.mul_self_sqrt hN₁pos.le]
          _ = Real.sqrt G.card / N := by field_simp [hNpos.ne', hsqrt₁_pos.ne']
      have hid2 : 1 / Real.sqrt N = Real.sqrt N / N := by
        calc
          1 / Real.sqrt N = Real.sqrt N / (Real.sqrt N * Real.sqrt N) := by
            field_simp [hsqrt_pos.ne']
          _ = Real.sqrt N / N := by rw [Real.mul_self_sqrt hNpos.le]
      have hscale : ((G.card : ℝ) / N) * (1 / Real.sqrt G.card) ≤ 1 / Real.sqrt N := by
        rw [hid1, hid2]
        exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (Nat.cast_le.mpr hcard_le)) hNpos.le
      calc
        ((G.card : ℝ) / N) *
            ((10 ^ 11 : ℝ) * (K : ℝ) ^ 5 * (max M.rMax M.cMax) ^ 7 * (τ : ℝ) ^ 4 /
              (M.αMin ^ 6 * Real.sqrt G.card))
            = ((10 ^ 11 : ℝ) * (K : ℝ) ^ 5 * (max M.rMax M.cMax) ^ 7 * (τ : ℝ) ^ 4 /
                M.αMin ^ 6) * (((G.card : ℝ) / N) * (1 / Real.sqrt G.card)) := by ring
        _ ≤ ((10 ^ 11 : ℝ) * (K : ℝ) ^ 5 * (max M.rMax M.cMax) ^ 7 * (τ : ℝ) ^ 4 /
                M.αMin ^ 6) * (1 / Real.sqrt N) := mul_le_mul_of_nonneg_left hscale hcoeff_nn
        _ = (10 ^ 11 : ℝ) * (K : ℝ) ^ 5 * (max M.rMax M.cMax) ^ 7 * (τ : ℝ) ^ 4 /
              (M.αMin ^ 6 * Real.sqrt N) := by ring
    have hmul := mul_le_mul_of_nonneg_left hsub_gap
      (div_nonneg (Nat.cast_nonneg G.card) hNpos.le)
    have hcomb : M.lpObj y - M.avgReward π.toHistoryPolicy s₀ ≤
        ((G.card : ℝ) / N) * (M₁.lpObj y₁ - M₁.avgReward π₁.toHistoryPolicy s₁) +
          2 * M.rMax * ((N - G.card : ℕ) : ℝ) / N := by
      rw [mul_sub, show 2 * M.rMax * ((N - G.card : ℕ) : ℝ) / N =
        M.rMax * ((N - G.card : ℕ) : ℝ) / N + M.rMax * ((N - G.card : ℕ) : ℝ) / N by ring]
      linarith
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hG
    have hcard0 : G.card = 0 := by rw [hG, Finset.card_empty]
    have hfrac : 2 * M.rMax * ((N - G.card : ℕ) : ℝ) / N = 2 * M.rMax := by
      rw [hcard0, Nat.sub_zero, mul_div_assoc, div_self hNpos.ne', mul_one]
    have hlp_bd : M.lpObj y ≤ M.rMax := (abs_le.mp (M.abs_lpObj_le hy.1)).2
    have havg_bd : -M.rMax ≤ M.avgReward π.toHistoryPolicy s₀ := by
      have hlim : Tendsto (M.finiteHorizonAvgReward π.toHistoryPolicy s₀) atTop
          (𝓝 (M.avgReward π.toHistoryPolicy s₀)) := by
        rw [hhas.avgReward_eq_limsup]
        exact tendsto_of_liminf_eq_limsup hhas.symm rfl
          (M.finiteHorizonAvgReward_isBoundedUnder π.toHistoryPolicy s₀).1
          (M.finiteHorizonAvgReward_isBoundedUnder π.toHistoryPolicy s₀).2
      exact ge_of_tendsto hlim
        (Eventually.of_forall fun T ↦ (abs_le.mp (M.abs_finiteHorizonAvgReward_le _ s₀ T)).1)
    have hR : 0 ≤ max M.rMax M.cMax := le_max_of_le_left M.rMax_nonneg
    have hα := M.αMin_pos
    have hpoly_nn : 0 ≤ (10 ^ 11 : ℝ) * (K : ℝ) ^ 5 * (max M.rMax M.cMax) ^ 7 * (τ : ℝ) ^ 4 /
        (M.αMin ^ 6 * Real.sqrt N) := by positivity
    linarith

/-- Asymptotic optimality under Remark 1 when the unbounded-mixing fraction $g(N) \to 0$ and
$\tau(N)^4 / \sqrt{N} \to 0$ across a sequence of `N`-armed WCMDPs with bounded parameters
$(K, r_{\max}, c_{\max}, \alpha_{\min})$. -/
theorem tendsto_subsetIDPolicy_optimalityGap_zero
    {S : ℕ → Type*} {A : ℕ → Type*}
    [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    [∀ n, Fintype (A n)] [∀ n, DecidableEq (A n)]
    [∀ n, MeasurableSpace (S n)] [∀ n, DiscreteMeasurableSpace (S n)]
    [∀ n, MeasurableSpace (A n)] [∀ n, DiscreteMeasurableSpace (A n)]
    {N K : ℕ → ℕ} [∀ n, NeZero (N n)] [∀ n, NeZero (K n)]
    (M : ∀ n, WCMDP (S n) (A n) (N n) (K n))
    (y : ∀ n, Fin (N n) → S n → A n → ℝ) (hy : ∀ n, (M n).IsOptimalLPSolution (y n))
    (G : ∀ n, Finset (Fin (N n))) (τ : ℕ → ℕ) (hτ : ∀ n, 1 ≤ τ n)
    (hu : ∀ n (i : Fin (N n)), i ∈ G n →
      ((M n).armTransitionMatrix (y n) (hy n).1 i).IsUnichain)
    (hap : ∀ n (i : Fin (N n)) (hi : i ∈ G n),
      IsClosedClassAperiodic ((M n).armTransitionMatrix (y n) (hy n).1 i) (hu n i hi))
    (hmix : ∀ n (i : Fin (N n)), i ∈ G n →
      ((M n).armTransitionMatrix (y n) (hy n).1 i).mixingTime
        (armStationaryDist (y n) i) (1 / (2 * Real.exp 1)) ≤ τ n)
    (s₀ : ∀ n, Fin (N n) → S n)
    {K₀ : ℕ} {r₀ c₀ α₀ : ℝ} (hα₀ : 0 < α₀)
    (hK_le : ∀ n, K n ≤ K₀) (hr_le : ∀ n, (M n).rMax ≤ r₀)
    (hc_le : ∀ n, (M n).cMax ≤ c₀) (hα_ge : ∀ n, α₀ ≤ (M n).αMin)
    (hg : Tendsto (fun n ↦ (((N n - (G n).card : ℕ) : ℝ) / N n)) atTop (𝓝 0))
    (hτ_lim : Tendsto (fun n ↦ (τ n : ℝ) ^ 4 / Real.sqrt (N n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (M n).optimalAvgReward (s₀ n) -
        (M n).avgReward ((M n).subsetIDPolicy (y n) (hy n).1 (G n)).toHistoryPolicy (s₀ n))
      atTop (𝓝 0) := by
  let R₀ : ℝ := max r₀ c₀
  have hR₀ : 0 ≤ R₀ := le_max_of_le_left ((M 0).rMax_nonneg.trans (hr_le 0))
  let C₀ : ℝ := (10 ^ 11 : ℝ) * (K₀ : ℝ) ^ 5 * R₀ ^ 7 / α₀ ^ 6
  have hC₀ : 0 ≤ C₀ := by positivity
  have hr₀_nn : 0 ≤ r₀ := (M 0).rMax_nonneg.trans (hr_le 0)
  have hrhs : Tendsto (fun n ↦ C₀ * ((τ n : ℝ) ^ 4 / Real.sqrt (N n)) +
      (2 * r₀) * (((N n - (G n).card : ℕ) : ℝ) / N n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hτ_lim).add (tendsto_const_nhds.mul hg)
  refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) hrhs
  · have hhas := (M n).stationaryPolicy_hasAvgReward
      ((M n).subsetIDPolicy (y n) (hy n).1 (G n)) (s₀ n)
    rw [sub_nonneg, hhas.avgReward_eq_liminf]
    exact (M n).liminfAvgReward_le_optimalAvgReward _ (s₀ n)
  · have hgap := ((M n).subsetIDPolicy_optimalityGap_le (hy n) (G n) (hτ n)
      (hu n) (hap n) (hmix n) (s₀ n)).2
    have hK_real : ((K n : ℝ)) ≤ K₀ := Nat.cast_le.mpr (hK_le n)
    have hR_le : max (M n).rMax (M n).cMax ≤ R₀ := max_le_max (hr_le n) (hc_le n)
    have hR_nn : 0 ≤ max (M n).rMax (M n).cMax := le_max_of_le_left (M n).rMax_nonneg
    have hN_pos : (0 : ℝ) < Real.sqrt (N n) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos _))
    have hpowK : (K n : ℝ) ^ 5 ≤ (K₀ : ℝ) ^ 5 := pow_le_pow_left₀ (Nat.cast_nonneg _) hK_real 5
    have hpowR : (max (M n).rMax (M n).cMax) ^ 7 ≤ R₀ ^ 7 := pow_le_pow_left₀ hR_nn hR_le 7
    have hpowα : α₀ ^ 6 ≤ (M n).αMin ^ 6 := pow_le_pow_left₀ hα₀.le (hα_ge n) 6
    have hterm1 : (10 ^ 11 : ℝ) * (K n : ℝ) ^ 5 * (max (M n).rMax (M n).cMax) ^ 7 *
          (τ n : ℝ) ^ 4 / ((M n).αMin ^ 6 * Real.sqrt (N n)) ≤
        C₀ * ((τ n : ℝ) ^ 4 / Real.sqrt (N n)) := by
      rw [show C₀ * ((τ n : ℝ) ^ 4 / Real.sqrt (N n)) =
          (10 ^ 11 : ℝ) * (K₀ : ℝ) ^ 5 * R₀ ^ 7 * (τ n : ℝ) ^ 4 / (α₀ ^ 6 * Real.sqrt (N n)) by
        dsimp [C₀]; ring]
      gcongr
    have hterm2 : 2 * (M n).rMax * ((N n - (G n).card : ℕ) : ℝ) / N n ≤
        (2 * r₀) * (((N n - (G n).card : ℕ) : ℝ) / N n) := by
      rw [mul_div_assoc]
      gcongr
      exact hr_le n
    exact hgap.trans (add_le_add hterm1 hterm2)

/-- Explicit $\tau(n) = o(N(n)^{1/8})$ formulation of asymptotic optimality in Remark 1:
when $g(n) \to 0$ and $\tau(n)^8 / N(n) \to 0$, the optimality gap converges to $0$. -/
theorem tendsto_subsetIDPolicy_optimalityGap_zero_of_pow_eight
    {S : ℕ → Type*} {A : ℕ → Type*}
    [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    [∀ n, Fintype (A n)] [∀ n, DecidableEq (A n)]
    [∀ n, MeasurableSpace (S n)] [∀ n, DiscreteMeasurableSpace (S n)]
    [∀ n, MeasurableSpace (A n)] [∀ n, DiscreteMeasurableSpace (A n)]
    {N K : ℕ → ℕ} [∀ n, NeZero (N n)] [∀ n, NeZero (K n)]
    (M : ∀ n, WCMDP (S n) (A n) (N n) (K n))
    (y : ∀ n, Fin (N n) → S n → A n → ℝ) (hy : ∀ n, (M n).IsOptimalLPSolution (y n))
    (G : ∀ n, Finset (Fin (N n))) (τ : ℕ → ℕ) (hτ : ∀ n, 1 ≤ τ n)
    (hu : ∀ n (i : Fin (N n)), i ∈ G n →
      ((M n).armTransitionMatrix (y n) (hy n).1 i).IsUnichain)
    (hap : ∀ n (i : Fin (N n)) (hi : i ∈ G n),
      IsClosedClassAperiodic ((M n).armTransitionMatrix (y n) (hy n).1 i) (hu n i hi))
    (hmix : ∀ n (i : Fin (N n)), i ∈ G n →
      ((M n).armTransitionMatrix (y n) (hy n).1 i).mixingTime
        (armStationaryDist (y n) i) (1 / (2 * Real.exp 1)) ≤ τ n)
    (s₀ : ∀ n, Fin (N n) → S n)
    {K₀ : ℕ} {r₀ c₀ α₀ : ℝ} (hα₀ : 0 < α₀)
    (hK_le : ∀ n, K n ≤ K₀) (hr_le : ∀ n, (M n).rMax ≤ r₀)
    (hc_le : ∀ n, (M n).cMax ≤ c₀) (hα_ge : ∀ n, α₀ ≤ (M n).αMin)
    (hg : Tendsto (fun n ↦ (((N n - (G n).card : ℕ) : ℝ) / N n)) atTop (𝓝 0))
    (hτ8 : Tendsto (fun n ↦ (τ n : ℝ) ^ 8 / (N n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (M n).optimalAvgReward (s₀ n) -
        (M n).avgReward ((M n).subsetIDPolicy (y n) (hy n).1 (G n)).toHistoryPolicy (s₀ n))
      atTop (𝓝 0) := by
  have hτ_lim : Tendsto (fun n ↦ (τ n : ℝ) ^ 4 / Real.sqrt (N n)) atTop (𝓝 0) := by
    have hsqrt_lim : Tendsto (fun n ↦ Real.sqrt ((τ n : ℝ) ^ 8 / (N n : ℝ))) atTop (𝓝 0) := by
      simpa using hτ8.sqrt
    refine hsqrt_lim.congr fun n ↦ ?_
    rw [Real.sqrt_div (pow_nonneg (Nat.cast_nonneg _) 8),
      show (τ n : ℝ) ^ 8 = ((τ n : ℝ) ^ 4) ^ 2 by ring,
      Real.sqrt_sq (pow_nonneg (Nat.cast_nonneg _) 4)]
  exact tendsto_subsetIDPolicy_optimalityGap_zero M y hy G τ hτ hu hap hmix s₀ hα₀
    hK_le hr_le hc_le hα_ge hg hτ_lim

end Remark1

end WCMDP

end Papers.arxiv_2502_06072
