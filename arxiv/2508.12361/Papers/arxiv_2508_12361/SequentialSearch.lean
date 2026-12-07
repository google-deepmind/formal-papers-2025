module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Su, Jianming Huang, Yang Yusen, Zhongxi
   Fang, Hiroyuki Kasai, "Navigating the Exploration-Exploitation Tradeoff in Inference-Time
   Scaling of Diffusion Models", arXiv:2508.12361 (v1), https://arxiv.org/abs/2508.12361v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.SequentialMonteCarlo.Resampling
public import Papers.arxiv_2508_12361.DiffusionModel

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Sequential Search Framework, Funnel-SMC-A, and Potential Telescoping

This module formalizes the unified sequential search framework for inference-time scaling of
diffusion models: SDE generation strategies and budget-optimal strategy selection, ancestor
genealogies $\rho_t(i, s)$, Table 1 selection operators (DFS, BFS top-$K$, SVDD grouped
top-$K$, and SMC resampling kernels), monotonically non-increasing funnel particle schedules
with NFE accounting, linear adaptive temperature schedules $\lambda_t = \frac{T-t}{T}\lambda$,
telescoping product identities and uniform regularity bounds for the Difference (Diff) and
Maximum (Max) potential functions, and the Tweedie-scored step and argmax readout of F-SMC-A
(Algorithm 1), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_12361.GenerationStrategy`,
  `Papers.arxiv_2508_12361.generatedSample`,
  `Papers.arxiv_2508_12361.IsBudgetOptimalStrategy`: SDE generation strategies and
  budget-constrained reward optimality.
- `Papers.arxiv_2508_12361.AncestorTree`, `Papers.arxiv_2508_12361.ancestorIndex`,
  `Papers.arxiv_2508_12361.ancestorIndex_self`, `Papers.arxiv_2508_12361.ancestorIndex_step`,
  `Papers.arxiv_2508_12361.ancestralTrajectory`: ancestor indexing $\rho_t(i, s)$ and
  ancestral trajectories $\vec{x}_{\rho_t(i, T:t)}$.
- `Papers.arxiv_2508_12361.dfsParentMap`, `Papers.arxiv_2508_12361.topKIndices`,
  `Papers.arxiv_2508_12361.card_topKIndices_le`,
  `Papers.arxiv_2508_12361.weight_le_of_mem_topKIndices`,
  `Papers.arxiv_2508_12361.groupedTopKIndices`, `Papers.arxiv_2508_12361.SmcResamplingScheme`,
  `Papers.arxiv_2508_12361.smcSelectionKernel`: Table 1 selection operators.
- `Papers.arxiv_2508_12361.IsFunnelSchedule`, `Papers.arxiv_2508_12361.IsStrictFunnelSchedule`,
  `Papers.arxiv_2508_12361.totalNFE`, `Papers.arxiv_2508_12361.paperBenchmarkFunnelNFE_eq`,
  `Papers.arxiv_2508_12361.adaptiveTemperature`,
  `Papers.arxiv_2508_12361.adaptiveTemperature_top`,
  `Papers.arxiv_2508_12361.adaptiveTemperature_zero`,
  `Papers.arxiv_2508_12361.adaptiveTemperature_antitone`,
  `Papers.arxiv_2508_12361.adaptiveTemperature_mem_Icc`: funnel particle schedules, NFE
  budget verification, and adaptive temperature scaling.
- `Papers.arxiv_2508_12361.diffPotentialStep`,
  `Papers.arxiv_2508_12361.diffPotentialStepNorm`,
  `Papers.arxiv_2508_12361.prod_diffPotentialStep_eq_exp`,
  `Papers.arxiv_2508_12361.maxPotentialStep`,
  `Papers.arxiv_2508_12361.prod_maxPotentialStep_eq_exp`,
  `Papers.arxiv_2508_12361.diffPotentialStep_pos`,
  `Papers.arxiv_2508_12361.maxPotentialStep_pos`,
  `Papers.arxiv_2508_12361.diffPotentialStep_le_exp`,
  `Papers.arxiv_2508_12361.diffPotentialStep_ge_exp`,
  `Papers.arxiv_2508_12361.maxPotentialStep_le_exp`,
  `Papers.arxiv_2508_12361.maxPotentialStep_ge_exp`,
  `Papers.arxiv_2508_12361.differentiable_diffPotentialStep_lam`,
  `Papers.arxiv_2508_12361.abs_deriv_diffPotentialStep_lam_le`,
  `Papers.arxiv_2508_12361.differentiable_maxPotentialStep_lam`,
  `Papers.arxiv_2508_12361.abs_deriv_maxPotentialStep_lam_le`: Diff and Max potentials,
  telescoping product identities, uniform bounds, and smooth $\lambda$-dependence.
- `Papers.arxiv_2508_12361.fsmcTweedieReward`,
  `Papers.arxiv_2508_12361.fsmcTweedieReward_zero`,
  `Papers.arxiv_2508_12361.fsmcBestParticle`,
  `Papers.arxiv_2508_12361.reward_fsmcBestParticle_ge`: F-SMC-A Tweedie reward and argmax
  readout.
- `Papers.arxiv_2508_12361.tweedieDiffPotentialStep`,
  `Papers.arxiv_2508_12361.tweedieDiffPotentialStepNorm`,
  `Papers.arxiv_2508_12361.prod_tweedieDiffPotentialStep_eq_exp`,
  `Papers.arxiv_2508_12361.tweedieMaxPotentialStep`,
  `Papers.arxiv_2508_12361.prod_tweedieMaxPotentialStep_eq_exp`,
  `Papers.arxiv_2508_12361.differentiable_tweedieDiffPotentialStep_lam`,
  `Papers.arxiv_2508_12361.abs_deriv_tweedieDiffPotentialStep_lam_le`,
  `Papers.arxiv_2508_12361.differentiable_tweedieMaxPotentialStep_lam`,
  `Papers.arxiv_2508_12361.abs_deriv_tweedieMaxPotentialStep_lam_le`: Tweedie-evaluated
  Diff and Max potentials matching Table 1 and Algorithm 1.

## Source correspondence

- `arxiv1.0.tex` (`arXiv:2508.12361v1`):
  - Section 4.1, Eq. (4)–(8),
    Table 1: `GenerationStrategy`, `generatedSample`,
    `IsBudgetOptimalStrategy`, `AncestorTree`, `ancestorIndex`, `ancestralTrajectory`,
    `dfsParentMap`, `topKIndices`, `groupedTopKIndices`, `smcSelectionKernel`,
    `not_exists_uniform_consistent_smcSelectionKernel_systematic`.
  - Section 4.2, Section 5.2, Appendix 4,
    and Algorithm 1: `IsFunnelSchedule`, `IsStrictFunnelSchedule`,
    `totalNFE`, `paperBenchmarkFunnelNFE_eq`, `adaptiveTemperature`, `fsmcTweedieReward`,
    `fsmcBestParticle`, `reward_fsmcBestParticle_ge`.
  - Section 4.3, Eq. (11)–(13), and Appendix 5: `diffPotentialStep`, `diffPotentialStepNorm`,
    `prod_diffPotentialStep_eq_exp`, `maxPotentialStep`, `prod_maxPotentialStep_eq_exp`,
    `tweedieDiffPotentialStep`, `tweedieMaxPotentialStep`, positivity, uniform exponential bounds,
    and smooth $\lambda$-derivative bounds for both Diff and Max.

## Formalization Notes

- Table 1 and Algorithm 1 specify evaluating stage rewards on the Tweedie denoised estimate
  $\vec{x}_{0|t}$ (`fsmcTweedieReward`), whereas the display equations in the proof of Theorem 1
  evaluate $r$ directly on noisy states $\vec{x}_t$ (and initialize Diff with $G_T^{(i)} = 1/N_T$).
  Both the noisy-state formulations (`diffPotentialStep`, `diffPotentialStepNorm`,
  `maxPotentialStep`) and the Tweedie-evaluated formulations (`tweedieDiffPotentialStep`,
  `tweedieDiffPotentialStepNorm`, `tweedieMaxPotentialStep`) are formalized, and both satisfy the
  same telescoping product identity because $\vec{x}_{0|0} = \vec{x}_0$ (`fsmcTweedieReward_zero`).
- Unshuffled systematic resampling (`smcSelectionKernel .systematic`) is exact-mean unbiased
  (`integral_resampledMean_smcSelectionKernel`) but fails uniform $L^2$-consistency across variable
  population sizes (`not_exists_uniform_consistent_smcSelectionKernel_systematic`).
-/

public section

noncomputable section

namespace Papers.arxiv_2508_12361

open MeasureTheory ProbabilityTheory PaperLib PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

section StrategyObjective

/-- An SDE generation strategy $\pi = (\vec{x}_T, \epsilon_T, \ldots, \epsilon_1)$ consisting of
an initial noise sample in `E` and `T` step-wise Gaussian noise increments. -/
abbrev GenerationStrategy (E : Type*) (T : ℕ) : Type _ := E × (Fin T → E)

section SampleMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Terminal sample $\vec{x}(\pi)$ generated by the `T`-step DDPM SDE sampler along `π`. -/
@[expose]
def generatedSample (s : E → ℕ → E) (σ : ℕ → ℝ) (T : ℕ) (π : GenerationStrategy E T) : E :=
  ddpmSamplingMap s σ T π

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Defining formula for `generatedSample`. -/
theorem generatedSample_def (s : E → ℕ → E) (σ : ℕ → ℝ) (T : ℕ) (π : GenerationStrategy E T) :
    generatedSample s σ T π = ddpmSamplingMap s σ T π := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- At horizon `T = 0`, `generatedSample` returns the initial sample `π.1`. -/
@[simp]
theorem generatedSample_zero (s : E → ℕ → E) (σ : ℕ → ℝ) (π : GenerationStrategy E 0) :
    generatedSample s σ 0 π = π.1 := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Recursive step unfolding of `generatedSample`. -/
theorem generatedSample_succ (s : E → ℕ → E) (σ : ℕ → ℝ) (T : ℕ)
    (π : GenerationStrategy E (T + 1)) :
    generatedSample s σ (T + 1) π =
      generatedSample s σ T
        (ddpmSamplingStep s σ (T + 1) π.1 (π.2 0), fun i : Fin T ↦ π.2 i.succ) := rfl

/-- Budget-constrained optimality predicate for a strategy $\pi^{\star} \in \mathcal{E}$
maximizing $r(\vec{x}(\pi), \mathbf{c})$ over `budget : Set (GenerationStrategy E T)`. -/
@[expose]
def IsBudgetOptimalStrategy {c : Type*} (s : E → ℕ → E) (σ : ℕ → ℝ) (T : ℕ)
    (r : E → c → ℝ) (prompt : c) (budget : Set (GenerationStrategy E T))
    (πStar : GenerationStrategy E T) : Prop :=
  πStar ∈ budget ∧
    ∀ π ∈ budget, r (generatedSample s σ T π) prompt ≤ r (generatedSample s σ T πStar) prompt

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Defining formula for `IsBudgetOptimalStrategy`. -/
theorem isBudgetOptimalStrategy_def {c : Type*} (s : E → ℕ → E) (σ : ℕ → ℝ) (T : ℕ)
    (r : E → c → ℝ) (prompt : c) (budget : Set (GenerationStrategy E T))
    (πStar : GenerationStrategy E T) :
    IsBudgetOptimalStrategy s σ T r prompt budget πStar =
      (πStar ∈ budget ∧ ∀ π ∈ budget,
        r (generatedSample s σ T π) prompt ≤ r (generatedSample s σ T πStar) prompt) := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Characterization of `IsBudgetOptimalStrategy`. -/
@[simp, grind =]
theorem isBudgetOptimalStrategy_iff {c : Type*} (s : E → ℕ → E) (σ : ℕ → ℝ) (T : ℕ)
    (r : E → c → ℝ) (prompt : c) (budget : Set (GenerationStrategy E T))
    (πStar : GenerationStrategy E T) :
    IsBudgetOptimalStrategy s σ T r prompt budget πStar ↔
      πStar ∈ budget ∧ ∀ π ∈ budget,
        r (generatedSample s σ T π) prompt ≤ r (generatedSample s σ T πStar) prompt := Iff.rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Restriction of a budget-optimal strategy to any sub-budget containing `πStar`. -/
theorem IsBudgetOptimalStrategy.mono {c : Type*} {s : E → ℕ → E} {σ : ℕ → ℝ} {T : ℕ}
    {r : E → c → ℝ} {prompt : c} {budget₁ budget₂ : Set (GenerationStrategy E T)}
    {πStar : GenerationStrategy E T} (hopt : IsBudgetOptimalStrategy s σ T r prompt budget₂ πStar)
    (hsub : budget₁ ⊆ budget₂) (hmem : πStar ∈ budget₁) :
    IsBudgetOptimalStrategy s σ T r prompt budget₁ πStar :=
  ⟨hmem, fun π hπ ↦ hopt.2 π (hsub hπ)⟩

end SampleMap

end StrategyObjective

section GenealogyAndSelection

/-- Ancestor parent-assignment tree across reverse diffusion layers `0, ..., T`. -/
@[ext]
structure AncestorTree (N : ℕ → ℕ) (T : ℕ) where
  /-- Parent particle index at layer `t + 1` for each particle at layer `t < T`. -/
  parent : ∀ (t : ℕ), t < T → Fin (N t) → Fin (N (t + 1))

/-- Ancestor index $\rho_t(i, s) \in \{0, \ldots, N_s - 1\}$ at layer `s` (`t ≤ s ≤ T`) of the
`i`-th particle at layer `t`. -/
@[expose]
def ancestorIndex {N : ℕ → ℕ} {T : ℕ} (tree : AncestorTree N T) (t : ℕ) (i : Fin (N t)) :
    (s : ℕ) → t ≤ s → s ≤ T → Fin (N s)
  | 0, hts, _ => (Nat.eq_zero_of_le_zero hts) ▸ i
  | s + 1, hts, hsT =>
      if h : t = s + 1 then h ▸ i
      else
        have hts' : t ≤ s := Nat.le_of_lt_succ (lt_of_le_of_ne hts h)
        tree.parent s hsT (ancestorIndex tree t i s hts' (Nat.le_of_succ_le hsT))

/-- Self-ancestor identity $\rho_t(i, t) = i$. -/
@[simp]
theorem ancestorIndex_self {N : ℕ → ℕ} {T : ℕ} (tree : AncestorTree N T) (t : ℕ) (ht : t ≤ T)
    (i : Fin (N t)) : ancestorIndex tree t i t le_rfl ht = i := by
  cases t with
  | zero => rfl
  | succ s => simp [ancestorIndex]

/-- One-step ancestor recurrence $\rho_t(i, s + 1) = \mathrm{parent}_s(\rho_t(i, s))$. -/
theorem ancestorIndex_step {N : ℕ → ℕ} {T : ℕ} (tree : AncestorTree N T) {t s : ℕ}
    (hts : t ≤ s) (hsT : s < T) (i : Fin (N t)) :
    ancestorIndex tree t i (s + 1) (Nat.le_succ_of_le hts) hsT =
      tree.parent s hsT (ancestorIndex tree t i s hts hsT.le) := by
  have hne : t ≠ s + 1 := by omega
  simp [ancestorIndex, hne]

/-- Transitivity of ancestor genealogy across intermediate layers `t ≤ s ≤ u ≤ T`. -/
theorem ancestorIndex_trans {N : ℕ → ℕ} {T : ℕ} (tree : AncestorTree N T) {t s u : ℕ}
    (hts : t ≤ s) (hsu : s ≤ u) (huT : u ≤ T) (i : Fin (N t)) :
    ancestorIndex tree s (ancestorIndex tree t i s hts (hsu.trans huT)) u hsu huT =
      ancestorIndex tree t i u (hts.trans hsu) huT := by
  induction u with
  | zero => have hs0 : s = 0 := Nat.eq_zero_of_le_zero hsu; subst hs0; simp
  | succ u ih =>
      rcases eq_or_lt_of_le hsu with rfl | hlt
      · simp
      · have hsu' : s ≤ u := Nat.le_of_lt_succ hlt
        rw [ancestorIndex_step tree hsu' huT, ancestorIndex_step tree (hts.trans hsu') huT,
          ih hsu' (Nat.le_of_succ_le huT)]

/-- Full ancestral trajectory $\vec{x}_{\rho_t(i, T:t)} : \mathrm{Fin}(T - t + 1) \to X$ ordered
from timestep `T` (index `0`) down to timestep `t` (index `Fin.last (T - t)`). -/
@[expose]
def ancestralTrajectory {X : Type*} {N : ℕ → ℕ} {T : ℕ} (tree : AncestorTree N T)
    (particles : ∀ (s : ℕ), s ≤ T → Fin (N s) → X) (t : ℕ) (ht : t ≤ T) (i : Fin (N t)) :
    Fin (T - t + 1) → X :=
  fun k ↦ particles (T - k.val) (Nat.sub_le T k.val)
    (ancestorIndex tree t i (T - k.val) (by omega) (Nat.sub_le T k.val))

/-- At index `0`, `ancestralTrajectory` evaluates to the root ancestor at timestep `T`. -/
@[simp]
theorem ancestralTrajectory_zero {X : Type*} {N : ℕ → ℕ} {T : ℕ} (tree : AncestorTree N T)
    (particles : ∀ (s : ℕ), s ≤ T → Fin (N s) → X) (t : ℕ) (ht : t ≤ T) (i : Fin (N t)) :
    ancestralTrajectory tree particles t ht i 0 =
      particles T le_rfl (ancestorIndex tree t i T ht le_rfl) := by
  simp [ancestralTrajectory]

/-- Evaluation of `ancestralTrajectory` at any layer `s = T - k.val`. -/
theorem ancestralTrajectory_apply {X : Type*} {N : ℕ → ℕ} {T : ℕ} (tree : AncestorTree N T)
    (particles : ∀ (s : ℕ), s ≤ T → Fin (N s) → X) (t : ℕ) (ht : t ≤ T) (i : Fin (N t))
    (k : Fin (T - t + 1)) (s : ℕ) (hs : s = T - k.val) (hsT : s ≤ T) (hts : t ≤ s) :
    ancestralTrajectory tree particles t ht i k =
      particles s hsT (ancestorIndex tree t i s hts hsT) := by
  subst hs; rfl

/-- At index `Fin.last (T - t)`, `ancestralTrajectory` evaluates to particle `i` at layer `t`. -/
@[simp]
theorem ancestralTrajectory_last {X : Type*} {N : ℕ → ℕ} {T : ℕ} (tree : AncestorTree N T)
    (particles : ∀ (s : ℕ), s ≤ T → Fin (N s) → X) (t : ℕ) (ht : t ≤ T) (i : Fin (N t)) :
    ancestralTrajectory tree particles t ht i (Fin.last (T - t)) = particles t ht i := by
  rw [ancestralTrajectory_apply tree particles t ht i (Fin.last (T - t)) t
    (Nat.sub_sub_self ht).symm ht le_rfl, ancestorIndex_self]

/-- Table 1 DFS selection rule ($\mathcal{I}_t = \mathcal{I}_{t-1}$): identity parent map. -/
@[expose]
def dfsParentMap (N : ℕ) : Fin N → Fin N := id

/-- Evaluation of `dfsParentMap`. -/
@[simp]
theorem dfsParentMap_apply (N : ℕ) (i : Fin N) : dfsParentMap N i = i := rfl

/-- Constant-width ancestor tree induced by `dfsParentMap` across `T` steps. -/
@[expose]
def dfsAncestorTree (N₀ T : ℕ) : AncestorTree (fun _ ↦ N₀) T where
  parent _ _ := dfsParentMap N₀

/-- Under `dfsAncestorTree`, every ancestor index equals the particle's own index `i`. -/
@[simp]
theorem ancestorIndex_dfsAncestorTree (N₀ T t : ℕ) (i : Fin N₀) (s : ℕ) (hts : t ≤ s)
    (hsT : s ≤ T) : ancestorIndex (dfsAncestorTree N₀ T) t i s hts hsT = i := by
  induction s with
  | zero => have ht0 : t = 0 := Nat.eq_zero_of_le_zero hts; subst ht0; rfl
  | succ s ih =>
      rcases eq_or_lt_of_le hts with rfl | hlt
      · exact ancestorIndex_self _ _ _ _
      · rw [ancestorIndex_step _ (Nat.le_of_lt_succ hlt) hsT,
          ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hsT)]
        rfl

private noncomputable def topKIndicesIn {ι : Type*} [DecidableEq ι] (S : Finset ι) (w : ι → ℝ) :
    ℕ → Finset ι
  | 0 => ∅
  | K + 1 =>
      let prev := topKIndicesIn S w K
      if h : (S \ prev).Nonempty then
        insert (Classical.choose (Finset.exists_max_image (S \ prev) w h)) prev
      else prev

private lemma topKIndicesIn_subset {ι : Type*} [DecidableEq ι] (S : Finset ι) (w : ι → ℝ) :
    ∀ K : ℕ, topKIndicesIn S w K ⊆ S
  | 0 => Finset.empty_subset S
  | K + 1 => by
      dsimp only [topKIndicesIn]
      split_ifs with h
      · exact Finset.insert_subset
          (Finset.mem_sdiff.mp (Classical.choose_spec (Finset.exists_max_image _ w h)).1).1
          (topKIndicesIn_subset S w K)
      · exact topKIndicesIn_subset S w K

private lemma card_topKIndicesIn_le {ι : Type*} [DecidableEq ι] (S : Finset ι) (w : ι → ℝ) :
    ∀ K : ℕ, (topKIndicesIn S w K).card ≤ K
  | 0 => by simp [topKIndicesIn]
  | K + 1 => by
      dsimp only [topKIndicesIn]
      split_ifs with h
      · exact (Finset.card_insert_le _ _).trans
          (Nat.add_le_add_right (card_topKIndicesIn_le S w K) 1)
      · exact (card_topKIndicesIn_le S w K).trans (Nat.le_succ K)

private lemma weight_le_of_mem_topKIndicesIn {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (w : ι → ℝ) :
    ∀ (K : ℕ) {i j : ι}, i ∈ topKIndicesIn S w K → j ∈ S \ topKIndicesIn S w K → w j ≤ w i
  | 0, _, _, hi, _ => by simp [topKIndicesIn] at hi
  | K + 1, i, j, hi, hj => by
      dsimp only [topKIndicesIn] at hi hj
      split_ifs at hi hj with h
      · set iStar := Classical.choose (Finset.exists_max_image (S \ topKIndicesIn S w K) w h)
        have hiStar : iStar ∈ S \ topKIndicesIn S w K ∧
            ∀ z ∈ S \ topKIndicesIn S w K, w z ≤ w iStar :=
          Classical.choose_spec (Finset.exists_max_image (S \ topKIndicesIn S w K) w h)
        have hjPrev : j ∈ S \ topKIndicesIn S w K := by
          rw [Finset.mem_sdiff] at hj ⊢
          exact ⟨hj.1, fun hmem ↦ hj.2 (Finset.mem_insert_of_mem hmem)⟩
        rcases Finset.mem_insert.mp hi with rfl | hiPrev
        · exact hiStar.2 j hjPrev
        · exact (hiStar.2 j hjPrev).trans (weight_le_of_mem_topKIndicesIn S w K hiPrev hiStar.1)
      · exact weight_le_of_mem_topKIndicesIn S w K hi hj

/-- Table 1 BFS selection operator $\mathrm{Top}(w, K)$ selecting up to `K` highest-weight
indices in `Fin N`. -/
def topKIndices {N : ℕ} (w : Fin N → ℝ) (K : ℕ) : Finset (Fin N) :=
  topKIndicesIn Finset.univ w K

/-- Selecting `K = 0` top indices produces the empty set. -/
@[simp]
theorem topKIndices_zero {N : ℕ} (w : Fin N → ℝ) : topKIndices w 0 = ∅ := by
  dsimp [topKIndices, topKIndicesIn]

/-- `topKIndices w K` selects at most `K` particle indices. -/
theorem card_topKIndices_le {N : ℕ} (w : Fin N → ℝ) (K : ℕ) : (topKIndices w K).card ≤ K :=
  card_topKIndicesIn_le Finset.univ w K

/-- Every index selected by `topKIndices w K` dominates every unselected index in weight. -/
theorem weight_le_of_mem_topKIndices {N : ℕ} {w : Fin N → ℝ} {K : ℕ} {i j : Fin N}
    (hi : i ∈ topKIndices w K) (hj : j ∉ topKIndices w K) : w j ≤ w i :=
  weight_le_of_mem_topKIndicesIn Finset.univ w K hi
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩)

/-- Table 1 SVDD grouped top-$K$ selection operator $\bigcup_g \mathrm{Top}_g(w, K)$ selecting up
to `K` highest-weight indices within each group `g : Fin G`. -/
def groupedTopKIndices {N G : ℕ} (groupOf : Fin N → Fin G) (w : Fin N → ℝ) (K : ℕ) :
    Finset (Fin N) :=
  Finset.univ.biUnion fun g : Fin G ↦
    topKIndicesIn (Finset.univ.filter fun i ↦ groupOf i = g) w K

/-- `groupedTopKIndices` selects at most `G * K` indices across `G` groups. -/
theorem card_groupedTopKIndices_le {N G : ℕ} (groupOf : Fin N → Fin G) (w : Fin N → ℝ) (K : ℕ) :
    (groupedTopKIndices groupOf w K).card ≤ G * K := by
  dsimp only [groupedTopKIndices]
  calc (Finset.univ.biUnion fun g : Fin G ↦
          topKIndicesIn (Finset.univ.filter fun i ↦ groupOf i = g) w K).card
    _ ≤ ∑ g : Fin G, (topKIndicesIn (Finset.univ.filter fun i ↦ groupOf i = g) w K).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _g : Fin G, K := Finset.sum_le_sum fun g _ ↦ card_topKIndicesIn_le _ w K
    _ = G * K := by simp

/-- Within each group, every index selected by `groupedTopKIndices` dominates every unselected
index in the same group. -/
theorem weight_le_of_mem_groupedTopKIndices {N G : ℕ} {groupOf : Fin N → Fin G} {w : Fin N → ℝ}
    {K : ℕ} {i j : Fin N} (hi : i ∈ groupedTopKIndices groupOf w K)
    (hj : j ∉ groupedTopKIndices groupOf w K) (hg : groupOf j = groupOf i) : w j ≤ w i := by
  dsimp only [groupedTopKIndices] at hi hj
  rw [Finset.mem_biUnion] at hi hj
  rcases hi with ⟨g, _, hgi⟩
  have hgi' : groupOf i = g := (Finset.mem_filter.mp (topKIndicesIn_subset _ w K hgi)).2
  subst hgi'
  have hj' : j ∉ topKIndicesIn (Finset.univ.filter fun z ↦ groupOf z = groupOf i) w K :=
    fun hmem ↦ hj ⟨groupOf i, Finset.mem_univ _, hmem⟩
  exact weight_le_of_mem_topKIndicesIn _ w K hgi
    (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ j, hg⟩, hj'⟩)

/-- Supported SMC resampling schemes in Table 1 and Appendix 2. -/
inductive SmcResamplingScheme : Type
  /-- Multinomial resampling. -/
  | multinomial
  /-- Stratified resampling. -/
  | stratified
  /-- Systematic resampling (default in F-SMC-A). -/
  | systematic
  deriving DecidableEq

/-- Table 1 SMC resampling Markov kernel drawing `m + 1` ancestor indices from `n + 1` weighted
particles on `Convexity.StdSimplex ℝ≥0 (Fin (n + 1))`. -/
@[expose]
def smcSelectionKernel (scheme : SmcResamplingScheme) (n m : ℕ) :
    Kernel (Convexity.StdSimplex ℝ≥0 (Fin (n + 1))) (Fin (m + 1) → Fin (n + 1)) :=
  match scheme with
  | .multinomial => ProbabilityTheory.multinomialResampleKernel n m
  | .stratified => ProbabilityTheory.stratifiedResampleKernel n m
  | .systematic => ProbabilityTheory.systematicResampleKernel n m

/-- Every `smcSelectionKernel` is a Markov kernel. -/
instance isMarkovKernel_smcSelectionKernel (scheme : SmcResamplingScheme) (n m : ℕ) :
    IsMarkovKernel (smcSelectionKernel scheme n m) := by
  cases scheme
  · exact ProbabilityTheory.instIsMarkovKernelMultinomialResampleKernel n m
  · exact ProbabilityTheory.instIsMarkovKernelStratifiedResampleKernel n m
  · exact ProbabilityTheory.instIsMarkovKernelSystematicResampleKernel n m

/-- Multinomial `smcSelectionKernel` is $L^2$-consistent with constant `1`. -/
theorem isConsistentResamplingKernel_smcSelectionKernel_multinomial (n m : ℕ) :
    ProbabilityTheory.IsConsistentResamplingKernel (smcSelectionKernel .multinomial n m) 1 :=
  ProbabilityTheory.isConsistentResamplingKernel_multinomial n m

/-- Stratified `smcSelectionKernel` is $L^2$-consistent with constant `1`. -/
theorem isConsistentResamplingKernel_smcSelectionKernel_stratified (n m : ℕ) :
    ProbabilityTheory.IsConsistentResamplingKernel (smcSelectionKernel .stratified n m) 1 :=
  ProbabilityTheory.isConsistentResamplingKernel_stratified n m

/-- Unshuffled systematic `smcSelectionKernel` fails uniform $L^2$-consistency across variable
population sizes `(n, m)`. -/
theorem not_exists_uniform_consistent_smcSelectionKernel_systematic :
    ¬ ∃ C : ℝ, ∀ n m : ℕ,
      ProbabilityTheory.IsConsistentResamplingKernel (smcSelectionKernel .systematic n m) C :=
  ProbabilityTheory.not_exists_uniform_consistent_systematic

/-- Every `smcSelectionKernel` (multinomial, stratified, or systematic) is exact-mean unbiased. -/
theorem integral_resampledMean_smcSelectionKernel (scheme : SmcResamplingScheme) (n m : ℕ)
    (w : Convexity.StdSimplex ℝ≥0 (Fin (n + 1))) (φ : Fin (n + 1) → ℝ) :
    ∫ a, ProbabilityTheory.resampledMean a φ ∂(smcSelectionKernel scheme n m w) =
      ProbabilityTheory.simplexEval w φ := by
  cases scheme with
  | multinomial => exact ProbabilityTheory.integral_resampledMean_multinomialResampleKernel w φ
  | stratified => exact ProbabilityTheory.integral_resampledMean_stratifiedResampleKernel w φ
  | systematic => exact ProbabilityTheory.integral_resampledMean_systematicResampleKernel w φ

end GenealogyAndSelection

section FunnelAndAdaptiveTemperature

/-- Funnel particle schedule predicate $N_0 \le N_1 \le \cdots \le N_T$ ensuring that the
particle count is non-increasing along the reverse denoising trajectory $T \to \cdots \to 0$. -/
@[expose]
def IsFunnelSchedule (N : ℕ → ℕ) (T : ℕ) : Prop := ∀ t < T, N t ≤ N (t + 1)

/-- Defining formula for `IsFunnelSchedule`. -/
theorem isFunnelSchedule_def (N : ℕ → ℕ) (T : ℕ) :
    IsFunnelSchedule N T = ∀ t < T, N t ≤ N (t + 1) := rfl

/-- Characterization of `IsFunnelSchedule`. -/
@[simp, grind =]
theorem isFunnelSchedule_iff (N : ℕ → ℕ) (T : ℕ) :
    IsFunnelSchedule N T ↔ ∀ t < T, N t ≤ N (t + 1) := Iff.rfl

/-- Monotonicity of a funnel schedule across any pair of timesteps `s ≤ t ≤ T`. -/
theorem IsFunnelSchedule.monotone_le {N : ℕ → ℕ} {T : ℕ} (hN : IsFunnelSchedule N T)
    {s t : ℕ} (hst : s ≤ t) (ht : t ≤ T) : N s ≤ N t := by
  induction t with
  | zero => have hs0 : s = 0 := Nat.eq_zero_of_le_zero hst; subst hs0; exact le_rfl
  | succ t ih =>
      rcases eq_or_lt_of_le hst with rfl | hlt
      · exact le_rfl
      · exact (ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le ht)).trans (hN t ht)

/-- Strict funnel particle schedule predicate $N_0 < N_1 < \cdots < N_T$. -/
@[expose]
def IsStrictFunnelSchedule (N : ℕ → ℕ) (T : ℕ) : Prop := ∀ t < T, N t < N (t + 1)

/-- Defining formula for `IsStrictFunnelSchedule`. -/
theorem isStrictFunnelSchedule_def (N : ℕ → ℕ) (T : ℕ) :
    IsStrictFunnelSchedule N T = ∀ t < T, N t < N (t + 1) := rfl

/-- Characterization of `IsStrictFunnelSchedule`. -/
@[simp, grind =]
theorem isStrictFunnelSchedule_iff (N : ℕ → ℕ) (T : ℕ) :
    IsStrictFunnelSchedule N T ↔ ∀ t < T, N t < N (t + 1) := Iff.rfl

/-- Every strict funnel schedule is a funnel schedule. -/
theorem IsStrictFunnelSchedule.toIsFunnelSchedule {N : ℕ → ℕ} {T : ℕ}
    (hN : IsStrictFunnelSchedule N T) : IsFunnelSchedule N T := fun t ht ↦ (hN t ht).le

/-- Total Number of Function Evaluations (NFE) $\sum_{t=1}^T N_t$ across `T` reverse steps. -/
@[expose]
def totalNFE (N : ℕ → ℕ) (T : ℕ) : ℕ := ∑ t ∈ Finset.Icc 1 T, N t

/-- Defining formula for `totalNFE`. -/
theorem totalNFE_def (N : ℕ → ℕ) (T : ℕ) : totalNFE N T = ∑ t ∈ Finset.Icc 1 T, N t := rfl

/-- Total NFE of a constant particle count `N₀` over `T` steps equals `T * N₀`. -/
@[simp]
theorem totalNFE_const (N₀ T : ℕ) : totalNFE (fun _ ↦ N₀) T = T * N₀ := by simp [totalNFE]

/-- The paper's 30-step benchmark funnel schedule `[12, 10, 6, 4, 4]` across blocks of
`[10, 5, 5, 5, 5]` steps (for `t = 30` down to `t = 1`). -/
@[expose]
def paperBenchmarkFunnelSchedule (t : ℕ) : ℕ :=
  if t ≤ 5 then 4 else if t ≤ 10 then 4 else if t ≤ 15 then 6 else if t ≤ 20 then 10 else 12

/-- `paperBenchmarkFunnelSchedule` satisfies the funnel monotonicity condition for `T = 30`. -/
theorem isFunnelSchedule_paperBenchmarkFunnelSchedule :
    IsFunnelSchedule paperBenchmarkFunnelSchedule 30 := by
  intro t ht; interval_cases t <;> decide

/-- Exact NFE budget verification for `paperBenchmarkFunnelSchedule`: across the 5 blocks of
`[10, 5, 5, 5, 5]` steps with particle counts `[12, 10, 6, 4, 4]`, `totalNFE = 240 = 8 * 30`. -/
theorem paperBenchmarkFunnelNFE_eq :
    totalNFE paperBenchmarkFunnelSchedule 30 = 240 ∧ 240 = 8 * 30 := by decide

/-- Adaptive reward temperature schedule $\lambda_t = \frac{T - t}{T} \lambda$, linearly ramping
reward influence from `0` at `t = T` to `lam` at `t = 0`. -/
@[expose]
def adaptiveTemperature (lam : ℝ) (T t : ℕ) : ℝ := ((T - t : ℕ) : ℝ) / (T : ℝ) * lam

/-- Defining formula for `adaptiveTemperature`. -/
theorem adaptiveTemperature_def (lam : ℝ) (T t : ℕ) :
    adaptiveTemperature lam T t = ((T - t : ℕ) : ℝ) / (T : ℝ) * lam := rfl

/-- At the initial noise step `t = T`, the adaptive temperature vanishes: $\lambda_T = 0$. -/
@[simp]
theorem adaptiveTemperature_top (lam : ℝ) (T : ℕ) : adaptiveTemperature lam T T = 0 := by
  simp [adaptiveTemperature]

/-- At the clean terminal step `t = 0` (for `0 < T`), the adaptive temperature reaches `lam`. -/
@[simp]
theorem adaptiveTemperature_zero (lam : ℝ) {T : ℕ} (hT : 0 < T) :
    adaptiveTemperature lam T 0 = lam := by
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  simp [adaptiveTemperature, div_self hT_ne]

/-- For `0 ≤ lam`, `adaptiveTemperature lam T` is antitone in the timestep `t`. -/
theorem adaptiveTemperature_antitone {lam : ℝ} (hlam : 0 ≤ lam) (T : ℕ) :
    Antitone (adaptiveTemperature lam T) := by
  intro t₁ t₂ hle
  have hsub : ((T - t₂ : ℕ) : ℝ) ≤ ((T - t₁ : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.sub_le_sub_left hle T)
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsub (Nat.cast_nonneg T)) hlam

/-- For `0 ≤ lam`, every value `adaptiveTemperature lam T t` lies in `[0, lam]`. -/
theorem adaptiveTemperature_mem_Icc {lam : ℝ} (hlam : 0 ≤ lam) (T t : ℕ) :
    adaptiveTemperature lam T t ∈ Set.Icc 0 lam := by
  refine ⟨by rw [adaptiveTemperature_def]; positivity, ?_⟩
  cases T with
  | zero => simp [adaptiveTemperature, hlam]
  | succ T' =>
      calc adaptiveTemperature lam (T' + 1) t
        _ ≤ adaptiveTemperature lam (T' + 1) 0 :=
            adaptiveTemperature_antitone hlam (T' + 1) (Nat.zero_le t)
        _ = lam := adaptiveTemperature_zero lam (Nat.succ_pos T')

/-- Uniform magnitude bound `|adaptiveTemperature lam T t| ≤ |lam|` for arbitrary `lam : ℝ`. -/
theorem abs_adaptiveTemperature_le (lam : ℝ) (T t : ℕ) :
    |adaptiveTemperature lam T t| ≤ |lam| := by
  rw [adaptiveTemperature_def, abs_mul, abs_of_nonneg (by positivity)]
  have hfrac : ((T - t : ℕ) : ℝ) / (T : ℝ) ≤ 1 := by
    cases T with
    | zero => simp
    | succ T' => exact (div_le_one (by positivity)).mpr (Nat.cast_le.mpr (Nat.sub_le (T' + 1) t))
  exact mul_le_of_le_one_left (abs_nonneg lam) hfrac

end FunnelAndAdaptiveTemperature

section PotentialsAndRegularity

private def timeDiffPotentialStep {E : Type*} (R : ℕ → E → ℝ) (lam : ℝ) (T : ℕ)
    (s : Fin (T + 1)) (x : Fin (T + 1) → E) : ℝ :=
  Fin.cases 1 (fun k : Fin T ↦
    Real.exp (adaptiveTemperature lam T (T - (k.val + 1)) * R (T - (k.val + 1)) (x k.succ) -
      adaptiveTemperature lam T (T - k.val) * R (T - k.val) (x k.castSucc))) s

private def timeDiffPotentialTerm {E : Type*} (R : ℕ → E → ℝ) (lam : ℝ) (T : ℕ)
    (x : Fin (T + 1) → E) (m : ℕ) : ℝ :=
  if hm : m < T + 1 then adaptiveTemperature lam T (T - m) * R (T - m) (x ⟨m, hm⟩) else 0

private lemma prod_timeDiffPotentialStep_eq_exp {E : Type*} (R : ℕ → E → ℝ) (lam : ℝ) {T : ℕ}
    (hT : 0 < T) (x : Fin (T + 1) → E) :
    ∏ s : Fin (T + 1), timeDiffPotentialStep R lam T s x =
      Real.exp (lam * R 0 (x (Fin.last T))) := by
  rw [Fin.prod_univ_succ]
  have h0 : timeDiffPotentialStep R lam T 0 x = 1 := rfl
  rw [h0, one_mul]
  have hstep (k : Fin T) : timeDiffPotentialStep R lam T k.succ x =
      Real.exp (timeDiffPotentialTerm R lam T x (k.val + 1) -
        timeDiffPotentialTerm R lam T x k.val) := by
    have h1 : timeDiffPotentialTerm R lam T x (k.val + 1) =
        adaptiveTemperature lam T (T - (k.val + 1)) * R (T - (k.val + 1)) (x k.succ) := by
      rw [timeDiffPotentialTerm]; split_ifs with hlt <;> [rfl; omega]
    have hk : timeDiffPotentialTerm R lam T x k.val =
        adaptiveTemperature lam T (T - k.val) * R (T - k.val) (x k.castSucc) := by
      rw [timeDiffPotentialTerm]; split_ifs with hlt <;> [rfl; omega]
    change Real.exp _ = _; rw [h1, hk]
  simp_rw [hstep, ← Real.exp_sum]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
      timeDiffPotentialTerm R lam T x (k + 1) - timeDiffPotentialTerm R lam T x k),
    Finset.sum_range_sub]
  congr 1
  have hT_eq : timeDiffPotentialTerm R lam T x T = lam * R 0 (x (Fin.last T)) := by
    simp [timeDiffPotentialTerm, adaptiveTemperature_zero lam hT, Fin.last]
  have h0_eq : timeDiffPotentialTerm R lam T x 0 = 0 := by simp [timeDiffPotentialTerm]
  rw [hT_eq, h0_eq, sub_zero]

private lemma timeDiffPotentialStep_pos {E : Type*} (R : ℕ → E → ℝ) (lam : ℝ) (T : ℕ)
    (s : Fin (T + 1)) (x : Fin (T + 1) → E) : 0 < timeDiffPotentialStep R lam T s x := by
  refine Fin.cases zero_lt_one (fun _ ↦ Real.exp_pos _) s

private lemma timeDiffPotentialStep_bounds {E : Type*} {R : ℕ → E → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ t y, |R t y| ≤ M) (lam : ℝ) (T : ℕ) (s : Fin (T + 1)) (x : Fin (T + 1) → E) :
    Real.exp (-(2 * |lam| * M)) ≤ timeDiffPotentialStep R lam T s x ∧
      timeDiffPotentialStep R lam T s x ≤ Real.exp (2 * |lam| * M) := by
  refine Fin.cases ⟨Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg lam]),
      Real.one_le_exp (by positivity)⟩ (fun k ↦ ?_) s
  have h1 : |adaptiveTemperature lam T (T - (k.val + 1)) * R (T - (k.val + 1)) (x k.succ)| ≤
      |lam| * M := by
    rw [abs_mul]
    exact mul_le_mul (abs_adaptiveTemperature_le lam T _) (hM _ _) (abs_nonneg _) (abs_nonneg _)
  have h2 : |adaptiveTemperature lam T (T - k.val) * R (T - k.val) (x k.castSucc)| ≤
      |lam| * M := by
    rw [abs_mul]
    exact mul_le_mul (abs_adaptiveTemperature_le lam T _) (hM _ _) (abs_nonneg _) (abs_nonneg _)
  have habs : |adaptiveTemperature lam T (T - (k.val + 1)) * R (T - (k.val + 1)) (x k.succ) -
      adaptiveTemperature lam T (T - k.val) * R (T - k.val) (x k.castSucc)| ≤ 2 * |lam| * M :=
    (abs_sub _ _).trans (by linarith)
  exact ⟨Real.exp_le_exp.mpr (abs_le.mp habs).1, Real.exp_le_exp.mpr (abs_le.mp habs).2⟩

private def timeDiffStepCoeff {E : Type*} (R : ℕ → E → ℝ) (T : ℕ) (k : Fin T)
    (x : Fin (T + 1) → E) : ℝ :=
  (((k.val + 1 : ℕ) : ℝ) / (T : ℝ)) * R (T - (k.val + 1)) (x k.succ) -
    ((k.val : ℝ) / (T : ℝ)) * R (T - k.val) (x k.castSucc)

private lemma timeDiffPotentialStep_succ_eq_exp_mul {E : Type*} (R : ℕ → E → ℝ) (T : ℕ)
    (k : Fin T) (x : Fin (T + 1) → E) (lam : ℝ) :
    timeDiffPotentialStep R lam T k.succ x = Real.exp (timeDiffStepCoeff R T k x * lam) := by
  change Real.exp _ = _
  rw [adaptiveTemperature_def, adaptiveTemperature_def,
    Nat.sub_sub_self (by omega : k.val + 1 ≤ T), Nat.sub_sub_self (by omega : k.val ≤ T)]
  dsimp only [timeDiffStepCoeff]; congr 1; ring

private lemma differentiable_timeDiffPotentialStep_lam {E : Type*} (R : ℕ → E → ℝ) (T : ℕ)
    (s : Fin (T + 1)) (x : Fin (T + 1) → E) :
    Differentiable ℝ (fun lam ↦ timeDiffPotentialStep R lam T s x) := by
  refine Fin.cases (differentiable_const 1) (fun k ↦ ?_) s
  simp_rw [timeDiffPotentialStep_succ_eq_exp_mul]
  exact Real.differentiable_exp.comp (differentiable_id.const_mul (timeDiffStepCoeff R T k x))

private lemma abs_deriv_timeDiffPotentialStep_lam_le {E : Type*} {R : ℕ → E → ℝ} {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ t y, |R t y| ≤ M) (lam : ℝ) (T : ℕ) (s : Fin (T + 1))
    (x : Fin (T + 1) → E) :
    |deriv (fun μ ↦ timeDiffPotentialStep R μ T s x) lam| ≤ 2 * M * Real.exp (2 * |lam| * M) := by
  refine Fin.cases ?_ (fun k ↦ ?_) s
  · have h0 : (fun μ ↦ timeDiffPotentialStep R μ T 0 x) = fun _ ↦ 1 := rfl
    rw [h0]; simp only [deriv_const', abs_zero]; positivity
  simp_rw [timeDiffPotentialStep_succ_eq_exp_mul]
  set coeff := timeDiffStepCoeff R T k x
  have hderiv : deriv (fun μ ↦ Real.exp (coeff * μ)) lam = Real.exp (coeff * lam) * coeff :=
    ((Real.hasDerivAt_exp (coeff * lam)).comp lam
      (by simpa using (hasDerivAt_id lam).const_mul coeff)).deriv
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt k.isLt)
  have hfrac1 : (((k.val + 1 : ℕ) : ℝ) / (T : ℝ)) ≤ 1 :=
    (div_le_one hT_pos).mpr (Nat.cast_le.mpr (by omega))
  have hfrac0 : ((k.val : ℝ) / (T : ℝ)) ≤ 1 :=
    (div_le_one hT_pos).mpr (Nat.cast_le.mpr (by omega))
  have hcoeff_abs : |coeff| ≤ 2 * M := by
    dsimp only [coeff, timeDiffStepCoeff]
    have ha1 : |(((k.val + 1 : ℕ) : ℝ) / (T : ℝ)) * R (T - (k.val + 1)) (x k.succ)| ≤ M := by
      rw [abs_mul, abs_of_nonneg (by positivity), ← one_mul M]
      exact mul_le_mul hfrac1 (hM _ _) (abs_nonneg _) zero_le_one
    have ha2 : |((k.val : ℝ) / (T : ℝ)) * R (T - k.val) (x k.castSucc)| ≤ M := by
      rw [abs_mul, abs_of_nonneg (by positivity), ← one_mul M]
      exact mul_le_mul hfrac0 (hM _ _) (abs_nonneg _) zero_le_one
    exact (abs_sub _ _).trans (by linarith)
  have hexp_le : Real.exp (coeff * lam) ≤ Real.exp (2 * |lam| * M) := by
    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul]
    calc |coeff| * |lam| ≤ (2 * M) * |lam| := mul_le_mul_of_nonneg_right hcoeff_abs (abs_nonneg lam)
      _ = 2 * |lam| * M := by ring
  rw [hderiv, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (coeff * lam) * |coeff| ≤ Real.exp (2 * |lam| * M) * (2 * M) :=
        mul_le_mul hexp_le hcoeff_abs (abs_nonneg _) (Real.exp_pos _).le
    _ = 2 * M * Real.exp (2 * |lam| * M) := by ring

private def timeMaxRewardPrefix {E : Type*} (R : ℕ → E → ℝ) (T : ℕ) (x : Fin (T + 1) → E)
    (m : ℕ) (hm : 1 ≤ m) : ℝ :=
  (Finset.Icc 1 m).sup' (Finset.nonempty_Icc.mpr hm)
    (fun j ↦ if hj : j < T + 1 then R (T - j) (x ⟨j, hj⟩) else 0)

private def timeMaxRawCoeff {E : Type*} (R : ℕ → E → ℝ) (T : ℕ) (s : Fin (T + 1))
    (x : Fin (T + 1) → E) : ℝ :=
  if h0 : s = 0 then 0
  else timeMaxRewardPrefix R T x s.val (Nat.pos_of_ne_zero (Fin.val_ne_of_ne h0))

private def timeMaxPotentialRawStep {E : Type*} (R : ℕ → E → ℝ) (lam : ℝ) (T : ℕ)
    (s : Fin (T + 1)) (x : Fin (T + 1) → E) : ℝ :=
  if h0 : s = 0 then 1
  else Real.exp (lam * timeMaxRewardPrefix R T x s.val (Nat.pos_of_ne_zero (Fin.val_ne_of_ne h0)))

private def timeMaxPotentialStep {E : Type*} (R : ℕ → E → ℝ) (lam : ℝ) (T : ℕ) (s : Fin (T + 1))
    (x : Fin (T + 1) → E) : ℝ :=
  if s = 0 then 1
  else if s = Fin.last T then
    Real.exp (lam * R 0 (x (Fin.last T))) /
      ∏ u ∈ Finset.univ.erase (Fin.last T), timeMaxPotentialRawStep R lam T u x
  else timeMaxPotentialRawStep R lam T s x

private def timeMaxStepCoeff {E : Type*} (R : ℕ → E → ℝ) (T : ℕ) (s : Fin (T + 1))
    (x : Fin (T + 1) → E) : ℝ :=
  if s = 0 then 0
  else if s = Fin.last T then
    R 0 (x (Fin.last T)) - ∑ u ∈ Finset.univ.erase (Fin.last T), timeMaxRawCoeff R T u x
  else timeMaxRawCoeff R T s x

private lemma timeMaxPotentialRawStep_eq_exp_mul {E : Type*} (R : ℕ → E → ℝ) (lam : ℝ) (T : ℕ)
    (s : Fin (T + 1)) (x : Fin (T + 1) → E) :
    timeMaxPotentialRawStep R lam T s x = Real.exp (timeMaxRawCoeff R T s x * lam) := by
  dsimp only [timeMaxPotentialRawStep, timeMaxRawCoeff]
  split_ifs <;> [simp; rw [mul_comm]]

private lemma timeMaxPotentialStep_eq_exp_mul {E : Type*} (R : ℕ → E → ℝ) (lam : ℝ) (T : ℕ)
    (s : Fin (T + 1)) (x : Fin (T + 1) → E) :
    timeMaxPotentialStep R lam T s x = Real.exp (timeMaxStepCoeff R T s x * lam) := by
  dsimp only [timeMaxPotentialStep, timeMaxStepCoeff]
  split_ifs with h0 hlast
  · simp
  · have hprod : ∏ u ∈ Finset.univ.erase (Fin.last T), timeMaxPotentialRawStep R lam T u x =
        Real.exp ((∑ u ∈ Finset.univ.erase (Fin.last T), timeMaxRawCoeff R T u x) * lam) := by
      simp_rw [timeMaxPotentialRawStep_eq_exp_mul, ← Real.exp_sum, Finset.sum_mul]
    rw [hprod, ← Real.exp_sub]; congr 1; ring
  · exact timeMaxPotentialRawStep_eq_exp_mul R lam T s x

private lemma abs_timeMaxRewardPrefix_le {E : Type*} {R : ℕ → E → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ t y, |R t y| ≤ M) (T : ℕ) (x : Fin (T + 1) → E) (m : ℕ) (hm : 1 ≤ m) :
    |timeMaxRewardPrefix R T x m hm| ≤ M := by
  rw [abs_le]
  refine ⟨?_, Finset.sup'_le _ _ fun j _ ↦ ?_⟩
  · have h1 : -M ≤ if hj : 1 < T + 1 then R (T - 1) (x ⟨1, hj⟩) else 0 := by
      split_ifs with hj
      · exact (abs_le.mp (hM _ _)).1
      · linarith
    exact h1.trans (Finset.le_sup'
      (fun j ↦ if hj : j < T + 1 then R (T - j) (x ⟨j, hj⟩) else 0)
      (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩))
  · split_ifs with hj
    · exact (abs_le.mp (hM _ _)).2
    · exact hM0

private lemma abs_timeMaxStepCoeff_le {E : Type*} {R : ℕ → E → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ t y, |R t y| ≤ M) (T : ℕ) (s : Fin (T + 1)) (x : Fin (T + 1) → E) :
    |timeMaxStepCoeff R T s x| ≤ (T : ℝ) * M := by
  have hraw : ∀ u : Fin (T + 1), |timeMaxRawCoeff R T u x| ≤ M := fun u ↦ by
    dsimp only [timeMaxRawCoeff]; split_ifs
    · simpa using hM0
    · exact abs_timeMaxRewardPrefix_le hM0 hM T x u.val _
  dsimp only [timeMaxStepCoeff]
  split_ifs with h0 hlast
  · rw [abs_zero]; positivity
  · have hT_pos : 0 < T := Nat.pos_of_ne_zero fun hT0 ↦ h0 (by rw [hlast, hT0]; rfl)
    cases T with
    | zero => exact absurd hT_pos (Nat.lt_irrefl 0)
    | succ T' =>
        have h0_mem : (0 : Fin (T' + 2)) ∈ Finset.univ.erase (Fin.last (T' + 1)) := by
          refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩
          have : (0 : ℕ) = T' + 1 := congrArg Fin.val h; omega
        let S := (Finset.univ.erase (Fin.last (T' + 1))).erase 0
        have hsum : ∑ u ∈ Finset.univ.erase (Fin.last (T' + 1)), timeMaxRawCoeff R (T' + 1) u x =
            ∑ u ∈ S, timeMaxRawCoeff R (T' + 1) u x := by
          rw [← Finset.add_sum_erase _ _ h0_mem]; simp [timeMaxRawCoeff, S]
        have hcard : S.card = T' := by simp [S, Finset.card_erase_of_mem h0_mem]
        have hsum_abs : |∑ u ∈ S, timeMaxRawCoeff R (T' + 1) u x| ≤ (T' : ℝ) * M := by
          calc |∑ u ∈ S, timeMaxRawCoeff R (T' + 1) u x|
            _ ≤ ∑ u ∈ S, |timeMaxRawCoeff R (T' + 1) u x| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _u ∈ S, M := Finset.sum_le_sum fun u _ ↦ hraw u
            _ = (T' : ℝ) * M := by simp [hcard]
        rw [hsum]
        calc |R 0 (x (Fin.last (T' + 1))) - ∑ u ∈ S, timeMaxRawCoeff R (T' + 1) u x|
          _ ≤ |R 0 (x (Fin.last (T' + 1)))| + |∑ u ∈ S, timeMaxRawCoeff R (T' + 1) u x| :=
              abs_sub _ _
          _ ≤ M + (T' : ℝ) * M := add_le_add (hM _ _) hsum_abs
          _ = ((T' + 1 : ℕ) : ℝ) * M := by push_cast; ring
  · have hTs : s.val < T := lt_of_le_of_ne (Nat.lt_succ_iff.mp s.isLt) (Fin.val_ne_of_ne hlast)
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.zero_lt_of_lt hTs)
    exact (hraw s).trans (by nlinarith)

private lemma timeMaxPotentialStep_pos {E : Type*} (R : ℕ → E → ℝ) (lam : ℝ) (T : ℕ)
    (s : Fin (T + 1)) (x : Fin (T + 1) → E) : 0 < timeMaxPotentialStep R lam T s x := by
  rw [timeMaxPotentialStep_eq_exp_mul]; exact Real.exp_pos _

private lemma timeMaxPotentialStep_bounds {E : Type*} {R : ℕ → E → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ t y, |R t y| ≤ M) (lam : ℝ) (T : ℕ) (s : Fin (T + 1)) (x : Fin (T + 1) → E) :
    Real.exp (-((T : ℝ) * |lam| * M)) ≤ timeMaxPotentialStep R lam T s x ∧
      timeMaxPotentialStep R lam T s x ≤ Real.exp ((T : ℝ) * |lam| * M) := by
  rw [timeMaxPotentialStep_eq_exp_mul]
  have habs : |timeMaxStepCoeff R T s x * lam| ≤ (T : ℝ) * |lam| * M := by
    rw [abs_mul]
    calc |timeMaxStepCoeff R T s x| * |lam| ≤ ((T : ℝ) * M) * |lam| :=
          mul_le_mul_of_nonneg_right (abs_timeMaxStepCoeff_le hM0 hM T s x) (abs_nonneg lam)
      _ = (T : ℝ) * |lam| * M := by ring
  exact ⟨Real.exp_le_exp.mpr (abs_le.mp habs).1, Real.exp_le_exp.mpr (abs_le.mp habs).2⟩

private lemma prod_timeMaxPotentialStep_eq_exp {E : Type*} (R : ℕ → E → ℝ) (lam : ℝ) {T : ℕ}
    (hT : 0 < T) (x : Fin (T + 1) → E) :
    ∏ s : Fin (T + 1), timeMaxPotentialStep R lam T s x =
      Real.exp (lam * R 0 (x (Fin.last T))) := by
  have hlast0 : (Fin.last T : Fin (T + 1)) ≠ 0 := fun h ↦ by
    have : T = 0 := congrArg Fin.val h; omega
  have hsub : ∀ u ∈ Finset.univ.erase (Fin.last T),
      timeMaxPotentialStep R lam T u x = timeMaxPotentialRawStep R lam T u x := fun u hu ↦ by
    by_cases hu0 : u = 0
    · subst hu0; simp [timeMaxPotentialStep, timeMaxPotentialRawStep]
    · simp [timeMaxPotentialStep, hu0, Finset.ne_of_mem_erase hu]
  have hlast : timeMaxPotentialStep R lam T (Fin.last T) x =
      Real.exp (lam * R 0 (x (Fin.last T))) /
        ∏ u ∈ Finset.univ.erase (Fin.last T), timeMaxPotentialStep R lam T u x := by
    simp only [timeMaxPotentialStep, hlast0, ↓reduceIte]
    congr 1; exact (Finset.prod_congr rfl hsub).symm
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (Fin.last T)), hlast]
  have hprod_pos : 0 < ∏ u ∈ Finset.univ.erase (Fin.last T), timeMaxPotentialStep R lam T u x :=
    Finset.prod_pos fun u _ ↦ timeMaxPotentialStep_pos R lam T u x
  exact div_mul_cancel₀ _ hprod_pos.ne'

private lemma differentiable_timeMaxPotentialStep_lam {E : Type*} (R : ℕ → E → ℝ) (T : ℕ)
    (s : Fin (T + 1)) (x : Fin (T + 1) → E) :
    Differentiable ℝ (fun lam ↦ timeMaxPotentialStep R lam T s x) := by
  simp_rw [timeMaxPotentialStep_eq_exp_mul]
  exact Real.differentiable_exp.comp (differentiable_id.const_mul (timeMaxStepCoeff R T s x))

private lemma abs_deriv_timeMaxPotentialStep_lam_le {E : Type*} {R : ℕ → E → ℝ} {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ t y, |R t y| ≤ M) (lam : ℝ) (T : ℕ) (s : Fin (T + 1))
    (x : Fin (T + 1) → E) :
    |deriv (fun μ ↦ timeMaxPotentialStep R μ T s x) lam| ≤
      (T : ℝ) * M * Real.exp ((T : ℝ) * |lam| * M) := by
  simp_rw [timeMaxPotentialStep_eq_exp_mul]
  set coeff := timeMaxStepCoeff R T s x
  have hderiv : deriv (fun μ ↦ Real.exp (coeff * μ)) lam = Real.exp (coeff * lam) * coeff :=
    ((Real.hasDerivAt_exp (coeff * lam)).comp lam
      (by simpa using (hasDerivAt_id lam).const_mul coeff)).deriv
  have hcoeff_abs : |coeff| ≤ (T : ℝ) * M := abs_timeMaxStepCoeff_le hM0 hM T s x
  have hexp_le : Real.exp (coeff * lam) ≤ Real.exp ((T : ℝ) * |lam| * M) := by
    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul]
    calc |coeff| * |lam| ≤ ((T : ℝ) * M) * |lam| :=
          mul_le_mul_of_nonneg_right hcoeff_abs (abs_nonneg lam)
      _ = (T : ℝ) * |lam| * M := by ring
  rw [hderiv, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (coeff * lam) * |coeff| ≤ Real.exp ((T : ℝ) * |lam| * M) * ((T : ℝ) * M) :=
        mul_le_mul hexp_le hcoeff_abs (abs_nonneg _) (Real.exp_pos _).le
    _ = (T : ℝ) * M * Real.exp ((T : ℝ) * |lam| * M) := by ring

/-- Step-wise Difference (Diff) potential along a reverse trajectory `x : Fin (T + 1) → E`: `1` at
`s = 0`, and $\exp(\lambda_{T - (k+1)} r(\vec{x}_{T-(k+1)}, \mathbf{c}) -
\lambda_{T - k} r(\vec{x}_{T-k}, \mathbf{c}))$ at `s = k.succ`. -/
@[expose]
def diffPotentialStep {E c : Type*} (r : E → c → ℝ) (lam : ℝ) (T : ℕ) (s : Fin (T + 1))
    (x : Fin (T + 1) → E) (prompt : c) : ℝ :=
  Fin.cases 1 (fun k : Fin T ↦
    Real.exp (adaptiveTemperature lam T (T - (k.val + 1)) * r (x k.succ) prompt -
      adaptiveTemperature lam T (T - k.val) * r (x k.castSucc) prompt)) s

/-- At index `0`, `diffPotentialStep` equals `1`. -/
@[simp]
theorem diffPotentialStep_zero {E c : Type*} (r : E → c → ℝ) (lam : ℝ) (T : ℕ)
    (x : Fin (T + 1) → E) (prompt : c) : diffPotentialStep r lam T 0 x prompt = 1 := rfl

/-- Evaluation of `diffPotentialStep` at successor index `k.succ`. -/
@[simp]
theorem diffPotentialStep_succ {E c : Type*} (r : E → c → ℝ) (lam : ℝ) (T : ℕ) (k : Fin T)
    (x : Fin (T + 1) → E) (prompt : c) :
    diffPotentialStep r lam T k.succ x prompt =
      Real.exp (adaptiveTemperature lam T (T - (k.val + 1)) * r (x k.succ) prompt -
        adaptiveTemperature lam T (T - k.val) * r (x k.castSucc) prompt) := rfl

/-- Normalized Difference potential with initial particle weight `(N T : ℝ)⁻¹` at `s = 0`. -/
@[expose]
def diffPotentialStepNorm {E c : Type*} (N : ℕ → ℕ) (r : E → c → ℝ) (lam : ℝ) (T : ℕ)
    (s : Fin (T + 1)) (x : Fin (T + 1) → E) (prompt : c) : ℝ :=
  Fin.cases ((N T : ℝ)⁻¹) (fun k : Fin T ↦
    Real.exp (adaptiveTemperature lam T (T - (k.val + 1)) * r (x k.succ) prompt -
      adaptiveTemperature lam T (T - k.val) * r (x k.castSucc) prompt)) s

/-- At index `0`, `diffPotentialStepNorm` equals `(N T : ℝ)⁻¹`. -/
@[simp]
theorem diffPotentialStepNorm_zero {E c : Type*} (N : ℕ → ℕ) (r : E → c → ℝ) (lam : ℝ) (T : ℕ)
    (x : Fin (T + 1) → E) (prompt : c) :
    diffPotentialStepNorm N r lam T 0 x prompt = (N T : ℝ)⁻¹ := rfl

/-- At successor index `k.succ`, `diffPotentialStepNorm` agrees with `diffPotentialStep`. -/
@[simp]
theorem diffPotentialStepNorm_succ {E c : Type*} (N : ℕ → ℕ) (r : E → c → ℝ) (lam : ℝ) (T : ℕ)
    (k : Fin T) (x : Fin (T + 1) → E) (prompt : c) :
    diffPotentialStepNorm N r lam T k.succ x prompt =
      diffPotentialStep r lam T k.succ x prompt := rfl

private lemma diffPotentialStep_eq_time {E c : Type*} (r : E → c → ℝ) (lam : ℝ) (T : ℕ)
    (s : Fin (T + 1)) (x : Fin (T + 1) → E) (prompt : c) :
    diffPotentialStep r lam T s x prompt =
      timeDiffPotentialStep (fun _ y ↦ r y prompt) lam T s x := rfl

/-- Telescoping product identity for the Difference potential: for `0 < T`,
$\prod_{s=0}^T G^{\mathrm{Diff}}_s(\vec{x}, \mathbf{c}) = \exp(\lambda r(\vec{x}_0, \mathbf{c}))$.
-/
theorem prod_diffPotentialStep_eq_exp {E c : Type*} (r : E → c → ℝ) (lam : ℝ) {T : ℕ}
    (hT : 0 < T) (x : Fin (T + 1) → E) (prompt : c) :
    ∏ s : Fin (T + 1), diffPotentialStep r lam T s x prompt =
      Real.exp (lam * r (x (Fin.last T)) prompt) := by
  simp_rw [diffPotentialStep_eq_time]
  exact prod_timeDiffPotentialStep_eq_exp (fun _ y ↦ r y prompt) lam hT x

/-- Telescoping product identity for `diffPotentialStepNorm`. -/
theorem prod_diffPotentialStepNorm_eq_exp {E c : Type*} (N : ℕ → ℕ) (r : E → c → ℝ) (lam : ℝ)
    {T : ℕ} (hT : 0 < T) (x : Fin (T + 1) → E) (prompt : c) :
    ∏ s : Fin (T + 1), diffPotentialStepNorm N r lam T s x prompt =
      (N T : ℝ)⁻¹ * Real.exp (lam * r (x (Fin.last T)) prompt) := by
  have hprod_succ : ∏ k : Fin T, diffPotentialStepNorm N r lam T k.succ x prompt =
      ∏ s : Fin (T + 1), diffPotentialStep r lam T s x prompt := by
    rw [Fin.prod_univ_succ, diffPotentialStep_zero, one_mul]; rfl
  rw [Fin.prod_univ_succ, diffPotentialStepNorm_zero, hprod_succ,
    prod_diffPotentialStep_eq_exp r lam hT x prompt]

private def maxPotentialRawStep {E c : Type*} (r : E → c → ℝ) (lam : ℝ) (T : ℕ)
    (s : Fin (T + 1)) (x : Fin (T + 1) → E) (prompt : c) : ℝ :=
  timeMaxPotentialRawStep (fun _ y ↦ r y prompt) lam T s x

/-- Step-wise Maximum (Max) potential along a reverse trajectory `x : Fin (T + 1) → E`: `1` at
`s = 0`, $\exp(\lambda \max_{1 \le j \le s} r(\vec{x}_{T-j}, \mathbf{c}))$ for `0 < s < T`, and
the terminal renormalization factor at `s = Fin.last T` for `0 < T`. -/
def maxPotentialStep {E c : Type*} (r : E → c → ℝ) (lam : ℝ) (T : ℕ) (s : Fin (T + 1))
    (x : Fin (T + 1) → E) (prompt : c) : ℝ :=
  if s = 0 then 1
  else if s = Fin.last T then
    Real.exp (lam * r (x (Fin.last T)) prompt) /
      ∏ u ∈ Finset.univ.erase (Fin.last T), maxPotentialRawStep r lam T u x prompt
  else maxPotentialRawStep r lam T s x prompt

/-- At index `0`, `maxPotentialStep` equals `1`. -/
@[simp]
theorem maxPotentialStep_zero {E c : Type*} (r : E → c → ℝ) (lam : ℝ) (T : ℕ)
    (x : Fin (T + 1) → E) (prompt : c) : maxPotentialStep r lam T 0 x prompt = 1 := by
  simp [maxPotentialStep]

/-- Interior evaluation of `maxPotentialStep` for `0 < s.val` and `s ≠ Fin.last T`. -/
theorem maxPotentialStep_of_pos_of_ne_last {E c : Type*} (r : E → c → ℝ) (lam : ℝ) (T : ℕ)
    {s : Fin (T + 1)} (hs0 : 0 < s.val) (hslast : s ≠ Fin.last T)
    (x : Fin (T + 1) → E) (prompt : c) :
    maxPotentialStep r lam T s x prompt =
      Real.exp (lam * (Finset.Icc 1 s.val).sup' (Finset.nonempty_Icc.mpr hs0)
        (fun j ↦ if hj : j < T + 1 then r (x ⟨j, hj⟩) prompt else 0)) := by
  have hs0' : s ≠ 0 := Fin.ne_of_val_ne hs0.ne'
  simp [maxPotentialStep, maxPotentialRawStep, timeMaxPotentialRawStep,
    timeMaxRewardPrefix, hs0', hslast]

private lemma maxPotentialStep_eq_time {E c : Type*} (r : E → c → ℝ) (lam : ℝ) (T : ℕ)
    (s : Fin (T + 1)) (x : Fin (T + 1) → E) (prompt : c) :
    maxPotentialStep r lam T s x prompt =
      timeMaxPotentialStep (fun _ y ↦ r y prompt) lam T s x := rfl

/-- Terminal renormalization formula for `maxPotentialStep` at `s = Fin.last T` (`0 < T`). -/
theorem maxPotentialStep_last {E c : Type*} (r : E → c → ℝ) (lam : ℝ) {T : ℕ} (hT : 0 < T)
    (x : Fin (T + 1) → E) (prompt : c) :
    maxPotentialStep r lam T (Fin.last T) x prompt =
      Real.exp (lam * r (x (Fin.last T)) prompt) /
        ∏ u ∈ Finset.univ.erase (Fin.last T), maxPotentialStep r lam T u x prompt := by
  have hlast0 : (Fin.last T : Fin (T + 1)) ≠ 0 := fun h ↦ by
    have : T = 0 := congrArg Fin.val h; omega
  simp only [maxPotentialStep, hlast0, ↓reduceIte]
  congr 1
  refine Finset.prod_congr rfl fun u hu ↦ ?_
  by_cases hu0 : u = 0
  · subst hu0; simp [maxPotentialRawStep, timeMaxPotentialRawStep]
  · simp [hu0, Finset.ne_of_mem_erase hu]

/-- Product identity for the Maximum potential: for `0 < T`,
$\prod_{s=0}^T G^{\mathrm{Max}}_s(\vec{x}, \mathbf{c}) = \exp(\lambda r(\vec{x}_0, \mathbf{c}))$.
-/
theorem prod_maxPotentialStep_eq_exp {E c : Type*} (r : E → c → ℝ) (lam : ℝ) {T : ℕ} (hT : 0 < T)
    (x : Fin (T + 1) → E) (prompt : c) :
    ∏ s : Fin (T + 1), maxPotentialStep r lam T s x prompt =
      Real.exp (lam * r (x (Fin.last T)) prompt) := by
  simp_rw [maxPotentialStep_eq_time]
  exact prod_timeMaxPotentialStep_eq_exp (fun _ y ↦ r y prompt) lam hT x

/-- Strict positivity of every Difference potential factor. -/
theorem diffPotentialStep_pos {E c : Type*} (r : E → c → ℝ) (lam : ℝ) (T : ℕ) (s : Fin (T + 1))
    (x : Fin (T + 1) → E) (prompt : c) : 0 < diffPotentialStep r lam T s x prompt := by
  rw [diffPotentialStep_eq_time]; exact timeDiffPotentialStep_pos _ lam T s x

/-- Strict positivity of every Maximum potential factor. -/
theorem maxPotentialStep_pos {E c : Type*} (r : E → c → ℝ) (lam : ℝ) (T : ℕ) (s : Fin (T + 1))
    (x : Fin (T + 1) → E) (prompt : c) : 0 < maxPotentialStep r lam T s x prompt :=
  timeMaxPotentialStep_pos _ lam T s x

/-- Uniform upper bound on `diffPotentialStep` when the reward is bounded by `M ≥ 0`. -/
theorem diffPotentialStep_le_exp {E c : Type*} {r : E → c → ℝ} {prompt : c} {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ y, |r y prompt| ≤ M) (lam : ℝ) (T : ℕ) (s : Fin (T + 1))
    (x : Fin (T + 1) → E) :
    diffPotentialStep r lam T s x prompt ≤ Real.exp (2 * |lam| * M) :=
  (timeDiffPotentialStep_bounds hM0 (fun _ y ↦ hM y) lam T s x).2

/-- Uniform lower bound on `diffPotentialStep` when the reward is bounded by `M ≥ 0`. -/
theorem diffPotentialStep_ge_exp {E c : Type*} {r : E → c → ℝ} {prompt : c} {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ y, |r y prompt| ≤ M) (lam : ℝ) (T : ℕ) (s : Fin (T + 1))
    (x : Fin (T + 1) → E) :
    Real.exp (-(2 * |lam| * M)) ≤ diffPotentialStep r lam T s x prompt :=
  (timeDiffPotentialStep_bounds hM0 (fun _ y ↦ hM y) lam T s x).1

/-- Uniform upper bound on `maxPotentialStep` across all timesteps when `|r y prompt| ≤ M`. -/
theorem maxPotentialStep_le_exp {E c : Type*} {r : E → c → ℝ} {prompt : c} {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ y, |r y prompt| ≤ M) (lam : ℝ) (T : ℕ) (s : Fin (T + 1))
    (x : Fin (T + 1) → E) :
    maxPotentialStep r lam T s x prompt ≤ Real.exp ((T : ℝ) * |lam| * M) :=
  (timeMaxPotentialStep_bounds hM0 (fun _ y ↦ hM y) lam T s x).2

/-- Uniform lower bound on `maxPotentialStep` across all timesteps when `|r y prompt| ≤ M`. -/
theorem maxPotentialStep_ge_exp {E c : Type*} {r : E → c → ℝ} {prompt : c} {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ y, |r y prompt| ≤ M) (lam : ℝ) (T : ℕ) (s : Fin (T + 1))
    (x : Fin (T + 1) → E) :
    Real.exp (-((T : ℝ) * |lam| * M)) ≤ maxPotentialStep r lam T s x prompt :=
  (timeMaxPotentialStep_bounds hM0 (fun _ y ↦ hM y) lam T s x).1

/-- Smoothness of `diffPotentialStep` with respect to the reward temperature `lam`. -/
theorem differentiable_diffPotentialStep_lam {E c : Type*} (r : E → c → ℝ) (T : ℕ)
    (s : Fin (T + 1)) (x : Fin (T + 1) → E) (prompt : c) :
    Differentiable ℝ (fun lam ↦ diffPotentialStep r lam T s x prompt) := by
  simp_rw [diffPotentialStep_eq_time]; exact differentiable_timeDiffPotentialStep_lam _ T s x

/-- Uniform first-derivative bound on `lam ↦ diffPotentialStep r lam T s x prompt` across all
timesteps `s` and trajectories `x` when `|r y prompt| ≤ M`. -/
theorem abs_deriv_diffPotentialStep_lam_le {E c : Type*} {r : E → c → ℝ} {prompt : c} {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ y, |r y prompt| ≤ M) (lam : ℝ) (T : ℕ) (s : Fin (T + 1))
    (x : Fin (T + 1) → E) :
    |deriv (fun μ ↦ diffPotentialStep r μ T s x prompt) lam| ≤
      2 * M * Real.exp (2 * |lam| * M) :=
  abs_deriv_timeDiffPotentialStep_lam_le hM0 (fun _ y ↦ hM y) lam T s x

/-- Smoothness of `maxPotentialStep` with respect to the reward temperature `lam`. -/
theorem differentiable_maxPotentialStep_lam {E c : Type*} (r : E → c → ℝ) (T : ℕ)
    (s : Fin (T + 1)) (x : Fin (T + 1) → E) (prompt : c) :
    Differentiable ℝ (fun lam ↦ maxPotentialStep r lam T s x prompt) :=
  differentiable_timeMaxPotentialStep_lam _ T s x

/-- Uniform first-derivative bound on `lam ↦ maxPotentialStep r lam T s x prompt` across all
timesteps `s` and trajectories `x` when `|r y prompt| ≤ M`. -/
theorem abs_deriv_maxPotentialStep_lam_le {E c : Type*} {r : E → c → ℝ} {prompt : c} {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ y, |r y prompt| ≤ M) (lam : ℝ) (T : ℕ) (s : Fin (T + 1))
    (x : Fin (T + 1) → E) :
    |deriv (fun μ ↦ maxPotentialStep r μ T s x prompt) lam| ≤
      (T : ℝ) * M * Real.exp ((T : ℝ) * |lam| * M) :=
  abs_deriv_timeMaxPotentialStep_lam_le hM0 (fun _ y ↦ hM y) lam T s x

end PotentialsAndRegularity

section FsmcAlgorithm

/-- Tweedie-predicted reward $r(\vec{x}_{0|t}, \mathbf{c})$ used in Algorithm 1 (`alg:fsmc`). -/
@[expose]
def fsmcTweedieReward {E c : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : E → c → ℝ) (s : E → ℕ → E) (β : ℕ → ℝ) (t : ℕ) (x : E) (prompt : c) : ℝ :=
  r (tweedieEstimate s β t x) prompt

/-- Defining formula for `fsmcTweedieReward`. -/
theorem fsmcTweedieReward_def {E c : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : E → c → ℝ) (s : E → ℕ → E) (β : ℕ → ℝ) (t : ℕ) (x : E) (prompt : c) :
    fsmcTweedieReward r s β t x prompt = r (tweedieEstimate s β t x) prompt := rfl

/-- At `t = 0`, `fsmcTweedieReward` reduces to the exact terminal reward `r x prompt`. -/
@[simp]
theorem fsmcTweedieReward_zero {E c : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : E → c → ℝ) (s : E → ℕ → E) (β : ℕ → ℝ) (x : E) (prompt : c) :
    fsmcTweedieReward r s β 0 x prompt = r x prompt := by simp [fsmcTweedieReward_def]

private noncomputable def fsmcBestIdx {E c : Type*} {N₀ : ℕ} (hN : 0 < N₀) (r : E → c → ℝ)
    (prompt : c) (particles : Fin N₀ → E) : Fin N₀ :=
  Classical.choose
    (Finset.exists_max_image Finset.univ (fun i : Fin N₀ ↦ r (particles i) prompt)
      ⟨⟨0, hN⟩, Finset.mem_univ _⟩)

/-- Terminal argmax particle readout
$\vec{x}_{\mathrm{best}} = \vec{x}_0^{\arg\max_i r(\vec{x}_0^{(i)}, \mathbf{c})}$ of Algorithm 1
(`alg:fsmc`). -/
def fsmcBestParticle {E c : Type*} {N₀ : ℕ} (hN : 0 < N₀) (r : E → c → ℝ) (prompt : c)
    (particles : Fin N₀ → E) : E :=
  particles (fsmcBestIdx hN r prompt particles)

/-- `fsmcBestParticle` belongs to the terminal particle population. -/
theorem fsmcBestParticle_mem_range {E c : Type*} {N₀ : ℕ} (hN : 0 < N₀) (r : E → c → ℝ)
    (prompt : c) (particles : Fin N₀ → E) :
    ∃ i : Fin N₀, fsmcBestParticle hN r prompt particles = particles i :=
  ⟨fsmcBestIdx hN r prompt particles, rfl⟩

/-- Optimality of `fsmcBestParticle` across all `N₀` terminal particles. -/
theorem reward_fsmcBestParticle_ge {E c : Type*} {N₀ : ℕ} (hN : 0 < N₀) (r : E → c → ℝ)
    (prompt : c) (particles : Fin N₀ → E) (i : Fin N₀) :
    r (particles i) prompt ≤ r (fsmcBestParticle hN r prompt particles) prompt :=
  (Classical.choose_spec
    (Finset.exists_max_image Finset.univ (fun j : Fin N₀ ↦ r (particles j) prompt)
      ⟨⟨0, hN⟩, Finset.mem_univ _⟩)).2 i (Finset.mem_univ i)

end FsmcAlgorithm

section TweediePotentialsAndRegularity

variable {E c : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Step-wise Tweedie-evaluated Difference (Diff) potential along a reverse trajectory
`x : Fin (T + 1) → E`, matching Table 1 and Algorithm 1 (`alg:fsmc`). -/
@[expose]
def tweedieDiffPotentialStep (r : E → c → ℝ) (score : E → ℕ → E) (β : ℕ → ℝ) (lam : ℝ)
    (T : ℕ) (s : Fin (T + 1)) (x : Fin (T + 1) → E) (prompt : c) : ℝ :=
  Fin.cases 1 (fun k : Fin T ↦
    Real.exp
      (adaptiveTemperature lam T (T - (k.val + 1)) *
          fsmcTweedieReward r score β (T - (k.val + 1)) (x k.succ) prompt -
        adaptiveTemperature lam T (T - k.val) *
          fsmcTweedieReward r score β (T - k.val) (x k.castSucc) prompt)) s

/-- At index `0`, `tweedieDiffPotentialStep` equals `1`. -/
@[simp]
theorem tweedieDiffPotentialStep_zero (r : E → c → ℝ) (score : E → ℕ → E) (β : ℕ → ℝ)
    (lam : ℝ) (T : ℕ) (x : Fin (T + 1) → E) (prompt : c) :
    tweedieDiffPotentialStep r score β lam T 0 x prompt = 1 := rfl

/-- Evaluation of `tweedieDiffPotentialStep` at successor index `k.succ`. -/
@[simp]
theorem tweedieDiffPotentialStep_succ (r : E → c → ℝ) (score : E → ℕ → E) (β : ℕ → ℝ)
    (lam : ℝ) (T : ℕ) (k : Fin T) (x : Fin (T + 1) → E) (prompt : c) :
    tweedieDiffPotentialStep r score β lam T k.succ x prompt =
      Real.exp
        (adaptiveTemperature lam T (T - (k.val + 1)) *
            fsmcTweedieReward r score β (T - (k.val + 1)) (x k.succ) prompt -
          adaptiveTemperature lam T (T - k.val) *
            fsmcTweedieReward r score β (T - k.val) (x k.castSucc) prompt) := rfl

/-- Normalized Tweedie-evaluated Difference potential with weight `(N T : ℝ)⁻¹` at `s = 0`. -/
@[expose]
def tweedieDiffPotentialStepNorm (N : ℕ → ℕ) (r : E → c → ℝ) (score : E → ℕ → E) (β : ℕ → ℝ)
    (lam : ℝ) (T : ℕ) (s : Fin (T + 1)) (x : Fin (T + 1) → E) (prompt : c) : ℝ :=
  Fin.cases ((N T : ℝ)⁻¹) (fun k : Fin T ↦
    Real.exp
      (adaptiveTemperature lam T (T - (k.val + 1)) *
          fsmcTweedieReward r score β (T - (k.val + 1)) (x k.succ) prompt -
        adaptiveTemperature lam T (T - k.val) *
          fsmcTweedieReward r score β (T - k.val) (x k.castSucc) prompt)) s

/-- At index `0`, `tweedieDiffPotentialStepNorm` equals `(N T : ℝ)⁻¹`. -/
@[simp]
theorem tweedieDiffPotentialStepNorm_zero (N : ℕ → ℕ) (r : E → c → ℝ) (score : E → ℕ → E)
    (β : ℕ → ℝ) (lam : ℝ) (T : ℕ) (x : Fin (T + 1) → E) (prompt : c) :
    tweedieDiffPotentialStepNorm N r score β lam T 0 x prompt = (N T : ℝ)⁻¹ := rfl

/-- At successor index `k.succ`, `tweedieDiffPotentialStepNorm` agrees with
`tweedieDiffPotentialStep`. -/
@[simp]
theorem tweedieDiffPotentialStepNorm_succ (N : ℕ → ℕ) (r : E → c → ℝ) (score : E → ℕ → E)
    (β : ℕ → ℝ) (lam : ℝ) (T : ℕ) (k : Fin T) (x : Fin (T + 1) → E) (prompt : c) :
    tweedieDiffPotentialStepNorm N r score β lam T k.succ x prompt =
      tweedieDiffPotentialStep r score β lam T k.succ x prompt := rfl

private lemma tweedieDiffPotentialStep_eq_time (r : E → c → ℝ) (score : E → ℕ → E) (β : ℕ → ℝ)
    (lam : ℝ) (T : ℕ) (s : Fin (T + 1)) (x : Fin (T + 1) → E) (prompt : c) :
    tweedieDiffPotentialStep r score β lam T s x prompt =
      timeDiffPotentialStep (fun t y ↦ fsmcTweedieReward r score β t y prompt) lam T s x := rfl

/-- Telescoping product identity for `tweedieDiffPotentialStep`: for `0 < T`,
$\prod_{s=0}^T G^{\mathrm{Diff}}_s(\vec{x}, \mathbf{c}) = \exp(\lambda r(\vec{x}_0, \mathbf{c}))$.
-/
theorem prod_tweedieDiffPotentialStep_eq_exp (r : E → c → ℝ) (score : E → ℕ → E) (β : ℕ → ℝ)
    (lam : ℝ) {T : ℕ} (hT : 0 < T) (x : Fin (T + 1) → E) (prompt : c) :
    ∏ s : Fin (T + 1), tweedieDiffPotentialStep r score β lam T s x prompt =
      Real.exp (lam * r (x (Fin.last T)) prompt) := by
  simp_rw [tweedieDiffPotentialStep_eq_time]
  simpa [fsmcTweedieReward_zero] using
    prod_timeDiffPotentialStep_eq_exp (fun t y ↦ fsmcTweedieReward r score β t y prompt) lam hT x

/-- Telescoping product identity for `tweedieDiffPotentialStepNorm`. -/
theorem prod_tweedieDiffPotentialStepNorm_eq_exp (N : ℕ → ℕ) (r : E → c → ℝ) (score : E → ℕ → E)
    (β : ℕ → ℝ) (lam : ℝ) {T : ℕ} (hT : 0 < T) (x : Fin (T + 1) → E) (prompt : c) :
    ∏ s : Fin (T + 1), tweedieDiffPotentialStepNorm N r score β lam T s x prompt =
      (N T : ℝ)⁻¹ * Real.exp (lam * r (x (Fin.last T)) prompt) := by
  have hprod_succ : ∏ k : Fin T, tweedieDiffPotentialStepNorm N r score β lam T k.succ x prompt =
      ∏ s : Fin (T + 1), tweedieDiffPotentialStep r score β lam T s x prompt := by
    rw [Fin.prod_univ_succ, tweedieDiffPotentialStep_zero, one_mul]; rfl
  rw [Fin.prod_univ_succ, tweedieDiffPotentialStepNorm_zero, hprod_succ,
    prod_tweedieDiffPotentialStep_eq_exp r score β lam hT x prompt]

private def tweedieMaxPotentialRawStep (r : E → c → ℝ) (score : E → ℕ → E) (β : ℕ → ℝ)
    (lam : ℝ) (T : ℕ) (s : Fin (T + 1)) (x : Fin (T + 1) → E) (prompt : c) : ℝ :=
  timeMaxPotentialRawStep (fun t y ↦ fsmcTweedieReward r score β t y prompt) lam T s x

/-- Step-wise Tweedie-evaluated Maximum (Max) potential along a reverse trajectory
`x : Fin (T + 1) → E`, matching Table 1 and Algorithm 1 (`alg:fsmc`). -/
def tweedieMaxPotentialStep (r : E → c → ℝ) (score : E → ℕ → E) (β : ℕ → ℝ) (lam : ℝ) (T : ℕ)
    (s : Fin (T + 1)) (x : Fin (T + 1) → E) (prompt : c) : ℝ :=
  if s = 0 then 1
  else if s = Fin.last T then
    Real.exp (lam * r (x (Fin.last T)) prompt) /
      ∏ u ∈ Finset.univ.erase (Fin.last T), tweedieMaxPotentialRawStep r score β lam T u x prompt
  else tweedieMaxPotentialRawStep r score β lam T s x prompt

/-- At index `0`, `tweedieMaxPotentialStep` equals `1`. -/
@[simp]
theorem tweedieMaxPotentialStep_zero (r : E → c → ℝ) (score : E → ℕ → E) (β : ℕ → ℝ)
    (lam : ℝ) (T : ℕ) (x : Fin (T + 1) → E) (prompt : c) :
    tweedieMaxPotentialStep r score β lam T 0 x prompt = 1 := by
  simp [tweedieMaxPotentialStep]

/-- Interior evaluation of `tweedieMaxPotentialStep` for `0 < s.val` and `s ≠ Fin.last T`. -/
theorem tweedieMaxPotentialStep_of_pos_of_ne_last (r : E → c → ℝ) (score : E → ℕ → E) (β : ℕ → ℝ)
    (lam : ℝ) (T : ℕ) {s : Fin (T + 1)} (hs0 : 0 < s.val) (hslast : s ≠ Fin.last T)
    (x : Fin (T + 1) → E) (prompt : c) :
    tweedieMaxPotentialStep r score β lam T s x prompt =
      Real.exp (lam * (Finset.Icc 1 s.val).sup' (Finset.nonempty_Icc.mpr hs0)
        (fun j ↦ if hj : j < T + 1 then
          fsmcTweedieReward r score β (T - j) (x ⟨j, hj⟩) prompt else 0)) := by
  have hs0' : s ≠ 0 := Fin.ne_of_val_ne hs0.ne'
  simp [tweedieMaxPotentialStep, tweedieMaxPotentialRawStep, timeMaxPotentialRawStep,
    timeMaxRewardPrefix, hs0', hslast]

private lemma tweedieMaxPotentialStep_eq_time (r : E → c → ℝ) (score : E → ℕ → E) (β : ℕ → ℝ)
    (lam : ℝ) (T : ℕ) (s : Fin (T + 1)) (x : Fin (T + 1) → E) (prompt : c) :
    tweedieMaxPotentialStep r score β lam T s x prompt =
      timeMaxPotentialStep (fun t y ↦ fsmcTweedieReward r score β t y prompt) lam T s x := by
  simp [tweedieMaxPotentialStep, timeMaxPotentialStep, tweedieMaxPotentialRawStep,
    fsmcTweedieReward_zero]

/-- Terminal renormalization formula for `tweedieMaxPotentialStep` at `s = Fin.last T`. -/
theorem tweedieMaxPotentialStep_last (r : E → c → ℝ) (score : E → ℕ → E) (β : ℕ → ℝ)
    (lam : ℝ) {T : ℕ} (hT : 0 < T) (x : Fin (T + 1) → E) (prompt : c) :
    tweedieMaxPotentialStep r score β lam T (Fin.last T) x prompt =
      Real.exp (lam * r (x (Fin.last T)) prompt) /
        ∏ u ∈ Finset.univ.erase (Fin.last T),
          tweedieMaxPotentialStep r score β lam T u x prompt := by
  have hlast0 : (Fin.last T : Fin (T + 1)) ≠ 0 := fun h ↦ by
    have : T = 0 := congrArg Fin.val h; omega
  simp only [tweedieMaxPotentialStep, hlast0, ↓reduceIte]
  congr 1
  refine Finset.prod_congr rfl fun u hu ↦ ?_
  by_cases hu0 : u = 0
  · subst hu0; simp [tweedieMaxPotentialRawStep, timeMaxPotentialRawStep]
  · simp [hu0, Finset.ne_of_mem_erase hu]

/-- Product identity for `tweedieMaxPotentialStep`: for `0 < T`,
$\prod_{s=0}^T G^{\mathrm{Max}}_s(\vec{x}, \mathbf{c}) = \exp(\lambda r(\vec{x}_0, \mathbf{c}))$.
-/
theorem prod_tweedieMaxPotentialStep_eq_exp (r : E → c → ℝ) (score : E → ℕ → E) (β : ℕ → ℝ)
    (lam : ℝ) {T : ℕ} (hT : 0 < T) (x : Fin (T + 1) → E) (prompt : c) :
    ∏ s : Fin (T + 1), tweedieMaxPotentialStep r score β lam T s x prompt =
      Real.exp (lam * r (x (Fin.last T)) prompt) := by
  simp_rw [tweedieMaxPotentialStep_eq_time]
  simpa [fsmcTweedieReward_zero] using
    prod_timeMaxPotentialStep_eq_exp (fun t y ↦ fsmcTweedieReward r score β t y prompt) lam hT x

/-- Strict positivity of every `tweedieDiffPotentialStep` factor. -/
theorem tweedieDiffPotentialStep_pos (r : E → c → ℝ) (score : E → ℕ → E) (β : ℕ → ℝ) (lam : ℝ)
    (T : ℕ) (s : Fin (T + 1)) (x : Fin (T + 1) → E) (prompt : c) :
    0 < tweedieDiffPotentialStep r score β lam T s x prompt := by
  rw [tweedieDiffPotentialStep_eq_time]; exact timeDiffPotentialStep_pos _ lam T s x

/-- Strict positivity of every `tweedieMaxPotentialStep` factor. -/
theorem tweedieMaxPotentialStep_pos (r : E → c → ℝ) (score : E → ℕ → E) (β : ℕ → ℝ) (lam : ℝ)
    (T : ℕ) (s : Fin (T + 1)) (x : Fin (T + 1) → E) (prompt : c) :
    0 < tweedieMaxPotentialStep r score β lam T s x prompt := by
  rw [tweedieMaxPotentialStep_eq_time]; exact timeMaxPotentialStep_pos _ lam T s x

/-- Uniform upper bound on `tweedieDiffPotentialStep` when `|r y prompt| ≤ M`. -/
theorem tweedieDiffPotentialStep_le_exp {r : E → c → ℝ} (score : E → ℕ → E) (β : ℕ → ℝ)
    {prompt : c} {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ y, |r y prompt| ≤ M) (lam : ℝ) (T : ℕ)
    (s : Fin (T + 1)) (x : Fin (T + 1) → E) :
    tweedieDiffPotentialStep r score β lam T s x prompt ≤ Real.exp (2 * |lam| * M) :=
  (timeDiffPotentialStep_bounds hM0 (fun t y ↦ hM (tweedieEstimate score β t y)) lam T s x).2

/-- Uniform lower bound on `tweedieDiffPotentialStep` when `|r y prompt| ≤ M`. -/
theorem tweedieDiffPotentialStep_ge_exp {r : E → c → ℝ} (score : E → ℕ → E) (β : ℕ → ℝ)
    {prompt : c} {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ y, |r y prompt| ≤ M) (lam : ℝ) (T : ℕ)
    (s : Fin (T + 1)) (x : Fin (T + 1) → E) :
    Real.exp (-(2 * |lam| * M)) ≤ tweedieDiffPotentialStep r score β lam T s x prompt :=
  (timeDiffPotentialStep_bounds hM0 (fun t y ↦ hM (tweedieEstimate score β t y)) lam T s x).1

/-- Uniform upper bound on `tweedieMaxPotentialStep` when `|r y prompt| ≤ M`. -/
theorem tweedieMaxPotentialStep_le_exp {r : E → c → ℝ} (score : E → ℕ → E) (β : ℕ → ℝ)
    {prompt : c} {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ y, |r y prompt| ≤ M) (lam : ℝ) (T : ℕ)
    (s : Fin (T + 1)) (x : Fin (T + 1) → E) :
    tweedieMaxPotentialStep r score β lam T s x prompt ≤ Real.exp ((T : ℝ) * |lam| * M) := by
  rw [tweedieMaxPotentialStep_eq_time]
  exact (timeMaxPotentialStep_bounds hM0 (fun t y ↦ hM (tweedieEstimate score β t y)) lam T s x).2

/-- Uniform lower bound on `tweedieMaxPotentialStep` when `|r y prompt| ≤ M`. -/
theorem tweedieMaxPotentialStep_ge_exp {r : E → c → ℝ} (score : E → ℕ → E) (β : ℕ → ℝ)
    {prompt : c} {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ y, |r y prompt| ≤ M) (lam : ℝ) (T : ℕ)
    (s : Fin (T + 1)) (x : Fin (T + 1) → E) :
    Real.exp (-((T : ℝ) * |lam| * M)) ≤ tweedieMaxPotentialStep r score β lam T s x prompt := by
  rw [tweedieMaxPotentialStep_eq_time]
  exact (timeMaxPotentialStep_bounds hM0 (fun t y ↦ hM (tweedieEstimate score β t y)) lam T s x).1

/-- Smoothness of `tweedieDiffPotentialStep` with respect to the reward temperature `lam`. -/
theorem differentiable_tweedieDiffPotentialStep_lam (r : E → c → ℝ) (score : E → ℕ → E)
    (β : ℕ → ℝ) (T : ℕ) (s : Fin (T + 1)) (x : Fin (T + 1) → E) (prompt : c) :
    Differentiable ℝ (fun lam ↦ tweedieDiffPotentialStep r score β lam T s x prompt) := by
  simp_rw [tweedieDiffPotentialStep_eq_time]
  exact differentiable_timeDiffPotentialStep_lam _ T s x

/-- Uniform first-derivative bound on `lam ↦ tweedieDiffPotentialStep r score β lam T s x prompt`
when `|r y prompt| ≤ M`. -/
theorem abs_deriv_tweedieDiffPotentialStep_lam_le {r : E → c → ℝ} (score : E → ℕ → E) (β : ℕ → ℝ)
    {prompt : c} {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ y, |r y prompt| ≤ M) (lam : ℝ) (T : ℕ)
    (s : Fin (T + 1)) (x : Fin (T + 1) → E) :
    |deriv (fun μ ↦ tweedieDiffPotentialStep r score β μ T s x prompt) lam| ≤
      2 * M * Real.exp (2 * |lam| * M) :=
  abs_deriv_timeDiffPotentialStep_lam_le hM0 (fun t y ↦ hM (tweedieEstimate score β t y)) lam T s x

/-- Smoothness of `tweedieMaxPotentialStep` with respect to the reward temperature `lam`. -/
theorem differentiable_tweedieMaxPotentialStep_lam (r : E → c → ℝ) (score : E → ℕ → E)
    (β : ℕ → ℝ) (T : ℕ) (s : Fin (T + 1)) (x : Fin (T + 1) → E) (prompt : c) :
    Differentiable ℝ (fun lam ↦ tweedieMaxPotentialStep r score β lam T s x prompt) := by
  simp_rw [tweedieMaxPotentialStep_eq_time]
  exact differentiable_timeMaxPotentialStep_lam _ T s x

/-- Uniform first-derivative bound on `lam ↦ tweedieMaxPotentialStep r score β lam T s x prompt`
when `|r y prompt| ≤ M`. -/
theorem abs_deriv_tweedieMaxPotentialStep_lam_le {r : E → c → ℝ} (score : E → ℕ → E) (β : ℕ → ℝ)
    {prompt : c} {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ y, |r y prompt| ≤ M) (lam : ℝ) (T : ℕ)
    (s : Fin (T + 1)) (x : Fin (T + 1) → E) :
    |deriv (fun μ ↦ tweedieMaxPotentialStep r score β μ T s x prompt) lam| ≤
      (T : ℝ) * M * Real.exp ((T : ℝ) * |lam| * M) := by
  simp_rw [tweedieMaxPotentialStep_eq_time]
  exact abs_deriv_timeMaxPotentialStep_lam_le hM0
    (fun t y ↦ hM (tweedieEstimate score β t y)) lam T s x

end TweediePotentialsAndRegularity

end Papers.arxiv_2508_12361
