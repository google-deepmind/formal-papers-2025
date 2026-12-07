module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Avena, Federico Capannoli, Diego
   Garlaschelli, Rajat Subhra Hazra, "Voter model on heterogeneous directed networks",
   arXiv:2506.12169v3, https://arxiv.org/abs/2506.12169v3. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12169.CompleteStarBenchmarks
public import Papers.arxiv_2506_12169.ConfigurationModels
public import Papers.arxiv_2506_12169.DisconnectedConsensus
public import Papers.arxiv_2506_12169.WrightFisherParameter

import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Random-Graph Ensemble Laws, Consensus/Diffusion Conjectures, and Universal Lower Bounds

This module formalizes the random-multigraph ensemble probability measures (`cmGraphMeasure`,
`dcmGraphMeasure`, `alphaCmMeasure`, `alphaDcmMeasure`), the explicit `Prop` statements of the
consensus-time, meeting-time, and effective diffusion conjectures from Sections II.B, III, IV, and
VI of Avena, Capannoli, Garlaschelli, and Hazra, *Voter model on heterogeneous directed networks*
(`arXiv:2506.12169v3`), a universal harmonic coupon-collector lower bound on consensus time across
all strongly connected networks, and unconditional implication and complete-graph benchmark theorems
under standard Lean axioms.

## Main declarations

* `harmonicSum`, `minorityCount`, `minorityHarmonicPotential`,
  `expectedConsensusTimeFrom_ge_of_subpoisson`,
  `expectedConsensusTimeFrom_ge_minorityHarmonicPotential`,
  `tendsto_expectedConsensusTime_atTop_of_isStronglyConnected`,
  `not_isBigO_one_expectedConsensusTime_of_isStronglyConnected`: universal harmonic lower bound
  $\mathbf{E}_\eta[\tau_{\mathrm{cons}}(G)] \ge \frac{1}{2} H_{\min(k_0(\eta), k_1(\eta))}$ and
  divergence $\mathbf{E}_u[\tau^u_{\mathrm{cons}}(G_n)] \to +\infty$ ($u \in (0, 1)$) along every
  strongly connected network sequence.
* `cmPMF`, `cmGraphMeasure`, `dcmGraphMeasure`, `paretoNatSeqPMF`, `paretoEvenPMF`,
  `alphaCmMeasure`, `uniformPermPMF`, `alphaDcmMeasure`: exact probability measures on
  `DirectedMultigraph (Fin n)` for CM, DCM, $\alpha$-CM, and permutation-coupled $\alpha$-DCM.
* `CmLogMixingConjecture`, `AlphaCmAnnealedConsensusConjecture`,
  `AlphaCmQuenchedConsensusConjecture`, `DcmConsensusConjecture`, `DcmRelativeConsensusConjecture`,
  `AlphaDcmConsensusConjecture`, `AlphaDcmRelativeConsensusConjecture`, `LccConsensusConjecture`,
  `LsccConsensusConjecture`, `LsccRelativeConsensusConjecture`, `DcmMeetingTimeConjecture`,
  `DcmEffectiveDiffusionConjecture`: explicit `Prop` formulations of the paper's ensemble
  conjectures stated on canonical carriers.
* `DcmConsensusConjecture.to_relative`, `not_dcmConsensusConjecture_of_isBigO_one`,
  `not_dcmRelativeConsensusConjecture_of_isBigO_one`,
  `lsccConsensusConjecture_iff_dcmConsensusConjecture_of_whp_stronglyConnected`,
  `tendsto_meeting_div_theta_of_consensus`,
  `DcmRelativeConsensusConjecture.to_meetingTimeConjecture`,
  `tendsto_completeDigraph_consensus_div_dcmTheta`,
  `tendsto_completeDigraph_meeting_and_diffusion`,
  `tendsto_unscaled_meeting_diag_chi_completeDigraph_half`,
  `not_tendsto_unscaled_meeting_diag_chi_completeDigraph_one`: unconditional logical implications,
  bounded-scale coupon-collector obstructions, complete-graph $K_{n+3}$ benchmark verifications, and
  factor-of-2 witness for `\eqref{eq:chi}`.

## Source correspondence

* Section II.B.1 (`main.tex` line 826): `CmLogMixingConjecture`.
* Section III (`main.tex` lines 898--1274): `alphaCmMeasure`, `alphaDcmMeasure`,
  `AlphaCmAnnealedConsensusConjecture`, `AlphaCmQuenchedConsensusConjecture`,
  `DcmConsensusConjecture`, `DcmRelativeConsensusConjecture`, `AlphaDcmConsensusConjecture`,
  `AlphaDcmRelativeConsensusConjecture`, `LccConsensusConjecture`, `LsccConsensusConjecture`,
  `LsccRelativeConsensusConjecture`.
* Section IV (`\label{MeetingConjecture}`, lines 1359--1363) & Section VI (`\label{eq:chi}`,
  lines 1546--1566): `DcmMeetingTimeConjecture`,
  `tendsto_meeting_div_theta_of_consensus`, `DcmEffectiveDiffusionConjecture`,
  `tendsto_completeDigraph_meeting_and_diffusion`.

## Formalization Notes

* Section VI (`\label{eq:chi}`, line 1547, and line 1553): under unit-rate continuous-time random
  walks, two independent walkers move at combined rate $2$, so on $K_n$ one has
  $m_\pi(K_n) = \frac{(n - 1)^2}{2n} \sim n / 2$ (rather than $m_\pi \sim n$ in line 1553) and on
  any $d$-regular network $2\,m_\pi\,\pi_\Delta \sim \vartheta = 1 / \chi$, whereas the unscaled
  product $m_\pi(K_n)\,\pi_\Delta(K_n)\,\chi(K_n)$ converges to $1 / 2 \ne 1$
  (`tendsto_unscaled_meeting_diag_chi_completeDigraph_half`,
  `not_tendsto_unscaled_meeting_diag_chi_completeDigraph_one`). `DcmEffectiveDiffusionConjecture`
  therefore includes the factor $2$ ($2\,m_\pi\,\pi_\Delta\,\chi \to 1$).
* Section I (line 690) and Section III (Table I, line 916): under the unit-rate pull voter
  generator `\eqref{eq:generator VM}`, each vertex updates at rate at most $1$, so full
  monochromatic absorption on all $n$ vertices satisfies
  $\mathbf{E}_\eta[\tau_{\mathrm{cons}}(G)] \ge \frac{1}{2} H_{\min(k_0(\eta), k_1(\eta))}$ and
  $\mathbf{E}_u[\tau^u_{\mathrm{cons}}(G_n)] \to +\infty$ ($u \in (0, 1)$) on every strongly
  connected network sequence (`tendsto_expectedConsensusTime_atTop_of_isStronglyConnected`,
  `not_isBigO_one_expectedConsensusTime_of_isStronglyConnected`); the $O(1)$ Sood--Redner scale for
  $0 < \alpha < 1$ captures hub/weighted-density fixation prior to the $\Omega(\log n)$ leaf
  coupon-collector phase, while for $\alpha \ge 1$ the predicted $(\log n)^a n^b \ge (\log n)^2$
  scales dominate $\log n$.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped Asymptotics BigOperators ENNReal Topology unitInterval

namespace Papers.arxiv_2506_12169

/-! ### 1. Universal Harmonic Coupon-Collector Lower Bound on Consensus Time -/

section UniversalLowerBound

/-- Partial harmonic sum $H_m = \sum_{i=1}^m \frac{1}{i}$ (`0` at `m = 0`). -/
def harmonicSum (m : ℕ) : ℝ := ∑ i ∈ Finset.Icc 1 m, (1 / (i : ℝ))

theorem harmonicSum_def (m : ℕ) : harmonicSum m = ∑ i ∈ Finset.Icc 1 m, (1 / (i : ℝ)) := rfl

@[simp] theorem harmonicSum_zero : harmonicSum 0 = 0 := by simp [harmonicSum]

theorem harmonicSum_succ (m : ℕ) :
    harmonicSum (m + 1) = harmonicSum m + 1 / ((m + 1 : ℕ) : ℝ) := by
  rw [harmonicSum_def, harmonicSum_def, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]

theorem harmonicSum_nonneg (m : ℕ) : 0 ≤ harmonicSum m :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

theorem harmonicSum_mono {a b : ℕ} (hab : a ≤ b) : harmonicSum a ≤ harmonicSum b := by
  rw [harmonicSum_def, harmonicSum_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hab)
    fun _ _ _ ↦ by positivity

/-- Logarithmic lower bound $\log(m + 1) \le H_m$ for every $m \in \mathbb{N}$. -/
theorem log_succ_le_harmonicSum (m : ℕ) : Real.log ((m : ℝ) + 1) ≤ harmonicSum m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [harmonicSum_succ, Nat.cast_succ]
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2_pos : (0 : ℝ) < (k : ℝ) + 1 + 1 := by positivity
    have hlog_step : Real.log ((k : ℝ) + 1 + 1) - Real.log ((k : ℝ) + 1) ≤
        1 / ((k : ℝ) + 1) := by
      have hsub := Real.log_le_sub_one_of_pos (div_pos hk2_pos hk_pos)
      rw [Real.log_div hk2_pos.ne' hk_pos.ne'] at hsub
      have hrhs : ((k : ℝ) + 1 + 1) / ((k : ℝ) + 1) - 1 = 1 / ((k : ℝ) + 1) := by
        field_simp [hk_pos.ne']; ring
      linarith
    linarith

/-- Minority-opinion vertex count $\min(|\{x : \eta(x) = 1\}|,\,|\{x : \eta(x) = 0\}|)$. -/
def minorityCount {V : Type*} [Fintype V] (η : V → Bool) : ℕ :=
  min #(Finset.univ.filter fun x : V ↦ η x = true) #(Finset.univ.filter fun x : V ↦ η x = false)

theorem minorityCount_def {V : Type*} [Fintype V] (η : V → Bool) :
    minorityCount η = min #(Finset.univ.filter fun x : V ↦ η x = true)
      #(Finset.univ.filter fun x : V ↦ η x = false) := rfl

@[simp] theorem minorityCount_allZero {V : Type*} [Fintype V] :
    minorityCount (allZero : V → Bool) = 0 := by simp [minorityCount]

@[simp] theorem minorityCount_allOne {V : Type*} [Fintype V] :
    minorityCount (allOne : V → Bool) = 0 := by simp [minorityCount]

theorem minorityCount_pos_of_not_isMonochromatic {V : Type*} [Fintype V] {η : V → Bool}
    (h : ¬ IsMonochromatic η) : 0 < minorityCount η := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := exists_false_and_true_of_not_isMonochromatic h
  rw [minorityCount_def, lt_min_iff, Finset.card_pos, Finset.card_pos]
  exact ⟨⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩,
    ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩⟩

/-- Universal harmonic coupon-collector potential $\frac{1}{2} H_{\mathrm{minorityCount}(\eta)}$. -/
def minorityHarmonicPotential {V : Type*} [Fintype V] (η : V → Bool) : ℝ :=
  (1 / 2 : ℝ) * harmonicSum (minorityCount η)

theorem minorityHarmonicPotential_def {V : Type*} [Fintype V] (η : V → Bool) :
    minorityHarmonicPotential η = (1 / 2 : ℝ) * harmonicSum (minorityCount η) := rfl

@[simp] theorem minorityHarmonicPotential_allZero {V : Type*} [Fintype V] :
    minorityHarmonicPotential (allZero : V → Bool) = 0 := by simp [minorityHarmonicPotential]

@[simp] theorem minorityHarmonicPotential_allOne {V : Type*} [Fintype V] :
    minorityHarmonicPotential (allOne : V → Bool) = 0 := by simp [minorityHarmonicPotential]

theorem minorityHarmonicPotential_nonneg {V : Type*} [Fintype V] (η : V → Bool) :
    0 ≤ minorityHarmonicPotential η := mul_nonneg (by norm_num) (harmonicSum_nonneg _)

/-- **Poisson subsolution comparison for `expectedConsensusTimeFrom`**: if `h ≥ 0` vanishes on
`allZero` and `allOne` and satisfies `-voterGenerator G h ξ ≤ 1` off monochromatic states, then
`h η ≤ expectedConsensusTimeFrom G η`. -/
theorem expectedConsensusTimeFrom_ge_of_subpoisson {V : Type*} [Fintype V] [DecidableEq V]
    {G : DirectedMultigraph V} (hconn : G.IsStronglyConnected) (hpos : G.HasPosOutDeg)
    {h : (V → Bool) → ℝ} (hnn : ∀ ξ : V → Bool, 0 ≤ h ξ) (h0 : h allZero = 0)
    (h1 : h allOne = 0) (hsub : ∀ ξ : V → Bool, ¬ IsMonochromatic ξ → -voterGenerator G h ξ ≤ 1)
    (η : V → Bool) :
    h η ≤ expectedConsensusTimeFrom G η := by
  let r : (V → Bool) → ℝ := -ProbabilityTheory.jumpGenerator (voterRate G) h
  have hr_le : ∀ ξ : V → Bool, r ξ ≤ nonConsensusInd ξ := fun ξ ↦ by
    dsimp only [r]; rw [Pi.neg_apply, ← congrFun (voterGenerator_def G h) ξ]
    by_cases hm : IsMonochromatic ξ
    · rcases hm with rfl | rfl <;> simp
    · rw [nonConsensusInd_of_not_isMonochromatic hm]; exact hsub ξ hm
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty h
  have hM_nn : 0 ≤ M := (hnn (Classical.arbitrary _)).trans
    (Finset.le_sup' h (Finset.mem_univ _))
  have hh_le : ∀ ξ : V → Bool, h ξ ≤ M * nonConsensusInd ξ := fun ξ ↦ by
    by_cases hm : IsMonochromatic ξ
    · rcases hm with rfl | rfl <;> simp [h0, h1]
    · rw [nonConsensusInd_of_not_isMonochromatic hm, mul_one]
      exact Finset.le_sup' h (Finset.mem_univ ξ)
  let g : ℝ → ℝ := fun t ↦ ProbabilityTheory.jumpSemigroup (voterRate G) t h η
  have hg_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ g t := fun t ht ↦
    ProbabilityTheory.jumpSemigroup_nonneg (hasNonnegOffDiag_voterRate G) ht hnn η
  have hg_le : ∀ t : ℝ, 0 ≤ t → g t ≤ M * consensusSurvivalFrom G η t := fun t ht ↦ by
    calc g t ≤ ProbabilityTheory.jumpSemigroup (voterRate G) t (fun ξ ↦ M * nonConsensusInd ξ) η :=
          ProbabilityTheory.jumpSemigroup_mono (hasNonnegOffDiag_voterRate G) ht hh_le η
      _ = M * consensusSurvivalFrom G η t := congrFun (ContinuousLinearMap.map_smul
          (ProbabilityTheory.jumpSemigroup (voterRate G) t) M nonConsensusInd) η
  obtain ⟨C, _, c, hc, hbound⟩ := exists_consensusSurvivalFrom_le_exp hconn hpos
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-c * t)) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (Filter.Tendsto.atTop_mul_const hc tendsto_id))).congr fun t ↦ by dsimp; ring_nf
  have hg_tend : Tendsto g atTop (𝓝 0) := squeeze_zero'
    ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hg_nn t ht)
    ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hg_le t ht).trans
      (mul_le_mul_of_nonneg_left (hbound t ht η) hM_nn))
    (by simpa using (hexp0.const_mul C).const_mul M)
  have hstep_le : ∀ T : ℝ, 0 ≤ T → h η - g T ≤ expectedConsensusTimeFrom G η := fun T hT ↦ by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt g (-(ProbabilityTheory.jumpSemigroup (voterRate G) t r η)) t := fun t _ ↦ by
      simpa [g, r] using ProbabilityTheory.hasDerivAt_jumpSemigroup_backward (voterRate G) h η t
    have hcont : Continuous (fun t : ℝ ↦ -(ProbabilityTheory.jumpSemigroup (voterRate G) t r η)) :=
      (ProbabilityTheory.continuous_jumpSemigroup_eval (voterRate G) r η).neg
    have hftc :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)
    have hg0 : g 0 = h η := by simp [g]
    rw [hg0, intervalIntegral.integral_neg] at hftc
    have hdiff : h η - g T = ∫ t in (0 : ℝ)..T,
        ProbabilityTheory.jumpSemigroup (voterRate G) t r η := by linarith
    rw [hdiff, intervalIntegral.integral_of_le hT]
    have hmono1 : ∫ t in Set.Ioc (0 : ℝ) T, ProbabilityTheory.jumpSemigroup (voterRate G) t r η ≤
        ∫ t in Set.Ioc (0 : ℝ) T, consensusSurvivalFrom G η t := by
      refine setIntegral_mono_on
        (ProbabilityTheory.continuous_jumpSemigroup_eval (voterRate G) r η).integrableOn_Ioc
        ((integrableOn_consensusSurvivalFrom hconn hpos η).mono_set Set.Ioc_subset_Ioi_self)
        measurableSet_Ioc fun t ht ↦ ?_
      exact ProbabilityTheory.jumpSemigroup_mono (hasNonnegOffDiag_voterRate G) ht.1.le hr_le η
    have hmono2 : ∫ t in Set.Ioc (0 : ℝ) T, consensusSurvivalFrom G η t ≤
        expectedConsensusTimeFrom G η := by
      rw [expectedConsensusTimeFrom_def]
      exact setIntegral_mono_set (integrableOn_consensusSurvivalFrom hconn hpos η)
        ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦
          consensusSurvivalFrom_nonneg G η ht.le)
        (Eventually.of_forall fun t (ht : t ∈ Set.Ioc 0 T) ↦ ht.1)
    exact hmono1.trans hmono2
  have hlim : Tendsto (fun T : ℝ ↦ h η - g T) atTop (𝓝 (h η - 0)) :=
    tendsto_const_nhds.sub hg_tend
  rw [sub_zero] at hlim
  exact le_of_tendsto hlim ((Filter.eventually_ge_atTop (0 : ℝ)).mono hstep_le)

private theorem minorityHarmonicPotential_voterUpdate_sub_ge {V : Type*} [Fintype V]
    [DecidableEq V] {η : V → Bool} (hnm : ¬ IsMonochromatic η) (x y : V) :
    -((if η x = true ∧ minorityCount η = #(Finset.univ.filter fun z : V ↦ η z = true) then
        (1 : ℝ) / (2 * (minorityCount η : ℝ)) else 0) +
      (if η x = false ∧ minorityCount η = #(Finset.univ.filter fun z : V ↦ η z = false) then
        (1 : ℝ) / (2 * (minorityCount η : ℝ)) else 0)) ≤
      minorityHarmonicPotential (voterUpdate η x y) - minorityHarmonicPotential η := by
  set cT := #(Finset.univ.filter fun z : V ↦ η z = true)
  set cF := #(Finset.univ.filter fun z : V ↦ η z = false)
  set m := minorityCount η
  have hm_pos : 0 < m := minorityCount_pos_of_not_isMonochromatic hnm
  by_cases hxy : η x = η y
  · rw [voterUpdate_eq_self_of_eq hxy, sub_self, neg_le_iff_add_nonneg, zero_add]
    exact add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)
  · cases hx : η x
    · have hy : η y = true := by cases hy' : η y <;> simp_all
      have hcT' : #(Finset.univ.filter fun z : V ↦ voterUpdate η x y z = true) = cT + 1 := by
        have hfilt : (Finset.univ.filter fun z : V ↦ voterUpdate η x y z = true) =
            insert x (Finset.univ.filter fun z : V ↦ η z = true) := by
          ext z; by_cases hzx : z = x <;> [subst hzx; skip] <;> simp [*]
        rw [hfilt, Finset.card_insert_of_notMem (by simp [hx])]
      have hcF' : #(Finset.univ.filter fun z : V ↦ voterUpdate η x y z = false) = cF - 1 := by
        have hfilt : (Finset.univ.filter fun z : V ↦ voterUpdate η x y z = false) =
            (Finset.univ.filter fun z : V ↦ η z = false).erase x := by
          ext z; by_cases hzx : z = x <;> [subst hzx; skip] <;> simp [*]
        rw [hfilt, Finset.card_erase_of_mem (by simp [hx])]
      by_cases hmF : m = cF
      · have hcF_pos : 1 ≤ cF := hmF ▸ hm_pos
        have hm' : minorityCount (voterUpdate η x y) = m - 1 := by
          rw [minorityCount_def, hcT', hcF', ← hmF]
          exact min_eq_right (by have : m ≤ cT := min_le_left cT cF; omega)
        obtain ⟨k, hk⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
        rw [minorityHarmonicPotential_def, minorityHarmonicPotential_def, hm',
          show minorityCount η = m from rfl, hk, Nat.add_sub_cancel, harmonicSum_succ]
        simp only [Bool.false_eq_true, false_and, ↓reduceIte, zero_add, ← hk, hmF, and_self]
        ring_nf; exact le_rfl
      · have hm_lt : m < cF := lt_of_le_of_ne (min_le_right cT cF) hmF
        have hm_le : m ≤ minorityCount (voterUpdate η x y) := by
          rw [minorityCount_def, hcT', hcF']
          exact le_min ((min_le_left cT cF).trans (Nat.le_succ cT)) (by omega)
        have hdiff_nn : 0 ≤ minorityHarmonicPotential (voterUpdate η x y) -
            minorityHarmonicPotential η := by
          rw [minorityHarmonicPotential_def, minorityHarmonicPotential_def]
          linarith [harmonicSum_mono hm_le]
        have hneg_le : -((if false = true ∧ m = cT then (1 : ℝ) / (2 * (m : ℝ)) else 0) +
            (if false = false ∧ m = cF then (1 : ℝ) / (2 * (m : ℝ)) else 0)) ≤ 0 := by
          simp [hmF]
        exact hneg_le.trans hdiff_nn
    · have hy : η y = false := by cases hy' : η y <;> simp_all
      have hcT' : #(Finset.univ.filter fun z : V ↦ voterUpdate η x y z = true) = cT - 1 := by
        have hfilt : (Finset.univ.filter fun z : V ↦ voterUpdate η x y z = true) =
            (Finset.univ.filter fun z : V ↦ η z = true).erase x := by
          ext z; by_cases hzx : z = x <;> [subst hzx; skip] <;> simp [*]
        rw [hfilt, Finset.card_erase_of_mem (by simp [hx])]
      have hcF' : #(Finset.univ.filter fun z : V ↦ voterUpdate η x y z = false) = cF + 1 := by
        have hfilt : (Finset.univ.filter fun z : V ↦ voterUpdate η x y z = false) =
            insert x (Finset.univ.filter fun z : V ↦ η z = false) := by
          ext z; by_cases hzx : z = x <;> [subst hzx; skip] <;> simp [*]
        rw [hfilt, Finset.card_insert_of_notMem (by simp [hx])]
      by_cases hmT : m = cT
      · have hm' : minorityCount (voterUpdate η x y) = m - 1 := by
          rw [minorityCount_def, hcT', hcF', ← hmT]
          exact min_eq_left (by have : m ≤ cF := min_le_right cT cF; omega)
        obtain ⟨k, hk⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
        rw [minorityHarmonicPotential_def, minorityHarmonicPotential_def, hm',
          show minorityCount η = m from rfl, hk, Nat.add_sub_cancel, harmonicSum_succ]
        simp only [Bool.true_eq_false, false_and, ↓reduceIte, add_zero, ← hk, hmT, and_self]
        ring_nf; exact le_rfl
      · have hm_lt : m < cT := lt_of_le_of_ne (min_le_left cT cF) hmT
        have hm_le : m ≤ minorityCount (voterUpdate η x y) := by
          rw [minorityCount_def, hcT', hcF']
          exact le_min (by omega) ((min_le_right cT cF).trans (Nat.le_succ cF))
        have hdiff_nn : 0 ≤ minorityHarmonicPotential (voterUpdate η x y) -
            minorityHarmonicPotential η := by
          rw [minorityHarmonicPotential_def, minorityHarmonicPotential_def]
          linarith [harmonicSum_mono hm_le]
        have hneg_le : -((if true = true ∧ m = cT then (1 : ℝ) / (2 * (m : ℝ)) else 0) +
            (if true = false ∧ m = cF then (1 : ℝ) / (2 * (m : ℝ)) else 0)) ≤ 0 := by
          simp [hmT]
        exact hneg_le.trans hdiff_nn

/-- **Universal Pointwise Harmonic Consensus Lower Bound**: on EVERY finite strongly connected
directed multigraph `G` with positive out-degrees,
$$\mathbf{E}_\eta[\tau_{\mathrm{cons}}(G)] \ge \frac{1}{2} H_{\mathrm{minorityCount}(\eta)}$$
for every initial spin configuration $\eta : V \to \mathrm{Bool}$. -/
theorem expectedConsensusTimeFrom_ge_minorityHarmonicPotential {V : Type*} [Fintype V]
    [DecidableEq V] {G : DirectedMultigraph V} (hconn : G.IsStronglyConnected)
    (hpos : G.HasPosOutDeg) (η : V → Bool) :
    minorityHarmonicPotential η ≤ expectedConsensusTimeFrom G η := by
  refine expectedConsensusTimeFrom_ge_of_subpoisson hconn hpos minorityHarmonicPotential_nonneg
    minorityHarmonicPotential_allZero minorityHarmonicPotential_allOne (fun ξ hnm ↦ ?_) η
  rw [voterGenerator_eq_sum]
  set cT := #(Finset.univ.filter fun z : V ↦ ξ z = true)
  set cF := #(Finset.univ.filter fun z : V ↦ ξ z = false)
  set m := minorityCount ξ
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (minorityCount_pos_of_not_isMonochromatic hnm)
  let w (x : V) : ℝ :=
    (if ξ x = true ∧ m = cT then 1 / (2 * (m : ℝ)) else 0) +
    (if ξ x = false ∧ m = cF then 1 / (2 * (m : ℝ)) else 0)
  have hrow : ∀ x : V, -w x ≤ ∑ y : V, G.rwRate x y *
      (minorityHarmonicPotential (voterUpdate ξ x y) - minorityHarmonicPotential ξ) := fun x ↦ by
    calc -w x = ∑ y : V, G.rwRate x y * (-w x) := by
          rw [← Finset.sum_mul, G.sum_rwRate_eq_one hpos x, one_mul]
      _ ≤ ∑ y : V, G.rwRate x y *
            (minorityHarmonicPotential (voterUpdate ξ x y) - minorityHarmonicPotential ξ) :=
          Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
            (minorityHarmonicPotential_voterUpdate_sub_ge hnm x y) (G.rwRate_nonneg x y)
  have hsum_w : ∑ x : V, w x ≤ 1 := by
    dsimp only [w]
    rw [Finset.sum_add_distrib]
    have h1 : (∑ x : V, if ξ x = true ∧ m = cT then (1 : ℝ) / (2 * (m : ℝ)) else 0) ≤ 1 / 2 := by
      by_cases hmT : m = cT
      · simp only [hmT, and_true, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero,
          add_zero]
        change (cT : ℝ) * (1 / (2 * (cT : ℝ))) ≤ 1 / 2
        have hcT_ne : (cT : ℝ) ≠ 0 := hmT ▸ hm_pos.ne'
        field_simp [hcT_ne]; exact le_rfl
      · simp [hmT]
    have h2 : (∑ x : V, if ξ x = false ∧ m = cF then (1 : ℝ) / (2 * (m : ℝ)) else 0) ≤ 1 / 2 := by
      by_cases hmF : m = cF
      · simp only [hmF, and_true, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero,
          add_zero]
        change (cF : ℝ) * (1 / (2 * (cF : ℝ))) ≤ 1 / 2
        have hcF_ne : (cF : ℝ) ≠ 0 := hmF ▸ hm_pos.ne'
        field_simp [hcF_ne]; exact le_rfl
      · simp [hmF]
    linarith
  have htot := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hrow x
  rw [Finset.sum_neg_distrib] at htot
  linarith

/-- **Universal Logarithmic Consensus Divergence**: along ANY sequence of strongly connected
directed multigraphs `G n` on `Fin n` with positive out-degrees (eventually in `n`), for every
interior initial density $u \in (0, 1)$, $\mathbf{E}_u[\tau^u_{\mathrm{cons}}(G_n)] \to +\infty$
as $n \to \infty$. -/
theorem tendsto_expectedConsensusTime_atTop_of_isStronglyConnected
    {G : ∀ n : ℕ, DirectedMultigraph (Fin n)}
    (hconn : ∀ᶠ n : ℕ in atTop, (G n).IsStronglyConnected)
    (hpos : ∀ᶠ n : ℕ in atTop, (G n).HasPosOutDeg)
    {u : unitInterval} (hu0 : (u : ℝ) ≠ 0) (hu1 : (u : ℝ) ≠ 1) :
    Tendsto (fun n : ℕ ↦ expectedConsensusTime (G n) u) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  have hu_pos : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 (Ne.symm hu0)
  have h1u_pos : 0 < 1 - (u : ℝ) := sub_pos.mpr (lt_of_le_of_ne u.2.2 hu1)
  set δ : ℝ := min (u : ℝ) (1 - (u : ℝ)) / 2
  have hδ_pos : 0 < δ := half_pos (lt_min hu_pos h1u_pos)
  set K : ℝ := Real.exp (max 0 (4 * B))
  have hK_pos : 0 < K := Real.exp_pos _
  filter_upwards [hconn, hpos, eventually_ge_atTop (max 2 (⌈max (K / δ) (2 / δ ^ 2)⌉₊ + 1))]
    with n hsc hp hn_ge
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn_ge
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_gt_K : K / δ < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _)
    ((Nat.le_ceil _).trans_lt (by exact_mod_cast (lt_of_lt_of_le (Nat.lt_succ_self _)
      ((le_max_right _ _).trans hn_ge))))
  have hn_gt_var : 2 / δ ^ 2 < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _)
    ((Nat.le_ceil _).trans_lt (by exact_mod_cast (lt_of_lt_of_le (Nat.lt_succ_self _)
      ((le_max_right _ _).trans hn_ge))))
  have : MeasurableSingletonClass (Fin n → Bool) :=
    ⟨fun _ ↦ (ProbabilityTheory.measurableSpace_pi_bool_eq_top (ι := Fin n)) ▸ trivial⟩
  -- Express expectedConsensusTime as expectation of expectedConsensusTimeFrom
  have hexp_eq : expectedConsensusTime (G n) u =
      ∫ η, expectedConsensusTimeFrom (G n) η
        ∂(ProbabilityTheory.bernoulliHomMeasure (Fin n) u) := by
    let w : (Fin n → Bool) → ℝ := fun η ↦ ∏ i, if η i then (u : ℝ) else 1 - (u : ℝ)
    have hsurv : ∀ t : ℝ, consensusSurvival (G n) u t =
        ∑ η : Fin n → Bool, w η * consensusSurvivalFrom (G n) η t := fun t ↦ by
      rw [consensusSurvival_def, ProbabilityTheory.bernoulliHomMeasure_def,
        ProbabilityTheory.integral_bernoulliProdMeasure_fintype, tsum_fintype]
    rw [expectedConsensusTime_def, show (∫ t in Set.Ioi (0 : ℝ), consensusSurvival (G n) u t) =
        ∫ t in Set.Ioi (0 : ℝ), ∑ η : Fin n → Bool, w η * consensusSurvivalFrom (G n) η t by
        simp_rw [hsurv],
      integral_finsetSum Finset.univ fun η _ ↦
        (integrableOn_consensusSurvivalFrom hsc hp η).const_mul (w η)]
    simp_rw [integral_const_mul, ← expectedConsensusTimeFrom_def]
    rw [ProbabilityTheory.bernoulliHomMeasure_def,
      ProbabilityTheory.integral_bernoulliProdMeasure_fintype, tsum_fintype]
  let emp (η : Fin n → Bool) : ℝ :=
    (#(Finset.univ.filter fun x : Fin n ↦ η x = true) : ℝ) / (n : ℝ)
  have hemp_sum : ∀ η : Fin n → Bool, emp η =
      (∑ x : Fin n, ProbabilityTheory.occInd (η x)) / (n : ℝ) := fun η ↦ by
    dsimp [emp]; congr 1; rw [Finset.card_filter]; push_cast
    exact Finset.sum_congr rfl fun x _ ↦ by cases η x <;> simp
  have hvar : ∫ η, (emp η - (u : ℝ)) ^ 2 ∂(ProbabilityTheory.bernoulliHomMeasure (Fin n) u) ≤
      1 / (n : ℝ) := by
    have hexp_sq : ∀ η : Fin n → Bool, (emp η - (u : ℝ)) ^ 2 =
        (1 / (n : ℝ) ^ 2) * ∑ x : Fin n, ∑ y : Fin n,
          (allOnesOn ({x, y} : Finset (Fin n)) η -
            (u : ℝ) * allOnesOn ({x} : Finset (Fin n)) η -
            (u : ℝ) * allOnesOn ({y} : Finset (Fin n)) η + (u : ℝ) ^ 2) := fun η ↦ by
      have hdiff : emp η - (u : ℝ) =
          (1 / (n : ℝ)) * ∑ x : Fin n, (ProbabilityTheory.occInd (η x) - (u : ℝ)) := by
        rw [hemp_sum η, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne']
      rw [hdiff, mul_pow, div_pow, one_pow, sq (∑ x : Fin n, _), Fintype.sum_mul_sum]
      congr 1; refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      have hpair : allOnesOn ({x, y} : Finset (Fin n)) η =
          ProbabilityTheory.occInd (η x) * ProbabilityTheory.occInd (η y) := by
        by_cases hxy : x = y
        · subst hxy; rw [Finset.pair_eq_singleton, allOnesOn_singleton]; cases η x <;> simp
        · rw [allOnesOn_def, Finset.prod_pair hxy]
      rw [hpair, allOnesOn_singleton, allOnesOn_singleton]; ring
    simp_rw [hexp_sq]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    have hrow : ∀ x : Fin n,
        (∫ a, ∑ y : Fin n, (allOnesOn ({x, y} : Finset (Fin n)) a -
          (u : ℝ) * allOnesOn ({x} : Finset (Fin n)) a -
          (u : ℝ) * allOnesOn ({y} : Finset (Fin n)) a + (u : ℝ) ^ 2)
          ∂ProbabilityTheory.bernoulliHomMeasure (Fin n) u) =
        (u : ℝ) * (1 - (u : ℝ)) := fun x ↦ by
      rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
      have hterm : ∀ y : Fin n,
          (∫ a, (allOnesOn ({x, y} : Finset (Fin n)) a -
            (u : ℝ) * allOnesOn ({x} : Finset (Fin n)) a -
            (u : ℝ) * allOnesOn ({y} : Finset (Fin n)) a + (u : ℝ) ^ 2)
            ∂ProbabilityTheory.bernoulliHomMeasure (Fin n) u) =
          if y = x then (u : ℝ) * (1 - (u : ℝ)) else 0 := fun y ↦ by
        rw [integral_add
            (Integrable.of_finite (f := fun a ↦ allOnesOn {x, y} a -
              (u : ℝ) * allOnesOn {x} a - (u : ℝ) * allOnesOn {y} a))
            (integrable_const _),
          integral_sub
            (Integrable.of_finite (f := fun a ↦ allOnesOn {x, y} a - (u : ℝ) * allOnesOn {x} a))
            (Integrable.of_finite (f := fun a ↦ (u : ℝ) * allOnesOn {y} a)),
          integral_sub (Integrable.of_finite (f := allOnesOn {x, y}))
            (Integrable.of_finite (f := fun a ↦ (u : ℝ) * allOnesOn {x} a)),
          integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
          integral_bernoulliHomMeasure_allOnesOn, integral_bernoulliHomMeasure_allOnesOn,
          integral_bernoulliHomMeasure_allOnesOn]
        by_cases hyx : y = x
        · subst hyx; simp; ring
        · rw [Finset.card_pair (Ne.symm hyx)]; simp [hyx]; ring
      simp_rw [hterm]; simp
    simp_rw [hrow]; simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hu_le : (u : ℝ) * (1 - (u : ℝ)) ≤ 1 := by
      nlinarith [u.2.1, unitInterval.one_sub_nonneg u]
    calc 1 / (n : ℝ) ^ 2 * ((n : ℝ) * ((u : ℝ) * (1 - (u : ℝ))))
        = ((u : ℝ) * (1 - (u : ℝ))) / (n : ℝ) := by field_simp [hn_pos.ne']
      _ ≤ 1 / (n : ℝ) := div_le_div_of_nonneg_right hu_le hn_pos.le
  set L : ℝ := (1 / 2 : ℝ) * Real.log K
  have hL_nn : 0 ≤ L := mul_nonneg (by norm_num)
    (by simp [K, le_max_left 0 (4 * B)])
  have hpt : ∀ η : Fin n → Bool,
      L * (1 - (emp η - (u : ℝ)) ^ 2 / δ ^ 2) ≤ minorityHarmonicPotential η := fun η ↦ by
    by_cases hgood : |emp η - (u : ℝ)| ≤ δ
    · have h1 : δ ≤ emp η := by
        have := (abs_le.mp hgood).1
        have : 2 * δ ≤ (u : ℝ) := by dsimp [δ]; linarith [min_le_left (u : ℝ) (1 - (u : ℝ))]
        linarith
      have h2 : δ ≤ 1 - emp η := by
        have := (abs_le.mp hgood).2
        have : 2 * δ ≤ 1 - (u : ℝ) := by dsimp [δ]; linarith [min_le_right (u : ℝ) (1 - (u : ℝ))]
        linarith
      have hcT_ge : δ * (n : ℝ) ≤ (#(Finset.univ.filter fun x : Fin n ↦ η x = true) : ℝ) :=
        (le_div_iff₀ hn_pos).mp h1
      have hcF_eq : (#(Finset.univ.filter fun x : Fin n ↦ η x = false) : ℝ) =
          (n : ℝ) * (1 - emp η) := by
        have hcard : #(Finset.univ.filter fun x : Fin n ↦ η x = true) +
            #(Finset.univ.filter fun x : Fin n ↦ η x = false) = n := by
          simpa using Finset.card_filter_add_card_filter_not (s := Finset.univ)
            (p := fun x : Fin n ↦ η x = true)
        have hcastr : (#(Finset.univ.filter fun x : Fin n ↦ η x = true) : ℝ) +
            (#(Finset.univ.filter fun x : Fin n ↦ η x = false) : ℝ) = (n : ℝ) := by
          exact_mod_cast hcard
        dsimp [emp]; field_simp [hn_pos.ne']; linarith
      have hcF_ge : δ * (n : ℝ) ≤ (#(Finset.univ.filter fun x : Fin n ↦ η x = false) : ℝ) := by
        rw [hcF_eq]; linarith [mul_le_mul_of_nonneg_right h2 hn_pos.le]
      have hmin_ge : K ≤ (minorityCount η : ℝ) := by
        have hKn : K ≤ δ * (n : ℝ) := by rw [div_lt_iff₀ hδ_pos] at hn_gt_K; linarith
        rw [minorityCount_def, Nat.cast_min]
        exact le_min (hKn.trans hcT_ge) (hKn.trans hcF_ge)
      have hlog_le : L ≤ minorityHarmonicPotential η := by
        rw [minorityHarmonicPotential_def]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact (Real.log_le_log hK_pos (by linarith)).trans (log_succ_le_harmonicSum _)
      have hcoef_le1 : 1 - (emp η - (u : ℝ)) ^ 2 / δ ^ 2 ≤ 1 :=
        sub_le_self _ (div_nonneg (sq_nonneg _) (sq_nonneg _))
      exact (mul_le_of_le_one_right hL_nn hcoef_le1).trans hlog_le
    · push Not at hgood
      have hsq : δ ^ 2 ≤ (emp η - (u : ℝ)) ^ 2 := by
        have := mul_self_le_mul_self hδ_pos.le hgood.le
        rwa [← sq, ← sq, sq_abs] at this
      have hneg : L * (1 - (emp η - (u : ℝ)) ^ 2 / δ ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hL_nn
          (sub_nonpos.mpr ((one_le_div (pow_pos hδ_pos 2)).mpr hsq))
      exact hneg.trans (minorityHarmonicPotential_nonneg η)
  have hint_lo : L * (1 - (1 / (n : ℝ)) / δ ^ 2) ≤ expectedConsensusTime (G n) u := by
    rw [hexp_eq]
    calc L * (1 - (1 / (n : ℝ)) / δ ^ 2)
        ≤ L * (1 - (∫ η, (emp η - (u : ℝ)) ^ 2
            ∂ProbabilityTheory.bernoulliHomMeasure (Fin n) u) / δ ^ 2) := by
          refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ 1) hL_nn
          exact div_le_div_of_nonneg_right hvar (by positivity)
      _ = ∫ η, L * (1 - (emp η - (u : ℝ)) ^ 2 / δ ^ 2)
            ∂ProbabilityTheory.bernoulliHomMeasure (Fin n) u := by
          rw [integral_const_mul, integral_sub (integrable_const _)
            (Integrable.of_finite.div_const _), integral_const, probReal_univ, one_smul,
            integral_div]
      _ ≤ ∫ η, expectedConsensusTimeFrom (G n) η
            ∂ProbabilityTheory.bernoulliHomMeasure (Fin n) u :=
          integral_mono Integrable.of_finite Integrable.of_finite fun η ↦
            (hpt η).trans (expectedConsensusTimeFrom_ge_minorityHarmonicPotential hsc hp η)
  have hhalf : (1 / 2 : ℝ) ≤ 1 - (1 / (n : ℝ)) / δ ^ 2 := by
    rw [div_lt_iff₀ (pow_pos hδ_pos 2)] at hn_gt_var
    have hlt : (1 / (n : ℝ)) / δ ^ 2 < 1 / 2 := by
      rw [div_div, div_lt_iff₀ (mul_pos hn_pos (pow_pos hδ_pos 2))]
      linarith
    linarith
  have hLB : B ≤ (1 / 2 : ℝ) * L := by
    dsimp [L, K]; rw [Real.log_exp]; linarith [le_max_right 0 (4 * B)]
  nlinarith [mul_le_mul_of_nonneg_left hhalf hL_nn]

/-- Along ANY sequence of strongly connected networks `G n` on `Fin n` with positive out-degrees
and any $u \in (0, 1)$, $\mathbf{E}_u[\tau^u_{\mathrm{cons}}(G_n)]$ is NOT $O(1)$. -/
theorem not_isBigO_one_expectedConsensusTime_of_isStronglyConnected
    {G : ∀ n : ℕ, DirectedMultigraph (Fin n)}
    (hconn : ∀ᶠ n : ℕ in atTop, (G n).IsStronglyConnected)
    (hpos : ∀ᶠ n : ℕ in atTop, (G n).HasPosOutDeg)
    {u : unitInterval} (hu0 : (u : ℝ) ≠ 0) (hu1 : (u : ℝ) ≠ 1) :
    ¬ ((fun n : ℕ ↦ expectedConsensusTime (G n) u) =O[atTop] fun _ : ℕ ↦ (1 : ℝ)) := by
  intro hO
  obtain ⟨c, hc⟩ := hO.bound
  have htend := tendsto_expectedConsensusTime_atTop_of_isStronglyConnected hconn hpos hu0 hu1
  obtain ⟨N, hN⟩ := (Filter.eventually_and.mpr
    ⟨hc, Filter.tendsto_atTop.mp htend (max 0 c + 1)⟩).exists
  have hle : expectedConsensusTime (G N) u ≤ c := by
    have h1 := hN.1
    rw [Real.norm_of_nonneg (expectedConsensusTime_nonneg (G N) u), norm_one, mul_one] at h1
    exact h1
  linarith [hN.2, le_max_right 0 c]

end UniversalLowerBound

/-! ### 2. Random-Multigraph Ensemble Measures and Explicit `Prop` Conjectures -/

section EnsembleMeasuresAndConjectures
open ProbabilityTheory.ConfigurationModel

/-- Discrete measurable space on `DirectedMultigraph V` supporting random-graph ensemble laws. -/
instance instMeasurableSpaceDirectedMultigraph {V : Type*} :
    MeasurableSpace (DirectedMultigraph V) := ⊤

/-- Every subset of `DirectedMultigraph V` is measurable in the discrete $\sigma$-algebra. -/
instance instDiscreteMeasurableSpaceDirectedMultigraph {V : Type*} :
    DiscreteMeasurableSpace (DirectedMultigraph V) := ⟨fun _ ↦ trivial⟩

/-- On any finite vertex set `V`, `DirectedMultigraph V` is countable. -/
instance instCountableDirectedMultigraph {V : Type*} [Finite V] :
    Countable (DirectedMultigraph V) :=
  Function.Injective.countable (f := DirectedMultigraph.adj) fun _ _ h ↦ DirectedMultigraph.ext h

/-- Canonical uniform `PMF` on undirected configurations `Configuration d` when the total stub sum
is even. -/
def cmPMF {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}
    (heven : Even (degreeSequenceSum d)) : PMF (Configuration d) :=
  PMF.ofFintype (fun _ ↦ ((Fintype.card (Configuration d) : ℝ≥0∞))⁻¹) (by
    have hne : Nonempty (Configuration d) := Configuration.nonempty_of_even heven
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hne).ne')
      (ENNReal.natCast_ne_top _))

@[simp] theorem cmPMF_apply {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}
    (heven : Even (degreeSequenceSum d)) (C : Configuration d) :
    cmPMF heven C = ((Fintype.card (Configuration d) : ℝ≥0∞))⁻¹ := rfl

private theorem toMeasure_map_uniform_real {α β : Type*} [Fintype α] [MeasurableSpace β]
    [MeasurableSingletonClass β] {p : PMF α}
    (hp : ∀ x : α, p x = ((Fintype.card α : ℝ≥0∞))⁻¹) (f : α → β) (S : Set β)
    [DecidablePred (fun x : α ↦ f x ∈ S)] :
    ((p.map f).toMeasure).real S =
      (#(Finset.univ.filter fun x : α ↦ f x ∈ S) : ℝ) / (Fintype.card α : ℝ) := by
  rw [Measure.real, PMF.toMeasure_apply_eq_toOuterMeasure, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_apply_fintype]
  have hsum : (∑ x : α, (f ⁻¹' S).indicator p x) =
      (#(Finset.univ.filter fun x : α ↦ f x ∈ S) : ℝ≥0∞) * ((Fintype.card α : ℝ≥0∞))⁻¹ := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : f x ∈ S <;> simp [hx, hp x]
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← div_eq_mul_inv]

/-- Law of the undirected Configuration Model multigraph `cmToMultigraph C` under `d`. -/
def cmGraphMeasure {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}
    (heven : Even (degreeSequenceSum d)) : Measure (DirectedMultigraph V) :=
  ((cmPMF heven).map cmToMultigraph).toMeasure

theorem cmGraphMeasure_def {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}
    (heven : Even (degreeSequenceSum d)) :
    cmGraphMeasure heven = ((cmPMF heven).map cmToMultigraph).toMeasure := rfl

/-- `cmGraphMeasure heven` is a probability measure. -/
instance instIsProbabilityMeasureCmGraphMeasure {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}
    (heven : Even (degreeSequenceSum d)) : IsProbabilityMeasure (cmGraphMeasure heven) := by
  rw [cmGraphMeasure_def]; infer_instance

/-- Exact bridge between `(cmGraphMeasure heven).real` and `ConfigurationModel.configProb`. -/
theorem cmGraphMeasure_real_eq_configProb {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}
    (heven : Even (degreeSequenceSum d)) (S : Set (DirectedMultigraph V))
    [DecidablePred (fun C : Configuration d ↦ cmToMultigraph C ∈ S)] :
    (cmGraphMeasure heven).real S = configProb d (fun C ↦ cmToMultigraph C ∈ S) := by
  rw [cmGraphMeasure_def, toMeasure_map_uniform_real (cmPMF_apply heven) cmToMultigraph S,
    configProb_def]

/-- Law of the Directed Configuration Model multigraph `dcmToMultigraph ω` under `(dOut, dIn)`. -/
def dcmGraphMeasure {V : Type*} [Fintype V] [DecidableEq V] {dOut dIn : V → ℕ}
    (hgraph : IsGraphicalBiDegree dOut dIn) : Measure (DirectedMultigraph V) :=
  ((dcmPMF hgraph).map dcmToMultigraph).toMeasure

theorem dcmGraphMeasure_def {V : Type*} [Fintype V] [DecidableEq V] {dOut dIn : V → ℕ}
    (hgraph : IsGraphicalBiDegree dOut dIn) :
    dcmGraphMeasure hgraph = ((dcmPMF hgraph).map dcmToMultigraph).toMeasure := rfl

/-- `dcmGraphMeasure hgraph` is a probability measure. -/
instance instIsProbabilityMeasureDcmGraphMeasure {V : Type*} [Fintype V] [DecidableEq V]
    {dOut dIn : V → ℕ} (hgraph : IsGraphicalBiDegree dOut dIn) :
    IsProbabilityMeasure (dcmGraphMeasure hgraph) := by
  rw [dcmGraphMeasure_def]; infer_instance

/-- Exact bridge between `(dcmGraphMeasure hgraph).real` and `dcmProb`. -/
theorem dcmGraphMeasure_real_eq_dcmProb {V : Type*} [Fintype V] [DecidableEq V] {dOut dIn : V → ℕ}
    (hgraph : IsGraphicalBiDegree dOut dIn) (S : Set (DirectedMultigraph V))
    [DecidablePred (fun ω : DCMConfig dOut dIn ↦ dcmToMultigraph ω ∈ S)] :
    (dcmGraphMeasure hgraph).real S = dcmProb dOut dIn (fun ω ↦ dcmToMultigraph ω ∈ S) := by
  rw [dcmGraphMeasure_def,
    toMeasure_map_uniform_real (fun ω ↦ by simp [card_dcmConfig hgraph]) dcmToMultigraph S,
    dcmProb_def]

private theorem paretoMeasure_map_floor_pos_of_Ioc {xMin α a b : ℝ} {m : ℕ} (hxMin : 0 < xMin)
    (hα : 0 < α) (hxa : xMin ≤ a) (hab : a < b) (hf : ∀ x ∈ Set.Ioc a b, ⌊x⌋₊ = m) :
    0 < ((paretoMeasure xMin α).map Nat.floor) {m} := by
  have _ := isProbabilityMeasure_paretoMeasure hxMin hα
  have hdiff : Set.Iic b \ Set.Iic a = Set.Ioc a b := by ext x; simp
  have ha_pos : 0 < a := hxMin.trans_le hxa
  have hb_pos : 0 < b := ha_pos.trans hab
  have hreal : 0 < (paretoMeasure xMin α).real (Set.Ioc a b) := by
    rw [← hdiff, measureReal_sdiff (Set.Iic_subset_Iic.mpr hab.le) measurableSet_Iic,
      ← cdf_eq_real, ← cdf_eq_real, TauCeti.Probability.cdf_paretoMeasure_eq hxMin hα b,
      TauCeti.Probability.cdf_paretoMeasure_eq hxMin hα a,
      ite_eq_right (not_lt.mpr (hxa.trans hab.le)), ite_eq_right (not_lt.mpr hxa),
      sub_sub_sub_cancel_left, sub_pos]
    exact Real.rpow_lt_rpow (div_nonneg hxMin.le hb_pos.le)
      (div_lt_div_of_pos_left hxMin ha_pos hab) hα
  have hm_pos : 0 < paretoMeasure xMin α (Set.Ioc a b) :=
    pos_iff_ne_zero.mpr fun h0 ↦ by simp [Measure.real, h0] at hreal
  rw [Measure.map_apply Nat.measurable_floor (measurableSet_singleton m)]
  exact hm_pos.trans_le (measure_mono fun x hx ↦ hf x hx)

private theorem paretoMeasure_map_floor_singleton_pos {xMin α : ℝ} (hxMin : 0 < xMin) (hα : 0 < α) :
    0 < ((paretoMeasure xMin α).map Nat.floor) {⌊xMin⌋₊} ∧
      0 < ((paretoMeasure xMin α).map Nat.floor) {⌊xMin⌋₊ + 1} := by
  set k := ⌊xMin⌋₊
  have hk_le : (k : ℝ) ≤ xMin := Nat.floor_le hxMin.le
  have hk_gt : xMin < (k : ℝ) + 1 := Nat.lt_floor_add_one xMin
  refine ⟨paretoMeasure_map_floor_pos_of_Ioc hxMin hα le_rfl
      (b := (xMin + ((k : ℝ) + 1)) / 2) (by linarith) fun x hx ↦ ?_,
    paretoMeasure_map_floor_pos_of_Ioc hxMin hα hk_gt.le (b := (k : ℝ) + 3 / 2) (by linarith)
      fun x hx ↦ ?_⟩
  · exact (Nat.floor_eq_iff (hxMin.le.trans hx.1.le)).mpr
      ⟨hk_le.trans hx.1.le, hx.2.trans_lt (by linarith)⟩
  · rw [Nat.floor_eq_iff (hxMin.le.trans (hk_gt.le.trans hx.1.le))]
    push_cast; exact ⟨hx.1.le, hx.2.trans_lt (by linarith)⟩

/-- `PMF` wrapper for the integer Pareto degree law `paretoNatSeqMeasure xMin α n`. -/
def paretoNatSeqPMF {xMin α : ℝ} (hxMin : 0 < xMin) (hα : 0 < α) (n : ℕ) : PMF (Fin n → ℕ) :=
  @Measure.toPMF (Fin n → ℕ) _ _ _ (paretoNatSeqMeasure xMin α n)
    (isProbabilityMeasure_paretoNatSeqMeasure hxMin hα n)

/-- For every `0 < xMin`, `0 < α`, and `n : ℕ`, there exists an even-sum degree sequence in the
support of `paretoNatSeqPMF hxMin hα n`. -/
theorem exists_even_mem_support_paretoNatSeqPMF {xMin α : ℝ} (hxMin : 0 < xMin) (hα : 0 < α)
    (n : ℕ) : ∃ d ∈ {d : Fin n → ℕ | Even (degreeSequenceSum d)},
      d ∈ (paretoNatSeqPMF hxMin hα n).support := by
  obtain ⟨hk0, hk1⟩ := paretoMeasure_map_floor_singleton_pos hxMin hα
  let m₀ : ℕ := if Even ⌊xMin⌋₊ then ⌊xMin⌋₊ else ⌊xMin⌋₊ + 1
  have hm₀_even : Even m₀ := by
    by_cases hk : Even ⌊xMin⌋₊
    · simp [m₀, hk]
    · simp only [m₀, ite_eq_right hk]
      exact (Nat.not_even_iff_odd.mp hk).add_odd odd_one
  have hm₀_ne : ((paretoMeasure xMin α).map Nat.floor) {m₀} ≠ 0 := by
    dsimp only [m₀]; split_ifs <;> [exact hk0.ne'; exact hk1.ne']
  let d₀ : Fin n → ℕ := fun _ ↦ m₀
  have heven : Even (degreeSequenceSum d₀) := by
    rw [degreeSequenceSum_def]
    simp only [d₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact hm₀_even.mul_left n
  refine ⟨d₀, heven, ?_⟩
  have _ := isProbabilityMeasure_paretoMeasure hxMin hα
  have _ := isProbabilityMeasure_paretoNatSeqMeasure hxMin hα n
  have _ : IsProbabilityMeasure ((paretoMeasure xMin α).map Nat.floor) :=
    ⟨by rw [Measure.map_apply Nat.measurable_floor MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  rw [paretoNatSeqPMF, PMF.mem_support_iff, Measure.toPMF_apply,
    paretoNatSeqMeasure_eq_pi hxMin hα n]
  have hset : ({d₀} : Set (Fin n → ℕ)) = Set.univ.pi fun _ : Fin n ↦ {m₀} := by
    ext d; simp [d₀, funext_iff]
  rw [hset, Measure.pi_pi, Finset.prod_const]; exact pow_ne_zero _ hm₀_ne

/-- Parity-conditioned Pareto integer degree `PMF` on `Fin n → ℕ`. -/
def paretoEvenPMF {xMin α : ℝ} (hxMin : 0 < xMin) (hα : 0 < α) (n : ℕ) : PMF (Fin n → ℕ) :=
  (paretoNatSeqPMF hxMin hα n).filter {d | Even (degreeSequenceSum d)}
    (exists_even_mem_support_paretoNatSeqPMF hxMin hα n)

theorem even_of_mem_support_paretoEvenPMF {xMin α : ℝ} (hxMin : 0 < xMin) (hα : 0 < α) {n : ℕ}
    {d : Fin n → ℕ} (hd : d ∈ (paretoEvenPMF hxMin hα n).support) :
    Even (degreeSequenceSum d) := by
  rw [paretoEvenPMF, PMF.mem_support_filter_iff] at hd; exact hd.1

/-- Joint $\alpha$-CM random-multigraph probability measure $\bar{\mathbb{P}}_\alpha$ on
`DirectedMultigraph (Fin n)`. -/
def alphaCmMeasure {xMin α : ℝ} (hxMin : 0 < xMin) (hα : 0 < α) (n : ℕ) :
    Measure (DirectedMultigraph (Fin n)) :=
  ((paretoEvenPMF hxMin hα n).bindOnSupport fun _ hd ↦
    (cmPMF (even_of_mem_support_paretoEvenPMF hxMin hα hd)).map cmToMultigraph).toMeasure

theorem alphaCmMeasure_def {xMin α : ℝ} (hxMin : 0 < xMin) (hα : 0 < α) (n : ℕ) :
    alphaCmMeasure hxMin hα n =
      ((paretoEvenPMF hxMin hα n).bindOnSupport fun _ hd ↦
        (cmPMF (even_of_mem_support_paretoEvenPMF hxMin hα hd)).map cmToMultigraph).toMeasure := rfl

/-- `alphaCmMeasure hxMin hα n` is a probability measure. -/
instance instIsProbabilityMeasureAlphaCmMeasure {xMin α : ℝ} (hxMin : 0 < xMin) (hα : 0 < α)
    (n : ℕ) : IsProbabilityMeasure (alphaCmMeasure hxMin hα n) := by
  rw [alphaCmMeasure_def]; infer_instance

/-- Uniform `PMF` over vertex permutations `Equiv.Perm (Fin n)`. -/
def uniformPermPMF (n : ℕ) : PMF (Equiv.Perm (Fin n)) :=
  PMF.ofFintype (fun _ ↦ ((Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞))⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _))

/-- Joint $\alpha$-DCM random-multigraph probability measure $\bar{\mathbb{P}}_\alpha$ on
`DirectedMultigraph (Fin n)` sampling `dIn` from `paretoNatSeqPMF hxMin hα n`, a uniform
permutation `perm : Equiv.Perm (Fin n)` setting `dOut = permOutDeg dIn perm`, and a uniform
bijection in `DCMConfig dOut dIn`. -/
def alphaDcmMeasure {xMin α : ℝ} (hxMin : 0 < xMin) (hα : 0 < α) (n : ℕ) :
    Measure (DirectedMultigraph (Fin n)) :=
  ((paretoNatSeqPMF hxMin hα n).bind fun dIn ↦
    (uniformPermPMF n).bind fun perm ↦
      (dcmPMF (isGraphicalBiDegree_permOutDeg dIn perm)).map dcmToMultigraph).toMeasure

theorem alphaDcmMeasure_def {xMin α : ℝ} (hxMin : 0 < xMin) (hα : 0 < α) (n : ℕ) :
    alphaDcmMeasure hxMin hα n =
      ((paretoNatSeqPMF hxMin hα n).bind fun dIn ↦
        (uniformPermPMF n).bind fun perm ↦
          (dcmPMF (isGraphicalBiDegree_permOutDeg dIn perm)).map dcmToMultigraph).toMeasure := rfl

/-- `alphaDcmMeasure hxMin hα n` is a probability measure. -/
instance instIsProbabilityMeasureAlphaDcmMeasure {xMin α : ℝ} (hxMin : 0 < xMin) (hα : 0 < α)
    (n : ℕ) : IsProbabilityMeasure (alphaDcmMeasure hxMin hα n) := by
  rw [alphaDcmMeasure_def]; infer_instance

/-- **Undirected CM logarithmic mixing conjecture** (`main.tex` line 826, citing Durrett 2025,
*Dynamics on Graphs*, Theorem 6.4.1, expected when the minimum degree is at least $3$ eventually in
$n$): there exists $C > 0$ such that $G_n$ is strongly connected with
$t_{\mathrm{mix}}(G_n) \le C \log n$ with high probability under `cmGraphMeasure`. -/
def CmLogMixingConjecture (d : ∀ n : ℕ, Fin n → ℕ)
    (heven : ∀ n : ℕ, Even (degreeSequenceSum (d n))) : Prop :=
  ∃ C > 0, WithHighProbability (fun n ↦ cmGraphMeasure (heven n))
    (fun n ↦ {G : DirectedMultigraph (Fin n) |
      G.IsStronglyConnected ∧ G.rwMixingTime ≤ C * Real.log (n : ℝ)})

theorem cmLogMixingConjecture_def (d : ∀ n : ℕ, Fin n → ℕ)
    (heven : ∀ n : ℕ, Even (degreeSequenceSum (d n))) :
    CmLogMixingConjecture d heven =
      ∃ C > 0, WithHighProbability (fun n ↦ cmGraphMeasure (heven n))
        (fun n ↦ {G : DirectedMultigraph (Fin n) |
          G.IsStronglyConnected ∧ G.rwMixingTime ≤ C * Real.log (n : ℝ)}) := rfl

@[simp, grind =] theorem cmLogMixingConjecture_iff (d : ∀ n : ℕ, Fin n → ℕ)
    (heven : ∀ n : ℕ, Even (degreeSequenceSum (d n))) :
    CmLogMixingConjecture d heven ↔
      ∃ C > 0, WithHighProbability (fun n ↦ cmGraphMeasure (heven n))
        (fun n ↦ {G : DirectedMultigraph (Fin n) |
          G.IsStronglyConnected ∧ G.rwMixingTime ≤ C * Real.log (n : ℝ)}) := Iff.rfl

/-- **Annealed $\alpha$-CM consensus-time scaling conjecture**:
$\bar{\mathbb{E}}_\alpha[\mathbf{E}_u[\tau_{\mathrm{cons}}^{u,\mathrm{loc}}]]
/ ((\log n)^{a(\alpha)} n^{b(\alpha)}) \to c > 0$ (using `expectedLocalConsensusTime`, which is
integrable on every symmetric CM realization and coincides with `expectedConsensusTime` on every
connected realization). -/
def AlphaCmAnnealedConsensusConjecture {xMin α : ℝ} (hxMin : 0 < xMin) (hα : 0 < α)
    (u : unitInterval) : Prop :=
  ∃ c > 0, Tendsto
    (fun n : ℕ ↦ (∫ G, expectedLocalConsensusTime G u ∂alphaCmMeasure hxMin hα n) /
      ((Real.log (n : ℝ)) ^ consensusLogExp α * (n : ℝ) ^ consensusSizeExp α)) atTop (𝓝 c)

theorem alphaCmAnnealedConsensusConjecture_def {xMin α : ℝ} (hxMin : 0 < xMin) (hα : 0 < α)
    (u : unitInterval) : AlphaCmAnnealedConsensusConjecture hxMin hα u = ∃ c > 0, Tendsto
      (fun n : ℕ ↦ (∫ G, expectedLocalConsensusTime G u ∂alphaCmMeasure hxMin hα n) /
        ((Real.log (n : ℝ)) ^ consensusLogExp α * (n : ℝ) ^ consensusSizeExp α)) atTop (𝓝 c) := rfl

@[simp, grind =] theorem alphaCmAnnealedConsensusConjecture_iff {xMin α : ℝ} (hxMin : 0 < xMin)
    (hα : 0 < α) (u : unitInterval) : AlphaCmAnnealedConsensusConjecture hxMin hα u ↔
      ∃ c > 0, Tendsto
        (fun n : ℕ ↦ (∫ G, expectedLocalConsensusTime G u ∂alphaCmMeasure hxMin hα n) /
          ((Real.log (n : ℝ)) ^ consensusLogExp α * (n : ℝ) ^ consensusSizeExp α)) atTop (𝓝 c) :=
  Iff.rfl

/-- **Quenched $\alpha$-CM consensus-time scaling conjecture** (predicted in Section III.A.1 for
$\alpha > 2$). -/
def AlphaCmQuenchedConsensusConjecture {xMin α : ℝ} (hxMin : 0 < xMin) (hα : 0 < α)
    (u : unitInterval) : Prop :=
  ∃ c > 0, ∀ ε > 0, WithHighProbability (fun n ↦ alphaCmMeasure hxMin hα n)
    (fun n ↦ {G : DirectedMultigraph (Fin n) |
      G.IsStronglyConnected ∧ G.HasPosOutDeg ∧
      |expectedConsensusTime G u /
        ((Real.log (n : ℝ)) ^ consensusLogExp α * (n : ℝ) ^ consensusSizeExp α) - c| < ε})

theorem alphaCmQuenchedConsensusConjecture_def {xMin α : ℝ} (hxMin : 0 < xMin) (hα : 0 < α)
    (u : unitInterval) : AlphaCmQuenchedConsensusConjecture hxMin hα u =
      ∃ c > 0, ∀ ε > 0, WithHighProbability (fun n ↦ alphaCmMeasure hxMin hα n)
        (fun n ↦ {G : DirectedMultigraph (Fin n) |
          G.IsStronglyConnected ∧ G.HasPosOutDeg ∧
          |expectedConsensusTime G u /
            ((Real.log (n : ℝ)) ^ consensusLogExp α * (n : ℝ) ^ consensusSizeExp α) - c| < ε}) :=
  rfl

@[simp, grind =] theorem alphaCmQuenchedConsensusConjecture_iff {xMin α : ℝ} (hxMin : 0 < xMin)
    (hα : 0 < α) (u : unitInterval) : AlphaCmQuenchedConsensusConjecture hxMin hα u ↔
      ∃ c > 0, ∀ ε > 0, WithHighProbability (fun n ↦ alphaCmMeasure hxMin hα n)
        (fun n ↦ {G : DirectedMultigraph (Fin n) |
          G.IsStronglyConnected ∧ G.HasPosOutDeg ∧
          |expectedConsensusTime G u /
            ((Real.log (n : ℝ)) ^ consensusLogExp α * (n : ℝ) ^ consensusSizeExp α) - c| < ε}) :=
  Iff.rfl

/-- For $\alpha > 2$, `AlphaCmQuenchedConsensusConjecture` reduces to linear scaling in $n$. -/
theorem alphaCmQuenchedConsensusConjecture_iff_linear_of_two_lt {xMin α : ℝ} (hxMin : 0 < xMin)
    (hα2 : 2 < α) (u : unitInterval) :
    AlphaCmQuenchedConsensusConjecture hxMin (zero_lt_two.trans hα2) u ↔
      ∃ c > 0, ∀ ε > 0,
        WithHighProbability (fun n ↦ alphaCmMeasure hxMin (zero_lt_two.trans hα2) n)
          (fun n ↦ {G : DirectedMultigraph (Fin n) |
            G.IsStronglyConnected ∧ G.HasPosOutDeg ∧
            |expectedConsensusTime G u / (n : ℝ) - c| < ε}) := by
  simp only [AlphaCmQuenchedConsensusConjecture, consensusLogExp_of_two_lt hα2,
    consensusSizeExp_of_two_le hα2.le, Real.rpow_zero, Real.rpow_one, one_mul]

/-- **General DCM expected consensus-time conjecture** (literal additive display
`\label{eq: conjecture genereal expected consensus}`). -/
def DcmConsensusConjecture (dOut dIn : ∀ n : ℕ, Fin n → ℕ)
    (hgraph : ∀ n : ℕ, IsGraphicalBiDegree (dOut n) (dIn n)) (u : unitInterval) : Prop :=
  ∀ ε > 0, WithHighProbability (fun n ↦ dcmGraphMeasure (hgraph n))
    (fun n ↦ {G : DirectedMultigraph (Fin n) |
      G.IsStronglyConnected ∧ G.HasPosOutDeg ∧
      |expectedConsensusTime G u -
        voterEntropy (u : ℝ) * dcmTheta (dOut n) (dIn n) * (n : ℝ)| < ε})

theorem dcmConsensusConjecture_def (dOut dIn : ∀ n : ℕ, Fin n → ℕ)
    (hgraph : ∀ n : ℕ, IsGraphicalBiDegree (dOut n) (dIn n)) (u : unitInterval) :
    DcmConsensusConjecture dOut dIn hgraph u =
      ∀ ε > 0, WithHighProbability (fun n ↦ dcmGraphMeasure (hgraph n))
        (fun n ↦ {G : DirectedMultigraph (Fin n) |
          G.IsStronglyConnected ∧ G.HasPosOutDeg ∧
          |expectedConsensusTime G u -
            voterEntropy (u : ℝ) * dcmTheta (dOut n) (dIn n) * (n : ℝ)| < ε}) := rfl

@[simp, grind =] theorem dcmConsensusConjecture_iff (dOut dIn : ∀ n : ℕ, Fin n → ℕ)
    (hgraph : ∀ n : ℕ, IsGraphicalBiDegree (dOut n) (dIn n)) (u : unitInterval) :
    DcmConsensusConjecture dOut dIn hgraph u ↔
      ∀ ε > 0, WithHighProbability (fun n ↦ dcmGraphMeasure (hgraph n))
        (fun n ↦ {G : DirectedMultigraph (Fin n) |
          G.IsStronglyConnected ∧ G.HasPosOutDeg ∧
          |expectedConsensusTime G u -
            voterEntropy (u : ℝ) * dcmTheta (dOut n) (dIn n) * (n : ℝ)| < ε}) := Iff.rfl

/-- **General DCM relative consensus-time conjecture** (first-order asymptotic ratio
`\label{DigraphsForm}`, $\mathbf{E}_u[\tau^u_{\mathrm{cons}}] \sim \vartheta_n H(u) n$). -/
def DcmRelativeConsensusConjecture (dOut dIn : ∀ n : ℕ, Fin n → ℕ)
    (hgraph : ∀ n : ℕ, IsGraphicalBiDegree (dOut n) (dIn n)) (u : unitInterval) : Prop :=
  ∀ ε > 0, WithHighProbability (fun n ↦ dcmGraphMeasure (hgraph n))
    (fun n ↦ {G : DirectedMultigraph (Fin n) |
      G.IsStronglyConnected ∧ G.HasPosOutDeg ∧
      |expectedConsensusTime G u /
        (voterEntropy (u : ℝ) * dcmTheta (dOut n) (dIn n) * (n : ℝ)) - 1| < ε})

theorem dcmRelativeConsensusConjecture_def (dOut dIn : ∀ n : ℕ, Fin n → ℕ)
    (hgraph : ∀ n : ℕ, IsGraphicalBiDegree (dOut n) (dIn n)) (u : unitInterval) :
    DcmRelativeConsensusConjecture dOut dIn hgraph u =
      ∀ ε > 0, WithHighProbability (fun n ↦ dcmGraphMeasure (hgraph n))
        (fun n ↦ {G : DirectedMultigraph (Fin n) |
          G.IsStronglyConnected ∧ G.HasPosOutDeg ∧
          |expectedConsensusTime G u /
            (voterEntropy (u : ℝ) * dcmTheta (dOut n) (dIn n) * (n : ℝ)) - 1| < ε}) := rfl

@[simp, grind =] theorem dcmRelativeConsensusConjecture_iff (dOut dIn : ∀ n : ℕ, Fin n → ℕ)
    (hgraph : ∀ n : ℕ, IsGraphicalBiDegree (dOut n) (dIn n)) (u : unitInterval) :
    DcmRelativeConsensusConjecture dOut dIn hgraph u ↔
      ∀ ε > 0, WithHighProbability (fun n ↦ dcmGraphMeasure (hgraph n))
        (fun n ↦ {G : DirectedMultigraph (Fin n) |
          G.IsStronglyConnected ∧ G.HasPosOutDeg ∧
          |expectedConsensusTime G u /
            (voterEntropy (u : ℝ) * dcmTheta (dOut n) (dIn n) * (n : ℝ)) - 1| < ε}) := Iff.rfl

/-- Whenever $\vartheta_n n \ge c > 0$ eventually and $u \in (0, 1)$, `DcmConsensusConjecture`
implies `DcmRelativeConsensusConjecture`. -/
theorem DcmConsensusConjecture.to_relative {dOut dIn : ∀ n : ℕ, Fin n → ℕ}
    {hgraph : ∀ n : ℕ, IsGraphicalBiDegree (dOut n) (dIn n)} {u : unitInterval}
    (hu : (u : ℝ) ∈ Set.Ioo 0 1) {c : ℝ} (hc : 0 < c)
    (hlo : ∀ᶠ n : ℕ in atTop, c ≤ dcmTheta (dOut n) (dIn n) * (n : ℝ))
    (habs : DcmConsensusConjecture dOut dIn hgraph u) :
    DcmRelativeConsensusConjecture dOut dIn hgraph u := by
  intro ε hε
  have hH : 0 < voterEntropy (u : ℝ) := voterEntropy_pos hu
  refine WithHighProbability.mono (Eventually.of_forall fun _ ↦ inferInstance)
    (habs (ε * (voterEntropy (u : ℝ) * c)) (by positivity))
    (hlo.mono fun n hn G ⟨hsc, hp, hG⟩ ↦ ⟨hsc, hp, ?_⟩)
  set S := voterEntropy (u : ℝ) * dcmTheta (dOut n) (dIn n) * (n : ℝ)
  have hS_ge : voterEntropy (u : ℝ) * c ≤ S := by
    rw [show S = voterEntropy (u : ℝ) * (dcmTheta (dOut n) (dIn n) * (n : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left hn hH.le
  have hS_pos : 0 < S := lt_of_lt_of_le (mul_pos hH hc) hS_ge
  rw [show expectedConsensusTime G u / S - 1 = (expectedConsensusTime G u - S) / S by
    field_simp [hS_pos.ne'], abs_div, abs_of_pos hS_pos, div_lt_iff₀ hS_pos]
  exact lt_of_lt_of_le hG (mul_le_mul_of_nonneg_left hS_ge hε.le)

private theorem eventually_nonempty_of_withHighProbability {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {E : ∀ n, Set (Ω n)}
    (h : WithHighProbability P E) : ∀ᶠ n : ℕ in atTop, (E n).Nonempty :=
  (h.eventually (Ioi_mem_nhds zero_lt_one)).mono fun n hn ↦ by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hn
    exact lt_irrefl 0 hn

/-- **Coupon-collector obstruction to bounded-scale additive DCM consensus** (`0 < α < 1` regime):
for any interior initial density $u \in (0, 1)$, if $\vartheta_n n = O(1)$ as $n \to \infty$, then
`DcmConsensusConjecture dOut dIn hgraph u` cannot hold (since strongly connected networks on
`Fin n` satisfy $\mathbf{E}_u[\tau^u_{\mathrm{cons}}] \to +\infty$). -/
theorem not_dcmConsensusConjecture_of_isBigO_one {dOut dIn : ∀ n : ℕ, Fin n → ℕ}
    {hgraph : ∀ n : ℕ, IsGraphicalBiDegree (dOut n) (dIn n)} {u : unitInterval}
    (hu0 : (u : ℝ) ≠ 0) (hu1 : (u : ℝ) ≠ 1)
    (hbdd : (fun n : ℕ ↦ dcmTheta (dOut n) (dIn n) * (n : ℝ)) =O[atTop] fun _ : ℕ ↦ (1 : ℝ)) :
    ¬ DcmConsensusConjecture dOut dIn hgraph u := by
  intro habs
  obtain ⟨M, hM⟩ := hbdd.bound
  have hne := eventually_nonempty_of_withHighProbability (habs 1 zero_lt_one)
  classical
  let E (n : ℕ) : Set (DirectedMultigraph (Fin n)) :=
    {G | G.IsStronglyConnected ∧ G.HasPosOutDeg ∧
      |expectedConsensusTime G u -
        voterEntropy (u : ℝ) * dcmTheta (dOut n) (dIn n) * (n : ℝ)| < 1}
  let G (n : ℕ) : DirectedMultigraph (Fin n) :=
    if h : (E n).Nonempty then h.some else ⟨fun _ _ ↦ 0⟩
  have hmem : ∀ᶠ n : ℕ in atTop, G n ∈ E n :=
    hne.mono fun n hn ↦ by dsimp only [G]; split_ifs with h; exacts [h.some_mem, absurd hn h]
  have hconn : ∀ᶠ n : ℕ in atTop, (G n).IsStronglyConnected := hmem.mono fun _ h ↦ h.1
  have hpos : ∀ᶠ n : ℕ in atTop, (G n).HasPosOutDeg := hmem.mono fun _ h ↦ h.2.1
  have hO : (fun n : ℕ ↦ expectedConsensusTime (G n) u) =O[atTop] fun _ : ℕ ↦ (1 : ℝ) := by
    refine Asymptotics.isBigO_iff.mpr ⟨voterEntropy (u : ℝ) * max 0 M + 1, ?_⟩
    filter_upwards [hmem, hM] with n ⟨_, _, hdist⟩ hnM
    rw [Real.norm_of_nonneg (expectedConsensusTime_nonneg (G n) u), norm_one, mul_one]
    rw [Real.norm_eq_abs, norm_one, mul_one] at hnM
    have hH_nn : 0 ≤ voterEntropy (u : ℝ) := voterEntropy_nonneg u.2
    have hS_le : voterEntropy (u : ℝ) * dcmTheta (dOut n) (dIn n) * (n : ℝ) ≤
        voterEntropy (u : ℝ) * max 0 M := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hnM.trans (le_max_right 0 M))) hH_nn
    linarith [(abs_lt.mp hdist).2]
  exact not_isBigO_one_expectedConsensusTime_of_isStronglyConnected hconn hpos hu0 hu1 hO

/-- **Coupon-collector obstruction to bounded-scale relative DCM consensus** (`0 < α < 1` regime):
for any interior initial density $u \in (0, 1)$, if $\vartheta_n n = O(1)$ as $n \to \infty$, then
`DcmRelativeConsensusConjecture dOut dIn hgraph u` cannot hold. -/
theorem not_dcmRelativeConsensusConjecture_of_isBigO_one {dOut dIn : ∀ n : ℕ, Fin n → ℕ}
    {hgraph : ∀ n : ℕ, IsGraphicalBiDegree (dOut n) (dIn n)} {u : unitInterval}
    (hu0 : (u : ℝ) ≠ 0) (hu1 : (u : ℝ) ≠ 1)
    (hbdd : (fun n : ℕ ↦ dcmTheta (dOut n) (dIn n) * (n : ℝ)) =O[atTop] fun _ : ℕ ↦ (1 : ℝ)) :
    ¬ DcmRelativeConsensusConjecture dOut dIn hgraph u := by
  intro hrel
  obtain ⟨M, hM⟩ := hbdd.bound
  have hne := eventually_nonempty_of_withHighProbability (hrel (1 / 2) (by norm_num))
  classical
  let E (n : ℕ) : Set (DirectedMultigraph (Fin n)) :=
    {G | G.IsStronglyConnected ∧ G.HasPosOutDeg ∧
      |expectedConsensusTime G u /
        (voterEntropy (u : ℝ) * dcmTheta (dOut n) (dIn n) * (n : ℝ)) - 1| < 1 / 2}
  let G (n : ℕ) : DirectedMultigraph (Fin n) :=
    if h : (E n).Nonempty then h.some else ⟨fun _ _ ↦ 0⟩
  have hmem : ∀ᶠ n : ℕ in atTop, G n ∈ E n :=
    hne.mono fun n hn ↦ by dsimp only [G]; split_ifs with h; exacts [h.some_mem, absurd hn h]
  have hconn : ∀ᶠ n : ℕ in atTop, (G n).IsStronglyConnected := hmem.mono fun _ h ↦ h.1
  have hpos : ∀ᶠ n : ℕ in atTop, (G n).HasPosOutDeg := hmem.mono fun _ h ↦ h.2.1
  have hO : (fun n : ℕ ↦ expectedConsensusTime (G n) u) =O[atTop] fun _ : ℕ ↦ (1 : ℝ) := by
    refine Asymptotics.isBigO_iff.mpr ⟨2 * voterEntropy (u : ℝ) * max 0 M, ?_⟩
    filter_upwards [hmem, hM] with n ⟨_, _, hdist⟩ hnM
    rw [Real.norm_of_nonneg (expectedConsensusTime_nonneg (G n) u), norm_one, mul_one]
    rw [Real.norm_eq_abs, norm_one, mul_one] at hnM
    set S := voterEntropy (u : ℝ) * dcmTheta (dOut n) (dIn n) * (n : ℝ)
    have hH_nn : 0 ≤ voterEntropy (u : ℝ) := voterEntropy_nonneg u.2
    have hquot_gt : 1 / 2 < expectedConsensusTime (G n) u / S := by linarith [(abs_lt.mp hdist).1]
    have hquot_lt : expectedConsensusTime (G n) u / S < 3 / 2 := by linarith [(abs_lt.mp hdist).2]
    have hE_nn : 0 ≤ expectedConsensusTime (G n) u := expectedConsensusTime_nonneg (G n) u
    have hS_pos : 0 < S := by
      by_contra hS_le
      push Not at hS_le
      linarith [div_nonpos_of_nonneg_of_nonpos hE_nn hS_le]
    have hE_lt : expectedConsensusTime (G n) u < (3 / 2) * S := (div_lt_iff₀ hS_pos).mp hquot_lt
    have hS_le : S ≤ voterEntropy (u : ℝ) * max 0 M := by
      rw [show S = voterEntropy (u : ℝ) * (dcmTheta (dOut n) (dIn n) * (n : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hnM.trans (le_max_right 0 M))) hH_nn
    nlinarith
  exact not_isBigO_one_expectedConsensusTime_of_isStronglyConnected hconn hpos hu0 hu1 hO

/-- **$\alpha$-DCM expected consensus-time conjecture** (additive error form). -/
def AlphaDcmConsensusConjecture {xMin α : ℝ} (hxMin : 0 < xMin) (hα : 0 < α)
    (u : unitInterval) : Prop :=
  ∀ ε > 0, WithHighProbability (fun n ↦ alphaDcmMeasure hxMin hα n)
    (fun n ↦ {G : DirectedMultigraph (Fin n) |
      G.IsStronglyConnected ∧ G.HasPosOutDeg ∧
      |expectedConsensusTime G u - voterEntropy (u : ℝ) * dcmTheta G.outDeg G.inDeg * (n : ℝ)| < ε})

theorem alphaDcmConsensusConjecture_def {xMin α : ℝ} (hxMin : 0 < xMin) (hα : 0 < α)
    (u : unitInterval) : AlphaDcmConsensusConjecture hxMin hα u =
      ∀ ε > 0, WithHighProbability (fun n ↦ alphaDcmMeasure hxMin hα n)
        (fun n ↦ {G : DirectedMultigraph (Fin n) |
          G.IsStronglyConnected ∧ G.HasPosOutDeg ∧
          |expectedConsensusTime G u -
            voterEntropy (u : ℝ) * dcmTheta G.outDeg G.inDeg * (n : ℝ)| < ε}) := rfl

@[simp, grind =] theorem alphaDcmConsensusConjecture_iff {xMin α : ℝ} (hxMin : 0 < xMin)
    (hα : 0 < α) (u : unitInterval) : AlphaDcmConsensusConjecture hxMin hα u ↔
      ∀ ε > 0, WithHighProbability (fun n ↦ alphaDcmMeasure hxMin hα n)
        (fun n ↦ {G : DirectedMultigraph (Fin n) |
          G.IsStronglyConnected ∧ G.HasPosOutDeg ∧
          |expectedConsensusTime G u -
            voterEntropy (u : ℝ) * dcmTheta G.outDeg G.inDeg * (n : ℝ)| < ε}) := Iff.rfl

/-- **$\alpha$-DCM relative consensus-time conjecture** (first-order asymptotic ratio
`\label{DigraphsForm}`). -/
def AlphaDcmRelativeConsensusConjecture {xMin α : ℝ} (hxMin : 0 < xMin) (hα : 0 < α)
    (u : unitInterval) : Prop :=
  ∀ ε > 0, WithHighProbability (fun n ↦ alphaDcmMeasure hxMin hα n)
    (fun n ↦ {G : DirectedMultigraph (Fin n) |
      G.IsStronglyConnected ∧ G.HasPosOutDeg ∧
      |expectedConsensusTime G u /
        (voterEntropy (u : ℝ) * dcmTheta G.outDeg G.inDeg * (n : ℝ)) - 1| < ε})

theorem alphaDcmRelativeConsensusConjecture_def {xMin α : ℝ} (hxMin : 0 < xMin) (hα : 0 < α)
    (u : unitInterval) : AlphaDcmRelativeConsensusConjecture hxMin hα u =
      ∀ ε > 0, WithHighProbability (fun n ↦ alphaDcmMeasure hxMin hα n)
        (fun n ↦ {G : DirectedMultigraph (Fin n) |
          G.IsStronglyConnected ∧ G.HasPosOutDeg ∧
          |expectedConsensusTime G u /
            (voterEntropy (u : ℝ) * dcmTheta G.outDeg G.inDeg * (n : ℝ)) - 1| < ε}) := rfl

@[simp, grind =] theorem alphaDcmRelativeConsensusConjecture_iff {xMin α : ℝ} (hxMin : 0 < xMin)
    (hα : 0 < α) (u : unitInterval) : AlphaDcmRelativeConsensusConjecture hxMin hα u ↔
      ∀ ε > 0, WithHighProbability (fun n ↦ alphaDcmMeasure hxMin hα n)
        (fun n ↦ {G : DirectedMultigraph (Fin n) |
          G.IsStronglyConnected ∧ G.HasPosOutDeg ∧
          |expectedConsensusTime G u /
            (voterEntropy (u : ℝ) * dcmTheta G.outDeg G.inDeg * (n : ℝ)) - 1| < ε}) := Iff.rfl

/-- **Disconnected undirected LCC local-consensus scaling conjecture** (`main.tex` line 1274). -/
def LccConsensusConjecture (d : ∀ n : ℕ, Fin n → ℕ)
    (heven : ∀ n : ℕ, Even (degreeSequenceSum (d n))) (u : unitInterval) : Prop :=
  ∃ c > 0, ∃ C > 0, WithHighProbability (fun n ↦ cmGraphMeasure (heven n))
    (fun n ↦ {G : DirectedMultigraph (Fin n) |
      IntegrableOn (localConsensusSurvival G u) (Set.Ioi 0) ∧
      ∃ S : Finset (Fin n), G.IsLargestWeakComponent S ∧
        c * localSoodRednerScale (u : ℝ) (d n) S ≤ expectedLocalConsensusTime G u ∧
        expectedLocalConsensusTime G u ≤ C * localSoodRednerScale (u : ℝ) (d n) S})

theorem lccConsensusConjecture_def (d : ∀ n : ℕ, Fin n → ℕ)
    (heven : ∀ n : ℕ, Even (degreeSequenceSum (d n))) (u : unitInterval) :
    LccConsensusConjecture d heven u =
      ∃ c > 0, ∃ C > 0, WithHighProbability (fun n ↦ cmGraphMeasure (heven n))
        (fun n ↦ {G : DirectedMultigraph (Fin n) |
          IntegrableOn (localConsensusSurvival G u) (Set.Ioi 0) ∧
          ∃ S : Finset (Fin n), G.IsLargestWeakComponent S ∧
            c * localSoodRednerScale (u : ℝ) (d n) S ≤ expectedLocalConsensusTime G u ∧
            expectedLocalConsensusTime G u ≤ C * localSoodRednerScale (u : ℝ) (d n) S}) := rfl

@[simp, grind =] theorem lccConsensusConjecture_iff (d : ∀ n : ℕ, Fin n → ℕ)
    (heven : ∀ n : ℕ, Even (degreeSequenceSum (d n))) (u : unitInterval) :
    LccConsensusConjecture d heven u ↔
      ∃ c > 0, ∃ C > 0, WithHighProbability (fun n ↦ cmGraphMeasure (heven n))
        (fun n ↦ {G : DirectedMultigraph (Fin n) |
          IntegrableOn (localConsensusSurvival G u) (Set.Ioi 0) ∧
          ∃ S : Finset (Fin n), G.IsLargestWeakComponent S ∧
            c * localSoodRednerScale (u : ℝ) (d n) S ≤ expectedLocalConsensusTime G u ∧
            expectedLocalConsensusTime G u ≤ C * localSoodRednerScale (u : ℝ) (d n) S}) := Iff.rfl

/-- **Disconnected directed LSCC local-consensus conjecture** (additive form, `main.tex` line
1274). -/
def LsccConsensusConjecture (dOut dIn : ∀ n : ℕ, Fin n → ℕ)
    (hgraph : ∀ n : ℕ, IsGraphicalBiDegree (dOut n) (dIn n)) (u : unitInterval) : Prop :=
  ∀ ε > 0, WithHighProbability (fun n ↦ dcmGraphMeasure (hgraph n))
    (fun n ↦ {G : DirectedMultigraph (Fin n) |
      IntegrableOn (localConsensusSurvival G u) (Set.Ioi 0) ∧
      ∃ S : Finset (Fin n), G.IsLargestStrongComponent S ∧
        |expectedLocalConsensusTime G u -
          voterEntropy (u : ℝ) * localDcmTheta (dOut n) (dIn n) S * (S.card : ℝ)| < ε})

theorem lsccConsensusConjecture_def (dOut dIn : ∀ n : ℕ, Fin n → ℕ)
    (hgraph : ∀ n : ℕ, IsGraphicalBiDegree (dOut n) (dIn n)) (u : unitInterval) :
    LsccConsensusConjecture dOut dIn hgraph u =
      ∀ ε > 0, WithHighProbability (fun n ↦ dcmGraphMeasure (hgraph n))
        (fun n ↦ {G : DirectedMultigraph (Fin n) |
          IntegrableOn (localConsensusSurvival G u) (Set.Ioi 0) ∧
          ∃ S : Finset (Fin n), G.IsLargestStrongComponent S ∧
            |expectedLocalConsensusTime G u -
              voterEntropy (u : ℝ) * localDcmTheta (dOut n) (dIn n) S * (S.card : ℝ)| < ε}) := rfl

@[simp, grind =] theorem lsccConsensusConjecture_iff (dOut dIn : ∀ n : ℕ, Fin n → ℕ)
    (hgraph : ∀ n : ℕ, IsGraphicalBiDegree (dOut n) (dIn n)) (u : unitInterval) :
    LsccConsensusConjecture dOut dIn hgraph u ↔
      ∀ ε > 0, WithHighProbability (fun n ↦ dcmGraphMeasure (hgraph n))
        (fun n ↦ {G : DirectedMultigraph (Fin n) |
          IntegrableOn (localConsensusSurvival G u) (Set.Ioi 0) ∧
          ∃ S : Finset (Fin n), G.IsLargestStrongComponent S ∧
            |expectedLocalConsensusTime G u -
              voterEntropy (u : ℝ) * localDcmTheta (dOut n) (dIn n) S * (S.card : ℝ)| < ε}) :=
  Iff.rfl

/-- **Disconnected directed LSCC relative local-consensus conjecture** (first-order ratio form). -/
def LsccRelativeConsensusConjecture (dOut dIn : ∀ n : ℕ, Fin n → ℕ)
    (hgraph : ∀ n : ℕ, IsGraphicalBiDegree (dOut n) (dIn n)) (u : unitInterval) : Prop :=
  ∀ ε > 0, WithHighProbability (fun n ↦ dcmGraphMeasure (hgraph n))
    (fun n ↦ {G : DirectedMultigraph (Fin n) |
      IntegrableOn (localConsensusSurvival G u) (Set.Ioi 0) ∧
      ∃ S : Finset (Fin n), G.IsLargestStrongComponent S ∧
        |expectedLocalConsensusTime G u /
          (voterEntropy (u : ℝ) * localDcmTheta (dOut n) (dIn n) S * (S.card : ℝ)) - 1| < ε})

theorem lsccRelativeConsensusConjecture_def (dOut dIn : ∀ n : ℕ, Fin n → ℕ)
    (hgraph : ∀ n : ℕ, IsGraphicalBiDegree (dOut n) (dIn n)) (u : unitInterval) :
    LsccRelativeConsensusConjecture dOut dIn hgraph u =
      ∀ ε > 0, WithHighProbability (fun n ↦ dcmGraphMeasure (hgraph n))
        (fun n ↦ {G : DirectedMultigraph (Fin n) |
          IntegrableOn (localConsensusSurvival G u) (Set.Ioi 0) ∧
          ∃ S : Finset (Fin n), G.IsLargestStrongComponent S ∧
            |expectedLocalConsensusTime G u /
              (voterEntropy (u : ℝ) * localDcmTheta (dOut n) (dIn n) S * (S.card : ℝ)) - 1| < ε}) :=
  rfl

@[simp, grind =] theorem lsccRelativeConsensusConjecture_iff (dOut dIn : ∀ n : ℕ, Fin n → ℕ)
    (hgraph : ∀ n : ℕ, IsGraphicalBiDegree (dOut n) (dIn n)) (u : unitInterval) :
    LsccRelativeConsensusConjecture dOut dIn hgraph u ↔
      ∀ ε > 0, WithHighProbability (fun n ↦ dcmGraphMeasure (hgraph n))
        (fun n ↦ {G : DirectedMultigraph (Fin n) |
          IntegrableOn (localConsensusSurvival G u) (Set.Ioi 0) ∧
          ∃ S : Finset (Fin n), G.IsLargestStrongComponent S ∧
            |expectedLocalConsensusTime G u /
              (voterEntropy (u : ℝ) * localDcmTheta (dOut n) (dIn n) S * (S.card : ℝ)) - 1| < ε}) :=
  Iff.rfl

/-- **Consistency of `LsccConsensusConjecture` and `DcmConsensusConjecture` under w.h.p. strong
connectivity and positive out-degrees**. -/
theorem lsccConsensusConjecture_iff_dcmConsensusConjecture_of_whp_stronglyConnected
    {dOut dIn : ∀ n : ℕ, Fin n → ℕ} {hgraph : ∀ n : ℕ, IsGraphicalBiDegree (dOut n) (dIn n)}
    (hconn : WithHighProbability (fun n ↦ dcmGraphMeasure (hgraph n))
      (fun n ↦ {G : DirectedMultigraph (Fin n) | G.IsStronglyConnected ∧ G.HasPosOutDeg}))
    (u : unitInterval) :
    LsccConsensusConjecture dOut dIn hgraph u ↔ DcmConsensusConjecture dOut dIn hgraph u := by
  have hprob : ∀ᶠ n : ℕ in atTop, IsProbabilityMeasure (dcmGraphMeasure (hgraph n)) :=
    Eventually.of_forall fun _ ↦ inferInstance
  have hmeas : ∀ E : ∀ n : ℕ, Set (DirectedMultigraph (Fin n)), ∀ᶠ n : ℕ in atTop,
      MeasurableSet (E n) := fun _ ↦ Eventually.of_forall fun _ ↦ MeasurableSet.of_discrete
  refine ⟨fun hlscc ε hε ↦ ?_, fun hdcm ε hε ↦ ?_⟩
  · refine WithHighProbability.mono hprob ((hlscc ε hε).inter hprob (hmeas _) (hmeas _) hconn)
      ((eventually_gt_atTop 0).mono fun n hn G ⟨⟨_, S, hS, hdiff⟩, hsc, hp⟩ ↦ ⟨hsc, hp, ?_⟩)
    have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain rfl := (G.isLargestStrongComponent_iff_eq_univ_of_isStronglyConnected hsc S).mp hS
    simpa [expectedLocalConsensusTime_eq_of_isStronglyConnected hsc, localDcmTheta_univ] using hdiff
  · refine WithHighProbability.mono hprob ((hdcm ε hε).inter hprob (hmeas _) (hmeas _) hconn)
      ((eventually_gt_atTop 0).mono fun n hn G ⟨⟨hsc, hp, hdiff⟩, _⟩ ↦ ?_)
    have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hint : IntegrableOn (localConsensusSurvival G u) (Set.Ioi 0) := by
      have heq : localConsensusSurvival G u = consensusSurvival G u := funext fun t ↦ by
        simp [localConsensusSurvival_def, consensusSurvival_def, localConsensusSurvivalFrom_def,
          consensusSurvivalFrom_def, nonLocalConsensusInd_eq_of_isWeaklyConnected
            hsc.isWeaklyConnected]
      rw [heq]; exact integrableOn_consensusSurvival hsc hp u
    exact ⟨hint, Finset.univ,
      (G.isLargestStrongComponent_iff_eq_univ_of_isStronglyConnected hsc Finset.univ).mpr rfl,
      by simpa [expectedLocalConsensusTime_eq_of_isStronglyConnected hsc, localDcmTheta_univ]
        using hdiff⟩

/-- **DCM stationary meeting-time conjecture**:
$m_\pi(G_n) / (n\,\vartheta_n / 2) \to 1$ in probability under `dcmGraphMeasure`. -/
def DcmMeetingTimeConjecture (dOut dIn : ∀ n : ℕ, Fin n → ℕ)
    (hgraph : ∀ n : ℕ, IsGraphicalBiDegree (dOut n) (dIn n)) : Prop :=
  ∀ ε > 0, WithHighProbability (fun n ↦ dcmGraphMeasure (hgraph n))
    (fun n ↦ {G : DirectedMultigraph (Fin n) |
      G.IsStronglyConnected ∧ G.HasPosOutDeg ∧
      |stationaryMeetingTime G / ((n : ℝ) * dcmTheta (dOut n) (dIn n) / 2) - 1| < ε})

theorem dcmMeetingTimeConjecture_def (dOut dIn : ∀ n : ℕ, Fin n → ℕ)
    (hgraph : ∀ n : ℕ, IsGraphicalBiDegree (dOut n) (dIn n)) :
    DcmMeetingTimeConjecture dOut dIn hgraph =
      ∀ ε > 0, WithHighProbability (fun n ↦ dcmGraphMeasure (hgraph n))
        (fun n ↦ {G : DirectedMultigraph (Fin n) |
          G.IsStronglyConnected ∧ G.HasPosOutDeg ∧
          |stationaryMeetingTime G / ((n : ℝ) * dcmTheta (dOut n) (dIn n) / 2) - 1| < ε}) := rfl

@[simp, grind =] theorem dcmMeetingTimeConjecture_iff (dOut dIn : ∀ n : ℕ, Fin n → ℕ)
    (hgraph : ∀ n : ℕ, IsGraphicalBiDegree (dOut n) (dIn n)) :
    DcmMeetingTimeConjecture dOut dIn hgraph ↔
      ∀ ε > 0, WithHighProbability (fun n ↦ dcmGraphMeasure (hgraph n))
        (fun n ↦ {G : DirectedMultigraph (Fin n) |
          G.IsStronglyConnected ∧ G.HasPosOutDeg ∧
          |stationaryMeetingTime G / ((n : ℝ) * dcmTheta (dOut n) (dIn n) / 2) - 1| < ε}) := Iff.rfl

/-- **DCM effective Wright--Fisher diffusion parameter conjecture** (Section VI, `\label{eq:chi}`
and `\label{eq: chi DCM}` with repaired factor $2$):
$2\,m_\pi(G_n)\,\pi_\Delta(G_n)\,\chi_n \to 1$ in probability under `dcmGraphMeasure`, where
$\chi_n = \mathrm{dcmChi}\,(d^+_n)\,(d^-_n)$. -/
def DcmEffectiveDiffusionConjecture (dOut dIn : ∀ n : ℕ, Fin n → ℕ)
    (hgraph : ∀ n : ℕ, IsGraphicalBiDegree (dOut n) (dIn n)) : Prop :=
  ∀ ε > 0, WithHighProbability (fun n ↦ dcmGraphMeasure (hgraph n))
    (fun n ↦ {G : DirectedMultigraph (Fin n) |
      G.IsStronglyConnected ∧ G.HasPosOutDeg ∧
      |2 * stationaryMeetingTime G * G.diagStationaryMass *
        dcmChi (dOut n) (dIn n) - 1| < ε})

theorem dcmEffectiveDiffusionConjecture_def (dOut dIn : ∀ n : ℕ, Fin n → ℕ)
    (hgraph : ∀ n : ℕ, IsGraphicalBiDegree (dOut n) (dIn n)) :
    DcmEffectiveDiffusionConjecture dOut dIn hgraph =
      ∀ ε > 0, WithHighProbability (fun n ↦ dcmGraphMeasure (hgraph n))
        (fun n ↦ {G : DirectedMultigraph (Fin n) |
          G.IsStronglyConnected ∧ G.HasPosOutDeg ∧
          |2 * stationaryMeetingTime G * G.diagStationaryMass *
            dcmChi (dOut n) (dIn n) - 1| < ε}) :=
  rfl

@[simp, grind =] theorem dcmEffectiveDiffusionConjecture_iff (dOut dIn : ∀ n : ℕ, Fin n → ℕ)
    (hgraph : ∀ n : ℕ, IsGraphicalBiDegree (dOut n) (dIn n)) :
    DcmEffectiveDiffusionConjecture dOut dIn hgraph ↔
      ∀ ε > 0, WithHighProbability (fun n ↦ dcmGraphMeasure (hgraph n))
        (fun n ↦ {G : DirectedMultigraph (Fin n) |
          G.IsStronglyConnected ∧ G.HasPosOutDeg ∧
          |2 * stationaryMeetingTime G * G.diagStationaryMass *
            dcmChi (dOut n) (dIn n) - 1| < ε}) :=
  Iff.rfl

end EnsembleMeasuresAndConjectures

/-! ### 3. Meeting-Time Implications, Complete-Graph Benchmarks, and Factor-of-2 Witness -/

section ImplicationsAndBenchmarks

/-- **Unconditional deterministic derivation of meeting-time scaling**: if along `G n` we have
$\mathbf{E}_u[\tau^u_{\mathrm{cons}}] / (2 H(u) m_\pi) \to 1$ and
$\mathbf{E}_u[\tau^u_{\mathrm{cons}}] / (H(u) \vartheta_n |V_n|) \to 1$, then
$m_\pi / (|V_n| \vartheta_n / 2) \to 1$. -/
theorem tendsto_meeting_div_theta_of_consensus {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {G : ∀ n : ℕ, DirectedMultigraph (V n)} {u : unitInterval}
    (hmeet : Tendsto (fun n : ℕ ↦ expectedConsensusTime (G n) u /
      (2 * voterEntropy (u : ℝ) * stationaryMeetingTime (G n))) atTop (𝓝 1))
    (hcons : Tendsto (fun n : ℕ ↦ expectedConsensusTime (G n) u /
      (voterEntropy (u : ℝ) * dcmTheta (G n).outDeg (G n).inDeg *
        (Fintype.card (V n) : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ ↦ stationaryMeetingTime (G n) /
      ((Fintype.card (V n) : ℝ) * dcmTheta (G n).outDeg (G n).inDeg / 2)) atTop (𝓝 1) := by
  have hq := hcons.div hmeet one_ne_zero; rw [div_one] at hq
  refine hq.congr' ?_
  filter_upwards [hmeet.eventually_ne one_ne_zero, hcons.eventually_ne one_ne_zero] with n hm hc
  dsimp only [Pi.div_apply]
  have hE : expectedConsensusTime (G n) u ≠ 0 := fun h0 ↦ hm (by simp [h0])
  have hH : voterEntropy (u : ℝ) ≠ 0 := fun h0 ↦ hm (by simp [h0])
  have hm_ne : stationaryMeetingTime (G n) ≠ 0 := fun h0 ↦ hm (by simp [h0])
  have hθ : dcmTheta (G n).outDeg (G n).inDeg ≠ 0 := fun h0 ↦ hc (by simp [h0])
  have hN : (Fintype.card (V n) : ℝ) ≠ 0 := fun h0 ↦ hc (by simp [h0])
  field_simp [hE, hH, hm_ne, hθ, hN]

/-- **Unconditional `WithHighProbability` derivation of `DcmMeetingTimeConjecture`** from
`DcmRelativeConsensusConjecture` and mean-field consensus-to-meeting equivalence in probability. -/
theorem DcmRelativeConsensusConjecture.to_meetingTimeConjecture
    {dOut dIn : ∀ n : ℕ, Fin n → ℕ} {hgraph : ∀ n : ℕ, IsGraphicalBiDegree (dOut n) (dIn n)}
    {u : unitInterval}
    (hmf : ∀ ε > 0, WithHighProbability (fun n ↦ dcmGraphMeasure (hgraph n))
      (fun n ↦ {G : DirectedMultigraph (Fin n) | |expectedConsensusTime G u /
        (2 * voterEntropy (u : ℝ) * stationaryMeetingTime G) - 1| < ε}))
    (hcons : DcmRelativeConsensusConjecture dOut dIn hgraph u) :
    DcmMeetingTimeConjecture dOut dIn hgraph := by
  intro ε hε
  set δ := min (1 / 2) (ε / 4)
  have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
  have hprob : ∀ᶠ n : ℕ in atTop, IsProbabilityMeasure (dcmGraphMeasure (hgraph n)) :=
    Eventually.of_forall fun _ ↦ inferInstance
  have hmeas : ∀ E : ∀ n : ℕ, Set (DirectedMultigraph (Fin n)), ∀ᶠ n : ℕ in atTop,
      MeasurableSet (E n) := fun _ ↦ Eventually.of_forall fun _ ↦ MeasurableSet.of_discrete
  refine WithHighProbability.mono hprob ((hcons δ hδ).inter hprob (hmeas _) (hmeas _) (hmf δ hδ))
    (Eventually.of_forall fun n G ⟨⟨hsc, hp, hA⟩, hB⟩ ↦ ⟨hsc, hp, ?_⟩)
  rw [Set.mem_ofPred_eq] at hB
  set A := expectedConsensusTime G u / (voterEntropy (u : ℝ) * dcmTheta (dOut n) (dIn n) * (n : ℝ))
  set B := expectedConsensusTime G u / (2 * voterEntropy (u : ℝ) * stationaryMeetingTime G)
  have hB_gt : 1 / 2 < B := by linarith [(abs_lt.mp hB).1, min_le_left (1 / 2) (ε / 4)]
  have hA_gt : 1 / 2 < A := by linarith [(abs_lt.mp hA).1, min_le_left (1 / 2) (ε / 4)]
  have hB_pos : 0 < B := by linarith
  have hE : expectedConsensusTime G u ≠ 0 := fun h0 ↦ hB_pos.ne' (by simp [B, h0])
  have hH : voterEntropy (u : ℝ) ≠ 0 := fun h0 ↦ hB_pos.ne' (by simp [B, h0])
  have hm : stationaryMeetingTime G ≠ 0 := fun h0 ↦ hB_pos.ne' (by simp [B, h0])
  have hθ : dcmTheta (dOut n) (dIn n) ≠ 0 := fun h0 ↦ (by linarith : A ≠ 0) (by simp [A, h0])
  have hN : (n : ℝ) ≠ 0 := fun h0 ↦ (by linarith : A ≠ 0) (by simp [A, h0])
  rw [show stationaryMeetingTime G / ((n : ℝ) * dcmTheta (dOut n) (dIn n) / 2) - 1 =
      ((A - 1) - (B - 1)) / B by dsimp only [A, B]; field_simp [hE, hH, hm, hθ, hN]; ring,
    abs_div, abs_of_pos hB_pos, div_lt_iff₀ hB_pos]
  have hnum : |(A - 1) - (B - 1)| < 2 * δ := (abs_sub _ _).trans_lt (by linarith)
  have hδ_eps : 4 * δ ≤ ε := by linarith [min_le_right (1 / 2) (ε / 4)]
  nlinarith

private theorem tendsto_dcmTheta_completeDigraph :
    Tendsto (fun n : ℕ ↦ dcmTheta (completeDigraph (n + 3)).outDeg
      (completeDigraph (n + 3)).inDeg) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h1 : Tendsto (fun n : ℕ ↦ Real.sqrt (1 + 1 / ((n : ℝ) + 1))) atTop
      (𝓝 (Real.sqrt (1 + 0))) := (tendsto_const_nhds.add h0).sqrt
  rw [add_zero, Real.sqrt_one] at h1
  refine h1.congr fun n ↦ ?_
  have _ : Nonempty (Fin (n + 3)) := ⟨⟨0, by omega⟩⟩
  rw [dcmTheta_regular (d := n + 2) (by omega)
    (fun x ↦ ⟨by simp, by simp⟩)]
  congr 1; have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  push_cast; rw [show (n : ℝ) + 2 - 1 = (n : ℝ) + 1 by ring]; field_simp [hn1]; ring

private theorem tendsto_dcmChi_completeDigraph :
    Tendsto (fun n : ℕ ↦ dcmChi (completeDigraph (n + 3)).outDeg
      (completeDigraph (n + 3)).inDeg) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h1 : Tendsto (fun n : ℕ ↦ Real.sqrt (1 - 1 / ((n : ℝ) + 2))) atTop
      (𝓝 (Real.sqrt (1 - 0))) := (tendsto_const_nhds.sub h0).sqrt
  rw [sub_zero, Real.sqrt_one] at h1
  refine h1.congr fun n ↦ ?_
  have _ : Nonempty (Fin (n + 3)) := ⟨⟨0, by omega⟩⟩
  rw [dcmChi_regular (d := n + 2) (by omega) (fun x ↦ by simp) (fun x ↦ by simp)]
  congr 1; have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  push_cast; field_simp [hn2]

/-- **Unconditional Complete-Graph Verification of `\eqref{DigraphsForm}`**: for every
$u \in (0, 1)$, along $K_{n+3} = \mathrm{completeDigraph}\,(n + 3)$,
$$\lim_{n \to \infty} \frac{\mathbf{E}_u[\tau^u_{\mathrm{cons}}(K_{n+3})]}
  {H(u)\,\vartheta(K_{n+3})\,(n + 3)} = 1.$$ -/
theorem tendsto_completeDigraph_consensus_div_dcmTheta {u : unitInterval}
    (hu0 : (u : ℝ) ≠ 0) (hu1 : (u : ℝ) ≠ 1) :
    Tendsto (fun n : ℕ ↦ expectedConsensusTime (completeDigraph (n + 3)) u /
      (voterEntropy (u : ℝ) * dcmTheta (completeDigraph (n + 3)).outDeg
        (completeDigraph (n + 3)).inDeg * ((n + 3 : ℕ) : ℝ))) atTop (𝓝 1) := by
  have hH_pos : 0 < voterEntropy (u : ℝ) :=
    voterEntropy_pos ⟨lt_of_le_of_ne u.2.1 (Ne.symm hu0), lt_of_le_of_ne u.2.2 hu1⟩
  have hcons := ((tendsto_expectedConsensusTime_completeDigraph_div u).comp
    (tendsto_add_atTop_nat 3)).div_const (voterEntropy (u : ℝ))
  rw [div_self hH_pos.ne'] at hcons
  have hquot := hcons.div tendsto_dcmTheta_completeDigraph one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr fun n ↦ ?_
  dsimp only [Function.comp_apply, Pi.div_apply]
  have hn3 : ((n + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  have _ : Nonempty (Fin (n + 3)) := ⟨⟨0, by omega⟩⟩
  have hθ_ne : dcmTheta (completeDigraph (n + 3)).outDeg (completeDigraph (n + 3)).inDeg ≠ 0 := by
    rw [dcmTheta_regular (d := n + 2) (by omega) (fun x ↦ ⟨by simp, by simp⟩)]
    exact (Real.sqrt_pos.mpr (div_pos (by positivity) (by push_cast; linarith))).ne'
  field_simp [hH_pos.ne', hn3, hθ_ne]

/-- **Unconditional Complete-Graph Benchmark for `DcmMeetingTimeConjecture` and
`DcmEffectiveDiffusionConjecture`**: along $K_{n+3} = \mathrm{completeDigraph}\,(n + 3)$, both
$m_\pi(K_{n+3}) / ((n + 3)\,\vartheta(K_{n+3}) / 2) \to 1$ and
$2\,m_\pi(K_{n+3})\,\pi_\Delta(K_{n+3})\,\chi(K_{n+3}) \to 1$ as $n \to \infty$. -/
theorem tendsto_completeDigraph_meeting_and_diffusion :
    Tendsto (fun n : ℕ ↦ stationaryMeetingTime (completeDigraph (n + 3)) /
      (((n + 3 : ℕ) : ℝ) * dcmTheta (completeDigraph (n + 3)).outDeg
        (completeDigraph (n + 3)).inDeg / 2)) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ ↦ 2 * stationaryMeetingTime (completeDigraph (n + 3)) *
      (completeDigraph (n + 3)).diagStationaryMass *
      dcmChi (completeDigraph (n + 3)).outDeg (completeDigraph (n + 3)).inDeg)
      atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hsq : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 3)) ^ 2) atTop (𝓝 ((1 - 0) ^ 2)) :=
    (tendsto_const_nhds.sub h0).pow 2
  rw [show ((1 : ℝ) - 0) ^ 2 = 1 by ring] at hsq
  constructor
  · have hlim := hsq.div tendsto_dcmTheta_completeDigraph one_ne_zero
    rw [div_one] at hlim
    refine hlim.congr fun n ↦ ?_
    dsimp only [Pi.div_apply]
    rw [stationaryMeetingTime_completeDigraph (by omega : 2 ≤ n + 3)]
    have hn3 : (n : ℝ) + 3 ≠ 0 := by positivity
    have _ : Nonempty (Fin (n + 3)) := ⟨⟨0, by omega⟩⟩
    have hθ_ne : dcmTheta (completeDigraph (n + 3)).outDeg (completeDigraph (n + 3)).inDeg ≠ 0 := by
      rw [dcmTheta_regular (d := n + 2) (by omega) (fun x ↦ ⟨by simp, by simp⟩)]
      exact (Real.sqrt_pos.mpr (div_pos (by positivity) (by push_cast; linarith))).ne'
    push_cast; field_simp [hn3, hθ_ne]
  · have hlim := hsq.mul tendsto_dcmChi_completeDigraph
    rw [mul_one] at hlim
    refine hlim.congr fun n ↦ ?_
    rw [stationaryMeetingTime_completeDigraph (by omega : 2 ≤ n + 3),
      diagStationaryMass_completeDigraph (by omega : 2 ≤ n + 3)]
    have hn3 : (n : ℝ) + 3 ≠ 0 := by positivity
    push_cast; field_simp [hn3]

/-- **Factor-of-2 Witness for Section VI `\eqref{eq:chi}`**: along $K_{n+3}$, the unscaled product
$m_\pi(K_{n+3})\,\pi_\Delta(K_{n+3})\,\chi(K_{n+3})$ converges to $1 / 2$ (and $m_\pi(K_{n+3}) /
(n + 3) \to 1 / 2$), rather than $1$. -/
theorem tendsto_unscaled_meeting_diag_chi_completeDigraph_half :
    Tendsto (fun n : ℕ ↦ stationaryMeetingTime (completeDigraph (n + 3)) /
      ((n + 3 : ℕ) : ℝ)) atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun n : ℕ ↦ stationaryMeetingTime (completeDigraph (n + 3)) *
      (completeDigraph (n + 3)).diagStationaryMass *
      dcmChi (completeDigraph (n + 3)).outDeg (completeDigraph (n + 3)).inDeg)
      atTop (𝓝 (1 / 2)) := by
  constructor
  · have h := (tendsto_stationaryMeetingTime_completeDigraph_div.comp
      (tendsto_add_atTop_nat 3)).div_const (2 : ℝ)
    refine h.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    have hn3 : ((n + 3 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hn3]
  · have h := tendsto_completeDigraph_meeting_and_diffusion.2.div_const (2 : ℝ)
    refine h.congr fun n ↦ ?_
    ring

/-- **Compiled-Source Counterexample to Unscaled `\eqref{eq:chi}`**: on $K_{n+3}$,
$m_\pi(K_{n+3})\,\pi_\Delta(K_{n+3})\,\chi(K_{n+3})$ does NOT converge to $1$. -/
theorem not_tendsto_unscaled_meeting_diag_chi_completeDigraph_one :
    ¬ Tendsto (fun n : ℕ ↦ stationaryMeetingTime (completeDigraph (n + 3)) *
      (completeDigraph (n + 3)).diagStationaryMass *
      dcmChi (completeDigraph (n + 3)).outDeg (completeDigraph (n + 3)).inDeg)
      atTop (𝓝 1) := fun h1 ↦ by
  have hhalf := tendsto_unscaled_meeting_diag_chi_completeDigraph_half.2
  linarith [tendsto_nhds_unique h1 hhalf]

end ImplicationsAndBenchmarks

end Papers.arxiv_2506_12169

end
