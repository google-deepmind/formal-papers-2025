module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqia Wu, Pengcheng Wu, Yaohua Hu, Shaohua
   Pan, Xiaoqi Yang, "A Globalized Semismooth Newton Method for Prox-regular Optimization
   Problems", arXiv:2509.05765, https://arxiv.org/abs/2509.05765v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05765.AlgorithmDescent

import PaperLib.Optimization.VariationalAnalysis.HighOrderMoreau
import PaperLib.Optimization.VariationalAnalysis.ProxRegularity
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.IntermediateValue

/-!
# Cluster Point Analysis and Asymptotic Regime

This module formalizes Proposition 4.1 of Yuqia Wu, Pengcheng Wu, Yaohua Hu,
Shaohua Pan, and Xiaoqi Yang, *A Globalized Semismooth Newton Method for Prox-regular Optimization
Problems* (`arXiv:2509.05765v1`), under standard Lean axioms.

## Main declarations

- `seqClusterSet_nonempty_of_isBounded`, `isCompact_seqClusterSet_of_isBounded`: nonemptiness and
  compactness of `ω(x⁰)` when `{x^k}` is bounded.
- `mem_seqClusterSet_stationary`, `seqClusterSet_subset_isLStationaryPoint`: every cluster point
  `x* ∈ ω(x⁰)` satisfies `0 ∈ ℛ_γ(x*)` for some `γ ∈ [1 / (L + α), γ̄]` (Proposition 4.1(i)).
- `exists_ball_locallySingleValued_lipschitz_pgResidualStar_of_mem_seqClusterSet`,
  `eventually_m_eq_zero_and_gammaTilde_eq_inv_lTilde`,
  `toReal_compositeObj_eq_and_tendsto_fbeStar_of_mem_seqClusterSet`: local Lipschitzness of
  `ℛ_*` and eventual stabilization `γ̃_k = L̃⁻¹` under `IsClusterProxModulusBounded`
  (Proposition 4.1(ii)–(iii)), and unconditional common limit
  `F(x*) = F̄ = F_*(x*) = lim F_*(x^k)` (Proposition 4.1(iv)).
- `counterexample_prop_supp_modulus_ge_lTilde`: genuine `ℝ¹` `PGSSN` counterexample (chordal
  interpolant of `60 z²` minus `50 z²`) showing Proposition 4.1(ii)–(iii) fail without `r < L̃`.

## Source correspondence

- Proposition 4.1 (`Final_version.tex:617-645`).

## Source clarifications

- Proposition 4.1(ii)–(iii) invokes [Themelis–Stella–Patrinos 2018,
  Theorem 4.7] without requiring the local prox-regularity modulus at `(x*, -∇f(x*))` to be
  strictly less than `L̃` (`HasProxModulusLtAt`, `IsClusterProxModulusBounded`), which is
  necessary by `counterexample_prop_supp_modulus_ge_lTilde`.
-/

public section

namespace Papers.arxiv_2509_05765

open Filter Set VariationalAnalysis
open scoped Topology ENNReal NNReal RealInnerProductSpace

variable {n : ℕ}

section Helpers

/-- A subsequential limit via a strictly monotone index map lies in `seqClusterSet x`. -/
theorem mem_seqClusterSet_of_tendsto_subseq {E : Type*} [TopologicalSpace E]
    {x : ℕ → E} {p : ℕ → ℕ} (hp : StrictMono p) {xStar : E}
    (h : Tendsto (fun j ↦ x (p j)) atTop (𝓝 xStar)) :
    xStar ∈ seqClusterSet x := by
  rw [mem_seqClusterSet_iff, mapClusterPt_iff_frequently]
  intro s hs
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (h.eventually hs)
  exact ⟨p (max J N), (le_max_right J N).trans (hp.id_le (max J N)), hJ (max J N) (le_max_left J N)⟩

/-- Extract a convergent subsequence from `xStar ∈ seqClusterSet x` in a metric space. -/
theorem exists_strictMono_tendsto_of_mem_seqClusterSet
    {E : Type*} [MetricSpace E] {x : ℕ → E} {xStar : E} (hxStar : xStar ∈ seqClusterSet x) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ Tendsto (fun j ↦ x (p j)) atTop (𝓝 xStar) := by
  have hfreq : ∀ ε > (0 : ℝ), ∀ N : ℕ, ∃ k ≥ N, dist (x k) xStar < ε := fun ε hε N ↦ by
    have h := (mapClusterPt_iff_frequently.1 (mem_seqClusterSet_iff.1 hxStar))
      (Metric.ball xStar ε) (Metric.ball_mem_nhds xStar hε)
    obtain ⟨k, hkN, hkb⟩ := (Filter.frequently_atTop.1 h) N
    exact ⟨k, hkN, Metric.mem_ball.1 hkb⟩
  have hstep : ∀ (N : ℕ) (k : ℕ), ∃ m > k, dist (x m) xStar < 1 / (N + 1 : ℝ) := fun N k ↦ by
    obtain ⟨m, hm_ge, hm_dist⟩ := hfreq (1 / (N + 1 : ℝ)) (by positivity) (k + 1)
    exact ⟨m, by omega, hm_dist⟩
  obtain ⟨m0, _, hm0⟩ := hstep 0 0
  let p : ℕ → ℕ := Nat.rec m0 fun j prev ↦ Classical.choose (hstep (j + 1) prev)
  have hp_mono : StrictMono p := strictMono_nat_of_lt_succ fun j ↦ by
    change p j < Classical.choose (hstep (j + 1) (p j))
    exact (Classical.choose_spec (hstep (j + 1) (p j))).1
  have hp_bound : ∀ j : ℕ, dist (x (p j)) xStar < 1 / (j + 1 : ℝ) := fun j ↦ by
    cases j with
    | zero => simpa [p] using hm0
    | succ k =>
        simpa [p, Nat.cast_add, Nat.cast_one] using
          (Classical.choose_spec (hstep (k + 1) (p k))).2
  refine ⟨p, hp_mono, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun j hj ↦ (hp_bound j).trans (lt_of_le_of_lt ?_ hN)⟩
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hj)

/-- Nonemptiness of the cluster set `ω(x⁰)` for any bounded sequence in `ℝⁿ`. -/
theorem seqClusterSet_nonempty_of_isBounded
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (hbdd : Bornology.IsBounded (Set.range x)) :
    (seqClusterSet x).Nonempty := by
  have hcomp : IsCompact (closure (Set.range x)) :=
    Metric.isCompact_iff_isClosed_bounded.2 ⟨isClosed_closure, hbdd.closure⟩
  obtain ⟨xStar, _, p, hp_mono, hp_lim⟩ :=
    hcomp.tendsto_subseq (fun k ↦ subset_closure (Set.mem_range_self k))
  exact ⟨xStar, mem_seqClusterSet_of_tendsto_subseq hp_mono hp_lim⟩

/-- Compactness of the cluster set `ω(x⁰)` for any bounded sequence in `ℝⁿ`. -/
theorem isCompact_seqClusterSet_of_isBounded
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (hbdd : Bornology.IsBounded (Set.range x)) :
    IsCompact (seqClusterSet x) := by
  have hcomp : IsCompact (closure (Set.range x)) :=
    Metric.isCompact_iff_isClosed_bounded.2 ⟨isClosed_closure, hbdd.closure⟩
  have hsub : seqClusterSet x ⊆ closure (Set.range x) := fun z hz ↦
    ClusterPt.mem_closure (ClusterPt.mono (mem_seqClusterSet_iff.1 hz)
      (Filter.le_principal_iff.2 (Filter.eventually_map.2
        (Filter.Eventually.of_forall Set.mem_range_self))))
  refine hcomp.of_isClosed_subset ?_ hsub
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro z hz
  rw [mem_compl_iff, mem_seqClusterSet_iff, mapClusterPt_iff_frequently] at hz
  push Not at hz
  obtain ⟨U, hU, hnot⟩ := hz
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨N, hN⟩ := eventually_atTop.1 hnot
  refine ⟨ε / 2, half_pos hε, fun w hw ↦ ?_⟩
  rw [mem_compl_iff, mem_seqClusterSet_iff, mapClusterPt_iff_frequently]
  intro hcl
  have hball_w : Metric.ball w (ε / 2) ∈ 𝓝 w := Metric.ball_mem_nhds w (half_pos hε)
  obtain ⟨k, hkN, hk_ball⟩ := (Filter.frequently_atTop.1 (hcl _ hball_w)) N
  have hk_U : x k ∈ U := hball (Metric.mem_ball.2 <| by
    have h1 : dist (x k) w < ε / 2 := Metric.mem_ball.1 hk_ball
    have h2 : dist w z < ε / 2 := Metric.mem_ball.1 hw
    linarith [dist_triangle (x k) w z])
  exact hN k hkN hk_U

/-- Any bounded sequence eventually enters every open neighborhood of its cluster set `ω(x⁰)`. -/
theorem eventually_mem_open_of_seqClusterSet_subset
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (hbdd : Bornology.IsBounded (Set.range x))
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hsub : seqClusterSet x ⊆ U) :
    ∀ᶠ k in atTop, x k ∈ U := by
  by_contra hnot
  have hfreq : ∀ k : ℕ, ∃ m ≥ k, x m ∉ U :=
    Filter.frequently_atTop.1 (Filter.not_eventually.1 hnot)
  choose next hnext_ge hnext_nmem using hfreq
  let p : ℕ → ℕ := Nat.rec (next 0) (fun _ a ↦ next (a + 1))
  have hp_mono : StrictMono p := strictMono_nat_of_lt_succ fun k ↦ by
    dsimp [p]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hnext_ge (p k + 1))
  have hp_nmem : ∀ j : ℕ, x (p j) ∉ U := fun j ↦ by
    cases j with
    | zero => exact hnext_nmem 0
    | succ k => exact hnext_nmem (p k + 1)
  have hcomp : IsCompact (closure (Set.range x)) :=
    Metric.isCompact_iff_isClosed_bounded.2 ⟨isClosed_closure, hbdd.closure⟩
  obtain ⟨xHat, _, q, hq_mono, hq_lim⟩ :=
    hcomp.tendsto_subseq (fun j ↦ subset_closure (Set.mem_range_self (p j)))
  have hxHat : xHat ∈ seqClusterSet x :=
    mem_seqClusterSet_of_tendsto_subseq (hp_mono.comp hq_mono) hq_lim
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hq_lim.eventually (hU.mem_nhds (hsub hxHat)))
  exact hp_nmem (q J) (hJ J le_rfl)

end Helpers

/-! ### Proposition 4.1: Cluster Points and Asymptotic Regime -/

section PropSupp

variable {O : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {g : EuclideanSpace ℝ (Fin n) → EReal}
  {β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh L₂ : ℝ}
  {x y d : ℕ → EuclideanSpace ℝ (Fin n)} {γ γTilde σ ς : ℕ → ℝ}
  {H : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {m l : ℕ → ℕ}

private lemma run_const
    (hrun : IsPGSSNRun O f g β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh
      x y d γ γTilde σ ς H m l) :
    IsPGSSNConstants β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh :=
  (isPGSSNRun_iff.1 hrun).1

private lemma run_step
    (hrun : IsPGSSNRun O f g β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh
      x y d γ γTilde σ ς H m l) (k : ℕ) :
    y k ∈ O ∧ γ k ∈ Icc (1 / (L + α)) γBar ∧ x k ∈ pgMap f g (γ k) (y k) ∧
      (compositeObj f g (x k)).toReal ≤
        (forwardBackwardEnvelope f g (γ k) (y k)).toReal - (α / 2) * ‖x k - y k‖ ^ 2 ∧
      γTilde k = lTilde⁻¹ * β ^ m k ∧
      IsLeast {j : ℕ | IsLocallySingleValuedLipschitzAt (pgMap f g (lTilde⁻¹ * β ^ j)) (x k)}
        (m k) ∧
      H k ∈ fbeGenHessian f g (γTilde k) (x k) ∧ σ k ∈ Icc σLow σHigh ∧ ς k ∈ Icc ςLow ςHigh ∧
      d k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n))
        (ς k * ‖pgResidual f g (γTilde k) (x k)‖ ^ ϱ) ∧
      IsMinOn (ssnSubproblemObj f g (γTilde k) τ (σ k) (x k) (H k))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n))
          (ς k * ‖pgResidual f g (γTilde k) (x k)‖ ^ ϱ)) (d k) ∧
      IsLeast {j : ℕ | IsSSNLineSearchAccepted O f g β L (γTilde k) (x k) (d k) j} (l k) ∧
      y (k + 1) = ssnTrialPoint f g β (γTilde k) (x k) (d k) (l k) := by
  have hs := (isPGSSNRun_iff.1 hrun).2 k
  rwa [isPGSSNStep_def] at hs

/-- Proposition 4.1(i): every cluster point `x* ∈ ω(x⁰)` satisfies
`0 ∈ ℛ_γ(x*)` for some `γ ∈ [1 / (L + α), γ̄]`. -/
theorem mem_seqClusterSet_stationary
    (hreg : IsCompositeRegular O f g L L₂) (hprox : IsProxRegularObjective g L)
    (hrun : IsPGSSNRun O f g β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh
      x y d γ γTilde σ ς H m l)
    (hbdd : Bornology.IsBounded (Set.range x))
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ seqClusterSet x) :
    ∃ γStar ∈ Icc (1 / (L + α)) γBar,
      (0 : EuclideanSpace ℝ (Fin n)) ∈ pgResidualSet f g γStar xStar := by
  have hreg_copy := hreg
  rw [isCompositeRegular_iff] at hreg
  rcases hreg with ⟨hO, _, hdom, hL, _, hfc2, _, _, hg_prop, hg_lsc, _⟩
  have hα : 0 < α := (isPGSSNConstants_iff.1 (run_const hrun)).2.2.1
  obtain ⟨p, hp_mono, hp_lim⟩ := exists_strictMono_tendsto_of_mem_seqClusterSet hxStar
  have hγ_mem : ∀ j : ℕ, γ (p j) ∈ Icc (1 / (L + α)) γBar := fun j ↦ (run_step hrun (p j)).2.1
  obtain ⟨γStar, hγStar_mem, q, hq_mono, hq_lim⟩ := isCompact_Icc.tendsto_subseq hγ_mem
  have hx_q : Tendsto (fun j ↦ x (p (q j))) atTop (𝓝 xStar) :=
    hp_lim.comp hq_mono.tendsto_atTop
  have hxy_zero : Tendsto (fun j ↦ x (p (q j)) - y (p (q j))) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2
      ((tendsto_norm_x_sub_y_zero hreg_copy hprox hrun).comp
        (hp_mono.comp hq_mono).tendsto_atTop)
  have hy_q : Tendsto (fun j ↦ y (p (q j))) atTop (𝓝 xStar) := by
    simpa using hx_q.sub hxy_zero
  have hxStar_dom : xStar ∈ effDom g := seqClusterSet_subset_effDom hreg_copy hprox hrun hbdd hxStar
  have hxStar_O : xStar ∈ O := hdom hxStar_dom
  have hxStar_top : g xStar ≠ ⊤ := mem_effDom_iff.1 hxStar_dom
  have hxStar_bot : g xStar ≠ ⊥ := hg_prop.ne_bot xStar
  have hgrad_q : Tendsto (fun j ↦ gradient f (y (p (q j)))) atTop (𝓝 (gradient f xStar)) :=
    (((hfc2.contDiffAt (hO.mem_nhds hxStar_O)).gradient_right
      (m := 1) le_rfl).continuousAt).tendsto.comp hy_q
  let u : ℕ → EuclideanSpace ℝ (Fin n) :=
    fun j ↦ y (p (q j)) - γ (p (q j)) • gradient f (y (p (q j)))
  let uStar : EuclideanSpace ℝ (Fin n) := xStar - γStar • gradient f xStar
  have hu_lim : Tendsto u atTop (𝓝 uStar) := hy_q.sub (hq_lim.smul hgrad_q)
  have hinv_pos : 0 < 1 / (L + α) := div_pos one_pos (by linarith)
  have hγStar_pos : 0 < γStar := hinv_pos.trans_le hγStar_mem.1
  have hmin : IsMinOn (highOrderProxObj g 2 γStar uStar) Set.univ xStar := by
    refine isMinOn_univ_iff.2 fun z ↦ ?_
    by_cases hz_top : g z = ⊤
    · simp [highOrderProxObj_apply, hz_top]
    · have hz_bot : g z ≠ ⊥ := hg_prop.ne_bot z
      rw [highOrderProxObj_apply, highOrderProxObj_apply, Real.rpow_two, Real.rpow_two,
        ← EReal.coe_toReal hxStar_top hxStar_bot, ← EReal.coe_toReal hz_top hz_bot,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hg_low : ∀ᶠ j in atTop, (g xStar).toReal - ε / 3 < (g (x (p (q j)))).toReal := by
        have hlt : (((g xStar).toReal - ε / 3 : ℝ) : EReal) < g xStar := by
          conv_rhs => rw [← EReal.coe_toReal hxStar_top hxStar_bot]
          exact EReal.coe_lt_coe_iff.2 (by linarith)
        refine (hx_q.eventually (hg_lsc xStar _ hlt)).mono fun j hj ↦ ?_
        have htop_j : g (x (p (q j))) ≠ ⊤ := mem_effDom_iff.1 (pgSSNRun_x_mem_effDom hrun _)
        dsimp only at hj
        rw [← EReal.coe_toReal htop_j (hg_prop.ne_bot _)] at hj
        exact EReal.coe_lt_coe_iff.1 hj
      have hlhs_pen : Tendsto (fun j ↦ ‖u j - x (p (q j))‖ ^ 2 / (2 * γ (p (q j))))
          atTop (𝓝 (‖uStar - xStar‖ ^ 2 / (2 * γStar))) :=
        (((hu_lim.sub hx_q).norm.pow 2).div (hq_lim.const_mul 2)
          (mul_ne_zero two_ne_zero hγStar_pos.ne'))
      have hrhs_pen : Tendsto (fun j ↦ ‖u j - z‖ ^ 2 / (2 * γ (p (q j))))
          atTop (𝓝 (‖uStar - z‖ ^ 2 / (2 * γStar))) :=
        (((hu_lim.sub_const z).norm.pow 2).div (hq_lim.const_mul 2)
          (mul_ne_zero two_ne_zero hγStar_pos.ne'))
      have h1 : ∀ᶠ j in atTop, ‖uStar - xStar‖ ^ 2 / (2 * γStar) - ε / 3 <
          ‖u j - x (p (q j))‖ ^ 2 / (2 * γ (p (q j))) :=
        (Metric.tendsto_nhds.1 hlhs_pen (ε / 3) (by positivity)).mono fun j hj ↦ by
          rw [Real.dist_eq, abs_lt] at hj; linarith
      have h2 : ∀ᶠ j in atTop, ‖u j - z‖ ^ 2 / (2 * γ (p (q j))) <
          ‖uStar - z‖ ^ 2 / (2 * γStar) + ε / 3 :=
        (Metric.tendsto_nhds.1 hrhs_pen (ε / 3) (by positivity)).mono fun j hj ↦ by
          rw [Real.dist_eq, abs_lt] at hj; linarith
      obtain ⟨j, hj_g, hj_1, hj_2⟩ := (hg_low.and (h1.and h2)).exists
      have hprox_j := isMinOn_univ_iff.1 (isMinOn_highOrderProxObj_of_mem_highOrderProxOp
        (mem_pgMap_iff.1 (run_step hrun (p (q j))).2.2.1)) z
      have htop_j : g (x (p (q j))) ≠ ⊤ := mem_effDom_iff.1 (pgSSNRun_x_mem_effDom hrun _)
      rw [highOrderProxObj_apply, highOrderProxObj_apply, Real.rpow_two, Real.rpow_two,
        ← EReal.coe_toReal htop_j (hg_prop.ne_bot _), ← EReal.coe_toReal hz_top hz_bot,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hprox_j
      linarith
  have hxStar_prox : xStar ∈ highOrderProxOp g 2 γStar uStar :=
    mem_highOrderProxOp_of_isMinOn
      (by rw [highOrderProxObj_apply]
          exact EReal.add_ne_bot_iff.2 ⟨hxStar_bot, EReal.coe_ne_bot _⟩)
      (by rw [highOrderProxObj_apply]
          exact EReal.add_ne_top hxStar_top (EReal.coe_ne_top _))
      hmin
  exact ⟨γStar, hγStar_mem,
    (zero_mem_pgResidualSet_iff hγStar_pos.ne').2 (mem_pgMap_iff.2 hxStar_prox)⟩

/-- Corollary of Proposition 4.1(i): every cluster point `x* ∈ ω(x⁰)` is an `L`-stationary
point of `F = f + g`. -/
theorem seqClusterSet_subset_isLStationaryPoint
    (hreg : IsCompositeRegular O f g L L₂) (hprox : IsProxRegularObjective g L)
    (hrun : IsPGSSNRun O f g β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh
      x y d γ γTilde σ ς H m l)
    (hbdd : Bornology.IsBounded (Set.range x)) :
    seqClusterSet x ⊆ {z : EuclideanSpace ℝ (Fin n) | IsLStationaryPoint f g z} := by
  intro xStar hxStar
  obtain ⟨γStar, hγStar_mem, hres⟩ := mem_seqClusterSet_stationary hreg hprox hrun hbdd hxStar
  have hα : 0 < α := (isPGSSNConstants_iff.1 (run_const hrun)).2.2.1
  have hL : 0 < L := (isCompositeRegular_iff.1 hreg).2.2.2.1
  exact isLStationaryPoint_iff.2
    ⟨γStar, (div_pos one_pos (by linarith)).trans_le hγStar_mem.1, hres⟩

private lemma pgMapStar_eq_singleton_of_mem_pgMap
    {O : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EReal} {L L₂ lTilde γStar : ℝ}
    (hreg : IsCompositeRegular O f g L L₂)
    (hlTilde_pos : 0 < lTilde) (hlTilde_lt : lTilde⁻¹ < γStar)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ pgMap f g γStar xStar) :
    pgMapStar f g lTilde xStar = {xStar} := by
  have hg_prop : IsProperPotential g := (isCompositeRegular_iff.1 hreg).2.2.2.2.2.2.2.2.1
  have hx_prox : xStar ∈ highOrderProxOp g 2 γStar (xStar - γStar • gradient f xStar) :=
    mem_pgMap_iff.1 hxStar
  have hx_top : g xStar ≠ ⊤ := apply_ne_top_of_mem_highOrderProxOp hx_prox
  have hx_bot : g xStar ≠ ⊥ := hg_prop.ne_bot xStar
  have hγStar_pos : 0 < γStar := (inv_pos.2 hlTilde_pos).trans hlTilde_lt
  have hstrict : ∀ z : EuclideanSpace ℝ (Fin n), z ≠ xStar →
      highOrderProxObj g 2 lTilde⁻¹ (xStar - lTilde⁻¹ • gradient f xStar) xStar <
        highOrderProxObj g 2 lTilde⁻¹ (xStar - lTilde⁻¹ • gradient f xStar) z := by
    intro z hz
    by_cases hz_top : g z = ⊤
    · rw [highOrderProxObj_apply, highOrderProxObj_apply, hz_top,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact EReal.add_lt_top hx_top (EReal.coe_ne_top _)
    · have hz_bot : g z ≠ ⊥ := hg_prop.ne_bot z
      have hmin_γ := isMinOn_univ_iff.1 (isMinOn_highOrderProxObj_of_mem_highOrderProxOp hx_prox) z
      rw [highOrderProxObj_apply, highOrderProxObj_apply, Real.rpow_two, Real.rpow_two,
        ← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hz_top hz_bot,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin_γ
      rw [highOrderProxObj_apply, highOrderProxObj_apply, Real.rpow_two, Real.rpow_two,
        ← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hz_top hz_bot,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_lt_coe_iff]
      have hident : ∀ {γ : ℝ}, γ ≠ 0 →
          ‖(xStar - γ • gradient f xStar) - z‖ ^ 2 / (2 * γ) -
            ‖(xStar - γ • gradient f xStar) - xStar‖ ^ 2 / (2 * γ) =
          ⟪gradient f xStar, z - xStar⟫ + ‖z - xStar‖ ^ 2 / (2 * γ) := fun {γ} hγ0 ↦ by
        have h1 : ‖(xStar - γ • gradient f xStar) - z‖ ^ 2 =
            ‖z - xStar‖ ^ 2 + 2 * γ * ⟪gradient f xStar, z - xStar⟫ +
              γ ^ 2 * ‖gradient f xStar‖ ^ 2 := by
          rw [show (xStar - γ • gradient f xStar) - z = -((z - xStar) + γ • gradient f xStar) by
              abel, norm_neg, norm_add_sq_real, inner_smul_right, norm_smul,
            Real.norm_eq_abs, mul_pow, sq_abs, real_inner_comm]
          ring
        have h2 : ‖(xStar - γ • gradient f xStar) - xStar‖ ^ 2 =
            γ ^ 2 * ‖gradient f xStar‖ ^ 2 := by
          rw [show (xStar - γ • gradient f xStar) - xStar = -(γ • gradient f xStar) by abel,
            norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        rw [← sub_div, h1, h2]
        field_simp [hγ0]; ring
      have hsub_γ := hident hγStar_pos.ne'
      have hsub_l := hident (inv_pos.2 hlTilde_pos).ne'
      have hz_pos : 0 < ‖z - xStar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hz))
      have hdiff_pen : ‖z - xStar‖ ^ 2 / (2 * γStar) < ‖z - xStar‖ ^ 2 / (2 * lTilde⁻¹) := by
        rw [div_eq_mul_one_div (‖z - xStar‖ ^ 2), div_eq_mul_one_div (‖z - xStar‖ ^ 2)]
        have hlt_inv : 1 / (2 * γStar) < 1 / (2 * lTilde⁻¹) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        nlinarith
      linarith
  have hmin_l : IsMinOn (highOrderProxObj g 2 lTilde⁻¹ (xStar - lTilde⁻¹ • gradient f xStar))
      Set.univ xStar :=
    isMinOn_univ_iff.2 fun z ↦ by
      rcases eq_or_ne z xStar with rfl | hz
      · exact le_rfl
      · exact (hstrict z hz).le
  have hx_l : xStar ∈ pgMapStar f g lTilde xStar := by
    rw [pgMapStar_apply, mem_pgMap_iff]
    exact mem_highOrderProxOp_of_isMinOn
      (by rw [highOrderProxObj_apply]
          exact EReal.add_ne_bot_iff.2 ⟨hx_bot, EReal.coe_ne_bot _⟩)
      (by rw [highOrderProxObj_apply]
          exact EReal.add_ne_top hx_top (EReal.coe_ne_top _))
      hmin_l
  ext z
  rw [Set.mem_singleton_iff]
  refine ⟨fun hz ↦ ?_, fun hz ↦ hz ▸ hx_l⟩
  by_contra hne
  rw [pgMapStar_apply, mem_pgMap_iff] at hz
  exact (hstrict z hne).not_ge ((mem_highOrderProxOp_iff.1 hz).2.2.le.trans
    (highOrderMoreauEnv_le _ _ _ _ _))

/-- Proposition 4.1(ii): under `IsClusterProxModulusBounded`, around every
cluster point `x* ∈ ω(x⁰)` there is an open ball `B(x*, ε) ⊆ O` on which `𝒯_*` is single-valued
and Lipschitz continuous, `ℛ_*` is Lipschitz continuous, and `F_*` is `C¹` with
`∇F_*(z) = Q_*(z) ℛ_*(z)`. -/
theorem exists_ball_locallySingleValued_lipschitz_pgResidualStar_of_mem_seqClusterSet
    (hreg : IsCompositeRegular O f g L L₂) (hprox : IsProxRegularObjective g L)
    (hrun : IsPGSSNRun O f g β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh
      x y d γ γTilde σ ς H m l)
    (hbdd : Bornology.IsBounded (Set.range x))
    (hmod : IsClusterProxModulusBounded f g lTilde x)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ seqClusterSet x) :
    ∃ ε > (0 : ℝ), ∃ KSel KRes : ℝ≥0,
      Metric.ball xStar ε ⊆ O ∧
      (∀ z ∈ Metric.ball xStar ε, pgMapStar f g lTilde z = {pgSelectionStar f g lTilde z}) ∧
      LipschitzOnWith KSel (pgSelectionStar f g lTilde) (Metric.ball xStar ε) ∧
      (∀ z ∈ Metric.ball xStar ε, pgResidualSetStar f g lTilde z = {pgResidualStar f g lTilde z}) ∧
      LipschitzOnWith KRes (pgResidualStar f g lTilde) (Metric.ball xStar ε) ∧
      IsLocallySingleValuedLipschitzAt (pgMapStar f g lTilde) xStar ∧
      pgMapStar f g lTilde xStar = {xStar} ∧
      (∀ z ∈ Metric.ball xStar ε,
        ContDiffAt ℝ 1 (fun w ↦ (fbeStar f g lTilde w).toReal) z ∧
        HasFDerivAt (fun w ↦ (fbeStar f g lTilde w).toReal)
          (innerSL ℝ (hessianShift f lTilde⁻¹ z (pgResidualStar f g lTilde z))) z ∧
        innerLimitingSubdiff (fbeStar f g lTilde) z =
          {hessianShift f lTilde⁻¹ z (pgResidualStar f g lTilde z)}) := by
  have hreg_copy := hreg
  have hprox_copy := hprox
  rw [isCompositeRegular_iff] at hreg; rw [isProxRegularObjective_iff] at hprox
  rcases hreg with ⟨hO, _, hdom, hL, _, _, _, _, hg_prop, hg_lsc, _⟩
  rcases isPGSSNConstants_iff.1 (run_const hrun) with ⟨_, _, hα, _, hlTilde, _⟩
  have hlTilde_pos : 0 < lTilde := by linarith
  have hinv_pos : 0 < lTilde⁻¹ := inv_pos.2 hlTilde_pos
  have hinv_lt_pg : lTilde⁻¹ < 1 / (L + α) := by
    rw [one_div]; exact inv_strictAnti₀ (by linarith) (by linarith)
  have hinv_lt_L : lTilde⁻¹ < 1 / L := by
    rw [one_div]; exact inv_strictAnti₀ hL (by linarith)
  have hinvL : lTilde⁻¹ * L < 1 :=
    (mul_lt_mul_of_pos_right hinv_lt_L hL).trans_eq (one_div_mul_cancel hL.ne')
  have hinv_thresh : ENNReal.ofReal lTilde⁻¹ < highOrderProxThreshold g 2 :=
    ((ENNReal.ofReal_lt_ofReal_iff (one_div_pos.2 hL)).2 hinv_lt_L).trans_le hprox.2
  obtain ⟨γStar, hγStar_mem, hres0⟩ :=
    mem_seqClusterSet_stationary hreg_copy hprox_copy hrun hbdd hxStar
  have hγStar_pos : 0 < γStar := (div_pos one_pos (by linarith)).trans_le hγStar_mem.1
  have hxStar_pg := (zero_mem_pgResidualSet_iff hγStar_pos.ne').1 hres0
  have hstar_eq := pgMapStar_eq_singleton_of_mem_pgMap hreg_copy hlTilde_pos
    (hinv_lt_pg.trans_le hγStar_mem.1) hxStar_pg
  obtain ⟨ε₀, hε₀, r, hr_lt, hquad⟩ :=
    hasProxModulusLtAt_iff.1 ((isClusterProxModulusBounded_iff.1 hmod) xStar hxStar)
  have hr_lt_inv : r < (lTilde⁻¹)⁻¹ := by simpa [inv_inv] using hr_lt
  have hquad' : ∀ z ∈ Metric.closedBall xStar ε₀, ∀ z' ∈ Metric.closedBall xStar ε₀,
      g z ≤ (((g xStar).toReal + ε₀ : ℝ) : EReal) →
        ∀ v ∈ innerLimitingSubdiff g z ∩
          Metric.closedBall ((lTilde⁻¹)⁻¹ • ((xStar - lTilde⁻¹ • gradient f xStar) - xStar)) ε₀,
          (((g z).toReal + ⟪v, z' - z⟫ - (r / 2) * ‖z' - z‖ ^ 2 : ℝ) : EReal) ≤ g z' := by
    have hvec :
        (lTilde⁻¹)⁻¹ • ((xStar - lTilde⁻¹ • gradient f xStar) - xStar) = -gradient f xStar := by
      rw [show (xStar - lTilde⁻¹ • gradient f xStar) - xStar = -(lTilde⁻¹ • gradient f xStar) by
        abel, smul_neg, smul_smul, inv_mul_cancel₀ hinv_pos.ne', one_smul]
    rwa [hvec]
  obtain ⟨δ, hδ, Kp, p, hp_eq, hp_lip, _⟩ :=
    proxOp_singleValued_lipschitz_monotone_of_proxRegular_modulus_lt hg_prop hg_lsc
      hinv_pos hinv_thresh (by simpa [pgMapStar_apply, pgMap_def] using hstar_eq)
      hε₀ hr_lt_inv hquad'
  have hxStar_dom := seqClusterSet_subset_effDom hreg_copy hprox_copy hrun hbdd hxStar
  have hxStar_O : xStar ∈ O := hdom hxStar_dom
  have hprox_lip : IsLocallySingleValuedLipschitzAt (highOrderProxOp g 2 lTilde⁻¹)
      (xStar - lTilde⁻¹ • gradient f xStar) :=
    isLocallySingleValuedLipschitzAt_iff.2
      ⟨Metric.closedBall (xStar - lTilde⁻¹ • gradient f xStar) δ,
        Metric.closedBall_mem_nhds _ hδ, Kp, p, hp_eq, hp_lip⟩
  obtain ⟨U, hU, K, s, hs_eq, hs_lip⟩ := isLocallySingleValuedLipschitzAt_iff.1
    ((isLocallySingleValuedLipschitzAt_pgMap_iff_proxOp hreg_copy hxStar_O hinv_pos hinvL).2
      hprox_lip)
  obtain ⟨ε, hε, hball_sub⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hU (hO.mem_nhds hxStar_O))
  have hsingle_ball : ∀ z ∈ Metric.ball xStar ε,
      pgMapStar f g lTilde z = {pgSelectionStar f g lTilde z} := fun z hz ↦ by
    have hz_eq := hs_eq z (hball_sub hz).1
    have hsel : pgSelectionStar f g lTilde z = s z := by
      rw [pgSelectionStar_apply, pgSelection_eq_of_eq_singleton hz_eq]
    rw [hsel, pgMapStar_apply]; exact hz_eq
  have hsel_lip : LipschitzOnWith K (pgSelectionStar f g lTilde) (Metric.ball xStar ε) :=
    fun u hu v hv ↦ by
      rw [pgSelectionStar_apply, pgSelectionStar_apply,
        pgSelection_eq_of_eq_singleton (hs_eq u (hball_sub hu).1),
        pgSelection_eq_of_eq_singleton (hs_eq v (hball_sub hv).1)]
      exact hs_lip (hball_sub hu).1 (hball_sub hv).1
  let KR : ℝ≥0 := (lTilde⁻¹)⁻¹.toNNReal * (1 + K)
  have hres_lip : LipschitzOnWith KR (pgResidualStar f g lTilde) (Metric.ball xStar ε) :=
    LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ by
      rw [pgResidualStar_apply, pgResidualStar_apply, pgResidual_def, pgResidual_def, dist_eq_norm,
        dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hinv_pos.le)]
      have hp : ‖pgSelection f g lTilde⁻¹ u - pgSelection f g lTilde⁻¹ v‖ ≤ (K : ℝ) * ‖u - v‖ := by
        simpa [dist_eq_norm, pgSelectionStar_apply] using hsel_lip.dist_le_mul u hu v hv
      have htri : ‖(u - pgSelection f g lTilde⁻¹ u) - (v - pgSelection f g lTilde⁻¹ v)‖ ≤
          (1 + (K : ℝ)) * ‖u - v‖ := by
        rw [show (u - pgSelection f g lTilde⁻¹ u) - (v - pgSelection f g lTilde⁻¹ v) =
          (u - v) - (pgSelection f g lTilde⁻¹ u - pgSelection f g lTilde⁻¹ v) by abel]
        linarith [norm_sub_le (u - v) (pgSelection f g lTilde⁻¹ u - pgSelection f g lTilde⁻¹ v)]
      have hle : (lTilde⁻¹)⁻¹ * ‖(u - pgSelection f g lTilde⁻¹ u) -
          (v - pgSelection f g lTilde⁻¹ v)‖ ≤ (lTilde⁻¹)⁻¹ * ((1 + (K : ℝ)) * ‖u - v‖) :=
        mul_le_mul_of_nonneg_left htri (inv_nonneg.2 hinv_pos.le)
      have hKR : ((KR : ℝ)) * ‖u - v‖ = (lTilde⁻¹)⁻¹ * ((1 + (K : ℝ)) * ‖u - v‖) := by
        dsimp only [KR]
        push_cast [Real.coe_toNNReal _ (inv_nonneg.2 hinv_pos.le)]
        ring
      linarith
  have hpg_loc : IsLocallySingleValuedLipschitzAt (pgMapStar f g lTilde) xStar :=
    isLocallySingleValuedLipschitzAt_iff.2 ⟨Metric.ball xStar ε, Metric.ball_mem_nhds xStar hε,
      K, pgSelectionStar f g lTilde, hsingle_ball, hsel_lip⟩
  refine ⟨ε, hε, K, KR, fun z hz ↦ (hball_sub hz).2, hsingle_ball, hsel_lip,
    fun z hz ↦ ?_, hres_lip, hpg_loc, hstar_eq, fun z hz ↦ ?_⟩
  · rw [pgResidualSetStar_apply, pgResidualStar_apply]
    exact pgResidualSet_eq_singleton_pgResidual (by simpa [pgMapStar_apply] using hsingle_ball z hz)
  · have hstrict := hasStrictFDerivAt_toReal_forwardBackwardEnvelope_of_pgMap_singleValued
      hreg_copy hinv_pos hinvL hinv_thresh (hball_sub hz).2 (Metric.isOpen_ball.mem_nhds hz)
      (fun w hw ↦ by simpa [pgMapStar_apply, pgSelectionStar_apply] using hsingle_ball w hw)
    have hfbe_fun : (fun w ↦ (fbeStar f g lTilde w).toReal) =
        fun w ↦ (forwardBackwardEnvelope f g lTilde⁻¹ w).toReal :=
      funext fun w ↦ by rw [fbeStar_apply]
    rw [hfbe_fun, pgResidualStar_apply, fbeStar_def]
    exact ⟨hstrict.2.2.1, hstrict.2.1.hasFDerivAt, hstrict.2.2.2⟩

/-- Proposition 4.1(iii): under `IsClusterProxModulusBounded`, eventually
`m k = 0` and `γ̃_k = L̃⁻¹` (and `pgMapStar` is locally single-valued and Lipschitz at `x^k`). -/
theorem eventually_m_eq_zero_and_gammaTilde_eq_inv_lTilde
    (hreg : IsCompositeRegular O f g L L₂) (hprox : IsProxRegularObjective g L)
    (hrun : IsPGSSNRun O f g β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh
      x y d γ γTilde σ ς H m l)
    (hbdd : Bornology.IsBounded (Set.range x))
    (hmod : IsClusterProxModulusBounded f g lTilde x) :
    ∃ kBar : ℕ, ∀ k > kBar, m k = 0 ∧ γTilde k = lTilde⁻¹ ∧
      IsLocallySingleValuedLipschitzAt (pgMapStar f g lTilde) (x k) ∧
      ContDiffAt ℝ 1 (fun w ↦ (fbeStar f g lTilde w).toReal) (x k) ∧
      HasFDerivAt (fun w ↦ (fbeStar f g lTilde w).toReal)
        (innerSL ℝ (hessianShift f lTilde⁻¹ (x k) (pgResidualStar f g lTilde (x k)))) (x k) ∧
      innerLimitingSubdiff (fbeStar f g lTilde) (x k) =
        {hessianShift f lTilde⁻¹ (x k) (pgResidualStar f g lTilde (x k))} := by
  have hex : ∀ xStar : EuclideanSpace ℝ (Fin n), ∃ ε : ℝ, xStar ∈ seqClusterSet x →
      0 < ε ∧ ∀ z ∈ Metric.ball xStar ε,
        IsLocallySingleValuedLipschitzAt (pgMapStar f g lTilde) z ∧
        ContDiffAt ℝ 1 (fun w ↦ (fbeStar f g lTilde w).toReal) z ∧
        HasFDerivAt (fun w ↦ (fbeStar f g lTilde w).toReal)
          (innerSL ℝ (hessianShift f lTilde⁻¹ z (pgResidualStar f g lTilde z))) z ∧
        innerLimitingSubdiff (fbeStar f g lTilde) z =
          {hessianShift f lTilde⁻¹ z (pgResidualStar f g lTilde z)} := by
    intro xStar
    by_cases hx : xStar ∈ seqClusterSet x
    · obtain ⟨ε, hε, KSel, _, _, hsingle, hsel_lip, _, _, _, _, hfbe⟩ :=
        exists_ball_locallySingleValued_lipschitz_pgResidualStar_of_mem_seqClusterSet
          hreg hprox hrun hbdd hmod hx
      refine ⟨ε, fun _ ↦ ⟨hε, fun z hz ↦ ?_⟩⟩
      have hloc : IsLocallySingleValuedLipschitzAt (pgMapStar f g lTilde) z :=
        isLocallySingleValuedLipschitzAt_iff.2
          ⟨Metric.ball xStar ε, Metric.isOpen_ball.mem_nhds hz, KSel, pgSelectionStar f g lTilde,
            hsingle, hsel_lip⟩
      exact ⟨hloc, hfbe z hz⟩
    · exact ⟨1, fun h ↦ absurd h hx⟩
  choose ε hε_spec using hex
  let Γ : Set (EuclideanSpace ℝ (Fin n)) := ⋃ xStar ∈ seqClusterSet x, Metric.ball xStar (ε xStar)
  have hΓ_open : IsOpen Γ := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hΓ_sub : seqClusterSet x ⊆ Γ := fun xStar hxStar ↦
    mem_biUnion hxStar (Metric.mem_ball_self (hε_spec xStar hxStar).1)
  obtain ⟨kBar, hkBar⟩ :=
    eventually_atTop.1 (eventually_mem_open_of_seqClusterSet_subset hbdd hΓ_open hΓ_sub)
  refine ⟨kBar, fun k hk ↦ ?_⟩
  obtain ⟨xStar, hxStar, hball⟩ := mem_iUnion₂.1 (hkBar k hk.le)
  obtain ⟨hloc, hc1, hfd, hsub⟩ := (hε_spec xStar hxStar).2 (x k) hball
  have h0 : 0 ∈ {j : ℕ | IsLocallySingleValuedLipschitzAt (pgMap f g (lTilde⁻¹ * β ^ j)) (x k)} :=
    by simpa [pgMapStar_def] using hloc
  have hm0 : m k = 0 := Nat.eq_zero_of_le_zero ((run_step hrun k).2.2.2.2.2.1.2 h0)
  have hγ_eq : γTilde k = lTilde⁻¹ := by
    rw [(run_step hrun k).2.2.2.2.1, hm0, pow_zero, mul_one]
  exact ⟨hm0, hγ_eq, hloc, hc1, hfd, hsub⟩

/-- Proposition 4.1(iv): for every `x* ∈ ω(x⁰)`, it holds that
`F(x*) = F̄ = F_*(x*) = lim_{k → ∞} F_*(x^k)`. -/
theorem toReal_compositeObj_eq_and_tendsto_fbeStar_of_mem_seqClusterSet
    (hreg : IsCompositeRegular O f g L L₂) (hprox : IsProxRegularObjective g L)
    (hrun : IsPGSSNRun O f g β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh
      x y d γ γTilde σ ς H m l)
    (hbdd : Bornology.IsBounded (Set.range x)) :
    let FBar : ℝ := ⨅ k, (compositeObj f g (x k)).toReal
    (∀ xStar ∈ seqClusterSet x,
      (compositeObj f g xStar).toReal = FBar ∧ (fbeStar f g lTilde xStar).toReal = FBar) ∧
      Tendsto (fun k ↦ (fbeStar f g lTilde (x k)).toReal) atTop (𝓝 FBar) := by
  intro FBar
  have hreg_copy := hreg
  have hprox_copy := hprox
  rw [isCompositeRegular_iff] at hreg; rw [isProxRegularObjective_iff] at hprox
  rcases hreg with ⟨hO, _, hdom, hL, _, hfc2, _, _, hg_prop, hg_lsc, _⟩
  rcases isPGSSNConstants_iff.1 (run_const hrun) with ⟨_, _, hα, _, hlTilde, _⟩
  have hlTilde_pos : 0 < lTilde := by linarith
  have hinv_pos : 0 < lTilde⁻¹ := inv_pos.2 hlTilde_pos
  have hinv_lt_L : lTilde⁻¹ < 1 / L := by
    rw [one_div]; exact inv_strictAnti₀ hL (by linarith)
  have hinv_le : lTilde⁻¹ ≤ 1 / (L + α) := by
    rw [one_div]; exact inv_anti₀ (by linarith) (by linarith)
  have hinv_thresh : ENNReal.ofReal lTilde⁻¹ < highOrderProxThreshold g 2 :=
    ((ENNReal.ofReal_lt_ofReal_iff (one_div_pos.2 hL)).2 hinv_lt_L).trans_le hprox.2
  have hlim_F : Tendsto (fun k ↦ (compositeObj f g (x k)).toReal) atTop (𝓝 FBar) :=
    tendsto_toReal_compositeObj hreg_copy hprox_copy hrun
  have hfbe_le_F_step : ∀ k : ℕ,
      (compositeObj f g (x (k + 1))).toReal ≤ (fbeStar f g lTilde (y (k + 1))).toReal := by
    intro k
    have h1 : (compositeObj f g (x (k + 1))).toReal ≤
        (forwardBackwardEnvelope f g (γ (k + 1)) (y (k + 1))).toReal := by
      have hnn : 0 ≤ (α / 2) * ‖x (k + 1) - y (k + 1)‖ ^ 2 := by positivity
      linarith [(run_step hrun (k + 1)).2.2.2.1]
    have hlTilde_le_γ : lTilde⁻¹ ≤ γ (k + 1) := hinv_le.trans (run_step hrun (k + 1)).2.1.1
    have hγ_succ_pos : 0 < γ (k + 1) := hinv_pos.trans_le hlTilde_le_γ
    have hfin : forwardBackwardEnvelope f g (γ (k + 1)) (y (k + 1)) ≠ ⊥ := by
      rw [forwardBackwardEnvelope_eq_add_highOrderMoreauEnv f g hγ_succ_pos.ne' (y (k + 1))]
      exact EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _,
        highOrderMoreauEnv_ne_bot_of_mem_highOrderProxOp
          (mem_pgMap_iff.1 (run_step hrun (k + 1)).2.2.1)⟩
    have h2 : (forwardBackwardEnvelope f g (γ (k + 1)) (y (k + 1))).toReal ≤
        (forwardBackwardEnvelope f g lTilde⁻¹ (y (k + 1))).toReal :=
      toReal_forwardBackwardEnvelope_antitone_gamma f g hinv_pos hlTilde_le_γ hfin
        (forwardBackwardEnvelope_ne_top f hg_prop hinv_pos (y (k + 1)))
    rw [fbeStar_apply]
    linarith
  have hcluster : ∀ xStar ∈ seqClusterSet x,
      (compositeObj f g xStar).toReal = FBar ∧ (fbeStar f g lTilde xStar).toReal = FBar := by
    intro xStar hxStar
    have hxStar_dom := seqClusterSet_subset_effDom hreg_copy hprox_copy hrun hbdd hxStar
    have hxStar_O : xStar ∈ O := hdom hxStar_dom
    have hxStar_top : g xStar ≠ ⊤ := mem_effDom_iff.1 hxStar_dom
    have hxStar_bot : g xStar ≠ ⊥ := hg_prop.ne_bot xStar
    obtain ⟨p, hp_mono, hp_lim⟩ := exists_strictMono_tendsto_of_mem_seqClusterSet hxStar
    have hF_le_FBar : (compositeObj f g xStar).toReal ≤ FBar := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hf_cont : ContinuousAt f xStar :=
        (hfc2.contDiffAt (hO.mem_nhds hxStar_O)).continuousAt
      have hf_low : ∀ᶠ j in atTop, f xStar - ε / 3 < f (x (p j)) :=
        (Metric.tendsto_nhds.1 (hf_cont.tendsto.comp hp_lim) (ε / 3) (by positivity)).mono
          fun j hj ↦ by rw [Real.dist_eq, Function.comp_apply, abs_lt] at hj; linarith
      have hg_low : ∀ᶠ j in atTop, (g xStar).toReal - ε / 3 < (g (x (p j))).toReal := by
        have hlt : (((g xStar).toReal - ε / 3 : ℝ) : EReal) < g xStar := by
          conv_rhs => rw [← EReal.coe_toReal hxStar_top hxStar_bot]
          exact EReal.coe_lt_coe_iff.2 (by linarith)
        refine (hp_lim.eventually (hg_lsc xStar _ hlt)).mono fun j hj ↦ ?_
        have htop_j : g (x (p j)) ≠ ⊤ := mem_effDom_iff.1 (pgSSNRun_x_mem_effDom hrun _)
        dsimp only at hj
        rw [← EReal.coe_toReal htop_j (hg_prop.ne_bot _)] at hj
        exact EReal.coe_lt_coe_iff.1 hj
      have hF_close : ∀ᶠ j in atTop, (compositeObj f g (x (p j))).toReal < FBar + ε / 3 :=
        (Metric.tendsto_nhds.1 (hlim_F.comp hp_mono.tendsto_atTop) (ε / 3) (by positivity)).mono
          fun j hj ↦ by rw [Real.dist_eq, Function.comp_apply, abs_lt] at hj; linarith
      obtain ⟨j, hjf, hjg, hjF⟩ := (hf_low.and (hg_low.and hF_close)).exists
      have hF_star := toReal_compositeObj f hg_prop hxStar_dom
      have hF_j := toReal_compositeObj f hg_prop (pgSSNRun_x_mem_effDom hrun (p j))
      linarith
    have hfbe_le_F : (fbeStar f g lTilde xStar).toReal ≤ (compositeObj f g xStar).toReal := by
      rw [fbeStar_apply]
      exact toReal_forwardBackwardEnvelope_le_compositeObj f hg_prop hinv_pos hinv_thresh hxStar_dom
    have hfbe_cont : ContinuousAt (fun w ↦ (fbeStar f g lTilde w).toReal) xStar := by
      simpa [fbeStar_def] using
        continuousAt_toReal_forwardBackwardEnvelope hreg_copy hinv_pos hinv_thresh hxStar_O
    have hxy_lim : Tendsto (fun j ↦ x (p j + 1) - y (p j + 1)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2
        ((tendsto_norm_x_sub_y_zero hreg_copy hprox_copy hrun).comp
          (tendsto_atTop_mono (fun j ↦ Nat.le_succ (p j)) hp_mono.tendsto_atTop))
    have hxx_lim : Tendsto (fun j ↦ x (p j + 1) - x (p j)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2
        ((tendsto_norm_x_succ_sub_x_zero hreg_copy hprox_copy hrun hbdd).comp hp_mono.tendsto_atTop)
    have hy_succ_lim : Tendsto (fun j ↦ y (p j + 1)) atTop (𝓝 xStar) := by
      have h_eq : (fun j ↦ y (p j + 1)) =
          fun j ↦ x (p j) + (x (p j + 1) - x (p j)) - (x (p j + 1) - y (p j + 1)) :=
        funext fun j ↦ by abel
      rw [h_eq]
      simpa using (hp_lim.add hxx_lim).sub hxy_lim
    have hfbe_yp : Tendsto (fun j ↦ (fbeStar f g lTilde (y (p j + 1))).toReal)
        atTop (𝓝 (fbeStar f g lTilde xStar).toReal) := hfbe_cont.tendsto.comp hy_succ_lim
    have hF_p1 : Tendsto (fun j ↦ (compositeObj f g (x (p j + 1))).toReal) atTop (𝓝 FBar) :=
      hlim_F.comp (tendsto_atTop_mono (fun j ↦ Nat.le_succ (p j)) hp_mono.tendsto_atTop)
    have hFBar_le_fbe : FBar ≤ (fbeStar f g lTilde xStar).toReal :=
      le_of_tendsto_of_tendsto hF_p1 hfbe_yp (Eventually.of_forall fun j ↦ hfbe_le_F_step (p j))
    exact ⟨le_antisymm hF_le_FBar (hFBar_le_fbe.trans hfbe_le_F),
      le_antisymm (hfbe_le_F.trans hF_le_FBar) hFBar_le_fbe⟩
  refine ⟨hcluster, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hhi : ∀ᶠ k in atTop, (fbeStar f g lTilde (x k)).toReal < FBar + ε :=
    (Metric.tendsto_nhds.1 hlim_F ε hε).mono fun k hk ↦ by
      have hle : (fbeStar f g lTilde (x k)).toReal ≤ (compositeObj f g (x k)).toReal := by
        rw [fbeStar_apply]
        exact toReal_forwardBackwardEnvelope_le_compositeObj f hg_prop hinv_pos hinv_thresh
          (pgSSNRun_x_mem_effDom hrun k)
      rw [Real.dist_eq, abs_lt] at hk
      linarith
  let U : Set (EuclideanSpace ℝ (Fin n)) :=
    O ∩ (fun w ↦ (fbeStar f g lTilde w).toReal) ⁻¹' Set.Ioi (FBar - ε)
  have hU_open : IsOpen U := isOpen_iff_mem_nhds.2 fun w hw ↦ by
    have hcont : ContinuousAt (fun z ↦ (fbeStar f g lTilde z).toReal) w := by
      simpa [fbeStar_def] using
        continuousAt_toReal_forwardBackwardEnvelope hreg_copy hinv_pos hinv_thresh hw.1
    exact Filter.inter_mem (hO.mem_nhds hw.1) (hcont.preimage_mem_nhds (isOpen_Ioi.mem_nhds hw.2))
  have hU_sub : seqClusterSet x ⊆ U := fun xStar hxStar ↦
    ⟨hdom (seqClusterSet_subset_effDom hreg_copy hprox_copy hrun hbdd hxStar), by
      simp only [Set.mem_preimage, Set.mem_Ioi, (hcluster xStar hxStar).2]
      linarith⟩
  have hlo : ∀ᶠ k in atTop, FBar - ε < (fbeStar f g lTilde (x k)).toReal :=
    (eventually_mem_open_of_seqClusterSet_subset hbdd hU_open hU_sub).mono fun k hk ↦ hk.2
  exact (hlo.and hhi).mono fun k ⟨hk1, hk2⟩ ↦ by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩

end PropSupp

/-! ### Counterexample to Proposition 4.1(ii)–(iii) When `r ≥ L̃` -/

section ModulusCounterexample

private noncomputable def chordPiece (k : ℤ) (t : ℝ) : ℝ :=
  180 * (2 : ℝ) ^ k * |t| - 120 * (2 : ℝ) ^ (2 * k)

private lemma chordPiece_le_quad (k : ℤ) (t : ℝ) :
    chordPiece k t ≤ (135 / 2 : ℝ) * t ^ 2 := by
  dsimp only [chordPiece]
  have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
  have hcomp : 120 * ((2 : ℝ) ^ k - (3 / 4 : ℝ) * |t|) ^ 2 ≥ 0 := by positivity
  have hexp : 120 * ((2 : ℝ) ^ k - (3 / 4 : ℝ) * |t|) ^ 2 =
      120 * (2 : ℝ) ^ (2 * k) - 180 * (2 : ℝ) ^ k * |t| + (135 / 2 : ℝ) * |t| ^ 2 := by
    rw [show (2 * k : ℤ) = k + k by ring, zpow_add₀ two_ne_zero, sq]; ring
  rw [hsq] at hexp
  linarith

private lemma chordPiece_bddAbove (t : ℝ) :
    BddAbove (Set.range fun k : ℤ ↦ chordPiece k t) :=
  ⟨(135 / 2 : ℝ) * t ^ 2, Set.forall_mem_range.2 fun k ↦ chordPiece_le_quad k t⟩

private lemma chordPiece_diff (k : ℤ) (t : ℝ) :
    chordPiece (k + 1) t - chordPiece k t = 180 * (2 : ℝ) ^ k * (|t| - (2 : ℝ) ^ (k + 1)) := by
  dsimp only [chordPiece]
  have h1 : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k * 2 := zpow_add_one₀ two_ne_zero k
  have h2 : (2 : ℝ) ^ (2 * (k + 1)) = (2 : ℝ) ^ (2 * k) * 4 := by
    rw [show (2 * (k + 1) : ℤ) = 2 * k + 2 by ring, zpow_add₀ two_ne_zero]; norm_num
  have h3 : (2 : ℝ) ^ (2 * k) = ((2 : ℝ) ^ k) ^ 2 := by
    rw [show (2 * k : ℤ) = k + k by ring, zpow_add₀ two_ne_zero, sq]
  rw [h2, h3, h1]; ring

private noncomputable def chordQuad (t : ℝ) : ℝ := ⨆ k : ℤ, chordPiece k t

private lemma chordQuad_convexOn : ConvexOn ℝ Set.univ chordQuad := by
  have hconv_k : ∀ k : ℤ, ConvexOn ℝ Set.univ (chordPiece k) := fun k ↦ by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hk : 0 ≤ 180 * (2 : ℝ) ^ k := by positivity
    have habs : |a * x + b * y| ≤ a * |x| + b * |y| := by
      calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
        _ = a * |x| + b * |y| := by
          simp only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have hmul := mul_le_mul_of_nonneg_left habs hk
    calc chordPiece k (a • x + b • y)
        = 180 * (2 : ℝ) ^ k * |a * x + b * y| - 120 * (2 : ℝ) ^ (2 * k) := rfl
      _ ≤ 180 * (2 : ℝ) ^ k * (a * |x| + b * |y|) - (a + b) * (120 * (2 : ℝ) ^ (2 * k)) := by
          rw [hab, one_mul]; exact sub_le_sub_right hmul _
      _ = a • chordPiece k x + b • chordPiece k y := by
          dsimp only [chordPiece]; simp only [smul_eq_mul]; ring
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  refine ciSup_le fun k ↦ ?_
  calc chordPiece k (a • x + b • y)
      ≤ a • chordPiece k x + b • chordPiece k y := (hconv_k k).2 trivial trivial ha hb hab
    _ ≤ a • chordQuad x + b • chordQuad y := add_le_add
        (smul_le_smul_of_nonneg_left (le_ciSup (chordPiece_bddAbove x) k) ha)
        (smul_le_smul_of_nonneg_left (le_ciSup (chordPiece_bddAbove y) k) hb)

private lemma chordQuad_continuous : Continuous chordQuad :=
  continuousOn_univ.1 (chordQuad_convexOn.continuousOn isOpen_univ)

private lemma chordQuad_zero : chordQuad 0 = 0 := by
  refine le_antisymm (ciSup_le fun k ↦ ?_) (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  · dsimp only [chordPiece]
    rw [abs_zero, mul_zero, zero_sub]
    have hnn : 0 ≤ 120 * (2 : ℝ) ^ (2 * k) := by positivity
    linarith
  · have hlim : Tendsto (fun m : ℕ ↦ (120 : ℝ) * (1 / 4 : ℝ) ^ m) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
          (by norm_num : (1 / 4 : ℝ) < 1)).const_mul 120
    obtain ⟨m, hm⟩ := ((tendsto_order.1 hlim).2 ε hε).exists
    have hpow : (2 : ℝ) ^ (2 * (-(m : ℤ))) = (1 / 4 : ℝ) ^ m := by
      rw [show (2 * (-(m : ℤ)) : ℤ) = -((2 * m : ℕ) : ℤ) by push_cast; ring, zpow_neg,
        zpow_natCast, pow_mul]
      norm_num; rw [← inv_pow]; norm_num
    have hge : chordPiece (-(m : ℤ)) 0 ≤ chordQuad 0 :=
      le_ciSup (chordPiece_bddAbove 0) (-(m : ℤ))
    dsimp only [chordPiece] at hge
    rw [abs_zero, mul_zero, zero_sub, hpow] at hge
    linarith

private lemma chordQuad_eq_chordPiece_of_mem_Icc {k : ℤ} {t : ℝ}
    (hlo : (2 : ℝ) ^ k ≤ |t|) (hhi : |t| ≤ (2 : ℝ) ^ (k + 1)) :
    chordQuad t = chordPiece k t := by
  have hright : ∀ m : ℕ, chordPiece (k + m) t ≤ chordPiece k t := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hdiff := chordPiece_diff (k + m) t
      have hpow : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (k + (m : ℤ) + 1) :=
        zpow_le_zpow_right₀ one_le_two (by omega)
      have hnonpos : 180 * (2 : ℝ) ^ (k + (m : ℤ)) *
          (|t| - (2 : ℝ) ^ (k + (m : ℤ) + 1)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      rw [show k + ((m + 1 : ℕ) : ℤ) = k + (m : ℤ) + 1 by omega]
      linarith
  have hleft : ∀ m : ℕ, chordPiece (k - m) t ≤ chordPiece k t := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hdiff := chordPiece_diff (k - (m + 1 : ℕ)) t
      have hj : k - ((m + 1 : ℕ) : ℤ) + 1 = k - (m : ℤ) := by omega
      have hpow : (2 : ℝ) ^ (k - (m : ℤ)) ≤ (2 : ℝ) ^ k :=
        zpow_le_zpow_right₀ one_le_two (by omega)
      have hnn : 0 ≤ 180 * (2 : ℝ) ^ (k - ((m + 1 : ℕ) : ℤ)) *
          (|t| - (2 : ℝ) ^ (k - (m : ℤ))) :=
        mul_nonneg (by positivity) (by linarith)
      rw [hj] at hdiff
      linarith
  refine le_antisymm (ciSup_le fun j ↦ ?_) (le_ciSup (chordPiece_bddAbove t) k)
  rcases le_or_gt k j with hkj | hjk
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hkj)
    have hjeq : j = k + m := by omega
    rw [hjeq]; exact hright m
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hjk.le)
    have hjeq : j = k - m := by omega
    rw [hjeq]; exact hleft m

private lemma exists_zpow_two_mem_Ico {r : ℝ} (hr : 0 < r) :
    ∃ k : ℤ, (2 : ℝ) ^ k ≤ r ∧ r < (2 : ℝ) ^ (k + 1) := by
  let k : ℤ := Int.floor (Real.log r / Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hk_le : (k : ℝ) * Real.log 2 ≤ Real.log r :=
    (le_div_iff₀ hlog2).1 (Int.floor_le _)
  have hk_lt : Real.log r < ((k : ℝ) + 1) * Real.log 2 :=
    (div_lt_iff₀ hlog2).1 (Int.lt_floor_add_one _)
  have hexp : ∀ z : ℤ, Real.exp ((z : ℝ) * Real.log 2) = (2 : ℝ) ^ z := fun z ↦ by
    rw [mul_comm, Real.exp_mul, Real.exp_log two_pos, Real.rpow_intCast]
  refine ⟨k, ?_, ?_⟩
  · simpa [hexp k, Real.exp_log hr] using Real.exp_le_exp.2 hk_le
  · have h1 := Real.exp_lt_exp.2 hk_lt
    rw [Real.exp_log hr, show ((k : ℝ) + 1) * Real.log 2 = ((k + 1 : ℤ) : ℝ) * Real.log 2 by
      push_cast; ring, hexp (k + 1)] at h1
    exact h1

private lemma sixty_mul_sq_le_chordQuad (t : ℝ) : 60 * t ^ 2 ≤ chordQuad t := by
  by_cases ht : t = 0
  · rw [ht, chordQuad_zero]; norm_num
  · obtain ⟨k, hlo, hhi⟩ := exists_zpow_two_mem_Ico (abs_pos.2 ht)
    rw [chordQuad_eq_chordPiece_of_mem_Icc hlo hhi.le]
    dsimp only [chordPiece]
    have h1 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by
      rw [zpow_add_one₀ two_ne_zero]; ring
    have h2 : (2 : ℝ) ^ (2 * k) = ((2 : ℝ) ^ k) ^ 2 := by
      rw [show (2 * k : ℤ) = k + k by ring, zpow_add₀ two_ne_zero, sq]
    have hfac : (180 * (2 : ℝ) ^ k * |t| - 120 * (2 : ℝ) ^ (2 * k)) - 60 * t ^ 2 =
        60 * (|t| - (2 : ℝ) ^ k) * ((2 : ℝ) ^ (k + 1) - |t|) := by
      rw [h1, h2, ← sq_abs t]; ring
    have hnn : 0 ≤ 60 * (|t| - (2 : ℝ) ^ k) * ((2 : ℝ) ^ (k + 1) - |t|) :=
      mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.2 hlo)) (sub_nonneg.2 hhi.le)
    linarith

private lemma chordQuad_at_zpow (k : ℤ) :
    chordQuad ((2 : ℝ) ^ k) = 60 * ((2 : ℝ) ^ k) ^ 2 := by
  have hpos : 0 < (2 : ℝ) ^ k := by positivity
  have hhi : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := zpow_le_zpow_right₀ one_le_two (by omega)
  rw [chordQuad_eq_chordPiece_of_mem_Icc (by rw [abs_of_pos hpos])
    (by rw [abs_of_pos hpos]; exact hhi)]
  dsimp only [chordPiece]
  rw [abs_of_pos hpos, show (2 * k : ℤ) = k + k by ring, zpow_add₀ two_ne_zero, sq]
  ring

private noncomputable def fin1IsoCluster : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
  { toFun := fun x ↦ x 0
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    invFun := EuclideanSpace.single 0
    left_inv := fun x ↦ by ext i; fin_cases i; simp
    right_inv := fun t ↦ by simp
    norm_map' := fun x ↦ by
      dsimp
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
      rfl }

private lemma hsc_alg {a b m p₁ p₂ u₁ u₂ : ℝ}
    (hm : 2 * m ≤ a + b)
    (h1 : a - 50 * p₁ ^ 2 + (u₁ - p₁) ^ 2 * 96 ≤
      m - 50 * ((1 / 2 : ℝ) * (p₁ + p₂)) ^ 2 + (u₁ - (1 / 2 : ℝ) * (p₁ + p₂)) ^ 2 * 96)
    (h2 : b - 50 * p₂ ^ 2 + (u₂ - p₂) ^ 2 * 96 ≤
      m - 50 * ((1 / 2 : ℝ) * (p₁ + p₂)) ^ 2 + (u₂ - (1 / 2 : ℝ) * (p₁ + p₂)) ^ 2 * 96) :
    23 * (p₁ - p₂) ^ 2 ≤ 96 * (u₁ - u₂) * (p₁ - p₂) := by
  have hid :
      23 * (p₁ - p₂) ^ 2 - 96 * (u₁ - u₂) * (p₁ - p₂) =
        ((a - 50 * p₁ ^ 2 + (u₁ - p₁) ^ 2 * 96) + (b - 50 * p₂ ^ 2 + (u₂ - p₂) ^ 2 * 96)) -
          ((m - 50 * ((1 / 2 : ℝ) * (p₁ + p₂)) ^ 2 + (u₁ - (1 / 2 : ℝ) * (p₁ + p₂)) ^ 2 * 96) +
           (m - 50 * ((1 / 2 : ℝ) * (p₁ + p₂)) ^ 2 + (u₂ - (1 / 2 : ℝ) * (p₁ + p₂)) ^ 2 * 96)) +
        (2 * m - a - b) := by
    ring
  linarith

private theorem counterexample_prop_supp_core :
    let O : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2
    let g : EuclideanSpace ℝ (Fin 1) → EReal :=
      fun u ↦ ((chordQuad (u 0) - 50 * (u 0) ^ 2 : ℝ) : EReal)
    ∃ (x y d : ℕ → EuclideanSpace ℝ (Fin 1)) (γ γTilde σ ς : ℕ → ℝ)
      (H : ℕ → EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) (m l : ℕ → ℕ),
      IsCompositeRegular O f g 1 0 ∧ IsProxRegularObjective g 1 ∧
        IsPGSSNRun O f g (1 / 2) 1 1 1 3 (1 / 2) (1 / 4) 1 2 1 2
          x y d γ γTilde σ ς H m l ∧
        Bornology.IsBounded (Set.range x) ∧
        (0 : EuclideanSpace ℝ (Fin 1)) ∈ seqClusterSet x ∧
        ¬ IsLocallySingleValuedLipschitzAt (pgMapStar f g 3) 0 ∧
        ∀ k : ℕ, m k ≠ 0 := by
  intro O f g
  let L₁ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := fin1IsoCluster.toContinuousLinearEquiv
  have hnorm_sq : ∀ u : EuclideanSpace ℝ (Fin 1), ‖u‖ ^ 2 = (u 0) ^ 2 := fun u ↦ by
    rw [← fin1IsoCluster.norm_map, Real.norm_eq_abs, sq_abs]; rfl
  have hf_grad : ∀ u : EuclideanSpace ℝ (Fin 1), gradient f u = u := fun u ↦ by
    have h0 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2 + 0)
        (innerSL ℝ u) u :=
      (hasGradientAt_iff_hasFDerivAt.1 (TauCeti.hasGradientAt_mul_norm_sq_add 1 0 u)).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp)
    have h1 : HasGradientAt f u u := hasGradientAt_iff_hasFDerivAt.2
      (h0.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ (add_zero _).symm))
    exact h1.gradient
  have hf_hess : ∀ u : EuclideanSpace ℝ (Fin 1),
      fderiv ℝ (gradient f) u = ContinuousLinearMap.id ℝ _ := fun u ↦ by
    rw [show gradient f = fun v ↦ v from funext hf_grad]
    exact (hasFDerivAt_id u).fderiv
  have hf_c2 : ContDiffOn ℝ 2 f O := fun u _ ↦
    (contDiffAt_const.mul ((contDiffAt_id (𝕜 := ℝ)).norm_sq ℝ)).contDiffWithinAt
  have hg_prop : IsProperPotential g := ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hg_cont : Continuous (fun u : EuclideanSpace ℝ (Fin 1) ↦
      chordQuad (u 0) - 50 * (u 0) ^ 2) :=
    (chordQuad_continuous.comp L₁.continuous).sub (L₁.continuous.pow 2 |>.const_mul 50)
  have hg_lsc : LowerSemicontinuous g :=
    (continuous_coe_real_ereal.comp hg_cont).lowerSemicontinuous
  have hg_lb : ∀ u : EuclideanSpace ℝ (Fin 1), (10 * (u 0) ^ 2 : ℝ) ≤
      chordQuad (u 0) - 50 * (u 0) ^ 2 := fun u ↦ by
    linarith [sixty_mul_sq_le_chordQuad (u 0)]
  have hg_nn : ∀ u : EuclideanSpace ℝ (Fin 1), (0 : EReal) ≤ g u := fun u ↦
    EReal.coe_le_coe_iff.2 (le_trans (by positivity) (hg_lb u))
  have hg0 : g 0 = 0 := by
    dsimp only [g]; rw [PiLp.zero_apply, chordQuad_zero]; norm_num
  have hreg : IsCompositeRegular O f g 1 0 := by
    rw [isCompositeRegular_iff]
    refine ⟨isOpen_univ, convex_univ, subset_univ _, zero_lt_one, le_rfl, hf_c2,
      fun u _ v _ ↦ by rw [hf_grad, hf_grad, one_mul],
      fun u _ v _ ↦ by rw [hf_hess, hf_hess, sub_self, norm_zero, zero_mul],
      hg_prop, hg_lsc, 0, fun u ↦ ?_⟩
    rw [compositeObj_apply]
    exact add_nonneg (EReal.coe_le_coe_iff.2 (by dsimp [f]; positivity)) (hg_nn u)
  have hthresh : highOrderProxThreshold g 2 = ⊤ :=
    highOrderProxThreshold_eq_top_of_bddBelow (c := 0) two_pos hg_nn
  have hprox : IsProxRegularObjective g 1 := by
    rw [isProxRegularObjective_iff]
    refine ⟨fun x _ ↦ ?_, by rw [hthresh]; exact le_top⟩
    let ψE : EuclideanSpace ℝ (Fin 1) → ℝ := fun u ↦ chordQuad (u 0)
    have hψ_conv : ConvexOn ℝ Set.univ ψE := by
      refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
      simpa [ψE] using chordQuad_convexOn.2 trivial trivial ha hb hab
    have hψ_cont : ContinuousOn ψE Set.univ :=
      (chordQuad_continuous.comp L₁.continuous).continuousOn
    have hψ_prox : IsProxRegularAt (fun u ↦ (ψE u : EReal)) x :=
      isProxRegularAt_of_convexOn_continuousOn hψ_conv hψ_cont
    let q : EuclideanSpace ℝ (Fin 1) → ℝ := fun u ↦ -50 * ‖u‖ ^ 2
    have hq_lip : TauCeti.HasLipschitzGrad 100 q (fun u ↦ (-100 : ℝ) • u) := by
      refine ⟨by norm_num, fun u ↦ ?_, fun u v ↦ ?_⟩
      · have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦
            (-100 : ℝ) / 2 * ‖y‖ ^ 2 + 0) (innerSL ℝ ((-100 : ℝ) • u)) u :=
          hasGradientAt_iff_hasFDerivAt.1 (TauCeti.hasGradientAt_mul_norm_sq_add (-100) 0 u)
        exact h0.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
          dsimp only [q]; ring)
      · rw [← smul_sub, norm_smul, Real.norm_of_nonpos (by norm_num)]; norm_num
    have hg_eq : g = fun u ↦ (ψE u : EReal) + (q u : EReal) := by
      funext u; dsimp only [g, ψE, q]
      rw [hnorm_sq u, ← EReal.coe_add, sub_eq_add_neg]; ring_nf
    rw [hg_eq]
    exact hψ_prox.add_of_hasLipschitzGrad hq_lip
  have hnot_single : ¬ IsLocallySingleValuedLipschitzAt (pgMapStar f g 3) 0 := by
    intro hloc
    rw [pgMapStar_def] at hloc
    have hprox_loc : IsLocallySingleValuedLipschitzAt (highOrderProxOp g 2 (1 / 3)) 0 := by
      have heq := (isLocallySingleValuedLipschitzAt_pgMap_iff_proxOp hreg (mem_univ 0)
        (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) * 1 < 1)).1
        (by simpa using hloc)
      simpa [hf_grad] using heq
    obtain ⟨U, hU, K, t, ht_eq, ht_lip⟩ := isLocallySingleValuedLipschitzAt_iff.1 hprox_loc
    obtain ⟨δ, hδ, hball_U⟩ := Metric.mem_nhds_iff.1 hU
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ highOrderProxOp g 2 (1 / 3) 0 := by
      refine mem_highOrderProxOp_of_isMinOn
        (by rw [highOrderProxObj_apply, hg0]; exact EReal.coe_ne_bot _)
        (by rw [highOrderProxObj_apply, hg0]; exact EReal.coe_ne_top _)
        (isMinOn_univ_iff.2 fun w ↦ ?_)
      rw [highOrderProxObj_apply, highOrderProxObj_apply, hg0, sub_zero, norm_zero,
        Real.rpow_two, zero_pow two_ne_zero, zero_div, EReal.coe_zero, add_zero]
      exact add_nonneg (hg_nn w) (EReal.coe_le_coe_iff.2 (by positivity))
    have ht0 : t 0 = 0 := by
      have h1 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ ({t 0} : Set _) :=
        (ht_eq 0 (hball_U (Metric.mem_ball_self hδ))) ▸ h0_mem
      exact (Set.mem_singleton_iff.1 h1).symm
    have hno_mid : ∀ (k : ℤ) (u z : EuclideanSpace ℝ (Fin 1)),
        (2 : ℝ) ^ k < z 0 → z 0 < (2 : ℝ) ^ (k + 1) →
        z ∉ highOrderProxOp g 2 (1 / 3) u := by
      intro k u z hlo hhi hz_mem
      let η : ℝ := min (z 0 - (2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1) - z 0) / 2
      have hη : 0 < η := half_pos (lt_min (sub_pos.2 hlo) (sub_pos.2 hhi))
      let zPlus : EuclideanSpace ℝ (Fin 1) := z + η • EuclideanSpace.single 0 (1 : ℝ)
      let zMinus : EuclideanSpace ℝ (Fin 1) := z - η • EuclideanSpace.single 0 (1 : ℝ)
      have hzP0 : zPlus 0 = z 0 + η := by simp [zPlus]
      have hzM0 : zMinus 0 = z 0 - η := by simp [zMinus]
      have hpow_pos : 0 < (2 : ℝ) ^ k := by positivity
      have hzP_mem : (2 : ℝ) ^ k ≤ |zPlus 0| ∧ |zPlus 0| ≤ (2 : ℝ) ^ (k + 1) := by
        have hposP : 0 < zPlus 0 := by rw [hzP0]; linarith
        have hmin_r := min_le_right (z 0 - (2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1) - z 0)
        have hleP : zPlus 0 ≤ (2 : ℝ) ^ (k + 1) := by
          rw [hzP0]; dsimp only [η]; linarith
        rw [abs_of_pos hposP]
        exact ⟨by rw [hzP0]; linarith, hleP⟩
      have hzM_mem : (2 : ℝ) ^ k ≤ |zMinus 0| ∧ |zMinus 0| ≤ (2 : ℝ) ^ (k + 1) := by
        have hmin_l := min_le_left (z 0 - (2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1) - z 0)
        have hloM : (2 : ℝ) ^ k ≤ zMinus 0 := by
          rw [hzM0]; dsimp only [η]; linarith
        have hposM : 0 < zMinus 0 := hpow_pos.trans_le hloM
        have hhiM : zMinus 0 ≤ (2 : ℝ) ^ (k + 1) := by rw [hzM0]; linarith
        rw [abs_of_pos hposM]
        exact ⟨hloM, hhiM⟩
      have hz_mem' : (2 : ℝ) ^ k ≤ |z 0| ∧ |z 0| ≤ (2 : ℝ) ^ (k + 1) := by
        have hposZ : 0 < z 0 := hpow_pos.trans hlo
        rw [abs_of_pos hposZ]; exact ⟨hlo.le, hhi.le⟩
      have hmin_P := isMinOn_univ_iff.1 (isMinOn_highOrderProxObj_of_mem_highOrderProxOp hz_mem)
        zPlus
      have hmin_M := isMinOn_univ_iff.1 (isMinOn_highOrderProxObj_of_mem_highOrderProxOp hz_mem)
        zMinus
      simp only [highOrderProxObj_apply, g, Real.rpow_two, hnorm_sq, PiLp.sub_apply,
        ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin_P hmin_M
      rw [chordQuad_eq_chordPiece_of_mem_Icc hz_mem'.1 hz_mem'.2,
        chordQuad_eq_chordPiece_of_mem_Icc hzP_mem.1 hzP_mem.2] at hmin_P
      rw [chordQuad_eq_chordPiece_of_mem_Icc hz_mem'.1 hz_mem'.2,
        chordQuad_eq_chordPiece_of_mem_Icc hzM_mem.1 hzM_mem.2] at hmin_M
      have hP0_nn : 0 ≤ zPlus 0 := by rw [hzP0]; linarith [hpow_pos.trans hlo]
      have hM0_nn : 0 ≤ zMinus 0 := by
        have hmin_l := min_le_left (z 0 - (2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1) - z 0)
        rw [hzM0]; dsimp only [η]; linarith [hpow_pos.le]
      have hZ0_nn : 0 ≤ z 0 := (hpow_pos.trans hlo).le
      dsimp only [chordPiece] at hmin_P hmin_M
      rw [abs_of_nonneg hP0_nn, abs_of_nonneg hZ0_nn, hzP0] at hmin_P
      rw [abs_of_nonneg hM0_nn, abs_of_nonneg hZ0_nn, hzM0] at hmin_M
      have hsum := add_le_add hmin_P hmin_M
      have hconc_id : (-97 : ℝ) * η ^ 2 =
          (((180 * (2 : ℝ) ^ k * (z 0 + η) - 120 * (2 : ℝ) ^ (2 * k) - 50 * (z 0 + η) ^ 2) +
            (u 0 - (z 0 + η)) ^ 2 / (2 * (1 / 3))) +
          ((180 * (2 : ℝ) ^ k * (z 0 - η) - 120 * (2 : ℝ) ^ (2 * k) - 50 * (z 0 - η) ^ 2) +
            (u 0 - (z 0 - η)) ^ 2 / (2 * (1 / 3)))) -
          2 * ((180 * (2 : ℝ) ^ k * z 0 - 120 * (2 : ℝ) ^ (2 * k) - 50 * (z 0) ^ 2) +
            (u 0 - z 0) ^ 2 / (2 * (1 / 3))) := by ring
      have hconc : 0 ≤ (-97 : ℝ) * η ^ 2 := by linarith
      nlinarith [sq_pos_of_pos hη]
    have hpow_lim : Tendsto (fun m : ℕ ↦ 4 * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 4
    obtain ⟨m₀, hm₀⟩ := ((tendsto_order.1 hpow_lim).2 δ hδ).exists
    let k₀ : ℤ := -(m₀ : ℤ)
    have h4_lt : 4 * (2 : ℝ) ^ k₀ < δ := by
      simpa [k₀, zpow_neg, zpow_natCast, inv_pow] using hm₀
    let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let u₀ : EuclideanSpace ℝ (Fin 1) := (4 * (2 : ℝ) ^ k₀) • e0
    have he0_norm : ‖e0‖ = 1 := by simp [e0]
    have hu₀_ball : u₀ ∈ Metric.ball 0 δ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, he0_norm, mul_one,
        Real.norm_of_nonneg (by positivity)]
      exact h4_lt
    have htu₀_mem : t u₀ ∈ highOrderProxOp g 2 (1 / 3) u₀ := by
      have h1 : t u₀ ∈ ({t u₀} : Set _) := Set.mem_singleton _
      rwa [← ht_eq u₀ (hball_U hu₀_ball)] at h1
    have htu₀_pos : 0 < (t u₀) 0 := by
      by_contra hle; push Not at hle
      let z₁ : EuclideanSpace ℝ (Fin 1) := ((2 : ℝ) ^ k₀) • e0
      have hz₁0 : z₁ 0 = (2 : ℝ) ^ k₀ := by simp [z₁, e0]
      have hu₀0 : u₀ 0 = 4 * (2 : ℝ) ^ k₀ := by simp [u₀, e0]
      have hmin_z₁ := isMinOn_univ_iff.1 (isMinOn_highOrderProxObj_of_mem_highOrderProxOp htu₀_mem)
        z₁
      simp only [highOrderProxObj_apply, Real.rpow_two, hnorm_sq, PiLp.sub_apply] at hmin_z₁
      have htu_ge : ((10 * ((t u₀) 0) ^ 2 : ℝ) : EReal) +
            (((u₀ 0 - (t u₀) 0) ^ 2 / (2 * (1 / 3)) : ℝ) : EReal) ≤
          g (t u₀) + (((u₀ 0 - (t u₀) 0) ^ 2 / (2 * (1 / 3)) : ℝ) : EReal) :=
        add_le_add (EReal.coe_le_coe_iff.2 (hg_lb (t u₀))) le_rfl
      have h_all := htu_ge.trans hmin_z₁
      rw [← EReal.coe_add, show g z₁ = (((10 * ((2 : ℝ) ^ k₀) ^ 2 : ℝ)) : EReal) from by
        dsimp only [g]; rw [hz₁0, chordQuad_at_zpow]; congr 1; ring, ← EReal.coe_add,
        EReal.coe_le_coe_iff, hz₁0, hu₀0] at h_all
      have hcross : 0 ≤ -(t u₀) 0 * (4 * (2 : ℝ) ^ k₀) :=
        mul_nonneg (neg_nonneg.2 hle) (by positivity)
      have hpow_pos : 0 < ((2 : ℝ) ^ k₀) ^ 2 := by positivity
      have hexp_lhs : 10 * ((t u₀) 0) ^ 2 + (4 * (2 : ℝ) ^ k₀ - (t u₀) 0) ^ 2 / (2 * (1 / 3)) =
          (23 / 2 : ℝ) * ((t u₀) 0) ^ 2 + 24 * ((2 : ℝ) ^ k₀) ^ 2 +
            3 * ((-(t u₀) 0) * (4 * (2 : ℝ) ^ k₀)) := by ring
      have hexp_rhs : 10 * ((2 : ℝ) ^ k₀) ^ 2 + (4 * (2 : ℝ) ^ k₀ - (2 : ℝ) ^ k₀) ^ 2 /
          (2 * (1 / 3)) = (47 / 2 : ℝ) * ((2 : ℝ) ^ k₀) ^ 2 := by ring
      rw [hexp_lhs, hexp_rhs] at h_all
      linarith [sq_nonneg ((t u₀) 0), hcross, hpow_pos]
    have h2pow_lim : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨m₁, hm₁⟩ := ((tendsto_order.1 h2pow_lim).2 ((t u₀) 0 / 2) (half_pos htu₀_pos)).exists
    let k₁ : ℤ := -(m₁ : ℤ)
    have hk₁_lt : (2 : ℝ) ^ (k₁ + 1) < (t u₀) 0 := by
      have hk1 : (2 : ℝ) ^ (k₁ + 1) = 2 * (1 / 2 : ℝ) ^ m₁ := by
        rw [zpow_add_one₀ two_ne_zero]; simp [k₁, zpow_neg, zpow_natCast, inv_pow]; ring
      linarith
    let yTarget : ℝ := (3 / 2 : ℝ) * (2 : ℝ) ^ k₁
    have hy_lo : (2 : ℝ) ^ k₁ < yTarget := by
      have hp : 0 < (2 : ℝ) ^ k₁ := by positivity
      dsimp only [yTarget]; linarith
    have hy_hi : yTarget < (2 : ℝ) ^ (k₁ + 1) := by
      have h1 : (2 : ℝ) ^ (k₁ + 1) = 2 * (2 : ℝ) ^ k₁ := by
        rw [zpow_add_one₀ two_ne_zero]; ring
      have hp : 0 < (2 : ℝ) ^ k₁ := by positivity
      dsimp only [yTarget]; linarith
    let φ : ℝ → ℝ := fun s ↦ (t (s • e0)) 0
    have hseg : ∀ s ∈ Icc 0 (4 * (2 : ℝ) ^ k₀), s • e0 ∈ Metric.ball 0 δ := fun s hs ↦ by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, he0_norm, mul_one, Real.norm_of_nonneg hs.1]
      exact hs.2.trans_lt h4_lt
    have hφ_cont : ContinuousOn φ (Icc 0 (4 * (2 : ℝ) ^ k₀)) := fun s hs ↦ by
      have hcont_t : ContinuousOn t (Metric.ball 0 δ) := (ht_lip.mono hball_U).continuousOn
      have hcont_s : ContinuousOn (fun r : ℝ ↦ r • e0) (Icc 0 (4 * (2 : ℝ) ^ k₀)) :=
        (continuous_id.smul continuous_const).continuousOn
      exact (L₁.continuous.continuousAt.comp_continuousWithinAt
        (hcont_t.comp hcont_s hseg s hs))
    have hφ0 : φ 0 = 0 := by simp [φ, ht0]
    have hφu : φ (4 * (2 : ℝ) ^ k₀) = (t u₀) 0 := rfl
    have hy_mem : yTarget ∈ Icc (φ 0) (φ (4 * (2 : ℝ) ^ k₀)) := by
      rw [hφ0, hφu]
      exact ⟨(by positivity : 0 < (2 : ℝ) ^ k₁).le.trans hy_lo.le, (hy_hi.trans hk₁_lt).le⟩
    obtain ⟨s, hs_mem, hs_eq⟩ :=
      intermediate_value_Icc (show (0 : ℝ) ≤ 4 * (2 : ℝ) ^ k₀ by positivity) hφ_cont hy_mem
    have hts_mem : t (s • e0) ∈ highOrderProxOp g 2 (1 / 3) (s • e0) := by
      have h1 : t (s • e0) ∈ ({t (s • e0)} : Set _) := Set.mem_singleton _
      rwa [← ht_eq (s • e0) (hball_U (hseg s hs_mem))] at h1
    have hts0 : (t (s • e0)) 0 = yTarget := hs_eq
    exact hno_mid k₁ (s • e0) (t (s • e0)) (hts0 ▸ hy_lo) (hts0 ▸ hy_hi) hts_mem
  have hex_j6 : IsLocallySingleValuedLipschitzAt (pgMap f g (3⁻¹ * (1 / 2 : ℝ) ^ 6)) 0 := by
    let γ₆ : ℝ := 3⁻¹ * (1 / 2 : ℝ) ^ 6
    have hγ₆_pos : 0 < γ₆ := by positivity
    have hγ₆_eq : (2 * γ₆)⁻¹ = 96 := by dsimp [γ₆]; norm_num
    have hγ₆_lt_inv : γ₆ < 1 / 1 := by dsimp [γ₆]; norm_num
    have hγ₆_thresh : ENNReal.ofReal γ₆ < highOrderProxThreshold g 2 := by
      rw [hthresh]; exact ENNReal.coe_lt_top
    have hsc_pair : ∀ u₁ u₂ p₁ p₂ : EuclideanSpace ℝ (Fin 1),
        p₁ ∈ highOrderProxOp g 2 γ₆ u₁ → p₂ ∈ highOrderProxOp g 2 γ₆ u₂ →
        23 * (p₁ 0 - p₂ 0) ^ 2 ≤ 96 * (u₁ 0 - u₂ 0) * (p₁ 0 - p₂ 0) := by
      intro u₁ u₂ p₁ p₂ hp₁ hp₂
      let mid : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ) • (p₁ + p₂)
      have h1 := isMinOn_univ_iff.1 (isMinOn_highOrderProxObj_of_mem_highOrderProxOp hp₁) mid
      have h2 := isMinOn_univ_iff.1 (isMinOn_highOrderProxObj_of_mem_highOrderProxOp hp₂) mid
      simp only [highOrderProxObj_apply, g, Real.rpow_two, hnorm_sq, PiLp.sub_apply,
        ← EReal.coe_add, EReal.coe_le_coe_iff] at h1 h2
      have hmid0 : mid 0 = (1 / 2 : ℝ) * (p₁ 0 + p₂ 0) := by simp [mid]; ring
      have hγ₆_div : ∀ r : ℝ, r / (2 * γ₆) = r * 96 := fun r ↦ by rw [div_eq_mul_inv, hγ₆_eq]
      rw [hmid0, hγ₆_div, hγ₆_div] at h1 h2
      have hψ_mid_raw := chordQuad_convexOn.2 (Set.mem_univ (p₁ 0)) (Set.mem_univ (p₂ 0))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
      have hmid_eq : (1 / 2 : ℝ) * p₁ 0 + (1 / 2 : ℝ) * p₂ 0 =
          (1 / 2 : ℝ) * (p₁ 0 + p₂ 0) := by ring
      simp only [smul_eq_mul] at hψ_mid_raw
      rw [hmid_eq] at hψ_mid_raw
      exact hsc_alg (by linarith) h1 h2
    have hprox_lip :
        IsLocallySingleValuedLipschitzAt (highOrderProxOp g 2 γ₆) (0 - γ₆ • gradient f 0) := by
      refine isLocallySingleValuedLipschitzAt_iff.2
        ⟨Set.univ, Filter.univ_mem, (96 / 23 : ℝ≥0), proxSelection g γ₆, fun u _ ↦ ?_,
          LipschitzOnWith.of_dist_le_mul fun u₁ _ u₂ _ ↦ ?_⟩
      · obtain ⟨p, hp⟩ := nonempty_highOrderProxOp hg_prop hg_lsc one_lt_two hγ₆_pos hγ₆_thresh u
        have huniq : highOrderProxOp g 2 γ₆ u = {p} := by
          ext q; rw [Set.mem_singleton_iff]
          refine ⟨fun hq ↦ ?_, fun hq ↦ hq ▸ hp⟩
          have h0 := hsc_pair u u q p hq hp
          rw [sub_self, mul_zero, zero_mul] at h0
          have hsq0 : (q 0 - p 0) ^ 2 ≤ 0 := by linarith
          have h0_eq : q 0 = p 0 :=
            sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _)))
          ext i; fin_cases i; exact h0_eq
        rwa [proxSelection_eq_of_eq_singleton huniq]
      · obtain ⟨p₁, hp₁⟩ :=
          nonempty_highOrderProxOp hg_prop hg_lsc one_lt_two hγ₆_pos hγ₆_thresh u₁
        obtain ⟨p₂, hp₂⟩ :=
          nonempty_highOrderProxOp hg_prop hg_lsc one_lt_two hγ₆_pos hγ₆_thresh u₂
        have h1 : highOrderProxOp g 2 γ₆ u₁ = {p₁} := by
          ext q; rw [Set.mem_singleton_iff]
          refine ⟨fun hq ↦ ?_, fun hq ↦ hq ▸ hp₁⟩
          have h0 := hsc_pair u₁ u₁ q p₁ hq hp₁
          rw [sub_self, mul_zero, zero_mul] at h0
          have hsq0 : (q 0 - p₁ 0) ^ 2 ≤ 0 := by linarith
          have h0_eq : q 0 = p₁ 0 :=
            sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _)))
          ext i; fin_cases i; exact h0_eq
        have h2 : highOrderProxOp g 2 γ₆ u₂ = {p₂} := by
          ext q; rw [Set.mem_singleton_iff]
          refine ⟨fun hq ↦ ?_, fun hq ↦ hq ▸ hp₂⟩
          have h0 := hsc_pair u₂ u₂ q p₂ hq hp₂
          rw [sub_self, mul_zero, zero_mul] at h0
          have hsq0 : (q 0 - p₂ 0) ^ 2 ≤ 0 := by linarith
          have h0_eq : q 0 = p₂ 0 :=
            sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _)))
          ext i; fin_cases i; exact h0_eq
        rw [proxSelection_eq_of_eq_singleton h1, proxSelection_eq_of_eq_singleton h2, dist_eq_norm,
          dist_eq_norm, ← fin1IsoCluster.norm_map, ← fin1IsoCluster.norm_map, Real.norm_eq_abs,
          Real.norm_eq_abs]
        change |p₁ 0 - p₂ 0| ≤ ((96 / 23 : ℝ≥0) : ℝ) * |u₁ 0 - u₂ 0|
        have hsc := hsc_pair u₁ u₂ p₁ p₂ hp₁ hp₂
        have hcs : 96 * (u₁ 0 - u₂ 0) * (p₁ 0 - p₂ 0) ≤
            96 * |u₁ 0 - u₂ 0| * |p₁ 0 - p₂ 0| := by
          have := mul_le_mul_of_nonneg_left (le_abs_self ((u₁ 0 - u₂ 0) * (p₁ 0 - p₂ 0)))
            (by norm_num : (0 : ℝ) ≤ 96)
          rw [abs_mul] at this; linarith
        have habs_le : 23 * |p₁ 0 - p₂ 0| ^ 2 ≤ 96 * |u₁ 0 - u₂ 0| * |p₁ 0 - p₂ 0| := by
          rw [sq_abs]; exact hsc.trans hcs
        by_cases hp0 : |p₁ 0 - p₂ 0| = 0
        · rw [hp0]; positivity
        · have hpos : 0 < |p₁ 0 - p₂ 0| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hp0)
          have hdiv := le_of_mul_le_mul_right (by linarith :
            (23 * |p₁ 0 - p₂ 0|) * |p₁ 0 - p₂ 0| ≤ (96 * |u₁ 0 - u₂ 0|) * |p₁ 0 - p₂ 0|) hpos
          push_cast; linarith
    exact (isLocallySingleValuedLipschitzAt_pgMap_iff_proxOp hreg (mem_univ 0) hγ₆_pos
      (by dsimp only [γ₆]; norm_num : γ₆ * 1 < 1)).2 hprox_lip
  classical
  have hex_m : ∃ j : ℕ, IsLocallySingleValuedLipschitzAt (pgMap f g (3⁻¹ * (1 / 2 : ℝ) ^ j)) 0 :=
    ⟨6, hex_j6⟩
  let m₀ : ℕ := Nat.find hex_m
  have hm₀_least : IsLeast
      {j : ℕ | IsLocallySingleValuedLipschitzAt (pgMap f g (3⁻¹ * (1 / 2 : ℝ) ^ j)) 0} m₀ :=
    ⟨Nat.find_spec hex_m, fun j hj ↦ not_lt.1 fun hlt ↦ Nat.find_min hex_m hlt hj⟩
  have hm₀_ne : m₀ ≠ 0 := fun h0 ↦
    hnot_single (by simpa [pgMapStar_def, h0] using hm₀_least.1)
  let γTilde₀ : ℝ := 3⁻¹ * (1 / 2 : ℝ) ^ m₀
  have hγTilde₀_pos : 0 < γTilde₀ := by positivity
  have hγTilde₀_lt : γTilde₀ < 1 / 1 := by
    have hp : (1 / 2 : ℝ) ^ m₀ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    dsimp only [γTilde₀]; linarith
  obtain ⟨H₀, hH₀⟩ := nonempty_fbeGenHessian hreg hγTilde₀_pos hγTilde₀_lt (mem_univ 0)
    hm₀_least.1
  have h0_pg1 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ pgMap f g (1 / (1 + 1)) 0 := by
    rw [mem_pgMap_iff, hf_grad, smul_zero, sub_zero]
    refine mem_highOrderProxOp_of_isMinOn
      (by rw [highOrderProxObj_apply, hg0]; exact EReal.coe_ne_bot _)
      (by rw [highOrderProxObj_apply, hg0]; exact EReal.coe_ne_top _)
      (isMinOn_univ_iff.2 fun w ↦ ?_)
    rw [highOrderProxObj_apply, highOrderProxObj_apply, hg0, sub_zero, norm_zero,
      Real.rpow_two, zero_pow two_ne_zero, zero_div, EReal.coe_zero, add_zero]
    exact add_nonneg (hg_nn w) (EReal.coe_le_coe_iff.2 (by positivity))
  have h0_prox1 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ highOrderProxOp g 2 (1 / (1 + 1)) 0 := by
    have h := mem_pgMap_iff.1 h0_pg1
    rwa [hf_grad, smul_zero, sub_zero] at h
  have h0_pg_star : (0 : EuclideanSpace ℝ (Fin 1)) ∈ pgMap f g γTilde₀ 0 := by
    rw [mem_pgMap_iff, hf_grad, smul_zero, sub_zero]
    refine mem_highOrderProxOp_of_isMinOn
      (by rw [highOrderProxObj_apply, hg0]; exact EReal.coe_ne_bot _)
      (by rw [highOrderProxObj_apply, hg0]; exact EReal.coe_ne_top _)
      (isMinOn_univ_iff.2 fun w ↦ ?_)
    rw [highOrderProxObj_apply, highOrderProxObj_apply, hg0, sub_zero, norm_zero,
      Real.rpow_two, zero_pow two_ne_zero, zero_div, EReal.coe_zero, add_zero]
    exact add_nonneg (hg_nn w) (EReal.coe_le_coe_iff.2 (by positivity))
  have hpgSel0 : pgSelection f g γTilde₀ 0 = 0 := by
    have hsing : pgMap f g γTilde₀ 0 = {0} := by
      obtain ⟨U, hU, _, t, ht_eq, _⟩ := isLocallySingleValuedLipschitzAt_iff.1 hm₀_least.1
      have h0U : (0 : EuclideanSpace ℝ (Fin 1)) ∈ U := mem_of_mem_nhds hU
      have ht0_eq : t 0 = 0 := (Set.mem_singleton_iff.1 ((ht_eq 0 h0U) ▸ h0_pg_star)).symm
      rw [ht_eq 0 h0U, ht0_eq]
    exact pgSelection_eq_of_eq_singleton hsing
  have hres0 : pgResidual f g γTilde₀ 0 = 0 := by
    rw [pgResidual_def, hpgSel0, sub_zero, smul_zero]
  have hstep : IsPGSSNStep O f g (1 / 2) 1 1 1 3 (1 / 2) (1 / 4) 1 2 1 2
      0 0 0 0 (1 / (1 + 1)) γTilde₀ 1 1 H₀ m₀ 0 := by
    rw [isPGSSNStep_def]
    refine ⟨mem_univ 0, ⟨le_rfl, by norm_num⟩, h0_pg1, ?_, rfl, hm₀_least, hH₀,
      ⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩, ?_, ?_, ?_, ?_⟩
    · rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero]
      have hfbe0 : forwardBackwardEnvelope f g (1 / (1 + 1)) 0 = 0 := by
        rw [forwardBackwardEnvelope_eq_add_highOrderMoreauEnv f g (by norm_num) 0,
          show f 0 = 0 by simp [f], hf_grad, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero,
          smul_zero, sub_zero, EReal.coe_zero, zero_add,
          ← EReal.coe_toReal (highOrderMoreauEnv_ne_top hg_prop 2 (1 / (1 + 1)) 0)
            (highOrderMoreauEnv_two_ne_bot hg_prop (by norm_num)
              (by rw [hthresh]; exact ENNReal.coe_lt_top) 0),
          toReal_highOrderMoreauEnv_eq_of_mem_highOrderProxOp h0_prox1, hg0]
        simp
      rw [compositeObj_apply, show f 0 = 0 by simp [f], hg0, EReal.coe_zero, add_zero, hfbe0,
        EReal.toReal_zero]
    · simp [hres0]
    · refine isMinOn_iff.2 fun d' hd' ↦ ?_
      rw [hres0, norm_zero, Real.zero_rpow (by norm_num), mul_zero, Metric.closedBall_zero,
        Set.mem_singleton_iff] at hd'
      subst hd'
      exact le_rfl
    · refine ⟨isSSNLineSearchAccepted_iff.2 ⟨mem_univ _, ?_⟩, fun j _ ↦ Nat.zero_le j⟩
      simp [ssnTrialPoint_zero, hres0]
    · simp [ssnTrialPoint_zero]
  refine ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1 / (1 + 1), fun _ ↦ γTilde₀,
    fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ H₀, fun _ ↦ m₀, fun _ ↦ 0,
    hreg, hprox, isPGSSNRun_iff.2 ⟨by rw [isPGSSNConstants_iff]; norm_num, fun _ ↦ hstep⟩,
    Bornology.isBounded_singleton.subset (fun u hu ↦ by rcases hu with ⟨k, rfl⟩; rfl),
    mem_seqClusterSet_of_tendsto_subseq strictMono_id tendsto_const_nhds,
    hnot_single, fun _ ↦ hm₀_ne⟩

/-- Genuine `ℝ¹` `PGSSN` counterexample showing that Proposition 4.1(ii)–(iii)
fail when the local prox-regularity modulus at `x* ∈ ω(x⁰)` is allowed to exceed `L̃`: taking
`f(x) = (1/2) ‖x‖²` (`L = 1`, `α = 1`, `L̃ = 3`) and `g(x) = ψ(x₀) - 50 x₀²` where `ψ` is the
convex chordal interpolant of `60 t²` on `{± 2^k}`, `g` is globally prox-regular (`100`-weakly
convex) with `g(x) ≥ 10 ‖x‖² ≥ 0`, and the constant `PGSSN` run `x^k = y^k = 0` satisfies all
Assumptions 1–3 with `0 ∈ ω(x⁰)`, yet `𝒯_{L̃⁻¹}` is not locally single-valued and Lipschitz at `0`
and `m_k ≥ 1` (`γ̃_k < L̃⁻¹`) for every `k`. -/
theorem counterexample_prop_supp_modulus_ge_lTilde :
    let O : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2
    let g : EuclideanSpace ℝ (Fin 1) → EReal :=
      fun u ↦ (((⨆ k : ℤ, (180 : ℝ) * (2 : ℝ) ^ k * |u 0| - 120 * (2 : ℝ) ^ (2 * k)) -
        50 * (u 0) ^ 2 : ℝ) : EReal)
    ∃ (x y d : ℕ → EuclideanSpace ℝ (Fin 1)) (γ γTilde σ ς : ℕ → ℝ)
      (H : ℕ → EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) (m l : ℕ → ℕ),
      IsCompositeRegular O f g 1 0 ∧ IsProxRegularObjective g 1 ∧
        IsPGSSNRun O f g (1 / 2) 1 1 1 3 (1 / 2) (1 / 4) 1 2 1 2
          x y d γ γTilde σ ς H m l ∧
        Bornology.IsBounded (Set.range x) ∧
        (0 : EuclideanSpace ℝ (Fin 1)) ∈ seqClusterSet x ∧
        ¬ IsLocallySingleValuedLipschitzAt (pgMapStar f g 3) 0 ∧
        ∀ k : ℕ, m k ≠ 0 := by
  intro O f g
  have hg_eq : g = fun u ↦ ((chordQuad (u 0) - 50 * (u 0) ^ 2 : ℝ) : EReal) :=
    funext fun u ↦ by dsimp only [g, chordQuad, chordPiece]
  rw [hg_eq]
  exact counterexample_prop_supp_core

end ModulusCounterexample

end Papers.arxiv_2509_05765
