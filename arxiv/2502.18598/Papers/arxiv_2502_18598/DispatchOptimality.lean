module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning Qi, Bolun Xu, "Locational Energy
   Storage Bid Bounds for Facilitating Social Welfare Convergence", arXiv:2502.18598 (v3),
   https://arxiv.org/abs/2502.18598, DOI: https://doi.org/10.1109/TEMPR.2025.3579671. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_18598.ChanceConstrainedDispatch

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# KKT Global Optimality Soundness for Multi-Period Dispatch

This module proves global optimality soundness of the repaired Appendix A Karush–Kuhn–Tucker
(KKT) conditions (`IsKKTStationary`, paired with `CEDDuals.IsDualNonneg` and complementary
slackness) for both the deterministic Oracle Economic Dispatch (`IsOEDFeasible`) and the
deterministic reformulation of Chance-Constrained Economic Dispatch
(`IsCEDReformulatedFeasible`), establishing that any convex dispatch problem satisfying the
repaired KKT system attains its global minimum over all primal-feasible schedules, together with
explicit counterexamples refuting the literal eqs. (9a)–(9d) typography.

## Main declarations

- `IsKKTStationary.oedObjective_le_of_isOEDFeasible`: KKT soundness theorem for `IsOEDFeasible`.
- `IsKKTStationary.oedObjective_le_of_isCEDReformulatedFeasible`: KKT soundness theorem for
  `IsCEDReformulatedFeasible`.
- `exists_nondegenerate_ced_optimal_witness`: concrete 2-bus, 1-line, 2-generator, 1-storage,
  2-period witness certified globally optimal across all feasible schedules.
- `counterexample_appendix1_kkt_eq9`: disproof of literal Appendix A eqs. (9b)–(9d) at a true
  2-period global optimum (`CCOP.tex:886-891`).
- `counterexample_appendix1_kkt_eq9_ramp`: disproof of literal Appendix A eq. (9a) without forward
  ramp coupling at a true 2-period global optimum (`CCOP.tex:884-885`).

## Source correspondence

- `CCOP.tex` (`arXiv:2502.18598v3`, Section III-A, Section III-D, Appendix A):
  OED eqs. `(1a)`–`(1k)`, CED deterministic reformulation eqs. `(5a)`–`(5c)`, and KKT conditions
  eqs. `(9a)`–`(9d)` (with repaired forward ramp coupling and un-duplicated SoC multipliers).
-/

public section

namespace Papers.arxiv_2502_18598

private def prevShift {H : ℕ} (c₀ : ℝ) (v : Fin H → ℝ) (t : Fin H) : ℝ :=
  match t with
  | ⟨0, _⟩ => c₀
  | ⟨k + 1, hk⟩ => v ⟨k, Nat.lt_of_succ_lt hk⟩

private def nextShift {H : ℕ} (a : Fin H → ℝ) (t : Fin H) : ℝ :=
  if h : t.val + 1 < H then a ⟨t.val + 1, h⟩ else 0

private lemma sum_shift_diff_mul_eq {H : ℕ} (c₀ : ℝ) (a v v' : Fin H → ℝ) :
    (∑ t : Fin H, a t * ((v' t - prevShift c₀ v' t) - (v t - prevShift c₀ v t))) =
      ∑ t : Fin H, (a t - nextShift a t) * (v' t - v t) := by
  cases H with
  | zero => simp
  | succ m =>
    have hL : (∑ t : Fin (m + 1), a t * ((v' t - prevShift c₀ v' t) - (v t - prevShift c₀ v t))) =
        (∑ t : Fin (m + 1), a t * (v' t - v t)) -
          ∑ t : Fin (m + 1), a t * (prevShift c₀ v' t - prevShift c₀ v t) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ by ring
    have hR : (∑ t : Fin (m + 1), (a t - nextShift a t) * (v' t - v t)) =
        (∑ t : Fin (m + 1), a t * (v' t - v t)) -
          ∑ t : Fin (m + 1), nextShift a t * (v' t - v t) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hL, hR]
    congr 1
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have h0 : a 0 * (prevShift c₀ v' 0 - prevShift c₀ v 0) = 0 := by
      have hp' : prevShift c₀ v' 0 = c₀ := rfl
      have hp : prevShift c₀ v 0 = c₀ := rfl
      rw [hp', hp, sub_self, mul_zero]
    have hLast : nextShift a (Fin.last m) * (v' (Fin.last m) - v (Fin.last m)) = 0 := by
      simp [nextShift]
    rw [h0, zero_add, hLast, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hNext : nextShift a k.castSucc = a k.succ := by
      simp [nextShift, Fin.val_castSucc]; rfl
    have hPrev' : prevShift c₀ v' k.succ = v' k.castSucc := rfl
    have hPrev : prevShift c₀ v k.succ = v k.castSucc := rfl
    rw [hNext, hPrev', hPrev]

private lemma sum_indicator_loc_mul {α N : Type*} [Fintype α] [Fintype N]
    (loc : α → N) (c : N → ℝ) (f : α → ℝ) :
    (∑ n : N, c n * ∑ i : α, ({j : α | loc j = n}).indicator f i) = ∑ i : α, c (loc i) * f i := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (loc i)]
  · simp [Set.indicator]
  · intro n _ hn
    simp [Set.indicator, hn.symm]
  · simp

private lemma sum_ptdf_nodal_diff {G S N L : Type*} [Fintype G] [Fintype S] [Fintype N]
    [Fintype L] {H : ℕ} (net : PowerNetwork G S N L) (duals : CEDDuals G S N L H)
    (d : N → Fin H → ℝ) (g g' : G → Fin H → ℝ) (p b p' b' : S → Fin H → ℝ) (t : Fin H) :
    (∑ l : L, (duals.omegaOver l t - duals.omegaUnder l t) *
        ((∑ n : N, net.ptdf l n * nodalInjection net d g' p' b' n t) -
         (∑ n : N, net.ptdf l n * nodalInjection net d g p b n t))) =
      (∑ i : G, (∑ l : L, net.ptdf l (net.genNode i) *
        (duals.omegaOver l t - duals.omegaUnder l t)) * (g' i t - g i t)) +
      ∑ s : S, (∑ l : L, net.ptdf l (net.storageNode s) *
        (duals.omegaOver l t - duals.omegaUnder l t)) * ((p' s t - p s t) - (b' s t - b s t)) := by
  classical
  have hDiffN : ∀ n : N,
      nodalInjection net d g' p' b' n t - nodalInjection net d g p b n t =
        (∑ i : G, ({j : G | net.genNode j = n}).indicator (fun j ↦ g' j t - g j t) i) +
          ∑ s : S, ({u : S | net.storageNode u = n}).indicator
            (fun u ↦ (p' u t - p u t) - (b' u t - b u t)) s := fun n ↦ by
    simp only [nodalInjection_apply]
    have h1 : (∑ i : G, ({j : G | net.genNode j = n}).indicator (fun j ↦ g' j t) i) -
        (∑ i : G, ({j : G | net.genNode j = n}).indicator (fun j ↦ g j t) i) =
        ∑ i : G, ({j : G | net.genNode j = n}).indicator (fun j ↦ g' j t - g j t) i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h : net.genNode j = n <;> simp [Set.indicator, h]
    have h2 : (∑ s : S, ({u : S | net.storageNode u = n}).indicator (fun u ↦ p' u t - b' u t) s) -
        (∑ s : S, ({u : S | net.storageNode u = n}).indicator (fun u ↦ p u t - b u t) s) =
        ∑ s : S, ({u : S | net.storageNode u = n}).indicator
          (fun u ↦ (p' u t - p u t) - (b' u t - b u t)) s := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases h : net.storageNode u = n <;> simp [Set.indicator, h]; ring
    linarith [h1, h2]
  have hLine : ∀ l : L,
      (∑ n : N, net.ptdf l n * nodalInjection net d g' p' b' n t) -
        (∑ n : N, net.ptdf l n * nodalInjection net d g p b n t) =
        (∑ i : G, net.ptdf l (net.genNode i) * (g' i t - g i t)) +
          ∑ s : S, net.ptdf l (net.storageNode s) * ((p' s t - p s t) - (b' s t - b s t)) := by
    intro l
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub, hDiffN, mul_add, Finset.sum_add_distrib]
    rw [sum_indicator_loc_mul net.genNode (net.ptdf l) (fun j ↦ g' j t - g j t),
      sum_indicator_loc_mul net.storageNode (net.ptdf l)
        (fun u ↦ (p' u t - p u t) - (b' u t - b u t))]
  simp_rw [hLine, mul_add, Finset.sum_add_distrib]
  congr 1
  · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
  · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ by ring

private lemma convexOn_deriv_mul_sub_le {f : ℝ → ℝ} (hConv : ConvexOn ℝ Set.univ f)
    {x y : ℝ} (hDiff : DifferentiableAt ℝ f x) :
    deriv f x * (y - x) ≤ f y - f x := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have h := hConv.deriv_le_slope (Set.mem_univ x) (Set.mem_univ y) hxy hDiff
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxy)] at h
    exact h
  · simp
  · have h := hConv.slope_le_deriv (Set.mem_univ y) (Set.mem_univ x) hyx hDiff
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hyx)] at h
    linarith

private lemma kkt_linearized_identity {G S N L : Type*} [Fintype G] [Fintype S] [Fintype N]
    [Fintype L] {H : ℕ} (net : PowerNetwork G S N L)
    (d : N → Fin H → ℝ) (sched sched' : OEDSchedule G S H) (duals : CEDDuals G S N L H)
    (hη : ∀ s, 0 < net.η s) (hKKT : IsKKTStationary net sched duals)
    (hSoC : ∀ s t, IsSoCBalancedAt net sched.p sched.b sched.e s t)
    (hSoC' : ∀ s t, IsSoCBalancedAt net sched'.p sched'.b sched'.e s t) :
    (∑ t : Fin H, ((∑ i : G, deriv (net.cost i) (sched.g i t) * (sched'.g i t - sched.g i t)) +
        ∑ s : S, net.degCost s *
          ((sched'.p s t - sched.p s t) + (sched'.b s t - sched.b s t)))) =
      (∑ t : Fin H, duals.lam t *
          (((∑ i : G, sched'.g i t) + ∑ s : S, (sched'.p s t - sched'.b s t)) -
           ((∑ i : G, sched.g i t) + ∑ s : S, (sched.p s t - sched.b s t)))) -
      (∑ t : Fin H, ∑ l : L, (duals.omegaOver l t - duals.omegaUnder l t) *
          ((∑ n : N, net.ptdf l n * nodalInjection net d sched'.g sched'.p sched'.b n t) -
           (∑ n : N, net.ptdf l n * nodalInjection net d sched.g sched.p sched.b n t))) +
      (∑ i : G, ∑ t : Fin H, duals.nuUnder i t * (sched'.g i t - sched.g i t)) -
      (∑ i : G, ∑ t : Fin H, duals.nuOver i t * (sched'.g i t - sched.g i t)) +
      (∑ i : G, ∑ t : Fin H, duals.kappaUnder i t *
          ((sched'.g i t - prevGen net sched'.g i t) - (sched.g i t - prevGen net sched.g i t))) -
      (∑ i : G, ∑ t : Fin H, duals.kappaOver i t *
          ((sched'.g i t - prevGen net sched'.g i t) - (sched.g i t - prevGen net sched.g i t))) +
      (∑ s : S, ∑ t : Fin H, duals.alphaUnder s t * (sched'.b s t - sched.b s t)) -
      (∑ s : S, ∑ t : Fin H, duals.alphaOver s t * (sched'.b s t - sched.b s t)) +
      (∑ s : S, ∑ t : Fin H, duals.betaUnder s t * (sched'.p s t - sched.p s t)) -
      (∑ s : S, ∑ t : Fin H, duals.betaOver s t * (sched'.p s t - sched.p s t)) +
      (∑ s : S, ∑ t : Fin H, duals.iotaUnder s t * (sched'.e s t - sched.e s t)) -
      (∑ s : S, ∑ t : Fin H, duals.iotaOver s t * (sched'.e s t - sched.e s t)) := by
  have hNextKU : ∀ i : G, nextShift (duals.kappaUnder i) = nextKappaUnder duals i := fun i ↦ by
    ext t; rw [nextKappaUnder_def]; rfl
  have hNextKO : ∀ i : G, nextShift (duals.kappaOver i) = nextKappaOver duals i := fun i ↦ by
    ext t; rw [nextKappaOver_def]; rfl
  have hNextTh : ∀ s : S, nextShift (duals.theta s) = nextTheta duals s := fun s ↦ by
    ext t; rw [nextTheta_def]; rfl
  have hPrevG : ∀ (g : G → Fin H → ℝ) (i : G), prevShift (net.gInit i) (g i) = prevGen net g i :=
    fun g i ↦ by ext t; rcases t with ⟨_ | k, hk⟩ <;> simp [prevShift, prevGen_def]
  have hPrevE : ∀ (e : S → Fin H → ℝ) (s : S), prevShift (net.eInit s) (e s) = prevSoC net e s :=
    fun e s ↦ by ext t; rcases t with ⟨_ | k, hk⟩ <;> simp [prevShift, prevSoC_def]
  have hKappaUnder : ∀ i : G,
      (∑ t : Fin H, (duals.kappaUnder i t - nextKappaUnder duals i t) *
        (sched'.g i t - sched.g i t)) =
      ∑ t : Fin H, duals.kappaUnder i t *
        ((sched'.g i t - prevGen net sched'.g i t) -
         (sched.g i t - prevGen net sched.g i t)) := fun i ↦ by
    have hEq := sum_shift_diff_mul_eq (net.gInit i) (duals.kappaUnder i) (sched.g i) (sched'.g i)
    rw [hNextKU i, hPrevG sched'.g i, hPrevG sched.g i] at hEq
    exact hEq.symm
  have hKappaOver : ∀ i : G,
      (∑ t : Fin H, (duals.kappaOver i t - nextKappaOver duals i t) *
        (sched'.g i t - sched.g i t)) =
      ∑ t : Fin H, duals.kappaOver i t *
        ((sched'.g i t - prevGen net sched'.g i t) -
         (sched.g i t - prevGen net sched.g i t)) := fun i ↦ by
    have hEq := sum_shift_diff_mul_eq (net.gInit i) (duals.kappaOver i) (sched.g i) (sched'.g i)
    rw [hNextKO i, hPrevG sched'.g i, hPrevG sched.g i] at hEq
    exact hEq.symm
  have hTheta : ∀ s : S,
      (∑ t : Fin H, (duals.theta s t - nextTheta duals s t) * (sched'.e s t - sched.e s t)) =
      ∑ t : Fin H, (duals.theta s t * net.η s * (sched'.b s t - sched.b s t) -
        (duals.theta s t / net.η s) * (sched'.p s t - sched.p s t)) := fun s ↦ by
    have hEq := sum_shift_diff_mul_eq (net.eInit s) (duals.theta s) (sched.e s) (sched'.e s)
    rw [hNextTh s, hPrevE sched'.e s, hPrevE sched.e s] at hEq
    rw [← hEq]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hb1 := (isSoCBalancedAt_iff net sched.p sched.b sched.e s t).mp (hSoC s t)
    have hb2 := (isSoCBalancedAt_iff net sched'.p sched'.b sched'.e s t).mp (hSoC' s t)
    rw [hb1, hb2]
    ring
  have hCost : ∀ (i : G) (t : Fin H),
      deriv (net.cost i) (sched.g i t) * (sched'.g i t - sched.g i t) =
      (-(∑ l : L, net.ptdf l (net.genNode i) * (duals.omegaOver l t - duals.omegaUnder l t)) +
        duals.lam t + duals.nuUnder i t - duals.nuOver i t +
        (duals.kappaUnder i t - nextKappaUnder duals i t) -
        (duals.kappaOver i t - nextKappaOver duals i t)) * (sched'.g i t - sched.g i t) :=
    fun i t ↦ by
      have hs : deriv (net.cost i) (sched.g i t) =
          -(∑ l : L, net.ptdf l (net.genNode i) * (duals.omegaOver l t - duals.omegaUnder l t)) +
            duals.lam t + duals.nuUnder i t - duals.nuOver i t +
            (duals.kappaUnder i t - nextKappaUnder duals i t) -
            (duals.kappaOver i t - nextKappaOver duals i t) := by
        linarith [hKKT.genStationarity i t]
      rw [hs]
  have hDegB : ∀ (s : S) (t : Fin H),
      net.degCost s * (sched'.b s t - sched.b s t) =
      ((∑ l : L, net.ptdf l (net.storageNode s) * (duals.omegaOver l t - duals.omegaUnder l t)) +
        duals.alphaUnder s t - duals.alphaOver s t - duals.lam t +
        duals.theta s t * net.η s) * (sched'.b s t - sched.b s t) := fun s t ↦ by
    have hs : net.degCost s =
        (∑ l : L, net.ptdf l (net.storageNode s) * (duals.omegaOver l t - duals.omegaUnder l t)) +
          duals.alphaUnder s t - duals.alphaOver s t - duals.lam t +
          duals.theta s t * net.η s := by
      linarith [hKKT.chargeStationarity s t]
    rw [hs]
  have hDegP : ∀ (s : S) (t : Fin H),
      net.degCost s * (sched'.p s t - sched.p s t) =
      (-(∑ l : L, net.ptdf l (net.storageNode s) * (duals.omegaOver l t - duals.omegaUnder l t)) +
        duals.betaUnder s t - duals.betaOver s t + duals.lam t -
        duals.theta s t / net.η s) * (sched'.p s t - sched.p s t) := fun s t ↦ by
    have hs : net.degCost s =
        -(∑ l : L, net.ptdf l (net.storageNode s) * (duals.omegaOver l t - duals.omegaUnder l t)) +
          duals.betaUnder s t - duals.betaOver s t + duals.lam t -
          duals.theta s t / net.η s := by
      linarith [hKKT.dischargeStationarity s t]
    rw [hs]
  have hSoc0 : ∀ (s : S) (t : Fin H),
      (duals.theta s t - nextTheta duals s t - duals.iotaUnder s t + duals.iotaOver s t) *
        (sched'.e s t - sched.e s t) = 0 := fun s t ↦ by
    rw [hKKT.socStationarity s t, zero_mul]
  have hL : (∑ t : Fin H,
      ((∑ i : G, deriv (net.cost i) (sched.g i t) * (sched'.g i t - sched.g i t)) +
      ∑ s : S, net.degCost s * ((sched'.p s t - sched.p s t) + (sched'.b s t - sched.b s t)))) =
      (∑ t : Fin H, ((∑ i : G, deriv (net.cost i) (sched.g i t) * (sched'.g i t - sched.g i t)) +
        ∑ s : S, (net.degCost s * (sched'.p s t - sched.p s t) +
          net.degCost s * (sched'.b s t - sched.b s t) -
          (duals.theta s t - nextTheta duals s t - duals.iotaUnder s t + duals.iotaOver s t) *
            (sched'.e s t - sched.e s t)))) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hSoc0 s t]
    ring
  rw [hL]
  simp_rw [hCost, hDegB, hDegP]
  have hPtdf := fun t ↦ sum_ptdf_nodal_diff net duals d sched.g sched'.g sched.p sched.b
    sched'.p sched'.b t
  have hPtdfSum : (∑ t : Fin H, ∑ l : L, (duals.omegaOver l t - duals.omegaUnder l t) *
      ((∑ n : N, net.ptdf l n * nodalInjection net d sched'.g sched'.p sched'.b n t) -
       (∑ n : N, net.ptdf l n * nodalInjection net d sched.g sched.p sched.b n t))) =
      (∑ i : G, ∑ t : Fin H,
        (∑ l : L, net.ptdf l (net.genNode i) * (duals.omegaOver l t - duals.omegaUnder l t)) *
          (sched'.g i t - sched.g i t)) +
      ∑ s : S, ∑ t : Fin H,
        ((∑ l : L, net.ptdf l (net.storageNode s) * (duals.omegaOver l t - duals.omegaUnder l t)) *
          (sched'.p s t - sched.p s t) -
         (∑ l : L, net.ptdf l (net.storageNode s) * (duals.omegaOver l t - duals.omegaUnder l t)) *
          (sched'.b s t - sched.b s t)) := by
    simp_rw [hPtdf, Finset.sum_add_distrib, mul_sub]
    rw [Finset.sum_comm, @Finset.sum_comm _ _ S]
  have hLamSum : (∑ t : Fin H, duals.lam t *
      (((∑ i : G, sched'.g i t) + ∑ s : S, (sched'.p s t - sched'.b s t)) -
       ((∑ i : G, sched.g i t) + ∑ s : S, (sched.p s t - sched.b s t)))) =
      (∑ i : G, ∑ t : Fin H, duals.lam t * (sched'.g i t - sched.g i t)) +
        ∑ s : S, ∑ t : Fin H, (duals.lam t * (sched'.p s t - sched.p s t) -
          duals.lam t * (sched'.b s t - sched.b s t)) := by
    have hLam : ∀ t : Fin H, duals.lam t *
        (((∑ i : G, sched'.g i t) + ∑ s : S, (sched'.p s t - sched'.b s t)) -
         ((∑ i : G, sched.g i t) + ∑ s : S, (sched.p s t - sched.b s t))) =
        (∑ i : G, duals.lam t * (sched'.g i t - sched.g i t)) +
          ∑ s : S, (duals.lam t * (sched'.p s t - sched.p s t) -
            duals.lam t * (sched'.b s t - sched.b s t)) := fun t ↦ by
      have hDiff : ((∑ i : G, sched'.g i t) + ∑ s : S, (sched'.p s t - sched'.b s t)) -
          ((∑ i : G, sched.g i t) + ∑ s : S, (sched.p s t - sched.b s t)) =
          (∑ i : G, (sched'.g i t - sched.g i t)) +
            ∑ s : S, ((sched'.p s t - sched.p s t) - (sched'.b s t - sched.b s t)) := by
        simp only [Finset.sum_sub_distrib]; ring
      rw [hDiff, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ by ring
    simp_rw [hLam, Finset.sum_add_distrib]
    rw [Finset.sum_comm, @Finset.sum_comm _ _ S]
  rw [hPtdfSum, hLamSum]
  simp only [add_mul, sub_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]
  have hNextKU_sum :
      (∑ t : Fin H, ∑ i : G, nextKappaUnder duals i t * (sched'.g i t - sched.g i t)) =
      (∑ i : G, ∑ t : Fin H, duals.kappaUnder i t * (sched'.g i t - sched.g i t)) -
      ∑ i : G, ∑ t : Fin H, duals.kappaUnder i t *
        ((sched'.g i t - prevGen net sched'.g i t) -
         (sched.g i t - prevGen net sched.g i t)) := by
    rw [Finset.sum_comm]
    have hSub : ∀ i : G,
        (∑ t : Fin H, nextKappaUnder duals i t * (sched'.g i t - sched.g i t)) =
        (∑ t : Fin H, duals.kappaUnder i t * (sched'.g i t - sched.g i t)) -
        ∑ t : Fin H, duals.kappaUnder i t *
          ((sched'.g i t - prevGen net sched'.g i t) -
           (sched.g i t - prevGen net sched.g i t)) := fun i ↦ by
      have h := hKappaUnder i
      simp_rw [sub_mul, Finset.sum_sub_distrib] at h
      linarith [h]
    simp_rw [hSub, Finset.sum_sub_distrib]
  have hNextKO_sum :
      (∑ t : Fin H, ∑ i : G, nextKappaOver duals i t * (sched'.g i t - sched.g i t)) =
      (∑ i : G, ∑ t : Fin H, duals.kappaOver i t * (sched'.g i t - sched.g i t)) -
      ∑ i : G, ∑ t : Fin H, duals.kappaOver i t *
        ((sched'.g i t - prevGen net sched'.g i t) -
         (sched.g i t - prevGen net sched.g i t)) := by
    rw [Finset.sum_comm]
    have hSub : ∀ i : G,
        (∑ t : Fin H, nextKappaOver duals i t * (sched'.g i t - sched.g i t)) =
        (∑ t : Fin H, duals.kappaOver i t * (sched'.g i t - sched.g i t)) -
        ∑ t : Fin H, duals.kappaOver i t *
          ((sched'.g i t - prevGen net sched'.g i t) -
           (sched.g i t - prevGen net sched.g i t)) := fun i ↦ by
      have h := hKappaOver i
      simp_rw [sub_mul, Finset.sum_sub_distrib] at h
      linarith [h]
    simp_rw [hSub, Finset.sum_sub_distrib]
  have hNextTh_sum :
      (∑ t : Fin H, ∑ s : S, nextTheta duals s t * (sched'.e s t - sched.e s t)) =
      (∑ s : S, ∑ t : Fin H, duals.theta s t * (sched'.e s t - sched.e s t)) -
      ((∑ s : S, ∑ t : Fin H, duals.theta s t * net.η s * (sched'.b s t - sched.b s t)) -
        ∑ s : S, ∑ t : Fin H, duals.theta s t / net.η s * (sched'.p s t - sched.p s t)) := by
    rw [Finset.sum_comm]
    have hSub : ∀ s : S,
        (∑ t : Fin H, nextTheta duals s t * (sched'.e s t - sched.e s t)) =
        (∑ t : Fin H, duals.theta s t * (sched'.e s t - sched.e s t)) -
        ((∑ t : Fin H, duals.theta s t * net.η s * (sched'.b s t - sched.b s t)) -
          ∑ t : Fin H, duals.theta s t / net.η s * (sched'.p s t - sched.p s t)) := fun s ↦ by
      have h := hTheta s
      simp_rw [sub_mul, Finset.sum_sub_distrib] at h
      linarith [h]
    simp_rw [hSub, Finset.sum_sub_distrib]
  rw [hNextKU_sum, hNextKO_sum, hNextTh_sum]
  have swapG : ∀ f : G → Fin H → ℝ, (∑ t : Fin H, ∑ i : G, f i t) = ∑ i : G, ∑ t : Fin H, f i t :=
    fun f ↦ Finset.sum_comm
  have swapS : ∀ f : S → Fin H → ℝ, (∑ t : Fin H, ∑ s : S, f s t) = ∑ s : S, ∑ t : Fin H, f s t :=
    fun f ↦ Finset.sum_comm
  simp_rw [swapG, swapS]
  have _ := hη
  ring

private lemma kkt_common_duality_nonneg {G S N L : Type*} [Fintype G] [Fintype S] [Fintype N]
    [Fintype L] {H : ℕ} (net : PowerNetwork G S N L)
    (d : N → Fin H → ℝ) (sched sched' : OEDSchedule G S H) (duals : CEDDuals G S N L H)
    (hη : ∀ s, 0 < net.η s)
    (hConv : ∀ i : G, ConvexOn ℝ Set.univ (net.cost i))
    (hDiff : ∀ (i : G) (t : Fin H), DifferentiableAt ℝ (net.cost i) (sched.g i t))
    (hNonneg : duals.IsDualNonneg) (hKKT : IsKKTStationary net sched duals)
    (hGB' : ∀ i t, IsGenWithinBoundsAt net sched'.g sched'.r i t)
    (hGR' : ∀ i t, IsGenRampFeasibleAt net sched'.g i t)
    (hSP' : ∀ s t, IsStoragePowerFeasibleAt net sched'.p sched'.b s t)
    (hSB' : ∀ s t, IsSoCWithinBoundsAt net sched'.e s t)
    (hSoC : ∀ s t, IsSoCBalancedAt net sched.p sched.b sched.e s t)
    (hSoC' : ∀ s t, IsSoCBalancedAt net sched'.p sched'.b sched'.e s t)
    (hNuU_cs : ∀ i t, duals.nuUnder i t * (sched.g i t - net.gMin i) = 0)
    (hNuO_cs : ∀ i t, duals.nuOver i t * (net.gMax i - sched.r i t - sched.g i t) = 0)
    (hKU_cs : ∀ i t,
      duals.kappaUnder i t * (sched.g i t - prevGen net sched.g i t + net.rampDown i) = 0)
    (hKO_cs : ∀ i t,
      duals.kappaOver i t * (net.rampUp i - (sched.g i t - prevGen net sched.g i t)) = 0)
    (hAU_cs : ∀ s t, duals.alphaUnder s t * sched.b s t = 0)
    (hAO_cs : ∀ s t, duals.alphaOver s t * (net.pMax s - sched.b s t) = 0)
    (hBU_cs : ∀ s t, duals.betaUnder s t * sched.p s t = 0)
    (hBO_cs : ∀ s t, duals.betaOver s t * (net.pMax s - sched.p s t) = 0)
    (hIU_cs : ∀ s t, duals.iotaUnder s t * (sched.e s t - net.eMin s) = 0)
    (hIO_cs : ∀ s t, duals.iotaOver s t * (net.eMax s - sched.e s t) = 0)
    (hResTerm : ∀ t, 0 ≤ ∑ i : G, duals.nuOver i t * (sched'.r i t - sched.r i t))
    (hPB : 0 ≤ ∑ t : Fin H, duals.lam t *
      (((∑ i : G, sched'.g i t) + ∑ s : S, (sched'.p s t - sched'.b s t)) -
       ((∑ i : G, sched.g i t) + ∑ s : S, (sched.p s t - sched.b s t))))
    (hLF : (∑ t : Fin H, ∑ l : L, (duals.omegaOver l t - duals.omegaUnder l t) *
      ((∑ n : N, net.ptdf l n * nodalInjection net d sched'.g sched'.p sched'.b n t) -
       (∑ n : N, net.ptdf l n * nodalInjection net d sched.g sched.p sched.b n t))) ≤ 0) :
    oedObjective net sched ≤ oedObjective net sched' := by
  have hSub : oedObjective net sched' - oedObjective net sched =
      ∑ t : Fin H, ((∑ i : G, (net.cost i (sched'.g i t) - net.cost i (sched.g i t))) +
        ∑ s : S, net.degCost s *
          ((sched'.p s t - sched.p s t) + (sched'.b s t - sched.b s t))) := by
    simp only [oedObjective_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hG : (∑ i : G, net.cost i (sched'.g i t)) - (∑ i : G, net.cost i (sched.g i t)) =
        ∑ i : G, (net.cost i (sched'.g i t) - net.cost i (sched.g i t)) :=
      (Finset.sum_sub_distrib _ _).symm
    have hS : (∑ s : S, net.degCost s * (sched'.p s t + sched'.b s t)) -
        (∑ s : S, net.degCost s * (sched.p s t + sched.b s t)) =
        ∑ s : S, net.degCost s * ((sched'.p s t - sched.p s t) + (sched'.b s t - sched.b s t)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ by ring
    linarith [hG, hS]
  have hConvSum :
      (∑ t : Fin H, ((∑ i : G, deriv (net.cost i) (sched.g i t) * (sched'.g i t - sched.g i t)) +
        ∑ s : S, net.degCost s * ((sched'.p s t - sched.p s t) + (sched'.b s t - sched.b s t)))) ≤
      oedObjective net sched' - oedObjective net sched := by
    rw [hSub]
    refine Finset.sum_le_sum fun t _ ↦ add_le_add
      (Finset.sum_le_sum fun i _ ↦ convexOn_deriv_mul_sub_le (hConv i) (hDiff i t)) le_rfl
  have hNuU : 0 ≤ ∑ i : G, ∑ t : Fin H, duals.nuUnder i t * (sched'.g i t - sched.g i t) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun t _ ↦ by
      have h1 := ((isGenWithinBoundsAt_iff _ _ _ _ _).mp (hGB' i t)).1
      have hEq : duals.nuUnder i t * (sched'.g i t - sched.g i t) =
          duals.nuUnder i t * (sched'.g i t - net.gMin i) -
            duals.nuUnder i t * (sched.g i t - net.gMin i) := by ring
      rw [hEq, hNuU_cs i t, sub_zero]
      exact mul_nonneg (hNonneg.nuUnder_nonneg i t) (sub_nonneg.mpr h1)
  have hNuO : (∑ i : G, ∑ t : Fin H, duals.nuOver i t * (sched'.g i t - sched.g i t)) ≤ 0 := by
    have h1 : ∀ i t, duals.nuOver i t * (sched'.g i t - sched.g i t) =
        duals.nuOver i t * (net.gMax i - sched.r i t - sched.g i t) -
          duals.nuOver i t * (net.gMax i - sched'.r i t - sched'.g i t) -
          duals.nuOver i t * (sched'.r i t - sched.r i t) := fun i t ↦ by ring
    have hEq : (∑ i : G, ∑ t : Fin H, duals.nuOver i t * (sched'.g i t - sched.g i t)) =
        -(∑ i : G, ∑ t : Fin H, duals.nuOver i t * (net.gMax i - sched'.r i t - sched'.g i t)) -
          (∑ t : Fin H, ∑ i : G, duals.nuOver i t * (sched'.r i t - sched.r i t)) := by
      simp_rw [h1, hNuO_cs, zero_sub, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      congr 1
      exact Finset.sum_comm
    have hA : 0 ≤ ∑ i : G, ∑ t : Fin H,
        duals.nuOver i t * (net.gMax i - sched'.r i t - sched'.g i t) :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun t _ ↦
        mul_nonneg (hNonneg.nuOver_nonneg i t)
          (sub_nonneg.mpr ((isGenWithinBoundsAt_iff _ _ _ _ _).mp (hGB' i t)).2)
    have hB : 0 ≤ ∑ t : Fin H, ∑ i : G, duals.nuOver i t * (sched'.r i t - sched.r i t) :=
      Finset.sum_nonneg fun t _ ↦ hResTerm t
    linarith [hEq, hA, hB]
  have hKU : 0 ≤ ∑ i : G, ∑ t : Fin H, duals.kappaUnder i t *
      ((sched'.g i t - prevGen net sched'.g i t) - (sched.g i t - prevGen net sched.g i t)) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun t _ ↦ by
      have h1 := ((isGenRampFeasibleAt_iff _ _ _ _).mp (hGR' i t)).1
      have hEq : duals.kappaUnder i t *
          ((sched'.g i t - prevGen net sched'.g i t) - (sched.g i t - prevGen net sched.g i t)) =
          duals.kappaUnder i t * (sched'.g i t - prevGen net sched'.g i t + net.rampDown i) -
            duals.kappaUnder i t * (sched.g i t - prevGen net sched.g i t + net.rampDown i) := by
        ring
      rw [hEq, hKU_cs i t, sub_zero]
      exact mul_nonneg (hNonneg.kappaUnder_nonneg i t) (by linarith)
  have hKO : (∑ i : G, ∑ t : Fin H, duals.kappaOver i t *
      ((sched'.g i t - prevGen net sched'.g i t) - (sched.g i t - prevGen net sched.g i t))) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun t _ ↦ by
      have h2 := ((isGenRampFeasibleAt_iff _ _ _ _).mp (hGR' i t)).2
      have hEq : duals.kappaOver i t *
          ((sched'.g i t - prevGen net sched'.g i t) - (sched.g i t - prevGen net sched.g i t)) =
          -(duals.kappaOver i t * (net.rampUp i - (sched'.g i t - prevGen net sched'.g i t))) +
            duals.kappaOver i t * (net.rampUp i - (sched.g i t - prevGen net sched.g i t)) := by
        ring
      rw [hEq, hKO_cs i t, add_zero]
      exact neg_nonpos.mpr (mul_nonneg (hNonneg.kappaOver_nonneg i t) (by linarith))
  have hAU : 0 ≤ ∑ s : S, ∑ t : Fin H, duals.alphaUnder s t * (sched'.b s t - sched.b s t) :=
    Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun t _ ↦ by
      have h1 := ((isStoragePowerFeasibleAt_iff _ _ _ _ _).mp (hSP' s t)).1
      have hEq : duals.alphaUnder s t * (sched'.b s t - sched.b s t) =
          duals.alphaUnder s t * sched'.b s t - duals.alphaUnder s t * sched.b s t := by ring
      rw [hEq, hAU_cs s t, sub_zero]
      exact mul_nonneg (hNonneg.alphaUnder_nonneg s t) h1
  have hAO : (∑ s : S, ∑ t : Fin H, duals.alphaOver s t * (sched'.b s t - sched.b s t)) ≤ 0 :=
    Finset.sum_nonpos fun s _ ↦ Finset.sum_nonpos fun t _ ↦ by
      have h2 := ((isStoragePowerFeasibleAt_iff _ _ _ _ _).mp (hSP' s t)).2.1
      have hEq : duals.alphaOver s t * (sched'.b s t - sched.b s t) =
          -(duals.alphaOver s t * (net.pMax s - sched'.b s t)) +
            duals.alphaOver s t * (net.pMax s - sched.b s t) := by ring
      rw [hEq, hAO_cs s t, add_zero]
      exact neg_nonpos.mpr (mul_nonneg (hNonneg.alphaOver_nonneg s t) (by linarith))
  have hBU : 0 ≤ ∑ s : S, ∑ t : Fin H, duals.betaUnder s t * (sched'.p s t - sched.p s t) :=
    Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun t _ ↦ by
      have h3 := ((isStoragePowerFeasibleAt_iff _ _ _ _ _).mp (hSP' s t)).2.2.1
      have hEq : duals.betaUnder s t * (sched'.p s t - sched.p s t) =
          duals.betaUnder s t * sched'.p s t - duals.betaUnder s t * sched.p s t := by ring
      rw [hEq, hBU_cs s t, sub_zero]
      exact mul_nonneg (hNonneg.betaUnder_nonneg s t) h3
  have hBO : (∑ s : S, ∑ t : Fin H, duals.betaOver s t * (sched'.p s t - sched.p s t)) ≤ 0 :=
    Finset.sum_nonpos fun s _ ↦ Finset.sum_nonpos fun t _ ↦ by
      have h4 := ((isStoragePowerFeasibleAt_iff _ _ _ _ _).mp (hSP' s t)).2.2.2
      have hEq : duals.betaOver s t * (sched'.p s t - sched.p s t) =
          -(duals.betaOver s t * (net.pMax s - sched'.p s t)) +
            duals.betaOver s t * (net.pMax s - sched.p s t) := by ring
      rw [hEq, hBO_cs s t, add_zero]
      exact neg_nonpos.mpr (mul_nonneg (hNonneg.betaOver_nonneg s t) (by linarith))
  have hIU : 0 ≤ ∑ s : S, ∑ t : Fin H, duals.iotaUnder s t * (sched'.e s t - sched.e s t) :=
    Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun t _ ↦ by
      have h1 := ((isSoCWithinBoundsAt_iff _ _ _ _).mp (hSB' s t)).1
      have hEq : duals.iotaUnder s t * (sched'.e s t - sched.e s t) =
          duals.iotaUnder s t * (sched'.e s t - net.eMin s) -
            duals.iotaUnder s t * (sched.e s t - net.eMin s) := by ring
      rw [hEq, hIU_cs s t, sub_zero]
      exact mul_nonneg (hNonneg.iotaUnder_nonneg s t) (by linarith)
  have hIO : (∑ s : S, ∑ t : Fin H, duals.iotaOver s t * (sched'.e s t - sched.e s t)) ≤ 0 :=
    Finset.sum_nonpos fun s _ ↦ Finset.sum_nonpos fun t _ ↦ by
      have h2 := ((isSoCWithinBoundsAt_iff _ _ _ _).mp (hSB' s t)).2
      have hEq : duals.iotaOver s t * (sched'.e s t - sched.e s t) =
          -(duals.iotaOver s t * (net.eMax s - sched'.e s t)) +
            duals.iotaOver s t * (net.eMax s - sched.e s t) := by ring
      rw [hEq, hIO_cs s t, add_zero]
      exact neg_nonpos.mpr (mul_nonneg (hNonneg.iotaOver_nonneg s t) (by linarith))
  have hId := kkt_linearized_identity net d sched sched' duals hη hKKT hSoC hSoC'
  linarith

/-- **Global optimality soundness of KKT conditions for deterministic OED (eqs. (1a)–(1k))**:
when conventional generation costs are convex on `ℝ`, one-way storage efficiencies are positive,
and an OED-feasible schedule `sched` together with nonnegative dual multipliers `duals` satisfies
`IsKKTStationary`, `IsOEDComplementarySlackness`, and spinning-reserve stationarity/CS
(`hRes`), `sched` attains the global minimum `oedObjective` across all OED-feasible schedules
`sched'`. -/
theorem IsKKTStationary.oedObjective_le_of_isOEDFeasible {G S N L : Type*} [Fintype G] [Fintype S]
    [Fintype N] [Fintype L] {H : ℕ} {net : PowerNetwork G S N L} {d : N → Fin H → ℝ}
    {sched : OEDSchedule G S H} {duals : CEDDuals G S N L H}
    (hη : ∀ s, 0 < net.η s)
    (hConv : ∀ i : G, ConvexOn ℝ Set.univ (net.cost i))
    (hDiff : ∀ (i : G) (t : Fin H), DifferentiableAt ℝ (net.cost i) (sched.g i t))
    (hFeas : IsOEDFeasible net d sched)
    (hNonneg : duals.IsDualNonneg)
    (hKKT : IsKKTStationary net sched duals)
    (hCS : IsOEDComplementarySlackness net d sched duals)
    (hRes : ∀ t, ∃ ζ : ℝ, 0 ≤ ζ ∧ (∀ i, duals.nuOver i t = ζ) ∧
      ζ * ((∑ i : G, sched.r i t) - net.reserveRatio * ∑ n : N, d n t) = 0)
    {sched' : OEDSchedule G S H} (hFeas' : IsOEDFeasible net d sched') :
    oedObjective net sched ≤ oedObjective net sched' := by
  refine kkt_common_duality_nonneg net d sched sched' duals hη hConv hDiff hNonneg hKKT
    hFeas'.genBounds hFeas'.genRamp hFeas'.storagePower hFeas'.socBounds
    hFeas.socDynamics hFeas'.socDynamics hCS.nuUnder_cs hCS.nuOver_cs hCS.kappaUnder_cs
    hCS.kappaOver_cs hCS.alphaUnder_cs hCS.alphaOver_cs hCS.betaUnder_cs hCS.betaOver_cs
    hCS.iotaUnder_cs hCS.iotaOver_cs ?_ ?_ ?_
  · intro t
    obtain ⟨ζ, hζ, hNu, hResCS⟩ := hRes t
    have hEq : (∑ i : G, duals.nuOver i t * (sched'.r i t - sched.r i t)) =
        ζ * ((∑ i : G, sched'.r i t) - net.reserveRatio * ∑ n : N, d n t) -
          ζ * ((∑ i : G, sched.r i t) - net.reserveRatio * ∑ n : N, d n t) := by
      simp_rw [hNu, ← Finset.mul_sum, Finset.sum_sub_distrib]; ring
    rw [hEq, hResCS, sub_zero]
    have hRes' := (isReserveAdequateAt_iff net d sched'.r t).mp (hFeas'.reserve t)
    exact mul_nonneg hζ (sub_nonneg.mpr hRes')
  · apply le_of_eq
    symm
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have hB1 := (isPowerBalancedAt_iff d sched.g sched.p sched.b t).mp (hFeas.powerBalance t)
    have hB2 := (isPowerBalancedAt_iff d sched'.g sched'.p sched'.b t).mp (hFeas'.powerBalance t)
    rw [hB1, hB2, sub_self, mul_zero]
  · refine Finset.sum_nonpos fun t _ ↦ Finset.sum_nonpos fun l _ ↦ ?_
    let f := ∑ n : N, net.ptdf l n * nodalInjection net d sched.g sched.p sched.b n t
    let f' := ∑ n : N, net.ptdf l n * nodalInjection net d sched'.g sched'.p sched'.b n t
    have hLF' : |f'| ≤ net.fMax l :=
      (isLineFlowFeasibleAt_iff net d sched'.g sched'.p sched'.b l t).mp (hFeas'.lineFlow l t)
    have hBd : -net.fMax l ≤ f' ∧ f' ≤ net.fMax l := abs_le.mp hLF'
    have hCSO : duals.omegaOver l t * (net.fMax l - f) = 0 := hCS.omegaOver_cs l t
    have hCSU : duals.omegaUnder l t * (net.fMax l + f) = 0 := hCS.omegaUnder_cs l t
    have hEq : (duals.omegaOver l t - duals.omegaUnder l t) * (f' - f) =
        -(duals.omegaOver l t * (net.fMax l - f') - duals.omegaOver l t * (net.fMax l - f)) -
          (duals.omegaUnder l t * (net.fMax l + f') - duals.omegaUnder l t * (net.fMax l + f)) := by
      ring
    change (duals.omegaOver l t - duals.omegaUnder l t) * (f' - f) ≤ 0
    rw [hEq, hCSO, hCSU, sub_zero, sub_zero]
    have h1 : 0 ≤ duals.omegaOver l t * (net.fMax l - f') :=
      mul_nonneg (hNonneg.omegaOver_nonneg l t) (sub_nonneg.mpr hBd.2)
    have h2 : 0 ≤ duals.omegaUnder l t * (net.fMax l + f') :=
      mul_nonneg (hNonneg.omegaUnder_nonneg l t) (by linarith [hBd.1])
    linarith

/-- **Global optimality soundness of KKT conditions for reformulated CED (eqs. (5a)–(5c))**:
when conventional generation costs are convex on `ℝ`, one-way storage efficiencies are positive,
and a schedule `sched` together with nonnegative dual multipliers `duals` satisfies
`IsCEDReformulatedFeasible`, `IsKKTStationary`, `IsCEDRefComplementarySlackness`, and
spinning-reserve stationarity/CS (`hRes`), `sched` attains the global minimum `oedObjective`
across all `IsCEDReformulatedFeasible` schedules `sched'`. -/
theorem IsKKTStationary.oedObjective_le_of_isCEDReformulatedFeasible {G S N L : Type*} [Fintype G]
    [Fintype S] [Fintype N] [Fintype L] {H : ℕ} {net : PowerNetwork G S N L}
    {μ σ : N → Fin H → ℝ} {invCdf : ℝ → ℝ} {ε : ℝ}
    {sched : OEDSchedule G S H} {duals : CEDDuals G S N L H}
    (hη : ∀ s, 0 < net.η s)
    (hConv : ∀ i : G, ConvexOn ℝ Set.univ (net.cost i))
    (hDiff : ∀ (i : G) (t : Fin H), DifferentiableAt ℝ (net.cost i) (sched.g i t))
    (hFeas : IsCEDReformulatedFeasible net μ σ invCdf ε sched)
    (hNonneg : duals.IsDualNonneg)
    (hKKT : IsKKTStationary net sched duals)
    (hCS : IsCEDRefComplementarySlackness net μ σ invCdf ε sched duals)
    (hRes : ∀ t, ∃ ζ : ℝ, 0 ≤ ζ ∧ (∀ i, duals.nuOver i t = ζ) ∧
      ζ * ((∑ i : G, sched.r i t) -
        net.reserveRatio * ∑ n : N, (μ n t + invCdf (1 - ε) * σ n t)) = 0)
    {sched' : OEDSchedule G S H}
    (hFeas' : IsCEDReformulatedFeasible net μ σ invCdf ε sched') :
    oedObjective net sched ≤ oedObjective net sched' := by
  refine kkt_common_duality_nonneg net μ sched sched' duals hη hConv hDiff hNonneg hKKT
    hFeas'.genBounds hFeas'.genRamp hFeas'.storagePower hFeas'.socBounds
    hFeas.socDynamics hFeas'.socDynamics hCS.nuUnder_cs hCS.nuOver_cs hCS.kappaUnder_cs
    hCS.kappaOver_cs hCS.alphaUnder_cs hCS.alphaOver_cs hCS.betaUnder_cs hCS.betaOver_cs
    hCS.iotaUnder_cs hCS.iotaOver_cs ?_ ?_ ?_
  · intro t
    obtain ⟨ζ, hζ, hNu, hResCS⟩ := hRes t
    let rhs := net.reserveRatio * ∑ n : N, (μ n t + invCdf (1 - ε) * σ n t)
    have hEq : (∑ i : G, duals.nuOver i t * (sched'.r i t - sched.r i t)) =
        ζ * ((∑ i : G, sched'.r i t) - rhs) - ζ * ((∑ i : G, sched.r i t) - rhs) := by
      simp_rw [hNu, ← Finset.mul_sum, Finset.sum_sub_distrib]; ring
    rw [hEq, hResCS, sub_zero]
    exact mul_nonneg hζ (sub_nonneg.mpr (hFeas'.reserve t))
  · refine Finset.sum_nonneg fun t _ ↦ ?_
    let rhs := ∑ n : N, (μ n t + invCdf (1 - ε) * σ n t)
    have hPB' : rhs ≤ (∑ i : G, sched'.g i t) + ∑ s : S, (sched'.p s t - sched'.b s t) :=
      hFeas'.powerBalance t
    have hCSL : duals.lam t *
        (((∑ i : G, sched.g i t) + ∑ s : S, (sched.p s t - sched.b s t)) - rhs) = 0 :=
      hCS.lam_cs t
    have hEq : duals.lam t *
        (((∑ i : G, sched'.g i t) + ∑ s : S, (sched'.p s t - sched'.b s t)) -
         ((∑ i : G, sched.g i t) + ∑ s : S, (sched.p s t - sched.b s t))) =
        duals.lam t *
          (((∑ i : G, sched'.g i t) + ∑ s : S, (sched'.p s t - sched'.b s t)) - rhs) -
          duals.lam t *
            (((∑ i : G, sched.g i t) + ∑ s : S, (sched.p s t - sched.b s t)) - rhs) := by ring
    rw [hEq, hCSL, sub_zero]
    exact mul_nonneg (hNonneg.lam_nonneg t) (sub_nonneg.mpr hPB')
  · refine Finset.sum_nonpos fun t _ ↦ Finset.sum_nonpos fun l _ ↦ ?_
    let f := ∑ n : N, net.ptdf l n * nodalInjection net μ sched.g sched.p sched.b n t
    let f' := ∑ n : N, net.ptdf l n * nodalInjection net μ sched'.g sched'.p sched'.b n t
    let q := ∑ n : N, net.ptdf l n * (invCdf (1 - ε) * σ n t)
    have hLF' := hFeas'.lineFlow l t
    have hUp' : f' + q ≤ net.fMax l := by
      have h2 := hLF'.2
      have hSum : (∑ n : N, net.ptdf l n *
          (nodalInjection net μ sched'.g sched'.p sched'.b n t + invCdf (1 - ε) * σ n t)) =
          f' + q := by
        simp_rw [mul_add, Finset.sum_add_distrib]; rfl
      linarith
    have hLo' : -net.fMax l ≤ f' - q := by
      have h1 := hLF'.1
      have hSum : (∑ n : N, net.ptdf l n *
          (nodalInjection net μ sched'.g sched'.p sched'.b n t - invCdf (1 - ε) * σ n t)) =
          f' - q := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]; rfl
      linarith
    have hCSO : duals.omegaOver l t * (net.fMax l - (f + q)) = 0 := by
      convert hCS.omegaOver_cs l t using 2
      simp_rw [mul_add, Finset.sum_add_distrib]; rfl
    have hCSU : duals.omegaUnder l t * (net.fMax l + (f - q)) = 0 := by
      convert hCS.omegaUnder_cs l t using 2
      simp_rw [mul_sub, Finset.sum_sub_distrib]; rfl
    have hEq : (duals.omegaOver l t - duals.omegaUnder l t) * (f' - f) =
        -(duals.omegaOver l t * (net.fMax l - (f' + q)) -
            duals.omegaOver l t * (net.fMax l - (f + q))) -
          (duals.omegaUnder l t * (net.fMax l + (f' - q)) -
            duals.omegaUnder l t * (net.fMax l + (f - q))) := by ring
    change (duals.omegaOver l t - duals.omegaUnder l t) * (f' - f) ≤ 0
    rw [hEq, hCSO, hCSU, sub_zero, sub_zero]
    have h1 : 0 ≤ duals.omegaOver l t * (net.fMax l - (f' + q)) :=
      mul_nonneg (hNonneg.omegaOver_nonneg l t) (sub_nonneg.mpr hUp')
    have h2 : 0 ≤ duals.omegaUnder l t * (net.fMax l + (f' - q)) :=
      mul_nonneg (hNonneg.omegaUnder_nonneg l t) (by linarith [hLo'])
    linarith

private noncomputable def optWitnessNet : PowerNetwork (Fin 2) (Fin 1) (Fin 2) (Fin 1) where
  cost i x := if i = 0 then x ^ 2 + 11 * x else 2 * x ^ 2 + 73 * x
  genNode i := i; gMin _ := 0; gMax _ := 10; rampDown _ := 5; rampUp _ := 5
  gInit i := if i = 0 then 4 else 1; reserveRatio := 1 / 10
  ptdf _ n := if n = 0 then 1 / 2 else -(1 / 2); fMax _ := 4; storageNode _ := 1
  degCost _ := 1; pMax _ := 4; eMin _ := 1; eMax _ := 10; η _ := 1 / 2; eInit _ := 2

private def optWitnessMean : Fin 2 → Fin 2 → ℝ
  | 0, 0 => 0 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 6

private noncomputable def optWitnessStd : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2

private noncomputable def optWitnessEps : ℝ := 1 / 18

private def optWitnessSched : OEDSchedule (Fin 2) (Fin 1) 2 where
  g i t := if i = 0 then (if t = 0 then 4 else 5) else if t = 0 then 0 else 2
  r _ _ := 1; p _ t := if t = 0 then 0 else 1; b _ t := if t = 0 then 2 else 0
  e _ t := if t = 0 then 3 else 1

private def optWitnessDuals : CEDDuals (Fin 2) (Fin 1) (Fin 2) (Fin 1) 2 where
  lam t := if t = 0 then 19 else 51
  omegaUnder _ _ := 0; omegaOver _ t := if t = 0 then 0 else 60
  nuUnder i t := if i = 1 ∧ t = 0 then 54 else 0
  nuOver _ _ := 0; kappaUnder _ _ := 0; kappaOver _ _ := 0
  alphaUnder _ t := if t = 0 then 0 else 62; alphaOver _ _ := 0
  betaUnder _ t := if t = 0 then 62 else 0; betaOver _ _ := 0
  iotaUnder _ t := if t = 0 then 0 else 40; iotaOver _ _ := 0
  theta _ _ := 40

private noncomputable def optWitnessInvCdf (u : ℝ) : ℝ :=
  ProbabilityTheory.symmetricUnimodalQuantileBound (1 - u)

private lemma optWitnessInvCdf_val : optWitnessInvCdf (1 - optWitnessEps) = 2 := by
  simp only [optWitnessInvCdf, sub_sub_cancel]
  rw [symmetricUnimodalQuantileBound_of_le_sixth (by norm_num [optWitnessEps])]
  have hFour : (2 : ℝ) / (9 * optWitnessEps) = 2 ^ 2 := by norm_num [optWitnessEps]
  rw [hFour, Real.sqrt_sq (by norm_num)]

/-- **Non-degenerate globally optimal CED witness**: exhibits a concrete 2-node, 1-line,
2-generator, 1-storage, 2-period convex CED instance whose schedule and duals satisfy
`IsCEDReformulatedFeasible`, `IsDualNonneg`, `IsKKTStationary`,
`IsCEDRefComplementarySlackness`, and global optimality `oedObjective net sched ≤ oedObjective
net sched'` over all reformulated-feasible schedules `sched'`. -/
theorem exists_nondegenerate_ced_optimal_witness :
    ∃ (net : PowerNetwork (Fin 2) (Fin 1) (Fin 2) (Fin 1))
      (μ σ : Fin 2 → Fin 2 → ℝ) (invCdf : ℝ → ℝ) (ε : ℝ)
      (sched : OEDSchedule (Fin 2) (Fin 1) 2) (duals : CEDDuals (Fin 2) (Fin 1) (Fin 2) (Fin 1) 2),
      0 < ε ∧ ε < 1 ∧
      (∀ i, ConvexOn ℝ Set.univ (net.cost i)) ∧
      IsCEDReformulatedFeasible net μ σ invCdf ε sched ∧
      duals.IsDualNonneg ∧
      IsKKTStationary net sched duals ∧
      IsCEDRefComplementarySlackness net μ σ invCdf ε sched duals ∧
      0 < sched.b 0 0 ∧ 0 < sched.p 0 1 ∧
      (∀ sched', IsCEDReformulatedFeasible net μ σ invCdf ε sched' →
        oedObjective net sched ≤ oedObjective net sched') := by
  have hq := optWitnessInvCdf_val
  have hd0 : ∀ z : ℝ, deriv (optWitnessNet.cost 0) z = 2 * z + 11 := fun z ↦ by
    rw [show optWitnessNet.cost 0 = fun y : ℝ ↦ y ^ 2 + 11 * y by ext y; simp [optWitnessNet]]
    exact (((hasDerivAt_pow 2 z).add ((hasDerivAt_id z).const_mul 11)).congr_deriv
      (by ring)).deriv
  have hd1 : ∀ z : ℝ, deriv (optWitnessNet.cost 1) z = 4 * z + 73 := fun z ↦ by
    rw [show optWitnessNet.cost 1 = fun y : ℝ ↦ 2 * y ^ 2 + 73 * y by ext y; simp [optWitnessNet]]
    exact ((((hasDerivAt_pow 2 z).const_mul 2).add
      ((hasDerivAt_id z).const_mul 73)).congr_deriv (by ring)).deriv
  have hConv : ∀ i : Fin 2, ConvexOn ℝ Set.univ (optWitnessNet.cost i) := by
    intro i
    refine Monotone.convexOn_univ_of_deriv ?_ ?_
    · fin_cases i
      · exact Differentiable.add (differentiable_pow 2) (differentiable_id.const_mul 11)
      · exact Differentiable.add ((differentiable_pow 2).const_mul 2)
          (differentiable_id.const_mul 73)
    · intro x y hxy
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue]; rw [hd0 x, hd0 y]; linarith
      · simp only [Fin.mk_one, Fin.isValue]; rw [hd1 x, hd1 y]; linarith
  have hDiff : ∀ (i : Fin 2) (t : Fin 2),
      DifferentiableAt ℝ (optWitnessNet.cost i) (optWitnessSched.g i t) := by
    intro i t
    fin_cases i
    · exact (Differentiable.add (differentiable_pow 2) (differentiable_id.const_mul 11)) _
    · exact (Differentiable.add ((differentiable_pow 2).const_mul 2)
        (differentiable_id.const_mul 73)) _
  have hFeas : IsCEDReformulatedFeasible optWitnessNet optWitnessMean optWitnessStd
      optWitnessInvCdf optWitnessEps optWitnessSched :=
    { powerBalance := fun t ↦ by
        fin_cases t <;> simp [hq, optWitnessMean, optWitnessStd, optWitnessSched,
          Fin.sum_univ_two] <;> norm_num
      lineFlow := fun l t ↦ by
        fin_cases l; fin_cases t <;> simp [hq, nodalInjection_apply, Set.indicator,
          optWitnessNet, optWitnessMean, optWitnessStd, optWitnessSched,
          Fin.sum_univ_two] <;> norm_num
      genBounds := fun i t ↦ by
        fin_cases i <;> fin_cases t <;>
          simp [isGenWithinBoundsAt_iff, optWitnessNet, optWitnessSched] <;> norm_num
      reserve := fun t ↦ by
        fin_cases t <;> simp [hq, optWitnessNet, optWitnessMean, optWitnessStd,
          optWitnessSched, Fin.sum_univ_two] <;> norm_num
      genRamp := fun i t ↦ by
        fin_cases i <;> fin_cases t <;>
          simp [isGenRampFeasibleAt_iff, prevGen_def, optWitnessNet, optWitnessSched] <;> norm_num
      storagePower := fun s t ↦ by
        fin_cases s; fin_cases t <;>
          simp [isStoragePowerFeasibleAt_iff, optWitnessNet, optWitnessSched]; norm_num
      complementarity := fun s t ↦ by
        fin_cases s; fin_cases t <;> simp [isComplementaryAt_iff, optWitnessSched]
      socBounds := fun s t ↦ by
        fin_cases s; fin_cases t <;>
          simp [isSoCWithinBoundsAt_iff, optWitnessNet, optWitnessSched]; norm_num
      socDynamics := fun s t ↦ by
        fin_cases s; fin_cases t <;>
          simp [isSoCBalancedAt_iff, prevSoC_def, optWitnessNet, optWitnessSched] <;> norm_num }
  have hNonneg : optWitnessDuals.IsDualNonneg :=
    { lam_nonneg := fun t ↦ by fin_cases t <;> norm_num [optWitnessDuals]
      omegaUnder_nonneg := fun _ _ ↦ by norm_num [optWitnessDuals]
      omegaOver_nonneg := fun l t ↦ by fin_cases l; fin_cases t <;> norm_num [optWitnessDuals]
      nuUnder_nonneg := fun i t ↦ by fin_cases i <;> fin_cases t <;> norm_num [optWitnessDuals]
      nuOver_nonneg := fun _ _ ↦ by norm_num [optWitnessDuals]
      kappaUnder_nonneg := fun _ _ ↦ by norm_num [optWitnessDuals]
      kappaOver_nonneg := fun _ _ ↦ by norm_num [optWitnessDuals]
      alphaUnder_nonneg := fun s t ↦ by fin_cases s; fin_cases t <;> norm_num [optWitnessDuals]
      alphaOver_nonneg := fun _ _ ↦ by norm_num [optWitnessDuals]
      betaUnder_nonneg := fun s t ↦ by fin_cases s; fin_cases t <;> norm_num [optWitnessDuals]
      betaOver_nonneg := fun _ _ ↦ by norm_num [optWitnessDuals]
      iotaUnder_nonneg := fun s t ↦ by fin_cases s; fin_cases t <;> norm_num [optWitnessDuals]
      iotaOver_nonneg := fun _ _ ↦ by norm_num [optWitnessDuals] }
  have hKKT : IsKKTStationary optWitnessNet optWitnessSched optWitnessDuals :=
    { genDifferentiable := hDiff
      genStationarity := fun i t ↦ by
        fin_cases i <;> fin_cases t <;> simp only [Fin.zero_eta, Fin.mk_one]
        · rw [hd0]; simp [optWitnessNet, optWitnessSched, optWitnessDuals,
            nextKappaUnder_def, nextKappaOver_def]; norm_num
        · rw [hd0]; simp [optWitnessNet, optWitnessSched, optWitnessDuals,
            nextKappaUnder_def, nextKappaOver_def]; norm_num
        · rw [hd1]; simp [optWitnessNet, optWitnessSched, optWitnessDuals,
            nextKappaUnder_def, nextKappaOver_def]; norm_num
        · rw [hd1]; simp [optWitnessNet, optWitnessSched, optWitnessDuals,
            nextKappaUnder_def, nextKappaOver_def]; norm_num
      chargeStationarity := fun s t ↦ by
        fin_cases s; fin_cases t <;> simp [optWitnessNet, optWitnessDuals] <;> norm_num
      dischargeStationarity := fun s t ↦ by
        fin_cases s; fin_cases t <;> simp [optWitnessNet, optWitnessDuals] <;> norm_num
      socStationarity := fun s t ↦ by
        fin_cases s; fin_cases t <;> simp [optWitnessDuals, nextTheta_def] }
  have hCS : IsCEDRefComplementarySlackness optWitnessNet optWitnessMean optWitnessStd
      optWitnessInvCdf optWitnessEps optWitnessSched optWitnessDuals :=
    { lam_cs := fun t ↦ by
        fin_cases t <;> simp [hq, optWitnessMean, optWitnessStd, optWitnessSched,
          optWitnessDuals, Fin.sum_univ_two] <;> norm_num
      omegaUnder_cs := fun _ _ ↦ by simp [optWitnessDuals]
      omegaOver_cs := fun l t ↦ by
        fin_cases l; fin_cases t <;> simp [hq, nodalInjection_apply, Set.indicator,
          optWitnessNet, optWitnessMean, optWitnessStd, optWitnessSched, optWitnessDuals,
          Fin.sum_univ_two]; norm_num
      nuUnder_cs := fun i t ↦ by
        fin_cases i <;> fin_cases t <;> simp [optWitnessNet, optWitnessSched, optWitnessDuals]
      nuOver_cs := fun _ _ ↦ by simp [optWitnessDuals]
      kappaUnder_cs := fun _ _ ↦ by simp [optWitnessDuals]
      kappaOver_cs := fun _ _ ↦ by simp [optWitnessDuals]
      alphaUnder_cs := fun s t ↦ by
        fin_cases s; fin_cases t <;> simp [optWitnessSched, optWitnessDuals]
      alphaOver_cs := fun _ _ ↦ by simp [optWitnessDuals]
      betaUnder_cs := fun s t ↦ by
        fin_cases s; fin_cases t <;> simp [optWitnessSched, optWitnessDuals]
      betaOver_cs := fun _ _ ↦ by simp [optWitnessDuals]
      iotaUnder_cs := fun s t ↦ by
        fin_cases s; fin_cases t <;> simp [optWitnessNet, optWitnessSched, optWitnessDuals]
      iotaOver_cs := fun _ _ ↦ by simp [optWitnessDuals] }
  refine ⟨optWitnessNet, optWitnessMean, optWitnessStd, optWitnessInvCdf, optWitnessEps,
    optWitnessSched, optWitnessDuals, by norm_num [optWitnessEps], by norm_num [optWitnessEps],
    hConv, hFeas, hNonneg, hKKT, hCS, by norm_num [optWitnessSched],
    by norm_num [optWitnessSched], fun sched' hFeas' ↦ ?_⟩
  exact hKKT.oedObjective_le_of_isCEDReformulatedFeasible
    (fun _ ↦ by norm_num [optWitnessNet]) hConv hDiff hFeas hNonneg hCS
    (fun _ ↦ ⟨0, le_rfl, fun _ ↦ rfl, zero_mul _⟩) hFeas'

/-! ### Counterexamples to Literal Appendix A, Eqs. (9a)–(9d) (`CCOP.tex:883-891`) -/

/-- **Counterexample refuting literal Appendix A, eqs. (9b)–(9d) (`CCOP.tex:886-891`)**: on a
2-period convex quadratic OED global optimum where storage charges at `t = 0` and hits its lower
SoC bound while discharging at `t = 1`, no nonnegative dual tuple satisfies complementary
slackness and the literal eqs. (9b)–(9d) (which double-count $\underline{\iota}, \overline{\iota}$
in $\partial L/\partial b$ and $\partial L/\partial p$), whereas repaired `IsKKTStationary` holds
and certifies global optimality via `IsKKTStationary.oedObjective_le_of_isOEDFeasible`. -/
theorem counterexample_appendix1_kkt_eq9 :
    ∃ (net : PowerNetwork (Fin 1) (Fin 1) (Fin 1) (Fin 1))
      (d : Fin 1 → Fin 2 → ℝ) (sched : OEDSchedule (Fin 1) (Fin 1) 2)
      (duals : CEDDuals (Fin 1) (Fin 1) (Fin 1) (Fin 1) 2),
      (∀ i, ConvexOn ℝ Set.univ (net.cost i)) ∧
      (∀ s, 0 < net.η s) ∧
      IsOEDFeasible net d sched ∧
      duals.IsDualNonneg ∧
      IsKKTStationary net sched duals ∧
      IsOEDComplementarySlackness net d sched duals ∧
      (∀ sched', IsOEDFeasible net d sched' →
        oedObjective net sched ≤ oedObjective net sched') ∧
      ¬∃ dualsLit : CEDDuals (Fin 1) (Fin 1) (Fin 1) (Fin 1) 2,
        dualsLit.IsDualNonneg ∧ IsOEDComplementarySlackness net d sched dualsLit ∧
        (∀ (i : Fin 1) (t : Fin 2),
          deriv (net.cost i) (sched.g i t) +
            (∑ l : Fin 1, net.ptdf l (net.genNode i) *
              (dualsLit.omegaOver l t - dualsLit.omegaUnder l t)) -
            dualsLit.lam t - dualsLit.nuUnder i t + dualsLit.nuOver i t -
            dualsLit.kappaUnder i t + dualsLit.kappaOver i t +
            nextKappaUnder dualsLit i t - nextKappaOver dualsLit i t = 0) ∧
        (∀ (s : Fin 1) (t : Fin 2),
          net.degCost s -
            (∑ l : Fin 1, net.ptdf l (net.storageNode s) *
              (dualsLit.omegaOver l t - dualsLit.omegaUnder l t)) -
            dualsLit.alphaUnder s t + dualsLit.alphaOver s t + dualsLit.lam t +
            (-dualsLit.theta s t - dualsLit.iotaUnder s t +
              dualsLit.iotaOver s t) * net.η s = 0) ∧
        (∀ (s : Fin 1) (t : Fin 2),
          net.degCost s +
            (∑ l : Fin 1, net.ptdf l (net.storageNode s) *
              (dualsLit.omegaOver l t - dualsLit.omegaUnder l t)) -
            dualsLit.betaUnder s t + dualsLit.betaOver s t - dualsLit.lam t +
            (dualsLit.theta s t + dualsLit.iotaUnder s t -
              dualsLit.iotaOver s t) / net.η s = 0) ∧
        (∀ (s : Fin 1) (t : Fin 2),
          dualsLit.theta s t - nextTheta dualsLit s t -
            dualsLit.iotaUnder s t + dualsLit.iotaOver s t = 0) := by
  let net : PowerNetwork (Fin 1) (Fin 1) (Fin 1) (Fin 1) :=
    { cost := fun _ g ↦ g ^ 2, genNode := fun _ ↦ 0, gMin := fun _ ↦ 0, gMax := fun _ ↦ 50,
      rampDown := fun _ ↦ 50, rampUp := fun _ ↦ 50, gInit := fun _ ↦ 5, reserveRatio := 0,
      ptdf := fun _ _ ↦ 0, fMax := fun _ ↦ 50, storageNode := fun _ ↦ 0,
      degCost := fun _ ↦ 1, pMax := fun _ ↦ 10, eMin := fun _ ↦ 0, eMax := fun _ ↦ 10,
      η := fun _ ↦ 1 / 2, eInit := fun _ ↦ 0 }
  let d : Fin 1 → Fin 2 → ℝ := fun _ t ↦ if t = 0 then 2 else 19
  let sched : OEDSchedule (Fin 1) (Fin 1) 2 :=
    { g := fun _ t ↦ if t = 0 then 4 else 37 / 2, r := fun _ _ ↦ 0,
      p := fun _ t ↦ if t = 0 then 0 else 1 / 2, b := fun _ t ↦ if t = 0 then 2 else 0,
      e := fun _ t ↦ if t = 0 then 1 else 0 }
  let duals : CEDDuals (Fin 1) (Fin 1) (Fin 1) (Fin 1) 2 :=
    { lam := fun t ↦ if t = 0 then 8 else 37, omegaUnder := fun _ _ ↦ 0,
      omegaOver := fun _ _ ↦ 0, nuUnder := fun _ _ ↦ 0, nuOver := fun _ _ ↦ 0,
      kappaUnder := fun _ _ ↦ 0, kappaOver := fun _ _ ↦ 0,
      alphaUnder := fun _ t ↦ if t = 0 then 0 else 29, alphaOver := fun _ _ ↦ 0,
      betaUnder := fun _ t ↦ if t = 0 then 29 else 0, betaOver := fun _ _ ↦ 0,
      iotaUnder := fun _ t ↦ if t = 0 then 0 else 18, iotaOver := fun _ _ ↦ 0,
      theta := fun _ _ ↦ 18 }
  have hDiff : Differentiable ℝ (fun g : ℝ ↦ g ^ 2) := fun x ↦ (hasDerivAt_pow 2 x).differentiableAt
  have hDeriv : ∀ x : ℝ, deriv (fun g : ℝ ↦ g ^ 2) x = 2 * x := fun x ↦ (by
    simpa using hasDerivAt_pow 2 x : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x).deriv
  have hConv : ∀ i : Fin 1, ConvexOn ℝ Set.univ (net.cost i) := fun _ ↦
    Monotone.convexOn_univ_of_deriv hDiff fun x y hxy ↦ by rw [hDeriv, hDeriv]; linarith
  have hFeas : IsOEDFeasible net d sched := by
    refine ⟨fun t ↦ ?_, fun _ t ↦ ?_, fun _ t ↦ ?_, fun t ↦ ?_, fun _ t ↦ ?_,
      fun _ t ↦ ?_, fun _ t ↦ ?_, fun _ t ↦ ?_, fun _ t ↦ ?_⟩ <;>
      fin_cases t <;>
      simp [isPowerBalancedAt_iff, isLineFlowFeasibleAt_iff, nodalInjection_apply,
        isGenWithinBoundsAt_iff, isReserveAdequateAt_iff, isGenRampFeasibleAt_iff,
        isStoragePowerFeasibleAt_iff, isComplementaryAt_iff, isSoCWithinBoundsAt_iff,
        isSoCBalancedAt_iff, prevGen_def, prevSoC_def, net, d, sched] <;> norm_num
  have hNonneg : duals.IsDualNonneg := by
    refine ⟨fun t ↦ ?_, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
      fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ t ↦ ?_, fun _ _ ↦ le_rfl, fun _ t ↦ ?_,
      fun _ _ ↦ le_rfl, fun _ t ↦ ?_, fun _ _ ↦ le_rfl⟩ <;>
      (fin_cases t <;> dsimp [duals] <;> norm_num)
  have hKKT : IsKKTStationary net sched duals := by
    refine ⟨fun _ _ ↦ hDiff _, fun i t ↦ ?_, fun s t ↦ ?_, fun s t ↦ ?_, fun s t ↦ ?_⟩
    · fin_cases i; fin_cases t <;>
        (dsimp [net, sched, duals]; rw [hDeriv]; simp [nextKappaUnder_def, nextKappaOver_def];
          norm_num)
    · fin_cases s; fin_cases t <;> (simp [net, duals]; norm_num)
    · fin_cases s; fin_cases t <;> (simp [net, duals]; norm_num)
    · fin_cases s; fin_cases t <;> simp [nextTheta_def, duals]
  have hCS : IsOEDComplementarySlackness net d sched duals := by
    refine ⟨fun _ _ ↦ by simp [duals], fun _ _ ↦ by simp [duals], fun _ _ ↦ by simp [duals],
      fun _ _ ↦ by simp [duals], fun _ _ ↦ by simp [duals], fun _ _ ↦ by simp [duals],
      fun _ t ↦ ?_, fun _ _ ↦ by simp [duals], fun _ t ↦ ?_, fun _ _ ↦ by simp [duals],
      fun _ t ↦ ?_, fun _ _ ↦ by simp [duals]⟩ <;> (fin_cases t <;> simp [net, sched, duals])
  refine ⟨net, d, sched, duals, hConv, fun _ ↦ by norm_num [net], hFeas, hNonneg, hKKT, hCS,
    fun sched' hFeas' ↦ hKKT.oedObjective_le_of_isOEDFeasible (fun _ ↦ by norm_num [net])
      hConv (fun _ _ ↦ hDiff _) hFeas hNonneg hCS (fun _ ↦ ⟨0, le_rfl, fun _ ↦ rfl, zero_mul _⟩)
      hFeas', ?_⟩
  rintro ⟨dualsLit, _, hCSLit, hGen, hCh, hDis, hSoc⟩
  have hnuU0 : dualsLit.nuUnder 0 0 = 0 := by simpa [net, sched] using hCSLit.nuUnder_cs 0 0
  have hnuO0 : dualsLit.nuOver 0 0 = 0 := by
    have h := hCSLit.nuOver_cs 0 0; dsimp [net, sched] at h; norm_num at h; exact h
  have hku0 : dualsLit.kappaUnder 0 0 = 0 := by
    have h := hCSLit.kappaUnder_cs 0 0; rw [prevGen_def] at h; dsimp [net, sched] at h
    norm_num at h; exact h
  have hko0 : dualsLit.kappaOver 0 0 = 0 := by
    have h := hCSLit.kappaOver_cs 0 0; rw [prevGen_def] at h; dsimp [net, sched] at h
    norm_num at h; exact h
  have hku1 : dualsLit.kappaUnder 0 1 = 0 := by
    have h := hCSLit.kappaUnder_cs 0 1; rw [prevGen_def] at h; dsimp [net, sched] at h
    norm_num at h; exact h
  have hko1 : dualsLit.kappaOver 0 1 = 0 := by
    have h := hCSLit.kappaOver_cs 0 1; rw [prevGen_def] at h; dsimp [net, sched] at h
    norm_num at h; exact h
  have hnuU1 : dualsLit.nuUnder 0 1 = 0 := by
    have h := hCSLit.nuUnder_cs 0 1; dsimp [net, sched] at h; norm_num at h; exact h
  have hnuO1 : dualsLit.nuOver 0 1 = 0 := by
    have h := hCSLit.nuOver_cs 0 1; dsimp [net, sched] at h; norm_num at h; exact h
  have halU0 : dualsLit.alphaUnder 0 0 = 0 := by simpa [sched] using hCSLit.alphaUnder_cs 0 0
  have halO0 : dualsLit.alphaOver 0 0 = 0 := by
    have h := hCSLit.alphaOver_cs 0 0; dsimp [net, sched] at h; norm_num at h; exact h
  have hbeU1 : dualsLit.betaUnder 0 1 = 0 := by simpa [sched] using hCSLit.betaUnder_cs 0 1
  have hbeO1 : dualsLit.betaOver 0 1 = 0 := by
    have h := hCSLit.betaOver_cs 0 1; dsimp [net, sched] at h; norm_num at h; exact h
  have hioU0 : dualsLit.iotaUnder 0 0 = 0 := by simpa [net, sched] using hCSLit.iotaUnder_cs 0 0
  have hioO0 : dualsLit.iotaOver 0 0 = 0 := by
    have h := hCSLit.iotaOver_cs 0 0; dsimp [net, sched] at h; norm_num at h; exact h
  have hioO1 : dualsLit.iotaOver 0 1 = 0 := by
    have h := hCSLit.iotaOver_cs 0 1; dsimp [net, sched] at h; norm_num at h; exact h
  have hOne : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
  have hg0 := hGen 0 0; have hg1 := hGen 0 1
  have hc0 := hCh 0 0; have hd1 := hDis 0 1
  have hs0 := hSoc 0 0; have hs1 := hSoc 0 1
  simp only [net, sched, hDeriv, nextKappaUnder_def, nextKappaOver_def, nextTheta_def,
    Fin.val_zero, Fin.val_one, Nat.reduceAdd, Nat.one_lt_ofNat, ↓reduceDIte, lt_self_iff_false,
    hOne, hnuU0, hnuO0, hku0, hko0, hku1, hko1, hnuU1, hnuO1, halU0, halO0, hbeU1, hbeO1,
    hioU0, hioO0, hioO1, ite_true, Fin.reduceEq, ite_false, zero_mul, Finset.sum_const_zero,
    add_zero, sub_zero] at hg0 hg1 hc0 hd1 hs0 hs1
  linarith

/-- **Counterexample refuting literal Appendix A, eq. (9a) (`CCOP.tex:884-885`)**: on a
2-generator, 2-period convex quadratic OED global optimum with a binding ramp-up limit at `t = 1`
(`gInit 0 = 10`, `rampUp 0 = 1`, `g 0 0 = 2`, `g 0 1 = 3`), no nonnegative dual tuple satisfies
complementary slackness and literal eq. (9a) without $+\underline{\kappa}_{i,t+1} -
\overline{\kappa}_{i,t+1}$, whereas repaired `IsKKTStationary` holds and certifies global
optimality via `IsKKTStationary.oedObjective_le_of_isOEDFeasible`. -/
theorem counterexample_appendix1_kkt_eq9_ramp :
    ∃ (net : PowerNetwork (Fin 2) (Fin 1) (Fin 1) (Fin 1))
      (d : Fin 1 → Fin 2 → ℝ) (sched : OEDSchedule (Fin 2) (Fin 1) 2)
      (duals : CEDDuals (Fin 2) (Fin 1) (Fin 1) (Fin 1) 2),
      (∀ i, ConvexOn ℝ Set.univ (net.cost i)) ∧
      (∀ s, 0 < net.η s) ∧
      IsOEDFeasible net d sched ∧
      duals.IsDualNonneg ∧
      IsKKTStationary net sched duals ∧
      IsOEDComplementarySlackness net d sched duals ∧
      (∀ sched', IsOEDFeasible net d sched' →
        oedObjective net sched ≤ oedObjective net sched') ∧
      ¬∃ dualsLit : CEDDuals (Fin 2) (Fin 1) (Fin 1) (Fin 1) 2,
        dualsLit.IsDualNonneg ∧ IsOEDComplementarySlackness net d sched dualsLit ∧
        (∀ (i : Fin 2) (t : Fin 2),
          deriv (net.cost i) (sched.g i t) +
            (∑ l : Fin 1, net.ptdf l (net.genNode i) *
              (dualsLit.omegaOver l t - dualsLit.omegaUnder l t)) -
            dualsLit.lam t - dualsLit.nuUnder i t + dualsLit.nuOver i t -
            dualsLit.kappaUnder i t + dualsLit.kappaOver i t = 0) := by
  let net : PowerNetwork (Fin 2) (Fin 1) (Fin 1) (Fin 1) :=
    { cost := fun i g ↦ if i = 0 then g ^ 2 + 10 * g else g ^ 2,
      genNode := fun _ ↦ 0, gMin := fun _ ↦ 0, gMax := fun _ ↦ 50,
      rampDown := fun _ ↦ 50, rampUp := fun i ↦ if i = 0 then 1 else 50,
      gInit := fun i ↦ if i = 0 then 10 else 0, reserveRatio := 0,
      ptdf := fun _ _ ↦ 0, fMax := fun _ ↦ 50, storageNode := fun _ ↦ 0,
      degCost := fun _ ↦ 100, pMax := fun _ ↦ 10, eMin := fun _ ↦ 0, eMax := fun _ ↦ 10,
      η := fun _ ↦ 1 / 2, eInit := fun _ ↦ 0 }
  let d : Fin 1 → Fin 2 → ℝ := fun _ t ↦ if t = 0 then 3 else 17
  let sched : OEDSchedule (Fin 2) (Fin 1) 2 :=
    { g := fun i t ↦ if i = 0 then (if t = 0 then 2 else 3) else (if t = 0 then 1 else 14),
      r := fun _ _ ↦ 0, p := fun _ _ ↦ 0, b := fun _ _ ↦ 0, e := fun _ _ ↦ 0 }
  let duals : CEDDuals (Fin 2) (Fin 1) (Fin 1) (Fin 1) 2 :=
    { lam := fun t ↦ if t = 0 then 2 else 28, omegaUnder := fun _ _ ↦ 0,
      omegaOver := fun _ _ ↦ 0, nuUnder := fun _ _ ↦ 0, nuOver := fun _ _ ↦ 0,
      kappaUnder := fun _ _ ↦ 0, kappaOver := fun i t ↦ if i = 0 ∧ t = 1 then 12 else 0,
      alphaUnder := fun _ t ↦ if t = 0 then 102 else 128, alphaOver := fun _ _ ↦ 0,
      betaUnder := fun _ t ↦ if t = 0 then 98 else 72, betaOver := fun _ _ ↦ 0,
      iotaUnder := fun _ _ ↦ 0, iotaOver := fun _ _ ↦ 0, theta := fun _ _ ↦ 0 }
  have hD0 : ∀ x : ℝ, HasDerivAt (fun g : ℝ ↦ g ^ 2 + 10 * g) (2 * x + 10) x := fun x ↦ by
    simpa using (hasDerivAt_pow 2 x).fun_add ((hasDerivAt_id x).const_mul (10 : ℝ))
  have hD1 : ∀ x : ℝ, HasDerivAt (fun g : ℝ ↦ g ^ 2) (2 * x) x := fun x ↦ by
    simpa using hasDerivAt_pow 2 x
  have hDiff : ∀ i : Fin 2, Differentiable ℝ (net.cost i) := fun i x ↦ by
    fin_cases i
    · simpa [net] using (hD0 x).differentiableAt
    · simp [net]
  have hDeriv0 : ∀ x, deriv (net.cost 0) x = 2 * x + 10 := fun x ↦ by
    simpa [net] using (hD0 x).deriv
  have hDeriv1 : ∀ x, deriv (net.cost 1) x = 2 * x := fun x ↦ by
    simp [net]
  have hConv : ∀ i : Fin 2, ConvexOn ℝ Set.univ (net.cost i) := fun i ↦
    Monotone.convexOn_univ_of_deriv (fun x ↦ hDiff i x) fun x y hxy ↦ by
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue]; rw [hDeriv0, hDeriv0]; linarith
      · simp only [Fin.mk_one, Fin.isValue]; rw [hDeriv1, hDeriv1]; linarith
  have hFeas : IsOEDFeasible net d sched := by
    refine ⟨fun t ↦ ?_, fun _ t ↦ ?_, fun i t ↦ ?_, fun t ↦ ?_, fun i t ↦ ?_,
      fun _ t ↦ ?_, fun _ t ↦ ?_, fun _ t ↦ ?_, fun _ t ↦ ?_⟩ <;>
      first
      | (fin_cases i <;> fin_cases t <;>
          simp [isGenWithinBoundsAt_iff, isGenRampFeasibleAt_iff, prevGen_def, net, sched] <;>
          norm_num)
      | (fin_cases t <;>
          simp [isPowerBalancedAt_iff, Fin.sum_univ_two, isLineFlowFeasibleAt_iff,
            nodalInjection_apply, isReserveAdequateAt_iff, isStoragePowerFeasibleAt_iff,
            isComplementaryAt_iff, isSoCWithinBoundsAt_iff, isSoCBalancedAt_iff, prevSoC_def,
            net, d, sched] <;> norm_num)
  have hNonneg : duals.IsDualNonneg := by
    refine ⟨fun t ↦ ?_, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
      fun _ _ ↦ le_rfl, fun i t ↦ ?_, fun _ t ↦ ?_, fun _ _ ↦ le_rfl, fun _ t ↦ ?_,
      fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩
    · fin_cases t <;> dsimp [duals] <;> norm_num
    · fin_cases i <;> fin_cases t <;> dsimp [duals] <;> norm_num
    · fin_cases t <;> dsimp [duals] <;> norm_num
    · fin_cases t <;> dsimp [duals] <;> norm_num
  have hKKT : IsKKTStationary net sched duals := by
    refine ⟨fun i _ ↦ hDiff i _, fun i t ↦ ?_, fun _ t ↦ ?_, fun _ t ↦ ?_, fun _ t ↦ ?_⟩
    · fin_cases i <;> fin_cases t
      · simp only [Fin.zero_eta, Fin.isValue]; rw [hDeriv0]
        simp [net, sched, duals, nextKappaUnder_def, nextKappaOver_def]; norm_num
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]; rw [hDeriv0]
        simp [net, sched, duals, nextKappaUnder_def, nextKappaOver_def]; norm_num
      · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue]; rw [hDeriv1]
        simp [net, sched, duals, nextKappaUnder_def, nextKappaOver_def]
      · simp only [Fin.mk_one, Fin.isValue]; rw [hDeriv1]
        simp [net, sched, duals, nextKappaUnder_def, nextKappaOver_def]; norm_num
    · fin_cases t <;> simp [net, duals] <;> norm_num
    · fin_cases t <;> simp [net, duals] <;> norm_num
    · fin_cases t <;> simp [nextTheta_def, duals]
  have hCS : IsOEDComplementarySlackness net d sched duals := by
    refine ⟨fun _ _ ↦ by simp [duals], fun _ _ ↦ by simp [duals], fun _ _ ↦ by simp [duals],
      fun _ _ ↦ by simp [duals], fun _ _ ↦ by simp [duals], fun i t ↦ ?_,
      fun _ t ↦ ?_, fun _ _ ↦ by simp [duals], fun _ t ↦ ?_, fun _ _ ↦ by simp [duals],
      fun _ _ ↦ by simp [duals], fun _ _ ↦ by simp [duals]⟩
    · fin_cases i <;> fin_cases t <;> simp [prevGen_def, net, sched, duals]; norm_num
    · fin_cases t <;> simp [sched, duals]
    · fin_cases t <;> simp [sched, duals]
  refine ⟨net, d, sched, duals, hConv, fun _ ↦ by norm_num [net], hFeas, hNonneg, hKKT, hCS,
    fun sched' hFeas' ↦ hKKT.oedObjective_le_of_isOEDFeasible (fun _ ↦ by norm_num [net])
      hConv (fun i _ ↦ hDiff i _) hFeas hNonneg hCS
      (fun _ ↦ ⟨0, le_rfl, fun _ ↦ rfl, zero_mul _⟩) hFeas', ?_⟩
  rintro ⟨dualsLit, _, hCSLit, hGen⟩
  have hnU00 : dualsLit.nuUnder 0 0 = 0 := by simpa [net, sched] using hCSLit.nuUnder_cs 0 0
  have hnO00 : dualsLit.nuOver 0 0 = 0 := by
    have h := hCSLit.nuOver_cs 0 0; dsimp [net, sched] at h; norm_num at h; exact h
  have hkU00 : dualsLit.kappaUnder 0 0 = 0 := by
    have h := hCSLit.kappaUnder_cs 0 0; rw [prevGen_def] at h; dsimp [net, sched] at h
    norm_num at h; exact h
  have hkO00 : dualsLit.kappaOver 0 0 = 0 := by
    have h := hCSLit.kappaOver_cs 0 0; rw [prevGen_def] at h; dsimp [net, sched] at h
    norm_num at h; exact h
  have hnU10 : dualsLit.nuUnder 1 0 = 0 := by simpa [net, sched] using hCSLit.nuUnder_cs 1 0
  have hnO10 : dualsLit.nuOver 1 0 = 0 := by
    have h := hCSLit.nuOver_cs 1 0; dsimp [net, sched] at h; norm_num at h; exact h
  have hkU10 : dualsLit.kappaUnder 1 0 = 0 := by
    have h := hCSLit.kappaUnder_cs 1 0; rw [prevGen_def] at h; dsimp [net, sched] at h
    norm_num at h; exact h
  have hkO10 : dualsLit.kappaOver 1 0 = 0 := by
    have h := hCSLit.kappaOver_cs 1 0; rw [prevGen_def] at h; dsimp [net, sched] at h
    norm_num at h; exact h
  have hg00 := hGen 0 0; have hg10 := hGen 1 0
  rw [hDeriv0] at hg00
  rw [hDeriv1] at hg10
  simp [net, sched, hnU00, hnO00, hkU00, hkO00, hnU10, hnO10, hkU10, hkO10] at hg00 hg10
  linarith

end Papers.arxiv_2502_18598

end
