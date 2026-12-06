module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Legault, Panca Jodiawan,
   Jean-François Côté, Leandro C. Coelho, "Superadditivity-based valid inequalities and
   asymptotic bounds for the vehicle routing problem with stochastic demands", arXiv:2508.05877
   (v2), https://arxiv.org/abs/2508.05877. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2508_05877.DLShaped
public import Papers.arxiv_2508_05877.Defs
public import Papers.arxiv_2508_05877.FirstStageMIP
public import Papers.arxiv_2508_05877.LowerBounds
public import Papers.arxiv_2508_05877.ORRecourse
public import Papers.arxiv_2508_05877.PartialRouteSplit
public import Papers.arxiv_2508_05877.WheelGraph

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wheel-Graph Cutting-Plane Separation Results and Edge-Selection Illustration

This module formalizes the cutting-plane convergence results on the wheel-graph VRPSD instance
family (`n ≥ 4`, `0 < μ < 1`, `n * μ ≤ f * (n - 1)`, `M = {1}`, `Q = n - 1`, `bF = bP = 0`)
and the active edge-set selection illustration:

1. **RMP and single E-cut optimality**: the unaugmented relaxed master
   problem has optimal value `n + 1 < n + 1 + q* = Z*`, whereas augmenting RMP with the single
   valid E-cut on `wheelBoundaryEdges n` closes the optimality gap and recovers `Z*` exactly.
2. **Active edge-set selection illustration**: at any boundary
   route `x^{(k)}`, `selectedEdgeSet (wheelCost n) 0 Finset.univ x^{(k)}` equals
   `wheelBoundaryEdges n`.
3. **Lower bound for DL-shaped cuts**: every S-cut is trivial (`LS = 0`),
   every nonboundary P-cut has `Q_p = 0`, and each boundary P-cut activates only at a single
   `x^{(k)}`, so fewer than `n` P-cuts and S-cuts leave some `(x^{(k)}, z^{(k)}, 0)` feasible
   with objective `n + 1 < Z*`.
4. **Subsumption, PRS characterization, and lower bound for Hoogendoorn–Spliet inequalities**: for
   `M = {1}` and `L(N, 1) = 0`, the partial route-split inequalities subsume the route-split,
   partial route, and multi-route-split families; the only nontrivial PRS inequalities on wheel
   graphs are those of the `n` boundary routes `h^{(k)}`; and fewer than `n` valid inequalities
   from Hoogendoorn & Spliet (2023) leave some `(x^{(k)}, z^{(k)}, 0)` feasible with objective
   `n + 1 < Z*`.

## Main declarations

- **RMP & Theorem 6**: `Papers.arxiv_2508_05877.wheelQfn`,
  `Papers.arxiv_2508_05877.WheelRMPFeasible`,
  `Papers.arxiv_2508_05877.wheelRMP_unaugmented_optimal`,
  `Papers.arxiv_2508_05877.wheel_minRecoursePartitionEdges_boundary_eq`,
  `Papers.arxiv_2508_05877.wheel_isValidECutSpec_boundary`,
  `Papers.arxiv_2508_05877.wheel_one_ecut_recourse_exact`,
  `Papers.arxiv_2508_05877.wheel_one_ecut_optimal`.
- **Section 5.4 illustration**: `Papers.arxiv_2508_05877.wheel_selectedEdgeSet_eq_boundary`.
- **Theorem 7**: `Papers.arxiv_2508_05877.wheel_exists_nonboundary`,
  `Papers.arxiv_2508_05877.wheel_minRecoursePartition_strict_subset_eq_zero`,
  `Papers.arxiv_2508_05877.wheel_minRecoursePartition_univ_eq_zero`,
  `Papers.arxiv_2508_05877.wheel_isValidSCutSpec_eq_zero`,
  `Papers.arxiv_2508_05877.wheel_n_dl_cuts_needed`.
- **Remark 5, Lemma 3 & Theorem 8**: `Papers.arxiv_2508_05877.SatisfiesRouteSplit`,
  `Papers.arxiv_2508_05877.SatisfiesPartialRouteInequality`,
  `Papers.arxiv_2508_05877.IsMultiRouteSplitActivation`,
  `Papers.arxiv_2508_05877.SatisfiesMultiRouteSplit`,
  `Papers.arxiv_2508_05877.wheelBoundaryPartialRoute`,
  `Papers.arxiv_2508_05877.wheel_prs_characterization`,
  `Papers.arxiv_2508_05877.WheelHSCut`,
  `Papers.arxiv_2508_05877.wheel_n_hs_cuts_needed`.

## References

- Section 5.3 and Section 5.4 of `main_v2.tex`.
-/

public section

namespace Papers.arxiv_2508_05877

open MeasureTheory ProbabilityTheory

/-! ### 1. Wheel-graph recourse functional, RMP, and Theorem 6 (`thm:one-ecut`) -/

section Theorem6ECut

/-- Wheel-graph OR recourse functional for parameters `n`, `μ ∈ [0, 1]`. -/
@[expose]
noncomputable def wheelQfn (n : ℕ) (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) : List (Fin n) → ℝ :=
  orRecourse (wheelCost n) 0 0 (n - 1) (wheelLaw n (wheelProb μ hμ0 hμ1))

lemma wheelQfn_def (n : ℕ) (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (p : List (Fin n)) :
    wheelQfn n μ hμ0 hμ1 p =
      orRecourse (wheelCost n) 0 0 (n - 1) (wheelLaw n (wheelProb μ hμ0 hμ1)) p := rfl

lemma wheelQfn_nonneg (n : ℕ) (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (p : List (Fin n)) :
    0 ≤ wheelQfn n μ hμ0 hμ1 p :=
  orRecourse_nonneg (wheelCost n) le_rfl le_rfl (n - 1) (wheelLaw n (wheelProb μ hμ0 hμ1)) p

lemma wheelQfn_reverse (n : ℕ) (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (p : List (Fin n)) :
    wheelQfn n μ hμ0 hμ1 p.reverse = wheelQfn n μ hμ0 hμ1 p :=
  orRecourse_reverse (wheelCost n) 0 0 (n - 1) (wheelLaw n (wheelProb μ hμ0 hμ1)) p

/-- Relaxed master problem (RMP) feasibility on the wheel-graph instance: first-stage feasibility
with `M = {1}`, `Q = n - 1`, and `θ ≥ 0`. -/
@[expose]
def WheelRMPFeasible (n : ℕ) (μ f : ℝ) (x : Sym2 (Option (Fin n)) → ℝ) (z : ℕ → ℝ)
    (θ : Fin n → ℝ) : Prop :=
  IsFirstStageFeasible (fun _ ↦ μ) f ((n : ℝ) - 1) {1} x z ∧ ∀ i : Fin n, 0 ≤ θ i

lemma wheelRMPFeasible_def (n : ℕ) (μ f : ℝ) (x : Sym2 (Option (Fin n)) → ℝ) (z : ℕ → ℝ)
    (θ : Fin n → ℝ) :
    WheelRMPFeasible n μ f x z θ ↔
      IsFirstStageFeasible (fun _ ↦ μ) f ((n : ℝ) - 1) {1} x z ∧ ∀ i : Fin n, 0 ≤ θ i := Iff.rfl

private lemma wheel_mu_le_cap {n : ℕ} (hn : 4 ≤ n) {μ f : ℝ} (hμ0 : 0 < μ)
    (hf : (n : ℝ) * μ ≤ f * ((n : ℝ) - 1)) : μ ≤ f * ((n : ℝ) - 1) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  calc μ = 1 * μ := (one_mul _).symm
    _ ≤ (n : ℝ) * μ := mul_le_mul_of_nonneg_right hn1 hμ0.le
    _ ≤ f * ((n : ℝ) - 1) := hf

private lemma wheel_isPathPartition_singleton {ι : Type*} {μ : ι → ℝ} {f Q : ℝ} {S : Finset ι}
    {p : List ι} (hp : IsFeasiblePath μ f Q p) (hnodes : pathNodes p = S) :
    IsPathPartition μ f Q S 1 {p} := by
  refine ⟨Finset.card_singleton p, fun q hq ↦ (Finset.mem_singleton.mp hq) ▸ hp,
    fun q₁ hq₁ q₂ hq₂ hne ↦ ?_, fun i ↦ ?_⟩
  · rw [Finset.mem_coe, Finset.mem_singleton] at hq₁ hq₂
    exact absurd (hq₁.trans hq₂.symm) hne
  · simp only [Finset.mem_singleton, exists_eq_left]
    rw [hnodes]

private lemma wheel_partitionEdgeFlow_singleton_edgeSetOf {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : List ι} (hp : p ≠ []) {e : Sym2 (Option ι)}
    (he : e ∈ edgeSetOf (Finset.univ : Finset ι)) :
    partitionEdgeFlow {p} e = if e ∈ pathEdges p then 1 else 0 := by
  classical
  rcases mem_edgeSetOf_iff.mp he with ⟨a, _, b, _, _, rfl⟩
  rw [partitionEdgeFlow_def, Finset.sum_singleton, routeEdgeFlow_def]
  cases hp_eq : p with
  | nil => exact absurd hp_eq hp
  | cons x xs =>
    have hne1 : s(some a, some b) ≠ s(none, some x) := by
      intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> simp at *
    have hne2 : s(some a, some b) ≠ s(none, some ((x :: xs).getLast (List.cons_ne_nil x xs))) := by
      intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> simp at *
    by_cases hmem : s(some a, some b) ∈ pathEdges (x :: xs) <;> simp [hne1, hne2, hmem]

private lemma wheel_firstStageCost_ge {n : ℕ} (hn : 4 ≤ n) {μ f : ℝ} (hμ0 : 0 < μ)
    (hf : (n : ℝ) * μ ≤ f * ((n : ℝ) - 1)) {x : Sym2 (Option (Fin n)) → ℝ} {z : ℕ → ℝ}
    (hxz : IsFirstStageFeasible (fun _ ↦ μ) f ((n : ℝ) - 1) {1} x z) :
    (n : ℝ) + 1 ≤ firstStageCost (wheelCost n) x := by
  rcases (wheel_isFirstStageFeasible_iff hn hμ0 hf).mp hxz with ⟨p, hnodup, hnodes, rfl, _⟩
  by_cases hp : wheelIsBoundary n p
  · rw [wheel_firstStageCost_boundary hn hp]
  · linarith [wheel_firstStageCost_nonboundary hn hnodup hnodes hp]

/-- Without recourse cuts, the unaugmented RMP has optimal value `n + 1 < n + 1 + q* = Z*`,
attained by every boundary route with `θ = 0`. -/
theorem wheelRMP_unaugmented_optimal {n : ℕ} (hn : 4 ≤ n) {μ f : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hf : (n : ℝ) * μ ≤ f * ((n : ℝ) - 1)) :
    (∀ (x : Sym2 (Option (Fin n)) → ℝ) (z : ℕ → ℝ) (θ : Fin n → ℝ),
      WheelRMPFeasible n μ f x z θ →
      (n : ℝ) + 1 ≤ firstStageCost (wheelCost n) x + ∑ i : Fin n, θ i) ∧
    (∀ k : Fin n,
      WheelRMPFeasible n μ f (partitionEdgeFlow {wheelBoundaryPath n k})
        (partitionFleetIndicator 1) (fun _ ↦ 0) ∧
      firstStageCost (wheelCost n) (partitionEdgeFlow {wheelBoundaryPath n k}) +
        ∑ _i : Fin n, (0 : ℝ) = (n : ℝ) + 1 ∧
      (n : ℝ) + 1 < (n : ℝ) + 1 + wheelQStar n μ) := by
  refine ⟨fun x z θ ⟨hxz, hθ⟩ ↦ ?_, fun k ↦ ?_⟩
  · linarith [wheel_firstStageCost_ge hn hμ0 hf hxz,
      Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ hθ i]
  · have hfeas := (wheel_boundary_feasible_and_optimal hn hμ0 hμ1 hf k).1
    have hcost := wheel_firstStageCost_boundary hn (wheelBoundaryPath_isBoundary hn k)
    have hq := (wheel_qStar_bounds hn hμ0 hμ1).1
    exact ⟨⟨hfeas, fun _ ↦ le_rfl⟩, by simp [hcost], by linarith⟩

/-- On wheel-graph instances, the minimum single-route recourse using only boundary edges `E_1`
equals `q*`. -/
theorem wheel_minRecoursePartitionEdges_boundary_eq {n : ℕ} (hn : 4 ≤ n) {μ f : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (hf : (n : ℝ) * μ ≤ f * ((n : ℝ) - 1)) :
    minRecoursePartitionEdges (wheelQfn n μ hμ0.le hμ1.le) (fun _ ↦ μ) f ((n : ℝ) - 1)
        Finset.univ (wheelBoundaryEdges n) 1 = (wheelQStar n μ : WithTop ℝ) := by
  have : NeZero n := ⟨by omega⟩
  let p₀ := wheelBoundaryPath n 0
  have hp₀_feas : IsFeasiblePath (fun _ ↦ μ) f ((n : ℝ) - 1) p₀ :=
    ⟨wheelBoundaryPath_ne_nil (by omega) 0, wheelBoundaryPath_nodup n 0,
      by rw [wheelBoundaryPath_nodes]; simpa using hf⟩
  have hpart₀ := wheel_isPathPartition_singleton hp₀_feas (wheelBoundaryPath_nodes n 0)
  have hE₀ : ∀ q ∈ ({p₀} : Finset (List (Fin n))), pathEdges q ⊆ wheelBoundaryEdges n :=
    fun q hq ↦ (Finset.mem_singleton.mp hq) ▸ (wheelBoundaryPath_isBoundary hn 0).2.2
  have hle : minRecoursePartitionEdges (wheelQfn n μ hμ0.le hμ1.le) (fun _ ↦ μ) f ((n : ℝ) - 1)
      Finset.univ (wheelBoundaryEdges n) 1 ≤ (wheelQStar n μ : WithTop ℝ) := by
    have h1 := minRecoursePartitionEdges_le_of_isPathPartition
      (Qfn := wheelQfn n μ hμ0.le hμ1.le) hpart₀ hE₀
    rwa [Finset.sum_singleton, wheelQfn_def,
      wheel_orRecourse_boundary hn hμ0 hμ1 (wheelBoundaryPath_isBoundary hn 0)] at h1
  have hge : (wheelQStar n μ : WithTop ℝ) ≤
      minRecoursePartitionEdges (wheelQfn n μ hμ0.le hμ1.le) (fun _ ↦ μ) f ((n : ℝ) - 1)
        Finset.univ (wheelBoundaryEdges n) 1 := by
    rw [le_minRecoursePartitionEdges_iff ⟨{p₀}, hpart₀, hE₀⟩]
    intro π hπ hE
    rcases Finset.card_eq_one.mp hπ.1 with ⟨p, rfl⟩
    have hp_feas := hπ.2.1 p (Finset.mem_singleton_self p)
    have hnodes : pathNodes p = Finset.univ := by
      ext i; simpa using (hπ.2.2.2 i).mp (Finset.mem_univ i)
    have hbound : wheelIsBoundary n p :=
      ⟨hp_feas.2.1, hnodes, hE p (Finset.mem_singleton_self p)⟩
    rw [Finset.sum_singleton, wheelQfn_def, wheel_orRecourse_boundary hn hμ0 hμ1 hbound]
  exact le_antisymm hle hge

/-- The boundary edge-set specification `(wheelBoundaryEdges n, 1, wheelQStar n μ)` is a valid
E-cut specification on `Finset.univ`. -/
theorem wheel_isValidECutSpec_boundary {n : ℕ} (hn : 4 ≤ n) {μ f : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hf : (n : ℝ) * μ ≤ f * ((n : ℝ) - 1)) :
    IsValidECutSpec (wheelQfn n μ hμ0.le hμ1.le) (fun _ ↦ μ) f ((n : ℝ) - 1)
      Finset.univ (wheelBoundaryEdges n) 1 (wheelQStar n μ) := by
  have : NeZero n := ⟨by omega⟩
  rw [isValidECutSpec_def]
  refine ⟨wheelBoundaryEdges_subset_edgeSetOf (by omega), le_rfl,
    one_le_minEdgeSubgraphVehicles _ Finset.univ_nonempty (fun _ _ ↦ wheel_mu_le_cap hn hμ0 hf),
    (wheel_qStar_bounds hn hμ0 hμ1).1.le, ?_⟩
  rw [wheel_minRecoursePartitionEdges_boundary_eq hn hμ0 hμ1 hf]

private lemma wheel_ecut_rhs_boundary {n : ℕ} (hn : 4 ≤ n) (μ : ℝ) {p : List (Fin n)}
    (hp : wheelIsBoundary n p) :
    wheelQStar n μ * ((∑ e ∈ wheelBoundaryEdges n, partitionEdgeFlow {p} e) -
        ((Finset.univ : Finset (Fin n)).card : ℝ) + (1 : ℕ) + 1) = wheelQStar n μ := by
  rw [sum_wheelBoundaryEdges_boundary hn hp, Finset.card_fin, Nat.cast_one]; ring

private lemma wheel_ecut_rhs_nonboundary {n : ℕ} (hn : 4 ≤ n) {μ : ℝ} (hμ0 : 0 ≤ μ)
    {p : List (Fin n)} (hnodup : p.Nodup) (hnodes : pathNodes p = Finset.univ)
    (hnot : ¬ wheelIsBoundary n p) :
    wheelQStar n μ * ((∑ e ∈ wheelBoundaryEdges n, partitionEdgeFlow {p} e) -
        ((Finset.univ : Finset (Fin n)).card : ℝ) + (1 : ℕ) + 1) ≤ 0 := by
  have hq0 : 0 ≤ wheelQStar n μ := by
    rw [wheelQStar_eq]; exact mul_nonneg (pow_nonneg hμ0 _) (le_min (by positivity) (by norm_num))
  have hsum := sum_wheelBoundaryEdges_nonboundary hn hnodup hnodes hnot
  rw [Finset.card_fin, Nat.cast_one]
  exact mul_nonpos_of_nonneg_of_nonpos hq0 (by linarith)

/-- The single boundary E-cut Eq. (5.4) with `θ ≥ 0` represents the exact OR
recourse function `wheelQfn` at every single-route feasible flow `x`. -/
theorem wheel_one_ecut_recourse_exact {n : ℕ} (hn : 4 ≤ n) {μ f : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (_hf : (n : ℝ) * μ ≤ f * ((n : ℝ) - 1)) {p : List (Fin n)} (hnodup : p.Nodup)
    (hnodes : pathNodes p = Finset.univ) :
    (∀ θ : Fin n → ℝ, (∀ i, 0 ≤ θ i) →
      SatisfiesECut (wheelBoundaryEdges n) Finset.univ 1 (wheelQStar n μ)
        (partitionEdgeFlow {p}) θ →
      wheelQfn n μ hμ0.le hμ1.le p ≤ ∑ i : Fin n, θ i) ∧
    (∃ θ : Fin n → ℝ, (∀ i, 0 ≤ θ i) ∧
      SatisfiesECut (wheelBoundaryEdges n) Finset.univ 1 (wheelQStar n μ)
        (partitionEdgeFlow {p}) θ ∧
      ∑ i : Fin n, θ i = wheelQfn n μ hμ0.le hμ1.le p) := by
  have : NeZero n := ⟨by omega⟩
  by_cases hp : wheelIsBoundary n p
  · refine ⟨fun θ _ hcut ↦ ?_, ⟨fun i ↦ if i = 0 then wheelQStar n μ else 0,
      fun i ↦ by by_cases hi : i = 0 <;> simp [hi, (wheel_qStar_bounds hn hμ0 hμ1).1.le],
      ?_, ?_⟩⟩
    · rw [satisfiesECut_def, wheel_ecut_rhs_boundary hn μ hp] at hcut
      rwa [wheelQfn_def, wheel_orRecourse_boundary hn hμ0 hμ1 hp]
    · rw [satisfiesECut_def, wheel_ecut_rhs_boundary hn μ hp]; simp
    · rw [wheelQfn_def, wheel_orRecourse_boundary hn hμ0 hμ1 hp]; simp
  · refine ⟨fun θ hθ _ ↦ ?_, ⟨fun _ ↦ 0, fun _ ↦ le_rfl, ?_, ?_⟩⟩
    · rw [wheelQfn_def, wheel_orRecourse_nonboundary hn hμ0.le hμ1.le hnodup hnodes hp]
      exact Finset.sum_nonneg fun i _ ↦ hθ i
    · rw [satisfiesECut_def]; simpa using wheel_ecut_rhs_nonboundary hn hμ0.le hnodup hnodes hp
    · rw [wheelQfn_def, wheel_orRecourse_nonboundary hn hμ0.le hμ1.le hnodup hnodes hp]; simp

/-- **Theorem 6**: augmenting RMP with the single E-cut on
`wheelBoundaryEdges n` yields optimal value `Z* = n + 1 + q*`, attained by every boundary route.
-/
theorem wheel_one_ecut_optimal {n : ℕ} (hn : 4 ≤ n) {μ f : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hf : (n : ℝ) * μ ≤ f * ((n : ℝ) - 1)) :
    (∀ (x : Sym2 (Option (Fin n)) → ℝ) (z : ℕ → ℝ) (θ : Fin n → ℝ),
      WheelRMPFeasible n μ f x z θ →
      SatisfiesECut (wheelBoundaryEdges n) Finset.univ 1 (wheelQStar n μ) x θ →
      (n : ℝ) + 1 + wheelQStar n μ ≤ firstStageCost (wheelCost n) x + ∑ i : Fin n, θ i) ∧
    (∀ k : Fin n, ∃ θ : Fin n → ℝ,
      WheelRMPFeasible n μ f (partitionEdgeFlow {wheelBoundaryPath n k})
        (partitionFleetIndicator 1) θ ∧
      SatisfiesECut (wheelBoundaryEdges n) Finset.univ 1 (wheelQStar n μ)
        (partitionEdgeFlow {wheelBoundaryPath n k}) θ ∧
      firstStageCost (wheelCost n) (partitionEdgeFlow {wheelBoundaryPath n k}) +
        ∑ i : Fin n, θ i = (n : ℝ) + 1 + wheelQStar n μ) := by
  refine ⟨fun x z θ ⟨hxz, hθ⟩ hcut ↦ ?_, fun k ↦ ?_⟩
  · rcases (wheel_isFirstStageFeasible_iff hn hμ0 hf).mp hxz with ⟨p, hnodup, hnodes, rfl, _⟩
    by_cases hp : wheelIsBoundary n p
    · rw [wheel_firstStageCost_boundary hn hp]
      rw [satisfiesECut_def, wheel_ecut_rhs_boundary hn μ hp] at hcut
      linarith
    · have hfs := wheel_firstStageCost_nonboundary hn hnodup hnodes hp
      have hsum := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ hθ i
      have hqb := (wheel_qStar_bounds hn hμ0 hμ1).2
      linarith
  · let θ : Fin n → ℝ := fun i ↦ if i = k then wheelQStar n μ else 0
    have hθ_nn : ∀ i : Fin n, 0 ≤ θ i := fun i ↦ by
      dsimp only [θ]; split_ifs
      · exact (wheel_qStar_bounds hn hμ0 hμ1).1.le
      · exact le_rfl
    have hsum : ∑ i : Fin n, θ i = wheelQStar n μ := by simp [θ]
    refine ⟨θ, ⟨(wheel_boundary_feasible_and_optimal hn hμ0 hμ1 hf k).1, hθ_nn⟩, ?_, ?_⟩
    · rw [satisfiesECut_def, wheel_ecut_rhs_boundary hn μ (wheelBoundaryPath_isBoundary hn k), hsum]
    · rw [wheel_firstStageCost_boundary hn (wheelBoundaryPath_isBoundary hn k), hsum]

end Theorem6ECut

/-! ### 2. Section 5.4 illustration: active edge-set selection on wheel graphs -/

section Section54Illustration

private lemma wheel_edgePreventiveCost_boundary {n : ℕ} (hn : 2 ≤ n) {e : Sym2 (Option (Fin n))}
    (he : e ∈ wheelBoundaryEdges n) : edgePreventiveCost (wheelCost n) 0 e = 1 := by
  have : NeZero n := ⟨by omega⟩
  rcases mem_wheelBoundaryEdges_iff.mp he with ⟨k, rfl⟩
  rw [edgePreventiveCost_mk]
  exact wheelPreventiveCost_boundary hn (mem_wheelBoundaryEdges_succ n k)

private lemma wheel_edgePreventiveCost_diagonal {n : ℕ} {e : Sym2 (Option (Fin n))}
    (he : e ∈ wheelDiagonalEdges n) : edgePreventiveCost (wheelCost n) 0 e = 0 := by
  rcases mem_wheelDiagonalEdges_iff.mp he with ⟨hedge, _⟩
  rcases mem_edgeSetOf_iff.mp hedge with ⟨i, _, j, _, _, rfl⟩
  rw [edgePreventiveCost_mk]
  exact wheelPreventiveCost_diagonal he

/-- **Section 5.4 wheel-graph illustration**: at any boundary
route `x = partitionEdgeFlow {wheelBoundaryPath n k}` and `S = Finset.univ`, the active edge-set
selection rule recovers precisely `wheelBoundaryEdges n`. -/
theorem wheel_selectedEdgeSet_eq_boundary {n : ℕ} (hn : 4 ≤ n) (k : Fin n) :
    selectedEdgeSet (wheelCost n) 0 Finset.univ
      (partitionEdgeFlow {wheelBoundaryPath n k}) = wheelBoundaryEdges n := by
  classical
  have : NeZero n := ⟨by omega⟩
  let x := partitionEdgeFlow {wheelBoundaryPath n k}
  let active := (edgeSetOf (Finset.univ : Finset (Fin n))).filter (fun e ↦ 0 < x e)
  have hact_eq : active = pathEdges (wheelBoundaryPath n k) := by
    ext e
    simp only [active, Finset.mem_filter]
    constructor
    · rintro ⟨he_sub, hx_pos⟩
      dsimp only [x] at hx_pos
      rw [wheel_partitionEdgeFlow_singleton_edgeSetOf
        (wheelBoundaryPath_ne_nil (by omega) k) he_sub] at hx_pos
      by_contra hnot; simp [hnot] at hx_pos
    · intro he
      have he_sub := edgeSetOf_mono (Finset.subset_univ _)
        (pathEdges_subset_edgeSetOf (wheelBoundaryPath_nodup n k) he)
      refine ⟨he_sub, ?_⟩
      dsimp only [x]
      rw [wheel_partitionEdgeFlow_singleton_edgeSetOf
        (wheelBoundaryPath_ne_nil (by omega) k) he_sub]
      simp [he]
  have hact_ne : active.Nonempty := by
    rw [hact_eq, ← Finset.card_pos, card_pathEdges_of_nodup (wheelBoundaryPath_nodup n k),
      wheelBoundaryPath_length]
    omega
  have hcMin : active.inf' hact_ne (edgePreventiveCost (wheelCost n) 0) = 1 := by
    refine le_antisymm ?_ ((Finset.le_inf'_iff _ _).mpr fun e he ↦ ?_)
    · obtain ⟨e₀, he₀⟩ := hact_ne
      exact (Finset.inf'_le _ he₀).trans (wheel_edgePreventiveCost_boundary (by omega)
        ((wheelBoundaryPath_isBoundary hn k).2.2 (hact_eq ▸ he₀))).le
    · exact (wheel_edgePreventiveCost_boundary (by omega)
        ((wheelBoundaryPath_isBoundary hn k).2.2 (hact_eq ▸ he))).ge
  rw [selectedEdgeSet_def]; dsimp only
  split_ifs with h
  · have hinf_eq :
        ((edgeSetOf (Finset.univ : Finset (Fin n))).filter (fun e ↦ 0 < x e)).inf' h
          (edgePreventiveCost (wheelCost n) 0) = 1 := hcMin
    ext e
    rw [Finset.mem_filter, hinf_eq]
    constructor
    · rintro ⟨he_sub, hle⟩
      by_contra hnot
      rw [wheel_edgePreventiveCost_diagonal (mem_wheelDiagonalEdges_iff.mpr ⟨he_sub, hnot⟩)] at hle
      norm_num at hle
    · intro he_b
      refine ⟨wheelBoundaryEdges_subset_edgeSetOf (by omega) he_b, ?_⟩
      rw [wheel_edgePreventiveCost_boundary (by omega) he_b]
  · exact absurd hact_ne h

end Section54Illustration

/-! ### 3. Theorem 7 (`thm:n-DL`): fewer than `n` P-cuts and S-cuts are insufficient -/

section Theorem7DL

private lemma mem_pathEdges_iff_exists_getElem' {ι : Type*} {l : List ι} {e : Sym2 (Option ι)} :
    e ∈ pathEdges l ↔
      ∃ (t : ℕ) (ht : t + 1 < l.length), e = s(some l[t], some l[t + 1]) := by
  classical
  induction l with
  | nil => simp
  | cons a tail ih => cases tail with
    | nil => simp
    | cons b rest =>
      rw [pathEdges_cons_cons, Finset.mem_insert, ih]
      refine ⟨?_, ?_⟩
      · rintro (rfl | ⟨t, ht, rfl⟩)
        · exact ⟨0, by simp, rfl⟩
        · exact ⟨t + 1, by simp only [List.length_cons] at ht ⊢; omega, rfl⟩
      · rintro ⟨t, ht, rfl⟩; cases t with
        | zero => exact Or.inl rfl
        | succ t' => exact Or.inr ⟨t', by simp only [List.length_cons] at ht ⊢; omega, rfl⟩

/-- Explicit nonboundary Hamiltonian path on `Fin n` for every `n ≥ 4`. -/
theorem wheel_exists_nonboundary {n : ℕ} (hn : 4 ≤ n) :
    ∃ p : List (Fin n), p.Nodup ∧ pathNodes p = Finset.univ ∧ ¬ wheelIsBoundary n p := by
  have : NeZero n := ⟨by omega⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap (0 : Fin n) (1 : Fin n)
  let p : List (Fin n) := List.ofFn σ
  have hnodup : p.Nodup := List.nodup_ofFn.mpr σ.injective
  have hnodes : pathNodes p = Finset.univ := by
    ext i; simp only [Finset.mem_univ, iff_true, mem_pathNodes_iff, p, List.mem_ofFn]
    exact ⟨σ.symm i, σ.apply_symm_apply i⟩
  have h10 : (⟨1, by omega⟩ : Fin n) = (1 : Fin n) :=
    Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < n)])
  have h2_ne0 : (⟨2, by omega⟩ : Fin n) ≠ 0 := Fin.ne_of_val_ne (by simp)
  have h2_ne1 : (⟨2, by omega⟩ : Fin n) ≠ 1 :=
    Fin.ne_of_val_ne (by simp [Nat.mod_eq_of_lt (by omega : 1 < n)])
  have hget1 : p[1]'(by simp [p]; omega) = 0 := by simp [p, h10, σ]
  have hget2 : p[2]'(by simp [p]; omega) = ⟨2, by omega⟩ := by
    simp [p, σ, Equiv.swap_apply_of_ne_of_ne h2_ne0 h2_ne1]
  have he_mem : s(some (0 : Fin n), some (⟨2, by omega⟩ : Fin n)) ∈ pathEdges p :=
    mem_pathEdges_iff_exists_getElem'.mpr ⟨1, by simp [p]; omega, by rw [hget1, hget2]⟩
  have he_not : s(some (0 : Fin n), some (⟨2, by omega⟩ : Fin n)) ∉ wheelBoundaryEdges n := by
    rw [mem_wheelBoundaryEdges_some_iff]
    rintro (h | h) <;> have hv := congrArg Fin.val h <;>
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n),
        Nat.mod_eq_of_lt (by omega : 2 + 1 < n)] at hv
  exact ⟨p, hnodup, hnodes, fun hb ↦ he_not (hb.2.2 he_mem)⟩

/-- On wheel-graph instances, every nonempty strict subset `S ⊂ N` has `L(S, 1) = 0`. -/
theorem wheel_minRecoursePartition_strict_subset_eq_zero {n : ℕ} (hn : 4 ≤ n) {μ f : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hf : (n : ℝ) * μ ≤ f * ((n : ℝ) - 1))
    {S : Finset (Fin n)} (hSne : S.Nonempty) (hSsub : S ⊂ Finset.univ) :
    minRecoursePartition (wheelQfn n μ hμ0.le hμ1.le) (fun _ ↦ μ) f ((n : ℝ) - 1) S 1 =
      (0 : WithTop ℝ) := by
  classical
  let p := S.toList
  have hp_nd : p.Nodup := S.nodup_toList
  have hp_nodes : pathNodes p = S := by ext x; simp [p, mem_pathNodes_iff]
  have hp_ne : p ≠ [] := by obtain ⟨a, ha⟩ := hSne; exact List.ne_nil_of_mem (S.mem_toList.mpr ha)
  have hp_len : p.length ≤ n - 1 := by
    have hlt := Finset.card_lt_card hSsub
    rw [Finset.card_fin, ← hp_nodes, pathNodes_card_eq_length hp_nd] at hlt; omega
  have hp_cap : ∑ i ∈ pathNodes p, μ ≤ f * ((n : ℝ) - 1) := by
    rw [hp_nodes, Finset.sum_const, nsmul_eq_mul]
    have hcard_le : (S.card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_le_univ S).trans_eq (Finset.card_fin n)
    exact (mul_le_mul_of_nonneg_right hcard_le hμ0.le).trans hf
  have hpart := wheel_isPathPartition_singleton ⟨hp_ne, hp_nd, hp_cap⟩ hp_nodes
  have hq0 := wheel_orRecourse_eq_zero_of_length_le hn hμ0.le hμ1.le hp_len
  refine le_antisymm ?_ (le_minRecoursePartition_iff ⟨{p}, hpart⟩ |>.mpr fun _ _ ↦
    WithTop.coe_le_coe.mpr (Finset.sum_nonneg fun q _ ↦ wheelQfn_nonneg n μ hμ0.le hμ1.le q))
  have h1 := minRecoursePartition_le_of_isPathPartition (Qfn := wheelQfn n μ hμ0.le hμ1.le) hpart
  rwa [Finset.sum_singleton, wheelQfn_def, hq0] at h1

/-- On wheel-graph instances, `L(N, 1) = 0`. -/
theorem wheel_minRecoursePartition_univ_eq_zero {n : ℕ} (hn : 4 ≤ n) {μ f : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (hf : (n : ℝ) * μ ≤ f * ((n : ℝ) - 1)) :
    minRecoursePartition (wheelQfn n μ hμ0.le hμ1.le) (fun _ ↦ μ) f ((n : ℝ) - 1)
      Finset.univ 1 = (0 : WithTop ℝ) := by
  obtain ⟨p, hp_nd, hp_nodes, hp_not⟩ := wheel_exists_nonboundary hn
  have hp_ne : p ≠ [] := List.ne_nil_of_length_pos
    (by rw [← pathNodes_card_eq_length hp_nd, hp_nodes, Finset.card_fin]; omega)
  have hp_feas : IsFeasiblePath (fun _ ↦ μ) f ((n : ℝ) - 1) p :=
    ⟨hp_ne, hp_nd, by rw [hp_nodes]; simpa using hf⟩
  have hpart := wheel_isPathPartition_singleton hp_feas hp_nodes
  have hq0 := wheel_orRecourse_nonboundary hn hμ0.le hμ1.le hp_nd hp_nodes hp_not
  refine le_antisymm ?_ (le_minRecoursePartition_iff ⟨{p}, hpart⟩ |>.mpr fun _ _ ↦
    WithTop.coe_le_coe.mpr (Finset.sum_nonneg fun q _ ↦ wheelQfn_nonneg n μ hμ0.le hμ1.le q))
  have h1 := minRecoursePartition_le_of_isPathPartition (Qfn := wheelQfn n μ hμ0.le hμ1.le) hpart
  rwa [Finset.sum_singleton, wheelQfn_def, hq0] at h1

/-- Every valid S-cut on a wheel-graph instance has `LS = 0` (and `mS = 1`, `S.Nonempty`). -/
theorem wheel_isValidSCutSpec_eq_zero {n : ℕ} (hn : 4 ≤ n) {μ f : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hf : (n : ℝ) * μ ≤ f * ((n : ℝ) - 1)) {S : Finset (Fin n)} {mS : ℕ} {LS : ℝ}
    (hspec : IsValidSCutSpec (wheelQfn n μ hμ0.le hμ1.le) (fun _ ↦ μ) f ((n : ℝ) - 1)
      S mS LS) : S.Nonempty ∧ mS = 1 ∧ LS = 0 := by
  rcases hspec with ⟨hmS_ge, hmS_le, hLS_ge, hLS_le⟩
  have hSne : S.Nonempty := by
    by_contra hEmp; rw [Finset.not_nonempty_iff_eq_empty] at hEmp; subst hEmp
    have hmv : minVehicles (fun _ ↦ μ) f ((n : ℝ) - 1) (∅ : Finset (Fin n)) = 0 :=
      Nat.eq_zero_of_le_zero (minVehicles_le_of_isPathPartition (π := ∅)
        ⟨Finset.card_empty, by simp, fun _ h ↦ by simp at h, by simp⟩)
    omega
  have hm_eq : mS = 1 := by
    classical
    let p := S.toList
    have hp_nodes : pathNodes p = S := by ext x; simp [p, mem_pathNodes_iff]
    have hp_ne : p ≠ [] := by obtain ⟨a, ha⟩ := hSne; exact List.ne_nil_of_mem (S.mem_toList.mpr ha)
    have hS_cap : ∑ i ∈ pathNodes p, μ ≤ f * ((n : ℝ) - 1) := by
      rw [hp_nodes, Finset.sum_const, nsmul_eq_mul]
      have hcard_le : (S.card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Finset.card_le_univ S).trans_eq (Finset.card_fin n)
      exact (mul_le_mul_of_nonneg_right hcard_le hμ0.le).trans hf
    have hmv_le := minVehicles_le_of_isPathPartition
      (wheel_isPathPartition_singleton ⟨hp_ne, S.nodup_toList, hS_cap⟩ hp_nodes)
    omega
  subst hm_eq
  have hL_zero :
      minRecoursePartition (wheelQfn n μ hμ0.le hμ1.le) (fun _ ↦ μ) f ((n : ℝ) - 1) S 1 =
        (0 : WithTop ℝ) := by
    by_cases hU : S = Finset.univ
    · subst hU; exact wheel_minRecoursePartition_univ_eq_zero hn hμ0 hμ1 hf
    · exact wheel_minRecoursePartition_strict_subset_eq_zero hn hμ0 hμ1 hf hSne
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, hU⟩)
  rw [hL_zero] at hLS_le
  change (LS : WithTop ℝ) ≤ ((0 : ℝ) : WithTop ℝ) at hLS_le
  rw [WithTop.coe_le_coe] at hLS_le
  exact ⟨hSne, rfl, le_antisymm hLS_le hLS_ge⟩

/-- Every valid S-cut on a wheel-graph instance is trivially satisfied for all `x` and `θ ≥ 0`.
-/
theorem wheel_satisfiesSCut_of_isValid {n : ℕ} (hn : 4 ≤ n) {μ f : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hf : (n : ℝ) * μ ≤ f * ((n : ℝ) - 1)) {S : Finset (Fin n)} {mS : ℕ} {LS : ℝ}
    (hspec : IsValidSCutSpec (wheelQfn n μ hμ0.le hμ1.le) (fun _ ↦ μ) f ((n : ℝ) - 1) S mS LS)
    (x : Sym2 (Option (Fin n)) → ℝ) {θ : Fin n → ℝ} (hθ : ∀ i, 0 ≤ θ i) :
    SatisfiesSCut S mS LS x θ := by
  obtain ⟨_, _, rfl⟩ := wheel_isValidSCutSpec_eq_zero hn hμ0 hμ1 hf hspec
  rw [satisfiesSCut_def, zero_mul]
  exact Finset.sum_nonneg fun i _ ↦ hθ i

/-- Any nonboundary feasible path on a wheel-graph instance has `wheelQfn ... p = 0`. -/
theorem wheel_wheelQfn_eq_zero_of_not_isBoundary {n : ℕ} (hn : 4 ≤ n) {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμ1 : μ ≤ 1) {p : List (Fin n)} (hnodup : p.Nodup) (hnot : ¬ wheelIsBoundary n p) :
    wheelQfn n μ hμ0 hμ1 p = 0 := by
  by_cases huniv : pathNodes p = Finset.univ
  · exact wheel_orRecourse_nonboundary hn hμ0 hμ1 hnodup huniv hnot
  · have hlt : (pathNodes p).card < (Finset.univ : Finset (Fin n)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, huniv⟩)
    rw [pathNodes_card_eq_length hnodup, Finset.card_fin] at hlt
    exact wheel_orRecourse_eq_zero_of_length_le hn hμ0 hμ1 (by omega)

/-- A P-cut for `p` at `x = partitionEdgeFlow {wheelBoundaryPath n k}` and `θ = 0` is violated iff
`p = wheelBoundaryPath n k ∨ p = (wheelBoundaryPath n k).reverse`. -/
theorem wheel_pCut_at_boundary_zero_iff {n : ℕ} (hn : 4 ≤ n) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    {p : List (Fin n)} (hnodup : p.Nodup) (k : Fin n) :
    SatisfiesPCut (wheelQfn n μ hμ0.le hμ1.le) p
        (partitionEdgeFlow {wheelBoundaryPath n k}) (fun _ ↦ 0) ↔
      ¬ (p = wheelBoundaryPath n k ∨ p = (wheelBoundaryPath n k).reverse) := by
  rw [satisfiesPCut_def, Finset.sum_const_zero]
  by_cases hnot : wheelIsBoundary n p
  · rcases (wheel_isBoundary_iff hn).mp hnot with ⟨j, rfl | rfl⟩
    · rw [wheelQfn_def, wheel_orRecourse_boundary hn hμ0 hμ1 (wheelBoundaryPath_isBoundary hn j),
        wheelBoundaryPath_nodes, Finset.card_fin]
      by_cases hjk : j = k
      · subst hjk; rw [pathFlow_wheelBoundaryPath_self hn j,
          show ((n : ℝ) - 1) - (n : ℝ) + 2 = 1 by ring, mul_one]
        have hq := (wheel_qStar_bounds hn hμ0 hμ1).1
        exact iff_of_false (fun hle ↦ by linarith) (not_not.mpr (Or.inl rfl))
      · rw [pathFlow_wheelBoundaryPath_of_ne hn (Ne.symm hjk)]
        simp only [show ((n : ℝ) - 2) - (n : ℝ) + 2 = 0 by ring, mul_zero, le_rfl, true_iff,
          not_or]
        exact ⟨fun h ↦ hjk (wheelBoundaryPath_edgeFlow_inj hn (congrArg (fun q ↦
            partitionEdgeFlow {q}) h)), fun h ↦ wheelBoundaryPath_ne_reverse hn j k h⟩
    · have hrev_b : wheelIsBoundary n (wheelBoundaryPath n j).reverse :=
        (wheelIsBoundary_reverse_iff n _).mpr (wheelBoundaryPath_isBoundary hn j)
      rw [wheelQfn_def, wheel_orRecourse_boundary hn hμ0 hμ1 hrev_b,
        pathNodes_reverse, wheelBoundaryPath_nodes, Finset.card_fin, pathFlow_reverse]
      by_cases hjk : j = k
      · subst hjk; rw [pathFlow_wheelBoundaryPath_self hn j,
          show ((n : ℝ) - 1) - (n : ℝ) + 2 = 1 by ring, mul_one]
        have hq := (wheel_qStar_bounds hn hμ0 hμ1).1
        exact iff_of_false (fun hle ↦ by linarith) (not_not.mpr (Or.inr rfl))
      · rw [pathFlow_wheelBoundaryPath_of_ne hn (Ne.symm hjk)]
        simp only [show ((n : ℝ) - 2) - (n : ℝ) + 2 = 0 by ring, mul_zero, le_rfl, true_iff,
          not_or]
        exact ⟨fun h ↦ wheelBoundaryPath_ne_reverse hn k j h.symm,
          fun h ↦ hjk (wheelBoundaryPath_edgeFlow_inj hn (congrArg (fun q ↦
            partitionEdgeFlow {q}) (List.reverse_injective h)))⟩
  · rw [wheel_wheelQfn_eq_zero_of_not_isBoundary hn hμ0.le hμ1.le hnodup hnot, zero_mul]
    simp only [le_rfl, true_iff, not_or]
    exact ⟨fun h ↦ hnot (h ▸ wheelBoundaryPath_isBoundary hn k),
      fun h ↦ hnot (h ▸ (wheelIsBoundary_reverse_iff n _).mpr (wheelBoundaryPath_isBoundary hn k))⟩

private lemma wheel_boundary_match_unique {n : ℕ} (hn : 4 ≤ n) {p : List (Fin n)} {k₁ k₂ : Fin n}
    (h1 : p = wheelBoundaryPath n k₁ ∨ p = (wheelBoundaryPath n k₁).reverse)
    (h2 : p = wheelBoundaryPath n k₂ ∨ p = (wheelBoundaryPath n k₂).reverse) : k₁ = k₂ := by
  have hflow_eq : ∀ (q : List (Fin n)) (k : Fin n),
      q = wheelBoundaryPath n k ∨ q = (wheelBoundaryPath n k).reverse →
      partitionEdgeFlow {q} = partitionEdgeFlow {wheelBoundaryPath n k} := fun q k hq ↦ by
    rcases hq with rfl | rfl
    · rfl
    · ext e; simp only [partitionEdgeFlow_def, Finset.sum_singleton, routeEdgeFlow_reverse]
  exact wheelBoundaryPath_edgeFlow_inj hn ((hflow_eq p k₁ h1).symm.trans (hflow_eq p k₂ h2))

/-- **Theorem 7**: augmenting RMP with any finite collection of valid S-cuts
and fewer than `n` P-cuts leaves at least one boundary solution `(x^{(k)}, z^{(k)}, 0)` feasible
with objective `n + 1 < Z*`. -/
theorem wheel_n_dl_cuts_needed {n : ℕ} (hn : 4 ≤ n) {μ f : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hf : (n : ℝ) * μ ≤ f * ((n : ℝ) - 1))
    (S_fam : Finset (Finset (Fin n))) (mS : Finset (Fin n) → ℕ) (LS : Finset (Fin n) → ℝ)
    (hS_valid : ∀ S ∈ S_fam,
      IsValidSCutSpec (wheelQfn n μ hμ0.le hμ1.le) (fun _ ↦ μ) f ((n : ℝ) - 1) S (mS S) (LS S))
    (P_fam : Finset (List (Fin n)))
    (hP_feas : ∀ p ∈ P_fam, IsFeasiblePath (fun _ ↦ μ) f ((n : ℝ) - 1) p)
    (hP_card : P_fam.card < n) :
    ∃ k : Fin n,
      let x := partitionEdgeFlow {wheelBoundaryPath n k}
      let z := partitionFleetIndicator 1
      let θ : Fin n → ℝ := fun _ ↦ 0
      WheelRMPFeasible n μ f x z θ ∧
      (∀ S ∈ S_fam, SatisfiesSCut S (mS S) (LS S) x θ) ∧
      (∀ p ∈ P_fam, SatisfiesPCut (wheelQfn n μ hμ0.le hμ1.le) p x θ) ∧
      firstStageCost (wheelCost n) x + ∑ i : Fin n, θ i = (n : ℝ) + 1 ∧
      firstStageCost (wheelCost n) x + ∑ i : Fin n, θ i < (n : ℝ) + 1 + wheelQStar n μ := by
  classical
  let covered : Finset (Fin n) := Finset.univ.filter fun k ↦
    ∃ p ∈ P_fam, p = wheelBoundaryPath n k ∨ p = (wheelBoundaryPath n k).reverse
  have hcov_card : covered.card ≤ P_fam.card := by
    have hex : ∀ k : Fin n, k ∈ covered →
        ∃ p ∈ P_fam, p = wheelBoundaryPath n k ∨ p = (wheelBoundaryPath n k).reverse :=
      fun k hk ↦ (Finset.mem_filter.mp hk).2
    let fMap : Fin n → List (Fin n) :=
      fun k ↦ if hk : k ∈ covered then Classical.choose (hex k hk) else []
    have hf_eq : ∀ {k}, (hk : k ∈ covered) → fMap k = Classical.choose (hex k hk) := fun hk ↦ by
      dsimp only [fMap]; split_ifs; rfl
    refine Finset.card_le_card_of_injOn fMap (fun k hk ↦ (hf_eq (Finset.mem_coe.mp hk)) ▸
        (Classical.choose_spec (hex k (Finset.mem_coe.mp hk))).1) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
    have heq' : Classical.choose (hex k₁ (Finset.mem_coe.mp hk₁)) =
        Classical.choose (hex k₂ (Finset.mem_coe.mp hk₂)) := by
      rw [← hf_eq (Finset.mem_coe.mp hk₁), ← hf_eq (Finset.mem_coe.mp hk₂), heq]
    exact wheel_boundary_match_unique hn (Classical.choose_spec (hex k₁ (Finset.mem_coe.mp hk₁))).2
      (heq' ▸ (Classical.choose_spec (hex k₂ (Finset.mem_coe.mp hk₂))).2)
  have hne : (Finset.univ \ covered).Nonempty := by
    rw [← Finset.card_pos]
    have hsub := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) covered
    rw [Finset.card_fin, Finset.univ_inter] at hsub; omega
  obtain ⟨k, hk⟩ := hne
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, covered, Finset.mem_filter,
    not_exists] at hk
  have hrmp := (wheelRMP_unaugmented_optimal hn hμ0 hμ1 hf).2 k
  have hcost : firstStageCost (wheelCost n)
      (partitionEdgeFlow {wheelBoundaryPath n k}) = (n : ℝ) + 1 := by simpa using hrmp.2.1
  exact ⟨k, hrmp.1,
    fun S hS ↦ wheel_satisfiesSCut_of_isValid hn hμ0 hμ1 hf (hS_valid S hS) _ (fun _ ↦ le_rfl),
    fun p hp ↦ (wheel_pCut_at_boundary_zero_iff hn hμ0 hμ1 (hP_feas p hp).2.1 k).mpr
      (fun hmatch ↦ hk p ⟨hp, hmatch⟩),
    by simpa using hcost, by simpa [hcost] using hrmp.2.2⟩

/-- Combined-count corollary of Theorem 7. -/
theorem wheel_n_dl_cuts_needed_total {n : ℕ} (hn : 4 ≤ n) {μ f : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hf : (n : ℝ) * μ ≤ f * ((n : ℝ) - 1)) (S_fam : Finset (Finset (Fin n)))
    (mS : Finset (Fin n) → ℕ) (LS : Finset (Fin n) → ℝ)
    (hS_valid : ∀ S ∈ S_fam, IsValidSCutSpec (wheelQfn n μ hμ0.le hμ1.le) (fun _ ↦ μ) f
      ((n : ℝ) - 1) S (mS S) (LS S)) (P_fam : Finset (List (Fin n)))
    (hP_feas : ∀ p ∈ P_fam, IsFeasiblePath (fun _ ↦ μ) f ((n : ℝ) - 1) p)
    (hcard : S_fam.card + P_fam.card < n) :
    ∃ k : Fin n, let x := partitionEdgeFlow {wheelBoundaryPath n k}
      let θ : Fin n → ℝ := fun _ ↦ 0
      WheelRMPFeasible n μ f x (partitionFleetIndicator 1) θ ∧
      (∀ S ∈ S_fam, SatisfiesSCut S (mS S) (LS S) x θ) ∧
      (∀ p ∈ P_fam, SatisfiesPCut (wheelQfn n μ hμ0.le hμ1.le) p x θ) ∧
      firstStageCost (wheelCost n) x + ∑ i : Fin n, θ i = (n : ℝ) + 1 ∧
      firstStageCost (wheelCost n) x + ∑ i : Fin n, θ i < (n : ℝ) + 1 + wheelQStar n μ :=
  wheel_n_dl_cuts_needed hn hμ0 hμ1 hf S_fam mS LS hS_valid P_fam hP_feas (by omega)

end Theorem7DL

/-! ### 4. Remark 5, Lemma 3, and Theorem 8 (Hoogendoorn & Spliet 2023 inequalities) -/

section Remark6Lemma3Theorem8

/-- Route-split inequality of Hoogendoorn & Spliet (2023) eq. (15): the special case of the
partial route-split inequality where `h` is fully structured. -/
@[expose]
def SatisfiesRouteSplit {ι : Type*} (h : PartialRoute ι) (Ph : ℝ)
    (W : (Sym2 (Option ι) → ℝ) → ℝ) (v : ι) (x : Sym2 (Option ι) → ℝ) (θ : ι → ℝ) : Prop :=
  SatisfiesPartialRouteSplit h Ph W v x θ

lemma satisfiesRouteSplit_def {ι : Type*} (h : PartialRoute ι) (Ph : ℝ)
    (W : (Sym2 (Option ι) → ℝ) → ℝ) (v : ι) (x : Sym2 (Option ι) → ℝ) (θ : ι → ℝ) :
    SatisfiesRouteSplit h Ph W v x θ ↔ SatisfiesPartialRouteSplit h Ph W v x θ := by rfl

/-- Partial route inequality of Hoogendoorn & Spliet (2023) eq. (12) when `M = {1}` and
`L(N, 1) = 0`: `∑ i, θ i ≥ P_h * W_h(x)`. -/
@[expose]
def SatisfiesPartialRouteInequality {ι : Type*} [Fintype ι] (Ph : ℝ)
    (W : (Sym2 (Option ι) → ℝ) → ℝ) (x : Sym2 (Option ι) → ℝ) (θ : ι → ℝ) : Prop :=
  Ph * W x ≤ ∑ i : ι, θ i

lemma satisfiesPartialRouteInequality_def {ι : Type*} [Fintype ι] (Ph : ℝ)
    (W : (Sym2 (Option ι) → ℝ) → ℝ) (x : Sym2 (Option ι) → ℝ) (θ : ι → ℝ) :
    SatisfiesPartialRouteInequality Ph W x θ ↔ Ph * W x ≤ ∑ i : ι, θ i := Iff.rfl

/-- Activation function specification for a multi-route-split inequality of Hoogendoorn & Spliet
(2023) eq. (18) associated with customer subset `S` and partial-route collection `H`. -/
@[expose]
def IsMultiRouteSplitActivation {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → ℝ) (f Q : ℝ)
    (S : Finset ι) (H : Finset (PartialRoute ι)) (W : (Sym2 (Option ι) → ℝ) → ℝ) : Prop :=
  (∀ (m : ℕ) (π : Finset (List ι)),
    IsPathPartition μ f Q Finset.univ m π →
    (∃ σ : Finset (List ι), σ ⊆ π ∧ σ.card = H.card ∧
      (∀ p ∈ σ, ∃ h ∈ H, h.adheres p) ∧
      (∀ h ∈ H, ∃ p ∈ σ, h.adheres p) ∧
      σ.biUnion pathNodes = S) →
    W (partitionEdgeFlow π) = 1) ∧
  (∀ (m : ℕ) (π : Finset (List ι)),
    IsPathPartition μ f Q Finset.univ m π →
    ¬ (∃ σ : Finset (List ι), σ ⊆ π ∧ σ.card = H.card ∧
      (∀ p ∈ σ, ∃ h ∈ H, h.adheres p) ∧
      (∀ h ∈ H, ∃ p ∈ σ, h.adheres p) ∧
      σ.biUnion pathNodes = S) →
    W (partitionEdgeFlow π) ≤ 0)

/-- Multi-route-split inequality of Hoogendoorn & Spliet (2023) eq. (18) when `M = {1}` and
`L(N, 1) = 0`: `∑ i ∈ S, θ i ≥ P * W(x)`. -/
@[expose]
def SatisfiesMultiRouteSplit {ι : Type*} (S : Finset ι) (P : ℝ)
    (W : (Sym2 (Option ι) → ℝ) → ℝ) (x : Sym2 (Option ι) → ℝ) (θ : ι → ℝ) : Prop :=
  P * W x ≤ ∑ i ∈ S, θ i

lemma satisfiesMultiRouteSplit_def {ι : Type*} (S : Finset ι) (P : ℝ)
    (W : (Sym2 (Option ι) → ℝ) → ℝ) (x : Sym2 (Option ι) → ℝ) (θ : ι → ℝ) :
    SatisfiesMultiRouteSplit S P W x θ ↔ P * W x ≤ ∑ i ∈ S, θ i := Iff.rfl

/-- **Remark 5, part (i)**: a route-split inequality is the special
case of a partial route-split inequality where `h` is fully structured. -/
theorem rem_subsumption_routeSplit {ι : Type*} {h : PartialRoute ι} (_hs : h.isFullyStructured)
    (Ph : ℝ) (W : (Sym2 (Option ι) → ℝ) → ℝ) (v : ι) (x : Sym2 (Option ι) → ℝ) (θ : ι → ℝ) :
    SatisfiesPartialRouteSplit h Ph W v x θ ↔ SatisfiesRouteSplit h Ph W v x θ := Iff.rfl

/-- **Remark 5, part (ii)**: when `M = {1}`, a partial route
inequality is inactive at every single-route feasible flow if `h.nodes ≠ Finset.univ`, and is
implied by PRS together with `θ ≥ 0` in general. -/
theorem rem_subsumption_partialRoute {ι : Type*} [Fintype ι] {μ : ι → ℝ} {f Q : ℝ}
    {h : PartialRoute ι} {Ph : ℝ} (hPh : 0 ≤ Ph) {W : (Sym2 (Option ι) → ℝ) → ℝ}
    (hW : IsPartialRouteActivation μ f Q h W) :
    (h.nodes ≠ Finset.univ → ∀ (p : List ι),
      IsPathPartition μ f Q Finset.univ 1 {p} → ∀ θ : ι → ℝ, (∀ i, 0 ≤ θ i) →
        W (partitionEdgeFlow {p}) ≤ 0 ∧
        SatisfiesPartialRouteInequality Ph W (partitionEdgeFlow {p}) θ) ∧
    (∀ (v : ι) (x : Sym2 (Option ι) → ℝ) (θ : ι → ℝ),
      (∀ i, 0 ≤ θ i) → SatisfiesPartialRouteSplit h Ph W v x θ →
        SatisfiesPartialRouteInequality Ph W x θ) := by
  refine ⟨fun hne p hπ θ hθ ↦ ?_, fun v x θ hθ hprs ↦ ?_⟩
  · have hno : ¬ ∃ q ∈ ({p} : Finset (List ι)), h.adheres q := by
      rintro ⟨q, hq, hadh⟩; rw [Finset.mem_singleton.mp hq] at hadh
      have hpn : pathNodes p = Finset.univ := by
        ext i; simpa using (hπ.2.2.2 i).mp (Finset.mem_univ i)
      exact hne ((h.pathNodes_eq_of_adheres hadh).1.symm.trans hpn)
    have hW0 := hW.2 1 {p} hπ hno
    exact ⟨hW0, by rw [satisfiesPartialRouteInequality_def]; exact (mul_nonpos_of_nonneg_of_nonpos
      hPh hW0).trans (Finset.sum_nonneg fun i _ ↦ hθ i)⟩
  · rw [satisfiesPartialRouteSplit_def] at hprs; rw [satisfiesPartialRouteInequality_def]
    exact hprs.trans (Finset.single_le_sum (fun i _ ↦ hθ i) (Finset.mem_univ v))

/-- **Remark 5, part (iii)**: when `M = {1}`, a multi-route-split
inequality with `H.Nonempty` is inactive at every single-route feasible flow if `S ≠ Finset.univ`;
for `S = Finset.univ` and `H = {h}`, it reduces to the partial route inequality and is implied by
PRS together with `θ ≥ 0`. -/
theorem rem_subsumption_multiRouteSplit {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : ι → ℝ}
    {f Q : ℝ} {S : Finset ι} {H : Finset (PartialRoute ι)} {P : ℝ} (hP : 0 ≤ P)
    {W : (Sym2 (Option ι) → ℝ) → ℝ} (hW : IsMultiRouteSplitActivation μ f Q S H W) :
    (S ≠ Finset.univ → H.Nonempty → ∀ (p : List ι),
      IsPathPartition μ f Q Finset.univ 1 {p} → ∀ θ : ι → ℝ, (∀ i, 0 ≤ θ i) →
        W (partitionEdgeFlow {p}) ≤ 0 ∧
        SatisfiesMultiRouteSplit S P W (partitionEdgeFlow {p}) θ) ∧
    (∀ (h : PartialRoute ι), S = Finset.univ → H = {h} →
      (∀ (p : List ι), IsPathPartition μ f Q Finset.univ 1 {p} →
        (h.adheres p → W (partitionEdgeFlow {p}) = 1) ∧
        (¬ h.adheres p → W (partitionEdgeFlow {p}) ≤ 0)) ∧
      (∀ (v : ι) (x : Sym2 (Option ι) → ℝ) (θ : ι → ℝ),
        (∀ i, 0 ≤ θ i) → SatisfiesPartialRouteSplit h P W v x θ →
          SatisfiesMultiRouteSplit S P W x θ)) := by
  refine ⟨fun hSne hHne p hπ θ hθ ↦ ?_, fun h hS hH ↦ ?_⟩
  · have hno : ¬ ∃ σ : Finset (List ι), σ ⊆ {p} ∧ σ.card = H.card ∧
        (∀ q ∈ σ, ∃ h ∈ H, h.adheres q) ∧ (∀ h ∈ H, ∃ q ∈ σ, h.adheres q) ∧
        σ.biUnion pathNodes = S := by
      rintro ⟨σ, hsub, hcard, _, _, hbi⟩
      obtain ⟨q, hq⟩ := Finset.card_pos.mp (hcard ▸ Finset.card_pos.mpr hHne)
      have hσ : σ = {p} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨(Finset.mem_singleton.mp (hsub hq)) ▸ hq, fun r hr ↦ Finset.mem_singleton.mp (hsub hr)⟩
      have hpn : pathNodes p = Finset.univ := by
        ext i; simpa using (hπ.2.2.2 i).mp (Finset.mem_univ i)
      rw [hσ, Finset.singleton_biUnion, hpn] at hbi
      exact hSne hbi.symm
    have hW0 := hW.2 1 {p} hπ hno
    exact ⟨hW0, by rw [satisfiesMultiRouteSplit_def]; exact (mul_nonpos_of_nonneg_of_nonpos
      hP hW0).trans (Finset.sum_nonneg fun i _ ↦ hθ i)⟩
  · subst hS hH
    refine ⟨fun p hπ ↦ ⟨fun hadh ↦ hW.1 1 {p} hπ ?_, fun hnot ↦ hW.2 1 {p} hπ ?_⟩,
      fun v x θ hθ hprs ↦ ?_⟩
    · refine ⟨{p}, Finset.Subset.rfl, by simp,
        fun q hq ↦ ⟨h, Finset.mem_singleton_self _, (Finset.mem_singleton.mp hq) ▸ hadh⟩,
        fun h' hh' ↦ ⟨p, Finset.mem_singleton_self _, (Finset.mem_singleton.mp hh') ▸ hadh⟩, ?_⟩
      rw [Finset.singleton_biUnion]
      ext i; simpa using (hπ.2.2.2 i).mp (Finset.mem_univ i)
    · rintro ⟨σ, hsub, _, _, hmem, _⟩
      obtain ⟨q, hq, hq_adh⟩ := hmem h (Finset.mem_singleton_self h)
      exact hnot ((Finset.mem_singleton.mp (hsub hq)) ▸ hq_adh)
    · rw [satisfiesMultiRouteSplit_def]; rw [satisfiesPartialRouteSplit_def] at hprs
      exact hprs.trans (Finset.single_le_sum (fun i _ ↦ hθ i) (Finset.mem_univ v))

/-- Canonical fully structured partial route `h^{(k)}` corresponding to the boundary path
`wheelBoundaryPath n k`. -/
@[expose]
def wheelBoundaryPartialRoute (n : ℕ) (hn : 1 ≤ n) (k : Fin n) : PartialRoute (Fin n) where
  comps := (wheelBoundaryPath n k).map fun i ↦ ({i} : Finset (Fin n))
  comps_ne_nil := mt List.map_eq_nil_iff.mp (wheelBoundaryPath_ne_nil hn k)
  nonempty_of_mem U hU := by
    rcases List.mem_map.mp hU with ⟨i, _, rfl⟩; exact ⟨i, Finset.mem_singleton_self i⟩
  pairwise_disjoint := by
    rw [List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp (wheelBoundaryPath_nodup n k)).imp
      fun {_ _} hne ↦ Finset.disjoint_singleton.mpr hne
  consec_unstructured j hj _ := by simp only [List.length_map] at hj; simp

lemma wheelBoundaryPartialRoute_isFullyStructured (n : ℕ) (hn : 1 ≤ n) (k : Fin n) :
    (wheelBoundaryPartialRoute n hn k).isFullyStructured := by
  intro U hU; rcases List.mem_map.mp hU with ⟨i, _, rfl⟩; exact Finset.card_singleton i

lemma wheelBoundaryPartialRoute_nodes (n : ℕ) (hn : 1 ≤ n) (k : Fin n) :
    (wheelBoundaryPartialRoute n hn k).nodes = Finset.univ := by
  ext i; rw [PartialRoute.mem_nodes_iff]
  simp only [Finset.mem_univ, iff_true, wheelBoundaryPartialRoute, List.mem_map]
  have hi : i ∈ wheelBoundaryPath n k := by rw [← mem_pathNodes_iff, wheelBoundaryPath_nodes]; simp
  exact ⟨{i}, ⟨i, hi, rfl⟩, Finset.mem_singleton_self i⟩

theorem wheelBoundaryPartialRoute_adheres_iff {n : ℕ} (hn : 1 ≤ n) (k : Fin n)
    (p : List (Fin n)) :
    (wheelBoundaryPartialRoute n hn k).adheres p ↔
      p = wheelBoundaryPath n k ∨ p = (wheelBoundaryPath n k).reverse := by
  have hfwd : ∀ q : List (Fin n),
      (wheelBoundaryPartialRoute n hn k).adheresOriented q ↔ q = wheelBoundaryPath n k := fun q ↦ by
    constructor
    · rintro ⟨segs, rfl, hlen, hseg⟩
      have hmap : segs = (wheelBoundaryPath n k).map fun i ↦ [i] := by
        refine List.ext_getElem (by simpa [wheelBoundaryPartialRoute] using hlen) fun j hj1 _ ↦ ?_
        have hj3 : j < (wheelBoundaryPartialRoute n hn k).comps.length := hlen ▸ hj1
        have hsn := hseg j hj1 hj3
        simp only [wheelBoundaryPartialRoute, List.getElem_map] at hsn ⊢
        have hlen1 : segs[j].length = 1 := by
          rw [← pathNodes_card_eq_length hsn.2, hsn.1, Finset.card_singleton]
        rcases List.length_eq_one_iff.mp hlen1 with ⟨x, hx⟩
        have hx_mem : x ∈ pathNodes segs[j] := by rw [hx]; simp
        rw [hsn.1, Finset.mem_singleton] at hx_mem; rw [hx, hx_mem]
      rw [hmap]; clear hmap hseg hlen
      induction wheelBoundaryPath n k with | nil => rfl | cons a rest ih => simp [ih]
    · rintro rfl
      refine ⟨(wheelBoundaryPath n k).map fun i ↦ [i], ?_, by simp [wheelBoundaryPartialRoute],
        fun j _ hjr ↦ ?_⟩
      · induction wheelBoundaryPath n k with | nil => rfl | cons a rest ih => simp [ih]
      · simp [wheelBoundaryPartialRoute]
  rw [PartialRoute.adheres_def, hfwd p, hfwd p.reverse]
  exact or_congr_right List.reverse_eq_iff

private lemma getElem_infix_flatten {α : Type*} (L : List (List α)) {j : ℕ} (hj : j < L.length) :
    L[j] <:+: L.flatten := by
  induction L generalizing j with
  | nil => simp at hj
  | cons x xs ih => cases j with
    | zero => exact ⟨[], xs.flatten, by simp⟩
    | succ j' =>
      obtain ⟨l, r, hr⟩ := ih (j := j') (by simp at hj; omega)
      exact ⟨x ++ l, r, by simp [List.append_assoc, hr]⟩

private lemma getElem_append_succ_infix_flatten {α : Type*} (L : List (List α)) {j : ℕ}
    (hj : j + 1 < L.length) : L[j] ++ L[j + 1] <:+: L.flatten := by
  induction L generalizing j with
  | nil => simp at hj
  | cons x xs ih => cases j with
    | zero => cases xs with
      | nil => simp at hj
      | cons y rest => exact ⟨[], rest.flatten, by simp [List.append_assoc]⟩
    | succ j' =>
      obtain ⟨l, r, hr⟩ := ih (j := j') (by simp at hj; omega)
      exact ⟨x ++ l, r, by simp [List.append_assoc, hr]⟩

private lemma exists_adheresOriented_of_segments {ι : Type*} (h : PartialRoute ι)
    (seg : Fin h.comps.length → List ι)
    (hseg : ∀ j : Fin h.comps.length, pathNodes (seg j) = h.comps[j.1] ∧ (seg j).Nodup) :
    let p := (List.ofFn seg).flatten
    h.adheres p ∧ (∀ j : Fin h.comps.length, seg j <:+: p) ∧
      (∀ (j : ℕ) (hj : j + 1 < h.comps.length), seg ⟨j, by omega⟩ ++ seg ⟨j + 1, hj⟩ <:+: p) := by
  let L := List.ofFn seg
  have hlen : L.length = h.comps.length := List.length_ofFn
  refine ⟨Or.inl ⟨L, rfl, hlen, fun j _ hjr ↦ by simpa [L] using hseg ⟨j, hjr⟩⟩,
    fun j ↦ by have h1 := getElem_infix_flatten L (by rw [hlen]; exact j.2); simpa [L] using h1,
    fun j hj ↦ by have h2 :=
      getElem_append_succ_infix_flatten L (by rw [hlen]; exact hj); simpa [L] using h2⟩

private lemma exists_nonboundary_pair_of_three_le {n : ℕ} (hn : 4 ≤ n) {U : Finset (Fin n)}
    (hU : 3 ≤ U.card) :
    ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧ s(some u, some v) ∉ wheelBoundaryEdges n := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
  by_cases hex : ∃ y ∈ U, y ≠ x ∧ s(some x, some y) ∉ wheelBoundaryEdges n
  · rcases hex with ⟨y, hy, hyx, he⟩; exact ⟨x, hx, y, hy, hyx.symm, he⟩
  · push Not at hex
    have hsub : U.erase x ⊆ {x + 1, x - 1} := fun y hy ↦ by
      rcases Finset.mem_erase.mp hy with ⟨hyx, hyU⟩
      have hb := hex y hyU hyx
      rw [mem_wheelBoundaryEdges_some_iff] at hb
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hb with rfl | hxy
      · exact Or.inl rfl
      · exact Or.inr (eq_sub_of_add_eq hxy.symm)
    have hcard_er : (U.erase x).card = 2 := by
      have h1 := Finset.card_erase_of_mem hx
      have h2 := Finset.card_le_card hsub
      have h3 : ({x + 1, x - 1} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      omega
    have hcard_pair : ({x + 1, x - 1} : Finset (Fin n)).card = 2 := by
      have := Finset.card_le_card hsub; have : ({x + 1, x - 1} : Finset (Fin n)).card ≤ 2 :=
        Finset.card_le_two; omega
    have heq : U.erase x = {x + 1, x - 1} := Finset.eq_of_subset_of_card_le hsub (by omega)
    have huv : x + 1 ≠ x - 1 := fun heq' ↦ by
      rw [heq', Finset.pair_eq_singleton, Finset.card_singleton] at hcard_pair; omega
    refine ⟨x + 1, Finset.mem_of_mem_erase (heq ▸ Finset.mem_insert_self _ _),
      x - 1, Finset.mem_of_mem_erase (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
      huv, ?_⟩
    rw [mem_wheelBoundaryEdges_some_iff]
    rintro (h | h)
    · have h3 : (1 : Fin n) + 1 + 1 = 0 := by
        calc (1 : Fin n) + 1 + 1 = (x + 1 + 1) - (x - 1) := by abel
          _ = 0 := sub_eq_zero.mpr h.symm
      have hv3 := congrArg Fin.val h3
      rw [Fin.val_add, Fin.val_add, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n),
        Nat.mod_eq_of_lt (by omega : 1 + 1 < n), Nat.mod_eq_of_lt (by omega : 1 + 1 + 1 < n),
        Fin.val_zero] at hv3
      omega
    · have h1 : (1 : Fin n) = 0 := add_left_cancel (show x + 1 = x + 0 by rw [h]; abel)
      have hv1 := congrArg Fin.val h1
      rw [Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n), Fin.val_zero] at hv1
      omega

private lemma exists_nonboundary_endpoint_of_boundary_pair {n : ℕ} (hn : 4 ≤ n)
    {i₁ i₂ j : Fin n} (_hi12 : i₁ ≠ i₂) (hj1 : j ≠ i₁) (hj2 : j ≠ i₂)
    (hb12 : s(some i₁, some i₂) ∈ wheelBoundaryEdges n) :
    ∃ a ∈ ({i₁, i₂} : Finset (Fin n)), s(some a, some j) ∉ wheelBoundaryEdges n := by
  have : NeZero n := ⟨by omega⟩
  by_contra hno; push Not at hno
  have hb1 := mem_wheelBoundaryEdges_some_iff.mp (hno i₁ (Finset.mem_insert_self _ _))
  have hb2 := mem_wheelBoundaryEdges_some_iff.mp
    (hno i₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  rw [mem_wheelBoundaryEdges_some_iff] at hb12
  have hno_tri : ∀ x y : Fin n, y = x + 1 → j ≠ x → j ≠ y →
      (j = x + 1 ∨ x = j + 1) → (j = y + 1 ∨ y = j + 1) → False := by
    intro x y hyx hjx hjy h1 h2
    rcases h1 with rfl | hxj
    · exact hjy hyx.symm
    · rcases h2 with h2_eq | hyj
      · have h3 : (1 : Fin n) + 1 + 1 = 0 := add_left_cancel (calc
          j + ((1 : Fin n) + 1 + 1) = (j + 1) + 1 + 1 := by abel
          _ = x + 1 + 1 := by rw [hxj]
          _ = y + 1 := by rw [hyx]
          _ = j := h2_eq.symm
          _ = j + 0 := (add_zero j).symm)
        have hv := congrArg Fin.val h3
        rw [Fin.val_add, Fin.val_add, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n),
          Nat.mod_eq_of_lt (by omega : 1 + 1 < n), Nat.mod_eq_of_lt (by omega : 1 + 1 + 1 < n),
          Fin.val_zero] at hv; omega
      · exact hjx (add_right_cancel (hyx ▸ hyj)).symm
  rcases hb12 with h12 | h21
  · exact hno_tri i₁ i₂ h12 hj1 hj2 hb1 hb2
  · exact hno_tri i₂ i₁ h21 hj2 hj1 hb2 hb1

private lemma fullyStructured_adheres_unique {ι : Type*} {h : PartialRoute ι}
    (hs : h.isFullyStructured) {p : List ι} (hp : h.adheres p) :
    ∀ q : List ι, h.adheres q ↔ q = p ∨ q = p.reverse := by
  have hfwd_uniq : ∀ p₁ p₂ : List ι, h.adheresOriented p₁ → h.adheresOriented p₂ → p₁ = p₂ := by
    intro p₁ p₂ ⟨s₁, hf₁, hl₁, hs₁⟩ ⟨s₂, hf₂, hl₂, hs₂⟩
    have hs_eq : s₁ = s₂ := List.ext_getElem (hl₁.trans hl₂.symm) fun j hj₁ hj₂ ↦ by
      have hj : j < h.comps.length := hl₁ ▸ hj₁
      have h1 := hs₁ j hj₁ hj; have h2 := hs₂ j hj₂ hj
      have hc1 : h.comps[j].card = 1 := hs h.comps[j] (List.getElem_mem hj)
      rcases List.length_eq_one_iff.mp (by rw [← pathNodes_card_eq_length h1.2, h1.1, hc1])
        with ⟨x₁, hx₁⟩
      rcases List.length_eq_one_iff.mp (by rw [← pathNodes_card_eq_length h2.2, h2.1, hc1])
        with ⟨x₂, hx₂⟩
      rcases Finset.card_eq_one.mp hc1 with ⟨w, hw⟩
      have hx1_mem : x₁ ∈ ({w} : Finset ι) :=
        hw ▸ h1.1 ▸ (mem_pathNodes_iff.mpr (by rw [hx₁]; simp))
      have hx2_mem : x₂ ∈ ({w} : Finset ι) :=
        hw ▸ h2.1 ▸ (mem_pathNodes_iff.mpr (by rw [hx₂]; simp))
      rw [Finset.mem_singleton] at hx1_mem hx2_mem; rw [hx₁, hx₂, hx1_mem, hx2_mem]
    rw [← hf₁, ← hf₂, hs_eq]
  intro q
  refine ⟨fun hq ↦ ?_, fun hq ↦ hq.elim (fun hqp ↦ hqp ▸ hp)
    (fun hqp ↦ hqp ▸ (h.adheres_reverse p).mpr hp)⟩
  rcases hp with hp_f | hp_r <;> rcases hq with hq_f | hq_r
  · exact Or.inl (hfwd_uniq q p hq_f hp_f)
  · exact Or.inr (List.reverse_eq_iff.mp (hfwd_uniq q.reverse p hq_r hp_f))
  · exact Or.inr (hfwd_uniq q p.reverse hq_f hp_r)
  · exact Or.inl (List.reverse_injective (hfwd_uniq q.reverse p.reverse hq_r hp_r))

private lemma mem_pathEdges_cons_cons_self' {ι : Type*} (a b : ι) (rest : List ι) :
    s(some a, some b) ∈ pathEdges (a :: b :: rest) := by
  classical
  rw [pathEdges_cons_cons]
  exact Finset.mem_insert_self _ _

private lemma exists_adheres_with_adj_pair {n : ℕ} (h : PartialRoute (Fin n)) {a : ℕ}
    (ha1 : a + 1 < h.comps.length) {x y : Fin n}
    (hx : x ∈ h.comps[a]'(by omega)) (hy : y ∈ h.comps[a + 1]) :
    ∃ p : List (Fin n), h.adheres p ∧ s(some x, some y) ∈ pathEdges p := by
  classical
  let seg : Fin h.comps.length → List (Fin n) := fun idx ↦
    if idx.1 = a then (h.comps[a].erase x).toList ++ [x]
    else if idx.1 = a + 1 then y :: (h.comps[a + 1].erase y).toList
    else h.comps[idx.1].toList
  have hseg : ∀ idx : Fin h.comps.length,
      pathNodes (seg idx) = h.comps[idx.1] ∧ (seg idx).Nodup := fun idx ↦ by
    by_cases h1 : idx.1 = a
    · simp only [seg, h1, ↓reduceIte]
      refine ⟨?_, List.nodup_append.mpr ⟨Finset.nodup_toList _, List.nodup_singleton _,
        fun z hz w hw heq ↦ by simp only [List.mem_singleton] at hw; subst hw heq; simp at hz⟩⟩
      ext z; simp only [pathNodes_append, pathNodes_singleton, Finset.mem_union,
        mem_pathNodes_iff, Finset.mem_toList, Finset.mem_erase, Finset.mem_singleton]
      refine ⟨by rintro (⟨_, hz⟩ | rfl) <;> assumption, fun hz ↦ ?_⟩
      by_cases hzx : z = x
      · exact Or.inr hzx
      · exact Or.inl ⟨hzx, hz⟩
    · by_cases h2 : idx.1 = a + 1
      · have h2' : idx = ⟨a + 1, ha1⟩ := Fin.ext h2
        subst h2'
        have hne : a + 1 ≠ a := by omega
        simp only [seg, hne, ↓reduceIte]
        refine ⟨?_, List.nodup_cons.mpr ⟨by simp, Finset.nodup_toList _⟩⟩
        ext z; simp only [pathNodes_cons, mem_pathNodes_iff, Finset.mem_insert,
          Finset.mem_toList, Finset.mem_erase]
        refine ⟨by rintro (rfl | ⟨_, hz⟩) <;> assumption, fun hz ↦ ?_⟩
        by_cases hzy : z = y
        · exact Or.inl hzy
        · exact Or.inr ⟨hzy, hz⟩
      · simp only [seg, h1, h2, ↓reduceIte]
        exact ⟨by ext z; simp [mem_pathNodes_iff], Finset.nodup_toList _⟩
  have hadh := exists_adheresOriented_of_segments h seg hseg
  let p := (List.ofFn seg).flatten
  have hseg_a : seg ⟨a, by omega⟩ = (h.comps[a].erase x).toList ++ [x] := by simp [seg]
  have hseg_a1 : seg ⟨a + 1, ha1⟩ = y :: (h.comps[a + 1].erase y).toList := by simp [seg]
  have hinf_xy : [x, y] <:+: p := List.IsInfix.trans
    ⟨(h.comps[a].erase x).toList, (h.comps[a + 1].erase y).toList,
      by rw [hseg_a, hseg_a1]; simp [List.append_assoc]⟩ (hadh.2.2 a ha1)
  exact ⟨p, hadh.1, pathEdges_subset_of_infix hinf_xy (mem_pathEdges_cons_cons_self' x y [])⟩

private lemma wheel_exists_nonboundary_adheres_of_not_boundary_full {n : ℕ} (hn : 4 ≤ n)
    {h : PartialRoute (Fin n)} (hnodes : h.nodes = Finset.univ)
    (hnot : ¬ ∃ k : Fin n, ∀ p : List (Fin n),
      h.adheres p ↔ p = wheelBoundaryPath n k ∨ p = (wheelBoundaryPath n k).reverse) :
    ∃ p : List (Fin n), h.adheres p ∧ ¬ wheelIsBoundary n p := by
  classical
  by_cases hfull : h.isFullyStructured
  · let seg : Fin h.comps.length → List (Fin n) := fun j ↦ h.comps[j.1].toList
    have hseg : ∀ j : Fin h.comps.length, pathNodes (seg j) = h.comps[j.1] ∧ (seg j).Nodup :=
      fun j ↦ ⟨by ext x; simp [seg, mem_pathNodes_iff], Finset.nodup_toList _⟩
    let p := (List.ofFn seg).flatten
    have hadh := (exists_adheresOriented_of_segments h seg hseg).1
    refine ⟨p, hadh, fun hb ↦ ?_⟩
    rcases (wheel_isBoundary_iff hn).mp hb with ⟨k, hpk | hpk⟩
    · refine hnot ⟨k, fun q ↦ ?_⟩
      dsimp only [p] at hpk; rw [fullyStructured_adheres_unique hfull hadh q, hpk]
    · refine hnot ⟨k, fun q ↦ ?_⟩
      dsimp only [p] at hpk
      rw [fullyStructured_adheres_unique hfull hadh q, hpk, List.reverse_reverse, or_comm]
  · simp only [PartialRoute.isFullyStructured_def, not_forall] at hfull
    rcases hfull with ⟨U, hU_mem, hU_card⟩
    rcases List.mem_iff_getElem.mp hU_mem with ⟨a, ha, rfl⟩
    have ha_ge2 : 2 ≤ h.comps[a].card := by have := h.card_pos_getElem ha; omega
    by_cases hex_nb : ∃ u ∈ h.comps[a], ∃ v ∈ h.comps[a],
        u ≠ v ∧ s(some u, some v) ∉ wheelBoundaryEdges n
    · rcases hex_nb with ⟨u, hu, v, hv, huv, he_not⟩
      let rest : List (Fin n) := ((h.comps[a].erase u).erase v).toList
      let seg : Fin h.comps.length → List (Fin n) := fun j ↦
        if j.1 = a then u :: v :: rest else h.comps[j.1].toList
      have hseg : ∀ j : Fin h.comps.length, pathNodes (seg j) = h.comps[j.1] ∧ (seg j).Nodup := by
        intro j; by_cases hj : j.1 = a
        · simp only [seg, hj, ↓reduceIte]
          refine ⟨?_, List.nodup_cons.mpr ⟨by simp [rest, huv],
            List.nodup_cons.mpr ⟨by simp [rest], Finset.nodup_toList _⟩⟩⟩
          ext x; simp only [pathNodes_cons, mem_pathNodes_iff, Finset.mem_insert,
            Finset.mem_toList, Finset.mem_erase, rest]
          refine ⟨by rintro (rfl | rfl | ⟨_, _, hx⟩) <;> assumption, fun hx ↦ ?_⟩
          by_cases hxu : x = u
          · exact Or.inl hxu
          · by_cases hxv : x = v
            · exact Or.inr (Or.inl hxv)
            · exact Or.inr (Or.inr ⟨hxv, hxu, hx⟩)
        · simp only [seg, hj, ↓reduceIte]
          exact ⟨by ext x; simp [mem_pathNodes_iff], Finset.nodup_toList _⟩
      have hadh := exists_adheresOriented_of_segments h seg hseg
      let p := (List.ofFn seg).flatten
      refine ⟨p, hadh.1, fun hb ↦ he_not (hb.2.2 ?_)⟩
      have hseg_a : seg ⟨a, ha⟩ = u :: v :: rest := by simp [seg]
      exact pathEdges_subset_of_infix
        (List.IsInfix.trans ⟨[], rest, by simp⟩ (hseg_a ▸ hadh.2.1 ⟨a, ha⟩))
        (mem_pathEdges_cons_cons_self' u v [])
    · have ha_lt3 : h.comps[a].card < 3 := by
        by_contra hge3; push Not at hge3; exact hex_nb (exists_nonboundary_pair_of_three_le hn hge3)
      have ha_eq2 : h.comps[a].card = 2 := by omega
      rcases Finset.card_eq_two.mp ha_eq2 with ⟨i₁, i₂, hi12, hUa⟩
      have hb12 : s(some i₁, some i₂) ∈ wheelBoundaryEdges n := by
        by_contra hnot_e
        exact hex_nb ⟨i₁, hUa ▸ Finset.mem_insert_self _ _,
          i₂, hUa ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hi12, hnot_e⟩
      have hlen_ge2 : 2 ≤ h.comps.length := by
        by_contra hlt2
        have hlen1 : h.comps.length = 1 := by have := h.comps_length_pos; omega
        have ha0 : a = 0 := by omega
        subst ha0
        have hnodes_eq : h.nodes = h.comps[0] := by
          ext x; rw [PartialRoute.mem_nodes_iff]
          refine ⟨fun ⟨W, hW, hxW⟩ ↦ ?_, fun hx ↦ ⟨h.comps[0], List.getElem_mem ha, hx⟩⟩
          rcases List.mem_iff_getElem.mp hW with ⟨j, hj, rfl⟩
          have hj0 : j = 0 := by omega
          subst hj0
          exact hxW
        have hc := congrArg Finset.card (hnodes_eq.symm.trans hnodes)
        rw [Finset.card_fin, ha_eq2] at hc; omega
      by_cases ha1 : a + 1 < h.comps.length
      · obtain ⟨j, hj_mem⟩ := h.nonempty_of_mem _ (List.getElem_mem ha1)
        have hj1 : j ≠ i₁ := fun hjeq ↦ Finset.disjoint_left.mp
          (h.disjoint_getElem ha1 ha (by omega)) hj_mem (hjeq ▸ hUa ▸ Finset.mem_insert_self _ _)
        have hj2 : j ≠ i₂ := fun hjeq ↦ Finset.disjoint_left.mp
          (h.disjoint_getElem ha1 ha (by omega)) hj_mem
          (hjeq ▸ hUa ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        obtain ⟨b, hb_mem, hbj⟩ :=
          exists_nonboundary_endpoint_of_boundary_pair hn hi12 hj1 hj2 hb12
        obtain ⟨p, hp_adh, hp_e⟩ := exists_adheres_with_adj_pair h ha1 (hUa ▸ hb_mem) hj_mem
        exact ⟨p, hp_adh, fun hb ↦ hbj (hb.2.2 hp_e)⟩
      · have ha_pos : 0 < a := by omega
        let a' := a - 1
        have ha'_lt : a' < h.comps.length := by omega
        have ha'_succ : a' + 1 < h.comps.length := by omega
        obtain ⟨j, hj_mem⟩ := h.nonempty_of_mem _ (List.getElem_mem ha'_lt)
        have hj1 : j ≠ i₁ := fun hjeq ↦ Finset.disjoint_left.mp
          (h.disjoint_getElem ha'_lt ha (by omega)) hj_mem
          (hjeq ▸ hUa ▸ Finset.mem_insert_self _ _)
        have hj2 : j ≠ i₂ := fun hjeq ↦ Finset.disjoint_left.mp
          (h.disjoint_getElem ha'_lt ha (by omega)) hj_mem
          (hjeq ▸ hUa ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        obtain ⟨b, hb_mem, hbj⟩ :=
          exists_nonboundary_endpoint_of_boundary_pair hn hi12 hj1 hj2 hb12
        have hcomp_eq : h.comps[a' + 1] = h.comps[a] := by congr 1; omega
        have hb_comp : b ∈ h.comps[a' + 1] := by rw [hcomp_eq, hUa]; exact hb_mem
        obtain ⟨p, hp_adh, hp_e⟩ := exists_adheres_with_adj_pair h ha'_succ hj_mem hb_comp
        exact ⟨p, hp_adh, fun hb ↦ hbj (hb.2.2 (Sym2.eq_swap ▸ hp_e))⟩

/-- **Lemma 3**: on wheel-graph instances, the only
partial routes producing nontrivial PRS inequalities (Eq. (5.2)) are those corresponding to
the `n` boundary routes `h^{(k)}`. -/
theorem wheel_prs_characterization {n : ℕ} (hn : 4 ≤ n) {μ f : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hf : (n : ℝ) * μ ≤ f * ((n : ℝ) - 1)) (h : PartialRoute (Fin n)) :
    (h.nodes ≠ Finset.univ →
      ∀ {W : (Sym2 (Option (Fin n)) → ℝ) → ℝ},
        IsPartialRouteActivation (fun _ ↦ μ) f ((n : ℝ) - 1) h W →
        ∀ p : List (Fin n), IsPathPartition (fun _ ↦ μ) f ((n : ℝ) - 1) Finset.univ 1 {p} →
          W (partitionEdgeFlow {p}) ≤ 0) ∧
    (h.nodes = Finset.univ →
      (¬ ∃ k : Fin n, ∀ p : List (Fin n),
        h.adheres p ↔ p = wheelBoundaryPath n k ∨ p = (wheelBoundaryPath n k).reverse) →
      ∃ p : List (Fin n), h.adheres p ∧ IsFeasiblePath (fun _ ↦ μ) f ((n : ℝ) - 1) p ∧
        ¬ wheelIsBoundary n p ∧ wheelQfn n μ hμ0.le hμ1.le p = 0 ∧
        (∀ Ph : ℝ, (∀ q, h.adheres q → IsFeasiblePath (fun _ ↦ μ) f ((n : ℝ) - 1) q →
          Ph ≤ wheelQfn n μ hμ0.le hμ1.le q) → Ph ≤ 0)) ∧
    (∀ k : Fin n,
      (∀ p : List (Fin n),
        (wheelBoundaryPartialRoute n (by omega) k).adheres p ↔
          p = wheelBoundaryPath n k ∨ p = (wheelBoundaryPath n k).reverse) ∧
      (∀ p : List (Fin n), (wheelBoundaryPartialRoute n (by omega) k).adheres p →
        IsFeasiblePath (fun _ ↦ μ) f ((n : ℝ) - 1) p ∧
        wheelQfn n μ hμ0.le hμ1.le p = wheelQStar n μ) ∧
      (∀ {W : (Sym2 (Option (Fin n)) → ℝ) → ℝ},
        IsPartialRouteActivation (fun _ ↦ μ) f ((n : ℝ) - 1)
          (wheelBoundaryPartialRoute n (by omega) k) W →
        W (partitionEdgeFlow {wheelBoundaryPath n k}) = 1 ∧
        ∀ {p : List (Fin n)}, IsPathPartition (fun _ ↦ μ) f ((n : ℝ) - 1) Finset.univ 1 {p} →
          partitionEdgeFlow {p} ≠ partitionEdgeFlow {wheelBoundaryPath n k} →
          W (partitionEdgeFlow {p}) ≤ 0)) := by
  refine ⟨fun hne W hW p hπ ↦ ?_, fun hnodes hnot ↦ ?_, fun k ↦ ?_⟩
  · have hno : ¬ ∃ q ∈ ({p} : Finset (List (Fin n))), h.adheres q := by
      rintro ⟨q, hq, hadh⟩; rw [Finset.mem_singleton.mp hq] at hadh
      have hpn : pathNodes p = Finset.univ := by
        ext i; simpa using (hπ.2.2.2 i).mp (Finset.mem_univ i)
      exact hne ((h.pathNodes_eq_of_adheres hadh).1.symm.trans hpn)
    exact hW.2 1 {p} hπ hno
  · obtain ⟨p, hadh, hnb⟩ := wheel_exists_nonboundary_adheres_of_not_boundary_full hn hnodes hnot
    obtain ⟨hp_nodes, hp_nd, hp_ne⟩ := h.pathNodes_eq_of_adheres hadh
    have hp_feas : IsFeasiblePath (fun _ ↦ μ) f ((n : ℝ) - 1) p :=
      ⟨hp_ne, hp_nd, by rw [hp_nodes, hnodes]; simpa using hf⟩
    have hq0 := wheel_wheelQfn_eq_zero_of_not_isBoundary hn hμ0.le hμ1.le hp_nd hnb
    exact ⟨p, hadh, hp_feas, hnb, hq0, fun Ph hPh ↦ by simpa [hq0] using hPh p hadh hp_feas⟩
  · have hfeas_k : IsFeasiblePath (fun _ ↦ μ) f ((n : ℝ) - 1) (wheelBoundaryPath n k) :=
      ⟨wheelBoundaryPath_ne_nil (by omega) k, wheelBoundaryPath_nodup n k,
        by rw [wheelBoundaryPath_nodes]; simpa using hf⟩
    refine ⟨wheelBoundaryPartialRoute_adheres_iff (by omega) k, fun p hp ↦ ?_, fun {W} hW ↦ ?_⟩
    · rcases (wheelBoundaryPartialRoute_adheres_iff (by omega) k p).mp hp with rfl | rfl
      · exact ⟨hfeas_k, wheel_orRecourse_boundary hn hμ0 hμ1 (wheelBoundaryPath_isBoundary hn k)⟩
      · refine ⟨isFeasiblePath_reverse hfeas_k, ?_⟩
        rw [wheelQfn_reverse, wheelQfn_def]
        exact wheel_orRecourse_boundary hn hμ0 hμ1 (wheelBoundaryPath_isBoundary hn k)
    · have hpart_k := wheel_isPathPartition_singleton hfeas_k (wheelBoundaryPath_nodes n k)
      refine ⟨hW.1 1 {wheelBoundaryPath n k} hpart_k ⟨wheelBoundaryPath n k,
          Finset.mem_singleton_self _,
          (wheelBoundaryPartialRoute_adheres_iff (by omega) k _).mpr (Or.inl rfl)⟩,
        fun {p} hπ hne ↦ hW.2 1 {p} hπ ?_⟩
      rintro ⟨q, hq, hadh⟩; rw [Finset.mem_singleton.mp hq] at hadh
      rcases (wheelBoundaryPartialRoute_adheres_iff (by omega) k p).mp hadh with rfl | rfl
      · exact hne rfl
      · exact hne (funext fun e ↦ by simp only [partitionEdgeFlow_def, Finset.sum_singleton,
          routeEdgeFlow_reverse])

/-- The four families of valid inequalities from Hoogendoorn & Spliet (2023) on `Fin n`
for `M = {1}` and `L(N, 1) = 0`. -/
inductive WheelHSCut (n : ℕ) where
  | prs (h : PartialRoute (Fin n)) (Ph : ℝ) (W : (Sym2 (Option (Fin n)) → ℝ) → ℝ) (v : Fin n)
  | routeSplit (h : PartialRoute (Fin n)) (Ph : ℝ)
      (W : (Sym2 (Option (Fin n)) → ℝ) → ℝ) (v : Fin n)
  | partialRoute (h : PartialRoute (Fin n)) (Ph : ℝ)
      (W : (Sym2 (Option (Fin n)) → ℝ) → ℝ)
  | multiRouteSplit (S : Finset (Fin n)) (H : Finset (PartialRoute (Fin n))) (P : ℝ)
      (W : (Sym2 (Option (Fin n)) → ℝ) → ℝ)

/-- Validity predicate for a `WheelHSCut` on wheel-graph instances. -/
@[expose]
def IsValidWheelHSCut (n : ℕ) (μ f : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    WheelHSCut n → Prop
  | .prs h Ph W _ =>
      0 ≤ Ph ∧ IsPartialRouteActivation (fun _ ↦ μ) f ((n : ℝ) - 1) h W ∧
      ∀ p : List (Fin n), h.adheres p → IsFeasiblePath (fun _ ↦ μ) f ((n : ℝ) - 1) p →
        Ph ≤ wheelQfn n μ hμ0 hμ1 p
  | .routeSplit h Ph W _ =>
      h.isFullyStructured ∧ 0 ≤ Ph ∧
      IsPartialRouteActivation (fun _ ↦ μ) f ((n : ℝ) - 1) h W ∧
      ∀ p : List (Fin n), h.adheres p → IsFeasiblePath (fun _ ↦ μ) f ((n : ℝ) - 1) p →
        Ph ≤ wheelQfn n μ hμ0 hμ1 p
  | .partialRoute h Ph W =>
      0 ≤ Ph ∧ IsPartialRouteActivation (fun _ ↦ μ) f ((n : ℝ) - 1) h W ∧
      ∀ p : List (Fin n), h.adheres p → IsFeasiblePath (fun _ ↦ μ) f ((n : ℝ) - 1) p →
        Ph ≤ wheelQfn n μ hμ0 hμ1 p
  | .multiRouteSplit S H P W =>
      0 ≤ P ∧ IsMultiRouteSplitActivation (fun _ ↦ μ) f ((n : ℝ) - 1) S H W ∧
      ∀ σ : Finset (List (Fin n)),
        (∀ p ∈ σ, IsFeasiblePath (fun _ ↦ μ) f ((n : ℝ) - 1) p) →
        σ.card = H.card →
        (∀ p ∈ σ, ∃ h ∈ H, h.adheres p) →
        (∀ h ∈ H, ∃ p ∈ σ, h.adheres p) →
        σ.biUnion pathNodes = S →
        P ≤ ∑ p ∈ σ, wheelQfn n μ hμ0 hμ1 p

/-- Satisfaction of a `WheelHSCut` by `(x, θ)`. -/
@[expose]
def SatisfiesWheelHSCut {n : ℕ} (x : Sym2 (Option (Fin n)) → ℝ) (θ : Fin n → ℝ) :
    WheelHSCut n → Prop
  | .prs h Ph W v => SatisfiesPartialRouteSplit h Ph W v x θ
  | .routeSplit h Ph W v => SatisfiesRouteSplit h Ph W v x θ
  | .partialRoute _ Ph W => SatisfiesPartialRouteInequality Ph W x θ
  | .multiRouteSplit S _ P W => SatisfiesMultiRouteSplit S P W x θ

private lemma wheel_prs_unsat_unique {n : ℕ} (hn : 4 ≤ n) {μ f : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hf : (n : ℝ) * μ ≤ f * ((n : ℝ) - 1)) {h : PartialRoute (Fin n)} {Ph : ℝ}
    {W : (Sym2 (Option (Fin n)) → ℝ) → ℝ} (hPh : 0 ≤ Ph)
    (hW : IsPartialRouteActivation (fun _ ↦ μ) f ((n : ℝ) - 1) h W)
    (hbound : ∀ p : List (Fin n), h.adheres p → IsFeasiblePath (fun _ ↦ μ) f ((n : ℝ) - 1) p →
      Ph ≤ wheelQfn n μ hμ0.le hμ1.le p)
    {k : Fin n} (hpos : 0 < Ph * W (partitionEdgeFlow {wheelBoundaryPath n k})) :
    ∃ k₀ : Fin n, k = k₀ ∧ ∀ p : List (Fin n),
      h.adheres p ↔ p = wheelBoundaryPath n k₀ ∨ p = (wheelBoundaryPath n k₀).reverse := by
  have hPh_pos : 0 < Ph := by
    by_contra hle; have hPh0 : Ph = 0 := le_antisymm (not_lt.mp hle) hPh; simp [hPh0] at hpos
  have hW_pos : 0 < W (partitionEdgeFlow {wheelBoundaryPath n k}) := pos_of_mul_pos_right hpos hPh
  have hfeas_k : IsFeasiblePath (fun _ ↦ μ) f ((n : ℝ) - 1) (wheelBoundaryPath n k) :=
    ⟨wheelBoundaryPath_ne_nil (by omega) k, wheelBoundaryPath_nodup n k,
      by rw [wheelBoundaryPath_nodes]; simpa using hf⟩
  have hadh_k : h.adheres (wheelBoundaryPath n k) := by
    by_contra hnot_k
    have hle := hW.2 1 {wheelBoundaryPath n k}
      (wheel_isPathPartition_singleton hfeas_k (wheelBoundaryPath_nodes n k))
      (fun ⟨q, hq, hqa⟩ ↦ hnot_k ((Finset.mem_singleton.mp hq) ▸ hqa))
    linarith
  have hnodes : h.nodes = Finset.univ :=
    (h.pathNodes_eq_of_adheres hadh_k).1.symm.trans (wheelBoundaryPath_nodes n k)
  have hex_k0 : ∃ k₀ : Fin n, ∀ p : List (Fin n),
      h.adheres p ↔ p = wheelBoundaryPath n k₀ ∨ p = (wheelBoundaryPath n k₀).reverse := by
    by_contra hno
    obtain ⟨_, _, _, _, _, hle_fn⟩ := (wheel_prs_characterization hn hμ0 hμ1 hf h).2.1 hnodes hno
    linarith [hle_fn Ph hbound]
  rcases hex_k0 with ⟨k₀, hk₀⟩
  exact ⟨k₀, wheel_boundary_match_unique hn (Or.inl rfl) ((hk₀ _).mp hadh_k), hk₀⟩

private lemma wheel_prs_unsat_eq {n : ℕ} (hn : 4 ≤ n) {μ f : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hf : (n : ℝ) * μ ≤ f * ((n : ℝ) - 1)) {h : PartialRoute (Fin n)} {Ph : ℝ}
    {W : (Sym2 (Option (Fin n)) → ℝ) → ℝ} (hPh : 0 ≤ Ph)
    (hW : IsPartialRouteActivation (fun _ ↦ μ) f ((n : ℝ) - 1) h W)
    (hbound : ∀ p : List (Fin n), h.adheres p → IsFeasiblePath (fun _ ↦ μ) f ((n : ℝ) - 1) p →
      Ph ≤ wheelQfn n μ hμ0.le hμ1.le p) {k₁ k₂ : Fin n}
    (h1 : 0 < Ph * W (partitionEdgeFlow {wheelBoundaryPath n k₁}))
    (h2 : 0 < Ph * W (partitionEdgeFlow {wheelBoundaryPath n k₂})) : k₁ = k₂ := by
  obtain ⟨_, rfl, hk₀₁⟩ := wheel_prs_unsat_unique hn hμ0 hμ1 hf hPh hW hbound h1
  obtain ⟨_, rfl, hk₀₂⟩ := wheel_prs_unsat_unique hn hμ0 hμ1 hf hPh hW hbound h2
  exact wheel_boundary_match_unique hn (Or.inl rfl) ((hk₀₂ _).mp ((hk₀₁ _).mpr (Or.inl rfl)))

private lemma wheel_hsCut_covers_at_most_one {n : ℕ} (hn : 4 ≤ n) {μ f : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (hf : (n : ℝ) * μ ≤ f * ((n : ℝ) - 1)) {c : WheelHSCut n}
    (hc : IsValidWheelHSCut n μ f hμ0.le hμ1.le c) {k₁ k₂ : Fin n}
    (h1 : ¬ SatisfiesWheelHSCut (partitionEdgeFlow {wheelBoundaryPath n k₁}) (fun _ ↦ 0) c)
    (h2 : ¬ SatisfiesWheelHSCut (partitionEdgeFlow {wheelBoundaryPath n k₂}) (fun _ ↦ 0) c) :
    k₁ = k₂ := by
  cases c with
  | prs h Ph W v =>
    rcases hc with ⟨hPh, hW, hbound⟩
    simp only [SatisfiesWheelHSCut, satisfiesPartialRouteSplit_def, not_le] at h1 h2
    exact wheel_prs_unsat_eq hn hμ0 hμ1 hf hPh hW hbound h1 h2
  | routeSplit h Ph W v =>
    rcases hc with ⟨_, hPh, hW, hbound⟩
    simp only [SatisfiesWheelHSCut, satisfiesRouteSplit_def, satisfiesPartialRouteSplit_def,
      not_le] at h1 h2
    exact wheel_prs_unsat_eq hn hμ0 hμ1 hf hPh hW hbound h1 h2
  | partialRoute h Ph W =>
    rcases hc with ⟨hPh, hW, hbound⟩
    simp only [SatisfiesWheelHSCut, satisfiesPartialRouteInequality_def, Finset.sum_const_zero,
      not_le] at h1 h2
    exact wheel_prs_unsat_eq hn hμ0 hμ1 hf hPh hW hbound h1 h2
  | multiRouteSplit S H P W =>
    rcases hc with ⟨hP, hW, hbound⟩
    simp only [SatisfiesWheelHSCut, satisfiesMultiRouteSplit_def, Finset.sum_const_zero,
      not_le] at h1 h2
    have hP_pos : 0 < P := by
      by_contra hle; have hP0 : P = 0 := le_antisymm (not_lt.mp hle) hP; simp [hP0] at h1
    have hstep : ∀ k : Fin n, 0 < P * W (partitionEdgeFlow {wheelBoundaryPath n k}) →
        S = Finset.univ ∧ ∃ h : PartialRoute (Fin n), H = {h} ∧
          ∃ k₀ : Fin n, k = k₀ ∧ ∀ p : List (Fin n),
            h.adheres p ↔ p = wheelBoundaryPath n k₀ ∨ p = (wheelBoundaryPath n k₀).reverse := by
      intro k hk_pos
      have hW_pos : 0 < W (partitionEdgeFlow {wheelBoundaryPath n k}) :=
        pos_of_mul_pos_right hk_pos hP
      have hfeas_k : IsFeasiblePath (fun _ ↦ μ) f ((n : ℝ) - 1) (wheelBoundaryPath n k) :=
        ⟨wheelBoundaryPath_ne_nil (by omega) k, wheelBoundaryPath_nodup n k,
          by rw [wheelBoundaryPath_nodes]; simpa using hf⟩
      have hex_sig : ∃ σ : Finset (List (Fin n)), σ ⊆ {wheelBoundaryPath n k} ∧ σ.card = H.card ∧
          (∀ p ∈ σ, ∃ h ∈ H, h.adheres p) ∧ (∀ h ∈ H, ∃ p ∈ σ, h.adheres p) ∧
          σ.biUnion pathNodes = S := by
        by_contra hno
        have hle := hW.2 1 {wheelBoundaryPath n k}
          (wheel_isPathPartition_singleton hfeas_k (wheelBoundaryPath_nodes n k)) hno
        linarith
      rcases hex_sig with ⟨σ, hsub, hcard, hpH, _, hbi⟩
      by_cases hσ_emp : σ = ∅
      · subst hσ_emp
        have hH_emp : H = ∅ := Finset.card_eq_zero.mp (by simpa using hcard.symm)
        have hS_emp : S = ∅ := by simpa using hbi.symm
        subst hH_emp hS_emp
        have hP_le := hbound ∅ (by simp) rfl (by simp) (by simp) (by simp)
        simp only [Finset.sum_empty] at hP_le; linarith
      · obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr hσ_emp
        have hσ_eq : σ = {wheelBoundaryPath n k} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨(Finset.mem_singleton.mp (hsub hq)) ▸ hq, fun r hr ↦ Finset.mem_singleton.mp (hsub hr)⟩
        subst hσ_eq
        obtain ⟨h, rfl⟩ := Finset.card_eq_one.mp (by simpa using hcard.symm : H.card = 1)
        have hS_eq : S = Finset.univ := by
          simpa [Finset.singleton_biUnion, wheelBoundaryPath_nodes] using hbi.symm
        subst hS_eq
        have hadh_k : h.adheres (wheelBoundaryPath n k) := by
          obtain ⟨h', hh', hadh'⟩ := hpH _ (Finset.mem_singleton_self _)
          rwa [Finset.mem_singleton.mp hh'] at hadh'
        have hnodes : h.nodes = Finset.univ :=
          (h.pathNodes_eq_of_adheres hadh_k).1.symm.trans (wheelBoundaryPath_nodes n k)
        have hbound_h : ∀ p : List (Fin n), h.adheres p →
            IsFeasiblePath (fun _ ↦ μ) f ((n : ℝ) - 1) p →
            P ≤ wheelQfn n μ hμ0.le hμ1.le p := fun p hadh hp_feas ↦ by
          simpa using hbound {p} (fun q hq ↦ (Finset.mem_singleton.mp hq) ▸ hp_feas) (by simp)
            (fun q hq ↦ ⟨h, Finset.mem_singleton_self _, (Finset.mem_singleton.mp hq) ▸ hadh⟩)
            (fun h' hh' ↦ ⟨p, Finset.mem_singleton_self _, (Finset.mem_singleton.mp hh') ▸ hadh⟩)
            (by simpa using (h.pathNodes_eq_of_adheres hadh).1.trans hnodes)
        have hex_k0 : ∃ k₀ : Fin n, ∀ p : List (Fin n),
            h.adheres p ↔ p = wheelBoundaryPath n k₀ ∨ p = (wheelBoundaryPath n k₀).reverse := by
          by_contra hno
          obtain ⟨_, _, _, _, _, hle_fn⟩ :=
            (wheel_prs_characterization hn hμ0 hμ1 hf h).2.1 hnodes hno
          linarith [hle_fn P hbound_h]
        rcases hex_k0 with ⟨k₀, hk₀⟩
        exact ⟨rfl, h, rfl, k₀, wheel_boundary_match_unique hn (Or.inl rfl) ((hk₀ _).mp hadh_k),
          hk₀⟩
    obtain ⟨_, h₁, hH₁, _, rfl, hk₀₁⟩ := hstep k₁ h1
    obtain ⟨_, h₂, hH₂, _, rfl, hk₀₂⟩ := hstep k₂ h2
    have hh_eq : h₁ = h₂ := Finset.singleton_injective (hH₁.symm.trans hH₂)
    subst hh_eq
    exact wheel_boundary_match_unique hn (Or.inl rfl) ((hk₀₂ _).mp ((hk₀₁ _).mpr (Or.inl rfl)))

/-- **Theorem 8**: augmenting RMP with any finite collection of fewer than `n`
valid inequalities from Hoogendoorn & Spliet (2023) leaves at least one boundary solution
`(x^{(k)}, z^{(k)}, 0)` feasible with objective `n + 1 < Z*`. -/
theorem wheel_n_hs_cuts_needed {n : ℕ} (hn : 4 ≤ n) {μ f : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hf : (n : ℝ) * μ ≤ f * ((n : ℝ) - 1)) {m : ℕ} (hm : m < n)
    (cuts : Fin m → WheelHSCut n)
    (hvalid : ∀ j : Fin m, IsValidWheelHSCut n μ f hμ0.le hμ1.le (cuts j)) :
    ∃ k : Fin n,
      let x := partitionEdgeFlow {wheelBoundaryPath n k}
      let z := partitionFleetIndicator 1
      let θ : Fin n → ℝ := fun _ ↦ 0
      WheelRMPFeasible n μ f x z θ ∧
      (∀ j : Fin m, SatisfiesWheelHSCut x θ (cuts j)) ∧
      firstStageCost (wheelCost n) x + ∑ i : Fin n, θ i = (n : ℝ) + 1 ∧
      firstStageCost (wheelCost n) x + ∑ i : Fin n, θ i < (n : ℝ) + 1 + wheelQStar n μ := by
  classical
  by_cases hm0 : m = 0
  · subst hm0
    have hrmp := (wheelRMP_unaugmented_optimal hn hμ0 hμ1 hf).2 ⟨0, by omega⟩
    have hcost : firstStageCost (wheelCost n)
        (partitionEdgeFlow {wheelBoundaryPath n ⟨0, by omega⟩}) = (n : ℝ) + 1 := by
      simpa using hrmp.2.1
    exact ⟨⟨0, by omega⟩, hrmp.1, fun j ↦ Fin.elim0 j,
      by simpa using hcost, by simpa [hcost] using hrmp.2.2⟩
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  let covered : Finset (Fin n) := Finset.univ.filter fun k ↦
    ∃ j : Fin m, ¬ SatisfiesWheelHSCut (partitionEdgeFlow {wheelBoundaryPath n k}) (fun _ ↦ 0)
      (cuts j)
  have hcov_card : covered.card ≤ m := by
    have hex : ∀ k : Fin n, k ∈ covered →
        ∃ j : Fin m, ¬ SatisfiesWheelHSCut (partitionEdgeFlow {wheelBoundaryPath n k})
          (fun _ ↦ 0) (cuts j) := fun k hk ↦ (Finset.mem_filter.mp hk).2
    let idxFn : Fin n → Fin m := fun k ↦
      if hk : k ∈ covered then Classical.choose (hex k hk) else ⟨0, hm_pos⟩
    have hid_eq : ∀ {k}, (hk : k ∈ covered) → idxFn k = Classical.choose (hex k hk) := fun hk ↦ by
      dsimp only [idxFn]; split_ifs; rfl
    have hinj : Set.InjOn idxFn (covered : Set (Fin n)) := by
      intro k₁ hk₁ k₂ hk₂ heq
      have hk₁' : k₁ ∈ covered := Finset.mem_coe.mp hk₁
      have hk₂' : k₂ ∈ covered := Finset.mem_coe.mp hk₂
      have hj_eq : Classical.choose (hex k₂ hk₂') = Classical.choose (hex k₁ hk₁') := by
        rw [← hid_eq hk₂', ← hid_eq hk₁', heq]
      exact wheel_hsCut_covers_at_most_one hn hμ0 hμ1 hf (hvalid (Classical.choose (hex k₁ hk₁')))
        (Classical.choose_spec (hex k₁ hk₁')) (hj_eq ▸ Classical.choose_spec (hex k₂ hk₂'))
    calc covered.card ≤ (Finset.univ : Finset (Fin m)).card :=
          Finset.card_le_card_of_injOn idxFn (fun _ _ ↦ Finset.mem_univ _) hinj
      _ = m := Finset.card_fin m
  have hne : (Finset.univ \ covered).Nonempty := by
    rw [← Finset.card_pos]
    have hsub := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) covered
    have hinter : (Finset.univ ∩ covered).card = covered.card := by rw [Finset.univ_inter]
    rw [Finset.card_fin, hinter] at hsub; omega
  obtain ⟨k, hk⟩ := hne
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, covered, Finset.mem_filter, not_exists,
    not_not] at hk
  have hrmp := (wheelRMP_unaugmented_optimal hn hμ0 hμ1 hf).2 k
  have hcost : firstStageCost (wheelCost n)
      (partitionEdgeFlow {wheelBoundaryPath n k}) = (n : ℝ) + 1 := by simpa using hrmp.2.1
  exact ⟨k, hrmp.1, hk, by simpa using hcost, by simpa [hcost] using hrmp.2.2⟩

/-- Joint non-vacuity witness for the wheel-graph cutting-plane results (`n = 4`, `μ = 1 / 2`,
`f = 1`): confirms joint satisfiability of Theorem 6, Section 5.4,
  and Theorem 8 (`3 < 4` PRS cuts). -/
theorem wheelCuts_nonvacuity :
    IsValidECutSpec (wheelQfn 4 (1 / 2) (by norm_num) (by norm_num)) (fun _ ↦ (1 / 2 : ℝ)) 1 3
      Finset.univ (wheelBoundaryEdges 4) 1 (wheelQStar 4 (1 / 2)) ∧
    selectedEdgeSet (wheelCost 4) 0 Finset.univ (partitionEdgeFlow {wheelBoundaryPath 4 0}) =
      wheelBoundaryEdges 4 ∧
    (∃ k : Fin 4, WheelRMPFeasible 4 (1 / 2) 1 (partitionEdgeFlow {wheelBoundaryPath 4 k})
        (partitionFleetIndicator 1) (fun _ ↦ 0) ∧
      (∀ j : Fin 3, SatisfiesWheelHSCut (partitionEdgeFlow {wheelBoundaryPath 4 k}) (fun _ ↦ 0)
        (WheelHSCut.prs (wheelBoundaryPartialRoute 4 (by omega) j.castSucc) (wheelQStar 4 (1 / 2))
          (partialRouteActivation (wheelBoundaryPartialRoute 4 (by omega) j.castSucc))
          j.castSucc))) := by
  have hf : ((4 : ℕ) : ℝ) * (1 / 2 : ℝ) ≤ 1 * ((4 : ℝ) - 1) := by norm_num
  let cuts : Fin 3 → WheelHSCut 4 := fun j ↦
    WheelHSCut.prs (wheelBoundaryPartialRoute 4 (by omega) j.castSucc) (wheelQStar 4 (1 / 2))
      (partialRouteActivation (wheelBoundaryPartialRoute 4 (by omega) j.castSucc)) j.castSucc
  have hvalid : ∀ j : Fin 3,
      IsValidWheelHSCut 4 (1 / 2) 1 (by norm_num) (by norm_num) (cuts j) := fun j ↦
    ⟨(wheel_qStar_bounds (by omega : 4 ≤ 4) (by norm_num) (by norm_num)).1.le,
      partialRouteActivation_isPartialRouteActivation _, fun p hp _ ↦
      ((wheel_prs_characterization (by omega : 4 ≤ 4) (by norm_num) (by norm_num) hf
        (wheelBoundaryPartialRoute 4 (by omega) j.castSucc)).2.2 j.castSucc).2.1 p hp |>.2.ge⟩
  obtain ⟨k, hrmp, hcuts, _⟩ := wheel_n_hs_cuts_needed (by omega : 4 ≤ 4)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hf (by omega : 3 < 4)
    cuts hvalid
  have hecut := wheel_isValidECutSpec_boundary (by omega : 4 ≤ 4) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hf
  exact ⟨by simpa [show ((4 : ℝ) - 1) = 3 by norm_num] using hecut,
    wheel_selectedEdgeSet_eq_boundary (by omega : 4 ≤ 4) 0, k, hrmp, hcuts⟩

end Remark6Lemma3Theorem8

attribute [nolint defsWithUnderscore] wheelQfn WheelRMPFeasible SatisfiesRouteSplit
  SatisfiesPartialRouteInequality IsMultiRouteSplitActivation SatisfiesMultiRouteSplit
  wheelBoundaryPartialRoute IsValidWheelHSCut SatisfiesWheelHSCut

end Papers.arxiv_2508_05877
