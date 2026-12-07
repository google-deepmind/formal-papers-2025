module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vade Shah, Yohan John, Ethan Freifeld,
Lily Y. Chen, and Jason R. Marden, "Cooling Under Convexity: An Inventory Control Perspective
on Industrial Refrigeration", arXiv:2510.03448 (v1), https://arxiv.org/abs/2510.03448.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2510_03448.DeterministicOptimality
public import Papers.arxiv_2510_03448.QuadraticBounds

import Mathlib.Tactic

/-!
# Stochastic Inventory Systems: Suboptimality Bounds (Theorems 2 and 3)

Formalization of Theorems 2 and 3 and Appendices C–D of Vade Shah, Yohan John, Ethan Freifeld,
Lily Y. Chen, and Jason R. Marden, *Cooling Under Convexity: An Inventory Control Perspective on
Industrial Refrigeration* (`arXiv:2510.03448v1`).

## Main declarations

- **Myopic suboptimality lower bound (Theorem 2)**:
  - `Papers.arxiv_2510_03448.myopicPolicy_suboptimality_ge`: unconditional suboptimality lower
    bound `(l / 2) * (S_μ + ∑ σ_k²) - (L / 2) * (S_u + ∑ σ_k²) ≤ J_{π^{my}}(0) - J*(0)`, plus
    `Papers.arxiv_2510_03448.myopicPolicy_suboptimality_ge_of_isOptimal`.
- **Jensen lower bound and optimal cost bracket (Appendix C)**:
  - `Papers.arxiv_2510_03448.feasiblePolicy_expectedCost_ge`: exact Jensen lower bound
    `N · G(M) ≤ J_π(0)` for every feasible state-feedback policy `π` (proved via worst-case
    final-period demand `w_{N-1} = μ_{N-1} + Δ` and non-anticipativity).
  - `Papers.arxiv_2510_03448.optimalExpectedCost_ge`: `N · G(M) ≤ J*(0)`.
  - `Papers.arxiv_2510_03448.optimalExpectedCost_le_loadShiftSpread`:
    `J*(0) ≤ N · G(M) + (L / 2) * (S_u + ∑ σ_k²)`.
- **Load-shifting heuristic upper bounds (Theorem 3)**:
  - `Papers.arxiv_2510_03448.lshFullPolicy_suboptimality_le` and
    `Papers.arxiv_2510_03448.lshFullPolicy_suboptimality_le_of_isOptimal`: full-horizon Theorem 3
    bound `J_{π^{h,full}}(0) - J*(0) ≤ (L / 2) * (S_u + ∑ σ_k²)`.
  - `Papers.arxiv_2510_03448.lshPolicy_suboptimality_le_ownSpread` and
    `Papers.arxiv_2510_03448.lshPolicy_suboptimality_le_ownSpread_of_isOptimal`: exact Theorem 3
    bound for Algorithm 2 (`lshPolicy`) using `lshSpread D.mean D.delta`.
  - `Papers.arxiv_2510_03448.lshPolicy_suboptimality_le_of_batch_eq`,
    `Papers.arxiv_2510_03448.lshBatch_eq_loadShift_of_le`, and
    `Papers.arxiv_2510_03448.lshPolicy_suboptimality_le_of_head_ge`: sharp condition
    `LoadShift(μ_{1:N-1}, 0, 0)_0 ≤ μ_0 + Δ` under which `lshBatch μ Δ = loadShift μ Δ 0` and
    Algorithm 2 satisfies the `loadShiftSpread` Theorem 3 bound.

## Source correspondence

- `acc_draft.tex`:
  - Section V-B, Theorem 2 & Appendix D:
    `myopicPolicy_suboptimality_ge`, `myopicPolicy_suboptimality_ge_of_isOptimal`.
  - Section V-C, Theorem 3 & Appendix C: `feasiblePolicy_expectedCost_ge`, `optimalExpectedCost_ge`,
    `optimalExpectedCost_le_loadShiftSpread`, `lshFullPolicy_suboptimality_le`,
    `lshPolicy_suboptimality_le_ownSpread`, `lshPolicy_suboptimality_le_of_batch_eq`,
    `lshBatch_eq_loadShift_of_le`, `lshPolicy_suboptimality_le_of_head_ge`.

## Formalization notes

See `README.md` (`## Refuted Key Results` and `## Formalization Notes`)
for the Algorithm 2 vs `LoadShift(μ, Δ, 0)` discrepancy in Theorem 3 and the intermediate
Appendix C inequality (`acc_draft.tex`, line 733), with compiling counterexamples in
`Papers/arxiv_2510_03448/Counterexamples.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_03448

open Finset MeasureTheory ProbabilityTheory Set

/-! ### 1. Unconditional Lower Bound on Myopic Suboptimality (Theorem 2) -/

/-- Unconditional lower bound on the suboptimality gap of the myopic policy against the optimal
expected cost `optimalExpectedCost G D 0`:
for any `0 < N`, `G` satisfying `IsConvexOrderCost G` and `C²` on `(0, ∞)` with `l ≤ G''(x) ≤ L`,
`J_{π^{my}}(0) - J*(0) ≥ (l / 2) * (S_μ + ∑ σ_k²) - (L / 2) * (S_u + ∑ σ_k²)`. -/
theorem myopicPolicy_suboptimality_ge {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hN : 0 < N) {G : ℝ → ℝ} {l L : ℝ}
    (hG : IsConvexOrderCost G) (hC2 : ContDiffOn ℝ 2 G (Ioi (0 : ℝ)))
    (hl : ∀ z ∈ Ioi (0 : ℝ), l ≤ iteratedDeriv 2 G z)
    (hL : ∀ z ∈ Ioi (0 : ℝ), iteratedDeriv 2 G z ≤ L)
    (D : DemandModel N Ω P) :
    (l / 2) * (meanSpread D.mean D.delta + D.sumVarInit) -
        (L / 2) * (loadShiftSpread D.mean D.delta + D.sumVarInit) ≤
      (myopicPolicy D.mean D.delta).expectedCost G D 0 - optimalExpectedCost G D 0 := by
  have hmy := myopicPolicy_expectedCost_ge hN hG hC2 hl D
  have hlsh := lshFullPolicy_expectedCost_le hN hG hC2 hL D
  have hle_opt : optimalExpectedCost G D 0 ≤ (lshFullPolicy D.mean D.delta).expectedCost G D 0 :=
    optimalExpectedCost_le hG D (lshFullPolicy_feasible D) (lshFullPolicy_integrable_cost hG D)
  linarith

/-- Specialization of `myopicPolicy_suboptimality_ge` whenever an optimal policy `π*` exists. -/
theorem myopicPolicy_suboptimality_ge_of_isOptimal {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hN : 0 < N) {G : ℝ → ℝ} {l L : ℝ}
    (hG : IsConvexOrderCost G) (hC2 : ContDiffOn ℝ 2 G (Ioi (0 : ℝ)))
    (hl : ∀ z ∈ Ioi (0 : ℝ), l ≤ iteratedDeriv 2 G z)
    (hL : ∀ z ∈ Ioi (0 : ℝ), iteratedDeriv 2 G z ≤ L)
    (D : DemandModel N Ω P) {πstar : Policy N} (hopt : πstar.IsOptimal G D 0) :
    (l / 2) * (meanSpread D.mean D.delta + D.sumVarInit) -
        (L / 2) * (loadShiftSpread D.mean D.delta + D.sumVarInit) ≤
      (myopicPolicy D.mean D.delta).expectedCost G D 0 - πstar.expectedCost G D 0 := by
  rw [hopt.expectedCost_eq hG]
  exact myopicPolicy_suboptimality_ge hN hG hC2 hl hL D

/-! ### 2. Exact Jensen Lower Bound & Heuristic Upper Bounds (Theorem 3) -/

private lemma integrable_sum_finset {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      funext ω; exact Finset.sum_insert ha
    rw [heq]
    exact hfa.add hfs

private lemma integral_sum_finset {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    (∫ ω, (∑ i ∈ s, f i ω) ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P :=
      integrable_sum_finset s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      funext ω; exact Finset.sum_insert ha
    rw [heq, integral_add hfa hfs, Finset.sum_insert ha,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma sum_pos_fin_eq {N : ℕ} (f : Fin N → ℝ) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ 0 < k.val), f k) =
      ∑ j : Fin (N - 1), f ⟨j.val + 1, by omega⟩ := by
  refine Finset.sum_bij (fun k hk ↦ (⟨k.val - 1, by
      have := (Finset.mem_filter.mp hk).2; omega⟩ : Fin (N - 1))) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a ha b hb hab
    have ha' : 0 < a.val := (Finset.mem_filter.mp ha).2
    have hb' : 0 < b.val := (Finset.mem_filter.mp hb).2
    have hv : a.val - 1 = b.val - 1 := congrArg Fin.val hab
    exact Fin.ext (by omega)
  · intro j _
    refine ⟨⟨j.val + 1, by omega⟩, ?_, Fin.ext (by simp)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro k hk
    have hk' : 0 < k.val := (Finset.mem_filter.mp hk).2
    congr 1
    exact Fin.ext (by dsimp only; omega)

private lemma sum_Iic_pos_fin_eq {N : ℕ} (k : Fin N) (hk : 0 < k.val) (f : Fin N → ℝ) :
    (∑ j ∈ (Finset.Iic k).filter (fun j : Fin N ↦ 0 < j.val), f j) =
      ∑ x ∈ Finset.Iic (⟨k.val - 1, by omega⟩ : Fin (N - 1)), f ⟨x.val + 1, by omega⟩ := by
  refine Finset.sum_bij (fun j hj ↦ (⟨j.val - 1, by
      have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin (N - 1))) ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨hj1, _⟩ := Finset.mem_filter.mp hj
    rw [Finset.mem_Iic, Fin.le_iff_val_le_val] at hj1 ⊢
    dsimp only; omega
  · intro a ha b hb hab
    have ha' : 0 < a.val := (Finset.mem_filter.mp ha).2
    have hb' : 0 < b.val := (Finset.mem_filter.mp hb).2
    have hv : a.val - 1 = b.val - 1 := congrArg Fin.val hab
    exact Fin.ext (by omega)
  · intro x hx
    rw [Finset.mem_Iic, Fin.le_iff_val_le_val] at hx
    dsimp only at hx
    refine ⟨⟨x.val + 1, by omega⟩, ?_, Fin.ext (by simp)⟩
    simp only [Finset.mem_filter, Finset.mem_Iic, Fin.le_iff_val_le_val]
    exact ⟨by omega, by omega⟩
  · intro j hj
    have hpos : 0 < j.val := (Finset.mem_filter.mp hj).2
    congr 1
    exact Fin.ext (by dsimp only; omega)

/-- Exact Jensen lower bound for every feasible state-feedback policy:
for any `N > 0`, convex/increasing ordering cost `G` with `G 0 = 0`, and state-feedback policy `π`
that is feasible on the support box `∏_k [μ_k - Δ, μ_k + Δ]` from `x₀ = 0` with integrable period
costs, `N · G(M) ≤ J_π(0)`, where `M = (Δ + ∑_{k=0}^{N-1} μ_k) / N`.

Because `π` is non-anticipative, feasibility against the worst-case final-period demand
`w_{N-1} = μ_{N-1} + Δ` forces `∑_{k=0}^{N-1} u_k(w) ≥ (∑_{k=0}^{N-2} w_k) + μ_{N-1} + Δ`
pointwise on the support box, and discrete + integral Jensen yields `N · G(M) ≤ J_π(0)`. -/
theorem feasiblePolicy_expectedCost_ge {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hN : 0 < N) {G : ℝ → ℝ}
    (hG : IsConvexOrderCost G) (D : DemandModel N Ω P) {π : Policy N}
    (hfeas : π.IsFeasible D 0)
    (hint : ∀ k : Fin N, Integrable (fun ω ↦ G (π.order 0 (fun j ↦ D.demand j ω) k)) P) :
    (N : ℝ) * G (avgDemand D.mean D.delta) ≤ π.expectedCost G D 0 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  set last : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩
  have hnonant : ∀ (w w' : Fin N → ℝ), (∀ j : Fin N, j.val < N - 1 → w' j = w j) →
      ∀ m : Fin N, π.state 0 w' m.castSucc = π.state 0 w m.castSucc := by
    intro w w' hagree ⟨m, hm⟩
    induction m with
    | zero =>
      change π.state 0 w' 0 = π.state 0 w 0
      rw [Policy.state_zero, Policy.state_zero]
    | succ r ih =>
      have hr : r < N := Nat.lt_of_succ_lt hm
      have hr_lt : r < N - 1 := by omega
      have hprev := ih hr
      change π.state 0 w' (⟨r, hr⟩ : Fin N).succ = π.state 0 w (⟨r, hr⟩ : Fin N).succ
      rw [Policy.state_succ, Policy.state_succ, hprev, hagree ⟨r, hr⟩ hr_lt]
  set Z : Ω → ℝ := fun ω ↦
    (D.mean last + D.delta +
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val + 1 < N), D.demand j ω) / (N : ℝ)
  have hZ_pos : ∀ ω : Ω, 0 ≤ Z ω := fun ω ↦ by
    apply div_nonneg _ hN_pos.le
    have hsum : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val + 1 < N), D.demand j ω :=
      Finset.sum_nonneg fun j _ ↦ (D.demand_pos j ω).le
    linarith [D.mean_pos last, D.delta_nonneg]
  have hpt : ∀ ω : Ω,
      (N : ℝ) * G (Z ω) ≤ ∑ k : Fin N, G (π.order 0 (fun j ↦ D.demand j ω) k) := by
    intro ω
    set w : Fin N → ℝ := fun j ↦ D.demand j ω
    set w' : Fin N → ℝ := fun j ↦ if j.val + 1 < N then w j else D.mean j + D.delta
    have hw : w ∈ D.supportBox := D.samplePath_mem_supportBox ω
    have hw' : w' ∈ D.supportBox := by
      rw [D.mem_supportBox_iff]
      intro j
      by_cases hj : j.val + 1 < N
      · simp only [w', hj, ↓reduceIte]; exact D.demand_mem_Icc j ω
      · simp only [w', hj, ↓reduceIte]; exact ⟨by linarith [D.delta_nonneg], le_rfl⟩
    have hord_eq : ∀ k : Fin N, π.order 0 w' k = π.order 0 w k := fun k ↦ by
      rw [Policy.order_apply, Policy.order_apply]
      congr 1
      exact hnonant w w' (fun j hj ↦ by
        have hj' : j.val + 1 < N := by omega
        simp only [w', hj', ↓reduceIte]) k
    have hsum_w' : (∑ k : Fin N, w' k) =
        D.mean last + D.delta +
          ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val + 1 < N), w j := by
      have hsplit : (Finset.univ : Finset (Fin N)) =
          insert last (Finset.univ.filter (fun j : Fin N ↦ j.val + 1 < N)) := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
          Fin.ext_iff, last]
        omega
      have hnot : last ∉ Finset.univ.filter (fun j : Fin N ↦ j.val + 1 < N) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, last]; omega
      conv_lhs => rw [hsplit]
      rw [Finset.sum_insert hnot]
      have hlast : w' last = D.mean last + D.delta := by
        have hnotlt : ¬(last.val + 1 < N) := by simp only [last]; omega
        simp only [w', hnotlt, ↓reduceIte]
      rw [hlast]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j.val + 1 < N := (Finset.mem_filter.mp hj).2
      simp only [w', hj', ↓reduceIte]
    have hsum_ge : D.mean last + D.delta +
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val + 1 < N), w j ≤
          ∑ k : Fin N, π.order 0 w k := by
      have h := hfeas.sum_order_ge_sum_demand hw'
      simp_rw [hord_eq] at h
      linarith
    have hu_nonneg : ∀ k : Fin N, 0 ≤ π.order 0 w k := fun k ↦ hfeas.order_nonneg hw k
    have hj := hG.convexOn.map_sum_le (t := Finset.univ)
      (w := fun _ : Fin N ↦ (N : ℝ)⁻¹)
      (p := fun k : Fin N ↦ π.order 0 w k)
      (fun _ _ ↦ inv_nonneg.mpr hN_pos.le)
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ hN_pos.ne'])
      (fun k _ ↦ hu_nonneg k)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hj
    rw [show (N : ℝ)⁻¹ * ∑ k : Fin N, π.order 0 w k =
      (∑ k : Fin N, π.order 0 w k) / (N : ℝ) by ring] at hj
    have hmono : G (Z ω) ≤ G ((∑ k : Fin N, π.order 0 w k) / (N : ℝ)) :=
      hG.monotoneOn (hZ_pos ω)
        (div_nonneg (Finset.sum_nonneg fun k _ ↦ hu_nonneg k) hN_pos.le)
        (div_le_div_of_nonneg_right hsum_ge hN_pos.le)
    have hmul := mul_le_mul_of_nonneg_left (le_trans hmono hj) hN_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul] at hmul
  have hZ_meas : Measurable Z :=
    (measurable_const.add
      (Finset.measurable_sum _ fun j _ ↦ D.measurable_demand j)).div_const _
  have hZ_int : Integrable Z P :=
    ((integrable_const _).add
      (integrable_sum_finset _ D.demand fun j _ ↦ D.integrable_demand j)).div_const _
  set a := (D.mean last + D.delta +
    ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val + 1 < N), (D.mean j - D.delta)) / (N : ℝ)
  set b := (D.mean last + D.delta +
    ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val + 1 < N), (D.mean j + D.delta)) / (N : ℝ)
  have hZ_mem : ∀ ω : Ω, Z ω ∈ Icc a b := fun ω ↦
    ⟨div_le_div_of_nonneg_right (add_le_add_right
        (Finset.sum_le_sum fun j _ ↦ (D.demand_mem_Icc j ω).1) _) hN_pos.le,
      div_le_div_of_nonneg_right (add_le_add_right
        (Finset.sum_le_sum fun j _ ↦ (D.demand_mem_Icc j ω).2) _) hN_pos.le⟩
  have ha_pos : 0 < a := by
    apply div_pos _ hN_pos
    have hsum : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val + 1 < N),
        (D.mean j - D.delta) :=
      Finset.sum_nonneg fun j _ ↦ (D.mean_sub_delta_pos j).le
    linarith [D.mean_pos last, D.delta_nonneg]
  have hGZ_int : Integrable (fun ω ↦ G (Z ω)) P := by
    have hcont : ContinuousOn G (Icc a b) :=
      hG.continuousOn_Ioi.mono (fun z hz ↦ Set.mem_Ioi.mpr (lt_of_lt_of_le ha_pos hz.1))
    have hmeas_sub : Measurable (fun ω ↦ (⟨Z ω, hZ_mem ω⟩ : Icc a b)) := hZ_meas.subtype_mk
    have hcomp : AEStronglyMeasurable (fun ω ↦ G (Z ω)) P :=
      ((continuousOn_iff_continuous_domRestrict.mp hcont).measurable.comp
        hmeas_sub).aestronglyMeasurable
    refine Integrable.of_bound hcomp (G b) (ae_of_all P fun ω ↦ ?_)
    have hpos := hZ_pos ω
    rw [Real.norm_of_nonneg (hG.nonneg hpos)]
    exact hG.monotoneOn hpos (le_trans hpos (hZ_mem ω).2) (hZ_mem ω).2
  have hmean_eq : ∫ ω, Z ω ∂P = avgDemand D.mean D.delta := by
    have hsum_split : (∑ k : Fin N, D.mean k) =
        D.mean last + ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val + 1 < N), D.mean j := by
      have hsplit : (Finset.univ : Finset (Fin N)) =
          insert last (Finset.univ.filter (fun j : Fin N ↦ j.val + 1 < N)) := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
          Fin.ext_iff, last]
        omega
      have hnot : last ∉ Finset.univ.filter (fun j : Fin N ↦ j.val + 1 < N) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, last]; omega
      conv_lhs => rw [hsplit]
      rw [Finset.sum_insert hnot]
    simp only [Z]
    rw [integral_div, integral_add (integrable_const _)
        (integrable_sum_finset _ D.demand fun j _ ↦ D.integrable_demand j),
      integral_const, probReal_univ, one_smul,
      integral_sum_finset _ D.demand (fun j _ ↦ D.integrable_demand j)]
    simp only [D.integral_demand, avgDemand_def, hsum_split]
    ring
  have hM_pos : 0 < avgDemand D.mean D.delta := by
    rw [avgDemand_def]
    have hsum_pos : 0 < ∑ k : Fin N, D.mean k :=
      Finset.sum_pos (fun k _ ↦ D.mean_pos k) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    exact div_pos (by linarith [D.delta_nonneg]) hN_pos
  have hjen : G (avgDemand D.mean D.delta) ≤ ∫ ω, G (Z ω) ∂P := by
    have hsub : ∃ g : ℝ, ∀ x : ℝ, 0 ≤ x →
        G (avgDemand D.mean D.delta) + g * (x - avgDemand D.mean D.delta) ≤ G x := by
      set c := avgDemand D.mean D.delta
      set S : Set ℝ := (fun y ↦ (G y - G c) / (y - c)) '' Ioi c
      have hS_ne : S.Nonempty :=
        ⟨(G (c + 1) - G c) / ((c + 1) - c), c + 1, Set.mem_Ioi.mpr (by linarith), rfl⟩
      have hsec_le : ∀ {x y : ℝ}, 0 ≤ x → x < c → c < y →
          (G c - G x) / (c - x) ≤ (G y - G c) / (y - c) := by
        intro x y hx hxc hcy
        have hcx' : 0 < c - x := sub_pos.mpr hxc
        have hcy' : 0 < y - c := sub_pos.mpr hcy
        have hxy : 0 < y - x := by linarith
        set t : ℝ := (c - x) / (y - x)
        have hcomb := hG.convexOn.2 hx (lt_trans hM_pos hcy).le
          (sub_nonneg.mpr ((div_le_one hxy).mpr (by linarith)))
          (div_nonneg hcx'.le hxy.le) (sub_add_cancel 1 t)
        have harg : (1 - t) • x + t • y = c := by
          simp only [smul_eq_mul, t]; field_simp [hxy.ne']; ring
        rw [harg] at hcomb
        simp only [smul_eq_mul] at hcomb
        have hcomb' : (y - x) * G c ≤ (y - c) * G x + (c - x) * G y := by
          have hm := mul_le_mul_of_nonneg_left hcomb hxy.le
          have hr : (y - x) * ((1 - t) * G x + t * G y) = (y - c) * G x + (c - x) * G y := by
            simp only [t]; field_simp [hxy.ne']; ring
          linarith
        rw [div_le_div_iff₀ hcx' hcy']
        linarith
      have hS_bdd : BddBelow S := by
        refine ⟨(G c - G 0) / (c - 0), ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        exact hsec_le le_rfl hM_pos hy
      refine ⟨sInf S, fun x hx ↦ ?_⟩
      rcases lt_trichotomy x c with hxc | rfl | hcx
      · have hle : (G c - G x) / (c - x) ≤ sInf S := by
          refine le_csInf hS_ne ?_
          rintro _ ⟨y, hy, rfl⟩
          exact hsec_le hx hxc hy
        have hm := mul_le_mul_of_nonneg_right hle (sub_pos.mpr hxc).le
        rw [div_mul_cancel₀ _ (sub_pos.mpr hxc).ne'] at hm
        linarith
      · simp
      · have hge : sInf S ≤ (G x - G c) / (x - c) := csInf_le hS_bdd ⟨x, hcx, rfl⟩
        have hm := mul_le_mul_of_nonneg_right hge (sub_pos.mpr hcx).le
        rw [div_mul_cancel₀ _ (sub_pos.mpr hcx).ne'] at hm
        linarith
    obtain ⟨g, hg⟩ := hsub
    have h1 : Integrable (fun _ : Ω ↦ G (avgDemand D.mean D.delta)) P := integrable_const _
    have h2 : Integrable (fun ω ↦ g * (Z ω - avgDemand D.mean D.delta)) P :=
      (hZ_int.sub (integrable_const _)).const_mul g
    have hint_lin : Integrable (fun ω ↦ G (avgDemand D.mean D.delta) +
        g * (Z ω - avgDemand D.mean D.delta)) P := h1.add h2
    have hmono := integral_mono hint_lin hGZ_int (fun ω ↦ hg _ (hZ_pos ω))
    have hlhs : ∫ ω, (G (avgDemand D.mean D.delta) +
        g * (Z ω - avgDemand D.mean D.delta)) ∂P = G (avgDemand D.mean D.delta) := by
      calc
        ∫ ω, (G (avgDemand D.mean D.delta) + g * (Z ω - avgDemand D.mean D.delta)) ∂P
            = (∫ _ : Ω, G (avgDemand D.mean D.delta) ∂P) +
                ∫ ω, (g * (Z ω - avgDemand D.mean D.delta)) ∂P := integral_add h1 h2
        _ = G (avgDemand D.mean D.delta) +
              g * ∫ ω, (Z ω - avgDemand D.mean D.delta) ∂P := by
              rw [integral_const, probReal_univ, one_smul, integral_const_mul]
        _ = G (avgDemand D.mean D.delta) := by
              rw [integral_sub hZ_int (integrable_const _), hmean_eq, integral_const,
                probReal_univ, one_smul, sub_self, mul_zero, add_zero]
    linarith
  have hint_sum : Integrable (fun ω ↦ ∑ k : Fin N, G (π.order 0 (fun j ↦ D.demand j ω) k)) P :=
    integrable_sum_finset Finset.univ (fun k ω ↦ G (π.order 0 (fun j ↦ D.demand j ω) k))
      fun k _ ↦ hint k
  have hmono_int := integral_mono (hGZ_int.const_mul (N : ℝ)) hint_sum hpt
  rw [integral_const_mul,
    integral_sum_finset Finset.univ (fun k ω ↦ G (π.order 0 (fun j ↦ D.demand j ω) k))
      (fun k _ ↦ hint k)] at hmono_int
  rw [Policy.expectedCost_def]
  have hmul := mul_le_mul_of_nonneg_left hjen hN_pos.le
  linarith

/-- Unconditional lower bound `N · G(M) ≤ optimalExpectedCost G D 0` on the optimal expected
cost over all admissible feasible policies. -/
theorem optimalExpectedCost_ge {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hN : 0 < N) {G : ℝ → ℝ} (hG : IsConvexOrderCost G)
    (D : DemandModel N Ω P) :
    (N : ℝ) * G (avgDemand D.mean D.delta) ≤ optimalExpectedCost G D 0 :=
  le_optimalExpectedCost G D
    ⟨lshFullPolicy D.mean D.delta, lshFullPolicy_feasible D, lshFullPolicy_integrable_cost hG D⟩
    fun _ hfeas hint ↦ feasiblePolicy_expectedCost_ge hN hG D hfeas hint

/-- Unconditional upper bound
`optimalExpectedCost G D 0 ≤ N · G(M) + (L / 2) * (S_u + ∑_{k=0}^{N-2} σ_k²)`
witnessed by the full-horizon load-shifting policy `lshFullPolicy`. -/
theorem optimalExpectedCost_le_loadShiftSpread {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hN : 0 < N) {G : ℝ → ℝ} {L : ℝ}
    (hG : IsConvexOrderCost G) (hC2 : ContDiffOn ℝ 2 G (Ioi (0 : ℝ)))
    (hL : ∀ z ∈ Ioi (0 : ℝ), iteratedDeriv 2 G z ≤ L)
    (D : DemandModel N Ω P) :
    optimalExpectedCost G D 0 ≤
      (N : ℝ) * G (avgDemand D.mean D.delta) +
        (L / 2) * (loadShiftSpread D.mean D.delta + D.sumVarInit) :=
  le_trans
    (optimalExpectedCost_le hG D (lshFullPolicy_feasible D) (lshFullPolicy_integrable_cost hG D))
    (lshFullPolicy_expectedCost_le hN hG hC2 hL D)

/-- Unconditional upper bound on the suboptimality of `lshFullPolicy` tracking
`u = loadShift D.mean D.delta 0` against `optimalExpectedCost G D 0`:
`J_{π^{h,full}}(0) - J*(0) ≤ (L / 2) * (S_u + ∑_{k=0}^{N-2} σ_k²)`. -/
theorem lshFullPolicy_suboptimality_le {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hN : 0 < N) {G : ℝ → ℝ} {L : ℝ}
    (hG : IsConvexOrderCost G) (hC2 : ContDiffOn ℝ 2 G (Ioi (0 : ℝ)))
    (hL : ∀ z ∈ Ioi (0 : ℝ), iteratedDeriv 2 G z ≤ L)
    (D : DemandModel N Ω P) :
    (lshFullPolicy D.mean D.delta).expectedCost G D 0 - optimalExpectedCost G D 0 ≤
      (L / 2) * (loadShiftSpread D.mean D.delta + D.sumVarInit) := by
  have hlsh := lshFullPolicy_expectedCost_le hN hG hC2 hL D
  have hlow := optimalExpectedCost_ge hN hG D
  linarith

/-- Specialization of `lshFullPolicy_suboptimality_le` whenever an optimal policy `π*` exists. -/
theorem lshFullPolicy_suboptimality_le_of_isOptimal {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hN : 0 < N) {G : ℝ → ℝ} {L : ℝ}
    (hG : IsConvexOrderCost G) (hC2 : ContDiffOn ℝ 2 G (Ioi (0 : ℝ)))
    (hL : ∀ z ∈ Ioi (0 : ℝ), iteratedDeriv 2 G z ≤ L)
    (D : DemandModel N Ω P) {πstar : Policy N} (hopt : πstar.IsOptimal G D 0) :
    (lshFullPolicy D.mean D.delta).expectedCost G D 0 - πstar.expectedCost G D 0 ≤
      (L / 2) * (loadShiftSpread D.mean D.delta + D.sumVarInit) := by
  rw [hopt.expectedCost_eq hG]
  exact lshFullPolicy_suboptimality_le hN hG hC2 hL D

/-- Unconditional upper bound on the suboptimality of `lshPolicy` against
`optimalExpectedCost G D 0` using its own batch spread `lshSpread D.mean D.delta`:
`J_{π^h}(0) - J*(0) ≤ (L / 2) * (S_{lsh} + ∑_{k=0}^{N-2} σ_k²)`. -/
theorem lshPolicy_suboptimality_le_ownSpread {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hN : 0 < N) {G : ℝ → ℝ} {L : ℝ}
    (hG : IsConvexOrderCost G) (hC2 : ContDiffOn ℝ 2 G (Ioi (0 : ℝ)))
    (hL : ∀ z ∈ Ioi (0 : ℝ), iteratedDeriv 2 G z ≤ L)
    (D : DemandModel N Ω P) :
    (lshPolicy D.mean D.delta).expectedCost G D 0 - optimalExpectedCost G D 0 ≤
      (L / 2) * (lshSpread D.mean D.delta + D.sumVarInit) := by
  rw [lshSpread_def]
  have hu_gt : ∀ k : Fin N, D.delta < lshBatch D.mean D.delta k := by
    intro k
    by_cases hk : k.val = 0
    · simp only [lshBatch_def, hk, ↓reduceDIte]; linarith [D.mean_pos k]
    · simp only [lshBatch_def, hk, ↓reduceDIte]
      exact lt_loadShift_of_forall_lt
        (fun j ↦ by linarith [D.mean_sub_delta_pos ⟨j.val + 1, by omega⟩]) _
  have hu_sum : (∑ k : Fin N, lshBatch D.mean D.delta k) = D.delta + ∑ k : Fin N, D.mean k := by
    rw [sum_fin_split_zero hN (lshBatch D.mean D.delta), sum_fin_split_zero hN D.mean]
    have h0 : lshBatch D.mean D.delta ⟨0, hN⟩ = D.mean ⟨0, hN⟩ + D.delta := by simp [lshBatch_def]
    rw [h0, sum_pos_fin_eq (lshBatch D.mean D.delta), sum_pos_fin_eq D.mean]
    set μtail : Fin (N - 1) → ℝ := fun j ↦ D.mean ⟨j.val + 1, by omega⟩
    have htail : (∑ j : Fin (N - 1), lshBatch D.mean D.delta ⟨j.val + 1, by omega⟩) =
        ∑ j : Fin (N - 1), loadShift μtail 0 0 j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [lshBatch_def, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, μtail]
      congr 1
    rw [htail, loadShift_sum_eq μtail]
    ring
  have hlsh := targetTrackingPolicy_expectedCost_le hN hG hC2 hL D hu_gt hu_sum
  have hlow := optimalExpectedCost_ge hN hG D
  rw [← lshPolicy_def] at hlsh
  linarith

/-- Specialization of `lshPolicy_suboptimality_le_ownSpread` whenever an optimal policy `π*`
exists. -/
theorem lshPolicy_suboptimality_le_ownSpread_of_isOptimal {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hN : 0 < N) {G : ℝ → ℝ} {L : ℝ}
    (hG : IsConvexOrderCost G) (hC2 : ContDiffOn ℝ 2 G (Ioi (0 : ℝ)))
    (hL : ∀ z ∈ Ioi (0 : ℝ), iteratedDeriv 2 G z ≤ L)
    (D : DemandModel N Ω P) {πstar : Policy N} (hopt : πstar.IsOptimal G D 0) :
    (lshPolicy D.mean D.delta).expectedCost G D 0 - πstar.expectedCost G D 0 ≤
      (L / 2) * (lshSpread D.mean D.delta + D.sumVarInit) := by
  rw [hopt.expectedCost_eq hG]
  exact lshPolicy_suboptimality_le_ownSpread hN hG hC2 hL D

/-- When `lshBatch D.mean D.delta = loadShift D.mean D.delta 0`, `lshPolicy` coincides with
`lshFullPolicy` and satisfies the suboptimality upper bound with `loadShiftSpread` against
`optimalExpectedCost G D 0`. -/
theorem lshPolicy_suboptimality_le_of_batch_eq {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hN : 0 < N) {G : ℝ → ℝ} {L : ℝ}
    (hG : IsConvexOrderCost G) (hC2 : ContDiffOn ℝ 2 G (Ioi (0 : ℝ)))
    (hL : ∀ z ∈ Ioi (0 : ℝ), iteratedDeriv 2 G z ≤ L)
    (D : DemandModel N Ω P)
    (heq : lshBatch D.mean D.delta = loadShift D.mean D.delta 0) :
    (lshPolicy D.mean D.delta).expectedCost G D 0 - optimalExpectedCost G D 0 ≤
      (L / 2) * (loadShiftSpread D.mean D.delta + D.sumVarInit) := by
  have h := lshPolicy_suboptimality_le_ownSpread hN hG hC2 hL D
  rwa [lshSpread_def, heq, ← loadShiftSpread_def] at h

/-- Specialization of `lshPolicy_suboptimality_le_of_batch_eq` whenever an optimal policy `π*`
exists. -/
theorem lshPolicy_suboptimality_le_of_batch_eq_of_isOptimal {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hN : 0 < N) {G : ℝ → ℝ} {L : ℝ}
    (hG : IsConvexOrderCost G) (hC2 : ContDiffOn ℝ 2 G (Ioi (0 : ℝ)))
    (hL : ∀ z ∈ Ioi (0 : ℝ), iteratedDeriv 2 G z ≤ L)
    (D : DemandModel N Ω P)
    (heq : lshBatch D.mean D.delta = loadShift D.mean D.delta 0)
    {πstar : Policy N} (hopt : πstar.IsOptimal G D 0) :
    (lshPolicy D.mean D.delta).expectedCost G D 0 - πstar.expectedCost G D 0 ≤
      (L / 2) * (loadShiftSpread D.mean D.delta + D.sumVarInit) := by
  rw [hopt.expectedCost_eq hG]
  exact lshPolicy_suboptimality_le_of_batch_eq hN hG hC2 hL D heq

/-! ### 3. Sharp Condition for `lshBatch μ Δ = loadShift μ Δ 0` -/

private lemma isConvexOrderCost_sq : IsConvexOrderCost (fun x : ℝ ↦ x ^ 2) where
  strictConvexOn := by
    refine ⟨convex_Ici 0, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hdiff : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
      linear_combination -(a * x ^ 2 + b * y ^ 2) * hab
    have hpos : 0 < a * b * (x - y) ^ 2 :=
      mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
    linarith
  monotoneOn _ hx _ _ hxy := pow_le_pow_left₀ hx hxy 2
  map_zero := by norm_num

/-- Sharp condition under which Algorithm 2 (`lshBatch μ Δ`) agrees identically with full-horizon
`loadShift μ Δ 0`: when `1 < N`, `0 ≤ Δ`, `μ > 0`, and the first tail batch level
`loadShift μ_{1:N-1} 0 0 0` does not exceed `μ_0 + Δ`, `lshBatch μ Δ` is globally optimal for
the quadratic cost `G(x) = x²` on `shiftDemand μ Δ` and hence equals `loadShift μ Δ 0`. -/
theorem lshBatch_eq_loadShift_of_le {N : ℕ} (hN : 1 < N) {μ : Fin N → ℝ} {Δ : ℝ}
    (hΔ : 0 ≤ Δ) (hμ : ∀ k : Fin N, 0 < μ k)
    (hhead : loadShift (fun j : Fin (N - 1) ↦ μ ⟨j.val + 1, by omega⟩) 0 0 ⟨0, by omega⟩ ≤
      μ ⟨0, by omega⟩ + Δ) :
    lshBatch μ Δ = loadShift μ Δ 0 := by
  have hN0 : 0 < N := by omega
  have hN1 : 0 < N - 1 := by omega
  set w : Fin N → ℝ := shiftDemand μ Δ
  set μtail : Fin (N - 1) → ℝ := fun j ↦ μ ⟨j.val + 1, by omega⟩
  set utail : Fin (N - 1) → ℝ := loadShift μtail 0 0
  have hw_pos : ∀ k : Fin N, 0 < w k := by
    intro k
    by_cases hk : k.val = 0
    · simp only [w, shiftDemand_def, hk, ↓reduceIte]; linarith [hμ k]
    · simp only [w, shiftDemand_def, hk, ↓reduceIte]; exact hμ k
  have hμtail_pos : ∀ j : Fin (N - 1), 0 < μtail j := fun j ↦ hμ _
  have hutail_feas := (isFeasibleOrder_iff μtail utail).mp
    (loadShift_feasible fun j ↦ (hμtail_pos j).le)
  have hlsh_feas : IsFeasibleOrder w (lshBatch μ Δ) := by
    rw [isFeasibleOrder_iff]
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · by_cases hk : k.val = 0
      · simp only [lshBatch_def, hk, ↓reduceDIte]; linarith [hμ k]
      · simp only [lshBatch_def, hk, ↓reduceDIte]; exact hutail_feas.1 _
    · have hsplit : Finset.Iic k =
          insert ⟨0, hN0⟩ ((Finset.Iic k).filter (fun j : Fin N ↦ 0 < j.val)) := by
        ext j
        simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_filter, Fin.le_iff_val_le_val,
          Fin.ext_iff]
        omega
      have hnot : (⟨0, hN0⟩ : Fin N) ∉ (Finset.Iic k).filter (fun j : Fin N ↦ 0 < j.val) := by
        simp
      rw [hsplit, Finset.sum_insert hnot, Finset.sum_insert hnot]
      have hw0 : w ⟨0, hN0⟩ = μ ⟨0, hN0⟩ + Δ := shiftDemand_apply_zero hN0 μ Δ
      have hl0 : lshBatch μ Δ ⟨0, hN0⟩ = μ ⟨0, hN0⟩ + Δ := by simp [lshBatch_def]
      rw [hw0, hl0]
      by_cases hk0 : k.val = 0
      · have hemp : (Finset.Iic k).filter (fun j : Fin N ↦ 0 < j.val) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_Iic, Finset.notMem_empty, iff_false,
            Fin.le_iff_val_le_val]
          omega
        rw [hemp, Finset.sum_empty, Finset.sum_empty]
      · have hk_pos : 0 < k.val := Nat.pos_of_ne_zero hk0
        rw [sum_Iic_pos_fin_eq k hk_pos w, sum_Iic_pos_fin_eq k hk_pos (lshBatch μ Δ)]
        have hsum_w : (∑ x ∈ Finset.Iic (⟨k.val - 1, by omega⟩ : Fin (N - 1)),
            w ⟨x.val + 1, by omega⟩) =
            ∑ x ∈ Finset.Iic (⟨k.val - 1, by omega⟩ : Fin (N - 1)), μtail x := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp only [w, shiftDemand_def, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            μtail]
        have hsum_l : (∑ x ∈ Finset.Iic (⟨k.val - 1, by omega⟩ : Fin (N - 1)),
            lshBatch μ Δ ⟨x.val + 1, by omega⟩) =
            ∑ x ∈ Finset.Iic (⟨k.val - 1, by omega⟩ : Fin (N - 1)), utail x := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp only [lshBatch_def, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
            utail, μtail]
          congr 1
        rw [hsum_w, hsum_l]
        linarith [hutail_feas.2 ⟨k.val - 1, by omega⟩]
  have hG := isConvexOrderCost_sq
  have hopt : ∀ v : Fin N → ℝ, IsFeasibleOrder w v →
      totalOrderCost (fun x : ℝ ↦ x ^ 2) (lshBatch μ Δ) ≤
        totalOrderCost (fun x : ℝ ↦ x ^ 2) v := by
    intro v hv
    rw [isFeasibleOrder_iff] at hv
    set c₀ : ℝ := μ ⟨0, hN0⟩ + Δ
    set v₀ : ℝ := v ⟨0, hN0⟩
    set s : ℝ := v₀ - c₀
    have hs : 0 ≤ s := by
      have h0 := hv.2 ⟨0, hN0⟩
      have hIic0 : Finset.Iic (⟨0, hN0⟩ : Fin N) = {⟨0, hN0⟩} := by
        ext j; simp [Fin.le_iff_val_le_val, Fin.ext_iff]
      rw [hIic0, Finset.sum_singleton, Finset.sum_singleton] at h0
      simp only [w, shiftDemand_apply_zero hN0 μ Δ] at h0
      linarith
    set vtail : Fin (N - 1) → ℝ := fun j ↦ v ⟨j.val + 1, by omega⟩
    have hpref : ∀ m : ℕ, 0 ≤ m → m ≤ N - 1 → rangeSum μtail 0 m ≤ rangeSum vtail 0 m + s := by
      intro m _ hmN
      cases m with
      | zero => simp [rangeSum_self, hs]
      | succ r =>
        have hr : r < N - 1 := hmN
        rw [rangeSum_zero_succ μtail ⟨r, hr⟩, rangeSum_zero_succ vtail ⟨r, hr⟩]
        have hIic := hv.2 ⟨r + 1, by omega⟩
        have hsplit : Finset.Iic (⟨r + 1, by omega⟩ : Fin N) =
            insert ⟨0, hN0⟩ ((Finset.Iic (⟨r + 1, by omega⟩ : Fin N)).filter
              (fun j : Fin N ↦ 0 < j.val)) := by
          ext j
          simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_filter, Fin.le_iff_val_le_val,
            Fin.ext_iff]
          omega
        have hnot : (⟨0, hN0⟩ : Fin N) ∉
            (Finset.Iic (⟨r + 1, by omega⟩ : Fin N)).filter (fun j : Fin N ↦ 0 < j.val) := by
          simp
        rw [hsplit, Finset.sum_insert hnot, Finset.sum_insert hnot,
          sum_Iic_pos_fin_eq ⟨r + 1, by omega⟩ (Nat.succ_pos r) w,
          sum_Iic_pos_fin_eq ⟨r + 1, by omega⟩ (Nat.succ_pos r) v] at hIic
        simp only [w, shiftDemand_apply_zero hN0 μ Δ] at hIic
        have hsum_w : (∑ x ∈ Finset.Iic (⟨r, hr⟩ : Fin (N - 1)),
            shiftDemand μ Δ ⟨x.val + 1, by omega⟩) =
            ∑ x ∈ Finset.Iic (⟨r, hr⟩ : Fin (N - 1)), μtail x := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp only [shiftDemand_def, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            μtail]
        change c₀ + ∑ x ∈ Finset.Iic (⟨r, hr⟩ : Fin (N - 1)),
            shiftDemand μ Δ ⟨x.val + 1, by omega⟩ ≤
          v₀ + ∑ x ∈ Finset.Iic (⟨r, hr⟩ : Fin (N - 1)), vtail x at hIic
        rw [hsum_w] at hIic
        linarith
    obtain ⟨g, _, hg_supp, htail_le, _⟩ :=
      loadShiftFrom_cost_le_carry hG hμtail_pos 0 (Nat.zero_le (N - 1)) vtail s hs
        (fun j _ ↦ hv.1 _) hpref
    have hutail_eq : loadShiftFrom μtail 0 0 = utail := by
      simp only [utail, loadShift_def, shiftDemand_zero_delta]
    rw [hutail_eq, rangeSum_zero_full, rangeSum_zero_full] at htail_le
    set c₁ : ℝ := utail ⟨0, hN1⟩
    have hc₁_eq : blockAvg μtail 0 0 (bestEnd μtail 0 0 hN1) = c₁ := by
      have h := loadShiftFrom_eq_on_first_batch μtail hN1 (i := ⟨0, hN1⟩) le_rfl
        (lt_bestEnd μtail 0 hN1)
      rw [hutail_eq] at h
      exact h.symm
    have hc₁_pos : 0 < c₁ := lt_loadShift_of_forall_lt hμtail_pos ⟨0, hN1⟩
    have hhead_le : c₀ ^ 2 + g * s ≤ v₀ ^ 2 := by
      have h1 := hg_supp hN1 (c₁ + s) (by linarith)
      rw [hc₁_eq] at h1
      have hmul : 2 * c₁ * s ≤ 2 * c₀ * s := mul_le_mul_of_nonneg_right (by linarith) hs
      have hv₀_eq : v₀ = c₀ + s := by simp only [s]; ring
      rw [hv₀_eq]
      nlinarith
    rw [totalOrderCost_apply, totalOrderCost_apply,
      sum_fin_split_zero hN0 (fun k ↦ lshBatch μ Δ k ^ 2),
      sum_fin_split_zero hN0 (fun k ↦ v k ^ 2),
      sum_pos_fin_eq (fun k ↦ lshBatch μ Δ k ^ 2),
      sum_pos_fin_eq (fun k ↦ v k ^ 2)]
    have hl0 : lshBatch μ Δ ⟨0, hN0⟩ = c₀ := by simp [lshBatch_def, c₀]
    have hltail_eq : (∑ j : Fin (N - 1), lshBatch μ Δ ⟨j.val + 1, by omega⟩ ^ 2) =
        ∑ j : Fin (N - 1), utail j ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [lshBatch_def, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, utail,
        μtail]
      congr 2
    rw [hl0, hltail_eq]
    linarith
  have heq_w : loadShift μ Δ 0 = loadShift w 0 0 := by
    rw [loadShift_def, loadShift_def, shiftDemand_zero_delta]
  rw [heq_w]
  exact eq_loadShift_of_optimal hG hw_pos hlsh_feas hopt

/-- Corollary of `lshBatch_eq_loadShift_of_le` and `lshPolicy_suboptimality_le_of_batch_eq`:
when `1 < N` and the first tail batch level `loadShift μ_{1:N-1} 0 0 0` is at most `μ_0 + Δ`,
`lshPolicy` achieves the `loadShiftSpread` Theorem 3 suboptimality bound against
`optimalExpectedCost G D 0`. -/
theorem lshPolicy_suboptimality_le_of_head_ge {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hN : 1 < N) {G : ℝ → ℝ} {L : ℝ}
    (hG : IsConvexOrderCost G) (hC2 : ContDiffOn ℝ 2 G (Ioi (0 : ℝ)))
    (hL : ∀ z ∈ Ioi (0 : ℝ), iteratedDeriv 2 G z ≤ L)
    (D : DemandModel N Ω P)
    (hhead : loadShift (fun j : Fin (N - 1) ↦ D.mean ⟨j.val + 1, by omega⟩) 0 0 ⟨0, by omega⟩ ≤
      D.mean ⟨0, by omega⟩ + D.delta) :
    (lshPolicy D.mean D.delta).expectedCost G D 0 - optimalExpectedCost G D 0 ≤
      (L / 2) * (loadShiftSpread D.mean D.delta + D.sumVarInit) :=
  lshPolicy_suboptimality_le_of_batch_eq (by omega) hG hC2 hL D
    (lshBatch_eq_loadShift_of_le hN D.delta_nonneg D.mean_pos hhead)

/-- Specialization of `lshPolicy_suboptimality_le_of_head_ge` whenever an optimal policy `π*`
exists. -/
theorem lshPolicy_suboptimality_le_of_head_ge_of_isOptimal {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hN : 1 < N) {G : ℝ → ℝ} {L : ℝ}
    (hG : IsConvexOrderCost G) (hC2 : ContDiffOn ℝ 2 G (Ioi (0 : ℝ)))
    (hL : ∀ z ∈ Ioi (0 : ℝ), iteratedDeriv 2 G z ≤ L)
    (D : DemandModel N Ω P)
    (hhead : loadShift (fun j : Fin (N - 1) ↦ D.mean ⟨j.val + 1, by omega⟩) 0 0 ⟨0, by omega⟩ ≤
      D.mean ⟨0, by omega⟩ + D.delta)
    {πstar : Policy N} (hopt : πstar.IsOptimal G D 0) :
    (lshPolicy D.mean D.delta).expectedCost G D 0 - πstar.expectedCost G D 0 ≤
      (L / 2) * (loadShiftSpread D.mean D.delta + D.sumVarInit) := by
  rw [hopt.expectedCost_eq hG]
  exact lshPolicy_suboptimality_le_of_head_ge hN hG hC2 hL D hhead

end Papers.arxiv_2510_03448
