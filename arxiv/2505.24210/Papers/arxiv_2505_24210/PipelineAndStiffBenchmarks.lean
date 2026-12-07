module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Tan, Weizhen Wang, Andrea L.
   Bertozzi, Ernest K. Ryu, "STORK: Faster Diffusion And Flow Matching Sampling By Resolving
   Both Stiffness And Structure-Dependence", arXiv:2505.24210 (v2),
   https://arxiv.org/abs/2505.24210. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_24210.ModelsAndStiffness
public import Papers.arxiv_2505_24210.AlgorithmsAndTaylor

import Papers.arxiv_2505_24210.ROCK4AndErrata
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# NFE Trace Accounting, Appendix D Comparisons, and Appendix B Stiffness Benchmarks

Formalization of the operational pipeline NFE accounting (`fig:stork_pipeline`, Section 3),
Appendix D comparisons (`s = 1` Taylor Euler collapse in D.1 and AB2 reduction in D.2), and
Appendix B quantitative stiff ODE and stability-region benchmarks from Tan–Wang–Bertozzi–Ryu
(`arXiv:2505.24210v2`, `iclr2026_conference.tex`).

## Main declarations

* `Papers.«arxiv-2505.24210».storkTaylorEvalList`,
  `Papers.«arxiv-2505.24210».storkExactEvalList`,
  `Papers.«arxiv-2505.24210».storkTaylorRollout_eq_of_eq_on_evalList`,
  `Papers.«arxiv-2505.24210».storkExactRollout_eq_of_eq_on_evalList`,
  `Papers.«arxiv-2505.24210».stork_nfe_count`,
  `Papers.«arxiv-2505.24210».stork_nfe_toFinset_card`,
  `Papers.«arxiv-2505.24210».stork_nfe_lt_exact`:
  operational `(t, x)` evaluation trace for `storkTaylorRollout` and `storkExactRollout`, proving
  `NFE = M` (`1 ≤ M`) and `< M * s` (`2 ≤ s`, `1 ≤ M`) while witnessing exact evaluation-trace
  sufficiency (`fig:stork_pipeline`, `v2` Algorithms 1–2 with single Euler start-up and
  `order : TaylorOrder`).
* `Papers.«arxiv-2505.24210».forwardEulerTableau_taylorStepNonauto_eq`,
  `Papers.«arxiv-2505.24210».taylorStepNonauto_one_eq_euler`:
  `s = 1` Taylor-step Euler collapse (`iclr2026_conference.tex:958`).
* `Papers.«arxiv-2505.24210».ab2VarStep_uniform`,
  `Papers.«arxiv-2505.24210».literalSec4AB2Step`,
  `Papers.«arxiv-2505.24210».not_literalSec4AB2_order_two`:
  Appendix D.2 AB2 reduction and `iclr2026_conference.tex:971` Erratum 6 disproof.
* `Papers.«arxiv-2505.24210».rkg2StabilityPoly_four_neg_two`,
  `Papers.«arxiv-2505.24210».fig_stiff_demo_separation`,
  `Papers.«arxiv-2505.24210».rkg2StabilityPolyComplex`,
  `Papers.«arxiv-2505.24210».rkg2StabilityPoly_mem_stabilityRegion`:
  Appendix A `fig:app_stiff_demo` quantitative error comparison against `stiffDecaySol (k / 10)`
  and `Dahlquist.stabilityRegion` link (`fig:region_of_abs`).

## Source correspondence (`arXiv:2505.24210v2`, `iclr2026_conference.tex`)

* Section 3 (`fig:stork_pipeline`), Appendix B (`app:stiffness`, `fig:app_stiff_demo`,
  `fig:region_of_abs`), and Appendix D (`app:comparison`, D.1 and D.2). See `README.md`
  (`## Formalization Notes`) for the Appendix D.2 AB2 display discrepancy.
-/

public section

namespace Papers.arxiv_2505_24210

open NumericalAnalysis

/-! ### Operational NFE Evaluation Trace (`fig:stork_pipeline`, `iclr2026_conference.tex:487`) -/

/-- Exact ordered list of `(time, state)` query points at which `storkTaylorRollout` evaluates
the velocity field `v` across `M` steps (`fig:stork_pipeline`, `iclr2026_conference.tex:487,600`):
for `M = 0`, no evaluations occur; for `1 ≤ M`, `v2` Algorithms 1–2 evaluate `(grid M, xM)` for
the single full Euler start-up step and the `M - 1` trajectory states
`(grid (k + 1), storkTaylorRollout ... (k + 1))` for `0 ≤ k < M - 1` (never querying `v` at
`grid 0`, at a half-step midpoint, or on virtual Taylor stages `j ≥ 1`). -/
noncomputable def storkTaylorEvalList {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : ButcherTableau s) (order : TaylorOrder) (v : ℝ → E → E) (grid : ℕ → ℝ)
    (M : ℕ) (xM : E) : List (ℝ × E) :=
  if M = 0 then []
  else
    (grid M, xM) ::
      (List.range (M - 1)).map fun k ↦
        (grid (k + 1), storkTaylorRollout T order v grid M xM (k + 1))

/-- Definitional unfolding of `storkTaylorEvalList` at `M = 0`. -/
@[simp]
lemma storkTaylorEvalList_zero {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : ButcherTableau s) (order : TaylorOrder) (v : ℝ → E → E) (grid : ℕ → ℝ) (xM : E) :
    storkTaylorEvalList T order v grid 0 xM = [] := by
  simp [storkTaylorEvalList]

/-- Exact list of `(time, state)` query points evaluated by `storkExactRollout` across `M`
super-steps of an `s`-stage explicit Runge–Kutta method `T` (`s` evaluations per step). -/
noncomputable def storkExactEvalList {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : ButcherTableau s) (v : ℝ → E → E) (grid : ℕ → ℝ) (M : ℕ) (xM : E) :
    List (ℝ × E) :=
  (List.range M).flatMap fun k ↦
    List.ofFn fun j : Fin s ↦
      let y1 := storkExactRollout T v grid M xM (k + 1)
      let h := grid k - grid (k + 1)
      (grid (k + 1) + h * T.nodes j, T.explicitStagesNonauto v (grid (k + 1)) h y1 j)

/-- **Pipeline NFE Identity (`fig:stork_pipeline`, `iclr2026_conference.tex:600`)**: for every
`M ≥ 1` steps (and independent of substeps `s` and Taylor order `order : TaylorOrder`), the
operational evaluation trace `storkTaylorEvalList` has exact length `M`. -/
theorem stork_nfe_count {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : ButcherTableau s) (order : TaylorOrder) (v : ℝ → E → E) (grid : ℕ → ℝ)
    {M : ℕ} (hM : 1 ≤ M) (xM : E) :
    (storkTaylorEvalList T order v grid M xM).length = M := by
  rw [storkTaylorEvalList, ite_eq_right (by omega)]
  simp only [List.length_cons, List.length_map, List.length_range]
  omega

/-- On any strictly increasing mesh `grid` (`1 ≤ M`), all `M` time coordinates in
`storkTaylorEvalList` are pairwise distinct, so the trace list is duplicate-free and its finite set
of distinct `(t, x)` NFE queries has cardinality `M`. -/
theorem stork_nfe_toFinset_card {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : ButcherTableau s) (order : TaylorOrder) (v : ℝ → E → E) {grid : ℕ → ℝ} {M : ℕ}
    (hM : 1 ≤ M) (hgrid : ∀ k < M, 0 < grid (k + 1) - grid k) (xM : E) :
    (storkTaylorEvalList T order v grid M xM).Nodup ∧
      ∀ [DecidableEq (ℝ × E)],
        (storkTaylorEvalList T order v grid M xM).toFinset.card = M := by
  have hmono : ∀ {a b : ℕ}, a < b → b ≤ M → grid a < grid b := by
    intro a b hab hbM
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
    subst hd
    induction d with
    | zero => exact sub_pos.mp (hgrid a (by omega))
    | succ d ih =>
      have h1 : grid a < grid (a + 1 + d) := by
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih (by omega) (by omega)
      have h2 := sub_pos.mp (hgrid (a + 1 + d) (by omega))
      have hsum : a + (d + 1) + 1 = a + 1 + d + 1 := by omega
      rw [hsum]
      linarith
  have htimes_nodup : ((storkTaylorEvalList T order v grid M xM).map Prod.fst).Nodup := by
    rw [storkTaylorEvalList, ite_eq_right (by omega), List.map_cons, List.map_map]
    have htail : ((List.range (M - 1)).map
        ((Prod.fst : ℝ × E → ℝ) ∘ fun k ↦
          (grid (k + 1), storkTaylorRollout T order v grid M xM (k + 1)))).Nodup := by
      refine List.nodup_range.map_on fun k₁ hk₁ k₂ hk₂ heq ↦ ?_
      have hk₁' : k₁ < M - 1 := List.mem_range.mp hk₁
      have hk₂' : k₂ < M - 1 := List.mem_range.mp hk₂
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact (hmono (by omega : k₁ + 1 < k₂ + 1) (by omega)).ne heq
      · exact (hmono (by omega : k₂ + 1 < k₁ + 1) (by omega)).ne heq.symm
    refine List.nodup_cons.mpr ⟨?_, htail⟩
    simp only [List.mem_map, Function.comp_apply, List.mem_range]
    rintro ⟨k, hk, heq⟩
    exact (hmono (by omega : k + 1 < M) le_rfl).ne heq
  have hnodup : (storkTaylorEvalList T order v grid M xM).Nodup :=
    List.Nodup.of_map Prod.fst htimes_nodup
  exact ⟨hnodup, by
    intro _
    exact (List.toFinset_card_of_nodup hnodup).trans
      (stork_nfe_count T order v grid hM xM)⟩

/-- **Trace-Sufficiency for `storkTaylorRollout` (`fig:stork_pipeline`)**: if two velocity fields
`v'` and `v` agree on the `M` query points `(t, x) ∈ storkTaylorEvalList`, then
`storkTaylorRollout` produces the exact same trajectory (and trace) at every step `i`. -/
theorem storkTaylorRollout_eq_of_eq_on_evalList {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : ButcherTableau s) (order : TaylorOrder) (v v' : ℝ → E → E) (grid : ℕ → ℝ)
    (M : ℕ) (xM : E)
    (hv : ∀ p ∈ storkTaylorEvalList T order v grid M xM, v' p.1 p.2 = v p.1 p.2) :
    ∀ i : ℕ,
      storkTaylorRollout T order v' grid M xM i =
        storkTaylorRollout T order v grid M xM i := by
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · intro i
    simp [Nat.zero_le i]
  have hmem_M : (grid M, xM) ∈ storkTaylorEvalList T order v grid M xM := by
    rw [storkTaylorEvalList, ite_eq_right (by omega)]
    simp
  have hvM : v' (grid M) xM = v (grid M) xM := hv (grid M, xM) hmem_M
  have hvGrid : ∀ j : ℕ, 1 ≤ j → j ≤ M →
      v' (grid j) (storkTaylorRollout T order v grid M xM j) =
        v (grid j) (storkTaylorRollout T order v grid M xM j) := by
    intro j hj1 hjM
    rcases eq_or_lt_of_le hjM with rfl | hjlt
    · simpa using hvM
    · have hmem : (grid j, storkTaylorRollout T order v grid M xM j) ∈
          storkTaylorEvalList T order v grid M xM := by
        rw [storkTaylorEvalList, ite_eq_right (by omega)]
        refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j - 1, List.mem_range.mpr (by omega), ?_⟩)
        rw [show j - 1 + 1 = j by omega]
      exact hv _ hmem
  have hord_pos : 1 ≤ order.toNat := by cases order <;> simp
  have hmain : ∀ d i : ℕ, M - i = d →
      storkTaylorRollout T order v' grid M xM i =
        storkTaylorRollout T order v grid M xM i := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i hi
      rcases le_or_gt M i with hMi | hiM
      · simp [hMi]
      · have hi_lt : i < M := hiM
        have heq_step1 : ∀ hstep : i + 1 = M,
            storkTaylorRollout T order v' grid M xM i =
              storkTaylorRollout T order v grid M xM i := by
          intro hstep
          have hiM1 : i = M - 1 := by omega
          rw [storkTaylorRollout_startUp T order v' grid (by omega),
            storkTaylorRollout_startUp T order v grid (by omega), hiM1,
            startUpEulerTraj_M_sub_one v' grid hMpos, startUpEulerTraj_M_sub_one v grid hMpos,
            startUpEulerStep_apply, startUpEulerStep_apply, hvM]
        have heq_ab2 : ∀ (hm : i + 2 ≤ M) (hsu : M < i + (order.toNat + 1)),
            storkTaylorRollout T order v' grid M xM i =
              storkTaylorRollout T order v grid M xM i := by
          intro hm hsu
          rw [storkTaylorRollout_startUp T order v' grid hsu,
            storkTaylorRollout_startUp T order v grid hsu,
            startUpEulerTraj_step v' grid hm, startUpEulerTraj_step v grid hm,
            ← storkTaylorRollout_startUp T order v' grid (by omega),
            ← storkTaylorRollout_startUp T order v grid (by omega),
            ← storkTaylorRollout_startUp T order v' grid (by omega),
            ← storkTaylorRollout_startUp T order v grid (by omega),
            ab2VarStep_apply, ab2VarStep_apply]
          have h1 : storkTaylorRollout T order v' grid M xM (i + 1) =
              storkTaylorRollout T order v grid M xM (i + 1) :=
            ih (M - (i + 1)) (by omega) (i + 1) rfl
          have h2 : storkTaylorRollout T order v' grid M xM (i + 2) =
              storkTaylorRollout T order v grid M xM (i + 2) :=
            ih (M - (i + 2)) (by omega) (i + 2) rfl
          rw [h1, h2, hvGrid (i + 1) (by omega) (by omega), hvGrid (i + 2) (by omega) (by omega)]
        cases order
        · by_cases hm : i + 2 ≤ M
          · rw [storkTaylorRollout_step_one T v' grid hm, storkTaylorRollout_step_one T v grid hm]
            have h1 := ih (M - (i + 1)) (by omega) (i + 1) rfl
            have h2 := ih (M - (i + 2)) (by omega) (i + 2) rfl
            dsimp only
            rw [h1, h2, hvGrid (i + 1) (by omega) (by omega), hvGrid (i + 2) (by omega) (by omega)]
            simp only [ButcherTableau.taylorStepNonauto_apply,
              hvGrid (i + 1) (by omega) (by omega)]
          · exact heq_step1 (by omega)
        · by_cases hm : i + 3 ≤ M
          · rw [storkTaylorRollout_step_two T v' grid hm, storkTaylorRollout_step_two T v grid hm]
            have h1 := ih (M - (i + 1)) (by omega) (i + 1) rfl
            have h2 := ih (M - (i + 2)) (by omega) (i + 2) rfl
            have h3 := ih (M - (i + 3)) (by omega) (i + 3) rfl
            dsimp only
            rw [h1, h2, h3, hvGrid (i + 1) (by omega) (by omega),
              hvGrid (i + 2) (by omega) (by omega), hvGrid (i + 3) (by omega) (by omega)]
            simp only [ButcherTableau.taylorStepNonauto_apply,
              hvGrid (i + 1) (by omega) (by omega)]
          · by_cases hstep : i + 1 = M
            · exact heq_step1 hstep
            · exact heq_ab2 (by omega) (by simp only [TaylorOrder.toNat_two]; omega)
        · by_cases hm : i + 4 ≤ M
          · rw [storkTaylorRollout_step_three T v' grid hm,
              storkTaylorRollout_step_three T v grid hm]
            have h1 := ih (M - (i + 1)) (by omega) (i + 1) rfl
            have h2 := ih (M - (i + 2)) (by omega) (i + 2) rfl
            have h3 := ih (M - (i + 3)) (by omega) (i + 3) rfl
            have h4 := ih (M - (i + 4)) (by omega) (i + 4) rfl
            dsimp only
            rw [h1, h2, h3, h4, hvGrid (i + 1) (by omega) (by omega),
              hvGrid (i + 2) (by omega) (by omega), hvGrid (i + 3) (by omega) (by omega),
              hvGrid (i + 4) (by omega) (by omega)]
            simp only [ButcherTableau.taylorStepNonauto_apply,
              hvGrid (i + 1) (by omega) (by omega)]
          · by_cases hstep : i + 1 = M
            · exact heq_step1 hstep
            · exact heq_ab2 (by omega) (by simp only [TaylorOrder.toNat_three]; omega)
  exact fun i ↦ hmain (M - i) i rfl

/-- Total NFE call count `M * s` executed across `M` steps of `storkExactRollout`. -/
theorem storkExactEvalList_length {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : ButcherTableau s) (v : ℝ → E → E) (grid : ℕ → ℝ) (M : ℕ) (xM : E) :
    (storkExactEvalList T v grid M xM).length = M * s := by
  simp [storkExactEvalList, List.length_flatMap, List.length_ofFn]

/-- **Trace-Sufficiency for `storkExactRollout`**: if two vector fields `v'` and `v` agree on the
`M * s` query points `(t, x) ∈ storkExactEvalList`, then `storkExactRollout` agrees at every step
`i`. -/
theorem storkExactRollout_eq_of_eq_on_evalList {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : ButcherTableau s) (v v' : ℝ → E → E) (grid : ℕ → ℝ) (M : ℕ) (xM : E)
    (hv : ∀ p ∈ storkExactEvalList T v grid M xM, v' p.1 p.2 = v p.1 p.2) :
    ∀ i : ℕ, storkExactRollout T v' grid M xM i = storkExactRollout T v grid M xM i := by
  have hmain : ∀ d i : ℕ, M - i = d →
      storkExactRollout T v' grid M xM i = storkExactRollout T v grid M xM i := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i hi
      rcases le_or_gt M i with hMi | hiM
      · simp [hMi]
      · rw [storkExactRollout_step T v' grid hiM, storkExactRollout_step T v grid hiM]
        have hy1 : storkExactRollout T v' grid M xM (i + 1) =
            storkExactRollout T v grid M xM (i + 1) :=
          ih (M - (i + 1)) (by omega) (i + 1) rfl
        rw [hy1]
        set y1 := storkExactRollout T v grid M xM (i + 1)
        set h := grid i - grid (i + 1)
        set t₀ := grid (i + 1)
        have hmem_j : ∀ j : Fin s,
            (t₀ + h * T.nodes j, T.explicitStagesNonauto v t₀ h y1 j) ∈
              storkExactEvalList T v grid M xM := fun j ↦ by
          rw [storkExactEvalList]
          refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hiM, ?_⟩
          exact List.mem_ofFn.mpr ⟨j, rfl⟩
        have hstages : ∀ q : ℕ, ∀ j : Fin s, j.1 = q →
            T.explicitStagesNonauto v' t₀ h y1 j = T.explicitStagesNonauto v t₀ h y1 j := by
          intro q
          induction q using Nat.strong_induction_on with
          | ind q ihq =>
            intro j hj
            rw [ButcherTableau.explicitStagesNonauto_apply,
              ButcherTableau.explicitStagesNonauto_apply]
            congr 2
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            by_cases hkj : k.1 < j.1
            · rw [ite_eq_left hkj, ite_eq_left hkj]
              have hsk : T.explicitStagesNonauto v' t₀ h y1 k =
                  T.explicitStagesNonauto v t₀ h y1 k :=
                ihq k.1 (hj ▸ hkj) k rfl
              rw [hsk, hv _ (hmem_j k)]
            · rw [ite_eq_right hkj, ite_eq_right hkj]
        rw [ButcherTableau.explicitStepNonauto_eq_add_smul,
          ButcherTableau.explicitStepNonauto_eq_add_smul]
        congr 2
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hstages j.1 j rfl, hv _ (hmem_j j)]
  exact fun i ↦ hmain (M - i) i rfl

/-- For `s ≥ 2` and `M ≥ 1`, the `M` operational NFE evaluations of `storkTaylorRollout` are
strictly fewer than the `M * s` evaluations of exact `s`-stage `storkExactRollout`
(`fig:stork_pipeline`). -/
theorem stork_nfe_lt_exact {s s' M : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : ButcherTableau s) (T' : ButcherTableau s') (order : TaylorOrder)
    (v v' : ℝ → E → E) (grid : ℕ → ℝ) (hs' : 2 ≤ s') (hM : 1 ≤ M) (xM : E) :
    (∀ [DecidableEq (ℝ × E)],
      (storkTaylorEvalList T order v grid M xM).toFinset.card ≤ M) ∧
      (storkTaylorEvalList T order v grid M xM).length = M ∧
      (storkExactEvalList T' v' grid M xM).length = M * s' ∧
      (storkTaylorEvalList T order v grid M xM).length <
        (storkExactEvalList T' v' grid M xM).length := by
  have hcnt := stork_nfe_count T order v grid (M := M) hM xM
  have hex := storkExactEvalList_length T' v' grid M xM
  have hfin : ∀ [DecidableEq (ℝ × E)],
      (storkTaylorEvalList T order v grid M xM).toFinset.card ≤ M := by
    intro _
    exact (List.toFinset_card_le _).trans_eq hcnt
  exact ⟨hfin, hcnt, hex, by rw [hcnt, hex]; nlinarith⟩

/-! ### Section 4 Comparisons (`s = 1` Taylor Euler Collapse and AB2 Erratum 6) -/

/-- `forwardEulerTableau.taylorStepNonauto` equals `forwardEulerTableau.explicitStepNonauto` and the
forward Euler step `y₀ + h • v t₀ y₀` (no virtual Taylor stages `j ≥ 1` exist for `s = 1`). -/
theorem forwardEulerTableau_taylorStepNonauto_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : ℝ → E → E) (vApprox : Fin 1 → E) (t₀ h : ℝ) (y₀ : E) :
    ButcherTableau.taylorStepNonauto forwardEulerTableau v vApprox t₀ h y₀ =
      forwardEulerTableau.explicitStepNonauto v t₀ h y₀ ∧
      ButcherTableau.taylorStepNonauto forwardEulerTableau v vApprox t₀ h y₀ =
        y₀ + h • v t₀ y₀ := by
  have h1 : ButcherTableau.taylorStepNonauto forwardEulerTableau v vApprox t₀ h y₀ =
      y₀ + h • v t₀ y₀ := by
    simp [ButcherTableau.taylorStepNonauto_apply]
  exact ⟨h1.trans (forwardEulerTableau_explicitStepNonauto_eq v t₀ h y₀).symm, h1⟩

/-- For any explicit, node-consistent, order-`1` `1`-stage Butcher tableau `T : ButcherTableau 1`,
`ButcherTableau.taylorStepNonauto T` collapses to the forward Euler step `y₀ + h • v t₀ y₀`
(`iclr2026_conference.tex:958`). -/
theorem taylorStepNonauto_one_eq_euler {E : Type*} [AddCommGroup E] [Module ℝ E]
    {T : ButcherTableau 1} (hOrd : T.IsOrderOne) (v : ℝ → E → E) (vApprox : Fin 1 → E)
    (t₀ h : ℝ) (y₀ : E) :
    ButcherTableau.taylorStepNonauto T v vApprox t₀ h y₀ = y₀ + h • v t₀ y₀ := by
  have hw : T.weights 0 = 1 := by simpa [ButcherTableau.isOrderOne_iff] using hOrd
  simp [ButcherTableau.taylorStepNonauto_apply, hw]

/-- **Section 4.2 Uniform 2-Step Adams–Bashforth**: on equal backward steps `h_prev = h_curr = h`,
`ab2VarStep` reduces to `x_curr - (3 / 2 * h) • v t_curr x_curr + (1 / 2 * h) • v t_prev x_prev`.
-/
theorem ab2VarStep_uniform {E : Type*} [AddCommGroup E] [Module ℝ E] (v : ℝ → E → E)
    (t_prev t_curr h : ℝ) (x_prev x_curr : E) :
    ab2VarStep v t_prev t_curr h h x_prev x_curr =
      x_curr - ((3 / 2 : ℝ) * h) • v t_curr x_curr + ((1 / 2 : ℝ) * h) • v t_prev x_prev := by
  rw [ab2VarStep_apply]
  by_cases hh : h = 0
  · subst hh; simp
  · have h1 : h ^ 2 / (2 * h) = (1 / 2 : ℝ) * h := by field_simp [hh]
    rw [h1, show (1 / 2 : ℝ) * h + h = (3 / 2 : ℝ) * h by ring]

/-- **Erratum 6 (`iclr2026_conference.tex:971`)**: literal two-step Adams–Bashforth formula
displayed in Appendix D.2: `x_curr - (h / 2) • (f t x_curr + f (t + h) x_prev)`. -/
noncomputable def literalSec4AB2Step {E : Type*} [AddCommGroup E] [Module ℝ E] (f : ℝ → E → E)
    (t h : ℝ) (x_prev x_curr : E) : E :=
  x_curr - (h / 2) • (f t x_curr + f (t + h) x_prev)

/-- Definitional unfolding of `literalSec4AB2Step`. -/
lemma literalSec4AB2Step_def {E : Type*} [AddCommGroup E] [Module ℝ E] (f : ℝ → E → E)
    (t h : ℝ) (x_prev x_curr : E) :
    literalSec4AB2Step f t h x_prev x_curr =
      x_curr - (h / 2) • (f t x_curr + f (t + h) x_prev) := by
  rfl

/-- **Erratum 6 Disproof (`iclr2026_conference.tex:971`)**: on `dx/dt = 2t` (`x(t) = t^2`),
`literalSec4AB2Step` at `t = h` produces `-2 * h^2`, incurring local error `2 * h^2` relative to
`x(0) = 0` and failing second-order accuracy `O(h^3)`, whereas `ab2VarStep` is exact (`= 0`). -/
theorem not_literalSec4AB2_order_two :
    (∀ h : ℝ, literalSec4AB2Step (fun t (_ : ℝ) ↦ 2 * t) h h ((2 * h) ^ 2) (h ^ 2) = -2 * h ^ 2) ∧
    (∀ h : ℝ, ab2VarStep (fun t (_ : ℝ) ↦ 2 * t) (2 * h) h h h ((2 * h) ^ 2) (h ^ 2) = 0) ∧
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Set.Ioc (0 : ℝ) 1,
      |literalSec4AB2Step (fun t (_ : ℝ) ↦ 2 * t) h h ((2 * h) ^ 2) (h ^ 2) - 0| ≤ C * h ^ 3 := by
  have hlit : ∀ h : ℝ,
      literalSec4AB2Step (fun t (_ : ℝ) ↦ 2 * t) h h ((2 * h) ^ 2) (h ^ 2) = -2 * h ^ 2 :=
    fun h ↦ by simp only [literalSec4AB2Step_def, smul_eq_mul]; ring
  have hex : ∀ h : ℝ,
      ab2VarStep (fun t (_ : ℝ) ↦ 2 * t) (2 * h) h h h ((2 * h) ^ 2) (h ^ 2) = 0 :=
    fun h ↦ by rw [ab2VarStep_uniform]; simp only [smul_eq_mul]; ring
  refine ⟨hlit, hex, ?_⟩
  rintro ⟨C, hC, hbd⟩
  let h : ℝ := min 1 (1 / (C + 1))
  have hh_pos : 0 < h := lt_min zero_lt_one (div_pos zero_lt_one (by linarith))
  have hh_le1 : h ≤ 1 := min_le_left _ _
  have hh_leC : h ≤ 1 / (C + 1) := min_le_right _ _
  have hb := hbd h ⟨hh_pos, hh_le1⟩
  rw [hlit, sub_zero, abs_mul, abs_neg, abs_of_pos two_pos, abs_sq] at hb
  have h2_le : 2 ≤ C * h := by
    have hpow : 0 < h ^ 2 := sq_pos_of_pos hh_pos
    nlinarith
  have hCh_lt : C * h < 1 := by
    have hC1 : 0 < C + 1 := by linarith
    calc
      C * h ≤ C * (1 / (C + 1)) := mul_le_mul_of_nonneg_left hh_leC hC
      _ < (C + 1) * (1 / (C + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one C) (div_pos zero_lt_one hC1)
      _ = 1 := mul_one_div_cancel hC1.ne'
  linarith

/-! ### Appendix B Stiff Demo Separation (`fig:app_stiff_demo`) and Stability Region Link -/

/-- Exact rational value `NumericalAnalysis.rkg2StabilityPoly 4 (-2) = 11 / 32`
(`iclr2026_conference.tex:853-858`, `fig:app_stiff_demo`). -/
theorem rkg2StabilityPoly_four_neg_two : NumericalAnalysis.rkg2StabilityPoly 4 (-2) = 11 / 32 := by
  have hw1 : NumericalAnalysis.rkg2W1 4 = 1 / 4 := by
    rw [NumericalAnalysis.rkg2W1_def]; norm_num
  have hc0 : (Polynomial.gegenbauerPoly ℝ (3 / 2 : ℝ) 0).eval (1 / 2) = 1 := by
    simp [Polynomial.gegenbauerPoly_zero]
  have hc1 : (Polynomial.gegenbauerPoly ℝ (3 / 2 : ℝ) 1).eval (1 / 2) = 3 / 2 := by
    simp [Polynomial.gegenbauerPoly_one]; norm_num
  have hc2 : (Polynomial.gegenbauerPoly ℝ (3 / 2 : ℝ) 2).eval (1 / 2) = 3 / 8 := by
    have hrec := Polynomial.eval_gegenbauerPoly_recurrence ℝ (3 / 2 : ℝ) 0 (1 / 2)
    rw [hc0, hc1] at hrec; norm_num at hrec; linarith
  have hc3 : (Polynomial.gegenbauerPoly ℝ (3 / 2 : ℝ) 3).eval (1 / 2) = -25 / 16 := by
    have hrec := Polynomial.eval_gegenbauerPoly_recurrence ℝ (3 / 2 : ℝ) 1 (1 / 2)
    rw [hc1, hc2] at hrec; norm_num at hrec; linarith
  have hc4 : (Polynomial.gegenbauerPoly ℝ (3 / 2 : ℝ) 4).eval (1 / 2) = -285 / 128 := by
    have hrec := Polynomial.eval_gegenbauerPoly_recurrence ℝ (3 / 2 : ℝ) 2 (1 / 2)
    rw [hc2, hc3] at hrec; norm_num at hrec; linarith
  have hb4 : NumericalAnalysis.rkg2B 4 = 4 / 105 := by
    rw [NumericalAnalysis.rkg2B_of_two_le (by decide)]; norm_num
  have ha4 : NumericalAnalysis.rkg2A 4 = 3 / 7 := by
    rw [NumericalAnalysis.rkg2A_def, hb4]; norm_num
  rw [NumericalAnalysis.rkg2StabilityPoly_def, NumericalAnalysis.rkg2StagePoly_def, ha4, hb4, hw1,
    show (1 : ℝ) + (1 / 4) * (-2) = 1 / 2 by norm_num, hc4]
  norm_num

/-- **Figure `fig:app_stiff_demo` (`iclr2026_conference.tex:844-858`)**: on `dx/dt = -20 * x`,
`x(0) = 1`, with step `h = 1 / 10` (`10` steps on `[0, 1]`):
1. Forward Euler oscillates as `(-1)^k` and Heun stays constant at `1`, so both incur error at
   least `1 - exp (-2)` for every `1 ≤ k`.
2. `4`-stage RKG2 (`STORK-2` without Taylor) decays monotonically as `(11 / 32)^k`, staying
   strictly above `stiffDecaySol (k / 10)` with error strictly `< (11 / 32)^k` for `1 ≤ k` and
   `< 1 / 20000` at `k = 10` (`t = 1`). -/
theorem fig_stiff_demo_separation (k : ℕ) :
    (forwardEulerStep (fun x : ℝ ↦ -20 * x) (1 / 10))^[k] 1 = (-1 : ℝ) ^ k ∧
      (heunStep (fun x : ℝ ↦ -20 * x) (1 / 10))^[k] 1 = 1 ∧
      (fun y : ℝ ↦ NumericalAnalysis.rkg2Step 4 (fun _ x ↦ -20 * x) 0 (1 / 10) y)^[k] 1 =
        (11 / 32 : ℝ) ^ k ∧
      (0 < (11 / 32 : ℝ) ^ k ∧ (11 / 32 : ℝ) ^ (k + 1) < (11 / 32 : ℝ) ^ k) ∧
      (0 < stiffDecaySol ((k : ℝ) / 10) ∧
        stiffDecaySol ((k : ℝ) / 10) ≤ (11 / 32 : ℝ) ^ k ∧
        (1 ≤ k →
          stiffDecaySol ((k : ℝ) / 10) < (11 / 32 : ℝ) ^ k ∧
          |(11 / 32 : ℝ) ^ k - stiffDecaySol ((k : ℝ) / 10)| < (11 / 32 : ℝ) ^ k ∧
          1 - Real.exp (-2) ≤
            |(forwardEulerStep (fun x : ℝ ↦ -20 * x) (1 / 10))^[k] 1 -
              stiffDecaySol ((k : ℝ) / 10)| ∧
          1 - Real.exp (-2) ≤
            |(heunStep (fun x : ℝ ↦ -20 * x) (1 / 10))^[k] 1 -
              stiffDecaySol ((k : ℝ) / 10)|)) ∧
      |(11 / 32 : ℝ) ^ 10 - stiffDecaySol ((10 : ℝ) / 10)| < 1 / 20000 := by
  have heul : ∀ y : ℝ, forwardEulerStep (fun x : ℝ ↦ -20 * x) (1 / 10) y = -1 * y := fun y ↦ by
    simp only [forwardEulerStep_apply, smul_eq_mul]; ring
  have hheun : ∀ y : ℝ, heunStep (fun x : ℝ ↦ -20 * x) (1 / 10) y = 1 * y := fun y ↦ by
    simp only [heunStep_apply, smul_eq_mul]; ring
  have hrkg : ∀ y : ℝ,
      NumericalAnalysis.rkg2Step 4 (fun _ (x : ℝ) ↦ -20 * x) 0 (1 / 10) y = (11 / 32 : ℝ) * y :=
    fun y ↦ by
      have hlin := NumericalAnalysis.rkg2Step_linear_eq 4 (0 : ℝ) (1 / 10 : ℝ) (-20 : ℝ) y
      simp only [smul_eq_mul] at hlin
      rw [hlin, show (1 / 10 : ℝ) * (-20 : ℝ) = -2 by norm_num, rkg2StabilityPoly_four_neg_two]
  have hpow : ∀ (g : ℝ → ℝ) (c : ℝ), (∀ y, g y = c * y) → ∀ n : ℕ, g^[n] 1 = c ^ n := by
    intro g c hg n
    induction n with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', ih, hg]; ring
  have hfe : (forwardEulerStep (fun x : ℝ ↦ -20 * x) (1 / 10))^[k] 1 = (-1 : ℝ) ^ k :=
    hpow _ (-1) heul k
  have hhn : (heunStep (fun x : ℝ ↦ -20 * x) (1 / 10))^[k] 1 = 1 :=
    (hpow _ 1 hheun k).trans (one_pow k)
  have hrk :
      (fun y : ℝ ↦ NumericalAnalysis.rkg2Step 4 (fun _ x ↦ -20 * x) 0 (1 / 10) y)^[k] 1 =
        (11 / 32 : ℝ) ^ k :=
    hpow _ (11 / 32) hrkg k
  have hexp1 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hexp2 : (4 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have hexp_neg2_lt : Real.exp (-2) < 11 / 32 := by
    rw [Real.exp_neg, inv_lt_comm₀ (by positivity) (by positivity)]
    linarith
  have hexp_neg2_pos : 0 < Real.exp (-2) := Real.exp_pos (-2)
  have hsol_eq : ∀ n : ℕ, stiffDecaySol ((n : ℝ) / 10) = Real.exp (-2) ^ n := fun n ↦ by
    rw [stiffDecaySol_def, show -20 * ((n : ℝ) / 10) = (n : ℝ) * (-2) by ring, Real.exp_nat_mul]
  have h10_sol_pos : 0 < stiffDecaySol ((10 : ℝ) / 10) := by
    rw [stiffDecaySol_def]; exact Real.exp_pos _
  have h10_sol_lt : stiffDecaySol ((10 : ℝ) / 10) < (11 / 32 : ℝ) ^ 10 := by
    rw [show ((10 : ℝ) / 10) = ((10 : ℕ) : ℝ) / 10 by norm_num, hsol_eq 10]
    exact pow_lt_pow_left₀ hexp_neg2_lt hexp_neg2_pos.le (by decide)
  have h10_err : |(11 / 32 : ℝ) ^ 10 - stiffDecaySol ((10 : ℝ) / 10)| < 1 / 20000 := by
    rw [abs_of_pos (sub_pos.mpr h10_sol_lt)]
    have hpow10 : (11 / 32 : ℝ) ^ 10 < 1 / 20000 := by norm_num
    linarith
  refine ⟨hfe, hhn, hrk, ⟨pow_pos (by norm_num) k, ?_⟩, ?_, h10_err⟩
  · rw [pow_succ']
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 11 / 32) k]
  · refine ⟨?_, ?_, fun hk1 ↦ ?_⟩
    · rw [stiffDecaySol_def]; exact Real.exp_pos _
    · rw [hsol_eq]
      exact pow_le_pow_left₀ hexp_neg2_pos.le hexp_neg2_lt.le k
    · have hk_lt : stiffDecaySol ((k : ℝ) / 10) < (11 / 32 : ℝ) ^ k := by
        rw [hsol_eq]
        exact pow_lt_pow_left₀ hexp_neg2_lt hexp_neg2_pos.le (by omega)
      have hk_pos : 0 < stiffDecaySol ((k : ℝ) / 10) := by
        rw [stiffDecaySol_def]; exact Real.exp_pos _
      have hrkg_err : |(11 / 32 : ℝ) ^ k - stiffDecaySol ((k : ℝ) / 10)| < (11 / 32 : ℝ) ^ k := by
        rw [abs_of_pos (sub_pos.mpr hk_lt)]
        linarith
      have hsol_le_exp2 : stiffDecaySol ((k : ℝ) / 10) ≤ Real.exp (-2) := by
        rw [hsol_eq]
        exact (pow_le_pow_of_le_one hexp_neg2_pos.le
          (hexp_neg2_lt.le.trans (by norm_num)) hk1).trans_eq (pow_one _)
      have hsol_lt1 : stiffDecaySol ((k : ℝ) / 10) < 1 :=
        hsol_le_exp2.trans_lt (hexp_neg2_lt.trans (by norm_num))
      have hheun_err : 1 - Real.exp (-2) ≤
          |(heunStep (fun x : ℝ ↦ -20 * x) (1 / 10))^[k] 1 - stiffDecaySol ((k : ℝ) / 10)| := by
        rw [hhn, abs_of_pos (sub_pos.mpr hsol_lt1)]
        linarith
      have heul_err : 1 - Real.exp (-2) ≤
          |(forwardEulerStep (fun x : ℝ ↦ -20 * x) (1 / 10))^[k] 1 -
            stiffDecaySol ((k : ℝ) / 10)| := by
        rw [hfe]
        rcases Nat.even_or_odd k with hev | hod
        · rw [hev.neg_one_pow, abs_of_pos (sub_pos.mpr hsol_lt1)]
          linarith
        · rw [hod.neg_one_pow, show (-1 : ℝ) - stiffDecaySol ((k : ℝ) / 10) =
            -(1 + stiffDecaySol ((k : ℝ) / 10)) by ring, abs_neg,
            abs_of_pos (by linarith)]
          linarith [hexp_neg2_pos]
      exact ⟨hk_lt, hrkg_err, heul_err, hheun_err⟩

/-- Complex extension of the `s`-stage RKG2 stability polynomial
`R_s(z) = a_s + b_s C_s^{(3/2)}(1 + w₁ z)`. -/
noncomputable def rkg2StabilityPolyComplex (s : ℕ) (z : ℂ) : ℂ :=
  (NumericalAnalysis.rkg2A s : ℂ) + (NumericalAnalysis.rkg2B s : ℂ) *
    (Polynomial.gegenbauerPoly ℂ (3 / 2 : ℂ) s).eval (1 + (NumericalAnalysis.rkg2W1 s : ℂ) * z)

/-- Definitional unfolding of `rkg2StabilityPolyComplex`. -/
lemma rkg2StabilityPolyComplex_def (s : ℕ) (z : ℂ) :
    rkg2StabilityPolyComplex s z =
      (NumericalAnalysis.rkg2A s : ℂ) + (NumericalAnalysis.rkg2B s : ℂ) *
        (Polynomial.gegenbauerPoly ℂ (3 / 2 : ℂ) s).eval
          (1 + (NumericalAnalysis.rkg2W1 s : ℂ) * z) := by
  rfl

/-- Agreement of `rkg2StabilityPolyComplex` on real inputs `z : ℝ` with
`NumericalAnalysis.rkg2StabilityPoly`. -/
@[simp, grind =]
theorem rkg2StabilityPolyComplex_ofReal (s : ℕ) (z : ℝ) :
    rkg2StabilityPolyComplex s (z : ℂ) = (NumericalAnalysis.rkg2StabilityPoly s z : ℂ) := by
  have hmap : (Polynomial.gegenbauerPoly ℝ (3 / 2 : ℝ) s).map Complex.ofRealHom =
      Polynomial.gegenbauerPoly ℂ (3 / 2 : ℂ) s := by
    simp [show (Complex.ofRealHom (3 / 2 : ℝ)) = (3 / 2 : ℂ) by norm_num]
  rw [rkg2StabilityPolyComplex_def, NumericalAnalysis.rkg2StabilityPoly_def,
    NumericalAnalysis.rkg2StagePoly_def, ← hmap]
  have harg : (1 : ℂ) + (NumericalAnalysis.rkg2W1 s : ℂ) * (z : ℂ) =
      Complex.ofRealHom (1 + NumericalAnalysis.rkg2W1 s * z) := by
    simp
  rw [harg, Polynomial.eval_map_apply]
  push_cast
  rfl

/-- **Figure `fig:region_of_abs` (`iclr2026_conference.tex:877-890`)**: for every `s ≥ 2`, the
entire real quadratic stability interval `[-ℓ_s, 0]` (`ℓ_s = (s + 4)(s - 1)/3`) embeds into
`Dahlquist.stabilityRegion (rkg2StabilityPolyComplex s)`, and at `s = 4` contains `(-8 : ℂ)` which
lies strictly outside Euler's stability region `Metric.closedBall (-1 : ℂ) 1`. -/
theorem rkg2StabilityPoly_mem_stabilityRegion {s : ℕ} (hs : 2 ≤ s) {z : ℝ}
    (hz : z ∈ Set.Icc (-NumericalAnalysis.rkg2StabilityLimit s) 0) :
    (z : ℂ) ∈ Dahlquist.stabilityRegion (rkg2StabilityPolyComplex s) ∧
      (-8 : ℂ) ∈ Dahlquist.stabilityRegion (rkg2StabilityPolyComplex 4) ∧
      (-8 : ℂ) ∉ Dahlquist.stabilityRegion (fun w : ℂ ↦ 1 + w) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Dahlquist.mem_stabilityRegion_iff, rkg2StabilityPolyComplex_ofReal, Complex.norm_real,
      Real.norm_eq_abs]
    exact NumericalAnalysis.abs_rkg2StabilityPoly_le_one hs hz
  · rw [show (-8 : ℂ) = ((-8 : ℝ) : ℂ) by norm_num, Dahlquist.mem_stabilityRegion_iff,
      rkg2StabilityPolyComplex_ofReal, Complex.norm_real, Real.norm_eq_abs]
    refine NumericalAnalysis.abs_rkg2StabilityPoly_le_one (by decide : 2 ≤ 4) ?_
    rw [NumericalAnalysis.rkg2StabilityLimit_def]; norm_num
  · rw [Dahlquist.mem_stabilityRegion_iff, show (1 : ℂ) + (-8 : ℂ) = ((-7 : ℝ) : ℂ) by norm_num,
      Complex.norm_real, Real.norm_eq_abs]
    norm_num

end Papers.arxiv_2505_24210
