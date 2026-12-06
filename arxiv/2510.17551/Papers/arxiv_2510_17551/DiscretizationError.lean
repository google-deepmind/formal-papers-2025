module

/-
  Source paper attribution (adapted work):
  Adapted (AI-generated Lean 4 formalization) from: Benjamin Marsh, "The Algorithmic Geometry of
  Decompression Schedules",
  arXiv:2510.17551 (v1), https://arxiv.org/abs/2510.17551.
  Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
  https://creativecommons.org/licenses/by/4.0/legalcode).
  Modifications: mathematical statements and proofs translated and formalized in Lean 4;
  no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2510_17551.Model
public import Papers.arxiv_2510_17551.MarkovObstruction
public import Papers.arxiv_2510_17551.ProductGridDP
public import Papers.arxiv_2510_17551.BangBangAndGrid
public import Papers.arxiv_2510_17551.NumericsAndFPTAS

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A-Priori Dwell, Tissue, and Risk Discretisation Error Bounds

Section 7 (`thm:apriori`, parts (b)–(d) and combined scalarised/capped bounds, `main.tex:1563–1608`)
of Benjamin Marsh, *The Algorithmic Geometry of Decompression Schedules* (`arXiv:2510.17551`),
under standard Lean axioms.

## Main declarations

* `stagedHoldTransitFlow`, `stagedHoldTransitRisk`, `stagedDwellDuration`, `stagedDwellTotalRisk`,
  `MenuInstance.plan_eq_stagedDwell`, `apriori_dwell_quantisation`: a-priori dwell quantisation
  time and risk bounds `L_dwell * ∑ |τ_j - τ_j^*| ≤ L_dwell * m * δ` (`thm:apriori`, part (b)).
* `roundedStepSeq`, `roundedStepPathRisk`, `roundedStepSeq_l1_le`, `apriori_tissue_quantisation`,
  `nearestCell_can_understate_risk`: `ℓ₁` tissue rounding accumulation `C_P * E * δ_P` and concrete
  witness that nearest-cell rounding can understate risk (`thm:apriori`, part (c)).
* `downwardRiskBin`, `downwardRiskBin_le`, `lt_downwardRiskBin_add`, `apriori_risk_discretisation`,
  `apriori_risk_discretisation_eps`: downward per-arc risk rounding `R < ρ + E * Δr`
  (`thm:apriori`, part (d)).
* `apriori_scalarised_and_bicriteria`: combined scalarised suboptimality bound
  `J_λ(π̂) - J_λ(π^*) ≤ C_1 Δz + C_2 m δ + λ C_P E δ_P` and capped bicriteria bound
  `R(π̂) ≤ ρ + O(Δz + m δ + E δ_P + E Δr)` (`thm:apriori`).

## Source correspondence

* `main.tex`: Section 7, lines 1563–1608 (`thm:apriori`).
-/

public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2510_17551

/-! ## A-Priori Dwell, Tissue, and Risk Discretisation (`thm:apriori` Parts (b)–(d)) -/

section AprioriParts

variable {G : Type*}

/-- Single-stage hold-plus-transit tissue map on fixed stop depths `z` and gases `(gHold, gTrans)`
for continuous dwell vector `τ`. -/
noncomputable def stagedHoldTransitFlow (m : DecompressionModel G) {mStops : ℕ}
    (z : Fin (mStops + 1) → ℝ) (gHold gTrans : Fin mStops → G) (τ : Fin mStops → ℝ)
    (j : Fin mStops) (P : EuclideanSpace ℝ (Fin m.n)) : EuclideanSpace ℝ (Fin m.n) :=
  m.transitFlow (z j.castSucc) (z j.succ) (gTrans j)
    (m.holdFlow (z j.castSucc) (gHold j) (τ j) P)

/-- Definitional equality for `stagedHoldTransitFlow`. -/
theorem stagedHoldTransitFlow_def (m : DecompressionModel G) {mStops : ℕ}
    (z : Fin (mStops + 1) → ℝ) (gHold gTrans : Fin mStops → G) (τ : Fin mStops → ℝ)
    (j : Fin mStops) (P : EuclideanSpace ℝ (Fin m.n)) :
    stagedHoldTransitFlow m z gHold gTrans τ j P =
      m.transitFlow (z j.castSucc) (z j.succ) (gTrans j)
        (m.holdFlow (z j.castSucc) (gHold j) (τ j) P) := by rfl

/-- Single-stage hold-plus-transit running risk on fixed stop depths `z` and gases. -/
noncomputable def stagedHoldTransitRisk (m : DecompressionModel G) {mStops : ℕ}
    (z : Fin (mStops + 1) → ℝ) (gHold gTrans : Fin mStops → G) (τ : Fin mStops → ℝ)
    (j : Fin mStops) (P : EuclideanSpace ℝ (Fin m.n)) : ℝ :=
  m.holdRunningRisk (z j.castSucc) (gHold j) (τ j) P +
    m.transitRunningRisk (z j.castSucc) (z j.succ) (gTrans j)
      (m.holdFlow (z j.castSucc) (gHold j) (τ j) P)

/-- Definitional equality for `stagedHoldTransitRisk`. -/
theorem stagedHoldTransitRisk_def (m : DecompressionModel G) {mStops : ℕ}
    (z : Fin (mStops + 1) → ℝ) (gHold gTrans : Fin mStops → G) (τ : Fin mStops → ℝ)
    (j : Fin mStops) (P : EuclideanSpace ℝ (Fin m.n)) :
    stagedHoldTransitRisk m z gHold gTrans τ j P =
      m.holdRunningRisk (z j.castSucc) (gHold j) (τ j) P +
        m.transitRunningRisk (z j.castSucc) (z j.succ) (gTrans j)
          (m.holdFlow (z j.castSucc) (gHold j) (τ j) P) := by rfl

/-- Total schedule duration `(∑ j, τ_j) + z_start / ż_max` for dwell vector `τ`. -/
noncomputable def stagedDwellDuration (m : DecompressionModel G) {mStops : ℕ}
    (τ : Fin mStops → ℝ) : ℝ :=
  (∑ j : Fin mStops, τ j) + m.zStart / m.zDotMax

/-- Definitional equality for `stagedDwellDuration`. -/
theorem stagedDwellDuration_def (m : DecompressionModel G) {mStops : ℕ} (τ : Fin mStops → ℝ) :
    stagedDwellDuration m τ = (∑ j : Fin mStops, τ j) + m.zStart / m.zDotMax := by rfl

/-- Exact continuous risk `R(τ)` of dwell vector `τ` on `(z, gHold, gTrans)`. -/
noncomputable def stagedDwellTotalRisk (m : DecompressionModel G) {mStops : ℕ}
    (z : Fin (mStops + 1) → ℝ) (gHold gTrans : Fin mStops → G) (τ : Fin mStops → ℝ) : ℝ :=
  exactPathRisk (stagedHoldTransitFlow m z gHold gTrans τ)
    (stagedHoldTransitRisk m z gHold gTrans τ) m.psi m.pInit

/-- Definitional equality for `stagedDwellTotalRisk`. -/
theorem stagedDwellTotalRisk_def (m : DecompressionModel G) {mStops : ℕ}
    (z : Fin (mStops + 1) → ℝ) (gHold gTrans : Fin mStops → G) (τ : Fin mStops → ℝ) :
    stagedDwellTotalRisk m z gHold gTrans τ =
      exactPathRisk (stagedHoldTransitFlow m z gHold gTrans τ)
        (stagedHoldTransitRisk m z gHold gTrans τ) m.psi m.pInit := by rfl

private lemma sum_transitDuration_eq (m : DecompressionModel G) {M : ℕ}
    (z : Fin (M + 1) → ℝ) :
    ∑ j : Fin M, m.transitDuration (z j.castSucc) (z j.succ) =
      (z 0 - z (Fin.last M)) / m.zDotMax := by
  induction M with
  | zero => simp [Fin.last]
  | succ M ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun k => z k.castSucc)
    simp only [Fin.castSucc_zero] at hprev
    have hcongr : ∑ i : Fin M, m.transitDuration (z i.castSucc.castSucc) (z i.castSucc.succ) =
        ∑ j : Fin M, m.transitDuration (z j.castSucc.castSucc) (z j.succ.castSucc) :=
      Finset.sum_congr rfl fun _ _ => by congr 2
    rw [hcongr, hprev, m.transitDuration_def]
    change (z 0 - z (Fin.castSucc (Fin.last M))) / m.zDotMax +
      (z (Fin.castSucc (Fin.last M)) - z (Fin.succ (Fin.last M))) / m.zDotMax =
      (z 0 - z (Fin.last (M + 1))) / m.zDotMax
    rw [Fin.succ_last]; ring

/-- Any `MenuInstance` plan `π` has duration and exact risk equal to `stagedDwellDuration` and
`stagedDwellTotalRisk`. -/
theorem MenuInstance.plan_eq_stagedDwell {m : DecompressionModel G} (mi : MenuInstance m)
    (π : MenuPlan mi) :
    mi.planDuration π = stagedDwellDuration m (fun j => mi.dwellMenu j (π j).2) ∧
    mi.planExactRisk π = stagedDwellTotalRisk m mi.z (fun j => mi.gasMenu j (π j).1)
      mi.transitGas (fun j => mi.dwellMenu j (π j).2) := by
  refine ⟨?_, by rfl⟩
  rw [mi.planDuration_def, stagedDwellDuration_def]
  simp only [mi.layerDuration_def, Finset.sum_add_distrib, sum_transitDuration_eq, mi.hz_start]
  have hend : mi.z (Fin.last mi.mDepths) = 0 := mi.hz_end
  rw [hend, sub_zero]

/-- **A-priori dwell quantisation (`thm:apriori`, part (b))**: there is `L_dwell > 0` depending
only on model parameters and `Tmax` over `reachablePressureBox m` such that replacing optimal dwells
`τStar` by menu values `τ` changes duration by at most `∑ |τ_j - τ_j^*| ≤ m * δ` and total risk by
at most `L_dwell * ∑ |τ_j - τ_j^*| ≤ L_dwell * m * δ`. -/
theorem apriori_dwell_quantisation (m : DecompressionModel G) {Tmax : ℝ} (hTmax : 0 ≤ Tmax) :
    ∃ L_dwell : ℝ, 0 < L_dwell ∧
      ∀ (mStops : ℕ) (z : Fin (mStops + 1) → ℝ) (gHold gTrans : Fin mStops → G)
        (τ τStar : Fin mStops → ℝ),
        (∀ k, z k ∈ Set.Icc 0 m.zMax) →
        (∀ j : Fin mStops, z j.succ ≤ z j.castSucc) →
        z 0 = m.zStart → z (Fin.last mStops) = 0 →
        (∀ j, 0 ≤ τ j) → (∀ j, 0 ≤ τStar j) →
        stagedDwellDuration m τStar ≤ Tmax →
        |stagedDwellDuration m τ - stagedDwellDuration m τStar| ≤
          ∑ j : Fin mStops, |τ j - τStar j| ∧
        |stagedDwellTotalRisk m z gHold gTrans τ - stagedDwellTotalRisk m z gHold gTrans τStar| ≤
          L_dwell * ∑ j : Fin mStops, |τ j - τStar j| ∧
        ∀ {δ : ℝ}, (∀ j, |τ j - τStar j| ≤ δ) →
          |stagedDwellDuration m τ - stagedDwellDuration m τStar| ≤ (mStops : ℝ) * δ ∧
          |stagedDwellTotalRisk m z gHold gTrans τ -
              stagedDwellTotalRisk m z gHold gTrans τStar| ≤
            L_dwell * (mStops : ℝ) * δ := by
  obtain ⟨_, Lr, _, hLr_nn, hLr_box, _⟩ := exists_runningPenalty_lipschitz_box m
  obtain ⟨Lpsi, hLpsi_nn, hLpsi_box⟩ := exists_psi_lipschitz_box m
  have hLr : ∀ z ∈ Set.Icc 0 m.zMax, ∀ P ∈ ODE.boxCube (Fin m.n) 0 (pBar m),
      ∀ Q ∈ ODE.boxCube (Fin m.n) 0 (pBar m),
      |m.runningPenalty z P - m.runningPenalty z Q| ≤ Lr * ∑ i : Fin m.n, |P i - Q i| := by
    simpa only [reachablePressureBox_def] using hLr_box
  have hLpsi : ∀ P ∈ ODE.boxCube (Fin m.n) 0 (pBar m), ∀ Q ∈ ODE.boxCube (Fin m.n) 0 (pBar m),
      |m.psi P - m.psi Q| ≤ Lpsi * ∑ i : Fin m.n, |P i - Q i| := by
    simpa only [reachablePressureBox_def] using hLpsi_box
  have hq_le : qMax m ≤ pBar m := by rw [pBar_def]; exact le_max_right _ _
  have hpBar_nn : 0 ≤ pBar m := (qMax_nonneg m).trans hq_le
  have hpInit_box : m.pInit ∈ ODE.boxCube (Fin m.n) 0 (pBar m) := by
    rw [ODE.mem_boxCube_iff]; intro i
    refine ⟨m.hpInit_nonneg i, ?_⟩
    rw [pBar_def]
    exact (le_ciSup (Set.finite_range m.pInit).bddAbove i).trans (le_max_left _ _)
  let Kflow : ℝ := (∑ i : Fin m.n, m.rateConst i) * (pBar m + qMax m)
  have hKflow_nn : 0 ≤ Kflow := mul_nonneg (Finset.sum_nonneg fun i _ => (m.rateConst_pos i).le)
    (add_nonneg hpBar_nn (qMax_nonneg m))
  have hrBar_nn : 0 ≤ boxRBar m (pBar m) := by
    rw [boxRBar_def]
    exact Finset.sum_nonneg fun i _ => m.hphi_nonneg i _ (div_nonneg hpBar_nn (m.ha_pos i).le)
  let L_dwell : ℝ := boxRBar m (pBar m) + (Lr * Tmax + Lpsi) * Kflow + 1
  have hL_pos : 0 < L_dwell := by positivity
  refine ⟨L_dwell, hL_pos,
    fun mStops z gHold gTrans τ τStar hz_rng hz_anti hz0 hzM hτ hτS hT_le => ?_⟩
  have hdur_diff : |stagedDwellDuration m τ - stagedDwellDuration m τStar| ≤
      ∑ j : Fin mStops, |τ j - τStar j| := by
    rw [stagedDwellDuration_def, stagedDwellDuration_def, add_sub_add_right_eq_sub,
      ← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ Finset.univ
  let F1 := stagedHoldTransitFlow m z gHold gTrans τ
  let F2 := stagedHoldTransitFlow m z gHold gTrans τStar
  have hmem : ∀ (u : Fin mStops → ℝ), (∀ j, 0 ≤ u j) → ∀ k ≤ mStops,
      exactSeq (stagedHoldTransitFlow m z gHold gTrans u) m.pInit k ∈
        ODE.boxCube (Fin m.n) 0 (pBar m) := by
    intro u hu k
    induction k with
    | zero => intro _; exact hpInit_box
    | succ k ih =>
      intro hk; have hk_lt : k < mStops := hk
      rw [exactSeq_succ _ _ hk_lt, stagedHoldTransitFlow_def]
      exact transitFlow_mem_boxCube hq_le (hz_rng ⟨k + 1, Nat.succ_lt_succ hk_lt⟩).1
        (hz_anti ⟨k, hk_lt⟩) (hz_rng ⟨k, Nat.lt_succ_of_lt hk_lt⟩).2 (gTrans ⟨k, hk_lt⟩)
        (holdFlow_mem_boxCube hq_le (hz_rng ⟨k, Nat.lt_succ_of_lt hk_lt⟩) (gHold ⟨k, hk_lt⟩)
          (hu ⟨k, hk_lt⟩) (ih hk_lt.le))
  have hstate_err : ∀ k ≤ mStops,
      ∑ i : Fin m.n, |exactSeq F1 m.pInit k i - exactSeq F2 m.pInit k i| ≤
        Kflow * ∑ j : Fin mStops, if j.1 < k then |τ j - τStar j| else 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      change ∑ i : Fin m.n, |m.pInit i - m.pInit i| ≤ _
      simp
    | succ k ih =>
      intro hk; have hk_lt : k < mStops := hk
      let j : Fin mStops := ⟨k, hk_lt⟩
      let P1 := exactSeq F1 m.pInit k
      let P2 := exactSeq F2 m.pInit k
      have hP2 := hmem τStar hτS k hk_lt.le
      rw [exactSeq_succ _ _ hk_lt, exactSeq_succ _ _ hk_lt, sum_lt_succ _ hk_lt, mul_add]
      have htr := m.transitFlow_l1_nonexpansive (hz_anti j) (gTrans j)
        (m.holdFlow (z j.castSucc) (gHold j) (τ j) P1)
        (m.holdFlow (z j.castSucc) (gHold j) (τStar j) P2)
      have hhold_tri : ∑ i : Fin m.n,
          |m.holdFlow (z j.castSucc) (gHold j) (τ j) P1 i -
            m.holdFlow (z j.castSucc) (gHold j) (τStar j) P2 i| ≤
          ∑ i : Fin m.n,
            |m.holdFlow (z j.castSucc) (gHold j) (τ j) P1 i -
              m.holdFlow (z j.castSucc) (gHold j) (τ j) P2 i| +
          ∑ i : Fin m.n,
            |m.holdFlow (z j.castSucc) (gHold j) (τ j) P2 i -
              m.holdFlow (z j.castSucc) (gHold j) (τStar j) P2 i| := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun _ _ => abs_sub_le _ _ _
      have hh1 := m.holdFlow_l1_nonexpansive (z j.castSucc) (gHold j) (hτ j) P1 P2
      have hh2 := holdFlow_sub_l1_time_le hpBar_nn (hz_rng j.castSucc) (gHold j)
        (hτ j) (hτS j) hP2
      exact htr.trans (hhold_tri.trans (add_le_add (hh1.trans (ih hk_lt.le)) hh2))
  let Dsum : ℝ := ∑ j : Fin mStops, |τ j - τStar j|
  have hDsum_nn : 0 ≤ Dsum := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hpref_le_Dsum : ∀ k : ℕ,
      (∑ j : Fin mStops, if j.1 < k then |τ j - τStar j| else 0) ≤ Dsum :=
    fun k => Finset.sum_le_sum fun j _ => by split_ifs <;> [exact le_rfl; exact abs_nonneg _]
  have hstate_all : ∀ k ≤ mStops,
      ∑ i : Fin m.n, |exactSeq F1 m.pInit k i - exactSeq F2 m.pInit k i| ≤ Kflow * Dsum :=
    fun k hk => (hstate_err k hk).trans (mul_le_mul_of_nonneg_left (hpref_le_Dsum k) hKflow_nn)
  have hstage_err : ∀ j : Fin mStops,
      |stagedHoldTransitRisk m z gHold gTrans τ j (exactSeq F1 m.pInit j.1) -
        stagedHoldTransitRisk m z gHold gTrans τStar j (exactSeq F2 m.pInit j.1)| ≤
      Lr * (τStar j + m.transitDuration (z j.castSucc) (z j.succ)) * (Kflow * Dsum) +
        boxRBar m (pBar m) * |τ j - τStar j| := by
    intro j
    let P1 := exactSeq F1 m.pInit j.1
    let P2 := exactSeq F2 m.pInit j.1
    have hP1 := hmem τ hτ j.1 j.2.le
    have hP2 := hmem τStar hτS j.1 j.2.le
    have hh_r := holdRunningRisk_sub_le hq_le hLr_nn hLr (hz_rng j.castSucc) (gHold j)
      (hτ j) (hτS j) hP1 hP2
    have hh_r' : |m.holdRunningRisk (z j.castSucc) (gHold j) (τ j) P1 -
        m.holdRunningRisk (z j.castSucc) (gHold j) (τStar j) P2| ≤
        Lr * τStar j * (Kflow * Dsum) + boxRBar m (pBar m) * |τ j - τStar j| := by
      refine hh_r.trans (add_le_add ?_ le_rfl)
      exact (mul_le_mul_of_nonneg_left (hstate_all j.1 j.2.le)
        (mul_nonneg hLr_nn (le_min (hτ j) (hτS j)))).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) hLr_nn)
          (mul_nonneg hKflow_nn hDsum_nn))
    let Q1 := m.holdFlow (z j.castSucc) (gHold j) (τ j) P1
    let Q2 := m.holdFlow (z j.castSucc) (gHold j) (τStar j) P2
    have hQ1 := holdFlow_mem_boxCube hq_le (hz_rng j.castSucc) (gHold j) (hτ j) hP1
    have hQ2 := holdFlow_mem_boxCube hq_le (hz_rng j.castSucc) (gHold j) (hτS j) hP2
    have hQ_err : ∑ i : Fin m.n, |Q1 i - Q2 i| ≤ Kflow * Dsum := by
      have htri : ∑ i : Fin m.n, |Q1 i - Q2 i| ≤
          ∑ i : Fin m.n, |Q1 i - m.holdFlow (z j.castSucc) (gHold j) (τ j) P2 i| +
          ∑ i : Fin m.n, |m.holdFlow (z j.castSucc) (gHold j) (τ j) P2 i - Q2 i| := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun _ _ => abs_sub_le _ _ _
      have h1 := (m.holdFlow_l1_nonexpansive (z j.castSucc) (gHold j) (hτ j) P1 P2).trans
        (hstate_err j.1 j.2.le)
      have h2 := holdFlow_sub_l1_time_le hpBar_nn (hz_rng j.castSucc) (gHold j)
        (hτ j) (hτS j) hP2
      have hstep : Kflow * (∑ l : Fin mStops, if l.1 < j.1 then |τ l - τStar l| else 0) +
          Kflow * |τ j - τStar j| =
          Kflow * ∑ l : Fin mStops, if l.1 < j.1 + 1 then |τ l - τStar l| else 0 := by
        rw [← mul_add, ← sum_lt_succ (fun l => |τ l - τStar l|) j.2]
      exact htri.trans ((add_le_add h1 h2).trans
        (hstep ▸ mul_le_mul_of_nonneg_left (hpref_le_Dsum (j.1 + 1)) hKflow_nn))
    have ht_r := (transitRunningRisk_sub_le hq_le hLr_nn hLr (hz_rng j.succ).1 (hz_anti j)
      (hz_rng j.castSucc).2 (gTrans j) hQ1 hQ2).trans
      (mul_le_mul_of_nonneg_left hQ_err
        (mul_nonneg hLr_nn (div_nonneg (sub_nonneg.mpr (hz_anti j)) m.hzDotMax.le)))
    rw [stagedHoldTransitRisk_def, stagedHoldTransitRisk_def, add_sub_add_comm]
    refine (abs_add_le _ _).trans ((add_le_add hh_r' ht_r).trans (le_of_eq ?_))
    ring
  have hsum_dur : ∑ j : Fin mStops, (τStar j + m.transitDuration (z j.castSucc) (z j.succ)) =
      stagedDwellDuration m τStar := by
    rw [Finset.sum_add_distrib, sum_transitDuration_eq, hz0, hzM, sub_zero, stagedDwellDuration_def]
  have hrun_tot : |(∑ j : Fin mStops, stagedHoldTransitRisk m z gHold gTrans τ j
        (exactSeq F1 m.pInit j.1)) -
      (∑ j : Fin mStops, stagedHoldTransitRisk m z gHold gTrans τStar j
        (exactSeq F2 m.pInit j.1))| ≤
      (boxRBar m (pBar m) + Lr * Tmax * Kflow) * Dsum := by
    rw [← Finset.sum_sub_distrib]
    have h1 := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
      (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hstage_err j)
    refine h1.trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hp1 : ∑ j : Fin mStops,
        Lr * (τStar j + m.transitDuration (z j.castSucc) (z j.succ)) * (Kflow * Dsum) ≤
        Lr * Tmax * (Kflow * Dsum) := by
      simp_rw [mul_assoc Lr]
      rw [← Finset.mul_sum, ← Finset.sum_mul, hsum_dur]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hT_le (mul_nonneg hKflow_nn hDsum_nn)) hLr_nn
    exact (add_le_add hp1 le_rfl).trans_eq (by dsimp only [Dsum]; ring)
  have hterm_tot : |m.psi (exactSeq F1 m.pInit mStops) - m.psi (exactSeq F2 m.pInit mStops)| ≤
      Lpsi * Kflow * Dsum :=
    (hLpsi _ (hmem τ hτ mStops le_rfl) _ (hmem τStar hτS mStops le_rfl)).trans
      ((mul_le_mul_of_nonneg_left (hstate_all mStops le_rfl) hLpsi_nn).trans_eq (by ring))
  have hrisk_diff : |stagedDwellTotalRisk m z gHold gTrans τ -
      stagedDwellTotalRisk m z gHold gTrans τStar| ≤ L_dwell * Dsum := by
    rw [stagedDwellTotalRisk_def, stagedDwellTotalRisk_def, exactPathRisk_def, exactPathRisk_def,
      add_sub_add_comm]
    refine (abs_add_le _ _).trans ((add_le_add hrun_tot hterm_tot).trans ?_)
    dsimp only [L_dwell]; linarith
  refine ⟨hdur_diff, hrisk_diff, fun {δ} hδ => ?_⟩
  have hD_le : Dsum ≤ (mStops : ℝ) * δ := by
    calc ∑ j : Fin mStops, |τ j - τStar j|
        ≤ ∑ _j : Fin mStops, δ := Finset.sum_le_sum fun j _ => hδ j
      _ = (mStops : ℝ) * δ := by simp
  exact ⟨hdur_diff.trans hD_le,
    hrisk_diff.trans ((mul_le_mul_of_nonneg_left hD_le hL_pos.le).trans_eq (by ring))⟩

/-- Tissue sequence under arbitrary (not necessarily monotone) transition roundings `Q_j`:
`P̃_0 = P_0`, `P̃_{k+1} = Q_k(F_k(P̃_k))` (`thm:apriori`, part (c)). -/
noncomputable def roundedStepSeq {n E : ℕ}
    (F : Fin E → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Q : Fin E → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (P0 : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => P0
  | k + 1 => if h : k < E then Q ⟨k, h⟩ (F ⟨k, h⟩ (roundedStepSeq F Q P0 k))
      else roundedStepSeq F Q P0 k

/-- One-step recurrence for `roundedStepSeq` at index `k < E`. -/
theorem roundedStepSeq_succ {n E : ℕ}
    (F : Fin E → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Q : Fin E → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (P0 : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : k < E) :
    roundedStepSeq F Q P0 (k + 1) = Q ⟨k, hk⟩ (F ⟨k, hk⟩ (roundedStepSeq F Q P0 k)) := by
  dsimp only [roundedStepSeq]; split_ifs; rfl

/-- Total path risk evaluated along `roundedStepSeq` without risk bin rounding. -/
noncomputable def roundedStepPathRisk {n E : ℕ}
    (F : Fin E → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (r : Fin E → EuclideanSpace ℝ (Fin n) → ℝ)
    (psi : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : Fin E → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (P0 : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ j : Fin E, r j (roundedStepSeq F Q P0 j.1)) + psi (roundedStepSeq F Q P0 E)

/-- Definitional equality for `roundedStepPathRisk`. -/
theorem roundedStepPathRisk_def {n E : ℕ}
    (F : Fin E → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (r : Fin E → EuclideanSpace ℝ (Fin n) → ℝ)
    (psi : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : Fin E → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (P0 : EuclideanSpace ℝ (Fin n)) :
    roundedStepPathRisk F r psi Q P0 =
      (∑ j : Fin E, r j (roundedStepSeq F Q P0 j.1)) + psi (roundedStepSeq F Q P0 E) := by rfl

/-- Inductive `ℓ₁` accumulation bound for `E` `ℓ₁`-nonexpansive transitions with per-step tissue
rounding error `≤ δ_P`: `‖P̃_k - P_k‖₁ ≤ k * δ_P ≤ E * δ_P` (`thm:apriori`, part (c)). -/
theorem roundedStepSeq_l1_le {n E : ℕ} {pBar δP : ℝ} (hδP : 0 ≤ δP)
    (F : Fin E → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Q : Fin E → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (P0 : EuclideanSpace ℝ (Fin n)) (hP0 : P0 ∈ ODE.boxCube (Fin n) 0 pBar)
    (hF_mem : ∀ j P, P ∈ ODE.boxCube (Fin n) 0 pBar → F j P ∈ ODE.boxCube (Fin n) 0 pBar)
    (hF_nonexp : ∀ j P P', P ∈ ODE.boxCube (Fin n) 0 pBar → P' ∈ ODE.boxCube (Fin n) 0 pBar →
      ∑ i : Fin n, |F j P i - F j P' i| ≤ ∑ i : Fin n, |P i - P' i|)
    (hQ_mem : ∀ j P, P ∈ ODE.boxCube (Fin n) 0 pBar → Q j P ∈ ODE.boxCube (Fin n) 0 pBar)
    (hQ_err : ∀ j P, P ∈ ODE.boxCube (Fin n) 0 pBar → ∑ i : Fin n, |Q j P i - P i| ≤ δP) :
    ∀ k ≤ E,
      exactSeq F P0 k ∈ ODE.boxCube (Fin n) 0 pBar ∧
      roundedStepSeq F Q P0 k ∈ ODE.boxCube (Fin n) 0 pBar ∧
      ∑ i : Fin n, |roundedStepSeq F Q P0 k i - exactSeq F P0 k i| ≤ (k : ℝ) * δP ∧
      ∑ i : Fin n, |roundedStepSeq F Q P0 k i - exactSeq F P0 k i| ≤ (E : ℝ) * δP := by
  have hrec : ∀ k ≤ E,
      exactSeq F P0 k ∈ ODE.boxCube (Fin n) 0 pBar ∧
      roundedStepSeq F Q P0 k ∈ ODE.boxCube (Fin n) 0 pBar ∧
      ∑ i : Fin n, |roundedStepSeq F Q P0 k i - exactSeq F P0 k i| ≤ (k : ℝ) * δP := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨hP0, hP0, ?_⟩
      change ∑ i : Fin n, |P0 i - P0 i| ≤ ((0 : ℕ) : ℝ) * δP
      simp
    | succ k ih =>
      intro hk; have hk_lt : k < E := hk
      obtain ⟨hex_m, hrd_m, herr⟩ := ih hk_lt.le
      let j : Fin E := ⟨k, hk_lt⟩
      rw [exactSeq_succ _ _ hk_lt, roundedStepSeq_succ _ _ _ hk_lt]
      have hF_ex := hF_mem j _ hex_m
      have hF_rd := hF_mem j _ hrd_m
      refine ⟨hF_ex, hQ_mem j _ hF_rd, ?_⟩
      have htri : ∑ i : Fin n,
          |Q j (F j (roundedStepSeq F Q P0 k)) i - F j (exactSeq F P0 k) i| ≤
          ∑ i : Fin n,
            |Q j (F j (roundedStepSeq F Q P0 k)) i - F j (roundedStepSeq F Q P0 k) i| +
          ∑ i : Fin n,
            |F j (roundedStepSeq F Q P0 k) i - F j (exactSeq F P0 k) i| := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun _ _ => abs_sub_le _ _ _
      have h1 := hQ_err j _ hF_rd
      have h2 := (hF_nonexp j _ _ hrd_m hex_m).trans herr
      push_cast
      linarith
  exact fun k hk =>
    ⟨(hrec k hk).1, (hrec k hk).2.1, (hrec k hk).2.2,
      (hrec k hk).2.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hδP)⟩

/-- **A-priori tissue quantisation (`thm:apriori`, part (c))**: there is `C_P > 0` depending only on
model parameters and `Tmax` over `reachablePressureBox m` such that any tissue-rounding operators
`Q_j` with `ℓ₁` error `≤ δ_P` on `[0, pBar m]^n` perturb total risk along a `MenuInstance` plan of
duration `≤ Tmax` by at most `C_P * E * δ_P` (`E = mi.mDepths`). -/
theorem apriori_tissue_quantisation (m : DecompressionModel G) {Tmax : ℝ} (hTmax : 0 ≤ Tmax) :
    ∃ C_P : ℝ, 0 < C_P ∧
      ∀ (mi : MenuInstance m) (π : MenuPlan mi)
        (Q : Fin mi.mDepths → EuclideanSpace ℝ (Fin m.n) → EuclideanSpace ℝ (Fin m.n))
        {δP : ℝ}, 0 ≤ δP → mi.planDuration π ≤ Tmax →
        (∀ j P, P ∈ ODE.boxCube (Fin m.n) 0 (pBar m) →
          Q j P ∈ ODE.boxCube (Fin m.n) 0 (pBar m) ∧
          ∑ i : Fin m.n, |Q j P i - P i| ≤ δP) →
        |roundedStepPathRisk (fun j P => mi.layerFlow j (π j) P)
            (fun j P => mi.layerRunningRisk j (π j) P) m.psi Q m.pInit -
          mi.planExactRisk π| ≤ C_P * (mi.mDepths : ℝ) * δP := by
  obtain ⟨_, Lr, _, hLr_nn, hLr_box, _⟩ := exists_runningPenalty_lipschitz_box m
  obtain ⟨Lpsi, hLpsi_nn, hLpsi_box⟩ := exists_psi_lipschitz_box m
  have hLr : ∀ z ∈ Set.Icc 0 m.zMax, ∀ P ∈ ODE.boxCube (Fin m.n) 0 (pBar m),
      ∀ Q ∈ ODE.boxCube (Fin m.n) 0 (pBar m),
      |m.runningPenalty z P - m.runningPenalty z Q| ≤ Lr * ∑ i : Fin m.n, |P i - Q i| := by
    simpa only [reachablePressureBox_def] using hLr_box
  have hLpsi : ∀ P ∈ ODE.boxCube (Fin m.n) 0 (pBar m), ∀ Q ∈ ODE.boxCube (Fin m.n) 0 (pBar m),
      |m.psi P - m.psi Q| ≤ Lpsi * ∑ i : Fin m.n, |P i - Q i| := by
    simpa only [reachablePressureBox_def] using hLpsi_box
  have hq_le : qMax m ≤ pBar m := by rw [pBar_def]; exact le_max_right _ _
  have hpInit_box : m.pInit ∈ ODE.boxCube (Fin m.n) 0 (pBar m) := by
    rw [ODE.mem_boxCube_iff]; intro i
    refine ⟨m.hpInit_nonneg i, ?_⟩
    rw [pBar_def]
    exact (le_ciSup (Set.finite_range m.pInit).bddAbove i).trans (le_max_left _ _)
  let C_P : ℝ := 2 * (Lr * Tmax + Lpsi + 1)
  have hCP_pos : 0 < C_P := by positivity
  refine ⟨C_P, hCP_pos, fun mi π Q {δP} hδP hdur hQ => ?_⟩
  let F : Fin mi.mDepths → EuclideanSpace ℝ (Fin m.n) → EuclideanSpace ℝ (Fin m.n) :=
    fun j P => mi.layerFlow j (π j) P
  let r : Fin mi.mDepths → EuclideanSpace ℝ (Fin m.n) → ℝ :=
    fun j P => mi.layerRunningRisk j (π j) P
  have hacc := roundedStepSeq_l1_le hδP F Q m.pInit hpInit_box
    (fun j _ hP => mi.layerFlow_mem_boxCube hq_le j (π j) hP)
    (fun j P P' _ _ => mi.layerFlow_l1_nonexpansive j (π j) P P')
    (fun j P hP => (hQ j P hP).1) (fun j P hP => (hQ j P hP).2)
  have hrun_diff : |(∑ j : Fin mi.mDepths, r j (roundedStepSeq F Q m.pInit j.1)) -
      (∑ j : Fin mi.mDepths, r j (exactSeq F m.pInit j.1))| ≤
      Lr * Tmax * ((mi.mDepths : ℝ) * δP) := by
    rw [← Finset.sum_sub_distrib]
    have h1 := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
      (Finset.sum_le_sum fun (j : Fin mi.mDepths) _ => by
        obtain ⟨hex_m, hrd_m, _, herr⟩ := hacc j.1 j.2.le
        have hdur_nn : 0 ≤ mi.layerDuration j (π j) := by
          rw [mi.layerDuration_def, m.transitDuration_def]
          exact add_nonneg (mi.hdwell_nonneg j (π j).2)
            (div_nonneg (sub_nonneg.mpr (mi.hz_anti j)) m.hzDotMax.le)
        exact (mi.layerRunningRisk_sub_le hq_le hLr_nn hLr j (π j) hrd_m hex_m).trans
          (mul_le_mul_of_nonneg_left herr (mul_nonneg hLr_nn hdur_nn)))
    refine h1.trans ?_
    simp_rw [mul_assoc Lr]
    rw [← Finset.mul_sum, ← Finset.sum_mul, ← mi.planDuration_def]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hdur (mul_nonneg (Nat.cast_nonneg _) hδP)) hLr_nn).trans_eq
      (by ring)
  obtain ⟨hex_E, hrd_E, _, herr_E⟩ := hacc mi.mDepths le_rfl
  have hterm_diff : |m.psi (roundedStepSeq F Q m.pInit mi.mDepths) -
      m.psi (exactSeq F m.pInit mi.mDepths)| ≤ Lpsi * ((mi.mDepths : ℝ) * δP) :=
    (hLpsi _ hrd_E _ hex_E).trans (mul_le_mul_of_nonneg_left herr_E hLpsi_nn)
  rw [roundedStepPathRisk_def, mi.planExactRisk_def, exactPathRisk_def, add_sub_add_comm]
  refine (abs_add_le _ _).trans ((add_le_add hrun_diff hterm_diff).trans ?_)
  have hED_nn : 0 ≤ (mi.mDepths : ℝ) * δP := mul_nonneg (Nat.cast_nonneg _) hδP
  dsimp only [C_P]; nlinarith

/-- Concrete 1-compartment decompression witness confirming `thm:apriori(c)` (`main.tex:1572`):
nearest-cell tissue rounding onto `{0, 1, 2}` rounds `P = 7 / 5` down to `1` and strictly
understates terminal risk (`R_nearest = 0 < 2 / 5 = R_exact`). -/
theorem nearestCell_can_understate_risk :
    ∃ (m : DecompressionModel Unit) (Qnear : EuclideanSpace ℝ (Fin m.n) →
        EuclideanSpace ℝ (Fin m.n)),
      (∀ (P : EuclideanSpace ℝ (Fin m.n)) (i : Fin m.n) (y : ℝ),
        (y = 0 ∨ y = 1 ∨ y = 2) → |Qnear P i - P i| ≤ |y - P i|) ∧
      m.pInit ∈ ODE.boxCube (Fin m.n) 0 2 ∧
      Qnear m.pInit ∈ ODE.boxCube (Fin m.n) 0 2 ∧
      ∑ i : Fin m.n, |Qnear m.pInit i - m.pInit i| ≤ 1 / 2 ∧
      m.psi (Qnear m.pInit) < m.psi m.pInit := by
  let m : DecompressionModel Unit :=
    { pSurf := 1, hpSurf := zero_lt_one, gamma := 1, hgamma := zero_lt_one,
      w := 1 / 2, hw_pos := by norm_num, hw_lt := by norm_num,
      zMax := 1, hzMax := zero_le_one,
      fO2 := fun _ => 1, fN2 := fun _ => 0, fHe := fun _ => 0,
      hfO2_nonneg := fun _ => zero_le_one, hfN2_nonneg := fun _ => le_rfl,
      hfHe_nonneg := fun _ => le_rfl, hfrac_sum := fun _ => by norm_num,
      pMin := 1 / 4, pMax := 2, hpMin := by norm_num, hpMin_le := by norm_num,
      eta := 0, heta := ⟨le_rfl, zero_le_one⟩, endMax := 1, hendMax := ⟨zero_le_one, le_rfl⟩,
      hfeasible_nonempty := fun z hz => ⟨(), by linarith [hz.1], by linarith [hz.2], by norm_num⟩,
      n := 1, tau := fun _ => 1, htau_pos := fun _ => zero_lt_one,
      a := fun _ => 1, b := fun _ => 1, ha_pos := fun _ => zero_lt_one,
      hb_pos := fun _ => zero_lt_one, hb_le := fun _ => le_rfl,
      pInit := WithLp.toLp 2 (fun _ => 7 / 5), hpInit_nonneg := fun _ => by norm_num,
      zStart := 0, hzStart := ⟨le_rfl, zero_le_one⟩, zExit := 1 / 2,
      hzExit_pos := by norm_num, hzExit_le := by norm_num, zDotMax := 1, hzDotMax := zero_lt_one,
      phi := fun _ s => s, hphi_nonneg := fun _ _ hs => hs,
      hphi_convex := fun _ => convexOn_id (convex_Ici 0),
      hphi_mono := fun _ _ _ _ _ h => h,
      hphi_lip := fun _ => LipschitzWith.id.locallyLipschitz.locallyLipschitzOn,
      hphi_zero := fun _ => rfl,
      psi := fun P => max 0 (P 0 - 1),
      hpsi_nonneg := fun _ _ => le_max_left _ _,
      hpsi_cont := (continuous_const.max
        (((EuclideanSpace.proj (0 : Fin 1)).continuous).sub continuous_const)).continuousOn,
      hpsi_lip := by
        have hlip : LipschitzWith 1 (fun P : EuclideanSpace ℝ (Fin 1) => max 0 (P 0 - 1)) :=
          LipschitzWith.of_dist_le_mul fun P Q => by
            rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm]
            have h1 : |max 0 (P 0 - 1) - max 0 (Q 0 - 1)| ≤ |P 0 - Q 0| :=
              (abs_max_sub_max_le_max 0 (P 0 - 1) 0 (Q 0 - 1)).trans_eq (by simp)
            have h2 : (P 0 - Q 0) ^ 2 ≤ ‖P - Q‖ ^ 2 := by
              rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, PiLp.sub_apply]
            exact h1.trans (abs_le.mpr (abs_le_of_sq_le_sq' h2 (norm_nonneg _)))
        exact hlip.locallyLipschitz.locallyLipschitzOn,
      hpsi_mono := fun _ _ _ hPQ => max_le_max_left 0 (sub_le_sub_right (hPQ 0) 1) }
  let Qnear : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun P => WithLp.toLp 2 (fun _ => if P 0 < 1 / 2 then 0 else if P 0 < 3 / 2 then 1 else 2)
  refine ⟨m, Qnear, ?_, ODE.mem_boxCube_iff.mpr fun _ => ⟨by norm_num, by norm_num⟩,
    ODE.mem_boxCube_iff.mpr fun _ => ?_, ?_, ?_⟩
  · intro P i y hy
    rw [Subsingleton.elim i 0]
    change |(if P 0 < 1 / 2 then (0 : ℝ) else if P 0 < 3 / 2 then 1 else 2) - P 0| ≤ |y - P 0|
    rw [← sq_le_sq]
    rcases hy with rfl | rfl | rfl <;> split_ifs <;> nlinarith
  · change 0 ≤ (if (7 / 5 : ℝ) < 1 / 2 then 0 else if (7 / 5 : ℝ) < 3 / 2 then (1 : ℝ) else 2) ∧
      (if (7 / 5 : ℝ) < 1 / 2 then 0 else if (7 / 5 : ℝ) < 3 / 2 then (1 : ℝ) else 2) ≤ 2
    norm_num
  · rw [Fin.sum_univ_one]
    change |(if (7 / 5 : ℝ) < 1 / 2 then 0 else if (7 / 5 : ℝ) < 3 / 2 then (1 : ℝ) else 2) -
      7 / 5| ≤ 1 / 2
    norm_num
  · change max 0 ((if (7 / 5 : ℝ) < 1 / 2 then 0
        else if (7 / 5 : ℝ) < 3 / 2 then (1 : ℝ) else 2) - 1) < max 0 ((7 / 5 : ℝ) - 1)
    norm_num

/-- Downward risk binning `D_{Δr}(x) = Δr * ⌊x / Δr⌋` (`thm:apriori`, part (d)). -/
noncomputable def downwardRiskBin (dr x : ℝ) : ℝ := dr * ↑(Int.floor (x / dr))

/-- Definitional equality for `downwardRiskBin`. -/
theorem downwardRiskBin_def (dr x : ℝ) : downwardRiskBin dr x = dr * ↑(Int.floor (x / dr)) := by
  rfl

/-- `D_{Δr}(x) ≤ x` for `Δr > 0` (`main.tex:1604`). -/
theorem downwardRiskBin_le {dr : ℝ} (hdr : 0 < dr) (x : ℝ) : downwardRiskBin dr x ≤ x := by
  rw [downwardRiskBin_def, mul_comm, ← le_div_iff₀ hdr]
  exact Int.floor_le _

/-- `x < D_{Δr}(x) + Δr` for `Δr > 0` (`main.tex:1604`). -/
theorem lt_downwardRiskBin_add {dr : ℝ} (hdr : 0 < dr) (x : ℝ) : x < downwardRiskBin dr x + dr := by
  rw [downwardRiskBin_def]
  have h := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (x / dr)) hdr
  rwa [mul_div_cancel₀ _ hdr.ne', mul_add, mul_one] at h

/-- Monotonicity of `downwardRiskBin dr` for `0 ≤ dr`. -/
theorem downwardRiskBin_mono {dr : ℝ} (hdr : 0 ≤ dr) {x y : ℝ} (hxy : x ≤ y) :
    downwardRiskBin dr x ≤ downwardRiskBin dr y := by
  rw [downwardRiskBin_def, downwardRiskBin_def]
  refine mul_le_mul_of_nonneg_left ?_ hdr
  exact_mod_cast Int.floor_mono (div_le_div_of_nonneg_right hxy hdr)

/-- Nonnegativity of `downwardRiskBin dr x` for `dr > 0` and `0 ≤ x`. -/
theorem downwardRiskBin_nonneg {dr x : ℝ} (hdr : 0 < dr) (hx : 0 ≤ x) :
    0 ≤ downwardRiskBin dr x := by
  rw [downwardRiskBin_def]
  exact mul_nonneg hdr.le (by exact_mod_cast Int.floor_nonneg.mpr (div_nonneg hx hdr.le))

/-- **A-priori risk discretisation (`thm:apriori`, part (d))**: downward per-arc rounding over
`E > 0` risk-bearing increments satisfies `∑ r̂_e^- ≤ ∑ r_e < ∑ r̂_e^- + E * Δr`, so accepting
`∑ r̂_e^- ≤ ρ` yields `R < ρ + E * Δr`. -/
theorem apriori_risk_discretisation {E : ℕ} (hE : 0 < E) {dr : ℝ} (hdr : 0 < dr)
    (r : Fin E → ℝ) :
    ∑ e : Fin E, downwardRiskBin dr (r e) ≤ ∑ e : Fin E, r e ∧
    ∑ e : Fin E, r e < (∑ e : Fin E, downwardRiskBin dr (r e)) + (E : ℝ) * dr ∧
    ∀ ρ : ℝ, ∑ e : Fin E, downwardRiskBin dr (r e) ≤ ρ →
      ∑ e : Fin E, r e < ρ + (E : ℝ) * dr := by
  have hle : ∑ e : Fin E, downwardRiskBin dr (r e) ≤ ∑ e : Fin E, r e :=
    Finset.sum_le_sum fun e _ => downwardRiskBin_le hdr (r e)
  have hlt : ∑ e : Fin E, r e < (∑ e : Fin E, downwardRiskBin dr (r e)) + (E : ℝ) * dr := by
    have hne : (Finset.univ : Finset (Fin E)).Nonempty := ⟨⟨0, hE⟩, Finset.mem_univ _⟩
    have hsum_lt := Finset.sum_lt_sum_of_nonempty hne fun e _ => lt_downwardRiskBin_add hdr (r e)
    simpa [Finset.sum_add_distrib] using hsum_lt
  exact ⟨hle, hlt, fun ρ hcap => by linarith⟩

/-- Setting `Δr = ε / E` (`ε > 0`, `E > 0`) bounds downward risk rounding excess strictly below `ε`
(`main.tex:1578`). -/
theorem apriori_risk_discretisation_eps {E : ℕ} (hE : 0 < E) {ε : ℝ} (hε : 0 < ε)
    (r : Fin E → ℝ) {ρ : ℝ}
    (hcap : ∑ e : Fin E, downwardRiskBin (ε / (E : ℝ)) (r e) ≤ ρ) :
    ∑ e : Fin E, r e < ρ + ε := by
  have hE_pos : (0 : ℝ) < E := Nat.cast_pos.mpr hE
  have h := (apriori_risk_discretisation hE (div_pos hε hE_pos) r).2.2 ρ hcap
  rwa [mul_div_cancel₀ _ hE_pos.ne'] at h

/-- **Combined scalarised and capped bicriteria bounds (`thm:apriori`, `main.tex:1582–1594`)**:
there exist constants `C_1, C_2, C_P > 0` depending only on model parameters, `lam ≥ 0`, and `Tmax`
over `reachablePressureBox m` such that combining depth snapping (`Δz`), dwell quantisation
(`m * δ`), tissue rounding (`E * δ_P`), and downward risk binning (`E * Δr`) yields
`J_λ(π̂) - J_λ(π^*) ≤ C_1 Δz + C_2 m δ + λ C_P E δ_P` for the scalarised problem and
`R(π̂) ≤ ρ + L_stop Tmax Δz + L_dwell m δ + C_P E δ_P + E Δr` under a risk cap. -/
theorem apriori_scalarised_and_bicriteria (m : DecompressionModel G) [Fintype G]
    [MeasurableSpace G] [MeasurableSingletonClass G] {Tmax lam : ℝ} (hTmax : 0 ≤ Tmax)
    (hlam : 0 ≤ lam) (mStops : ℕ) :
    ∃ L_stop L_dwell C_P C_1 C_2 : ℝ,
      0 < L_stop ∧ 0 < L_dwell ∧ 0 < C_P ∧ 0 < C_1 ∧ 0 < C_2 ∧
      ∀ (Z : DepthGrid m) (pStar : PureProfile m) (M0 : ℕ) (t0 : Fin (M0 + 1) → ℝ),
        pStar.horizon ≤ Tmax → M0 ≤ 2 * mStops + 1 →
        Monotone t0 → t0 0 = 0 → t0 (Fin.last M0) = pStar.horizon →
        (∀ j : Fin M0,
          ((∀ s ∈ Set.Icc (t0 j.castSucc) (t0 j.succ), pStar.z s = pStar.z (t0 j.castSucc)) ∨
           (∀ s ∈ Set.Icc (t0 j.castSucc) (t0 j.succ),
             pStar.z s = pStar.z (t0 j.castSucc) - m.zDotMax * (s - t0 j.castSucc))) ∧
          ∃ g : G, ∀ s ∈ Set.Ioo (t0 j.castSucc) (t0 j.succ), pStar.g s = g) →
        ∃ (t' : Fin (M0 + 1) → ℝ) (q : PureProfile m) (τSnap : Fin M0 → ℝ),
          q.horizon = pStar.horizon ∧
          (∑ j : Fin M0, τSnap j) + m.zStart / m.zDotMax = q.horizon ∧
          |q.totalRisk - pStar.totalRisk| ≤ L_stop * Z.dz * Tmax ∧
          (∀ j : Fin M0, t' j.castSucc < t' j.succ →
            (∀ s ∈ Set.Icc (t' j.castSucc) (t' j.succ), q.z s = q.z (t' j.castSucc)) →
            q.z (t' j.castSucc) ∈ Z.points ∧ m.zExit ≤ q.z (t' j.castSucc)) ∧
          ∀ (mi : MenuInstance m) (πMenu : MenuPlan mi) (τStar : Fin mi.mDepths → ℝ)
            {δ δP : ℝ}
            (Q : Fin mi.mDepths → EuclideanSpace ℝ (Fin m.n) → EuclideanSpace ℝ (Fin m.n)),
            mi.mDepths ≤ mStops →
            0 ≤ δ → 0 ≤ δP →
            (∀ j, 0 ≤ τStar j) →
            (∀ j, |mi.dwellMenu j (πMenu j).2 - τStar j| ≤ δ) →
            stagedDwellDuration m τStar = q.horizon →
            stagedDwellTotalRisk m mi.z (fun j => mi.gasMenu j (πMenu j).1) mi.transitGas
              τStar = q.totalRisk →
            mi.planDuration πMenu ≤ Tmax →
            (∀ j P, P ∈ ODE.boxCube (Fin m.n) 0 (pBar m) →
              Q j P ∈ ODE.boxCube (Fin m.n) 0 (pBar m) ∧
              ∑ i : Fin m.n, |Q j P i - P i| ≤ δP) →
            ∀ (πHat : MenuPlan mi),
              mi.planDuration πHat ≤ Tmax →
              let evalRisk := fun π : MenuPlan mi =>
                roundedStepPathRisk (fun j P => mi.layerFlow j (π j) P)
                  (fun j P => mi.layerRunningRisk j (π j) P) m.psi Q m.pInit
              let binnedRisk := fun (π : MenuPlan mi) (dr : ℝ) =>
                (∑ j : Fin mi.mDepths, downwardRiskBin dr
                  (mi.layerRunningRisk j (π j)
                    (roundedStepSeq (fun j P => mi.layerFlow j (π j) P) Q m.pInit j.1))) +
                  downwardRiskBin dr (m.psi
                    (roundedStepSeq (fun j P => mi.layerFlow j (π j) P) Q m.pInit mi.mDepths))
              (mi.planDuration πHat + lam * evalRisk πHat ≤
                  mi.planDuration πMenu + lam * evalRisk πMenu →
                mi.planScalarCost lam πHat - pStar.scalarCost lam ≤
                  C_1 * Z.dz + C_2 * (mStops : ℝ) * δ + lam * C_P * (mi.mDepths : ℝ) * δP) ∧
              (∀ {ρ dr : ℝ}, 0 < dr → pStar.totalRisk ≤ ρ →
                binnedRisk πMenu dr ≤
                  ρ + L_stop * Tmax * Z.dz + L_dwell * (mStops : ℝ) * δ +
                    (C_P / 2) * (mi.mDepths : ℝ) * δP ∧
                (binnedRisk πHat dr ≤
                    ρ + L_stop * Tmax * Z.dz + L_dwell * (mStops : ℝ) * δ +
                      (C_P / 2) * (mi.mDepths : ℝ) * δP →
                  mi.planExactRisk πHat <
                    ρ + L_stop * Tmax * Z.dz + L_dwell * (mStops : ℝ) * δ +
                      C_P * (mi.mDepths : ℝ) * δP + ((mi.mDepths + 1 : ℕ) : ℝ) * dr)) := by
  obtain ⟨L_stop, hLs_pos, hsnap⟩ := apriori_depth_snapping m hTmax mStops
  obtain ⟨L_dwell, hLd_pos, hdw⟩ := apriori_dwell_quantisation m hTmax
  obtain ⟨C_P0, hCP0_pos, htis⟩ := apriori_tissue_quantisation m hTmax
  let C_P : ℝ := 2 * C_P0
  let C_1 : ℝ := lam * L_stop * Tmax + 1
  let C_2 : ℝ := 1 + lam * L_dwell
  have hCP_pos : 0 < C_P := by positivity
  have hC1_pos : 0 < C_1 := by positivity
  have hC2_pos : 0 < C_2 := by positivity
  refine ⟨L_stop, L_dwell, C_P, C_1, C_2, hLs_pos, hLd_pos, hCP_pos, hC1_pos, hC2_pos, ?_⟩
  intro Z pStar M0 t0 hp_hor hM0 ht0_mono ht0_0 ht0_M hseg0
  obtain ⟨t', q, τSnap, _, _, _, hq_hor, hq_dur, _, hq_holds, hq_risk⟩ :=
    hsnap Z pStar M0 t0 hp_hor hM0 ht0_mono ht0_0 ht0_M hseg0
  refine ⟨t', q, τSnap, hq_hor, hq_dur, hq_risk, hq_holds, ?_⟩
  intro mi πMenu τStar δ δP Q hm_le hδ hδP hτStar_nn hτ_close hτ_dur hτ_risk hdur_menu hQ
    πHat hdur_hat
  dsimp only
  have hT_tauStar : stagedDwellDuration m τStar ≤ Tmax := by
    rw [hτ_dur, hq_hor]; exact hp_hor
  have ⟨hdur_dw, hrisk_dw, hdw_δ⟩ := hdw mi.mDepths mi.z (fun j => mi.gasMenu j (πMenu j).1)
    mi.transitGas (fun j => mi.dwellMenu j (πMenu j).2) τStar mi.hz_range mi.hz_anti
    mi.hz_start mi.hz_end (fun j => mi.hdwell_nonneg j (πMenu j).2) hτStar_nn hT_tauStar
  have ⟨hdur_mδ, hrisk_mδ⟩ := hdw_δ hτ_close
  have hplan_eq := mi.plan_eq_stagedDwell πMenu
  rw [← hplan_eq.1, hτ_dur, hq_hor] at hdur_mδ
  rw [← hplan_eq.2, hτ_risk] at hrisk_mδ
  have hm_cast : (mi.mDepths : ℝ) * δ ≤ (mStops : ℝ) * δ :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm_le) hδ
  have hdur_menu_diff : mi.planDuration πMenu - pStar.horizon ≤ (mStops : ℝ) * δ :=
    ((le_abs_self _).trans hdur_mδ).trans hm_cast
  have hrisk_menu_diff : mi.planExactRisk πMenu - q.totalRisk ≤ L_dwell * (mStops : ℝ) * δ := by
    have h1 := (le_abs_self _).trans hrisk_mδ
    have h2 : L_dwell * (mi.mDepths : ℝ) * δ ≤ L_dwell * (mStops : ℝ) * δ := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left hm_cast hLd_pos.le
    exact h1.trans h2
  have hq_risk_diff : q.totalRisk - pStar.totalRisk ≤ L_stop * Z.dz * Tmax :=
    (le_abs_self _).trans hq_risk
  have htis_menu := htis mi πMenu Q hδP hdur_menu hQ
  have htis_hat := htis mi πHat Q hδP hdur_hat hQ
  have hhalf : C_P / 2 = C_P0 := by dsimp only [C_P]; ring
  constructor
  · intro hopt
    have hhat_diff : mi.planExactRisk πHat -
        roundedStepPathRisk (fun j P => mi.layerFlow j (πHat j) P)
          (fun j P => mi.layerRunningRisk j (πHat j) P) m.psi Q m.pInit ≤
        C_P0 * (mi.mDepths : ℝ) * δP := by
      have h := htis_hat
      rw [abs_sub_comm] at h
      exact (le_abs_self _).trans h
    have hmenu_diff :
        roundedStepPathRisk (fun j P => mi.layerFlow j (πMenu j) P)
          (fun j P => mi.layerRunningRisk j (πMenu j) P) m.psi Q m.pInit -
        mi.planExactRisk πMenu ≤ C_P0 * (mi.mDepths : ℝ) * δP :=
      (le_abs_self _).trans htis_menu
    have hlam_hat := mul_le_mul_of_nonneg_left hhat_diff hlam
    have hlam_menu := mul_le_mul_of_nonneg_left hmenu_diff hlam
    have hlam_rm := mul_le_mul_of_nonneg_left hrisk_menu_diff hlam
    have hlam_rq := mul_le_mul_of_nonneg_left hq_risk_diff hlam
    have hdz_le : lam * L_stop * Tmax * Z.dz ≤ C_1 * Z.dz := by
      refine mul_le_mul_of_nonneg_right ?_ Z.hdz_pos.le
      dsimp only [C_1]; linarith
    have hpStar_sc : pStar.scalarCost lam = pStar.horizon + lam * pStar.totalRisk := rfl
    rw [mi.planScalarCost_def, hpStar_sc]
    dsimp only [C_P, C_2] at hlam_hat hlam_menu hlam_rm hlam_rq hdur_menu_diff ⊢
    linarith
  · intro ρ dr hdr hρ
    have hmenu_eval :
        roundedStepPathRisk (fun j P => mi.layerFlow j (πMenu j) P)
          (fun j P => mi.layerRunningRisk j (πMenu j) P) m.psi Q m.pInit ≤
        mi.planExactRisk πMenu + (C_P / 2) * (mi.mDepths : ℝ) * δP := by
      have h := (le_abs_self _).trans htis_menu
      rw [← hhalf] at h
      linarith
    have hmenu_bin :
        (∑ j : Fin mi.mDepths, downwardRiskBin dr
          (mi.layerRunningRisk j (πMenu j)
            (roundedStepSeq (fun j P => mi.layerFlow j (πMenu j) P) Q m.pInit j.1))) +
          downwardRiskBin dr (m.psi
            (roundedStepSeq (fun j P => mi.layerFlow j (πMenu j) P) Q m.pInit mi.mDepths)) ≤
        roundedStepPathRisk (fun j P => mi.layerFlow j (πMenu j) P)
          (fun j P => mi.layerRunningRisk j (πMenu j) P) m.psi Q m.pInit := by
      rw [roundedStepPathRisk_def]
      refine add_le_add (Finset.sum_le_sum fun j _ => downwardRiskBin_le hdr _)
        (downwardRiskBin_le hdr _)
    refine ⟨by linarith, fun hcap => ?_⟩
    let Fhat : Fin mi.mDepths → EuclideanSpace ℝ (Fin m.n) → EuclideanSpace ℝ (Fin m.n) :=
      fun j P => mi.layerFlow j (πHat j) P
    let rVec : Fin (mi.mDepths + 1) → ℝ := fun e =>
      if h : e.1 < mi.mDepths then
        mi.layerRunningRisk ⟨e.1, h⟩ (πHat ⟨e.1, h⟩) (roundedStepSeq Fhat Q m.pInit e.1)
      else m.psi (roundedStepSeq Fhat Q m.pInit mi.mDepths)
    have hdisc := (apriori_risk_discretisation (Nat.succ_pos mi.mDepths) hdr rVec).2.1
    have hrVec_sum : ∑ e : Fin (mi.mDepths + 1), rVec e =
        roundedStepPathRisk Fhat (fun j P => mi.layerRunningRisk j (πHat j) P) m.psi Q m.pInit := by
      rw [Fin.sum_univ_castSucc, roundedStepPathRisk_def]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [rVec]
        rw [Fin.val_castSucc]
        split_ifs with hlt
        · rfl
        · exact absurd j.2 hlt
      · dsimp only [rVec]
        rw [Fin.val_last]
        split_ifs with hlt
        · exact absurd hlt (lt_irrefl _)
        · rfl
    have hbin_sum : ∑ e : Fin (mi.mDepths + 1), downwardRiskBin dr (rVec e) =
        (∑ j : Fin mi.mDepths, downwardRiskBin dr
          (mi.layerRunningRisk j (πHat j) (roundedStepSeq Fhat Q m.pInit j.1))) +
          downwardRiskBin dr (m.psi (roundedStepSeq Fhat Q m.pInit mi.mDepths)) := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [rVec]
        rw [Fin.val_castSucc]
        split_ifs with hlt
        · rfl
        · exact absurd j.2 hlt
      · dsimp only [rVec]
        rw [Fin.val_last]
        split_ifs with hlt
        · exact absurd hlt (lt_irrefl _)
        · rfl
    rw [hrVec_sum, hbin_sum] at hdisc
    have hhat_diff : mi.planExactRisk πHat -
        roundedStepPathRisk Fhat (fun j P => mi.layerRunningRisk j (πHat j) P) m.psi Q m.pInit ≤
        (C_P / 2) * (mi.mDepths : ℝ) * δP := by
      have h := htis_hat
      rw [abs_sub_comm] at h
      have h' := (le_abs_self _).trans h
      rwa [← hhalf] at h'
    dsimp only [Fhat] at hdisc hhat_diff
    linarith

end AprioriParts

end Papers.arxiv_2510_17551
