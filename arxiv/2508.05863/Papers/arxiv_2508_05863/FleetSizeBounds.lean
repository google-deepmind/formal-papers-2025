module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Legault, Filipe Cabral, Xu Andy Sun,
   "Bus Fleet Electrification Planning Through Logic-Based Benders Decomposition and Restriction
   Heuristics", arXiv:2508.05863, https://arxiv.org/abs/2508.05863v3. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2508_05863.Model
public import Papers.arxiv_2508_05863.Properties

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Single-Route Fleet-Size Lower Bounds and Convex-Hull Valid Inequalities

Formalizes Section 4.1.2 (Eqs. `(5)` and `(6)`,
`main_revision_arxiv.tex:396-417`) of Legault, Cabral, and Sun (`arXiv:2508.05863v3`) under
standard Lean axioms.

## Main declarations

- `BFEPInstance.IsMinFleetFeasible`, `BFEPInstance.minDepotFleetLB`,
  `BFEPInstance.minDepotFleetLB_le_depotBeb_of_le`,
  `BFEPInstance.minDepotFleetLB_le_depotBeb_of_operationalFeasible`,
  `BFEPInstance.minDepotFleetLB_antitone`, `BFEPInstance.peakRouteDemand`,
  `BFEPInstance.minDepotFleetLB_eq_zero_of_ge_peakRouteDemand`, `BFEPInstance.fleetSizePoints`,
  `BFEPInstance.fleetSizeEpigraph`, `BFEPInstance.fleetSizeExtendedEpigraph`,
  `BFEPInstance.mem_convexHull_fleetSizeEpigraph_of_operationalFeasible`,
  `BFEPInstance.mem_convexHull_fleetSizeExtendedEpigraph_of_operationalFeasible`,
  `BFEPInstance.linear_ineq_of_fleetSizePoints_valid`.

## Source correspondence

- `main_revision_arxiv.tex:396-417`: restricted single-route
  fleet-size problem `(5)` and piecewise-linear lower envelope `(6)`.
-/

public section

namespace Papers.arxiv_2508_05863

namespace BFEPInstance

section FleetSizeBounds

variable {R B I J K : Type*} [Fintype R] [Fintype B] [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq R] [DecidableEq B] [DecidableEq I] [DecidableEq J] [DecidableEq K]
variable (inst : BFEPInstance R B I J K)

/-- Feasibility predicate for the restricted single-route minimum depot BEB problem `(5)`
(Model `(5)`, `main_revision_arxiv.tex:403-410`). -/
def IsMinFleetFeasible (p : Fin inst.numPeriods) (r : R) (m : ℕ) (ηBar : B → ℕ)
    (ηTilde ηHat : ℕ) (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ) : Prop :=
  ηTilde + ηHat ≤ m ∧
  (∀ t : ZMod inst.numIntervals,
    inst.demand p r t ≤ (∑ b : B, ∑ s : Fin (inst.batteryCap b), y.w r b s t) +
      (∑ j ∈ inst.terminalsOf r, y.wTilde r j t) + y.wHat r t) ∧
  (∀ b : B, inst.IsDepotBebFlow r b (ηBar b) y.toReal) ∧
  (∀ t : ZMod inst.numIntervals, ∑ j ∈ inst.terminalsOf r, y.wTilde r j t ≤ ηTilde) ∧
  (∀ t : ZMod inst.numIntervals, y.wHat r t ≤ ηHat)

lemma isMinFleetFeasible_def (p : Fin inst.numPeriods) (r : R) (m : ℕ) (ηBar : B → ℕ)
    (ηTilde ηHat : ℕ) (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ) :
    inst.IsMinFleetFeasible p r m ηBar ηTilde ηHat y = (ηTilde + ηHat ≤ m ∧
      (∀ t : ZMod inst.numIntervals,
        inst.demand p r t ≤ (∑ b : B, ∑ s : Fin (inst.batteryCap b), y.w r b s t) +
          (∑ j ∈ inst.terminalsOf r, y.wTilde r j t) + y.wHat r t) ∧
      (∀ b : B, inst.IsDepotBebFlow r b (ηBar b) y.toReal) ∧
      (∀ t : ZMod inst.numIntervals, ∑ j ∈ inst.terminalsOf r, y.wTilde r j t ≤ ηTilde) ∧
      (∀ t : ZMod inst.numIntervals, y.wHat r t ≤ ηHat)) := by rfl

@[simp] lemma isMinFleetFeasible_iff {p : Fin inst.numPeriods} {r : R} {m : ℕ}
    {ηBar : B → ℕ} {ηTilde ηHat : ℕ}
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ} :
    inst.IsMinFleetFeasible p r m ηBar ηTilde ηHat y ↔ ηTilde + ηHat ≤ m ∧
      (∀ t : ZMod inst.numIntervals,
        inst.demand p r t ≤ (∑ b : B, ∑ s : Fin (inst.batteryCap b), y.w r b s t) +
          (∑ j ∈ inst.terminalsOf r, y.wTilde r j t) + y.wHat r t) ∧
      (∀ b : B, inst.IsDepotBebFlow r b (ηBar b) y.toReal) ∧
      (∀ t : ZMod inst.numIntervals, ∑ j ∈ inst.terminalsOf r, y.wTilde r j t ≤ ηTilde) ∧
      (∀ t : ZMod inst.numIntervals, y.wHat r t ≤ ηHat) := Iff.rfl

/-- Minimum depot BEB fleet size `\bar{\eta}^{\mathrm{LB}}_{pr}(m)` (eq. `(5)`,
`main_revision_arxiv.tex:403-410`). -/
noncomputable def minDepotFleetLB (p : Fin inst.numPeriods) (r : R) (m : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ ηBar ηTilde ηHat y,
    inst.IsMinFleetFeasible p r m ηBar ηTilde ηHat y ∧ ∑ b : B, ηBar b = k}

lemma minDepotFleetLB_def (p : Fin inst.numPeriods) (r : R) (m : ℕ) :
    inst.minDepotFleetLB p r m = sInf {k : ℕ | ∃ ηBar ηTilde ηHat y,
      inst.IsMinFleetFeasible p r m ηBar ηTilde ηHat y ∧ ∑ b : B, ηBar b = k} := (rfl)

lemma minDepotFleetLB_le_of_feasible {p : Fin inst.numPeriods} {r : R} {m : ℕ} {ηBar : B → ℕ}
    {ηTilde ηHat : ℕ} {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ}
    (h : inst.IsMinFleetFeasible p r m ηBar ηTilde ηHat y) :
    inst.minDepotFleetLB p r m ≤ ∑ b : B, ηBar b := by
  rw [minDepotFleetLB_def]; exact Nat.sInf_le ⟨ηBar, ηTilde, ηHat, y, h, rfl⟩

/-- Validity of the single-route fleet-size lower bound `(5)`
(`main_revision_arxiv.tex:413`). -/
theorem minDepotFleetLB_le_depotBeb_of_le {p : Fin inst.numPeriods}
    {xp : StrategicState R B I J K}
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ}
    (hy : inst.IsOperationalFeasible p xp y) (r : R) {m : ℕ}
    (hm : xp.onRouteBeb r + xp.convBus r ≤ m) :
    inst.minDepotFleetLB p r m ≤ ∑ b : B, xp.depotBeb r b := by
  have hyc : inst.IsOperationalConstraints p xp y.toReal := inst.isOperationalFeasible_iff.mp hy
  refine inst.minDepotFleetLB_le_of_feasible (ηTilde := xp.onRouteBeb r)
    (ηHat := xp.convBus r) (y := y) ?_
  rw [isMinFleetFeasible_iff]
  have hyc' := isOperationalConstraints_def inst p xp y.toReal ▸ hyc
  refine ⟨hm, fun t ↦ ?_, fun b ↦ hyc.isDepotBebFlow r b, fun t ↦ ?_, fun t ↦ ?_⟩
  · have hd := hyc'.2.2.1 r t
    simp only [OperationalVars.map_w, OperationalVars.map_wTilde, OperationalVars.map_wHat] at hd
    exact Nat.cast_le (α := ℝ).mp (by simp only [Nat.cast_add, Nat.cast_sum]; exact hd)
  · have h1 := hyc'.2.2.2.2.2.2.2.1 r t; simp only [OperationalVars.map_wTilde] at h1
    exact Nat.cast_le (α := ℝ).mp (by rw [Nat.cast_sum]; exact h1)
  · have h2 := hyc'.2.2.2.2.2.2.2.2.1 r t; simp only [OperationalVars.map_wHat] at h2
    exact Nat.cast_le (α := ℝ).mp h2

/-- Direct specialization at `m = xp.onRouteBeb r + xp.convBus r`. -/
theorem minDepotFleetLB_le_depotBeb_of_operationalFeasible {p : Fin inst.numPeriods}
    {xp : StrategicState R B I J K}
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ}
    (hy : inst.IsOperationalFeasible p xp y) (r : R) :
    inst.minDepotFleetLB p r (xp.onRouteBeb r + xp.convBus r) ≤ ∑ b : B, xp.depotBeb r b :=
  inst.minDepotFleetLB_le_depotBeb_of_le hy r le_rfl

/-- Peak single-route service demand `\max_{t \in \mathcal{T}} d_r^{pt}`
(`main_revision_arxiv.tex:397, 413`). -/
def peakRouteDemand (p : Fin inst.numPeriods) (r : R) : ℕ :=
  have := inst.neZero_numIntervals
  Finset.univ.sup fun t : ZMod inst.numIntervals ↦ inst.demand p r t

lemma peakRouteDemand_def (p : Fin inst.numPeriods) (r : R) :
    inst.peakRouteDemand p r =
      let _ := inst.neZero_numIntervals
      Finset.univ.sup fun t : ZMod inst.numIntervals ↦ inst.demand p r t := (rfl)

lemma demand_le_peakRouteDemand (p : Fin inst.numPeriods) (r : R) (t : ZMod inst.numIntervals) :
    inst.demand p r t ≤ inst.peakRouteDemand p r := by
  have := inst.neZero_numIntervals; rw [peakRouteDemand_def]
  exact Finset.le_sup (f := fun t : ZMod inst.numIntervals ↦ inst.demand p r t) (Finset.mem_univ t)

private lemma zero_isDepotBebFlow {r : R} {b : B}
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ}
    (hw : ∀ s t, y.w r b s t = 0) (hv : ∀ s t, y.v r b s t = 0)
    (hz : ∀ i k s t, y.z r b i k s t = 0) : inst.IsDepotBebFlow r b 0 y.toReal := by
  rw [isDepotBebFlow_def]
  exact ⟨fun _ ↦ by simp [hw, hv, hz], fun _ _ _ _ ↦ by simp [hw, hv, hz],
    fun _ ↦ by simp [hw, hv, hz], by simp [hw, hv, hz]⟩

/-- Whenever `m` is at least the peak demand on route `r`, `minDepotFleetLB p r m = 0`. -/
theorem minDepotFleetLB_eq_zero_of_ge_peakRouteDemand {p : Fin inst.numPeriods} {r : R} {m : ℕ}
    (hm : inst.peakRouteDemand p r ≤ m) : inst.minDepotFleetLB p r m = 0 := by
  let y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ :=
    { w := fun _ _ _ _ ↦ 0, v := fun _ _ _ _ ↦ 0, z := fun _ _ _ _ _ _ ↦ 0
      wTilde := fun _ _ _ ↦ 0, wHat := fun _ t ↦ inst.demand p r t }
  exact Nat.eq_zero_of_le_zero (by
    simpa using inst.minDepotFleetLB_le_of_feasible (ηBar := fun _ ↦ 0) (ηTilde := 0) (ηHat := m)
      (y := y) ⟨by omega, fun t ↦ by simp [y], fun _ ↦ inst.zero_isDepotBebFlow (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl), fun _ ↦ by simp [y],
        fun t ↦ (inst.demand_le_peakRouteDemand p r t).trans hm⟩)

/-- The minimum depot BEB fleet size `minDepotFleetLB p r` is nonincreasing in `m`. -/
theorem minDepotFleetLB_antitone (p : Fin inst.numPeriods) (r : R) :
    Antitone (inst.minDepotFleetLB p r) := by
  intro m₁ m₂ hm
  let S (m : ℕ) : Set ℕ := {k : ℕ | ∃ ηBar ηTilde ηHat y,
    inst.IsMinFleetFeasible p r m ηBar ηTilde ηHat y ∧ ∑ b : B, ηBar b = k}
  by_cases hne1 : (S m₁).Nonempty
  · rw [minDepotFleetLB_def, minDepotFleetLB_def]
    refine csInf_le_csInf (OrderBot.bddBelow _) hne1 fun k ⟨ηBar, ηTilde, ηHat, y, hf, hk⟩ ↦
      ⟨ηBar, ηTilde, ηHat, y, ⟨hf.1.trans hm, hf.2⟩, hk⟩
  · by_cases hne2 : (S m₂).Nonempty
    · by_cases hB : Nonempty B
      · by_cases hIK : Nonempty I ∧ Nonempty K
        · exfalso; obtain ⟨b₀⟩ := hB; obtain ⟨⟨i₀⟩, ⟨k₀⟩⟩ := hIK
          let D := inst.peakRouteDemand p r
          let y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ :=
            { w := fun r' b _ _ ↦ if r' = r ∧ b = b₀ then D else 0, v := fun _ _ _ _ ↦ 0
              z := fun r' b i k s _ ↦
                if r' = r ∧ b = b₀ ∧ i = i₀ ∧ k = k₀ ∧ s.1 = 0 then D else 0
              wTilde := fun _ _ _ ↦ 0, wHat := fun _ _ ↦ 0 }
          let ηBar (b : B) : ℕ := if b = b₀ then
            (inst.batteryCap b₀ +
              inst.chargeTime r b₀ i₀ k₀ ⟨0, inst.batteryCap_pos b₀⟩) * D else 0
          have hfeas1 : inst.IsMinFleetFeasible p r m₁ ηBar 0 0 y := by
            rw [isMinFleetFeasible_iff]
            refine ⟨Nat.zero_le _, fun t ↦ ?_, fun b ↦ ?_,
              fun _ ↦ by simp [y], fun _ ↦ by simp [y]⟩
            · let s0 : Fin (inst.batteryCap b₀) := ⟨0, inst.batteryCap_pos b₀⟩
              have ha : y.w r b₀ s0 t ≤ ∑ s : Fin (inst.batteryCap b₀), y.w r b₀ s t :=
                Finset.single_le_sum (f := fun s ↦ y.w r b₀ s t)
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s0)
              have hb : ∑ s : Fin (inst.batteryCap b₀), y.w r b₀ s t ≤
                  ∑ b : B, ∑ s : Fin (inst.batteryCap b), y.w r b s t :=
                Finset.single_le_sum (f := fun b ↦ ∑ s : Fin (inst.batteryCap b), y.w r b s t)
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b₀)
              have hD : y.w r b₀ s0 t = D := by simp [y]
              have hd := inst.demand_le_peakRouteDemand p r t; omega
            · by_cases hb : b = b₀
              · subst hb; rw [isDepotBebFlow_def]
                have hsum_ik : ∀ (f : I → K → Fin (inst.batteryCap b) → ℝ),
                    (∀ i k s, (i ≠ i₀ ∨ k ≠ k₀ ∨ s.1 ≠ 0) → f i k s = 0) →
                    ∑ i : I, ∑ k : K, ∑ s : Fin (inst.batteryCap b), f i k s =
                      f i₀ k₀ ⟨0, inst.batteryCap_pos b⟩ := fun f hf ↦ by
                  rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ Finset.sum_eq_zero fun k _ ↦
                      Finset.sum_eq_zero fun s _ ↦ hf i k s (Or.inl hi))
                      (fun h ↦ absurd (Finset.mem_univ _) h),
                    Finset.sum_eq_single k₀ (fun k _ hk ↦ Finset.sum_eq_zero fun s _ ↦
                      hf i₀ k s (Or.inr (Or.inl hk))) (fun h ↦ absurd (Finset.mem_univ _) h),
                    Finset.sum_eq_single ⟨0, inst.batteryCap_pos b⟩
                      (fun s _ hs ↦ hf i₀ k₀ s (Or.inr (Or.inr fun h ↦ hs (Fin.ext h))))
                      (fun h ↦ absurd (Finset.mem_univ _) h)]
                refine ⟨fun t ↦ ?_, fun t s hs1 hs2 ↦ ?_, fun t ↦ ?_, ?_⟩
                · dsimp only
                  rw [hsum_ik (fun i k s' ↦ y.toReal.z r b i k s'
                    (t - ((inst.chargeTime r b i k s' : ℕ) : ZMod inst.numIntervals)))
                    (fun i k s' h ↦ by rcases h with h | h | h <;> simp [y, h])]; simp [y]
                · have hz : ∑ i : I, ∑ k : K, y.toReal.z r b i k ⟨s, hs2⟩ t = 0 :=
                    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
                      have : s ≠ 0 := by omega
                      simp [y, this]
                  rw [hz]; simp [y]
                · dsimp only
                  have h0 : ∑ i : I, ∑ k : K, y.toReal.z r b i k
                      ⟨0, inst.batteryCap_pos b⟩ t = (D : ℝ) := by
                    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ Finset.sum_eq_zero fun _ _ ↦
                        by simp [y, hi]) (fun h ↦ absurd (Finset.mem_univ _) h),
                      Finset.sum_eq_single k₀ (fun k _ hk ↦ by simp [y, hk])
                        (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [y]
                  rw [h0]; simp [y]
                · rw [hsum_ik (fun i k s ↦ ∑ l ∈ Finset.range (inst.chargeTime r b i k s),
                    y.toReal.z r b i k s (-((l : ℕ) : ZMod inst.numIntervals)))
                    (fun i k s h ↦ Finset.sum_eq_zero fun _ _ ↦ by
                      rcases h with h | h | h <;> simp [y, h])]
                  simp only [OperationalVars.map_w, OperationalVars.map_v, OperationalVars.map_z,
                    y, ηBar, ↓reduceIte, and_self, Nat.cast_zero, Finset.sum_const,
                    Finset.card_univ, Fintype.card_fin, Finset.card_range, nsmul_eq_mul,
                    Nat.cast_mul, Nat.cast_add]; linarith
              · rw [show ηBar b = 0 by simp [ηBar, hb]]
                exact inst.zero_isDepotBebFlow (y := y) (fun _ _ ↦ by simp [y, hb])
                  (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ by simp [y, hb])
          exact hne1 ⟨∑ b : B, ηBar b, ηBar, 0, 0, y, hfeas1, rfl⟩
        · obtain ⟨_, ηBar, ηTilde, ηHat, y, hfeas2, _⟩ := hne2
          have hw0 : ∀ b s t, y.w r b s t = 0 := fun b s t ↦ by
            have hcons := inst.sum_w_eq_sum_sub_batteryCap_mul_z_of_flow (hfeas2.2.2.1 b)
            have hrhs : ∑ s' : Fin (inst.batteryCap b), (inst.batteryCap b - s'.1 : ℝ) *
                ∑ t' : ZMod inst.numIntervals, ∑ i : I, ∑ k : K, y.toReal.z r b i k s' t' = 0 :=
              Finset.sum_eq_zero fun s' _ ↦ by
                have hi : ∑ t' : ZMod inst.numIntervals,
                    ∑ i : I, ∑ k : K, y.toReal.z r b i k s' t' = 0 :=
                  Finset.sum_eq_zero fun _ _ ↦ by
                    by_cases hI : Nonempty I
                    · have : IsEmpty K := not_nonempty_iff.mp fun hK ↦ hIK ⟨hI, hK⟩; simp
                    · have : IsEmpty I := not_nonempty_iff.mp hI; simp
                rw [hi, mul_zero]
            rw [hrhs] at hcons
            have hle : y.toReal.w r b s t ≤
                ∑ s' : Fin (inst.batteryCap b), ∑ t' : ZMod inst.numIntervals,
                  y.toReal.w r b s' t' :=
              (Finset.single_le_sum
                  (fun _ _ ↦ by simp only [OperationalVars.map_w]; exact Nat.cast_nonneg _)
                  (Finset.mem_univ t)).trans
                (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
                    simp only [OperationalVars.map_w]; exact Nat.cast_nonneg _)
                  (Finset.mem_univ s))
            have hle' := hle.trans hcons.le; simp only [OperationalVars.map_w] at hle'
            simpa using hle'
          let y0 : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ :=
            { w := fun _ _ _ _ ↦ 0, v := fun _ _ _ _ ↦ 0, z := fun _ _ _ _ _ _ ↦ 0
              wTilde := y.wTilde, wHat := y.wHat }
          have h0 := inst.minDepotFleetLB_le_of_feasible
            (ηBar := fun _ ↦ 0) (ηTilde := ηTilde) (ηHat := ηHat) (y := y0)
            ⟨hfeas2.1, fun t ↦ by
              have hs0 : ∑ b : B, ∑ s : Fin (inst.batteryCap b), y.w r b s t = 0 :=
                Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun s _ ↦ hw0 b s t
              simpa [y0, hs0] using hfeas2.2.1 t,
              fun _ ↦ inst.zero_isDepotBebFlow (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
                (fun _ _ _ _ ↦ rfl), hfeas2.2.2.2.1, hfeas2.2.2.2.2⟩
          simp only [Finset.sum_const_zero] at h0; omega
      · have : IsEmpty B := not_nonempty_iff.mp hB
        obtain ⟨_, _, _, _, _, hfeas2, _⟩ := hne2
        have h0 := inst.minDepotFleetLB_le_of_feasible hfeas2
        simp only [Finset.univ_eq_empty, Finset.sum_empty] at h0; omega
    · rw [minDepotFleetLB_def]
      change sInf (S m₂) ≤ inst.minDepotFleetLB p r m₁
      rw [Set.not_nonempty_iff_eq_empty.mp hne2, Nat.sInf_empty]; exact Nat.zero_le _

/-- Point set `\mathcal{M}_{pr} = \{(m, \bar{\eta}^{\mathrm{LB}}_{pr}(m))\}_{m=0}^{D_{pr}}`
(`main_revision_arxiv.tex:413`). -/
def fleetSizePoints (p : Fin inst.numPeriods) (r : R) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | ∃ m : ℕ, m ≤ inst.peakRouteDemand p r ∧
    q = ((m : ℝ), (inst.minDepotFleetLB p r m : ℝ))}

lemma fleetSizePoints_def (p : Fin inst.numPeriods) (r : R) :
    inst.fleetSizePoints p r = {q : ℝ × ℝ | ∃ m : ℕ, m ≤ inst.peakRouteDemand p r ∧
      q = ((m : ℝ), (inst.minDepotFleetLB p r m : ℝ))} := (rfl)

@[simp] lemma mem_fleetSizePoints_iff {p : Fin inst.numPeriods} {r : R} {q : ℝ × ℝ} :
    q ∈ inst.fleetSizePoints p r ↔ ∃ m : ℕ, m ≤ inst.peakRouteDemand p r ∧
      q = ((m : ℝ), (inst.minDepotFleetLB p r m : ℝ)) := Iff.rfl

/-- Epigraph `\mathrm{epi}(\mathcal{M}_{pr})` over `0 \le m \le D_{pr}`
(`main_revision_arxiv.tex:413-416`). -/
def fleetSizeEpigraph (p : Fin inst.numPeriods) (r : R) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | ∃ m : ℕ, m ≤ inst.peakRouteDemand p r ∧
    q.1 = (m : ℝ) ∧ (inst.minDepotFleetLB p r m : ℝ) ≤ q.2}

lemma fleetSizeEpigraph_def (p : Fin inst.numPeriods) (r : R) :
    inst.fleetSizeEpigraph p r = {q : ℝ × ℝ | ∃ m : ℕ, m ≤ inst.peakRouteDemand p r ∧
      q.1 = (m : ℝ) ∧ (inst.minDepotFleetLB p r m : ℝ) ≤ q.2} := (rfl)

@[simp] lemma mem_fleetSizeEpigraph_iff {p : Fin inst.numPeriods} {r : R} {q : ℝ × ℝ} :
    q ∈ inst.fleetSizeEpigraph p r ↔ ∃ m : ℕ, m ≤ inst.peakRouteDemand p r ∧
      q.1 = (m : ℝ) ∧ (inst.minDepotFleetLB p r m : ℝ) ≤ q.2 := Iff.rfl

/-- Horizontally extended epigraph of `minDepotFleetLB p r` over all `m : ℕ`. -/
def fleetSizeExtendedEpigraph (p : Fin inst.numPeriods) (r : R) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | ∃ m : ℕ, q.1 = (m : ℝ) ∧ (inst.minDepotFleetLB p r m : ℝ) ≤ q.2}

lemma fleetSizeExtendedEpigraph_def (p : Fin inst.numPeriods) (r : R) :
    inst.fleetSizeExtendedEpigraph p r =
      {q : ℝ × ℝ | ∃ m : ℕ, q.1 = (m : ℝ) ∧ (inst.minDepotFleetLB p r m : ℝ) ≤ q.2} := (rfl)

@[simp] lemma mem_fleetSizeExtendedEpigraph_iff {p : Fin inst.numPeriods} {r : R} {q : ℝ × ℝ} :
    q ∈ inst.fleetSizeExtendedEpigraph p r ↔
      ∃ m : ℕ, q.1 = (m : ℝ) ∧ (inst.minDepotFleetLB p r m : ℝ) ≤ q.2 := Iff.rfl

/-- Validity of constraint `(6)` (Eq. `(6)`, `main_revision_arxiv.tex:414-416`) on the bounded
domain `\widetilde{\eta}^p_r + \widehat{\eta}^p_r \le D_{pr}`. -/
theorem mem_convexHull_fleetSizeEpigraph_of_operationalFeasible {p : Fin inst.numPeriods}
    {xp : StrategicState R B I J K}
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ}
    (hy : inst.IsOperationalFeasible p xp y) (r : R)
    (hle : xp.onRouteBeb r + xp.convBus r ≤ inst.peakRouteDemand p r) :
    (((xp.onRouteBeb r + xp.convBus r : ℕ) : ℝ), ((∑ b : B, xp.depotBeb r b : ℕ) : ℝ)) ∈
      convexHull ℝ (inst.fleetSizeEpigraph p r) :=
  subset_convexHull ℝ (inst.fleetSizeEpigraph p r) ⟨xp.onRouteBeb r + xp.convBus r, hle, rfl,
    Nat.cast_le.mpr (inst.minDepotFleetLB_le_depotBeb_of_operationalFeasible hy r)⟩

/-- Validity of the horizontally extended lower envelope `(6)` for all operationally feasible
solutions without any upper bound on `\widetilde{\eta}^p_r + \widehat{\eta}^p_r`. -/
theorem mem_convexHull_fleetSizeExtendedEpigraph_of_operationalFeasible {p : Fin inst.numPeriods}
    {xp : StrategicState R B I J K}
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ}
    (hy : inst.IsOperationalFeasible p xp y) (r : R) :
    (((xp.onRouteBeb r + xp.convBus r : ℕ) : ℝ), ((∑ b : B, xp.depotBeb r b : ℕ) : ℝ)) ∈
      convexHull ℝ (inst.fleetSizeExtendedEpigraph p r) :=
  subset_convexHull ℝ (inst.fleetSizeExtendedEpigraph p r) ⟨xp.onRouteBeb r + xp.convBus r, rfl,
    Nat.cast_le.mpr (inst.minDepotFleetLB_le_depotBeb_of_operationalFeasible hy r)⟩

/-- Every linear facet inequality `c ≤ a * u + b * v` (`0 ≤ a`, `0 ≤ b`) valid on
`\mathcal{M}_{pr}` holds for all operationally feasible BFEP solutions
(`main_revision_arxiv.tex:413-416`). -/
theorem linear_ineq_of_fleetSizePoints_valid {p : Fin inst.numPeriods}
    {xp : StrategicState R B I J K}
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ}
    (hy : inst.IsOperationalFeasible p xp y) (r : R) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hvalid : ∀ q ∈ inst.fleetSizePoints p r, c ≤ a * q.1 + b * q.2) :
    c ≤ a * ((xp.onRouteBeb r + xp.convBus r : ℕ) : ℝ) +
      b * ((∑ b' : B, xp.depotBeb r b' : ℕ) : ℝ) := by
  by_cases hle : xp.onRouteBeb r + xp.convBus r ≤ inst.peakRouteDemand p r
  · have hpt := hvalid _ ⟨xp.onRouteBeb r + xp.convBus r, hle, rfl⟩
    have hlb : (inst.minDepotFleetLB p r (xp.onRouteBeb r + xp.convBus r) : ℝ) ≤
        ((∑ b' : B, xp.depotBeb r b' : ℕ) : ℝ) :=
      Nat.cast_le.mpr (inst.minDepotFleetLB_le_depotBeb_of_operationalFeasible hy r)
    nlinarith
  · have hpt := hvalid _ ⟨inst.peakRouteDemand p r, le_rfl, rfl⟩
    rw [inst.minDepotFleetLB_eq_zero_of_ge_peakRouteDemand le_rfl, Nat.cast_zero] at hpt
    have h1 : (inst.peakRouteDemand p r : ℝ) ≤ ((xp.onRouteBeb r + xp.convBus r : ℕ) : ℝ) :=
      Nat.cast_le.mpr (le_of_not_ge hle)
    have h2 : (0 : ℝ) ≤ ((∑ b' : B, xp.depotBeb r b' : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [h2]

end FleetSizeBounds

end BFEPInstance

end Papers.arxiv_2508_05863
