module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Liu, Tianchun Li, Mengshi Lu, Pengyi
   Shi, "Dynamic Redeployment of Nurses Across Hospitals: A Sample Robust Optimization
   Approach", arXiv:2509.07387, https://arxiv.org/abs/2509.07387v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07387.LdrReformulation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimal-Value Equivalences for the LDR Linear Program (`arXiv:2509.07387`)

Continuation of Proposition 2 from Section 4.3 of
Wei Liu, Tianchun Li, Mengshi Lu, and Pengyi Shi, *Dynamic Redeployment of Nurses Across Hospitals:
A Sample Robust Optimization Approach* (`arXiv:2509.07387`,
`Nurse_transshipment_problem_2.tex`):

1. **Exact semi-infinite-to-LP infimum equality (`prop_ldr_lp_inf_eq`)**: proves equality between
   the `sInf` of the semi-infinite LDR SRO program and the `sInf` of the deterministic linear
   program `ldrLpObj` over `IsLdrLpFeasible`.
2. **LDR upper bound on full SRO optimum (`prop_reformulation_inf_le_ldr_lp_inf`)**: proves that
   the deterministic LP infimum bounds above the exact Proposition 1 epigraph optimum under
   nonnegative cost parameters.

## Main declarations

- `Papers.arxiv_2509_07387.prop_ldr_lp_inf_eq`.
- `Papers.arxiv_2509_07387.prop_reformulation_inf_le_ldr_lp_inf`.

## Source correspondence

- `Nurse_transshipment_problem_2.tex`, Section 4.3 Proposition 2
  (L1318–1378) and Appendix B.2 (L2551–2776).

Zero `sorry`s, standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2509_07387

section LdrInfEquiv

variable {L T : ℕ}

private lemma zeroT_yM_ldr_epi_feasible {N : ℕ} (spec : NetworkSpec L T)
    (hK : ∀ i, 0 ≤ spec.capacity i) (ξ : Fin N → DemandMatrix L T) (ε : ℝ) :
    let zeroT : LdrTensor L T := ⟨fun _ _ _ ↦ 0, fun _ _ _ _ _ ↦ 0⟩
    let M : ℝ := ∑ n : Fin N, ∑ t : Fin T, ∑ i : Fin L,
      max (boxUpper (ξ n) ε t i - spec.capacity i) 0
    let yM : LdrScalar L T := ⟨fun _ _ ↦ M, fun _ _ _ _ ↦ 0⟩
    IsPlannedFeasible spec 0 ∧ IsLdrDiagZero zeroT ∧
      ∀ n : Fin N, ∀ ζ ∈ sroUncertaintySet (ξ n) ε,
        IsDeployFeasible spec (evalLdrTensor zeroT ζ) ∧
        IsPointEpigraphFeasible spec 0 (evalLdrTensor zeroT ζ) (evalLdrTensor zeroT ζ)
          (evalLdrScalar yM ζ) ζ := by
  intro zeroT M yM
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hevalT (ζ : DemandMatrix L T) (t : Fin T) (i j : Fin L) :
      evalLdrTensor zeroT ζ t i j = 0 := by
    simp [evalLdrTensor_def, zeroT]
  have hevalS (ζ : DemandMatrix L T) (t : Fin T) (i : Fin L) :
      evalLdrScalar yM ζ t i = M := by
    simp [evalLdrScalar_def, yM]
  refine ⟨zeroPlanned_isPlannedFeasible spec hK, ⟨fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩,
    fun n ζ hζ ↦ ?_⟩
  refine ⟨⟨fun t i j ↦ by simp [hevalT], fun t i ↦ hevalT ζ t i i, fun t i ↦ ?_⟩,
    ⟨fun t i ↦ ?_, fun t i j ↦ by simp [hevalT], fun t i j ↦ by simp [hevalT],
      fun t i ↦ by rw [hevalS]; exact hM⟩⟩
  · simp only [activeOut_def, hevalT, Finset.sum_const_zero]
    exact hK i
  · rw [hevalS, staffingImbalance_def, activeOut_def, activeIn_def]
    simp only [hevalT, Finset.sum_const_zero, sub_zero, add_zero]
    have h1 : ζ t i - spec.capacity i ≤ max (boxUpper (ξ n) ε t i - spec.capacity i) 0 :=
      (sub_le_sub_right (le_boxUpper_of_mem hζ t i) _).trans (le_max_left _ _)
    have h2 : max (boxUpper (ξ n) ε t i - spec.capacity i) 0 ≤
        ∑ i' : Fin L, max (boxUpper (ξ n) ε t i' - spec.capacity i') 0 :=
      Finset.single_le_sum (f := fun i' : Fin L ↦ max (boxUpper (ξ n) ε t i' - spec.capacity i') 0)
        (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ i)
    have h3 : ∑ i' : Fin L, max (boxUpper (ξ n) ε t i' - spec.capacity i') 0 ≤
        ∑ t' : Fin T, ∑ i' : Fin L, max (boxUpper (ξ n) ε t' i' - spec.capacity i') 0 :=
      Finset.single_le_sum
        (f := fun t' : Fin T ↦ ∑ i' : Fin L, max (boxUpper (ξ n) ε t' i' - spec.capacity i') 0)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _) (Finset.mem_univ t)
    have h4 : ∑ t' : Fin T, ∑ i' : Fin L, max (boxUpper (ξ n) ε t' i' - spec.capacity i') 0 ≤ M :=
      Finset.single_le_sum
        (f := fun n' : Fin N ↦ ∑ t' : Fin T, ∑ i' : Fin L,
          max (boxUpper (ξ n') ε t' i' - spec.capacity i') 0)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
        (Finset.mem_univ n)
    linarith

/-- **Exact Optimal-Value Equivalence (`sInf`) in Proposition 2**: under nonnegative capacities
and nonnegative cost parameters (`hP, hE, hC, hs, hec`), the infimum of the semi-infinite LDR SRO
program over all `(a, bP, xP, yP)` equals the infimum of the deterministic linear program `ldrLpObj`
over `(a, bP, xP, yP, duals)` satisfying `IsLdrLpFeasible`. -/
theorem prop_ldr_lp_inf_eq {N : ℕ} (spec : NetworkSpec L T)
    (hP : ∀ t i j, 0 ≤ plannedUnitCost spec t i j)
    (hE : ∀ t i j, 0 ≤ emergencyUnitCost spec t i j)
    (hC : ∀ t i j, 0 ≤ spec.cancelFee * plannedUnitCost spec t i j)
    (hs : ∀ t i, 0 ≤ spec.shortageCost t i)
    (hec : ∀ t i j, 0 ≤ emergencyUnitCost spec t i j + cancelAdjUnitCost spec t i j)
    (ξ : Fin N → DemandMatrix L T) (hξ : ∀ n : Fin N, IsNonnegDemand (ξ n)) {ε : ℝ} (hε : 0 ≤ ε)
    (hK : ∀ i, 0 ≤ spec.capacity i) :
    sInf {val : ℝ | ∃ (a : TransferSchedule L T) (bP xP : LdrTensor L T) (yP : LdrScalar L T),
      IsPlannedFeasible spec a ∧ IsLdrDiagZero bP ∧
      (∀ n : Fin N, ∀ ζ ∈ sroUncertaintySet (ξ n) ε,
        IsDeployFeasible spec (evalLdrTensor bP ζ) ∧
        IsPointEpigraphFeasible spec a (evalLdrTensor bP ζ) (evalLdrTensor xP ζ)
          (evalLdrScalar yP ζ) ζ) ∧
      val = sroEpigraphObj spec ξ ε a (evalLdrTensor bP) (evalLdrTensor xP)
        (evalLdrScalar yP)} =
    sInf {val : ℝ | ∃ (a : TransferSchedule L T) (bP xP : LdrTensor L T) (yP : LdrScalar L T)
      (duals : SroLdrDualVars L T),
      IsLdrLpFeasible spec ξ ε a bP xP yP duals ∧
      val = ldrLpObj spec ξ ε a bP xP yP duals} := by
  let S_semi : Set ℝ := {val : ℝ |
    ∃ (a : TransferSchedule L T) (bP xP : LdrTensor L T) (yP : LdrScalar L T),
      IsPlannedFeasible spec a ∧ IsLdrDiagZero bP ∧
      (∀ n : Fin N, ∀ ζ ∈ sroUncertaintySet (ξ n) ε,
        IsDeployFeasible spec (evalLdrTensor bP ζ) ∧
        IsPointEpigraphFeasible spec a (evalLdrTensor bP ζ) (evalLdrTensor xP ζ)
          (evalLdrScalar yP ζ) ζ) ∧
      val = sroEpigraphObj spec ξ ε a (evalLdrTensor bP) (evalLdrTensor xP)
        (evalLdrScalar yP)}
  let S_lp : Set ℝ := {val : ℝ |
    ∃ (a : TransferSchedule L T) (bP xP : LdrTensor L T) (yP : LdrScalar L T)
      (duals : SroLdrDualVars L T),
      IsLdrLpFeasible spec ξ ε a bP xP yP duals ∧
      val = ldrLpObj spec ξ ε a bP xP yP duals}
  have hS_semi_le_of_lp : ∀ v₂ ∈ S_lp, ∃ v₁ ∈ S_semi, v₁ ≤ v₂ := by
    rintro _ ⟨a, bP, xP, yP, duals, hfeas, rfl⟩
    let v : Fin N → ℝ := fun n ↦
      ∑ k : Fin T, ∑ l : Fin L,
        (duals.nuEpi k l * boxUpper (ξ n) ε k l - duals.psiEpi k l * boxLower (ξ n) ε k l) +
      ldrEpigraphConst spec a bP xP yP
    obtain ⟨ha, hdiag, hrob⟩ := (prop_ldr_singlepolicy_reformulation spec ξ hξ hε a bP xP yP v).mpr
      ⟨duals, hfeas, fun n ↦ le_rfl⟩
    refine ⟨sroEpigraphObj spec ξ ε a (evalLdrTensor bP) (evalLdrTensor xP) (evalLdrScalar yP),
      ⟨a, bP, xP, yP, ha, hdiag, fun n ζ hζ ↦ ⟨(hrob n ζ hζ).1, (hrob n ζ hζ).2.1⟩, rfl⟩, ?_⟩
    rw [sroEpigraphObj_def, ldrLpObj_def]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg N)))
    refine Finset.sum_le_sum fun n _ ↦ ?_
    refine csSup_le ⟨_, Set.mem_image_of_mem _ (self_mem_sroUncertaintySet (hξ n) hε)⟩ ?_
    rintro _ ⟨ζ, hζ, rfl⟩
    exact (hrob n ζ hζ).2.2
  have hS_lp_le_of_semi : ∀ v₁ ∈ S_semi, ∃ v₂ ∈ S_lp, v₂ ≤ v₁ := by
    rintro _ ⟨a, bP, xP, yP, ha, hdiag, hfeas, rfl⟩
    let β := ldrEpigraphSlope spec bP xP yP
    let v : Fin N → ℝ := fun n ↦
      ∑ k : Fin T, ∑ l : Fin L,
        (max (β k l) 0 * boxUpper (ξ n) ε k l - max (-β k l) 0 * boxLower (ξ n) ε k l) +
      ldrEpigraphConst spec a bP xP yP
    have hupper (n : Fin N) : ∀ v' ∈ (fun ζ ↦ epigraphDeployCost spec a (evalLdrTensor bP ζ)
        (evalLdrTensor xP ζ) (evalLdrScalar yP ζ)) '' sroUncertaintySet (ξ n) ε, v' ≤ v n := by
      rintro _ ⟨ζ, hζ, rfl⟩
      dsimp only
      rw [ldr_epigraphDeployCost_eq]
      dsimp [v, β]
      refine add_le_add (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_) le_rfl
      have hlu := mem_sroUncertaintySet_iff.mp hζ k l
      rcases le_total 0 (ldrEpigraphSlope spec bP xP yP k l) with hβ | hβ
      · rw [max_eq_left hβ, max_eq_right (neg_nonpos.mpr hβ), zero_mul, sub_zero]
        exact mul_le_mul_of_nonneg_left hlu.2 hβ
      · rw [max_eq_right hβ, max_eq_left (neg_nonneg.mpr hβ), zero_mul, zero_sub]
        have h1 : (-ldrEpigraphSlope spec bP xP yP k l) * boxLower (ξ n) ε k l ≤
            (-ldrEpigraphSlope spec bP xP yP k l) * ζ k l :=
          mul_le_mul_of_nonneg_left hlu.1 (neg_nonneg.mpr hβ)
        linarith
    have hsup_eq (n : Fin N) :
        sSup ((fun ζ ↦ epigraphDeployCost spec a (evalLdrTensor bP ζ) (evalLdrTensor xP ζ)
          (evalLdrScalar yP ζ)) '' sroUncertaintySet (ξ n) ε) = v n := by
      let ζStar : DemandMatrix L T := fun k l ↦
        if 0 ≤ β k l then boxUpper (ξ n) ε k l else boxLower (ξ n) ε k l
      have hζStar : ζStar ∈ sroUncertaintySet (ξ n) ε := by
        rw [mem_sroUncertaintySet_iff]
        intro k l
        dsimp [ζStar]
        have hlu := boxLower_le_boxUpper (hξ n) hε k l
        split_ifs
        · exact ⟨hlu, le_rfl⟩
        · exact ⟨le_rfl, hlu⟩
      have heval : epigraphDeployCost spec a (evalLdrTensor bP ζStar) (evalLdrTensor xP ζStar)
          (evalLdrScalar yP ζStar) = v n := by
        rw [ldr_epigraphDeployCost_eq]
        dsimp [v]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        dsimp [ζStar, β]
        rcases le_total 0 (ldrEpigraphSlope spec bP xP yP k l) with hβ | hβ
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hβ h, max_eq_left hβ,
            max_eq_right (neg_nonpos.mpr hβ)]
          ring
        · by_cases hβ0 : ldrEpigraphSlope spec bP xP yP k l = 0
          · simp [hβ0]
          · have hneg : ¬ 0 ≤ ldrEpigraphSlope spec bP xP yP k l := fun h ↦ hβ0 (le_antisymm hβ h)
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hneg, max_eq_right hβ,
              max_eq_left (neg_nonneg.mpr hβ)]
            ring
      refine le_antisymm (csSup_le ⟨_, Set.mem_image_of_mem _ hζStar⟩ (hupper n)) ?_
      exact le_csSup ⟨v n, hupper n⟩ (heval ▸ Set.mem_image_of_mem _ hζStar)
    have hrob : ∀ n : Fin N, ∀ ζ ∈ sroUncertaintySet (ξ n) ε,
        IsDeployFeasible spec (evalLdrTensor bP ζ) ∧
        IsPointEpigraphFeasible spec a (evalLdrTensor bP ζ) (evalLdrTensor xP ζ)
          (evalLdrScalar yP ζ) ζ ∧
        epigraphDeployCost spec a (evalLdrTensor bP ζ) (evalLdrTensor xP ζ)
          (evalLdrScalar yP ζ) ≤ v n := by
      intro n ζ hζ
      refine ⟨(hfeas n ζ hζ).1, (hfeas n ζ hζ).2, ?_⟩
      rw [← hsup_eq n]
      exact le_csSup ⟨v n, hupper n⟩ (Set.mem_image_of_mem _ hζ)
    obtain ⟨duals, hlp, hle⟩ := (prop_ldr_singlepolicy_reformulation spec ξ hξ hε a bP xP yP v).mp
      ⟨ha, hdiag, hrob⟩
    refine ⟨ldrLpObj spec ξ ε a bP xP yP duals, ⟨a, bP, xP, yP, duals, hlp, rfl⟩, ?_⟩
    rw [ldrLpObj_def, sroEpigraphObj_def]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg N)))
    refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [hsup_eq n]
    exact hle n
  have hS_semi_ne : S_semi.Nonempty := by
    let zeroT : LdrTensor L T := ⟨fun _ _ _ ↦ 0, fun _ _ _ _ _ ↦ 0⟩
    let M : ℝ := ∑ n : Fin N, ∑ t : Fin T, ∑ i : Fin L,
      max (boxUpper (ξ n) ε t i - spec.capacity i) 0
    let yM : LdrScalar L T := ⟨fun _ _ ↦ M, fun _ _ _ _ ↦ 0⟩
    obtain ⟨ha0, hdiag0, hrob0⟩ := zeroT_yM_ldr_epi_feasible spec hK ξ ε
    exact ⟨sroEpigraphObj spec ξ ε 0 (evalLdrTensor zeroT) (evalLdrTensor zeroT)
        (evalLdrScalar yM),
      0, zeroT, zeroT, yM, ha0, hdiag0, hrob0, rfl⟩
  have hS_lp_ne : S_lp.Nonempty := by
    obtain ⟨v₁, hv₁⟩ := hS_semi_ne
    obtain ⟨v₂, hv₂, _⟩ := hS_lp_le_of_semi v₁ hv₁
    exact ⟨v₂, hv₂⟩
  have hS_semi_nonneg : ∀ v₁ ∈ S_semi, 0 ≤ v₁ := by
    rintro _ ⟨a, bP, xP, yP, ha, _, hrob, rfl⟩
    have hb : IsPolicyFeasible spec (⋃ n : Fin N, sroUncertaintySet (ξ n) ε) (evalLdrTensor bP) :=
      ⟨evalLdrTensor_isNonanticipative bP, fun ζ hζ ↦ by
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hζ
        exact (hrob n ζ hn).1⟩
    have hepi : IsEpigraphPolicyFeasible spec ξ ε a
        (evalLdrTensor bP) (evalLdrTensor xP) (evalLdrScalar yP) :=
      ⟨hb, evalLdrTensor_isNonanticipative xP, evalLdrScalar_isNonanticipative yP,
        fun n ζ hζ ↦ (hrob n ζ hζ).2⟩
    have hbdd2 := fun n ↦ epigraphDeployCost_ldr_bddAbove spec a bP xP yP (ξ n) ε
    have hbdd1 : ∀ n : Fin N, BddAbove ((fun ζ ↦ deployCost spec a (evalLdrTensor bP ζ) ζ) ''
        sroUncertaintySet (ξ n) ε) := by
      intro n
      obtain ⟨M, hM⟩ := hbdd2 n
      refine ⟨M, ?_⟩
      rintro _ ⟨ζ, hζ, rfl⟩
      exact (deployCost_le_epigraphDeployCost spec hs hec (hrob n ζ hζ).2).trans
        (hM (Set.mem_image_of_mem _ hζ))
    exact (sroPolicyObj_nonneg spec hP hE hC hs ξ hξ hε a ha (evalLdrTensor bP) hb hbdd1).trans
      (prop_reformulation_policy_le spec hs hec ξ hξ hε a
        (evalLdrTensor bP) (evalLdrTensor xP) (evalLdrScalar yP) hepi hbdd2)
  have hB : BddBelow S_semi := ⟨0, hS_semi_nonneg⟩
  have hB2 : BddBelow S_lp := by
    refine ⟨0, ?_⟩
    rintro v₂ hv₂
    obtain ⟨v₁, hv₁, h12⟩ := hS_semi_le_of_lp v₂ hv₂
    exact (hS_semi_nonneg v₁ hv₁).trans h12
  change sInf S_semi = sInf S_lp
  refine le_antisymm (le_csInf hS_lp_ne fun v₂ hv₂ ↦ ?_) (le_csInf hS_semi_ne fun v₁ hv₁ ↦ ?_)
  · obtain ⟨v₁, hv₁, h12⟩ := hS_semi_le_of_lp v₂ hv₂
    exact (csInf_le hB hv₁).trans h12
  · obtain ⟨v₂, hv₂, h21⟩ := hS_lp_le_of_semi v₁ hv₁
    exact (csInf_le hB2 hv₂).trans h21

/-- **LDR upper bound relative to full Proposition 1 epigraph optimum**: restricting the adaptive
recourse policies `(b, x, y)` in Proposition 1 to affine linear decision rules
(`prop_ldr_lp_inf_eq`) yields a conservative upper bound whenever cost parameters satisfy the
paper's nonnegativity conditions (`hP, hE, hC, hs, hec`). -/
theorem prop_reformulation_inf_le_ldr_lp_inf {N : ℕ} (spec : NetworkSpec L T)
    (hP : ∀ t i j, 0 ≤ plannedUnitCost spec t i j)
    (hE : ∀ t i j, 0 ≤ emergencyUnitCost spec t i j)
    (hC : ∀ t i j, 0 ≤ spec.cancelFee * plannedUnitCost spec t i j)
    (hs : ∀ t i, 0 ≤ spec.shortageCost t i)
    (hec : ∀ t i j, 0 ≤ emergencyUnitCost spec t i j + cancelAdjUnitCost spec t i j)
    (ξ : Fin N → DemandMatrix L T) (hξ : ∀ n : Fin N, IsNonnegDemand (ξ n)) {ε : ℝ} (hε : 0 ≤ ε)
    (hK : ∀ i, 0 ≤ spec.capacity i) :
    sInf {v : ℝ | ∃ (a : TransferSchedule L T)
      (b x : DemandMatrix L T → TransferSchedule L T) (y : DemandMatrix L T → DemandMatrix L T),
      IsPlannedFeasible spec a ∧
      IsEpigraphPolicyFeasible spec ξ ε a b x y ∧
      (∀ n : Fin N, BddAbove ((fun ζ ↦ epigraphDeployCost spec a (b ζ) (x ζ) (y ζ)) ''
        sroUncertaintySet (ξ n) ε)) ∧
      v = sroEpigraphObj spec ξ ε a b x y} ≤
    sInf {val : ℝ | ∃ (a : TransferSchedule L T) (bP xP : LdrTensor L T) (yP : LdrScalar L T)
      (duals : SroLdrDualVars L T),
      IsLdrLpFeasible spec ξ ε a bP xP yP duals ∧
      val = ldrLpObj spec ξ ε a bP xP yP duals} := by
  let S_epi : Set ℝ := {v : ℝ | ∃ (a : TransferSchedule L T)
      (b x : DemandMatrix L T → TransferSchedule L T) (y : DemandMatrix L T → DemandMatrix L T),
      IsPlannedFeasible spec a ∧
      IsEpigraphPolicyFeasible spec ξ ε a b x y ∧
      (∀ n : Fin N, BddAbove ((fun ζ ↦ epigraphDeployCost spec a (b ζ) (x ζ) (y ζ)) ''
        sroUncertaintySet (ξ n) ε)) ∧
      v = sroEpigraphObj spec ξ ε a b x y}
  let S_semi : Set ℝ := {val : ℝ |
    ∃ (a : TransferSchedule L T) (bP xP : LdrTensor L T) (yP : LdrScalar L T),
      IsPlannedFeasible spec a ∧ IsLdrDiagZero bP ∧
      (∀ n : Fin N, ∀ ζ ∈ sroUncertaintySet (ξ n) ε,
        IsDeployFeasible spec (evalLdrTensor bP ζ) ∧
        IsPointEpigraphFeasible spec a (evalLdrTensor bP ζ) (evalLdrTensor xP ζ)
          (evalLdrScalar yP ζ) ζ) ∧
      val = sroEpigraphObj spec ξ ε a (evalLdrTensor bP) (evalLdrTensor xP)
        (evalLdrScalar yP)}
  have hsub : S_semi ⊆ S_epi := by
    rintro v ⟨a, bP, xP, yP, ha, _, hrob, rfl⟩
    refine ⟨a, evalLdrTensor bP, evalLdrTensor xP, evalLdrScalar yP, ha, ?_,
      fun n ↦ epigraphDeployCost_ldr_bddAbove spec a bP xP yP (ξ n) ε, rfl⟩
    refine ⟨⟨evalLdrTensor_isNonanticipative bP, fun ζ hζ ↦ ?_⟩,
      evalLdrTensor_isNonanticipative xP, evalLdrScalar_isNonanticipative yP,
      fun n ζ hζ ↦ (hrob n ζ hζ).2⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hζ
    exact (hrob n ζ hn).1
  have hS_semi_ne : S_semi.Nonempty := by
    let zeroT : LdrTensor L T := ⟨fun _ _ _ ↦ 0, fun _ _ _ _ _ ↦ 0⟩
    let M : ℝ := ∑ n : Fin N, ∑ t : Fin T, ∑ i : Fin L,
      max (boxUpper (ξ n) ε t i - spec.capacity i) 0
    let yM : LdrScalar L T := ⟨fun _ _ ↦ M, fun _ _ _ _ ↦ 0⟩
    obtain ⟨ha0, hdiag0, hrob0⟩ := zeroT_yM_ldr_epi_feasible spec hK ξ ε
    exact ⟨sroEpigraphObj spec ξ ε 0 (evalLdrTensor zeroT) (evalLdrTensor zeroT)
        (evalLdrScalar yM),
      0, zeroT, zeroT, yM, ha0, hdiag0, hrob0, rfl⟩
  have hS_epi_bdd : BddBelow S_epi := by
    refine ⟨0, ?_⟩
    rintro _ ⟨a, b, x, y, ha, hepi, hbdd2, rfl⟩
    have hbdd1 : ∀ n : Fin N, BddAbove ((fun ζ ↦ deployCost spec a (b ζ) ζ) ''
        sroUncertaintySet (ξ n) ε) := by
      intro n
      obtain ⟨M, hM⟩ := hbdd2 n
      refine ⟨M, ?_⟩
      rintro _ ⟨ζ, hζ, rfl⟩
      exact (deployCost_le_epigraphDeployCost spec hs hec (hepi.2.2.2 n ζ hζ)).trans
        (hM (Set.mem_image_of_mem _ hζ))
    exact (sroPolicyObj_nonneg spec hP hE hC hs ξ hξ hε a ha b hepi.1 hbdd1).trans
      (prop_reformulation_policy_le spec hs hec ξ hξ hε a b x y hepi hbdd2)
  rw [← prop_ldr_lp_inf_eq spec hP hE hC hs hec ξ hξ hε hK]
  exact csInf_le_csInf hS_epi_bdd hS_semi_ne hsub

end LdrInfEquiv

end Papers.arxiv_2509_07387
