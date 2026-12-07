module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yajing Chen, Yanrong Li, Xiao-Lin Wang,
   Zhi-Sheng Ye, "Joint Bundle Design and Pricing for Extended Warranty Providers Servicing
   Multi-Tier Products", arXiv:2501.18203v2, https://arxiv.org/abs/2501.18203v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18203.Hardness
public import Papers.arxiv_2501_18203.ITS
public import Papers.arxiv_2501_18203.MISOCP
public import Papers.arxiv_2501_18203.Model

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Genuine-Carrier Counterexamples for Formalization Notes

Formalizes compiling genuine-carrier counterexamples under standard Lean axioms for the compiled
mathematical discrepancies in Chen, Li, Wang, and Ye (`arXiv:2501.18203v2`, `IISE-Trans.tex`):

1. **Note 1 (`erratumInvertedThetaCAP`, `erratum_invertedThetaCAP_not_mem`)**: using the
   printed inverted advertising cost `θ_i = ((C + 1)^2 / 2) c_i` in the Appendix C reduction maps
   the `Partition` yes-instance `[5, 5, 2, 2]` (`C = 7`) to a `CAP` no-instance.
2. **Note 2 (`erratumPrintedTargetCAP`, `erratum_printedTargetCAP_false_positive`)**: using the
   printed threshold `K = (2 C^2 - 2 C) / (C + 1)^2` with corrected `θ_i = 2 c_i / (C + 1)^2` maps
   the `Partition` no-instance `[4, 3, 3]` (`C = 5`) to a `CAP` yes-instance.
3. **Note 3 (`erratum_capReducedF_deriv_neg_at_6`)**: for `C = 5` and `z = 6 > C`, the
   derivative `F'(6)` of `capReducedF 5` is strictly negative (not positive).
4. **Note 5a (`erratumNegRHatParams`, `erratum_prop2_fails_without_RHat_nonneg`)**: without
   `∀ j, 0 ≤ RHat M j`, a `HasValidDomain` instance with `RHat M 0 = -1 < 0` admits a globally
   optimal `JDPEW-MISOCP` solution whose rotated cone is strictly slack (`t 0 * w 0 = 3 > 1`) and
   whose underlying `(X, y, Z, P)` is strictly suboptimal for `JDPEW`.
5. **Note 5b (`erratumNegPrefParams`, `erratum_misocp_infeasible_of_neg_prefWeight`)**: without
   nonnegative preference weights `prefWeight ≥ 0`, a `JDPEW`-feasible instance with positive
   choice denominator `choiceDenom > 0` and `RHat > 0` makes `JDPEW-MISOCP` infeasible.
6. **Note 6 (`erratumProp4Params`, `erratum_prop4_part_b_requires_feasibility`,
   `erratum_prop4_part_a_requires_feasibility`,
   `erratum_prop4_stabilized_its_requires_feasibility`)**: on a concrete `HasTightConicDomain`
   multi-tier witness (matching `sampleParams`) and its stabilized block-optimal ITS iterate,
   omitting design feasibility constraints in Proposition 4(b) or pricing feasibility constraints
   in Proposition 4(a) allows strictly higher objective values over raw binary/nonnegative
   variables.

## Source correspondence

Corresponds to `## Formalization Notes` in `Papers/arxiv_2501_18203/README.md` and
`IISE-Trans.tex` (`arXiv:2501.18203v2`): Appendix C (`IISE-Trans.tex:1202–1301`), Section 4.1
(`IISE-Trans.tex:449–479`), and Section 4.2 (`IISE-Trans.tex:523–529`).
-/

public section

namespace Papers.arxiv_2501_18203

open Computability Optimization PaperLib.Optimization

/-! ### Notes 1–3: Appendix C (`CAP` Reduction and Derivative Sign) -/

/-- `CAP` instance for `[5, 5, 2, 2]` (`C = 7`) using the printed inverted advertising cost
`θ_i = ((C + 1)^2 / 2) c_i = 32 c_i` and the true target `2 C^2 / (C + 1)^2 = 98 / 64`. -/
def erratumInvertedThetaCAP : CAPInstance where
  items := [5, 5, 2, 2].map fun c ↦
    { u1 := c, u2 := 2 * c, r1 := 1, r2 := 3, thetaNum := 64 * c }
  u01 := 1
  u02 := 2
  thetaDen := 2
  targetNum := 2 * 7 * 7
  targetDen := 8 * 8

/-- Definitional unfolding of `erratumInvertedThetaCAP`. -/
lemma erratumInvertedThetaCAP_def :
    erratumInvertedThetaCAP =
      { items := [5, 5, 2, 2].map fun c ↦
          { u1 := c, u2 := 2 * c, r1 := 1, r2 := 3, thetaNum := 64 * c }
        u01 := 1
        u02 := 2
        thetaDen := 2
        targetNum := 2 * 7 * 7
        targetDen := 8 * 8 } := by rfl

/-- Note 1: `[5, 5, 2, 2]` is a `posPartitionLanguage` yes-instance, yet with the printed
inverted advertising cost `θ_i = ((C + 1)^2 / 2) c_i`, `erratumInvertedThetaCAP ∉ capLanguage`. -/
theorem erratum_invertedThetaCAP_not_mem :
    [5, 5, 2, 2] ∈ Computability.posPartitionLanguage ∧ erratumInvertedThetaCAP ∉ capLanguage := by
  refine ⟨partition_witness_5522.2.2.1, fun hmem ↦ ?_⟩
  rw [mem_capLanguage_iff] at hmem
  obtain ⟨_, _, _, _, x1, x2, y, hfeas, hge⟩ := hmem
  have hdiag := capObj_le_diag erratumInvertedThetaCAP x1 x2 y (by decide) (by decide)
    (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl) hfeas
  set z : ℝ := ∑ i : Fin erratumInvertedThetaCAP.items.length,
    (erratumInvertedThetaCAP.items[i].u1 : ℝ) * y i
  have hfeas' := isCAPFeasible_iff.mp hfeas
  have hy_nonneg : ∀ i, 0 ≤ y i := fun i ↦ (hfeas'.2.2.1 i).nonneg
  have hz_nonneg : 0 ≤ z :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hy_nonneg i)
  have hs1 : ∑ i : Fin erratumInvertedThetaCAP.items.length,
      (erratumInvertedThetaCAP.items[i].u1 : ℝ) *
        (erratumInvertedThetaCAP.items[i].r1 : ℝ) * y i = z :=
    Finset.sum_congr rfl fun i _ ↦ by
      fin_cases i <;> norm_num [erratumInvertedThetaCAP]
  have hs2 : ∑ i : Fin erratumInvertedThetaCAP.items.length,
      (erratumInvertedThetaCAP.items[i].u2 : ℝ) *
        (erratumInvertedThetaCAP.items[i].r2 : ℝ) * y i = 6 * z := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    fin_cases i <;> norm_num [erratumInvertedThetaCAP] <;> ring
  have hs3 : ∑ i : Fin erratumInvertedThetaCAP.items.length,
      (erratumInvertedThetaCAP.items[i].u2 : ℝ) * y i = 2 * z := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    fin_cases i <;> norm_num [erratumInvertedThetaCAP] <;> ring
  have hs4 : ∑ i : Fin erratumInvertedThetaCAP.items.length,
      ((erratumInvertedThetaCAP.items[i].thetaNum : ℝ) /
        (erratumInvertedThetaCAP.thetaDen : ℝ)) * y i = ((7 + 1 : ℝ) ^ 2 / 2) * z := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    fin_cases i <;> norm_num [erratumInvertedThetaCAP] <;> ring
  have hobj_eq : capObj erratumInvertedThetaCAP y y y =
      (1 / 2 : ℝ) * (z / (1 + z)) + (1 / 2 : ℝ) * ((6 * z) / (2 + 2 * z)) -
        ((7 + 1 : ℝ) ^ 2 / 2) * z := by
    rw [capObj_def, hs1, hs2, hs3, hs4]
    have hu01 : (erratumInvertedThetaCAP.u01 : ℝ) = 1 := by norm_num [erratumInvertedThetaCAP]
    have hu02 : (erratumInvertedThetaCAP.u02 : ℝ) = 2 := by norm_num [erratumInvertedThetaCAP]
    rw [hu01, hu02]
  have hle_zero : capObj erratumInvertedThetaCAP y y y ≤ 0 := by
    rcases hz_nonneg.eq_or_lt with hz0 | hzpos
    · rw [hobj_eq, ← hz0]; norm_num
    · rw [hobj_eq]
      exact (erratum_inverted_theta_neg (C := 7) (by norm_num) hzpos).le
  have htarget_pos : (0 : ℝ) < (erratumInvertedThetaCAP.targetNum : ℝ) /
      (erratumInvertedThetaCAP.targetDen : ℝ) := by
    norm_num [erratumInvertedThetaCAP]
  linarith

/-- `CAP` instance for `[4, 3, 3]` (`C = 5`) using the corrected advertising cost
`θ_i = 2 c_i / (C + 1)^2 = 2 c_i / 36` and the printed target
`K = (2 C^2 - 2 C) / (C + 1)^2 = 40 / 36`. -/
def erratumPrintedTargetCAP : CAPInstance where
  items := [4, 3, 3].map fun c ↦
    { u1 := c, u2 := 2 * c, r1 := 1, r2 := 3, thetaNum := 2 * c }
  u01 := 1
  u02 := 2
  thetaDen := 36
  targetNum := 2 * 5 * 5 - 2 * 5
  targetDen := 36

/-- Definitional unfolding of `erratumPrintedTargetCAP`. -/
lemma erratumPrintedTargetCAP_def :
    erratumPrintedTargetCAP =
      { items := [4, 3, 3].map fun c ↦
          { u1 := c, u2 := 2 * c, r1 := 1, r2 := 3, thetaNum := 2 * c }
        u01 := 1
        u02 := 2
        thetaDen := 36
        targetNum := 2 * 5 * 5 - 2 * 5
        targetDen := 36 } := by rfl

/-- Note 2: `[4, 3, 3]` is a `posPartitionLanguage` no-instance, yet with the printed target
`K = (2 C^2 - 2 C) / (C + 1)^2`, `erratumPrintedTargetCAP ∈ capLanguage` via `![1, 0, 0]`. -/
theorem erratum_printedTargetCAP_false_positive :
    [4, 3, 3] ∉ Computability.posPartitionLanguage ∧ erratumPrintedTargetCAP ∈ capLanguage := by
  refine ⟨fun h ↦ partition_witness_433.2.2.1 ((mem_posPartitionLanguage_iff [4, 3, 3]).mp h).2.2,
    ?_⟩
  rw [mem_capLanguage_iff]
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  let v : Fin erratumPrintedTargetCAP.items.length → ℝ := fun i ↦ if i.1 = 0 then 1 else 0
  refine ⟨v, v, v, isCAPFeasible_iff.mpr ?_, ?_⟩
  · refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    · fin_cases i <;> simp [v, isBinary_iff]
    · fin_cases i <;> simp [v, isBinary_iff]
    · fin_cases i <;> simp [v, isBinary_iff]
  · rw [capObj_def]
    have hsum_v : ∀ f : Fin erratumPrintedTargetCAP.items.length → ℝ,
        ∑ i, f i * v i = f ⟨0, by decide⟩ := fun f ↦ by
      rw [Finset.sum_eq_single ⟨0, by decide⟩
        (fun i _ hi ↦ by
          have hne : i.1 ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
          simp [v, hne])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [v]
    simp only [hsum_v]
    norm_num [erratumPrintedTargetCAP]

/-- Note 3: at `C = 5` and `z = 6 > C`, the derivative of `capReducedF 5` is strictly negative
(contradicting the sign stated for `z > C` in Appendix C). -/
theorem erratum_capReducedF_deriv_neg_at_6 :
    HasDerivAt (capReducedF 5) (2 / (1 + 6 : ℝ) ^ 2 - 2 / (5 + 1 : ℝ) ^ 2) 6 ∧
      2 / (1 + 6 : ℝ) ^ 2 - 2 / (5 + 1 : ℝ) ^ 2 < 0 :=
  ⟨hasDerivAt_capReducedF 5 6 (by norm_num), capReducedF_deriv_neg (by norm_num) (by norm_num)⟩

/-! ### Note 5a: Proposition 2 Without `RHat ≥ 0` -/

/-- Valid-domain `JDPEW` instance with strictly positive economic parameters and
`RHat M 0 = -1 < 0`: three contracts `{0}`, `{1}`, `{0, 1}` over two subsystems, one customer
group, and one discount level `d_0 = 1`. -/
noncomputable def erratumNegRHatParams : JDPEWParams (Fin 3) (Fin 1) (Fin 2) (Fin 1) where
  incl := fun i k ↦
    match i.1, k.1 with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => 1
    | _, _ => 1
  lam := fun _ ↦ 1
  val := fun _ _ ↦ 11
  u0 := fun _ ↦ 10
  initPrice := fun _ _ ↦ 1
  beta := fun _ ↦ 1
  failProb := fun _ _ ↦ 1
  failCost := fun _ _ ↦ 2
  disc := fun _ ↦ 1
  theta := 1

/-- Definitional unfolding of `erratumNegRHatParams`. -/
lemma erratumNegRHatParams_def :
    erratumNegRHatParams =
      { incl := fun i k ↦
          match i.1, k.1 with
          | 0, 0 => 1
          | 0, 1 => 0
          | 1, 0 => 0
          | 1, 1 => 1
          | _, _ => 1
        lam := fun _ ↦ 1
        val := fun _ _ ↦ 11
        u0 := fun _ ↦ 10
        initPrice := fun _ _ ↦ 1
        beta := fun _ ↦ 1
        failProb := fun _ _ ↦ 1
        failCost := fun _ _ ↦ 2
        disc := fun _ ↦ 1
        theta := 1 } := by rfl

/-- `erratumNegRHatParams` satisfies all standing `JDPEW` domain hypotheses (`HasValidDomain`). -/
theorem erratumNegRHatParams_hasValidDomain : erratumNegRHatParams.HasValidDomain where
  incl_binary i k := by fin_cases i <;> fin_cases k <;> simp [erratumNegRHatParams, isBinary_iff]
  lam_nonneg j := by fin_cases j; norm_num [erratumNegRHatParams]
  lam_sum_eq_one := by norm_num [erratumNegRHatParams]
  val_nonneg k j := by fin_cases k <;> fin_cases j <;> norm_num [erratumNegRHatParams]
  u0_pos j := by fin_cases j; norm_num [erratumNegRHatParams]
  initPrice_nonneg k j := by fin_cases k <;> fin_cases j <;> norm_num [erratumNegRHatParams]
  beta_pos j := by fin_cases j; norm_num [erratumNegRHatParams]
  failProb_mem_Icc k j := by fin_cases k <;> fin_cases j <;> norm_num [erratumNegRHatParams]
  failCost_nonneg k j := by fin_cases k <;> fin_cases j <;> norm_num [erratumNegRHatParams]
  disc_mem_Icc h := by fin_cases h; norm_num [erratumNegRHatParams]
  prefWeight_nonneg i j h := by
    fin_cases i <;> fin_cases j <;> fin_cases h <;>
      norm_num [VHat_def, PHat_def, erratumNegRHatParams, Fin.sum_univ_two]

/-- The upper margin benchmark `RHat` of `erratumNegRHatParams` is `-1`. -/
theorem erratumNegRHatParams_RHat_neg : RHat erratumNegRHatParams 0 = -1 := by
  rw [RHat_def]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    fin_cases i <;> norm_num [PHat_def, CHat_def, erratumNegRHatParams, Fin.sum_univ_two]
  · have h0 := Finset.le_sup'
      (fun i : Fin 3 ↦ PHat erratumNegRHatParams i 0 - CHat erratumNegRHatParams i 0)
      (Finset.mem_univ (0 : Fin 3))
    have hv : PHat erratumNegRHatParams 0 0 - CHat erratumNegRHatParams 0 0 = -1 := by
      norm_num [PHat_def, CHat_def, erratumNegRHatParams, Fin.sum_univ_two]
    linarith

/-- Design `A` for `erratumNegRHatParams`: offer the two single-subsystem contracts `{0, 1}`. -/
def erratumNegXA : Fin 3 → Fin 1 → ℝ := fun i _ ↦ if i.1 = 2 then 0 else 1

/-- Definitional unfolding of `erratumNegXA`. -/
lemma erratumNegXA_def : erratumNegXA = fun i _ ↦ if i.1 = 2 then (0 : ℝ) else 1 := by rfl

/-- Advertising vector for design `A` (`{0, 1}`). -/
def erratumNegYA : Fin 3 → ℝ := fun i ↦ if i.1 = 2 then 0 else 1

/-- Definitional unfolding of `erratumNegYA`. -/
lemma erratumNegYA_def : erratumNegYA = fun i ↦ if i.1 = 2 then (0 : ℝ) else 1 := by rfl

/-- Design `B` for `erratumNegRHatParams`: offer the single full-bundle contract `{2}`. -/
def erratumNegXB : Fin 3 → Fin 1 → ℝ := fun i _ ↦ if i.1 = 2 then 1 else 0

/-- Definitional unfolding of `erratumNegXB`. -/
lemma erratumNegXB_def : erratumNegXB = fun i _ ↦ if i.1 = 2 then (1 : ℝ) else 0 := by rfl

/-- Advertising vector for design `B` (`{2}`). -/
def erratumNegYB : Fin 3 → ℝ := fun i ↦ if i.1 = 2 then 1 else 0

/-- Definitional unfolding of `erratumNegYB`. -/
lemma erratumNegYB_def : erratumNegYB = fun i ↦ if i.1 = 2 then (1 : ℝ) else 0 := by rfl

/-- Unique feasible SOS1 discount matrix for `erratumNegRHatParams`. -/
def erratumNegZ : Fin 3 → Fin 1 → ℝ := fun _ _ ↦ 1

/-- Definitional unfolding of `erratumNegZ`. -/
lemma erratumNegZ_def : erratumNegZ = fun _ _ ↦ (1 : ℝ) := by rfl

/-- Bundle price matrix induced by `erratumNegZ` on `erratumNegRHatParams`. -/
noncomputable def erratumNegP : Fin 3 → Fin 1 → ℝ :=
  bundlePrice erratumNegRHatParams erratumNegZ

/-- Definitional unfolding of `erratumNegP`. -/
lemma erratumNegP_def : erratumNegP = bundlePrice erratumNegRHatParams erratumNegZ := by rfl

private lemma erratumNeg_pricing_feasible :
    IsPricingFeasible erratumNegRHatParams erratumNegZ erratumNegP := by
  rw [isPricingFeasible_iff]
  refine ⟨fun i ↦ ?_, fun i i' ↦ ?_, fun _ _ ↦ rfl, fun i j ↦ ?_⟩
  · rw [isSos1_iff]
    exact ⟨fun h ↦ by fin_cases h; simp [erratumNegZ, isBinary_iff], by norm_num [erratumNegZ]⟩
  · fin_cases i <;> fin_cases i' <;>
      norm_num [discountFactor_def, subsysCount_def, erratumNegRHatParams, erratumNegZ,
        Fin.sum_univ_two]
  · fin_cases i <;> fin_cases j <;>
      norm_num [erratumNegP, bundlePrice_def, PHat_def, discountFactor_def, erratumNegRHatParams,
        erratumNegZ, Fin.sum_univ_two]

private lemma erratumNeg_A_feasible :
    IsJDPEWFeasible erratumNegRHatParams erratumNegXA erratumNegYA erratumNegZ erratumNegP := by
  rw [isJDPEWFeasible_iff, isDesignFeasible_iff]
  refine ⟨⟨fun i j ↦ ?_, fun k j ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩, erratumNeg_pricing_feasible⟩
  · fin_cases i <;> fin_cases j <;> norm_num [erratumNegXA, erratumNegYA]
  · fin_cases k <;> fin_cases j <;>
      norm_num [erratumNegRHatParams, erratumNegXA, Fin.sum_univ_three]
  · fin_cases i <;> simp [erratumNegYA, isBinary_iff]
  · fin_cases i <;> fin_cases j <;> simp [erratumNegXA, isBinary_iff]

private lemma erratumNeg_B_feasible :
    IsJDPEWFeasible erratumNegRHatParams erratumNegXB erratumNegYB erratumNegZ erratumNegP := by
  rw [isJDPEWFeasible_iff, isDesignFeasible_iff]
  refine ⟨⟨fun i j ↦ ?_, fun k j ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩, erratumNeg_pricing_feasible⟩
  · fin_cases i <;> fin_cases j <;> norm_num [erratumNegXB, erratumNegYB]
  · fin_cases k <;> fin_cases j <;>
      norm_num [erratumNegRHatParams, erratumNegXB, Fin.sum_univ_three]
  · fin_cases i <;> simp [erratumNegYB, isBinary_iff]
  · fin_cases i <;> fin_cases j <;> simp [erratumNegXB, isBinary_iff]

private lemma erratumNeg_misocpObj_eq {X : Fin 3 → Fin 1 → ℝ} {y : Fin 3 → ℝ}
    {Z : Fin 3 → Fin 1 → ℝ} {P : Fin 3 → Fin 1 → ℝ} {t w : Fin 1 → ℝ}
    {s : Fin 3 → Fin 1 → Fin 1 → ℝ} {g : Fin 3 → Fin 1 → ℝ} {o : Fin 3 → Fin 1 → Fin 1 → ℝ}
    (hf : IsJDPEWMISOCPFeasible erratumNegRHatParams X y Z P t w s g o) :
    jdpewMISOCPObj erratumNegRHatParams y t g o =
      (-10 + 20 * X 2 0) * t 0 + (y 0 + y 1 + y 2) := by
  have hP := isPricingFeasible_iff.mp (isJDPEWFeasible_iff.mp (isJDPEWMISOCPFeasible_iff.mp hf).1).2
  have hZ1 : ∀ i : Fin 3, Z i 0 = 1 := fun i ↦ by
    have hs := ((isSos1_iff (Z i)).mp (hP.1 i)).2
    simpa using hs
  rw [jdpewMISOCPObj_eq_jdpew1Obj hf, jdpew1Obj_def]
  simp only [Fin.sum_univ_one, Fin.sum_univ_three, erratumNegRHatParams_RHat_neg, hZ1]
  norm_num [VHat_def, PHat_def, CHat_def, erratumNegRHatParams, Fin.sum_univ_two]
  ring

/-- Note 5a: on `erratumNegRHatParams` (`HasValidDomain`, `RHat 0 = -1 < 0`), design `A`
together with the strictly slack cone variables `t 0 = 1/10`, `w 0 = 30` (`t 0 * w 0 = 3 > 1`) is
globally optimal for `JDPEW-MISOCP` (value `1`), yet `(erratumNegXA, erratumNegYA, erratumNegZ,
erratumNegP)` is NOT optimal for `JDPEW` (beaten by design `B`: `-7/3 > -8/3`). -/
theorem erratum_prop2_fails_without_RHat_nonneg :
    erratumNegRHatParams.HasValidDomain ∧
    RHat erratumNegRHatParams 0 < 0 ∧
    (∃ t w s g o,
      IsJDPEWMISOCPOptimal erratumNegRHatParams
        erratumNegXA erratumNegYA erratumNegZ erratumNegP t w s g o ∧
      1 < t 0 * w 0) ∧
    ¬ IsJDPEWOptimal erratumNegRHatParams
        erratumNegXA erratumNegYA erratumNegZ erratumNegP := by
  let tA : Fin 1 → ℝ := fun _ ↦ 1 / 10
  let wA : Fin 1 → ℝ := fun _ ↦ 30
  let sA : Fin 3 → Fin 1 → Fin 1 → ℝ := fun i j h ↦ erratumNegZ i h * erratumNegXA i j
  let gA : Fin 3 → Fin 1 → ℝ := fun i j ↦ (1 / 10 : ℝ) * erratumNegXA i j
  let oA : Fin 3 → Fin 1 → Fin 1 → ℝ := fun i j h ↦ sA i j h * (1 / 10 : ℝ)
  have htL : tLower erratumNegRHatParams 0 = 1 / 54 := by
    norm_num [tLower_def, VHat_def, erratumNegRHatParams, Fin.sum_univ_three, Fin.sum_univ_two]
  have htU : tUpper erratumNegRHatParams 0 = 1 / 10 := by
    norm_num [tUpper_def, erratumNegRHatParams]
  have hfeasA : IsJDPEWMISOCPFeasible erratumNegRHatParams
      erratumNegXA erratumNegYA erratumNegZ erratumNegP tA wA sA gA oA := by
    rw [isJDPEWMISOCPFeasible_iff]
    refine ⟨erratumNeg_A_feasible, fun j ↦ ?_, fun i j h ↦ ?_, fun j ↦ ?_, fun i j ↦ ?_,
      fun i j h ↦ ?_⟩
    · fin_cases j
      rw [rotated_cone_iff_mul_ge_one]
      norm_num [wA, tA]
    · fin_cases i <;> fin_cases j <;> fin_cases h <;>
        rw [isBilinearMcCormickNonneg_iff] <;>
        norm_num [erratumNegXA, erratumNegZ, sA]
    · fin_cases j
      norm_num [wA, VHat_def, PHat_def, erratumNegRHatParams, erratumNegXA, erratumNegZ, sA,
        Fin.sum_univ_three, Fin.sum_univ_two]
    · obtain rfl : j = 0 := Subsingleton.elim j 0
      fin_cases i <;>
        rw [isBilinearMcCormick_iff, htL, htU] <;>
        norm_num [erratumNegXA, tA, gA]
    · obtain rfl : j = 0 := Subsingleton.elim j 0
      obtain rfl : h = 0 := Subsingleton.elim h 0
      fin_cases i <;>
        rw [isBilinearMcCormick_iff, htL, htU] <;>
        norm_num [erratumNegXA, erratumNegZ, sA, tA, oA]
  have hvalA : jdpewMISOCPObj erratumNegRHatParams erratumNegYA tA gA oA = 1 := by
    rw [erratumNeg_misocpObj_eq hfeasA]
    norm_num [erratumNegXA, erratumNegYA, tA]
  have hoptA : IsJDPEWMISOCPOptimal erratumNegRHatParams
      erratumNegXA erratumNegYA erratumNegZ erratumNegP tA wA sA gA oA := by
    rw [isJDPEWMISOCPOptimal_iff]
    refine ⟨hfeasA, fun X' y' Z' P' t' w' s' g' o' hf' ↦ ?_⟩
    rw [hvalA, erratumNeg_misocpObj_eq hf']
    have ht_icc := t_mem_Icc_of_isJDPEWMISOCPFeasible hf' 0
    rw [htL, htU] at ht_icc
    have hD := isDesignFeasible_iff.mp
      (isJDPEWFeasible_iff.mp (isJDPEWMISOCPFeasible_iff.mp hf').1).1
    have hy0 : 0 ≤ y' 0 := (hD.2.2.1 0).nonneg
    have hy1 : 0 ≤ y' 1 := (hD.2.2.1 1).nonneg
    have hy2 : 0 ≤ y' 2 := (hD.2.2.1 2).nonneg
    rcases hD.2.2.2 2 0 with hX2 | hX2
    · have hc0 := hD.2.1 0 0
      have hc1 := hD.2.1 1 0
      norm_num [Fin.sum_univ_three, erratumNegRHatParams] at hc0 hc1
      have hX0y0 : X' 0 0 ≤ y' 0 := hD.1 0 0
      have hX1y1 : X' 1 0 ≤ y' 1 := hD.1 1 0
      nlinarith
    · have hX2y2 : X' 2 0 ≤ y' 2 := hD.1 2 0
      nlinarith
  have hnot_opt : ¬ IsJDPEWOptimal erratumNegRHatParams
      erratumNegXA erratumNegYA erratumNegZ erratumNegP := by
    intro hopt
    have hle := (isJDPEWOptimal_iff.mp hopt).2
      erratumNegXB erratumNegYB erratumNegZ erratumNegP erratumNeg_B_feasible
    have hobjA : jdpewObj erratumNegRHatParams erratumNegXA erratumNegYA erratumNegP =
        -(8 / 3 : ℝ) := by
      simp only [jdpewObj_def, choiceProb_def, choiceDenom_def, prefWeight_def, VHat_def, PHat_def,
        CHat_def, erratumNegP, bundlePrice_def, discountFactor_def, Fin.sum_univ_three,
        Fin.sum_univ_two, Fin.sum_univ_one]
      norm_num [erratumNegRHatParams, erratumNegXA, erratumNegYA, erratumNegZ]
    have hobjB : jdpewObj erratumNegRHatParams erratumNegXB erratumNegYB erratumNegP =
        -(7 / 3 : ℝ) := by
      simp only [jdpewObj_def, choiceProb_def, choiceDenom_def, prefWeight_def, VHat_def, PHat_def,
        CHat_def, erratumNegP, bundlePrice_def, discountFactor_def, Fin.sum_univ_three,
        Fin.sum_univ_two, Fin.sum_univ_one]
      norm_num [erratumNegRHatParams, erratumNegXB, erratumNegYB, erratumNegZ]
    linarith
  refine ⟨erratumNegRHatParams_hasValidDomain, ?_, ⟨tA, wA, sA, gA, oA, hoptA, ?_⟩, hnot_opt⟩
  · rw [erratumNegRHatParams_RHat_neg]; norm_num
  · norm_num [tA, wA]

/-! ### Note 5b: Proposition 2 Without `prefWeight ≥ 0` -/

/-- `JDPEW` instance violating `prefWeight ≥ 0` (`prefWeight = -1`), while retaining a strictly
positive choice denominator `choiceDenom = 1 > 0` and positive margin `RHat = 2 > 0`. -/
noncomputable def erratumNegPrefParams : JDPEWParams (Fin 1) (Fin 1) (Fin 1) (Fin 1) where
  incl := fun _ _ ↦ 1
  lam := fun _ ↦ 1
  val := fun _ _ ↦ 1
  u0 := fun _ ↦ 2
  initPrice := fun _ _ ↦ 2
  beta := fun _ ↦ 1
  failProb := fun _ _ ↦ 0
  failCost := fun _ _ ↦ 0
  disc := fun _ ↦ 1
  theta := 0

/-- Definitional unfolding of `erratumNegPrefParams`. -/
lemma erratumNegPrefParams_def :
    erratumNegPrefParams =
      { incl := fun _ _ ↦ 1
        lam := fun _ ↦ 1
        val := fun _ _ ↦ 1
        u0 := fun _ ↦ 2
        initPrice := fun _ _ ↦ 2
        beta := fun _ ↦ 1
        failProb := fun _ _ ↦ 0
        failCost := fun _ _ ↦ 0
        disc := fun _ ↦ 1
        theta := 0 } := by rfl

/-- Note 5b: without `prefWeight ≥ 0`, `erratumNegPrefParams` admits a `JDPEW`-feasible point
with `choiceDenom > 0`, yet `JDPEW-MISOCP` is completely infeasible (since `w 0 = 1` forces
`t 0 ≥ 1`, contradicting the McCormick upper bound `t 0 ≤ tUpper 0 = 1/2`). -/
theorem erratum_misocp_infeasible_of_neg_prefWeight :
    (∃ X y Z P, IsJDPEWFeasible erratumNegPrefParams X y Z P ∧
      0 < choiceDenom erratumNegPrefParams P X 0) ∧
    ∀ X y Z P t w s g o,
      ¬ IsJDPEWMISOCPFeasible erratumNegPrefParams X y Z P t w s g o := by
  constructor
  · refine ⟨fun _ _ ↦ 1, fun _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 2, ?_, ?_⟩
    · rw [isJDPEWFeasible_iff, isDesignFeasible_iff, isPricingFeasible_iff]
      refine ⟨⟨fun _ _ ↦ le_rfl, fun _ _ ↦ by norm_num [erratumNegPrefParams],
        fun _ ↦ by simp [isBinary_iff], fun _ _ ↦ by simp [isBinary_iff]⟩,
        ⟨fun _ ↦ (isSos1_iff _).mpr ⟨fun _ ↦ by simp [isBinary_iff], by norm_num⟩,
         fun _ _ ↦ by norm_num [discountFactor_def, subsysCount_def, erratumNegPrefParams],
         fun _ _ ↦ by norm_num [bundlePrice_def, PHat_def, discountFactor_def,
           erratumNegPrefParams],
         fun _ _ ↦ by norm_num⟩⟩
    · norm_num [choiceDenom_def, prefWeight_def, VHat_def, erratumNegPrefParams]
  · intro X y Z P t w s g o hf
    have hf' := isJDPEWMISOCPFeasible_iff.mp hf
    have hD := isDesignFeasible_iff.mp (isJDPEWFeasible_iff.mp hf'.1).1
    have hP := isPricingFeasible_iff.mp (isJDPEWFeasible_iff.mp hf'.1).2
    have hcov := hD.2.1 0 0
    simp only [Fin.sum_univ_one, erratumNegPrefParams, one_mul] at hcov
    have hX1 : X 0 0 = 1 := by
      rcases hD.2.2.2 0 0 with h0 | h1
      · linarith
      · exact h1
    have hZ1 : Z 0 0 = 1 := by
      have hs := ((isSos1_iff (Z 0)).mp (hP.1 0)).2
      simpa using hs
    have hP0 : P 0 0 = 2 := by
      rw [hP.2.2.1 0 0]
      norm_num [bundlePrice_def, PHat_def, discountFactor_def, erratumNegPrefParams, hZ1]
    have hw1 : w 0 = 1 := by
      rw [(aux_eq_of_isJDPEWMISOCPFeasible hf).2.2.2 0]
      norm_num [choiceDenom_def, prefWeight_def, VHat_def, erratumNegPrefParams, hX1, hP0]
    have hcone := (rotated_cone_iff_mul_ge_one (w 0) (t 0)).mp (hf'.2.1 0)
    have htU := (t_mem_Icc_of_isJDPEWMISOCPFeasible hf 0).2
    rw [tUpper_def] at htU
    norm_num [erratumNegPrefParams] at htU
    rw [hw1, one_mul] at hcone
    linarith

/-! ### Note 6: Proposition 4 Omitting Feasibility Constraints in Parts (a) and (b) -/

/-- Concrete `HasTightConicDomain` multi-tier (`m = 2`), multi-subsystem (`w = 2`, `n = 3`),
two-tier discount (`d = (1, 9/10)`) instance (identical in parameters to `sampleParams`) used as
the genuine-carrier witness for Note 6. -/
noncomputable def erratumProp4Params : JDPEWParams (Fin 3) (Fin 2) (Fin 2) (Fin 2) where
  incl := fun i k ↦
    match i.1, k.1 with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => 1
    | _, _ => 1
  lam := fun _ ↦ 1 / 2
  val := fun _ j ↦ if j.1 = 0 then 20 else 30
  u0 := fun j ↦ if j.1 = 0 then 100 else 50
  initPrice := fun _ j ↦ if j.1 = 0 then 100 else 200
  beta := fun j ↦ if j.1 = 0 then 1 / 20 else 1 / 50
  failProb := fun _ _ ↦ 1 / 10
  failCost := fun _ j ↦ if j.1 = 0 then 200 else 400
  disc := fun h ↦ if h.1 = 0 then 1 else 9 / 10
  theta := 5

/-- Definitional unfolding of `erratumProp4Params`. -/
lemma erratumProp4Params_def :
    erratumProp4Params =
      { incl := fun i k ↦
          match i.1, k.1 with
          | 0, 0 => 1
          | 0, 1 => 0
          | 1, 0 => 0
          | 1, 1 => 1
          | _, _ => 1
        lam := fun _ ↦ 1 / 2
        val := fun _ j ↦ if j.1 = 0 then 20 else 30
        u0 := fun j ↦ if j.1 = 0 then 100 else 50
        initPrice := fun _ j ↦ if j.1 = 0 then 100 else 200
        beta := fun j ↦ if j.1 = 0 then 1 / 20 else 1 / 50
        failProb := fun _ _ ↦ 1 / 10
        failCost := fun _ j ↦ if j.1 = 0 then 200 else 400
        disc := fun h ↦ if h.1 = 0 then 1 else 9 / 10
        theta := 5 } := by rfl

/-- `erratumProp4Params` satisfies all standing and tight-conic domain hypotheses
(`HasTightConicDomain`). -/
theorem erratumProp4Params_hasTightConicDomain : erratumProp4Params.HasTightConicDomain := by
  have hvalid : erratumProp4Params.HasValidDomain :=
    { incl_binary := fun i k ↦ by
        fin_cases i <;> fin_cases k <;> simp [erratumProp4Params, isBinary_iff]
      lam_nonneg := fun j ↦ by fin_cases j <;> norm_num [erratumProp4Params]
      lam_sum_eq_one := by norm_num [erratumProp4Params, Fin.sum_univ_two]
      val_nonneg := fun k j ↦ by fin_cases k <;> fin_cases j <;> norm_num [erratumProp4Params]
      u0_pos := fun j ↦ by fin_cases j <;> norm_num [erratumProp4Params]
      initPrice_nonneg := fun k j ↦ by
        fin_cases k <;> fin_cases j <;> norm_num [erratumProp4Params]
      beta_pos := fun j ↦ by fin_cases j <;> norm_num [erratumProp4Params]
      failProb_mem_Icc := fun k j ↦ by
        fin_cases k <;> fin_cases j <;> norm_num [erratumProp4Params]
      failCost_nonneg := fun k j ↦ by
        fin_cases k <;> fin_cases j <;> norm_num [erratumProp4Params]
      disc_mem_Icc := fun h ↦ by fin_cases h <;> norm_num [erratumProp4Params]
      prefWeight_nonneg := fun i j h ↦ by
        fin_cases i <;> fin_cases j <;> fin_cases h <;>
          norm_num [VHat_def, PHat_def, erratumProp4Params, Fin.sum_univ_two] }
  refine ⟨hvalid, fun j ↦ by fin_cases j <;> norm_num [erratumProp4Params], fun j ↦ ?_⟩
  fin_cases j
  · have h0 := sub_le_RHat erratumProp4Params 0 0
    have hval : PHat erratumProp4Params 0 0 - CHat erratumProp4Params 0 0 = 80 := by
      norm_num [PHat_def, CHat_def, erratumProp4Params, Fin.sum_univ_two]
    change 0 < RHat erratumProp4Params 0
    linarith
  · have h0 := sub_le_RHat erratumProp4Params 0 1
    have hval : PHat erratumProp4Params 0 1 - CHat erratumProp4Params 0 1 = 160 := by
      norm_num [PHat_def, CHat_def, erratumProp4Params, Fin.sum_univ_two]
    change 0 < RHat erratumProp4Params 1
    linarith

/-- Initial feasible ITS state for `erratumProp4Params`. -/
noncomputable def erratumProp4Init : ITSState (Fin 3) (Fin 2) (Fin 2) :=
  let Z0 : Fin 3 → Fin 2 → ℝ := fun i h ↦
    if i.1 = 2 then (if h.1 = 1 then 1 else 0) else (if h.1 = 0 then 1 else 0)
  ⟨fun i _ ↦ if i.1 = 2 then 1 else 0,
   fun i ↦ if i.1 = 2 then 1 else 0,
   Z0,
   bundlePrice erratumProp4Params Z0⟩

/-- Definitional unfolding of `erratumProp4Init`. -/
lemma erratumProp4Init_def :
    erratumProp4Init =
      (let Z0 : Fin 3 → Fin 2 → ℝ := fun i h ↦
        if i.1 = 2 then (if h.1 = 1 then 1 else 0) else (if h.1 = 0 then 1 else 0)
      ⟨fun i _ ↦ if i.1 = 2 then 1 else 0,
       fun i ↦ if i.1 = 2 then 1 else 0,
       Z0,
       bundlePrice erratumProp4Params Z0⟩) := by rfl

private lemma erratumProp4Init_feasible :
    IsJDPEWFeasible erratumProp4Params
      erratumProp4Init.X erratumProp4Init.y erratumProp4Init.Z erratumProp4Init.P := by
  rw [isJDPEWFeasible_iff, isDesignFeasible_iff, isPricingFeasible_iff]
  refine ⟨⟨fun i j ↦ ?_, fun k j ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩,
    ⟨fun i ↦ ?_, fun i i' ↦ ?_, fun _ _ ↦ rfl, fun i j ↦ ?_⟩⟩
  · fin_cases i <;> fin_cases j <;> norm_num [erratumProp4Init]
  · fin_cases k <;> fin_cases j <;>
      norm_num [erratumProp4Params, erratumProp4Init, Fin.sum_univ_three]
  · fin_cases i <;> simp [erratumProp4Init, isBinary_iff]
  · fin_cases i <;> fin_cases j <;> simp [erratumProp4Init, isBinary_iff]
  · rw [isSos1_iff]
    refine ⟨fun h ↦ by fin_cases i <;> fin_cases h <;> simp [erratumProp4Init, isBinary_iff], ?_⟩
    fin_cases i <;> rw [Fin.sum_univ_two] <;> norm_num [erratumProp4Init]
  · fin_cases i <;> fin_cases i' <;>
      norm_num [discountFactor_def, subsysCount_def, erratumProp4Params, erratumProp4Init,
        Fin.sum_univ_two]
  · fin_cases i <;> fin_cases j <;>
      norm_num [erratumProp4Init, bundlePrice_def, PHat_def, discountFactor_def,
        erratumProp4Params, Fin.sum_univ_two]

/-- Note 6 (Proposition 4, part (b)): on the `HasTightConicDomain` witness `erratumProp4Params`,
for every feasible `(X, y, Z, P)`, keeping `X' := X` and dropping advertising to `y' := 0`
satisfies the raw binary conditions yet strictly improves `jdpewObj` (by at least `θ = 5`). -/
theorem erratum_prop4_part_b_requires_feasibility
    {X : Fin 3 → Fin 2 → ℝ} {y : Fin 3 → ℝ} {Z : Fin 3 → Fin 2 → ℝ} {P : Fin 3 → Fin 2 → ℝ}
    (hf : IsJDPEWFeasible erratumProp4Params X y Z P) :
    ∃ (X' : Fin 3 → Fin 2 → ℝ) (y' : Fin 3 → ℝ),
      (∀ i j, IsBinary (X' i j)) ∧ (∀ i, IsBinary (y' i)) ∧
      jdpewObj erratumProp4Params X y P < jdpewObj erratumProp4Params X' y' P := by
  have hD := isDesignFeasible_iff.mp (isJDPEWFeasible_iff.mp hf).1
  refine ⟨X, fun _ ↦ 0, hD.2.2.2, fun _ ↦ Or.inl rfl, ?_⟩
  rw [jdpewObj_def, jdpewObj_def]
  have hcov := hD.2.1 0 0
  norm_num [Fin.sum_univ_three, erratumProp4Params] at hcov
  have hX0y0 : X 0 0 ≤ y 0 := hD.1 0 0
  have hX2y2 : X 2 0 ≤ y 2 := hD.1 2 0
  have hy1 : 0 ≤ y 1 := (hD.2.2.1 1).nonneg
  have hsum_pos : (0 : ℝ) < ∑ i : Fin 3, erratumProp4Params.theta * y i := by
    simp only [Fin.sum_univ_three, erratumProp4Params]
    linarith
  have hsum_zero : ∑ i : Fin 3, erratumProp4Params.theta * (0 : ℝ) = 0 := by simp
  linarith

private lemma erratumProp4_disc_cases {Z : Fin 3 → Fin 2 → ℝ} (hZ : ∀ i, IsSos1 (Z i))
    (i : Fin 3) :
    discountFactor erratumProp4Params Z i = 1 ∨
      discountFactor erratumProp4Params Z i = 9 / 10 := by
  obtain ⟨h₀, hh₀, _⟩ := (hZ i).existsUnique_eq_one
  rw [discountFactor_def, (hZ i).sum_mul_eq hh₀ erratumProp4Params.disc]
  fin_cases h₀
  · exact Or.inl (by norm_num [erratumProp4Params])
  · exact Or.inr (by norm_num [erratumProp4Params])

/-- Unconstrained nonnegative price matrix for `erratumProp4Params` that strictly beats every
pricing-feasible `(Z, P)` at every design-feasible `X`. -/
noncomputable def erratumSampleHighP : Fin 3 → Fin 2 → ℝ := fun i j ↦
  if j.1 = 0 then 200 * subsysCount erratumProp4Params i
  else 750 * subsysCount erratumProp4Params i

/-- Definitional unfolding of `erratumSampleHighP`. -/
lemma erratumSampleHighP_def :
    erratumSampleHighP = fun i j ↦
      if j.1 = 0 then 200 * subsysCount erratumProp4Params i
      else 750 * subsysCount erratumProp4Params i := by rfl

private lemma erratumProp4_group_strict_lt {X : Fin 3 → Fin 2 → ℝ} {y : Fin 3 → ℝ}
    {Z : Fin 3 → Fin 2 → ℝ} {P : Fin 3 → Fin 2 → ℝ}
    (hf : IsJDPEWFeasible erratumProp4Params X y Z P) (j : Fin 2) :
    ∑ i : Fin 3, choiceProb erratumProp4Params P X i j *
        (P i j - CHat erratumProp4Params i j) <
      ∑ i : Fin 3, choiceProb erratumProp4Params erratumSampleHighP X i j *
        (erratumSampleHighP i j - CHat erratumProp4Params i j) := by
  have hD := isDesignFeasible_iff.mp (isJDPEWFeasible_iff.mp hf).1
  have hPr := isPricingFeasible_iff.mp (isJDPEWFeasible_iff.mp hf).2
  have hP := hPr.2.2.1
  have hX_nonneg : ∀ i, 0 ≤ X i j := fun i ↦ (hD.2.2.2 i j).nonneg
  have hcov := hD.2.1 0 j
  norm_num [Fin.sum_univ_three, erratumProp4Params] at hcov
  have hd0 := erratumProp4_disc_cases hPr.1 0
  have hd1 := erratumProp4_disc_cases hPr.1 1
  have hd2 := erratumProp4_disc_cases hPr.1 2
  have hrewrite : ∀ Q : Fin 3 → Fin 2 → ℝ,
      ∑ i : Fin 3, choiceProb erratumProp4Params Q X i j *
          (Q i j - CHat erratumProp4Params i j) =
        (∑ i : Fin 3, prefWeight erratumProp4Params (Q i j) i j *
            (Q i j - CHat erratumProp4Params i j) * X i j) /
          choiceDenom erratumProp4Params Q X j := fun Q ↦ by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [choiceProb_def]; ring
  rw [hrewrite P, hrewrite erratumSampleHighP]
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases hj with rfl | rfl
  · have hden'_pos : 0 < choiceDenom erratumProp4Params erratumSampleHighP X 0 := by
      simp only [choiceDenom_def, prefWeight_def, VHat_def, erratumSampleHighP, subsysCount_def,
        erratumProp4Params, Fin.sum_univ_three, Fin.sum_univ_two]
      have hx0 := hX_nonneg 0; have hx1 := hX_nonneg 1; have hx2 := hX_nonneg 2
      norm_num at *
      linarith
    have hden_le : choiceDenom erratumProp4Params erratumSampleHighP X 0 ≤
        choiceDenom erratumProp4Params P X 0 := by
      simp only [choiceDenom_def, prefWeight_def, VHat_def, erratumSampleHighP, subsysCount_def,
        hP, bundlePrice_def, PHat_def, Fin.sum_univ_three, Fin.sum_univ_two]
      have hx0 := hX_nonneg 0; have hx1 := hX_nonneg 1; have hx2 := hX_nonneg 2
      rcases hd0 with h0 | h0 <;> rcases hd1 with h1 | h1 <;> rcases hd2 with h2 | h2 <;>
        rw [h0, h1, h2] <;> norm_num [erratumProp4Params] <;> linarith
    have hnum_lt :
        ∑ i : Fin 3, prefWeight erratumProp4Params (P i 0) i 0 *
            (P i 0 - CHat erratumProp4Params i 0) * X i 0 <
          ∑ i : Fin 3, prefWeight erratumProp4Params (erratumSampleHighP i 0) i 0 *
            (erratumSampleHighP i 0 - CHat erratumProp4Params i 0) * X i 0 := by
      simp only [prefWeight_def, VHat_def, CHat_def, erratumSampleHighP, subsysCount_def, hP,
        bundlePrice_def, PHat_def, Fin.sum_univ_three, Fin.sum_univ_two]
      have hx0 := hX_nonneg 0; have hx1 := hX_nonneg 1; have hx2 := hX_nonneg 2
      rcases hd0 with h0 | h0 <;> rcases hd1 with h1 | h1 <;> rcases hd2 with h2 | h2 <;>
        rw [h0, h1, h2] <;> norm_num [erratumProp4Params] <;> linarith
    have hnum'_pos : 0 < ∑ i : Fin 3, prefWeight erratumProp4Params (erratumSampleHighP i 0) i 0 *
        (erratumSampleHighP i 0 - CHat erratumProp4Params i 0) * X i 0 := by
      simp only [prefWeight_def, VHat_def, CHat_def, erratumSampleHighP, subsysCount_def,
        erratumProp4Params, Fin.sum_univ_three, Fin.sum_univ_two]
      have hx0 := hX_nonneg 0; have hx1 := hX_nonneg 1; have hx2 := hX_nonneg 2
      norm_num at *
      linarith
    have hden_pos : 0 < choiceDenom erratumProp4Params P X 0 := lt_of_lt_of_le hden'_pos hden_le
    calc (∑ i : Fin 3, prefWeight erratumProp4Params (P i 0) i 0 *
            (P i 0 - CHat erratumProp4Params i 0) * X i 0) /
            choiceDenom erratumProp4Params P X 0
        < (∑ i : Fin 3, prefWeight erratumProp4Params (erratumSampleHighP i 0) i 0 *
            (erratumSampleHighP i 0 - CHat erratumProp4Params i 0) * X i 0) /
            choiceDenom erratumProp4Params P X 0 := div_lt_div_of_pos_right hnum_lt hden_pos
      _ ≤ (∑ i : Fin 3, prefWeight erratumProp4Params (erratumSampleHighP i 0) i 0 *
            (erratumSampleHighP i 0 - CHat erratumProp4Params i 0) * X i 0) /
            choiceDenom erratumProp4Params erratumSampleHighP X 0 :=
          div_le_div_of_nonneg_left hnum'_pos.le hden'_pos hden_le
  · have hden'_pos : 0 < choiceDenom erratumProp4Params erratumSampleHighP X 1 := by
      simp only [choiceDenom_def, prefWeight_def, VHat_def, erratumSampleHighP, subsysCount_def,
        erratumProp4Params, Fin.sum_univ_three, Fin.sum_univ_two]
      have hx0 := hX_nonneg 0; have hx1 := hX_nonneg 1; have hx2 := hX_nonneg 2
      norm_num at *
      linarith
    have hden_le : choiceDenom erratumProp4Params erratumSampleHighP X 1 ≤
        choiceDenom erratumProp4Params P X 1 := by
      simp only [choiceDenom_def, prefWeight_def, VHat_def, erratumSampleHighP, subsysCount_def,
        hP, bundlePrice_def, PHat_def, Fin.sum_univ_three, Fin.sum_univ_two]
      have hx0 := hX_nonneg 0; have hx1 := hX_nonneg 1; have hx2 := hX_nonneg 2
      rcases hd0 with h0 | h0 <;> rcases hd1 with h1 | h1 <;> rcases hd2 with h2 | h2 <;>
        rw [h0, h1, h2] <;> norm_num [erratumProp4Params] <;> linarith
    have hnum_lt :
        ∑ i : Fin 3, prefWeight erratumProp4Params (P i 1) i 1 *
            (P i 1 - CHat erratumProp4Params i 1) * X i 1 <
          ∑ i : Fin 3, prefWeight erratumProp4Params (erratumSampleHighP i 1) i 1 *
            (erratumSampleHighP i 1 - CHat erratumProp4Params i 1) * X i 1 := by
      simp only [prefWeight_def, VHat_def, CHat_def, erratumSampleHighP, subsysCount_def, hP,
        bundlePrice_def, PHat_def, Fin.sum_univ_three, Fin.sum_univ_two]
      have hx0 := hX_nonneg 0; have hx1 := hX_nonneg 1; have hx2 := hX_nonneg 2
      rcases hd0 with h0 | h0 <;> rcases hd1 with h1 | h1 <;> rcases hd2 with h2 | h2 <;>
        rw [h0, h1, h2] <;> norm_num [erratumProp4Params] <;> linarith
    have hnum'_pos : 0 < ∑ i : Fin 3, prefWeight erratumProp4Params (erratumSampleHighP i 1) i 1 *
        (erratumSampleHighP i 1 - CHat erratumProp4Params i 1) * X i 1 := by
      simp only [prefWeight_def, VHat_def, CHat_def, erratumSampleHighP, subsysCount_def,
        erratumProp4Params, Fin.sum_univ_three, Fin.sum_univ_two]
      have hx0 := hX_nonneg 0; have hx1 := hX_nonneg 1; have hx2 := hX_nonneg 2
      norm_num at *
      linarith
    have hden_pos : 0 < choiceDenom erratumProp4Params P X 1 := lt_of_lt_of_le hden'_pos hden_le
    calc (∑ i : Fin 3, prefWeight erratumProp4Params (P i 1) i 1 *
            (P i 1 - CHat erratumProp4Params i 1) * X i 1) /
            choiceDenom erratumProp4Params P X 1
        < (∑ i : Fin 3, prefWeight erratumProp4Params (erratumSampleHighP i 1) i 1 *
            (erratumSampleHighP i 1 - CHat erratumProp4Params i 1) * X i 1) /
            choiceDenom erratumProp4Params P X 1 := div_lt_div_of_pos_right hnum_lt hden_pos
      _ ≤ (∑ i : Fin 3, prefWeight erratumProp4Params (erratumSampleHighP i 1) i 1 *
            (erratumSampleHighP i 1 - CHat erratumProp4Params i 1) * X i 1) /
            choiceDenom erratumProp4Params erratumSampleHighP X 1 :=
          div_le_div_of_nonneg_left hnum'_pos.le hden'_pos hden_le

/-- Note 6 (Proposition 4, part (a)): on the `HasTightConicDomain` witness `erratumProp4Params`,
for every feasible `(X, y, Z, P)`, `erratumSampleHighP` is nonnegative and strictly improves
`jdpewObj` over `(Z, P)` without violating raw binary/nonnegativity domains (violating the
bundle-pricing linking constraint Eq. (8)). -/
theorem erratum_prop4_part_a_requires_feasibility
    {X : Fin 3 → Fin 2 → ℝ} {y : Fin 3 → ℝ} {Z : Fin 3 → Fin 2 → ℝ} {P : Fin 3 → Fin 2 → ℝ}
    (hf : IsJDPEWFeasible erratumProp4Params X y Z P) :
    ∃ (Z' : Fin 3 → Fin 2 → ℝ) (P' : Fin 3 → Fin 2 → ℝ),
      (∀ i h, IsBinary (Z' i h)) ∧ (∀ i j, 0 ≤ P' i j) ∧
      jdpewObj erratumProp4Params X y P < jdpewObj erratumProp4Params X y P' := by
  have hPr := isPricingFeasible_iff.mp (isJDPEWFeasible_iff.mp hf).2
  refine ⟨Z, erratumSampleHighP, fun i h ↦ ((isSos1_iff (Z i)).mp (hPr.1 i)).1 h,
    fun i j ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;>
      norm_num [erratumSampleHighP, subsysCount_def, erratumProp4Params, Fin.sum_univ_two]
  · rw [jdpewObj_def, jdpewObj_def]
    have h0 := erratumProp4_group_strict_lt hf 0
    have h1 := erratumProp4_group_strict_lt hf 1
    have hlam : ∀ j : Fin 2, erratumProp4Params.lam j = 1 / 2 := fun _ ↦ rfl
    simp only [Fin.sum_univ_two, hlam]
    linarith

/-- Concrete stabilized ITS witness for Note 6: on `erratumProp4Params`
(`HasTightConicDomain`), the ITS trajectory initialized at `erratumProp4Init` stabilizes in
finitely many steps to a block-optimal iterate `s* := itsIterate erratumProp4Params
erratumProp4Init N` for which both unguarded inequalities of Proposition 4(a) and 4(b) fail when
design/pricing feasibility constraints are omitted. -/
theorem erratum_prop4_stabilized_its_requires_feasibility :
    erratumProp4Params.HasTightConicDomain ∧
    ∃ N : ℕ,
      let s := itsIterate erratumProp4Params erratumProp4Init N
      (∀ α ≥ N, itsIterate erratumProp4Params erratumProp4Init α = s) ∧
      IsStep1Optimal erratumProp4Params s.P s.X s.y ∧
      IsStep2Optimal erratumProp4Params s.X s.y s.Z s.P ∧
      (∃ (Z' : Fin 3 → Fin 2 → ℝ) (P' : Fin 3 → Fin 2 → ℝ),
        (∀ i h, IsBinary (Z' i h)) ∧ (∀ i j, 0 ≤ P' i j) ∧
        jdpewObj erratumProp4Params s.X s.y s.P < jdpewObj erratumProp4Params s.X s.y P') ∧
      (∃ (X' : Fin 3 → Fin 2 → ℝ) (y' : Fin 3 → ℝ),
        (∀ i j, IsBinary (X' i j)) ∧ (∀ i, IsBinary (y' i)) ∧
        jdpewObj erratumProp4Params s.X s.y s.P < jdpewObj erratumProp4Params X' y' s.P) := by
  obtain ⟨N, _, hconst, hs1, hs2⟩ := itsIterate_stabilizes_within_card erratumProp4Init_feasible
  have hf : IsJDPEWFeasible erratumProp4Params
      (itsIterate erratumProp4Params erratumProp4Init N).X
      (itsIterate erratumProp4Params erratumProp4Init N).y
      (itsIterate erratumProp4Params erratumProp4Init N).Z
      (itsIterate erratumProp4Params erratumProp4Init N).P :=
    isJDPEWFeasible_iff.mpr ⟨(isStep1Optimal_iff.mp hs1).1, (isStep2Optimal_iff.mp hs2).1⟩
  exact ⟨erratumProp4Params_hasTightConicDomain, N, hconst, hs1, hs2,
    erratum_prop4_part_a_requires_feasibility hf,
    erratum_prop4_part_b_requires_feasibility hf⟩

end Papers.arxiv_2501_18203
