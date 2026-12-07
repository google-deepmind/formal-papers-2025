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

public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.BigM.Sos1McCormick
public import PaperLib.Optimization.Conic.SecondOrderCone
public import PaperLib.Optimization.Convex.PerspectiveCut.Basic
public import Papers.arxiv_2501_18203.Model

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MISOCP Reformulation and Exactness for `JDPEW`

Formalizes the exact mixed-integer second-order cone programming (`JDPEW-MISOCP`) reformulation of
the joint extended-warranty bundle design and pricing model (`JDPEW`) from Section 4.1 and the
problem-scale complexity formulas from Section 4.3 (Table 2) of Chen, Li, Wang, and Ye
(`arXiv:2501.18203v2`):

- **Inverse-denominator bounds**: `tLower`, `tUpper`, positivity, ordering, and
  `inv_choiceDenom_mem_Icc`.
- **Intermediate formulations (`JDPEW-1`, `JDPEW-2`)**: SOS1 squared-discount reformulation
  (`jdpew1Obj`, `IsJDPEW1Feasible`, `IsJDPEW1Optimal`) and McCormick linearization of
  `s_{ijh} = z_{ih} x_{ij}` via `Optimization.IsBilinearMcCormickNonneg` (`jdpew2Obj`,
  `IsJDPEW2Feasible`, `IsJDPEW2Optimal`), each proved globally equivalent to `JDPEW`.
- **Rotated SOCP & full `JDPEW-MISOCP` exactness**: rotated-cone and standard-Lorentz-cone
  characterizations (`ProperCone.rotatedSecondOrderCone`, `ProperCone.secondOrderCone`,
  `ProperCone.rotatedSecondOrderEquiv`), McCormick envelopes for `g_{ij} = t_j x_{ij}` and
  `o_{ijh} = s_{ijh} t_j` via `Optimization.IsBilinearMcCormick`, canonical lift `liftToMISOCP`,
  and global optimality equivalence (`prop2_misocp_optimal_implies_jdpew_optimal`,
  `jdpew_optimal_implies_exists_misocp_optimal`, `isJDPEWOptimal_iff_exists_misocp_optimal`).
- **Non-vacuity & complexity counts**: lifting of `sampleParams` to a tight feasible
  `JDPEW-MISOCP` point, plus algebraic decompositions of binary-variable, continuous-variable,
  quadratic-constraint, and linear-constraint counts for `JDPEW-MISOCP` and ITS Steps 1–2.

## Source correspondence

Corresponds to `IISE-Trans.tex` (`arXiv:2501.18203v2`):
- Section 4.1 (`IISE-Trans.tex:401–479`): `JDPEW-1`, `JDPEW-2`, McCormick constraints
  Eqs. (19)–(22) (`IISE-Trans.tex:431–435`), Eqs. (27)–(30) (`IISE-Trans.tex:462–465`),
  Eqs. (31)–(34) (`IISE-Trans.tex:466–469`), rotated cone Eq. (25) (`IISE-Trans.tex:450–452`),
  `JDPEW-MISOCP` Eq. (26) (`IISE-Trans.tex:454–459`), bounds `t_j^L` and `t_j^U`
  (`IISE-Trans.tex:472`), and Proposition 2 (`IISE-Trans.tex:477–479`).
- Section 4.3 & Table 2 (`IISE-Trans.tex:557–616`): variable and constraint counts for
  `JDPEW-MISOCP` and ITS Steps 1–2 (Appendix A, `IISE-Trans.tex:967–1080`).

## Formalization notes

Proposition 2 requires `∀ j, 0 ≤ RHat M j` (together with `HasValidDomain`) for discrete optimality
equivalence (`prop2_misocp_optimal_implies_jdpew_optimal_of_RHat_nonneg`), and
`HasTightConicDomain` (`λ_j > 0`, `R̂_j > 0`) for strict tightness `w_j t_j = 1` at every optimum;
Eqs. (31)–(32) (`IISE-Trans.tex:466–467`) print `o_{jih}` for `o_{ijh}`; and Table 2(b)
(`IISE-Trans.tex:610`) prints `n^2 + 7mnl + 6mn + 2m + wm` where the structural linear constraint
count (excluding variable bounds, matching ITS Steps 1–2) is `n^2 + 7mnl + 6mn + n + m + wm`.
-/

public section

namespace Papers.arxiv_2501_18203

open Optimization PaperLib.Optimization

variable {𝒩 ℳ 𝒲 ℒ : Type*}

section Bounds

/-- Lower bound `1 / (u_{0j} + ∑_{i ∈ 𝒩} V̂_{ij})` on the inverse choice denominator. -/
noncomputable def tLower [Fintype 𝒩] [Fintype 𝒲] (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (j : ℳ) : ℝ :=
  1 / (M.u0 j + ∑ i : 𝒩, VHat M i j)

lemma tLower_def [Fintype 𝒩] [Fintype 𝒲] (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (j : ℳ) :
    tLower M j = 1 / (M.u0 j + ∑ i : 𝒩, VHat M i j) := by rfl

/-- Upper bound `1 / u_{0j}` on the inverse choice denominator. -/
noncomputable def tUpper (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (j : ℳ) : ℝ := 1 / M.u0 j

lemma tUpper_def (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (j : ℳ) : tUpper M j = 1 / M.u0 j := by rfl

/-- Under `HasValidDomain`, `tLower M j > 0`. -/
theorem tLower_pos [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} (hM : M.HasValidDomain) (j : ℳ) : 0 < tLower M j := by
  rw [tLower_def]
  refine one_div_pos.mpr ?_
  have hsum : 0 ≤ ∑ i : 𝒩, VHat M i j := Finset.sum_nonneg fun i _ ↦ VHat_nonneg hM i j
  linarith [hM.u0_pos j]

/-- Under `HasValidDomain`, `tUpper M j > 0`. -/
theorem tUpper_pos [Fintype ℳ] [Fintype 𝒲]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} (hM : M.HasValidDomain) (j : ℳ) : 0 < tUpper M j := by
  rw [tUpper_def]
  exact one_div_pos.mpr (hM.u0_pos j)

/-- Under `HasValidDomain`, `tLower M j ≤ tUpper M j`. -/
theorem tLower_le_tUpper [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} (hM : M.HasValidDomain) (j : ℳ) : tLower M j ≤ tUpper M j := by
  rw [tLower_def, tUpper_def]
  refine one_div_le_one_div_of_le (hM.u0_pos j) ?_
  have hsum : 0 ≤ ∑ i : 𝒩, VHat M i j := Finset.sum_nonneg fun i _ ↦ VHat_nonneg hM i j
  linarith

/-- Under `HasValidDomain` and feasible binary/pricing variables, the inverse choice denominator
lies in `[tLower M j, tUpper M j]`. -/
theorem inv_choiceDenom_mem_Icc [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} (hM : M.HasValidDomain) {X : 𝒩 → ℳ → ℝ} {Z : 𝒩 → ℒ → ℝ}
    {P : 𝒩 → ℳ → ℝ} (hX : ∀ i j, IsBinary (X i j)) (hZ : ∀ i, IsSos1 (Z i))
    (hP : ∀ i j, P i j = bundlePrice M Z i j) (j : ℳ) :
    tLower M j ≤ (choiceDenom M P X j)⁻¹ ∧ (choiceDenom M P X j)⁻¹ ≤ tUpper M j := by
  have hb := choiceDenom_bounds hM hX hZ hP j
  have hpos := choiceDenom_pos hM hX hZ hP j
  rw [tLower_def, tUpper_def, one_div, one_div]
  exact ⟨inv_anti₀ hpos hb.2, inv_anti₀ (hM.u0_pos j) hb.1⟩

end Bounds

section PrivateHelpers

private noncomputable def lossNum [Fintype 𝒩] [Nonempty 𝒩] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (X : 𝒩 → ℳ → ℝ) (Z : 𝒩 → ℒ → ℝ) (j : ℳ) : ℝ :=
  M.u0 j * RHat M j + ∑ i : 𝒩,
    (VHat M i j - M.beta j * PHat M i j * discountFactor M Z i) *
      (RHat M j - PHat M i j * discountFactor M Z i + CHat M i j) * X i j

private lemma feas_X_binary [Fintype 𝒩] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ} {Z : 𝒩 → ℒ → ℝ} {P : 𝒩 → ℳ → ℝ}
    (hf : IsJDPEWFeasible M X y Z P) (i : 𝒩) (j : ℳ) : IsBinary (X i j) := by
  rw [isJDPEWFeasible_iff, isDesignFeasible_iff] at hf; exact hf.1.2.2.2 i j

private lemma feas_Z_sos1 [Fintype 𝒩] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ} {Z : 𝒩 → ℒ → ℝ} {P : 𝒩 → ℳ → ℝ}
    (hf : IsJDPEWFeasible M X y Z P) (i : 𝒩) : IsSos1 (Z i) := by
  rw [isJDPEWFeasible_iff, isPricingFeasible_iff] at hf; exact hf.2.1 i

private lemma feas_P_eq [Fintype 𝒩] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ} {Z : 𝒩 → ℒ → ℝ} {P : 𝒩 → ℳ → ℝ}
    (hf : IsJDPEWFeasible M X y Z P) (i : 𝒩) (j : ℳ) : P i j = bundlePrice M Z i j := by
  rw [isJDPEWFeasible_iff, isPricingFeasible_iff] at hf; exact hf.2.2.2.1 i j

private lemma sum_zx_disc_eq [Fintype ℒ] (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ)
    (X : 𝒩 → ℳ → ℝ) (Z : 𝒩 → ℒ → ℝ) (i : 𝒩) (j : ℳ) :
    (∑ h : ℒ, Z i h * X i j * M.disc h) = discountFactor M Z i * X i j := by
  rw [discountFactor_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_zx_discSq_eq [Fintype ℒ] (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ)
    {X : 𝒩 → ℳ → ℝ} {Z : 𝒩 → ℒ → ℝ} {i : 𝒩} (hZ : IsSos1 (Z i)) (j : ℳ) :
    (∑ h : ℒ, Z i h * X i j * (M.disc h) ^ 2) = (discountFactor M Z i) ^ 2 * X i j := by
  rw [discountFactor_sq_eq_discountSqSum hZ, discountSqSum_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma denom_eq_choiceDenom [Fintype 𝒩] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) {X : 𝒩 → ℳ → ℝ} {Z : 𝒩 → ℒ → ℝ} {P : 𝒩 → ℳ → ℝ}
    (hP : ∀ i j, P i j = bundlePrice M Z i j) (j : ℳ) :
    M.u0 j + ∑ i : 𝒩, (VHat M i j * X i j -
      M.beta j * PHat M i j * (∑ h : ℒ, Z i h * X i j * M.disc h)) = choiceDenom M P X j := by
  rw [choiceDenom_def]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_zx_disc_eq, prefWeight_def, hP i j, bundlePrice_def]; ring

private lemma lossDenom_eq_choiceDenom [Fintype 𝒩] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) {X : 𝒩 → ℳ → ℝ} {Z : 𝒩 → ℒ → ℝ} {P : 𝒩 → ℳ → ℝ}
    (hP : ∀ i j, P i j = bundlePrice M Z i j) (j : ℳ) :
    M.u0 j + ∑ i' : 𝒩,
      (VHat M i' j - M.beta j * PHat M i' j * discountFactor M Z i') * X i' j =
      choiceDenom M P X j := by
  rw [choiceDenom_def]; congr 1
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [prefWeight_def, hP i' j, bundlePrice_def]; ring

private lemma lossNum_nonneg [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} (hM : M.HasValidDomain) (hR : ∀ j, 0 ≤ RHat M j)
    {X : 𝒩 → ℳ → ℝ} {Z : 𝒩 → ℒ → ℝ} (hX : ∀ i j, IsBinary (X i j)) (hZ : ∀ i, IsSos1 (Z i))
    (j : ℳ) : 0 ≤ lossNum M X Z j := by
  dsimp only [lossNum]
  have h0 : 0 ≤ M.u0 j * RHat M j := mul_nonneg (hM.u0_pos j).le (hR j)
  have hsum : 0 ≤ ∑ i : 𝒩,
      (VHat M i j - M.beta j * PHat M i j * discountFactor M Z i) *
        (RHat M j - PHat M i j * discountFactor M Z i + CHat M i j) * X i j := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hpref : 0 ≤ VHat M i j - M.beta j * PHat M i j * discountFactor M Z i := by
      have hp := (prefWeight_bundlePrice_bounds hM (hZ i) j).1
      rw [prefWeight_def, bundlePrice_def] at hp; linarith
    have hgap : 0 ≤ RHat M j - PHat M i j * discountFactor M Z i + CHat M i j := by
      have hdisc := (discountFactor_mem_Icc hM (hZ i)).2
      have hPnn := PHat_nonneg hM i j
      have hmul : PHat M i j * discountFactor M Z i ≤ PHat M i j := by nlinarith
      linarith [sub_le_RHat M i j]
    exact mul_nonneg (mul_nonneg hpref hgap) (hX i j).nonneg
  linarith

private lemma lossNum_pos [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} (hM : M.HasTightConicDomain) {X : 𝒩 → ℳ → ℝ} {Z : 𝒩 → ℒ → ℝ}
    (hX : ∀ i j, IsBinary (X i j)) (hZ : ∀ i, IsSos1 (Z i)) (j : ℳ) : 0 < lossNum M X Z j := by
  dsimp only [lossNum]
  have h0 : 0 < M.u0 j * RHat M j := mul_pos (hM.u0_pos j) (hM.RHat_pos j)
  have hsum : 0 ≤ ∑ i : 𝒩,
      (VHat M i j - M.beta j * PHat M i j * discountFactor M Z i) *
        (RHat M j - PHat M i j * discountFactor M Z i + CHat M i j) * X i j := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hpref : 0 ≤ VHat M i j - M.beta j * PHat M i j * discountFactor M Z i := by
      have hp := (prefWeight_bundlePrice_bounds hM.toHasValidDomain (hZ i) j).1
      rw [prefWeight_def, bundlePrice_def] at hp; linarith
    have hgap : 0 ≤ RHat M j - PHat M i j * discountFactor M Z i + CHat M i j := by
      have hdisc := (discountFactor_mem_Icc hM.toHasValidDomain (hZ i)).2
      have hPnn := PHat_nonneg hM.toHasValidDomain i j
      have hmul : PHat M i j * discountFactor M Z i ≤ PHat M i j := by nlinarith
      linarith [sub_le_RHat M i j]
    exact mul_nonneg (mul_nonneg hpref hgap) (hX i j).nonneg
  linarith

end PrivateHelpers

section JDPEW1

/-- Objective of the intermediate reformulation `JDPEW-1` obtained by introducing `t_j = 1 / w_j`
and expanding the squared discount factor via SOS1 indicators. -/
noncomputable def jdpew1Obj [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (X : 𝒩 → ℳ → ℝ) (y : 𝒩 → ℝ) (Z : 𝒩 → ℒ → ℝ)
    (t : ℳ → ℝ) : ℝ :=
  ∑ j : ℳ, M.lam j * M.u0 j * RHat M j * t j + ∑ i : 𝒩, M.theta * y i +
    ∑ j : ℳ, M.lam j * ∑ i : 𝒩, VHat M i j * (RHat M j * X i j -
      PHat M i j * (∑ h : ℒ, Z i h * X i j * M.disc h) + CHat M i j * X i j) * t j +
    ∑ j : ℳ, M.lam j * ∑ i : 𝒩, M.beta j * PHat M i j *
      (-RHat M j * (∑ h : ℒ, Z i h * X i j * M.disc h) +
        PHat M i j * (∑ h : ℒ, Z i h * X i j * (M.disc h) ^ 2) -
        (∑ h : ℒ, Z i h * X i j * M.disc h) * CHat M i j) * t j

lemma jdpew1Obj_def [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (X : 𝒩 → ℳ → ℝ) (y : 𝒩 → ℝ) (Z : 𝒩 → ℒ → ℝ) (t : ℳ → ℝ) :
    jdpew1Obj M X y Z t =
      ∑ j : ℳ, M.lam j * M.u0 j * RHat M j * t j + ∑ i : 𝒩, M.theta * y i +
        ∑ j : ℳ, M.lam j * ∑ i : 𝒩, VHat M i j * (RHat M j * X i j -
          PHat M i j * (∑ h : ℒ, Z i h * X i j * M.disc h) + CHat M i j * X i j) * t j +
        ∑ j : ℳ, M.lam j * ∑ i : 𝒩, M.beta j * PHat M i j *
          (-RHat M j * (∑ h : ℒ, Z i h * X i j * M.disc h) +
            PHat M i j * (∑ h : ℒ, Z i h * X i j * (M.disc h) ^ 2) -
            (∑ h : ℒ, Z i h * X i j * M.disc h) * CHat M i j) * t j := by rfl

/-- Feasibility for the intermediate problem `JDPEW-1`. -/
def IsJDPEW1Feasible [Fintype 𝒩] [Fintype 𝒲] [Fintype ℒ] (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ)
    (X : 𝒩 → ℳ → ℝ) (y : 𝒩 → ℝ) (Z : 𝒩 → ℒ → ℝ) (P : 𝒩 → ℳ → ℝ) (t w : ℳ → ℝ) : Prop :=
  IsJDPEWFeasible M X y Z P ∧ (∀ j, t j * w j = 1) ∧
  (∀ j, w j = M.u0 j + ∑ i : 𝒩,
    (VHat M i j * X i j - M.beta j * PHat M i j * (∑ h : ℒ, Z i h * X i j * M.disc h))) ∧
  (∀ j, 0 ≤ t j ∧ 0 ≤ w j)

lemma isJDPEW1Feasible_def [Fintype 𝒩] [Fintype 𝒲] [Fintype ℒ] (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ)
    (X : 𝒩 → ℳ → ℝ) (y : 𝒩 → ℝ) (Z : 𝒩 → ℒ → ℝ) (P : 𝒩 → ℳ → ℝ) (t w : ℳ → ℝ) :
    IsJDPEW1Feasible M X y Z P t w = (IsJDPEWFeasible M X y Z P ∧ (∀ j, t j * w j = 1) ∧
      (∀ j, w j = M.u0 j + ∑ i : 𝒩,
        (VHat M i j * X i j - M.beta j * PHat M i j * (∑ h : ℒ, Z i h * X i j * M.disc h))) ∧
      (∀ j, 0 ≤ t j ∧ 0 ≤ w j)) := by rfl

@[simp]
lemma isJDPEW1Feasible_iff [Fintype 𝒩] [Fintype 𝒲] [Fintype ℒ] {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ}
    {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ} {Z : 𝒩 → ℒ → ℝ} {P : 𝒩 → ℳ → ℝ} {t w : ℳ → ℝ} :
    IsJDPEW1Feasible M X y Z P t w ↔ IsJDPEWFeasible M X y Z P ∧ (∀ j, t j * w j = 1) ∧
      (∀ j, w j = M.u0 j + ∑ i : 𝒩,
        (VHat M i j * X i j - M.beta j * PHat M i j * (∑ h : ℒ, Z i h * X i j * M.disc h))) ∧
      (∀ j, 0 ≤ t j ∧ 0 ≤ w j) := Iff.rfl

/-- Global optimality for the minimization problem `JDPEW-1`. -/
def IsJDPEW1Optimal [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (X : 𝒩 → ℳ → ℝ) (y : 𝒩 → ℝ) (Z : 𝒩 → ℒ → ℝ)
    (P : 𝒩 → ℳ → ℝ) (t w : ℳ → ℝ) : Prop :=
  IsJDPEW1Feasible M X y Z P t w ∧
  ∀ X' y' Z' P' t' w', IsJDPEW1Feasible M X' y' Z' P' t' w' →
    jdpew1Obj M X y Z t ≤ jdpew1Obj M X' y' Z' t'

lemma isJDPEW1Optimal_def [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (X : 𝒩 → ℳ → ℝ) (y : 𝒩 → ℝ) (Z : 𝒩 → ℒ → ℝ)
    (P : 𝒩 → ℳ → ℝ) (t w : ℳ → ℝ) :
    IsJDPEW1Optimal M X y Z P t w = (IsJDPEW1Feasible M X y Z P t w ∧
      ∀ X' y' Z' P' t' w', IsJDPEW1Feasible M X' y' Z' P' t' w' →
        jdpew1Obj M X y Z t ≤ jdpew1Obj M X' y' Z' t') := by rfl

@[simp]
lemma isJDPEW1Optimal_iff [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ} {Z : 𝒩 → ℒ → ℝ}
    {P : 𝒩 → ℳ → ℝ} {t w : ℳ → ℝ} :
    IsJDPEW1Optimal M X y Z P t w ↔ IsJDPEW1Feasible M X y Z P t w ∧
      ∀ X' y' Z' P' t' w', IsJDPEW1Feasible M X' y' Z' P' t' w' →
        jdpew1Obj M X y Z t ≤ jdpew1Obj M X' y' Z' t' := Iff.rfl

private lemma jdpew1Obj_eq_sum_lossNum_mul [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲]
    [Fintype ℒ] (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ} {Z : 𝒩 → ℒ → ℝ}
    (t : ℳ → ℝ) (hZ : ∀ i, IsSos1 (Z i)) :
    jdpew1Obj M X y Z t = ∑ j : ℳ, M.lam j * lossNum M X Z j * t j + ∑ i : 𝒩, M.theta * y i := by
  rw [jdpew1Obj_def]
  suffices h : ∑ j : ℳ, M.lam j * M.u0 j * RHat M j * t j +
      ∑ j : ℳ, M.lam j * ∑ i : 𝒩, VHat M i j * (RHat M j * X i j -
        PHat M i j * (∑ h : ℒ, Z i h * X i j * M.disc h) + CHat M i j * X i j) * t j +
      ∑ j : ℳ, M.lam j * ∑ i : 𝒩, M.beta j * PHat M i j *
        (-RHat M j * (∑ h : ℒ, Z i h * X i j * M.disc h) +
          PHat M i j * (∑ h : ℒ, Z i h * X i j * (M.disc h) ^ 2) -
          (∑ h : ℒ, Z i h * X i j * M.disc h) * CHat M i j) * t j =
      ∑ j : ℳ, M.lam j * lossNum M X Z j * t j by linarith
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [lossNum]
  rw [add_assoc, ← mul_add, ← Finset.sum_add_distrib, mul_add, add_mul, Finset.mul_sum,
    Finset.mul_sum, Finset.sum_mul]
  have hterm : ∑ i : 𝒩, M.lam j * (VHat M i j * (RHat M j * X i j -
        PHat M i j * (∑ h : ℒ, Z i h * X i j * M.disc h) + CHat M i j * X i j) * t j +
      M.beta j * PHat M i j * (-RHat M j * (∑ h : ℒ, Z i h * X i j * M.disc h) +
        PHat M i j * (∑ h : ℒ, Z i h * X i j * (M.disc h) ^ 2) -
        (∑ h : ℒ, Z i h * X i j * M.disc h) * CHat M i j) * t j) =
      ∑ i : 𝒩, M.lam j * ((VHat M i j - M.beta j * PHat M i j * discountFactor M Z i) *
        (RHat M j - PHat M i j * discountFactor M Z i + CHat M i j) * X i j) * t j :=
    Finset.sum_congr rfl fun i _ ↦ by rw [sum_zx_disc_eq, sum_zx_discSq_eq M (hZ i)]; ring
  rw [hterm]; ring

/-- On any `JDPEW-1`-feasible point, `jdpew1Obj` coincides identically with `jdpewLossObj`. -/
theorem jdpew1Obj_eq_jdpewLossObj [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ} {Z : 𝒩 → ℒ → ℝ}
    {P : 𝒩 → ℳ → ℝ} {t w : ℳ → ℝ} (h1 : IsJDPEW1Feasible M X y Z P t w) :
    jdpew1Obj M X y Z t = jdpewLossObj M X y Z := by
  rw [jdpew1Obj_eq_sum_lossNum_mul M t (feas_Z_sos1 h1.1), jdpewLossObj_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hw : w j = choiceDenom M P X j := by
    rw [h1.2.2.1 j, denom_eq_choiceDenom M (feas_P_eq h1.1) j]
  have hden : M.u0 j + ∑ i' : 𝒩,
      (VHat M i' j - M.beta j * PHat M i' j * discountFactor M Z i') * X i' j = w j := by
    rw [lossDenom_eq_choiceDenom M (feas_P_eq h1.1) j, ← hw]
  have htw : t j * w j = 1 := h1.2.1 j
  have hw0 : w j ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at htw; norm_num at htw
  have ht : t j = (w j)⁻¹ := by
    calc t j = t j * w j * (w j)⁻¹ := by field_simp [hw0]
      _ = (w j)⁻¹ := by rw [htw, one_mul]
  rw [hden, ht]; dsimp only [lossNum]; ring

/-- Global optimality in `JDPEW-1` (for some auxiliary `(t, w)`) is equivalent to global
optimality in `JDPEW`. -/
theorem isJDPEW1Optimal_iff_isJDPEWOptimal [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲]
    [Fintype ℒ] {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} (hM : M.HasValidDomain) {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ}
    {Z : 𝒩 → ℒ → ℝ} {P : 𝒩 → ℳ → ℝ} :
    (∃ t w, IsJDPEW1Optimal M X y Z P t w) ↔ IsJDPEWOptimal M X y Z P := by
  have hlift : ∀ {X' y' Z' P'}, IsJDPEWFeasible M X' y' Z' P' →
      IsJDPEW1Feasible M X' y' Z' P'
        (fun j ↦ (choiceDenom M P' X' j)⁻¹) (fun j ↦ choiceDenom M P' X' j) := fun hf' ↦ by
    have hpos := choiceDenom_pos hM (feas_X_binary hf') (feas_Z_sos1 hf') (feas_P_eq hf')
    exact ⟨hf', fun j ↦ inv_mul_cancel₀ (hpos j).ne',
      fun j ↦ (denom_eq_choiceDenom M (feas_P_eq hf') j).symm,
      fun j ↦ ⟨inv_nonneg.mpr (hpos j).le, (hpos j).le⟩⟩
  rw [isJDPEWOptimal_iff_min_loss hM]
  constructor
  · rintro ⟨t, w, hfeas1, hopt1⟩
    refine ⟨hfeas1.1, fun X' y' Z' P' hfeas' ↦ ?_⟩
    have h1' := hlift hfeas'
    have hle := hopt1 X' y' Z' P' _ _ h1'
    rwa [jdpew1Obj_eq_jdpewLossObj hfeas1, jdpew1Obj_eq_jdpewLossObj h1'] at hle
  · rintro ⟨hfeas, hmin⟩
    refine ⟨_, _, hlift hfeas, fun X' y' Z' P' t' w' h1' ↦ ?_⟩
    rw [jdpew1Obj_eq_jdpewLossObj (hlift hfeas), jdpew1Obj_eq_jdpewLossObj h1']
    exact hmin X' y' Z' P' h1'.1

end JDPEW1

section JDPEW2

/-- `IsBilinearMcCormickNonneg x z s 1` is identical to the four McCormick inequalities
`z + (x - 1) ≤ s`, `0 ≤ s`, `s ≤ z`, and `s ≤ x` linearizing `s = z * x`. -/
theorem isBilinearMcCormickNonneg_one_iff_linear (x z s : ℝ) :
    IsBilinearMcCormickNonneg x z s 1 ↔ z + (x - 1) ≤ s ∧ 0 ≤ s ∧ s ≤ z ∧ s ≤ x := by
  rw [isBilinearMcCormickNonneg_iff]
  constructor <;> intro ⟨h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Objective of the intermediate reformulation `JDPEW-2` with McCormick variable `s_{ijh}`. -/
noncomputable def jdpew2Obj [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (X : 𝒩 → ℳ → ℝ) (y : 𝒩 → ℝ)
    (s : 𝒩 → ℳ → ℒ → ℝ) (t : ℳ → ℝ) : ℝ :=
  ∑ j : ℳ, M.lam j * M.u0 j * RHat M j * t j + ∑ i : 𝒩, M.theta * y i +
    ∑ j : ℳ, M.lam j * ∑ i : 𝒩, VHat M i j * (RHat M j * X i j -
      PHat M i j * (∑ h : ℒ, s i j h * M.disc h) + CHat M i j * X i j) * t j +
    ∑ j : ℳ, M.lam j * ∑ i : 𝒩, M.beta j * PHat M i j *
      (-RHat M j * (∑ h : ℒ, s i j h * M.disc h) +
        PHat M i j * (∑ h : ℒ, s i j h * (M.disc h) ^ 2) -
        (∑ h : ℒ, s i j h * M.disc h) * CHat M i j) * t j

lemma jdpew2Obj_def [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (X : 𝒩 → ℳ → ℝ) (y : 𝒩 → ℝ)
    (s : 𝒩 → ℳ → ℒ → ℝ) (t : ℳ → ℝ) :
    jdpew2Obj M X y s t =
      ∑ j : ℳ, M.lam j * M.u0 j * RHat M j * t j + ∑ i : 𝒩, M.theta * y i +
        ∑ j : ℳ, M.lam j * ∑ i : 𝒩, VHat M i j * (RHat M j * X i j -
          PHat M i j * (∑ h : ℒ, s i j h * M.disc h) + CHat M i j * X i j) * t j +
        ∑ j : ℳ, M.lam j * ∑ i : 𝒩, M.beta j * PHat M i j *
          (-RHat M j * (∑ h : ℒ, s i j h * M.disc h) +
            PHat M i j * (∑ h : ℒ, s i j h * (M.disc h) ^ 2) -
            (∑ h : ℒ, s i j h * M.disc h) * CHat M i j) * t j := by rfl

/-- Feasibility for the intermediate problem `JDPEW-2`. -/
def IsJDPEW2Feasible [Fintype 𝒩] [Fintype 𝒲] [Fintype ℒ] (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ)
    (X : 𝒩 → ℳ → ℝ) (y : 𝒩 → ℝ) (Z : 𝒩 → ℒ → ℝ) (P : 𝒩 → ℳ → ℝ) (t w : ℳ → ℝ)
    (s : 𝒩 → ℳ → ℒ → ℝ) : Prop :=
  IsJDPEWFeasible M X y Z P ∧ (∀ j, t j * w j = 1) ∧ (∀ j, 0 ≤ t j ∧ 0 ≤ w j) ∧
  (∀ i j h, IsBilinearMcCormickNonneg (X i j) (Z i h) (s i j h) 1) ∧
  (∀ j, w j = M.u0 j + ∑ i : 𝒩,
    (VHat M i j * X i j - M.beta j * PHat M i j * (∑ h : ℒ, s i j h * M.disc h)))

lemma isJDPEW2Feasible_def [Fintype 𝒩] [Fintype 𝒲] [Fintype ℒ] (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ)
    (X : 𝒩 → ℳ → ℝ) (y : 𝒩 → ℝ) (Z : 𝒩 → ℒ → ℝ) (P : 𝒩 → ℳ → ℝ) (t w : ℳ → ℝ)
    (s : 𝒩 → ℳ → ℒ → ℝ) :
    IsJDPEW2Feasible M X y Z P t w s = (IsJDPEWFeasible M X y Z P ∧ (∀ j, t j * w j = 1) ∧
      (∀ j, 0 ≤ t j ∧ 0 ≤ w j) ∧
      (∀ i j h, IsBilinearMcCormickNonneg (X i j) (Z i h) (s i j h) 1) ∧
      (∀ j, w j = M.u0 j + ∑ i : 𝒩,
        (VHat M i j * X i j - M.beta j * PHat M i j * (∑ h : ℒ, s i j h * M.disc h)))) := by rfl

@[simp]
lemma isJDPEW2Feasible_iff [Fintype 𝒩] [Fintype 𝒲] [Fintype ℒ] {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ}
    {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ} {Z : 𝒩 → ℒ → ℝ} {P : 𝒩 → ℳ → ℝ} {t w : ℳ → ℝ}
    {s : 𝒩 → ℳ → ℒ → ℝ} :
    IsJDPEW2Feasible M X y Z P t w s ↔ IsJDPEWFeasible M X y Z P ∧ (∀ j, t j * w j = 1) ∧
      (∀ j, 0 ≤ t j ∧ 0 ≤ w j) ∧
      (∀ i j h, IsBilinearMcCormickNonneg (X i j) (Z i h) (s i j h) 1) ∧
      (∀ j, w j = M.u0 j + ∑ i : 𝒩,
        (VHat M i j * X i j - M.beta j * PHat M i j * (∑ h : ℒ, s i j h * M.disc h))) := Iff.rfl

/-- Global optimality for the intermediate problem `JDPEW-2`. -/
def IsJDPEW2Optimal [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (X : 𝒩 → ℳ → ℝ) (y : 𝒩 → ℝ) (Z : 𝒩 → ℒ → ℝ)
    (P : 𝒩 → ℳ → ℝ) (t w : ℳ → ℝ) (s : 𝒩 → ℳ → ℒ → ℝ) : Prop :=
  IsJDPEW2Feasible M X y Z P t w s ∧
  ∀ X' y' Z' P' t' w' s', IsJDPEW2Feasible M X' y' Z' P' t' w' s' →
    jdpew2Obj M X y s t ≤ jdpew2Obj M X' y' s' t'

lemma isJDPEW2Optimal_def [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (X : 𝒩 → ℳ → ℝ) (y : 𝒩 → ℝ) (Z : 𝒩 → ℒ → ℝ)
    (P : 𝒩 → ℳ → ℝ) (t w : ℳ → ℝ) (s : 𝒩 → ℳ → ℒ → ℝ) :
    IsJDPEW2Optimal M X y Z P t w s = (IsJDPEW2Feasible M X y Z P t w s ∧
      ∀ X' y' Z' P' t' w' s', IsJDPEW2Feasible M X' y' Z' P' t' w' s' →
        jdpew2Obj M X y s t ≤ jdpew2Obj M X' y' s' t') := by rfl

@[simp]
lemma isJDPEW2Optimal_iff [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ} {Z : 𝒩 → ℒ → ℝ}
    {P : 𝒩 → ℳ → ℝ} {t w : ℳ → ℝ} {s : 𝒩 → ℳ → ℒ → ℝ} :
    IsJDPEW2Optimal M X y Z P t w s ↔ IsJDPEW2Feasible M X y Z P t w s ∧
      ∀ X' y' Z' P' t' w' s', IsJDPEW2Feasible M X' y' Z' P' t' w' s' →
        jdpew2Obj M X y s t ≤ jdpew2Obj M X' y' s' t' := Iff.rfl

/-- On any `JDPEW-2`-feasible point, `s i j h = Z i h * X i j`. -/
theorem s_eq_mul_of_isJDPEW2Feasible [Fintype 𝒩] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ} {Z : 𝒩 → ℒ → ℝ}
    {P : 𝒩 → ℳ → ℝ} {t w : ℳ → ℝ} {s : 𝒩 → ℳ → ℒ → ℝ}
    (h2 : IsJDPEW2Feasible M X y Z P t w s) (i : 𝒩) (j : ℳ) (h : ℒ) :
    s i j h = Z i h * X i j := by
  have hZ := feas_Z_sos1 h2.1 i
  have heq := (IsBilinearMcCormickNonneg.eq_mul_of_isBinary
    (feas_X_binary h2.1 i j) (hZ.nonneg h) (hZ.le_one h)).mp (h2.2.2.2.1 i j h)
  linarith

/-- On any `JDPEW-2`-feasible point, `jdpew2Obj` equals `jdpew1Obj`. -/
theorem jdpew2Obj_eq_jdpew1Obj [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ} {Z : 𝒩 → ℒ → ℝ}
    {P : 𝒩 → ℳ → ℝ} {t w : ℳ → ℝ} {s : 𝒩 → ℳ → ℒ → ℝ}
    (h2 : IsJDPEW2Feasible M X y Z P t w s) : jdpew2Obj M X y s t = jdpew1Obj M X y Z t := by
  simp only [jdpew2Obj_def, jdpew1Obj_def, s_eq_mul_of_isJDPEW2Feasible h2]

/-- Global optimality in `JDPEW-2` (for some auxiliary `(t, w, s)`) is equivalent to global
optimality in `JDPEW`. -/
theorem isJDPEW2Optimal_iff_isJDPEWOptimal [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲]
    [Fintype ℒ] {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} (hM : M.HasValidDomain) {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ}
    {Z : 𝒩 → ℒ → ℝ} {P : 𝒩 → ℳ → ℝ} :
    (∃ t w s, IsJDPEW2Optimal M X y Z P t w s) ↔ IsJDPEWOptimal M X y Z P := by
  have h12 : ∀ {X' y' Z' P' t' w'}, IsJDPEW1Feasible M X' y' Z' P' t' w' →
      IsJDPEW2Feasible M X' y' Z' P' t' w' (fun i j h ↦ Z' i h * X' i j) := fun h1 ↦
    ⟨h1.1, h1.2.1, h1.2.2.2, fun i j h ↦
      (IsBilinearMcCormickNonneg.eq_mul_of_isBinary (feas_X_binary h1.1 i j)
        ((feas_Z_sos1 h1.1 i).nonneg h) ((feas_Z_sos1 h1.1 i).le_one h)).mpr (mul_comm _ _),
      h1.2.2.1⟩
  have h21 : ∀ {X' y' Z' P' t' w' s'}, IsJDPEW2Feasible M X' y' Z' P' t' w' s' →
      IsJDPEW1Feasible M X' y' Z' P' t' w' := fun h2 ↦
    ⟨h2.1, h2.2.1, fun j ↦ by simpa only [s_eq_mul_of_isJDPEW2Feasible h2] using h2.2.2.2.2 j,
      h2.2.2.1⟩
  rw [← isJDPEW1Optimal_iff_isJDPEWOptimal hM]
  constructor
  · rintro ⟨t, w, s, h2, hopt2⟩
    refine ⟨t, w, h21 h2, fun X' y' Z' P' t' w' h1' ↦ ?_⟩
    have hle := hopt2 X' y' Z' P' t' w' (fun i j h ↦ Z' i h * X' i j) (h12 h1')
    rwa [jdpew2Obj_eq_jdpew1Obj h2, jdpew2Obj_eq_jdpew1Obj (h12 h1')] at hle
  · rintro ⟨t, w, h1, hopt1⟩
    refine ⟨t, w, fun i j h ↦ Z i h * X i j, h12 h1, fun X' y' Z' P' t' w' s' h2' ↦ ?_⟩
    rw [jdpew2Obj_eq_jdpew1Obj (h12 h1), jdpew2Obj_eq_jdpew1Obj h2']
    exact hopt1 X' y' Z' P' t' w' (h21 h2')

end JDPEW2

section MISOCP

/-- Rotated second-order cone embedding of `(w, t)` with scalar component `√2`. -/
noncomputable def rotatedConeVec (w t : ℝ) : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) :=
  WithLp.toLp 2 (WithLp.toLp 2 (w, t), √2)

lemma rotatedConeVec_def (w t : ℝ) :
    rotatedConeVec w t = WithLp.toLp 2 (WithLp.toLp 2 (w, t), √2) := by rfl

/-- Membership of `rotatedConeVec w t` in `ProperCone.rotatedSecondOrderCone ℝ` is equivalent to
the hyperbolic conic inequality `0 ≤ w ∧ 0 ≤ t ∧ 1 ≤ w * t`. -/
theorem rotated_cone_iff_mul_ge_one (w t : ℝ) :
    rotatedConeVec w t ∈ ProperCone.rotatedSecondOrderCone ℝ ↔ 0 ≤ w ∧ 0 ≤ t ∧ 1 ≤ w * t := by
  rw [rotatedConeVec_def, ProperCone.mem_rotatedSecondOrderCone_iff]
  change 0 ≤ w ∧ 0 ≤ t ∧ ‖(√2 : ℝ)‖ ^ 2 ≤ 2 * w * t ↔ 0 ≤ w ∧ 0 ≤ t ∧ 1 ≤ w * t
  have hnorm : ‖(√2 : ℝ)‖ ^ 2 = 2 := by
    rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hnorm]
  constructor <;> rintro ⟨hw, ht, hmul⟩ <;> exact ⟨hw, ht, by linarith⟩

/-- Via `ProperCone.rotatedSecondOrderEquiv ℝ`, `0 ≤ w ∧ 0 ≤ t ∧ 1 ≤ w * t` is equivalently
membership in the standard Lorentz cone `ProperCone.secondOrderCone (WithLp 2 (ℝ × ℝ))`. -/
theorem standard_soc_iff_mul_ge_one (w t : ℝ) :
    ProperCone.rotatedSecondOrderEquiv ℝ (rotatedConeVec w t) ∈
      ProperCone.secondOrderCone (WithLp 2 (ℝ × ℝ)) ↔ 0 ≤ w ∧ 0 ≤ t ∧ 1 ≤ w * t := by
  rw [ProperCone.rotatedSecondOrderEquiv_mem_secondOrderCone_iff, rotated_cone_iff_mul_ge_one]

/-- `IsBilinearMcCormick z t g tL tU` is identical to the four McCormick inequalities linearizing
`g = t * z` for `t ∈ [tL, tU]`. -/
theorem isBilinearMcCormick_iff_linear (z t g tL tU : ℝ) :
    IsBilinearMcCormick z t g tL tU ↔
      t + (z - 1) * tU ≤ g ∧ z * tL ≤ g ∧ g ≤ t + (z - 1) * tL ∧ g ≤ z * tU := by
  rw [isBilinearMcCormick_iff]
  constructor <;> intro ⟨h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- When `z` is binary, `IsBilinearMcCormick z t g tL tU` simultaneously enforces `tL ≤ t ≤ tU`
and the exact bilinear equality `g = t * z`. -/
theorem isBilinearMcCormick_bounds_and_eq_mul_of_isBinary {z t g tL tU : ℝ}
    (hz : IsBinary z) (hmc : IsBilinearMcCormick z t g tL tU) :
    tL ≤ t ∧ t ≤ tU ∧ g = t * z := by
  rw [isBilinearMcCormick_iff] at hmc
  rcases hz with rfl | rfl <;> exact ⟨by linarith, by linarith, by linarith⟩

/-- Linear objective function of the full `JDPEW-MISOCP` formulation. -/
noncomputable def jdpewMISOCPObj [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (y : 𝒩 → ℝ) (t : ℳ → ℝ)
    (g : 𝒩 → ℳ → ℝ) (o : 𝒩 → ℳ → ℒ → ℝ) : ℝ :=
  ∑ j : ℳ, M.lam j * M.u0 j * RHat M j * t j + ∑ i : 𝒩, M.theta * y i +
    ∑ j : ℳ, M.lam j * ∑ i : 𝒩, VHat M i j * (RHat M j * g i j -
      PHat M i j * (∑ h : ℒ, o i j h * M.disc h) + CHat M i j * g i j) +
    ∑ j : ℳ, M.lam j * ∑ i : 𝒩, M.beta j * PHat M i j *
      (-RHat M j * (∑ h : ℒ, o i j h * M.disc h) +
        PHat M i j * (∑ h : ℒ, o i j h * (M.disc h) ^ 2) -
        (∑ h : ℒ, o i j h * M.disc h) * CHat M i j)

lemma jdpewMISOCPObj_def [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (y : 𝒩 → ℝ) (t : ℳ → ℝ)
    (g : 𝒩 → ℳ → ℝ) (o : 𝒩 → ℳ → ℒ → ℝ) :
    jdpewMISOCPObj M y t g o =
      ∑ j : ℳ, M.lam j * M.u0 j * RHat M j * t j + ∑ i : 𝒩, M.theta * y i +
        ∑ j : ℳ, M.lam j * ∑ i : 𝒩, VHat M i j * (RHat M j * g i j -
          PHat M i j * (∑ h : ℒ, o i j h * M.disc h) + CHat M i j * g i j) +
        ∑ j : ℳ, M.lam j * ∑ i : 𝒩, M.beta j * PHat M i j *
          (-RHat M j * (∑ h : ℒ, o i j h * M.disc h) +
            PHat M i j * (∑ h : ℒ, o i j h * (M.disc h) ^ 2) -
            (∑ h : ℒ, o i j h * M.disc h) * CHat M i j) := by rfl

/-- Feasibility for the full mixed-integer second-order cone program `JDPEW-MISOCP`. -/
def IsJDPEWMISOCPFeasible [Fintype 𝒩] [Fintype 𝒲] [Fintype ℒ] (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ)
    (X : 𝒩 → ℳ → ℝ) (y : 𝒩 → ℝ) (Z : 𝒩 → ℒ → ℝ) (P : 𝒩 → ℳ → ℝ) (t w : ℳ → ℝ)
    (s : 𝒩 → ℳ → ℒ → ℝ) (g : 𝒩 → ℳ → ℝ) (o : 𝒩 → ℳ → ℒ → ℝ) : Prop :=
  IsJDPEWFeasible M X y Z P ∧
  (∀ j, rotatedConeVec (w j) (t j) ∈ ProperCone.rotatedSecondOrderCone ℝ) ∧
  (∀ i j h, IsBilinearMcCormickNonneg (X i j) (Z i h) (s i j h) 1) ∧
  (∀ j, w j = M.u0 j + ∑ i : 𝒩,
    (VHat M i j * X i j - M.beta j * PHat M i j * (∑ h : ℒ, s i j h * M.disc h))) ∧
  (∀ i j, IsBilinearMcCormick (X i j) (t j) (g i j) (tLower M j) (tUpper M j)) ∧
  (∀ i j h, IsBilinearMcCormick (s i j h) (t j) (o i j h) (tLower M j) (tUpper M j))

lemma isJDPEWMISOCPFeasible_def [Fintype 𝒩] [Fintype 𝒲] [Fintype ℒ] (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ)
    (X : 𝒩 → ℳ → ℝ) (y : 𝒩 → ℝ) (Z : 𝒩 → ℒ → ℝ) (P : 𝒩 → ℳ → ℝ) (t w : ℳ → ℝ)
    (s : 𝒩 → ℳ → ℒ → ℝ) (g : 𝒩 → ℳ → ℝ) (o : 𝒩 → ℳ → ℒ → ℝ) :
    IsJDPEWMISOCPFeasible M X y Z P t w s g o = (IsJDPEWFeasible M X y Z P ∧
      (∀ j, rotatedConeVec (w j) (t j) ∈ ProperCone.rotatedSecondOrderCone ℝ) ∧
      (∀ i j h, IsBilinearMcCormickNonneg (X i j) (Z i h) (s i j h) 1) ∧
      (∀ j, w j = M.u0 j + ∑ i : 𝒩,
        (VHat M i j * X i j - M.beta j * PHat M i j * (∑ h : ℒ, s i j h * M.disc h))) ∧
      (∀ i j, IsBilinearMcCormick (X i j) (t j) (g i j) (tLower M j) (tUpper M j)) ∧
      (∀ i j h, IsBilinearMcCormick (s i j h) (t j) (o i j h) (tLower M j) (tUpper M j))) :=
  by rfl

@[simp]
lemma isJDPEWMISOCPFeasible_iff [Fintype 𝒩] [Fintype 𝒲] [Fintype ℒ] {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ}
    {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ} {Z : 𝒩 → ℒ → ℝ} {P : 𝒩 → ℳ → ℝ} {t w : ℳ → ℝ}
    {s : 𝒩 → ℳ → ℒ → ℝ} {g : 𝒩 → ℳ → ℝ} {o : 𝒩 → ℳ → ℒ → ℝ} :
    IsJDPEWMISOCPFeasible M X y Z P t w s g o ↔ IsJDPEWFeasible M X y Z P ∧
      (∀ j, rotatedConeVec (w j) (t j) ∈ ProperCone.rotatedSecondOrderCone ℝ) ∧
      (∀ i j h, IsBilinearMcCormickNonneg (X i j) (Z i h) (s i j h) 1) ∧
      (∀ j, w j = M.u0 j + ∑ i : 𝒩,
        (VHat M i j * X i j - M.beta j * PHat M i j * (∑ h : ℒ, s i j h * M.disc h))) ∧
      (∀ i j, IsBilinearMcCormick (X i j) (t j) (g i j) (tLower M j) (tUpper M j)) ∧
      (∀ i j h, IsBilinearMcCormick (s i j h) (t j) (o i j h) (tLower M j) (tUpper M j)) :=
  Iff.rfl

/-- Global optimality for the minimization problem `JDPEW-MISOCP`. -/
def IsJDPEWMISOCPOptimal [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (X : 𝒩 → ℳ → ℝ) (y : 𝒩 → ℝ) (Z : 𝒩 → ℒ → ℝ)
    (P : 𝒩 → ℳ → ℝ) (t w : ℳ → ℝ) (s : 𝒩 → ℳ → ℒ → ℝ)
    (g : 𝒩 → ℳ → ℝ) (o : 𝒩 → ℳ → ℒ → ℝ) : Prop :=
  IsJDPEWMISOCPFeasible M X y Z P t w s g o ∧
  ∀ X' y' Z' P' t' w' s' g' o', IsJDPEWMISOCPFeasible M X' y' Z' P' t' w' s' g' o' →
    jdpewMISOCPObj M y t g o ≤ jdpewMISOCPObj M y' t' g' o'

lemma isJDPEWMISOCPOptimal_def [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (X : 𝒩 → ℳ → ℝ) (y : 𝒩 → ℝ) (Z : 𝒩 → ℒ → ℝ)
    (P : 𝒩 → ℳ → ℝ) (t w : ℳ → ℝ) (s : 𝒩 → ℳ → ℒ → ℝ)
    (g : 𝒩 → ℳ → ℝ) (o : 𝒩 → ℳ → ℒ → ℝ) :
    IsJDPEWMISOCPOptimal M X y Z P t w s g o = (IsJDPEWMISOCPFeasible M X y Z P t w s g o ∧
      ∀ X' y' Z' P' t' w' s' g' o', IsJDPEWMISOCPFeasible M X' y' Z' P' t' w' s' g' o' →
        jdpewMISOCPObj M y t g o ≤ jdpewMISOCPObj M y' t' g' o') := by rfl

@[simp]
lemma isJDPEWMISOCPOptimal_iff [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ} {Z : 𝒩 → ℒ → ℝ}
    {P : 𝒩 → ℳ → ℝ} {t w : ℳ → ℝ} {s : 𝒩 → ℳ → ℒ → ℝ}
    {g : 𝒩 → ℳ → ℝ} {o : 𝒩 → ℳ → ℒ → ℝ} :
    IsJDPEWMISOCPOptimal M X y Z P t w s g o ↔ IsJDPEWMISOCPFeasible M X y Z P t w s g o ∧
      ∀ X' y' Z' P' t' w' s' g' o', IsJDPEWMISOCPFeasible M X' y' Z' P' t' w' s' g' o' →
        jdpewMISOCPObj M y t g o ≤ jdpewMISOCPObj M y' t' g' o' := Iff.rfl

/-- Every `JDPEW-MISOCP`-feasible point satisfies `s = z * x`, `g = t * x`, `o = s * t`, and
`w = choiceDenom`. -/
theorem aux_eq_of_isJDPEWMISOCPFeasible [Fintype 𝒩] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ} {Z : 𝒩 → ℒ → ℝ}
    {P : 𝒩 → ℳ → ℝ} {t w : ℳ → ℝ} {s : 𝒩 → ℳ → ℒ → ℝ}
    {g : 𝒩 → ℳ → ℝ} {o : 𝒩 → ℳ → ℒ → ℝ}
    (hf : IsJDPEWMISOCPFeasible M X y Z P t w s g o) :
    (∀ i j h, s i j h = Z i h * X i j) ∧ (∀ i j, g i j = t j * X i j) ∧
    (∀ i j h, o i j h = s i j h * t j) ∧ (∀ j, w j = choiceDenom M P X j) := by
  have hs : ∀ i j h, s i j h = Z i h * X i j := fun i j h ↦ by
    have hZ := feas_Z_sos1 hf.1 i
    have heq := (IsBilinearMcCormickNonneg.eq_mul_of_isBinary
      (feas_X_binary hf.1 i j) (hZ.nonneg h) (hZ.le_one h)).mp (hf.2.2.1 i j h)
    linarith
  have hg : ∀ i j, g i j = t j * X i j := fun i j ↦
    (isBilinearMcCormick_bounds_and_eq_mul_of_isBinary
      (feas_X_binary hf.1 i j) (hf.2.2.2.2.1 i j)).2.2
  have ho : ∀ i j h, o i j h = s i j h * t j := fun i j h ↦ by
    have hZb : IsBinary (Z i h) := ((isSos1_iff (Z i)).mp (feas_Z_sos1 hf.1 i)).1 h
    have hsBin : IsBinary (s i j h) := by rw [hs i j h]; exact hZb.mul (feas_X_binary hf.1 i j)
    have hmul :=
      (isBilinearMcCormick_bounds_and_eq_mul_of_isBinary hsBin (hf.2.2.2.2.2 i j h)).2.2
    linarith
  have hw : ∀ j, w j = choiceDenom M P X j := fun j ↦ by
    rw [hf.2.2.2.1 j]; simp only [hs]; exact denom_eq_choiceDenom M (feas_P_eq hf.1) j
  exact ⟨hs, hg, ho, hw⟩

/-- When `𝒩` is nonempty, the McCormick constraints on `g_{ij}` automatically force
`tLower M j ≤ t j ≤ tUpper M j` for every `JDPEW-MISOCP`-feasible point. -/
theorem t_mem_Icc_of_isJDPEWMISOCPFeasible [Fintype 𝒩] [Nonempty 𝒩] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ} {Z : 𝒩 → ℒ → ℝ}
    {P : 𝒩 → ℳ → ℝ} {t w : ℳ → ℝ} {s : 𝒩 → ℳ → ℒ → ℝ}
    {g : 𝒩 → ℳ → ℝ} {o : 𝒩 → ℳ → ℒ → ℝ}
    (hf : IsJDPEWMISOCPFeasible M X y Z P t w s g o) (j : ℳ) :
    tLower M j ≤ t j ∧ t j ≤ tUpper M j := by
  obtain ⟨i₀⟩ := ‹Nonempty 𝒩›
  have hb := isBilinearMcCormick_bounds_and_eq_mul_of_isBinary
    (feas_X_binary hf.1 i₀ j) (hf.2.2.2.2.1 i₀ j)
  exact ⟨hb.1, hb.2.1⟩

/-- On any `JDPEW-MISOCP`-feasible point, `jdpewMISOCPObj` coincides with `jdpew1Obj`. -/
theorem jdpewMISOCPObj_eq_jdpew1Obj [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ} {Z : 𝒩 → ℒ → ℝ}
    {P : 𝒩 → ℳ → ℝ} {t w : ℳ → ℝ} {s : 𝒩 → ℳ → ℒ → ℝ}
    {g : 𝒩 → ℳ → ℝ} {o : 𝒩 → ℳ → ℒ → ℝ}
    (hf : IsJDPEWMISOCPFeasible M X y Z P t w s g o) :
    jdpewMISOCPObj M y t g o = jdpew1Obj M X y Z t := by
  obtain ⟨hs, hg, ho, _⟩ := aux_eq_of_isJDPEWMISOCPFeasible hf
  rw [jdpewMISOCPObj_def, jdpew1Obj_def]
  have hsum1 (i : 𝒩) (j : ℳ) :
      (∑ h : ℒ, o i j h * M.disc h) = (∑ h : ℒ, Z i h * X i j * M.disc h) * t j := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun h _ ↦ by rw [ho i j h, hs i j h]; ring
  have hsum2 (i : 𝒩) (j : ℳ) :
      (∑ h : ℒ, o i j h * (M.disc h) ^ 2) = (∑ h : ℒ, Z i h * X i j * (M.disc h) ^ 2) * t j := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun h _ ↦ by rw [ho i j h, hs i j h]; ring
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (M.lam j * ·) ?_
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hg i j, hsum1 i j]; ring
  · refine Finset.sum_congr rfl fun j _ ↦ congrArg (M.lam j * ·) ?_
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hsum1 i j, hsum2 i j]; ring

/-- Under `HasTightConicDomain`, every `JDPEW-MISOCP`-feasible point satisfies
`jdpewLossObj M X y Z ≤ jdpewMISOCPObj M y t g o`, with equality iff `∀ j, t j * w j = 1`. -/
theorem jdpewLossObj_le_jdpewMISOCPObj [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} (hM : M.HasTightConicDomain) {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ}
    {Z : 𝒩 → ℒ → ℝ} {P : 𝒩 → ℳ → ℝ} {t w : ℳ → ℝ} {s : 𝒩 → ℳ → ℒ → ℝ}
    {g : 𝒩 → ℳ → ℝ} {o : 𝒩 → ℳ → ℒ → ℝ}
    (hf : IsJDPEWMISOCPFeasible M X y Z P t w s g o) :
    jdpewLossObj M X y Z ≤ jdpewMISOCPObj M y t g o ∧
      (jdpewLossObj M X y Z = jdpewMISOCPObj M y t g o ↔ ∀ j, t j * w j = 1) := by
  obtain ⟨_, _, _, hw⟩ := aux_eq_of_isJDPEWMISOCPFeasible hf
  have hmis : jdpewMISOCPObj M y t g o =
      ∑ j : ℳ, M.lam j * lossNum M X Z j * t j + ∑ i : 𝒩, M.theta * y i := by
    rw [jdpewMISOCPObj_eq_jdpew1Obj hf, jdpew1Obj_eq_sum_lossNum_mul M t (feas_Z_sos1 hf.1)]
  have hloss : jdpewLossObj M X y Z =
      ∑ j : ℳ, M.lam j * lossNum M X Z j * (w j)⁻¹ + ∑ i : 𝒩, M.theta * y i := by
    rw [jdpewLossObj_def]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [lossDenom_eq_choiceDenom M (feas_P_eq hf.1) j, ← hw j]; dsimp only [lossNum]; ring
  have hwpos : ∀ j, 0 < w j := fun j ↦ by
    rw [hw j]
    exact choiceDenom_pos hM.toHasValidDomain (feas_X_binary hf.1) (feas_Z_sos1 hf.1)
      (feas_P_eq hf.1) j
  have hinv_le : ∀ j, (w j)⁻¹ ≤ t j := fun j ↦ by
    have hcone := (rotated_cone_iff_mul_ge_one (w j) (t j)).mp (hf.2.1 j)
    have hwp := hwpos j
    calc (w j)⁻¹ = (w j)⁻¹ * 1 := (mul_one _).symm
      _ ≤ (w j)⁻¹ * (w j * t j) := mul_le_mul_of_nonneg_left hcone.2.2 (inv_nonneg.mpr hwp.le)
      _ = t j := by field_simp [hwp.ne']
  have hcoeff_pos : ∀ j, 0 < M.lam j * lossNum M X Z j := fun j ↦
    mul_pos (hM.lam_pos j) (lossNum_pos hM (feas_X_binary hf.1) (feas_Z_sos1 hf.1) j)
  have hterm_le : ∀ j ∈ (Finset.univ : Finset ℳ),
      M.lam j * lossNum M X Z j * (w j)⁻¹ ≤ M.lam j * lossNum M X Z j * t j := fun j _ ↦
    mul_le_mul_of_nonneg_left (hinv_le j) (hcoeff_pos j).le
  rw [hmis, hloss]
  refine ⟨by linarith [Finset.sum_le_sum hterm_le], ⟨fun heq j ↦ ?_, fun htight ↦ ?_⟩⟩
  · have hsum_eq : ∑ j' : ℳ, M.lam j' * lossNum M X Z j' * (w j')⁻¹ =
        ∑ j' : ℳ, M.lam j' * lossNum M X Z j' * t j' := by linarith
    have hj := (Finset.sum_eq_sum_iff_of_le hterm_le).mp hsum_eq j (Finset.mem_univ j)
    rw [(mul_left_cancel₀ (hcoeff_pos j).ne' hj).symm, inv_mul_cancel₀ (hwpos j).ne']
  · congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hwp := (hwpos j).ne'
    have htj : t j = (w j)⁻¹ := by
      calc t j = t j * w j * (w j)⁻¹ := by field_simp [hwp]
        _ = (w j)⁻¹ := by rw [htight j, one_mul]
    rw [htj]

/-- Canonical exact lift of `(X, Z, P)` to the auxiliary variables `(t, w, s, g, o)` of
`JDPEW-MISOCP`. -/
noncomputable def liftToMISOCP [Fintype 𝒩] [Fintype 𝒲] (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ)
    (X : 𝒩 → ℳ → ℝ) (Z : 𝒩 → ℒ → ℝ) (P : 𝒩 → ℳ → ℝ) :
    (ℳ → ℝ) × (ℳ → ℝ) × (𝒩 → ℳ → ℒ → ℝ) × (𝒩 → ℳ → ℝ) × (𝒩 → ℳ → ℒ → ℝ) :=
  (fun j ↦ (choiceDenom M P X j)⁻¹, fun j ↦ choiceDenom M P X j, fun i j h ↦ Z i h * X i j,
   fun i j ↦ (choiceDenom M P X j)⁻¹ * X i j,
   fun i j h ↦ Z i h * X i j * (choiceDenom M P X j)⁻¹)

lemma liftToMISOCP_def [Fintype 𝒩] [Fintype 𝒲] (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ)
    (X : 𝒩 → ℳ → ℝ) (Z : 𝒩 → ℒ → ℝ) (P : 𝒩 → ℳ → ℝ) :
    liftToMISOCP M X Z P = (fun j ↦ (choiceDenom M P X j)⁻¹, fun j ↦ choiceDenom M P X j,
      fun i j h ↦ Z i h * X i j, fun i j ↦ (choiceDenom M P X j)⁻¹ * X i j,
      fun i j h ↦ Z i h * X i j * (choiceDenom M P X j)⁻¹) := by rfl

/-- Under `HasValidDomain`, `liftToMISOCP` maps every `JDPEW`-feasible point to a
`JDPEW-MISOCP`-feasible point with tight rotated-cone equality `t j * w j = 1`. -/
theorem liftToMISOCP_feasible [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} (hM : M.HasValidDomain) {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ}
    {Z : 𝒩 → ℒ → ℝ} {P : 𝒩 → ℳ → ℝ} (hf : IsJDPEWFeasible M X y Z P) :
    let (t, w, s, g, o) := liftToMISOCP M X Z P
    IsJDPEWMISOCPFeasible M X y Z P t w s g o ∧ ∀ j, t j * w j = 1 := by
  rw [liftToMISOCP_def]; dsimp only
  have hpos := choiceDenom_pos hM (feas_X_binary hf) (feas_Z_sos1 hf) (feas_P_eq hf)
  have hIcc := inv_choiceDenom_mem_Icc hM (feas_X_binary hf) (feas_Z_sos1 hf) (feas_P_eq hf)
  refine ⟨⟨hf, fun j ↦ ?_, fun i j h ↦ ?_, fun j ↦ ?_, fun i j ↦ ?_, fun i j h ↦ ?_⟩,
    fun j ↦ inv_mul_cancel₀ (hpos j).ne'⟩
  · rw [rotated_cone_iff_mul_ge_one]
    exact ⟨(hpos j).le, inv_nonneg.mpr (hpos j).le, by rw [mul_inv_cancel₀ (hpos j).ne']⟩
  · exact (IsBilinearMcCormickNonneg.eq_mul_of_isBinary (feas_X_binary hf i j)
      ((feas_Z_sos1 hf i).nonneg h) ((feas_Z_sos1 hf i).le_one h)).mpr (mul_comm _ _)
  · exact (denom_eq_choiceDenom M (feas_P_eq hf) j).symm
  · exact (IsBilinearMcCormick.eq_mul_of_isBinary (feas_X_binary hf i j)
      (hIcc j).1 (hIcc j).2).mpr (mul_comm _ _)
  · have hZb : IsBinary (Z i h) := ((isSos1_iff (Z i)).mp (feas_Z_sos1 hf i)).1 h
    exact (IsBilinearMcCormick.eq_mul_of_isBinary (hZb.mul (feas_X_binary hf i j))
      (hIcc j).1 (hIcc j).2).mpr rfl

/-- The `JDPEW-MISOCP` objective of the canonical lift equals `jdpewLossObj`. -/
theorem liftToMISOCP_obj [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} (hM : M.HasValidDomain) {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ}
    {Z : 𝒩 → ℒ → ℝ} {P : 𝒩 → ℳ → ℝ} (hf : IsJDPEWFeasible M X y Z P) :
    let (t, _, _, g, o) := liftToMISOCP M X Z P
    jdpewMISOCPObj M y t g o = jdpewLossObj M X y Z := by
  have hlf := liftToMISOCP_feasible hM hf
  rw [liftToMISOCP_def] at hlf ⊢; dsimp only at hlf ⊢
  rw [jdpewMISOCPObj_eq_jdpew1Obj hlf.1]
  have hpos := choiceDenom_pos hM (feas_X_binary hf) (feas_Z_sos1 hf) (feas_P_eq hf)
  exact jdpew1Obj_eq_jdpewLossObj ⟨hf, hlf.2,
    fun j ↦ (denom_eq_choiceDenom M (feas_P_eq hf) j).symm,
    fun j ↦ ⟨inv_nonneg.mpr (hpos j).le, (hpos j).le⟩⟩

/-- Under `HasTightConicDomain`, every optimal solution of `JDPEW-MISOCP` achieves tight rotated
second-order cone equalities `t* j * w* j = 1`, projects to an optimal solution of `JDPEW`, and
satisfies `jdpewObj M X* y* P* = jdpewConst M - jdpewMISOCPObj M y* t* g* o*`. -/
theorem prop2_misocp_optimal_implies_jdpew_optimal [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ]
    [Fintype 𝒲] [Fintype ℒ] {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} (hM : M.HasTightConicDomain)
    {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ} {Z : 𝒩 → ℒ → ℝ} {P : 𝒩 → ℳ → ℝ} {t w : ℳ → ℝ}
    {s : 𝒩 → ℳ → ℒ → ℝ} {g : 𝒩 → ℳ → ℝ} {o : 𝒩 → ℳ → ℒ → ℝ}
    (hopt : IsJDPEWMISOCPOptimal M X y Z P t w s g o) :
    IsJDPEWOptimal M X y Z P ∧ (∀ j, t j * w j = 1) ∧
      jdpewObj M X y P = jdpewConst M - jdpewMISOCPObj M y t g o := by
  have hfeas := hopt.1.1
  have hbound := jdpewLossObj_le_jdpewMISOCPObj hM hopt.1
  have hlift := liftToMISOCP_feasible hM.toHasValidDomain hfeas
  have hliftObj := liftToMISOCP_obj hM.toHasValidDomain hfeas
  rw [liftToMISOCP_def] at hlift hliftObj; dsimp only at hlift hliftObj
  have hle_lift : jdpewMISOCPObj M y t g o ≤ jdpewLossObj M X y Z := by
    rw [← hliftObj]; exact hopt.2 X y Z P _ _ _ _ _ hlift.1
  have heq : jdpewLossObj M X y Z = jdpewMISOCPObj M y t g o := le_antisymm hbound.1 hle_lift
  refine ⟨(isJDPEWOptimal_iff_min_loss hM.toHasValidDomain).mpr ⟨hfeas, fun X' y' Z' P' hf' ↦ ?_⟩,
    hbound.2.mp heq, by rw [← heq, jdpewObj_eq_const_sub_loss hM.toHasValidDomain hfeas]⟩
  have hl' := liftToMISOCP_feasible hM.toHasValidDomain hf'
  have ho' := liftToMISOCP_obj hM.toHasValidDomain hf'
  rw [liftToMISOCP_def] at hl' ho'; dsimp only at hl' ho'
  calc jdpewLossObj M X y Z = jdpewMISOCPObj M y t g o := heq
    _ ≤ jdpewMISOCPObj M y' _ _ _ := hopt.2 X' y' Z' P' _ _ _ _ _ hl'.1
    _ = jdpewLossObj M X' y' Z' := ho'

/-- Conversely, under `HasTightConicDomain`, every optimal solution of `JDPEW` lifts via
`liftToMISOCP` to an optimal solution of `JDPEW-MISOCP` with matching shifted optimal value. -/
theorem jdpew_optimal_implies_exists_misocp_optimal [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ]
    [Fintype 𝒲] [Fintype ℒ] {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} (hM : M.HasTightConicDomain)
    {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ} {Z : 𝒩 → ℒ → ℝ} {P : 𝒩 → ℳ → ℝ}
    (hopt : IsJDPEWOptimal M X y Z P) :
    let (t, w, s, g, o) := liftToMISOCP M X Z P
    IsJDPEWMISOCPOptimal M X y Z P t w s g o ∧
      jdpewObj M X y P = jdpewConst M - jdpewMISOCPObj M y t g o := by
  rw [isJDPEWOptimal_iff_min_loss hM.toHasValidDomain] at hopt
  have hlift := liftToMISOCP_feasible hM.toHasValidDomain hopt.1
  have hliftObj := liftToMISOCP_obj hM.toHasValidDomain hopt.1
  rw [liftToMISOCP_def] at hlift hliftObj ⊢; dsimp only at hlift hliftObj ⊢
  refine ⟨⟨hlift.1, fun X' y' Z' P' t' w' s' g' o' hf' ↦ ?_⟩,
    by rw [hliftObj, jdpewObj_eq_const_sub_loss hM.toHasValidDomain hopt.1]⟩
  calc jdpewMISOCPObj M y _ _ _ = jdpewLossObj M X y Z := hliftObj
    _ ≤ jdpewLossObj M X' y' Z' := hopt.2 X' y' Z' P' hf'.1
    _ ≤ jdpewMISOCPObj M y' t' g' o' := (jdpewLossObj_le_jdpewMISOCPObj hM hf').1

/-- Equivalence between `JDPEW` optimality and existence of an optimal `JDPEW-MISOCP` lift under
`HasTightConicDomain`. -/
theorem isJDPEWOptimal_iff_exists_misocp_optimal [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ]
    [Fintype 𝒲] [Fintype ℒ] {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} (hM : M.HasTightConicDomain)
    {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ} {Z : 𝒩 → ℒ → ℝ} {P : 𝒩 → ℳ → ℝ} :
    IsJDPEWOptimal M X y Z P ↔ ∃ t w s g o, IsJDPEWMISOCPOptimal M X y Z P t w s g o := by
  constructor
  · intro hopt
    have h := jdpew_optimal_implies_exists_misocp_optimal hM hopt
    rw [liftToMISOCP_def] at h; exact ⟨_, _, _, _, _, h.1⟩
  · rintro ⟨t, w, s, g, o, hopt⟩; exact (prop2_misocp_optimal_implies_jdpew_optimal hM hopt).1

/-- Under the sharp nonnegativity condition `∀ j, 0 ≤ RHat M j` (together with `HasValidDomain`),
every `JDPEW-MISOCP`-feasible point satisfies `jdpewLossObj M X y Z ≤ jdpewMISOCPObj M y t g o`. -/
theorem jdpewLossObj_le_jdpewMISOCPObj_of_RHat_nonneg [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ]
    [Fintype 𝒲] [Fintype ℒ] {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} (hM : M.HasValidDomain)
    (hR : ∀ j, 0 ≤ RHat M j) {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ} {Z : 𝒩 → ℒ → ℝ} {P : 𝒩 → ℳ → ℝ}
    {t w : ℳ → ℝ} {s : 𝒩 → ℳ → ℒ → ℝ} {g : 𝒩 → ℳ → ℝ} {o : 𝒩 → ℳ → ℒ → ℝ}
    (hf : IsJDPEWMISOCPFeasible M X y Z P t w s g o) :
    jdpewLossObj M X y Z ≤ jdpewMISOCPObj M y t g o := by
  obtain ⟨_, _, _, hw⟩ := aux_eq_of_isJDPEWMISOCPFeasible hf
  have hmis : jdpewMISOCPObj M y t g o =
      ∑ j : ℳ, M.lam j * lossNum M X Z j * t j + ∑ i : 𝒩, M.theta * y i := by
    rw [jdpewMISOCPObj_eq_jdpew1Obj hf, jdpew1Obj_eq_sum_lossNum_mul M t (feas_Z_sos1 hf.1)]
  have hloss : jdpewLossObj M X y Z =
      ∑ j : ℳ, M.lam j * lossNum M X Z j * (w j)⁻¹ + ∑ i : 𝒩, M.theta * y i := by
    rw [jdpewLossObj_def]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [lossDenom_eq_choiceDenom M (feas_P_eq hf.1) j, ← hw j]; dsimp only [lossNum]; ring
  have hwpos : ∀ j, 0 < w j := fun j ↦ by
    rw [hw j]
    exact choiceDenom_pos hM (feas_X_binary hf.1) (feas_Z_sos1 hf.1) (feas_P_eq hf.1) j
  have hinv_le : ∀ j, (w j)⁻¹ ≤ t j := fun j ↦ by
    have hcone := (rotated_cone_iff_mul_ge_one (w j) (t j)).mp (hf.2.1 j)
    have hwp := hwpos j
    calc (w j)⁻¹ = (w j)⁻¹ * 1 := (mul_one _).symm
      _ ≤ (w j)⁻¹ * (w j * t j) := mul_le_mul_of_nonneg_left hcone.2.2 (inv_nonneg.mpr hwp.le)
      _ = t j := by field_simp [hwp.ne']
  have hcoeff_nn : ∀ j, 0 ≤ M.lam j * lossNum M X Z j := fun j ↦
    mul_nonneg (hM.lam_nonneg j) (lossNum_nonneg hM hR (feas_X_binary hf.1) (feas_Z_sos1 hf.1) j)
  rw [hmis, hloss]
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
    mul_le_mul_of_nonneg_left (hinv_le j) (hcoeff_nn j)
  linarith

/-- Sharp repair of Proposition 2 for discrete optimality: `HasValidDomain` together with
`∀ j, 0 ≤ RHat M j` suffices for every `JDPEW-MISOCP` optimum to project to a `JDPEW` optimum with
matching shifted objective value (strict cone tightness `t j * w j = 1` additionally requires
`HasTightConicDomain`). -/
theorem prop2_misocp_optimal_implies_jdpew_optimal_of_RHat_nonneg [Fintype 𝒩] [Nonempty 𝒩]
    [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ] {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} (hM : M.HasValidDomain)
    (hR : ∀ j, 0 ≤ RHat M j) {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ} {Z : 𝒩 → ℒ → ℝ} {P : 𝒩 → ℳ → ℝ}
    {t w : ℳ → ℝ} {s : 𝒩 → ℳ → ℒ → ℝ} {g : 𝒩 → ℳ → ℝ} {o : 𝒩 → ℳ → ℒ → ℝ}
    (hopt : IsJDPEWMISOCPOptimal M X y Z P t w s g o) :
    IsJDPEWOptimal M X y Z P ∧
      jdpewObj M X y P = jdpewConst M - jdpewMISOCPObj M y t g o := by
  have hfeas := hopt.1.1
  have hbound := jdpewLossObj_le_jdpewMISOCPObj_of_RHat_nonneg hM hR hopt.1
  have hlift := liftToMISOCP_feasible hM hfeas
  have hliftObj := liftToMISOCP_obj hM hfeas
  rw [liftToMISOCP_def] at hlift hliftObj; dsimp only at hlift hliftObj
  have hle_lift : jdpewMISOCPObj M y t g o ≤ jdpewLossObj M X y Z := by
    rw [← hliftObj]; exact hopt.2 X y Z P _ _ _ _ _ hlift.1
  have heq : jdpewLossObj M X y Z = jdpewMISOCPObj M y t g o := le_antisymm hbound hle_lift
  refine ⟨(isJDPEWOptimal_iff_min_loss hM).mpr ⟨hfeas, fun X' y' Z' P' hf' ↦ ?_⟩,
    by rw [← heq, jdpewObj_eq_const_sub_loss hM hfeas]⟩
  have hl' := liftToMISOCP_feasible hM hf'
  have ho' := liftToMISOCP_obj hM hf'
  rw [liftToMISOCP_def] at hl' ho'; dsimp only at hl' ho'
  calc jdpewLossObj M X y Z = jdpewMISOCPObj M y t g o := heq
    _ ≤ jdpewMISOCPObj M y' _ _ _ := hopt.2 X' y' Z' P' _ _ _ _ _ hl'.1
    _ = jdpewLossObj M X' y' Z' := ho'

/-- Sharp equivalence between `JDPEW` optimality and existence of an optimal `JDPEW-MISOCP` lift
under `HasValidDomain` and `∀ j, 0 ≤ RHat M j`. -/
theorem isJDPEWOptimal_iff_exists_misocp_optimal_of_RHat_nonneg [Fintype 𝒩] [Nonempty 𝒩]
    [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ] {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} (hM : M.HasValidDomain)
    (hR : ∀ j, 0 ≤ RHat M j) {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ} {Z : 𝒩 → ℒ → ℝ} {P : 𝒩 → ℳ → ℝ} :
    IsJDPEWOptimal M X y Z P ↔ ∃ t w s g o, IsJDPEWMISOCPOptimal M X y Z P t w s g o := by
  constructor
  · intro hopt
    rw [isJDPEWOptimal_iff_min_loss hM] at hopt
    have hlift := liftToMISOCP_feasible hM hopt.1
    have hliftObj := liftToMISOCP_obj hM hopt.1
    rw [liftToMISOCP_def] at hlift hliftObj; dsimp only at hlift hliftObj
    refine ⟨_, _, _, _, _, hlift.1, fun X' y' Z' P' t' w' s' g' o' hf' ↦ ?_⟩
    calc jdpewMISOCPObj M y _ _ _ = jdpewLossObj M X y Z := hliftObj
      _ ≤ jdpewLossObj M X' y' Z' := hopt.2 X' y' Z' P' hf'.1
      _ ≤ jdpewMISOCPObj M y' t' g' o' := jdpewLossObj_le_jdpewMISOCPObj_of_RHat_nonneg hM hR hf'
  · rintro ⟨t, w, s, g, o, hopt⟩
    exact (prop2_misocp_optimal_implies_jdpew_optimal_of_RHat_nonneg hM hR hopt).1

end MISOCP

section WitnessAndComplexity

/-- Non-vacuity witness: `sampleParams` lifts canonically to a `JDPEW-MISOCP`-feasible point with
tight rotated second-order cone equalities and matching shifted objective. -/
theorem sampleParams_liftToMISOCP_feasible :
    let (t, w, s, g, o) := liftToMISOCP sampleParams sampleX sampleZ sampleP
    IsJDPEWMISOCPFeasible sampleParams sampleX sampleY sampleZ sampleP t w s g o ∧
      (∀ j, t j * w j = 1) ∧
      jdpewMISOCPObj sampleParams sampleY t g o =
        jdpewConst sampleParams - jdpewObj sampleParams sampleX sampleY sampleP := by
  have hM := sampleParams_hasTightConicDomain.toHasValidDomain
  have hf := sampleParams_feasible_and_pos_profit.1
  have hlift := liftToMISOCP_feasible hM hf
  have hobj := liftToMISOCP_obj hM hf
  rw [liftToMISOCP_def] at hlift hobj ⊢; dsimp only at hlift hobj ⊢
  exact ⟨hlift.1, hlift.2, by rw [hobj, jdpewObj_eq_const_sub_loss hM hf]; ring⟩

/-- Binary variable count `mn + nl + n` of `JDPEW-MISOCP` (`X`, `Z`, `y`). -/
def misocpBinaryVarCount (m n l : ℕ) : ℕ := m * n + n * l + n
lemma misocpBinaryVarCount_def (m n l : ℕ) :
    misocpBinaryVarCount m n l = m * n + n * l + n := by rfl

/-- Continuous variable count `2mnl + 2mn + 2m` of `JDPEW-MISOCP` (`s, o, P, g, t, w`). -/
def misocpContVarCount (m n l : ℕ) : ℕ := 2 * m * n * l + 2 * m * n + 2 * m
lemma misocpContVarCount_def (m n l : ℕ) :
    misocpContVarCount m n l = 2 * m * n * l + 2 * m * n + 2 * m := by rfl

/-- Binary variable count `mn + n` of ITS Step 1 (`X`, `y`). -/
def itsStep1BinaryVarCount (m n : ℕ) : ℕ := m * n + n
lemma itsStep1BinaryVarCount_def (m n : ℕ) : itsStep1BinaryVarCount m n = m * n + n := by rfl

/-- Continuous variable count `mn + 2m` of ITS Step 1 (`g`, `t`, `w`). -/
def itsStep1ContVarCount (m n : ℕ) : ℕ := m * n + 2 * m
lemma itsStep1ContVarCount_def (m n : ℕ) : itsStep1ContVarCount m n = m * n + 2 * m := by rfl

/-- Binary variable count `nl` of ITS Step 2 (`Z`). -/
def itsStep2BinaryVarCount (n l : ℕ) : ℕ := n * l
lemma itsStep2BinaryVarCount_def (n l : ℕ) : itsStep2BinaryVarCount n l = n * l := by rfl

/-- Continuous variable count `mnl + mn + 2m` of ITS Step 2 (`g_{ijh}`, `P`, `t`, `w`). -/
def itsStep2ContVarCount (m n l : ℕ) : ℕ := m * n * l + m * n + 2 * m
lemma itsStep2ContVarCount_def (m n l : ℕ) :
    itsStep2ContVarCount m n l = m * n * l + m * n + 2 * m := by rfl

/-- Quadratic (rotated second-order cone) constraint count `m` for `JDPEW-MISOCP` and ITS. -/
def quadConstraintCount (m : ℕ) : ℕ := m
lemma quadConstraintCount_def (m : ℕ) : quadConstraintCount m = m := by rfl

/-- Structural linear constraint count `n^2 + 7mnl + 6mn + n + m + wm` of `JDPEW-MISOCP`
(excluding variable nonnegativity bounds `s ≥ 0`, `t ≥ 0`, `w ≥ 0`, `p ≥ 0`). -/
def misocpLinearConstraintCount (m n w l : ℕ) : ℕ :=
  n ^ 2 + 7 * m * n * l + 6 * m * n + n + m + w * m
lemma misocpLinearConstraintCount_def (m n w l : ℕ) :
    misocpLinearConstraintCount m n w l = n ^ 2 + 7 * m * n * l + 6 * m * n + n + m + w * m := by
  rfl

/-- Explicit linear constraint count `n^2 + 8mnl + 6mn + n + m + wm` of `JDPEW-MISOCP` when the
`mnl` nonnegativity inequalities `s_{ijh} ≥ 0` are counted explicitly. -/
def misocpExplicitLinearConstraintCount (m n w l : ℕ) : ℕ :=
  n ^ 2 + 8 * m * n * l + 6 * m * n + n + m + w * m
lemma misocpExplicitLinearConstraintCount_def (m n w l : ℕ) :
    misocpExplicitLinearConstraintCount m n w l =
      n ^ 2 + 8 * m * n * l + 6 * m * n + n + m + w * m := by rfl

/-- Structural linear constraint count `5mn + wm + m` of ITS Step 1. -/
def itsStep1LinearConstraintCount (m n w : ℕ) : ℕ := 5 * m * n + w * m + m
lemma itsStep1LinearConstraintCount_def (m n w : ℕ) :
    itsStep1LinearConstraintCount m n w = 5 * m * n + w * m + m := by rfl

/-- Structural linear constraint count `n^2 + 4mnl + mn + n + m` of ITS Step 2. -/
def itsStep2LinearConstraintCount (m n l : ℕ) : ℕ := n ^ 2 + 4 * m * n * l + m * n + n + m
lemma itsStep2LinearConstraintCount_def (m n l : ℕ) :
    itsStep2LinearConstraintCount m n l = n ^ 2 + 4 * m * n * l + m * n + n + m := by rfl

/-- Exact algebraic decompositions of variable counts for `JDPEW-MISOCP` and ITS Steps 1–2. -/
theorem varCount_decompositions (m n l : ℕ) :
    (m * n + n * l + n = misocpBinaryVarCount m n l) ∧
    (m * n * l + m * n * l + m * n + m * n + m + m = misocpContVarCount m n l) ∧
    (m * n + n = itsStep1BinaryVarCount m n) ∧ (m * n + m + m = itsStep1ContVarCount m n) ∧
    (n * l = itsStep2BinaryVarCount n l) ∧
    (m * n * l + m * n + m + m = itsStep2ContVarCount m n l) ∧
    (itsStep1BinaryVarCount m n + itsStep2BinaryVarCount n l = misocpBinaryVarCount m n l) := by
  rw [misocpBinaryVarCount_def, misocpContVarCount_def, itsStep1BinaryVarCount_def,
    itsStep1ContVarCount_def, itsStep2BinaryVarCount_def, itsStep2ContVarCount_def]
  exact ⟨rfl, by ring, rfl, by ring, rfl, by ring, by ring⟩

/-- Exact algebraic decompositions of linear constraint families for `JDPEW-MISOCP` and ITS. -/
theorem linearConstraintCount_decompositions (m n w l : ℕ) :
    (m * n + w * m + n + n ^ 2 + m * n + 3 * m * n * l + m + 4 * m * n + 4 * m * n * l =
      misocpLinearConstraintCount m n w l) ∧
    (m * n + w * m + n + n ^ 2 + m * n + 4 * m * n * l + m + 4 * m * n + 4 * m * n * l =
      misocpExplicitLinearConstraintCount m n w l) ∧
    (m * n + w * m + m + 4 * m * n = itsStep1LinearConstraintCount m n w) ∧
    (n + n ^ 2 + m * n + m + 4 * m * n * l = itsStep2LinearConstraintCount m n l) := by
  rw [misocpLinearConstraintCount_def, misocpExplicitLinearConstraintCount_def,
    itsStep1LinearConstraintCount_def, itsStep2LinearConstraintCount_def]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Exact identity relating `misocpLinearConstraintCount` to `n^2 + 7mnl + 6mn + 2m + wm`:
they differ by `n - m` (the `n` SOS1 sum constraints vs. one extra `m` term). -/
theorem table2b_misocp_linear_count_discrepancy (m n w l : ℕ) :
    misocpLinearConstraintCount m n w l + m =
      (n ^ 2 + 7 * m * n * l + 6 * m * n + 2 * m + w * m) + n := by
  rw [misocpLinearConstraintCount_def]; ring

end WitnessAndComplexity

end Papers.arxiv_2501_18203
