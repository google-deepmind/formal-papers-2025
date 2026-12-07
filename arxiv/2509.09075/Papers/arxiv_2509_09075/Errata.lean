module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chloe Ngo, Christian Parkinson, Weinan
   Wang, "Optimal Control of an SIR Model with Noncompliance as a Social Contagion",
   arXiv:2509.09075 (v3), https://arxiv.org/abs/2509.09075. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2509_09075.ReproductiveRatio
public import Papers.arxiv_2509_09075.SobolevWeakSol
public import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Analysis.ODE.PlanarStability
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.Distribution.TestFunction.Divergence

/-!
# Source Discrepancy Counterexamples: Reproductive Ratio and Weak Formulation

Genuine-carrier counterexamples under all standing assumptions of Ngo, Parkinson, and Wang
(`arXiv:2509.09075v3`) witnessing the first two statement discrepancies in
`Revised_Manuscript1_clean.tex`, plus the `M = 0` BV constancy
lemma used in `Papers/arxiv-2509.09075/ErrataSQH.lean`:

1. Printed `\eqref{eq:Rnot}` (`printedReprodRatio`, line 268): breaks Proposition 2.2(i)–(ii) and
   reverses Theorem 2.3(ii)'s stability threshold against `nextGenF - nextGenV` in both directions.
2. Signless `\eqref{eq:weakForm}` (`SatisfiesPrintedWeakEq`, lines 329, 347): omitting `-` fails on
   a valid nonnegative `controlToState` trajectory paired with a `C_c^1` bump function.
-/

public section

open Filter Function intervalIntegral Matrix MeasureTheory Metric Polynomial Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2509_09075

/-! ### 1. Discrepancies for Printed `\eqref{eq:Rnot}` (`printedReprodRatio`) -/

/-- Counterexample to Proposition 2.2(i) for `\mu` under `printedReprodRatio`. -/
theorem printedReprodRatio_not_antitone_mu :
    let β : ℝ := 1; let γ : ℝ := 1; let δ : ℝ := 1; let μStar : ℝ := 10; let α : ℝ := 1 / 2
    let η : ℝ := 0; let ν : ℝ := 0; let s : ℝ := 1; let sStar : ℝ := 1; let μ₁ : ℝ := 0
    let μ₂ : ℝ := 10
    0 < β ∧ 0 < γ ∧ 0 < δ ∧ α ∈ Icc 0 1 ∧ 0 ≤ η ∧ μ₁ ∈ Icc 0 μStar ∧ μ₂ ∈ Icc 0 μStar ∧
      μ₁ < μ₂ ∧ 0 ≤ ν ∧ 0 ≤ s ∧ 0 ≤ sStar ∧
      printedReprodRatio β γ δ μStar α η μ₁ ν s sStar = 5 / 8 ∧
      printedReprodRatio β γ δ μStar α η μ₂ ν s sStar = 5 / 4 ∧
      printedReprodRatio β γ δ μStar α η μ₁ ν s sStar <
        printedReprodRatio β γ δ μStar α η μ₂ ν s sStar := by
  intro β γ δ μStar α η ν s sStar μ₁ μ₂; rw [printedReprodRatio_def, printedReprodRatio_def]
  repeat' first | refine ⟨?_, ?_⟩ | norm_num

/-- Counterexample to Proposition 2.2(i) for `\alpha` under `printedReprodRatio`. -/
theorem printedReprodRatio_not_antitone_alpha :
    let β : ℝ := 1; let γ : ℝ := 1; let δ : ℝ := 1; let μStar : ℝ := 10; let η : ℝ := 0
    let μ : ℝ := 10; let ν : ℝ := 0; let s : ℝ := 1; let sStar : ℝ := 1; let α₁ : ℝ := 0
    let α₂ : ℝ := 1 / 5
    0 < β ∧ 0 < γ ∧ 0 < δ ∧ α₁ ∈ Icc 0 1 ∧ α₂ ∈ Icc 0 1 ∧ α₁ < α₂ ∧ 0 ≤ η ∧
      μ ∈ Icc 0 μStar ∧ 0 ≤ ν ∧ 0 ≤ s ∧ 0 ≤ sStar ∧
      printedReprodRatio β γ δ μStar α₁ η μ ν s sStar = 1 ∧
      printedReprodRatio β γ δ μStar α₂ η μ ν s sStar = 61 / 50 ∧
      printedReprodRatio β γ δ μStar α₁ η μ ν s sStar <
        printedReprodRatio β γ δ μStar α₂ η μ ν s sStar := by
  intro β γ δ μStar η μ ν s sStar α₁ α₂; rw [printedReprodRatio_def, printedReprodRatio_def]
  repeat' first | refine ⟨?_, ?_⟩ | norm_num

/-- Counterexample to Proposition 2.2(ii) along `s + s^* = b / \delta` under
`printedReprodRatio`. -/
theorem printedReprodRatio_not_monotone_dfeSlice :
    let b : ℝ := 4; let δ : ℝ := 1; let β : ℝ := 1; let γ : ℝ := 1; let μStar : ℝ := 10
    let α : ℝ := 1 / 2; let η : ℝ := 0; let μ : ℝ := 10; let ν : ℝ := 0; let s₁Star : ℝ := 2
    let s₂Star : ℝ := 4
    0 < b ∧ 0 < δ ∧ 0 < β ∧ 0 < γ ∧ α ∈ Icc 0 1 ∧ 0 ≤ η ∧ μ ∈ Icc 0 μStar ∧ 0 ≤ ν ∧
      s₁Star ∈ Icc 0 (b / δ) ∧ s₂Star ∈ Icc 0 (b / δ) ∧ s₁Star < s₂Star ∧
      printedReprodRatio β γ δ μStar α η μ ν (b / δ - s₁Star) s₁Star = 15 / 4 ∧
      printedReprodRatio β γ δ μStar α η μ ν (b / δ - s₂Star) s₂Star = 2 ∧
      printedReprodRatio β γ δ μStar α η μ ν (b / δ - s₂Star) s₂Star <
        printedReprodRatio β γ δ μStar α η μ ν (b / δ - s₁Star) s₁Star := by
  intro b δ β γ μStar α η μ ν s₁Star s₂Star; rw [printedReprodRatio_def, printedReprodRatio_def]
  repeat' first | refine ⟨?_, ?_⟩ | norm_num

/-- Threshold reversal Case A for Theorem 2.3(ii) at `(s_2, s_2^*)`:
`printedReprodRatio < 1 < reprodRatio` while `nextGenF - nextGenV` is unstable (`det < 0`). -/
theorem printedReprodRatio_lt_one_while_reprodRatio_gt_one_dfe2 :
    let b : ℝ := 4; let δ : ℝ := 1; let β : ℝ := 11 / 20; let γ : ℝ := 1; let μStar : ℝ := 2
    let α : ℝ := 1 / 2; let η : ℝ := 0; let μ : ℝ := 0; let ν : ℝ := 0
    let s₂ := dfe2Compliant δ μStar μ ν; let s₂Star := dfe2Noncompliant b δ μStar μ ν
    let J := nextGenF β α s₂ s₂Star - nextGenV γ δ μStar η μ ν s₂Star
    0 < b ∧ 0 < δ ∧ 0 < β ∧ 0 < γ ∧ α ∈ Icc 0 1 ∧ 0 ≤ η ∧ 0 ≤ μ ∧ μ < μStar ∧ 0 ≤ ν ∧
      (b / δ) * (μStar - μ) / (ν + δ) > 1 ∧ dfeState s₂ s₂Star ∈ ODE.nonnegOrthant (Fin 6) ∧
      printedReprodRatio β γ δ μStar α η μ ν s₂ s₂Star = 319 / 320 ∧
      reprodRatio β γ δ μStar α η μ ν s₂ s₂Star = 737 / 720 ∧
      printedReprodRatio β γ δ μStar α η μ ν s₂ s₂Star < 1 ∧
      1 < reprodRatio β γ δ μStar α η μ ν s₂ s₂Star ∧
      J.det = -17 / 40 ∧ J.det < 0 ∧ ¬ J.IsHurwitzStable ∧
      ∃ r : ℝ, 0 < r ∧ aeval (r : ℂ) J.charpoly = 0 := by
  intro b δ β γ μStar α η μ ν s₂ s₂Star J
  have hs₂ : s₂ = 1 / 2 := by dsimp [s₂]; rw [dfe2Compliant_def]; norm_num
  have hs₂s : s₂Star = 7 / 2 := by dsimp [s₂Star]; rw [dfe2Noncompliant_def]; norm_num
  have hdet : J.det = -17 / 40 := by
    dsimp [J]; rw [hs₂, hs₂s, Matrix.det_fin_two]
    simp only [Matrix.sub_apply, nextGenF_apply_00, nextGenF_apply_01, nextGenF_apply_10,
      nextGenF_apply_11, nextGenV_apply_00, nextGenV_apply_01, nextGenV_apply_10,
      nextGenV_apply_11]; norm_num
  have heig : ∃ r : ℝ, 0 < r ∧ aeval (r : ℂ) J.charpoly = 0 := by
    obtain ⟨r, hr, hroot⟩ := ODE.exists_pos_of_isPlanarCharRoot_of_det_neg (a := J 0 0)
      (b := J 0 1) (c := J 1 0) (d := J 1 1) (by rw [← Matrix.det_fin_two, hdet]; norm_num)
    refine ⟨r, hr, ?_⟩; rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    change (J.charpoly.map Complex.ofRealHom).eval (r : ℂ) = 0
    rw [← Matrix.charpoly_map J Complex.ofRealHom]
    exact (ODE.isPlanarCharRoot_iff_charpoly J (r : ℂ)).mpr hroot
  simp only [dfeState_mem_nonnegOrthant_iff, printedReprodRatio_def, reprodRatio_def, hs₂, hs₂s]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, hdet, by linarith,
    fun h ↦ by linarith [((Matrix.isHurwitzStable_fin_two_iff J).mp h).2], heig⟩

/-- Threshold reversal Case B for Theorem 2.3(ii) at `(s_2, s_2^*)`:
`reprodRatio < 1 < printedReprodRatio` while `nextGenF - nextGenV` is Hurwitz stable. -/
theorem reprodRatio_lt_one_while_printedReprodRatio_gt_one_dfe2 :
    let b : ℝ := 4; let δ : ℝ := 1; let β : ℝ := 29 / 50; let γ : ℝ := 1; let μStar : ℝ := 3
    let α : ℝ := 1 / 2; let η : ℝ := 0; let μ : ℝ := 2; let ν : ℝ := 0
    let s₂ := dfe2Compliant δ μStar μ ν; let s₂Star := dfe2Noncompliant b δ μStar μ ν
    let J := nextGenF β α s₂ s₂Star - nextGenV γ δ μStar η μ ν s₂Star
    0 < b ∧ 0 < δ ∧ 0 < β ∧ 0 < γ ∧ α ∈ Icc 0 1 ∧ 0 ≤ η ∧ 0 ≤ μ ∧ μ < μStar ∧ 0 ≤ ν ∧
      (b / δ) * (μStar - μ) / (ν + δ) > 1 ∧ dfeState s₂ s₂Star ∈ ODE.nonnegOrthant (Fin 6) ∧
      reprodRatio β γ δ μStar α η μ ν s₂ s₂Star = 493 / 500 ∧
      printedReprodRatio β γ δ μStar α η μ ν s₂ s₂Star = 2059 / 2000 ∧
      reprodRatio β γ δ μStar α η μ ν s₂ s₂Star < 1 ∧
      1 < printedReprodRatio β γ δ μStar α η μ ν s₂ s₂Star ∧
      J.trace < 0 ∧ 0 < J.det ∧ J.IsHurwitzStable := by
  intro b δ β γ μStar α η μ ν s₂ s₂Star J
  have hs₂ : s₂ = 1 := by dsimp [s₂]; rw [dfe2Compliant_def]; norm_num
  have hs₂s : s₂Star = 3 := by dsimp [s₂Star]; rw [dfe2Noncompliant_def]; norm_num
  have htr : J.trace < 0 := by
    dsimp [J]; rw [hs₂, hs₂s, Matrix.trace_fin_two]
    simp only [Matrix.sub_apply, nextGenF_apply_00, nextGenF_apply_11, nextGenV_apply_00,
      nextGenV_apply_11]; norm_num
  have hdet : 0 < J.det := by
    dsimp [J]; rw [hs₂, hs₂s, Matrix.det_fin_two]
    simp only [Matrix.sub_apply, nextGenF_apply_00, nextGenF_apply_01, nextGenF_apply_10,
      nextGenF_apply_11, nextGenV_apply_00, nextGenV_apply_01, nextGenV_apply_10,
      nextGenV_apply_11]; norm_num
  simp only [dfeState_mem_nonnegOrthant_iff, printedReprodRatio_def, reprodRatio_def, hs₂, hs₂s]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, htr, hdet, (Matrix.isHurwitzStable_fin_two_iff J).mpr ⟨htr, hdet⟩⟩

/-! ### 2. Discrepancy for Signless `\eqref{eq:weakForm}` (`SatisfiesPrintedWeakEq`) -/

/-- Literal printed signless weak formulation `\eqref{eq:weakForm}`. -/
def SatisfiesPrintedWeakEq (b δ β γ ξ μStar T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 4)) (x : ℝ → EuclideanSpace ℝ (Fin 6)) : Prop :=
  ∀ ϕ : ℝ → EuclideanSpace ℝ (Fin 6), ContDiff ℝ 1 ϕ → tsupport ϕ ⊆ Ioo 0 T →
    (∫ t in 0..T, inner ℝ (x t) (deriv ϕ t)) =
      ∫ t in 0..T, inner ℝ (behavioralSIRDrift b δ β γ ξ μStar (x t) (u t)) (ϕ t)

theorem satisfiesPrintedWeakEq_def (b δ β γ ξ μStar T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 4)) (x : ℝ → EuclideanSpace ℝ (Fin 6)) :
    SatisfiesPrintedWeakEq b δ β γ ξ μStar T u x =
      (∀ ϕ : ℝ → EuclideanSpace ℝ (Fin 6), ContDiff ℝ 1 ϕ → tsupport ϕ ⊆ Ioo 0 T →
        (∫ t in 0..T, inner ℝ (x t) (deriv ϕ t)) =
          ∫ t in 0..T, inner ℝ (behavioralSIRDrift b δ β γ ξ μStar (x t) (u t)) (ϕ t)) := by rfl

/-- Counterexample refuting `SatisfiesPrintedWeakEq` on a nonnegative Carathéodory trajectory. -/
theorem not_satisfiesPrintedWeakEq_counterexample :
    let b : ℝ := 1; let δ : ℝ := 1; let β : ℝ := 1; let γ : ℝ := 1; let ξ : ℝ := 0
    let μStar : ℝ := 1; let T : ℝ := 1; let x₀ : EuclideanSpace ℝ (Fin 6) := 0
    let u : ℝ → EuclideanSpace ℝ (Fin 4) := 0; let x := controlToState b δ β γ ξ μStar T x₀ u
    x₀ ∈ ODE.nonnegOrthant (Fin 6) ∧ u ∈ admissibleControls (1 / 2) 1 (1 / 2) 1 0 T ∧
      IsBehavioralCaratheodorySol b δ β γ ξ μStar T x₀ u x ∧
      SatisfiesBehavioralWeakEq b δ β γ ξ μStar T u x ∧
      ¬ SatisfiesPrintedWeakEq b δ β γ ξ μStar T u x ∧
      ∃ ϕ : ℝ → EuclideanSpace ℝ (Fin 6), ContDiff ℝ 1 ϕ ∧ tsupport ϕ ⊆ Ioo 0 T ∧
        (∫ t in 0..T, inner ℝ (x t) (deriv ϕ t)) ≠
          ∫ t in 0..T, inner ℝ (behavioralSIRDrift b δ β γ ξ μStar (x t) (u t)) (ϕ t) := by
  intro b δ β γ ξ μStar T x₀ u x
  have hu_mem : u ∈ admissibleControls (1 / 2) 1 (1 / 2) 1 0 T :=
    zero_mem_admissibleControls T (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
  have hu_meas := (mem_admissibleControls_iff.mp hu_mem).2.1
  have hcara := isBehavioralCaratheodorySol_controlToState (b := b) (δ := δ) (β := β) (γ := γ)
    (ξ := ξ) (μStar := μStar) (x₀ := x₀) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨le_rfl, zero_le_one⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (ODE.zero_mem_nonnegOrthant _) hu_meas
  have hweak := (isBehavioralWeakSol_iff.mp
    ((isBehavioralWeakSol_iff_isBehavioralCaratheodorySol hu_meas).mpr hcara.1)).2.2.2
  let βb : ContDiffBump (1 / 8 : ℝ) := ⟨1 / 32, 1 / 16, by norm_num, by norm_num⟩
  let ϕ : ℝ → EuclideanSpace ℝ (Fin 6) := fun t ↦ (βb t) • EuclideanSpace.single (0 : Fin 6) 1
  have hϕ_cd : ContDiff ℝ 1 ϕ := (βb.contDiff (n := 1)).smul contDiff_const
  have hβb_supp : tsupport βb ⊆ Icc (1 / 16 : ℝ) (3 / 16) := by
    rw [βb.tsupport_eq, show βb.rOut = 1 / 16 from rfl, Real.closedBall_eq_Icc]
    exact fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hϕ_supp : tsupport ϕ ⊆ Ioo 0 T := (tsupport_smul_subset_left (βb : ℝ → ℝ) _).trans
    (hβb_supp.trans fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hlow : ∀ t ∈ Icc 0 T, (1 / 4 : ℝ) * βb t ≤
      inner ℝ (behavioralSIRDrift b δ β γ ξ μStar (x t) (u t)) (ϕ t) := fun t _ ↦ by
    rw [show inner ℝ (behavioralSIRDrift b δ β γ ξ μStar (x t) (u t)) (ϕ t) =
        behavioralSIRDrift b δ β γ ξ μStar (x t) (u t) 0 * βb t by
      simp [ϕ, inner_smul_right, EuclideanSpace.single, PiLp.inner_apply]; ring]
    by_cases hts : t ∈ tsupport βb
    · have hts' := hβb_supp hts
      have ht01 : t ∈ Icc 0 T := ⟨by linarith [hts'.1], by linarith [hts'.2]⟩
      have htot : totalPop (x t) ≤ 1 / 4 := by
        have h0 : totalPop x₀ = 0 := by simp [totalPop_eq_sum_coords, x₀]
        have hpop : totalPop (x t) = 1 + (0 - 1) * rexp (-t) := by
          simpa [x, b, δ, x₀, h0] using hcara.2.2.1 t ht01
        linarith [Real.add_one_le_exp (-t), hts'.2]
      have hle (j : Fin 6) : x t j ≤ 1 / 4 := (coord_le_totalPop (hcara.2.1 t ht01) j).trans htot
      have hnn (j : Fin 6) : 0 ≤ x t j := hcara.2.1 t ht01 j
      refine mul_le_mul_of_nonneg_right ?_ βb.nonneg
      rw [behavioralSIRDrift_apply_0]
      simp only [b, δ, β, ξ, μStar, u, Pi.zero_apply, PiLp.zero_apply, noncompliantPop_def]
      nlinarith [hle 0, hle 1, hle 3, hle 4, hle 5, hnn 0, hnn 1, hnn 3, hnn 4, hnn 5]
    · simp [image_eq_zero_of_notMem_tsupport hts]
  have hR_pos : 0 <
      ∫ t in 0..T, inner ℝ (behavioralSIRDrift b δ β γ ξ μStar (x t) (u t)) (ϕ t) :=
    (intervalIntegral.integral_pos (by norm_num) (continuous_const.mul βb.continuous).continuousOn
      (fun _ _ ↦ mul_nonneg (by norm_num) βb.nonneg) ⟨1 / 8, by norm_num, by
        rw [Pi.mul_apply, βb.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))]
        norm_num⟩).trans_le (intervalIntegral.integral_mono_on (by norm_num)
        ((continuous_const.mul βb.continuous).intervalIntegrable 0 T)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr
          (((continuous_behavioralSIRDrift b δ β γ ξ μStar).comp_continuousOn
            (hcara.1.continuousOn.prodMk continuousOn_const)).inner
            hϕ_cd.continuous.continuousOn).integrableOn_Icc) hlow)
  have hneq : (∫ t in 0..T, inner ℝ (x t) (deriv ϕ t)) ≠
      ∫ t in 0..T, inner ℝ (behavioralSIRDrift b δ β γ ξ μStar (x t) (u t)) (ϕ t) := by
    have hp := (satisfiesBehavioralWeakEq_def .. ▸ hweak) ϕ hϕ_cd hϕ_supp; intro heq; linarith
  exact ⟨ODE.zero_mem_nonnegOrthant _, hu_mem, hcara.1, hweak,
    fun hpr ↦ hneq ((satisfiesPrintedWeakEq_def .. ▸ hpr) ϕ hϕ_cd hϕ_supp),
    ϕ, hϕ_cd, hϕ_supp, hneq⟩

/-! ### 3. Unrepaired Theorem 4.3(a) with `M = 0` (`\label{thm:themremSQH2}`) -/

/-- When `M = 0` on `[0, T]` (`0 < T`), every control in `admissibleControls ... 0 T` is
Lebesgue-a.e. equal to a constant vector in `admissibleControlBox`. -/
theorem exists_ae_eq_const_of_mem_admissibleControls_zero
    {αMax ηMax μMax νMax T : ℝ} (hT : 0 < T) {u : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hu : u ∈ admissibleControls αMax ηMax μMax νMax 0 T) :
    ∃ c ∈ admissibleControlBox αMax ηMax μMax νMax,
      u =ᵐ[volume.restrict (Icc 0 T)] fun _ ↦ c := by
  have hmem := mem_admissibleControls_iff.mp hu
  let Ω : TopologicalSpace.Opens ℝ := ⟨Ioo 0 T, isOpen_Ioo⟩
  have hcoord (i : Fin 4) : ∃ c : ℝ,
      (fun t ↦ u t i) =ᵐ[volume.restrict (Ioo 0 T)] fun _ ↦ c := by
    refine LocallyIntegrableOn.exists_ae_eq_const_Ioo_of_integral_deriv_smul_eq_zero
      ((hmem.2.1.integrableOn_coord i).mono_set Ioo_subset_Icc_self).locallyIntegrableOn
      fun ψ hψ hψ_supp ↦ ?_
    let φ : TestFunction Ω ℝ ⊤ := ⟨ψ, hψ, HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := 0) (b := T))
      (fun _ ht ↦ Ioo_subset_Icc_self (hψ_supp (subset_tsupport _ ht))), hψ_supp⟩
    obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hψ.continuous.norm.continuousOn
    have hφ_bdd (x : ℝ) : ‖(φ : ℝ → ℝ) x‖ ≤ max 0 C := by
      by_cases hx : x ∈ tsupport ψ
      · exact (hC ⟨x, Ioo_subset_Icc_self (hψ_supp hx), rfl⟩).trans (le_max_right 0 C)
      · change ‖ψ x‖ ≤ max 0 C; simp [image_eq_zero_of_notMem_tsupport hx]
    have hle0 : TauCeti.totalVariationOn volume Ω (fun t ↦ u t i) ≤ 0 := by simpa using hmem.2.2 i
    have hzero : ENNReal.ofReal |∫ t, TestFunction.divergenceCLM φ t * u t i| = 0 := le_antisymm
      ((TauCeti.ofReal_abs_integral_le_ofReal_mul_totalVariationOn φ hφ_bdd).trans
        (by simp [le_antisymm hle0 bot_le])) bot_le
    rw [ENNReal.ofReal_eq_zero, abs_nonpos_iff] at hzero
    simp_rw [TestFunction.divergenceCLM_apply_eq_deriv φ] at hzero
    simpa [φ, smul_eq_mul] using hzero
  choose c hc_ae using hcoord; let cVec : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 c
  have hu_ae : u =ᵐ[volume.restrict (Icc 0 T)] fun _ ↦ cVec := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [hc_ae 0, hc_ae 1, hc_ae 2, hc_ae 3] with t h0 h1 h2 h3
    ext i; fin_cases i <;> assumption
  have hne : (ae (volume.restrict (Icc 0 T))).NeBot := ae_neBot.mpr fun hz ↦ by
    have hvol : volume (Icc 0 T) = 0 := by
      simpa [Measure.restrict_apply_univ] using congrArg (fun m ↦ m univ) hz
    rw [Real.volume_Icc] at hvol; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne' hvol
  obtain ⟨_, hmem_box, heq⟩ := @Filter.Eventually.exists _ _ _ hne (hmem.2.1.ae_mem.and hu_ae)
  dsimp only at heq; exact ⟨cVec, by rwa [← heq], hu_ae⟩

end Papers.arxiv_2509_09075
