module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Couronné, Sandro Gallo, Leonardo T.
   Rolla, "The critical curve of long-range percolation on oriented trees", arXiv:2510.03922,
   https://arxiv.org/abs/2510.03922v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03922.CurveMonotonicity
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order.MonotoneContinuity


/-!
# Strict Monotonicity, Boundary Values, and Continuity of the Two-Edge Critical Curve

This module formalizes Theorem `thm:curvemonot` and the continuity and boundary properties of
the two-edge critical curves $p_c(q)$ and $q_c(p)$ in Couronné, Gallo, and Rolla
(`arXiv:2510.03922`, Sections 1 and 2.3):

1. **Nonemptiness, antitonicity, and boundary values**:
   `pc_antitone`, `qc_antitone`, `pc_zero_eq` ($p_c(0) = d^{-l}$), `qc_zero_eq`
   ($q_c(0) = d^{-k}$), `pc_inv_d_pow_eq_zero` ($p_c(d^{-k}) = 0$), and
   `qc_inv_d_pow_eq_zero` ($q_c(d^{-l}) = 0$).
2. **Critical spectral radius identity**:
   `rhoQ_twoEdge_pc_eq` and `rhoQ_twoEdge_qc_eq` ($\rho_Q = 1/d$ along the positive critical
   curve).
3. **Strict monotonicity (`thm:curvemonot`) and continuity**:
   `pc_strictAnti` and `qc_strictAnti` via characteristic polynomial analyticity, together
   with `continuousOn_qc` on $[0, d^{-l}]$ and `continuousOn_pc` on $[0, d^{-k}]$.

## Main declarations

- `Papers.arxiv_2510_03922.pc_antitone`, `Papers.arxiv_2510_03922.qc_antitone`:
  weak antitonicity of $p_c$ and $q_c$.
- `Papers.arxiv_2510_03922.pc_zero_eq`, `Papers.arxiv_2510_03922.qc_zero_eq`,
  `Papers.arxiv_2510_03922.pc_inv_d_pow_eq_zero`,
  `Papers.arxiv_2510_03922.qc_inv_d_pow_eq_zero`: axis boundary values of the critical curve.
- `Papers.arxiv_2510_03922.rhoQ_twoEdge_pc_eq`,
  `Papers.arxiv_2510_03922.rhoQ_twoEdge_qc_eq`: spectral radius $\rho_Q = 1/d$ on the open
  critical curve.
- `Papers.arxiv_2510_03922.pc_strictAnti`,
  `Papers.arxiv_2510_03922.qc_strictAnti`: Theorem `thm:curvemonot`.
- `Papers.arxiv_2510_03922.continuousOn_qc`,
  `Papers.arxiv_2510_03922.continuousOn_pc`: continuity of the critical curves (Section 1,
  line 239).

## Source correspondence

- `multirange251208.tex`, Section 1 (lines 239–247, Theorem
  `thm:curvemonot` and continuity) and Section 2.3 (lines 679–697, proof of Theorem
  `thm:curvemonot`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Polynomial ProbabilityTheory Set Topology
open scoped ENNReal unitInterval Finset

namespace Papers.arxiv_2510_03922

/-! ### 1. Nonemptiness, antitonicity, and boundary values -/

section StrictMonotonicity

private lemma twoEdgeLengths_props {l k : ℕ} (hl : 0 < l) (hlk : l < k) :
    StrictMono (twoEdgeLengths l k) ∧
      (∀ j : Fin 2, 0 < twoEdgeLengths l k j) ∧
      (∀ j : Fin 2, twoEdgeLengths l k j ≤ k) := by
  have hlen : twoEdgeLengths l k = ![l, k] := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    rw [hlen]
    fin_cases a <;> fin_cases b <;> simp_all
  · intro j
    rw [hlen]
    fin_cases j <;> simp [hl, lt_trans hl hlk]
  · intro j
    rw [hlen]
    fin_cases j <;> simp [hlk.le]

private lemma twoEdgeLengths_zero (l k : ℕ) : twoEdgeLengths l k 0 = l := rfl

private lemma twoEdgeLengths_one (l k : ℕ) : twoEdgeLengths l k 1 = k := rfl

private lemma twoEdgeProb_zero (p q : unitInterval) : twoEdgeProb p q 0 = p := rfl

private lemma twoEdgeProb_one (p q : unitInterval) : twoEdgeProb p q 1 = q := rfl

/-- Supercritical set $\{p \in (0, 1) : \theta(p, q) > 0\}$ defining $p_c(q)$. -/
def pcSupercritSet (d l k : ℕ) (q : unitInterval) : Set ℝ :=
  { p : ℝ | 0 < p ∧ p < 1 ∧ 0 < thetaTwo d l k (Set.projIcc 0 1 zero_le_one p) q }

/-- Supercritical set $\{q \in (0, 1) : \theta(p, q) > 0\}$ defining $q_c(p)$. -/
def qcSupercritSet (d l k : ℕ) (p : unitInterval) : Set ℝ :=
  { q : ℝ | 0 < q ∧ q < 1 ∧ 0 < thetaTwo d l k p (Set.projIcc 0 1 zero_le_one q) }

private lemma pcSupercritSet_bddBelow (d l k : ℕ) (q : unitInterval) :
    BddBelow (pcSupercritSet d l k q) :=
  ⟨0, fun _ hr ↦ hr.1.le⟩

private lemma qcSupercritSet_bddBelow (d l k : ℕ) (p : unitInterval) :
    BddBelow (qcSupercritSet d l k p) :=
  ⟨0, fun _ hr ↦ hr.1.le⟩

theorem pc_supercritSet_nonempty (d : ℕ) (hd : 2 ≤ d) {l k : ℕ} (hl : 0 < l) (hlk : l < k)
    (q : unitInterval) :
    (pcSupercritSet d l k q).Nonempty := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hdl_gt1 : (1 : ℝ) < (d : ℝ) ^ l := one_lt_pow₀ hd_gt1 hl.ne'
  have hinv_dl_lt1 : 1 / (d : ℝ) ^ l < 1 := (div_lt_one (pow_pos hd_pos l)).mpr hdl_gt1
  have hinv_dl_pos : 0 < 1 / (d : ℝ) ^ l := div_pos zero_lt_one (pow_pos hd_pos l)
  let x : ℝ := (1 / (d : ℝ) ^ l + 1) / 2
  have hx0 : 0 < x := by dsimp [x]; linarith
  have hx1 : x < 1 := by dsimp [x]; linarith
  have hx_gt : 1 / (d : ℝ) ^ l < x := by dsimp [x]; linarith
  obtain ⟨hk_mono, hk_pos, hk_le⟩ := twoEdgeLengths_props hl hlk
  have hprob_gt : ((d : ℝ)⁻¹) ^ (twoEdgeLengths l k 0) <
      (twoEdgeProb (Set.projIcc 0 1 zero_le_one x) q 0 : ℝ) := by
    rw [twoEdgeLengths_zero, twoEdgeProb_zero,
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hx0.le, hx1.le⟩), ← one_div,
      one_div_pow]
    exact hx_gt
  exact ⟨x, hx0, hx1, theta_pos_of_gt_inv_d_pow d hd (twoEdgeLengths l k) hk_mono hk_pos hk_le
    (twoEdgeProb (Set.projIcc 0 1 zero_le_one x) q) 0 hprob_gt⟩

theorem qc_supercritSet_nonempty (d : ℕ) (hd : 2 ≤ d) {l k : ℕ} (hl : 0 < l) (hlk : l < k)
    (p : unitInterval) :
    (qcSupercritSet d l k p).Nonempty := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hk_pos_nat : 0 < k := lt_trans hl hlk
  have hdk_gt1 : (1 : ℝ) < (d : ℝ) ^ k := one_lt_pow₀ hd_gt1 hk_pos_nat.ne'
  have hinv_dk_lt1 : 1 / (d : ℝ) ^ k < 1 := (div_lt_one (pow_pos hd_pos k)).mpr hdk_gt1
  have hinv_dk_pos : 0 < 1 / (d : ℝ) ^ k := div_pos zero_lt_one (pow_pos hd_pos k)
  let x : ℝ := (1 / (d : ℝ) ^ k + 1) / 2
  have hx0 : 0 < x := by dsimp [x]; linarith
  have hx1 : x < 1 := by dsimp [x]; linarith
  have hx_gt : 1 / (d : ℝ) ^ k < x := by dsimp [x]; linarith
  obtain ⟨hk_mono, hk_pos, hk_le⟩ := twoEdgeLengths_props hl hlk
  have hprob_gt : ((d : ℝ)⁻¹) ^ (twoEdgeLengths l k 1) <
      (twoEdgeProb p (Set.projIcc 0 1 zero_le_one x) 1 : ℝ) := by
    rw [twoEdgeLengths_one, twoEdgeProb_one,
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hx0.le, hx1.le⟩), ← one_div,
      one_div_pow]
    exact hx_gt
  exact ⟨x, hx0, hx1, theta_pos_of_gt_inv_d_pow d hd (twoEdgeLengths l k) hk_mono hk_pos hk_le
    (twoEdgeProb p (Set.projIcc 0 1 zero_le_one x)) 1 hprob_gt⟩

theorem pc_antitone (d : ℕ) (hd : 2 ≤ d) {l k : ℕ} (hl : 0 < l) (hlk : l < k) :
    Antitone (pc d l k) := by
  intro q₁ q₂ hq
  rw [pc_def, pc_def]
  refine csInf_le_csInf (pcSupercritSet_bddBelow d l k q₂)
    (pc_supercritSet_nonempty d hd hl hlk q₁) ?_
  rintro x ⟨hx0, hx1, htx⟩
  exact ⟨hx0, hx1, lt_of_lt_of_le htx (thetaTwo_mono d l k le_rfl hq)⟩

theorem qc_antitone (d : ℕ) (hd : 2 ≤ d) {l k : ℕ} (hl : 0 < l) (hlk : l < k) :
    Antitone (qc d l k) := by
  intro p₁ p₂ hp
  rw [qc_def, qc_def]
  refine csInf_le_csInf (qcSupercritSet_bddBelow d l k p₂)
    (qc_supercritSet_nonempty d hd hl hlk p₁) ?_
  rintro x ⟨hx0, hx1, htx⟩
  exact ⟨hx0, hx1, lt_of_lt_of_le htx (thetaTwo_mono d l k hp le_rfl)⟩

theorem pc_zero_eq (d : ℕ) (hd : 2 ≤ d) {l k : ℕ} (hl : 0 < l) (hlk : l < k) :
    pc d l k 0 = 1 / (d : ℝ) ^ l := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hk_pos_nat : 0 < k := lt_trans hl hlk
  have hdl_gt1 : (1 : ℝ) < (d : ℝ) ^ l := one_lt_pow₀ hd_gt1 hl.ne'
  have hinv_dl_lt1 : 1 / (d : ℝ) ^ l < 1 := (div_lt_one (pow_pos hd_pos l)).mpr hdl_gt1
  have hinv_dl_pos : 0 < 1 / (d : ℝ) ^ l := div_pos zero_lt_one (pow_pos hd_pos l)
  obtain ⟨hk_mono, hk_pos, hk_le⟩ := twoEdgeLengths_props hl hlk
  rw [pc_def]
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let x : ℝ := min (1 / (d : ℝ) ^ l + ε) ((1 / (d : ℝ) ^ l + 1) / 2)
    have hx_gt : 1 / (d : ℝ) ^ l < x := lt_min (by linarith) (by linarith)
    have hx0 : 0 < x := lt_trans hinv_dl_pos hx_gt
    have hx1 : x < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hprob_gt : ((d : ℝ)⁻¹) ^ (twoEdgeLengths l k 0) <
        (twoEdgeProb (Set.projIcc 0 1 zero_le_one x) 0 0 : ℝ) := by
      rw [twoEdgeLengths_zero, twoEdgeProb_zero,
        congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hx0.le, hx1.le⟩), ← one_div,
        one_div_pow]
      exact hx_gt
    have htx : 0 < thetaTwo d l k (Set.projIcc 0 1 zero_le_one x) 0 :=
      theta_pos_of_gt_inv_d_pow d hd (twoEdgeLengths l k) hk_mono hk_pos hk_le
        (twoEdgeProb (Set.projIcc 0 1 zero_le_one x) 0) 0 hprob_gt
    have hmem : x ∈ pcSupercritSet d l k 0 := ⟨hx0, hx1, htx⟩
    exact (csInf_le (pcSupercritSet_bddBelow d l k 0) hmem).trans (min_le_left _ _)
  · refine le_csInf (pc_supercritSet_nonempty d hd hl hlk 0) ?_
    rintro x ⟨hx0, hx1, htx⟩
    by_contra hlt
    push Not at hlt
    let px : unitInterval := Set.projIcc 0 1 zero_le_one x
    have hpx_val : (px : ℝ) = x :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hx0.le, hx1.le⟩)
    have hrho_eq : rhoQ (twoEdgeLengths l k) (twoEdgeProb px 0) (km := k) =
        x ^ ((l : ℝ)⁻¹) := by
      rw [rhoQ_twoEdge_q_zero d hd hl hlk px, hpx_val]
    have hrho_lt : rhoQ (twoEdgeLengths l k) (twoEdgeProb px 0) (km := k) < (d : ℝ)⁻¹ := by
      rw [hrho_eq]
      have h1 : x ^ ((l : ℝ)⁻¹) < (1 / (d : ℝ) ^ l) ^ ((l : ℝ)⁻¹) :=
        Real.rpow_lt_rpow hx0.le hlt (inv_pos.mpr (Nat.cast_pos.mpr hl))
      have h2 : (1 / (d : ℝ) ^ l) ^ ((l : ℝ)⁻¹) = (d : ℝ)⁻¹ := by
        rw [one_div, ← Real.rpow_natCast (d : ℝ) l, ← Real.rpow_neg hd_pos.le,
          ← Real.rpow_mul hd_pos.le]
        have hl_ne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
        rw [neg_mul, mul_inv_cancel₀ hl_ne, Real.rpow_neg_one]
      linarith
    have h0 := theta_eq_zero_of_rhoQ_lt_inv_d d hd (twoEdgeLengths l k) hk_mono hk_pos hk_le
      (twoEdgeProb px 0) hk_pos_nat hrho_lt
    change thetaTwo d l k px 0 = 0 at h0
    linarith

theorem qc_zero_eq (d : ℕ) (hd : 2 ≤ d) {l k : ℕ} (hl : 0 < l) (hlk : l < k) :
    qc d l k 0 = 1 / (d : ℝ) ^ k := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hk_pos_nat : 0 < k := lt_trans hl hlk
  have hdk_gt1 : (1 : ℝ) < (d : ℝ) ^ k := one_lt_pow₀ hd_gt1 hk_pos_nat.ne'
  have hinv_dk_lt1 : 1 / (d : ℝ) ^ k < 1 := (div_lt_one (pow_pos hd_pos k)).mpr hdk_gt1
  have hinv_dk_pos : 0 < 1 / (d : ℝ) ^ k := div_pos zero_lt_one (pow_pos hd_pos k)
  obtain ⟨hk_mono, hk_pos, hk_le⟩ := twoEdgeLengths_props hl hlk
  rw [qc_def]
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let x : ℝ := min (1 / (d : ℝ) ^ k + ε) ((1 / (d : ℝ) ^ k + 1) / 2)
    have hx_gt : 1 / (d : ℝ) ^ k < x := lt_min (by linarith) (by linarith)
    have hx0 : 0 < x := lt_trans hinv_dk_pos hx_gt
    have hx1 : x < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hprob_gt : ((d : ℝ)⁻¹) ^ (twoEdgeLengths l k 1) <
        (twoEdgeProb 0 (Set.projIcc 0 1 zero_le_one x) 1 : ℝ) := by
      rw [twoEdgeLengths_one, twoEdgeProb_one,
        congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hx0.le, hx1.le⟩), ← one_div,
        one_div_pow]
      exact hx_gt
    have htx : 0 < thetaTwo d l k 0 (Set.projIcc 0 1 zero_le_one x) :=
      theta_pos_of_gt_inv_d_pow d hd (twoEdgeLengths l k) hk_mono hk_pos hk_le
        (twoEdgeProb 0 (Set.projIcc 0 1 zero_le_one x)) 1 hprob_gt
    have hmem : x ∈ qcSupercritSet d l k 0 := ⟨hx0, hx1, htx⟩
    exact (csInf_le (qcSupercritSet_bddBelow d l k 0) hmem).trans (min_le_left _ _)
  · refine le_csInf (qc_supercritSet_nonempty d hd hl hlk 0) ?_
    rintro x ⟨hx0, hx1, htx⟩
    by_contra hlt
    push Not at hlt
    let qx : unitInterval := Set.projIcc 0 1 zero_le_one x
    have hqx_val : (qx : ℝ) = x :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hx0.le, hx1.le⟩)
    have hrho_eq : rhoQ (twoEdgeLengths l k) (twoEdgeProb 0 qx) (km := k) =
        x ^ ((k : ℝ)⁻¹) := by
      rw [rhoQ_twoEdge_p_zero d hd hl hlk qx, hqx_val]
    have hrho_lt : rhoQ (twoEdgeLengths l k) (twoEdgeProb 0 qx) (km := k) < (d : ℝ)⁻¹ := by
      rw [hrho_eq]
      have h1 : x ^ ((k : ℝ)⁻¹) < (1 / (d : ℝ) ^ k) ^ ((k : ℝ)⁻¹) :=
        Real.rpow_lt_rpow hx0.le hlt (inv_pos.mpr (Nat.cast_pos.mpr hk_pos_nat))
      have h2 : (1 / (d : ℝ) ^ k) ^ ((k : ℝ)⁻¹) = (d : ℝ)⁻¹ := by
        rw [one_div, ← Real.rpow_natCast (d : ℝ) k, ← Real.rpow_neg hd_pos.le,
          ← Real.rpow_mul hd_pos.le]
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos_nat.ne'
        rw [neg_mul, mul_inv_cancel₀ hk_ne, Real.rpow_neg_one]
      linarith
    have h0 := theta_eq_zero_of_rhoQ_lt_inv_d d hd (twoEdgeLengths l k) hk_mono hk_pos hk_le
      (twoEdgeProb 0 qx) hk_pos_nat hrho_lt
    change thetaTwo d l k 0 qx = 0 at h0
    linarith

/-- Boundary value $q_c(1/d^l) = 0$ for all $1 \le l < k$. -/
theorem qc_inv_d_pow_eq_zero (d : ℕ) (hd : 2 ≤ d) {l k : ℕ} (hl : 0 < l) (hlk : l < k)
    (pinv : unitInterval) (hpinv : (pinv : ℝ) = 1 / (d : ℝ) ^ l) :
    qc d l k pinv = 0 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hdl_ne : (d : ℝ) ^ l ≠ 0 := (pow_pos hd_pos l).ne'
  have hub := thm_bounds_upper d hd hl hlk pinv hpinv.le
  rw [hpinv, div_mul_cancel₀ 1 hdl_ne, sub_self, zero_div] at hub
  exact le_antisymm hub (qc_nonneg d l k pinv)

/-- Boundary value $p_c(1/d^k) = 0$ for all $1 \le l < k$. -/
theorem pc_inv_d_pow_eq_zero (d : ℕ) (hd : 2 ≤ d) {l k : ℕ} (hl : 0 < l) (hlk : l < k)
    (qinv : unitInterval) (hqinv : (qinv : ℝ) = 1 / (d : ℝ) ^ k) :
    pc d l k qinv = 0 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hk_pos_nat : 0 < k := lt_trans hl hlk
  have hdl_gt1 : (1 : ℝ) < (d : ℝ) ^ l := one_lt_pow₀ hd_gt1 hl.ne'
  have hinv_dl_lt1 : 1 / (d : ℝ) ^ l < 1 := (div_lt_one (pow_pos hd_pos l)).mpr hdl_gt1
  have hinv_dl_pos : 0 < 1 / (d : ℝ) ^ l := div_pos zero_lt_one (pow_pos hd_pos l)
  obtain ⟨hk_mono, hk_pos, hk_le⟩ := twoEdgeLengths_props hl hlk
  refine le_antisymm ?_ (pc_nonneg d l k qinv)
  rw [pc_def]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let x : ℝ := min ε ((1 / (d : ℝ) ^ l + 1) / 2)
  have hx0 : 0 < x := lt_min hε (by linarith)
  have hx1 : x < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let px : unitInterval := Set.projIcc 0 1 zero_le_one x
  have hpx_val : (px : ℝ) = x :=
    congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hx0.le, hx1.le⟩)
  have hsuper : 1 < (px : ℝ) * (1 - (qinv : ℝ)) * (d : ℝ) ^ l + (qinv : ℝ) * (d : ℝ) ^ k := by
    have hdk_ne : (d : ℝ) ^ k ≠ 0 := (pow_pos hd_pos k).ne'
    have hdl_pos : (0 : ℝ) < (d : ℝ) ^ l := pow_pos hd_pos l
    have hq_lt1 : (qinv : ℝ) < 1 := by
      rw [hqinv, div_lt_one (pow_pos hd_pos k)]
      exact one_lt_pow₀ hd_gt1 hk_pos_nat.ne'
    have hterm_pos : 0 < (px : ℝ) * (1 - (qinv : ℝ)) * (d : ℝ) ^ l :=
      mul_pos (mul_pos (by linarith) (by linarith)) hdl_pos
    rw [hqinv] at hterm_pos
    rw [hqinv, div_mul_cancel₀ 1 hdk_ne]
    linarith [hterm_pos]
  have htx : 0 < thetaTwo d l k px qinv :=
    thetaTwo_pos_of_thm_bounds_gt d hd hl hlk px qinv (by rw [hqinv]; positivity) hsuper
  have hmem : x ∈ pcSupercritSet d l k qinv := ⟨hx0, hx1, htx⟩
  exact (csInf_le (pcSupercritSet_bddBelow d l k qinv) hmem).trans
    ((min_le_left _ _).trans (by linarith))

theorem rhoQ_twoEdge_pc_eq (d : ℕ) (hd : 2 ≤ d) {l k : ℕ} (hl : 0 < l) (hlk : l < k)
    (q : unitInterval) (hq : 0 < (q : ℝ)) (hpc_pos : 0 < pc d l k q) :
    let pc_u : unitInterval := ⟨pc d l k q, (pc_nonneg d l k q), (pc_le_one d l k q)⟩
    rhoQ (twoEdgeLengths l k) (twoEdgeProb pc_u q) (km := k) = (d : ℝ)⁻¹ := by
  intro pc_u
  have hk_pos_nat : 0 < k := lt_trans hl hlk
  obtain ⟨hk_mono, hk_pos, hk_le⟩ := twoEdgeLengths_props hl hlk
  have hpc_lt1 : pc d l k q < 1 := by
    have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
    have hdl_gt1 : (1 : ℝ) < (d : ℝ) ^ l := one_lt_pow₀ hd_gt1 hl.ne'
    have hinv_lt1 : 1 / (d : ℝ) ^ l < 1 :=
      (div_lt_one (pow_pos (Nat.cast_pos.mpr (by omega)) l)).mpr hdl_gt1
    exact (pc_lt_inv_d_pow d hd hl hlk q hq).trans hinv_lt1
  refine le_antisymm ?_ ?_
  · by_contra hgt
    push Not at hgt
    have hcont : Continuous (fun p : unitInterval ↦
        rhoQ (twoEdgeLengths l k) (twoEdgeProb p q) (km := k)) := by
      refine (continuous_rhoQ (twoEdgeLengths l k) hk_pos_nat).comp ?_
      refine continuous_pi fun j ↦ ?_
      fin_cases j
      · exact continuous_id
      · exact continuous_const
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp
      (isOpen_lt continuous_const hcont) pc_u hgt
    let p0_val : ℝ := max (pc d l k q / 2) (pc d l k q - ε / 2)
    have hp0_pos : 0 < p0_val := lt_max_of_lt_left (half_pos hpc_pos)
    have hp0_lt : p0_val < pc d l k q := max_lt (half_lt_self hpc_pos) (by linarith)
    have hp0_lt1 : p0_val < 1 := hp0_lt.trans hpc_lt1
    let p0 : unitInterval := ⟨p0_val, hp0_pos.le, hp0_lt1.le⟩
    have hdist : dist p0 pc_u < ε := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
      dsimp [p0, pc_u, p0_val]
      constructor
      · have : pc d l k q - ε / 2 ≤ max (pc d l k q / 2) (pc d l k q - ε / 2) := le_max_right _ _
        linarith
      · linarith
    have htheta := theta_pos_of_inv_d_lt_rhoQ d hd (twoEdgeLengths l k) hk_mono hk_pos hk_le
      (twoEdgeProb p0 q) hk_pos_nat (hball hdist)
    have hp0_val_eq : (p0 : ℝ) = p0_val := rfl
    have h0 := thetaTwo_eq_zero_of_lt_pc (hp0_val_eq ▸ hp0_pos) (hp0_val_eq ▸ hp0_lt1)
      (hp0_val_eq ▸ hp0_lt)
    change 0 < thetaTwo d l k p0 q at htheta
    linarith
  · by_contra hlt
    push Not at hlt
    have hcont : Continuous (fun p : unitInterval ↦
        rhoQ (twoEdgeLengths l k) (twoEdgeProb p q) (km := k)) := by
      refine (continuous_rhoQ (twoEdgeLengths l k) hk_pos_nat).comp ?_
      refine continuous_pi fun j ↦ ?_
      fin_cases j
      · exact continuous_id
      · exact continuous_const
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp
      (isOpen_lt hcont continuous_const) pc_u hlt
    let p1_val : ℝ := min ((pc d l k q + 1) / 2) (pc d l k q + ε / 2)
    have hp1_gt : pc d l k q < p1_val := lt_min (by linarith) (by linarith)
    have hp1_pos : 0 < p1_val := lt_trans hpc_pos hp1_gt
    have hp1_lt1 : p1_val < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    let p1 : unitInterval := ⟨p1_val, hp1_pos.le, hp1_lt1.le⟩
    have hdist : dist p1 pc_u < ε := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
      dsimp [p1, pc_u, p1_val]
      constructor
      · linarith
      · have : min ((pc d l k q + 1) / 2) (pc d l k q + ε / 2) ≤ pc d l k q + ε / 2 :=
          min_le_right _ _
        linarith
    have h0 := theta_eq_zero_of_rhoQ_lt_inv_d d hd (twoEdgeLengths l k) hk_mono hk_pos hk_le
      (twoEdgeProb p1 q) hk_pos_nat (hball hdist)
    have hp1_val_eq : (p1 : ℝ) = p1_val := rfl
    have hpos := thetaTwo_pos_of_gt_pc (pc_supercritSet_nonempty d hd hl hlk q)
      (hp1_val_eq ▸ hp1_gt)
    change thetaTwo d l k p1 q = 0 at h0
    linarith

theorem rhoQ_twoEdge_qc_eq (d : ℕ) (hd : 2 ≤ d) {l k : ℕ} (hl : 0 < l) (hlk : l < k)
    (p : unitInterval) (hp : 0 < (p : ℝ)) (hqc_pos : 0 < qc d l k p) :
    let qc_u : unitInterval := ⟨qc d l k p, (qc_nonneg d l k p), (qc_le_one d l k p)⟩
    rhoQ (twoEdgeLengths l k) (twoEdgeProb p qc_u) (km := k) = (d : ℝ)⁻¹ := by
  intro qc_u
  have hk_pos_nat : 0 < k := lt_trans hl hlk
  obtain ⟨hk_mono, hk_pos, hk_le⟩ := twoEdgeLengths_props hl hlk
  have hqc_lt1 : qc d l k p < 1 := by
    have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
    have hdk_gt1 : (1 : ℝ) < (d : ℝ) ^ k := one_lt_pow₀ hd_gt1 hk_pos_nat.ne'
    have hinv_lt1 : 1 / (d : ℝ) ^ k < 1 :=
      (div_lt_one (pow_pos (Nat.cast_pos.mpr (by omega)) k)).mpr hdk_gt1
    exact (qc_lt_inv_d_pow d hd hl hlk p hp).trans hinv_lt1
  refine le_antisymm ?_ ?_
  · by_contra hgt
    push Not at hgt
    have hcont : Continuous (fun q : unitInterval ↦
        rhoQ (twoEdgeLengths l k) (twoEdgeProb p q) (km := k)) := by
      refine (continuous_rhoQ (twoEdgeLengths l k) hk_pos_nat).comp ?_
      refine continuous_pi fun j ↦ ?_
      fin_cases j
      · exact continuous_const
      · exact continuous_id
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp
      (isOpen_lt continuous_const hcont) qc_u hgt
    let q0_val : ℝ := max (qc d l k p / 2) (qc d l k p - ε / 2)
    have hq0_pos : 0 < q0_val := lt_max_of_lt_left (half_pos hqc_pos)
    have hq0_lt : q0_val < qc d l k p := max_lt (half_lt_self hqc_pos) (by linarith)
    have hq0_lt1 : q0_val < 1 := hq0_lt.trans hqc_lt1
    let q0 : unitInterval := ⟨q0_val, hq0_pos.le, hq0_lt1.le⟩
    have hdist : dist q0 qc_u < ε := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
      dsimp [q0, qc_u, q0_val]
      constructor
      · have : qc d l k p - ε / 2 ≤ max (qc d l k p / 2) (qc d l k p - ε / 2) := le_max_right _ _
        linarith
      · linarith
    have htheta := theta_pos_of_inv_d_lt_rhoQ d hd (twoEdgeLengths l k) hk_mono hk_pos hk_le
      (twoEdgeProb p q0) hk_pos_nat (hball hdist)
    have hq0_val_eq : (q0 : ℝ) = q0_val := rfl
    have h0 := thetaTwo_eq_zero_of_lt_qc (hq0_val_eq ▸ hq0_pos) (hq0_val_eq ▸ hq0_lt1)
      (hq0_val_eq ▸ hq0_lt)
    change 0 < thetaTwo d l k p q0 at htheta
    linarith
  · by_contra hlt
    push Not at hlt
    have hcont : Continuous (fun q : unitInterval ↦
        rhoQ (twoEdgeLengths l k) (twoEdgeProb p q) (km := k)) := by
      refine (continuous_rhoQ (twoEdgeLengths l k) hk_pos_nat).comp ?_
      refine continuous_pi fun j ↦ ?_
      fin_cases j
      · exact continuous_const
      · exact continuous_id
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp
      (isOpen_lt hcont continuous_const) qc_u hlt
    let q1_val : ℝ := min ((qc d l k p + 1) / 2) (qc d l k p + ε / 2)
    have hq1_gt : qc d l k p < q1_val := lt_min (by linarith) (by linarith)
    have hq1_pos : 0 < q1_val := lt_trans hqc_pos hq1_gt
    have hq1_lt1 : q1_val < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    let q1 : unitInterval := ⟨q1_val, hq1_pos.le, hq1_lt1.le⟩
    have hdist : dist q1 qc_u < ε := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
      dsimp [q1, qc_u, q1_val]
      constructor
      · linarith
      · have : min ((qc d l k p + 1) / 2) (qc d l k p + ε / 2) ≤ qc d l k p + ε / 2 :=
          min_le_right _ _
        linarith
    have h0 := theta_eq_zero_of_rhoQ_lt_inv_d d hd (twoEdgeLengths l k) hk_mono hk_pos hk_le
      (twoEdgeProb p q1) hk_pos_nat (hball hdist)
    have hq1_val_eq : (q1 : ℝ) = q1_val := rfl
    have hpos := thetaTwo_pos_of_gt_qc (qc_supercritSet_nonempty d hd hl hlk p)
      (hq1_val_eq ▸ hq1_gt)
    change thetaTwo d l k p q1 = 0 at h0
    linarith

/-! ### 2. Strict monotonicity (`thm:curvemonot`) -/

private noncomputable def surviveProbQPoly (l k : ℕ) (p_val : ℝ) (x : State k) : ℝ[X] :=
  (if h : k - l < k then if x ⟨k - l, h⟩ then Polynomial.C (1 - p_val) else 1 else 1) *
    (if h : k - k < k then if x ⟨k - k, h⟩ then 1 - Polynomial.X else 1 else 1)

private theorem surviveProbQPoly_eval (l k : ℕ) (p q : unitInterval) (x : State k) :
    (surviveProbQPoly l k (p : ℝ) x).eval (q : ℝ) =
      surviveProb (twoEdgeLengths l k) (twoEdgeProb p q) x := by
  dsimp only [surviveProbQPoly]
  rw [surviveProb_def, Fin.prod_univ_two, Polynomial.eval_mul, twoEdgeLengths_zero,
    twoEdgeLengths_one, twoEdgeProb_zero, twoEdgeProb_one]
  congr 1
  · split_ifs <;> simp
  · split_ifs <;> simp

private noncomputable def transMatrixQPoly (l k : ℕ) (p_val : ℝ) :
    Matrix (NonzeroState k) (NonzeroState k) ℝ[X] :=
  fun x y ↦
    if y.1 = shiftBoolVec x.1 false then surviveProbQPoly l k p_val x.1
    else if y.1 = shiftBoolVec x.1 true then 1 - surviveProbQPoly l k p_val x.1
    else 0

private theorem transMatrixQPoly_map_eval (l k : ℕ) (p q : unitInterval) :
    (transMatrixQPoly l k (p : ℝ)).map (Polynomial.evalRingHom (q : ℝ)) =
      transMatrix (twoEdgeLengths l k) (twoEdgeProb p q) (km := k) := by
  ext x y
  simp only [Matrix.map_apply, Polynomial.coe_evalRingHom, transMatrixQPoly]
  rw [transMatrix_def, fullTransMatrix_def]
  split_ifs
  · exact surviveProbQPoly_eval l k p q x.1
  · rw [Polynomial.eval_sub, Polynomial.eval_one, surviveProbQPoly_eval]
  · simp

private noncomputable def surviveProbPPoly (l k : ℕ) (q_val : ℝ) (x : State k) : ℝ[X] :=
  (if h : k - l < k then if x ⟨k - l, h⟩ then 1 - Polynomial.X else 1 else 1) *
    (if h : k - k < k then if x ⟨k - k, h⟩ then Polynomial.C (1 - q_val) else 1 else 1)

private theorem surviveProbPPoly_eval (l k : ℕ) (p q : unitInterval) (x : State k) :
    (surviveProbPPoly l k (q : ℝ) x).eval (p : ℝ) =
      surviveProb (twoEdgeLengths l k) (twoEdgeProb p q) x := by
  dsimp only [surviveProbPPoly]
  rw [surviveProb_def, Fin.prod_univ_two, Polynomial.eval_mul, twoEdgeLengths_zero,
    twoEdgeLengths_one, twoEdgeProb_zero, twoEdgeProb_one]
  congr 1
  · split_ifs <;> simp
  · split_ifs <;> simp

private noncomputable def transMatrixPPoly (l k : ℕ) (q_val : ℝ) :
    Matrix (NonzeroState k) (NonzeroState k) ℝ[X] :=
  fun x y ↦
    if y.1 = shiftBoolVec x.1 false then surviveProbPPoly l k q_val x.1
    else if y.1 = shiftBoolVec x.1 true then 1 - surviveProbPPoly l k q_val x.1
    else 0

private theorem transMatrixPPoly_map_eval (l k : ℕ) (p q : unitInterval) :
    (transMatrixPPoly l k (q : ℝ)).map (Polynomial.evalRingHom (p : ℝ)) =
      transMatrix (twoEdgeLengths l k) (twoEdgeProb p q) (km := k) := by
  ext x y
  simp only [Matrix.map_apply, Polynomial.coe_evalRingHom, transMatrixPPoly]
  rw [transMatrix_def, fullTransMatrix_def]
  split_ifs
  · exact surviveProbPPoly_eval l k p q x.1
  · rw [Polynomial.eval_sub, Polynomial.eval_one, surviveProbPPoly_eval]
  · simp

private theorem eval_eval_C_eq_eval_map (P : ℝ[X][X]) (c x : ℝ) :
    (P.eval (Polynomial.C c)).eval x = (P.map (Polynomial.evalRingHom x)).eval c := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp [Polynomial.eval_add, Polynomial.map_add, ihp, ihq]
  | monomial n a =>
    simp [Polynomial.eval_monomial, Polynomial.map_monomial, Polynomial.eval_pow,
      Polynomial.eval_C]

private theorem le_rhoQ_of_charpoly_isRoot {m : ℕ} (k : Fin m → ℕ) (p : Fin m → unitInterval)
    {km : ℕ} (hkm : 0 < km) {r : ℝ} (hr0 : 0 ≤ r)
    (hroot : (transMatrix k p (km := km)).charpoly.IsRoot r) :
    r ≤ rhoQ k p (km := km) := by
  have hrootC : ((transMatrix k p (km := km)).map (↑) :
      Matrix (NonzeroState km) (NonzeroState km) ℂ).charpoly.IsRoot (r : ℂ) := by
    change ((transMatrix k p (km := km)).map (algebraMap ℝ ℂ)).charpoly.IsRoot (r : ℂ)
    rw [Matrix.charpoly_map]
    exact hroot.map (algebraMap ℝ ℂ)
  have hmem : (r : ℂ) ∈ spectrum ℂ ((transMatrix k p (km := km)).map (↑) :
      Matrix (NonzeroState km) (NonzeroState km) ℂ) :=
    (Matrix.mem_spectrum_iff_isRoot_charpoly).mpr hrootC
  have hle_sr : (‖(r : ℂ)‖₊ : ℝ≥0∞) ≤
      spectralRadius ℂ ((transMatrix k p (km := km)).map (↑) :
        Matrix (NonzeroState km) (NonzeroState km) ℂ) := by
    rw [spectralRadius, quasispectrum_eq_spectrum_union_zero]
    exact le_iSup₂_of_le (r : ℂ) (Set.mem_union_left _ hmem) le_rfl
  rw [(exists_eigenvector_rhoQ k p hkm).1] at hle_sr
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_sr
  rw [ENNReal.coe_toReal, coe_nnNorm, Complex.norm_real, Real.norm_of_nonneg hr0,
    ENNReal.toReal_ofReal (rhoQ_nonneg k p)] at this
  exact this

/-- **Theorem `thm:curvemonot` (part 1) of `arXiv:2510.03922`**:
For every $d \ge 2$, $1 \le l < k$, and $0 < q'' < q' \le 1$, if $p_c(q'') > 0$, then
$$p_c(q') < p_c(q'').$$ -/
theorem pc_strictAnti (d : ℕ) (hd : 2 ≤ d) {l k : ℕ} (hl : 0 < l) (hlk : l < k)
    {q'' q' : unitInterval} (hq''_pos : 0 < (q'' : ℝ)) (hq_lt : (q'' : ℝ) < (q' : ℝ))
    (hpc''_pos : 0 < pc d l k q'') :
    pc d l k q' < pc d l k q'' := by
  have hk_pos_nat : 0 < k := lt_trans hl hlk
  have hle : pc d l k q' ≤ pc d l k q'' := pc_antitone d hd hl hlk hq_lt.le
  by_cases hpc'_zero : pc d l k q' = 0
  · linarith
  · have hpc'_pos : 0 < pc d l k q' := lt_of_le_of_ne (pc_nonneg d l k q') (Ne.symm hpc'_zero)
    by_contra hnot
    have heq_pc : pc d l k q' = pc d l k q'' := le_antisymm hle (not_lt.mp hnot)
    let pc_u : unitInterval := ⟨pc d l k q'', pc_nonneg d l k q'', pc_le_one d l k q''⟩
    have hpc_u_eq' : pc_u = ⟨pc d l k q', pc_nonneg d l k q', pc_le_one d l k q'⟩ :=
      Subtype.ext heq_pc.symm
    have hrho'' : rhoQ (twoEdgeLengths l k) (twoEdgeProb pc_u q'') (km := k) = (d : ℝ)⁻¹ :=
      rhoQ_twoEdge_pc_eq d hd hl hlk q'' hq''_pos hpc''_pos
    have hrho' : rhoQ (twoEdgeLengths l k) (twoEdgeProb pc_u q') (km := k) = (d : ℝ)⁻¹ := by
      rw [hpc_u_eq']
      exact rhoQ_twoEdge_pc_eq d hd hl hlk q' (lt_trans hq''_pos hq_lt) hpc'_pos
    let R : ℝ[X] := (transMatrixQPoly l k (pc_u : ℝ)).charpoly.eval (Polynomial.C ((d : ℝ)⁻¹))
    have hR_eval : ∀ q : unitInterval,
        R.eval (q : ℝ) =
          (transMatrix (twoEdgeLengths l k) (twoEdgeProb pc_u q) (km := k)).charpoly.eval
            ((d : ℝ)⁻¹) := by
      intro q
      dsimp only [R]
      rw [eval_eval_C_eq_eval_map, ← Matrix.charpoly_map, transMatrixQPoly_map_eval]
    have hR_roots : ∀ x ∈ Set.Ioo (q'' : ℝ) (q' : ℝ), R.IsRoot x := by
      rintro x ⟨hx_gt, hx_lt⟩
      have hx0 : 0 < x := lt_trans hq''_pos hx_gt
      have hx1 : x < 1 := lt_of_lt_of_le hx_lt q'.2.2
      let qx : unitInterval := ⟨x, hx0.le, hx1.le⟩
      have hq_le1 : q'' ≤ qx := Subtype.coe_le_coe.mp hx_gt.le
      have hq_le2 : qx ≤ q' := Subtype.coe_le_coe.mp hx_lt.le
      have hp_le1 : twoEdgeProb pc_u q'' ≤ twoEdgeProb pc_u qx := fun j ↦ by
        fin_cases j <;> [exact le_rfl; exact hq_le1]
      have hp_le2 : twoEdgeProb pc_u qx ≤ twoEdgeProb pc_u q' := fun j ↦ by
        fin_cases j <;> [exact le_rfl; exact hq_le2]
      have hrho_x : rhoQ (twoEdgeLengths l k) (twoEdgeProb pc_u qx) (km := k) = (d : ℝ)⁻¹ := by
        refine le_antisymm ?_ ?_
        · rw [← hrho']
          exact rhoQ_mono (twoEdgeLengths l k) hp_le2 hk_pos_nat
        · rw [← hrho'']
          exact rhoQ_mono (twoEdgeLengths l k) hp_le1 hk_pos_nat
      rw [Polynomial.IsRoot, hR_eval qx, ← hrho_x]
      exact rhoQ_isRoot_charpoly (twoEdgeLengths l k) (twoEdgeProb pc_u qx) hk_pos_nat
    have hR_zero : R = 0 :=
      Polynomial.eq_zero_of_infinite_isRoot R ((Set.Ioo_infinite hq_lt).mono hR_roots)
    have hroot0 : (transMatrix (twoEdgeLengths l k) (twoEdgeProb pc_u 0) (km := k)).charpoly.IsRoot
        ((d : ℝ)⁻¹) := by
      rw [Polynomial.IsRoot, ← hR_eval 0, hR_zero, Polynomial.eval_zero]
    have hrho0_ge : (d : ℝ)⁻¹ ≤ rhoQ (twoEdgeLengths l k) (twoEdgeProb pc_u 0) (km := k) :=
      le_rhoQ_of_charpoly_isRoot (twoEdgeLengths l k) (twoEdgeProb pc_u 0) hk_pos_nat
        (inv_nonneg.mpr (Nat.cast_nonneg d)) hroot0
    rw [rhoQ_twoEdge_q_zero d hd hl hlk pc_u] at hrho0_ge
    have hpc_lt : (pc_u : ℝ) < 1 / (d : ℝ) ^ l := pc_lt_inv_d_pow d hd hl hlk q'' hq''_pos
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hpow_lt : (pc_u : ℝ) ^ ((l : ℝ)⁻¹) < (1 / (d : ℝ) ^ l) ^ ((l : ℝ)⁻¹) :=
      Real.rpow_lt_rpow pc_u.2.1 hpc_lt (inv_pos.mpr (Nat.cast_pos.mpr hl))
    have hpow_eq : (1 / (d : ℝ) ^ l) ^ ((l : ℝ)⁻¹) = (d : ℝ)⁻¹ := by
      rw [one_div, ← Real.rpow_natCast (d : ℝ) l, ← Real.rpow_neg hd_pos.le,
        ← Real.rpow_mul hd_pos.le]
      have hl_ne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
      rw [neg_mul, mul_inv_cancel₀ hl_ne, Real.rpow_neg_one]
    linarith

/-- **Theorem `thm:curvemonot` (part 2) of `arXiv:2510.03922`**:
For every $d \ge 2$, $1 \le l < k$, and $0 < p'' < p' \le 1$, if $q_c(p'') > 0$, then
$$q_c(p') < q_c(p'').$$ -/
theorem qc_strictAnti (d : ℕ) (hd : 2 ≤ d) {l k : ℕ} (hl : 0 < l) (hlk : l < k)
    {p'' p' : unitInterval} (hp''_pos : 0 < (p'' : ℝ)) (hp_lt : (p'' : ℝ) < (p' : ℝ))
    (hqc''_pos : 0 < qc d l k p'') :
    qc d l k p' < qc d l k p'' := by
  have hk_pos_nat : 0 < k := lt_trans hl hlk
  have hle : qc d l k p' ≤ qc d l k p'' := qc_antitone d hd hl hlk hp_lt.le
  by_cases hqc'_zero : qc d l k p' = 0
  · linarith
  · have hqc'_pos : 0 < qc d l k p' := lt_of_le_of_ne (qc_nonneg d l k p') (Ne.symm hqc'_zero)
    by_contra hnot
    have heq_qc : qc d l k p' = qc d l k p'' := le_antisymm hle (not_lt.mp hnot)
    let qc_u : unitInterval := ⟨qc d l k p'', qc_nonneg d l k p'', qc_le_one d l k p''⟩
    have hqc_u_eq' : qc_u = ⟨qc d l k p', qc_nonneg d l k p', qc_le_one d l k p'⟩ :=
      Subtype.ext heq_qc.symm
    have hrho'' : rhoQ (twoEdgeLengths l k) (twoEdgeProb p'' qc_u) (km := k) = (d : ℝ)⁻¹ :=
      rhoQ_twoEdge_qc_eq d hd hl hlk p'' hp''_pos hqc''_pos
    have hrho' : rhoQ (twoEdgeLengths l k) (twoEdgeProb p' qc_u) (km := k) = (d : ℝ)⁻¹ := by
      rw [hqc_u_eq']
      exact rhoQ_twoEdge_qc_eq d hd hl hlk p' (lt_trans hp''_pos hp_lt) hqc'_pos
    let R : ℝ[X] := (transMatrixPPoly l k (qc_u : ℝ)).charpoly.eval (Polynomial.C ((d : ℝ)⁻¹))
    have hR_eval : ∀ p : unitInterval,
        R.eval (p : ℝ) =
          (transMatrix (twoEdgeLengths l k) (twoEdgeProb p qc_u) (km := k)).charpoly.eval
            ((d : ℝ)⁻¹) := by
      intro p
      dsimp only [R]
      rw [eval_eval_C_eq_eval_map, ← Matrix.charpoly_map, transMatrixPPoly_map_eval]
    have hR_roots : ∀ x ∈ Set.Ioo (p'' : ℝ) (p' : ℝ), R.IsRoot x := by
      rintro x ⟨hx_gt, hx_lt⟩
      have hx0 : 0 < x := lt_trans hp''_pos hx_gt
      have hx1 : x < 1 := lt_of_lt_of_le hx_lt p'.2.2
      let px : unitInterval := ⟨x, hx0.le, hx1.le⟩
      have hp_le1 : p'' ≤ px := Subtype.coe_le_coe.mp hx_gt.le
      have hp_le2 : px ≤ p' := Subtype.coe_le_coe.mp hx_lt.le
      have hprob_le1 : twoEdgeProb p'' qc_u ≤ twoEdgeProb px qc_u := fun j ↦ by
        fin_cases j <;> [exact hp_le1; exact le_rfl]
      have hprob_le2 : twoEdgeProb px qc_u ≤ twoEdgeProb p' qc_u := fun j ↦ by
        fin_cases j <;> [exact hp_le2; exact le_rfl]
      have hrho_x : rhoQ (twoEdgeLengths l k) (twoEdgeProb px qc_u) (km := k) = (d : ℝ)⁻¹ := by
        refine le_antisymm ?_ ?_
        · rw [← hrho']
          exact rhoQ_mono (twoEdgeLengths l k) hprob_le2 hk_pos_nat
        · rw [← hrho'']
          exact rhoQ_mono (twoEdgeLengths l k) hprob_le1 hk_pos_nat
      rw [Polynomial.IsRoot, hR_eval px, ← hrho_x]
      exact rhoQ_isRoot_charpoly (twoEdgeLengths l k) (twoEdgeProb px qc_u) hk_pos_nat
    have hR_zero : R = 0 :=
      Polynomial.eq_zero_of_infinite_isRoot R ((Set.Ioo_infinite hp_lt).mono hR_roots)
    have hroot0 : (transMatrix (twoEdgeLengths l k) (twoEdgeProb 0 qc_u) (km := k)).charpoly.IsRoot
        ((d : ℝ)⁻¹) := by
      rw [Polynomial.IsRoot, ← hR_eval 0, hR_zero, Polynomial.eval_zero]
    have hrho0_ge : (d : ℝ)⁻¹ ≤ rhoQ (twoEdgeLengths l k) (twoEdgeProb 0 qc_u) (km := k) :=
      le_rhoQ_of_charpoly_isRoot (twoEdgeLengths l k) (twoEdgeProb 0 qc_u) hk_pos_nat
        (inv_nonneg.mpr (Nat.cast_nonneg d)) hroot0
    rw [rhoQ_twoEdge_p_zero d hd hl hlk qc_u] at hrho0_ge
    have hqc_lt : (qc_u : ℝ) < 1 / (d : ℝ) ^ k := qc_lt_inv_d_pow d hd hl hlk p'' hp''_pos
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hpow_lt : (qc_u : ℝ) ^ ((k : ℝ)⁻¹) < (1 / (d : ℝ) ^ k) ^ ((k : ℝ)⁻¹) :=
      Real.rpow_lt_rpow qc_u.2.1 hqc_lt (inv_pos.mpr (Nat.cast_pos.mpr hk_pos_nat))
    have hpow_eq : (1 / (d : ℝ) ^ k) ^ ((k : ℝ)⁻¹) = (d : ℝ)⁻¹ := by
      rw [one_div, ← Real.rpow_natCast (d : ℝ) k, ← Real.rpow_neg hd_pos.le,
        ← Real.rpow_mul hd_pos.le]
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos_nat.ne'
      rw [neg_mul, mul_inv_cancel₀ hk_ne, Real.rpow_neg_one]
    linarith

/-! ### 3. Continuity of $q_c$ on $[0, d^{-l}]$ and $p_c$ on $[0, d^{-k}]$ (Section 1, line 239) -/

private lemma continuousAt_of_tendsto_nhdsLT_and_nhdsGT {f : ℝ → ℝ} {x₀ : ℝ}
    (hleft : Tendsto f (𝓝[<] x₀) (𝓝 (f x₀)))
    (hright : Tendsto f (𝓝[>] x₀) (𝓝 (f x₀))) :
    ContinuousAt f x₀ := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp hleft ε hε
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.tendsto_nhdsWithin_nhds.mp hright ε hε
  rw [Metric.eventually_nhds_iff]
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {x} hx ↦ ?_⟩
  rcases lt_trichotomy x x₀ with hlt | rfl | hgt
  · exact hball₁ hlt (lt_of_lt_of_le hx (min_le_left _ _))
  · simpa using hε
  · exact hball₂ hgt (lt_of_lt_of_le hx (min_le_right _ _))

/-- **Continuity of the critical curve $q_c$ (`arXiv:2510.03922`, Section 1, line 239)**:
For every $d \ge 2$ and $1 \le l < k$, the function $p \mapsto q_c(p)$ is continuous on
$[0, d^{-l}]$. -/
theorem continuousOn_qc (d : ℕ) (hd : 2 ≤ d) {l k : ℕ} (hl : 0 < l) (hlk : l < k) :
    ContinuousOn (fun x : ℝ ↦ qc d l k (Set.projIcc 0 1 zero_le_one x))
      (Set.Icc 0 (1 / (d : ℝ) ^ l)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hk_pos_nat : 0 < k := lt_trans hl hlk
  have hdl_gt1 : (1 : ℝ) < (d : ℝ) ^ l := one_lt_pow₀ hd_gt1 hl.ne'
  have hdk_gt1 : (1 : ℝ) < (d : ℝ) ^ k := one_lt_pow₀ hd_gt1 hk_pos_nat.ne'
  have hinv_dl_lt1 : 1 / (d : ℝ) ^ l < 1 := (div_lt_one (pow_pos hd_pos l)).mpr hdl_gt1
  have hinv_dl_pos : 0 < 1 / (d : ℝ) ^ l := div_pos zero_lt_one (pow_pos hd_pos l)
  have hinv_dk_lt1 : 1 / (d : ℝ) ^ k < 1 := (div_lt_one (pow_pos hd_pos k)).mpr hdk_gt1
  obtain ⟨hk_mono, hk_pos, hk_le⟩ := twoEdgeLengths_props hl hlk
  let f : ℝ → ℝ := fun x ↦ qc d l k (Set.projIcc 0 1 zero_le_one x)
  have hf_anti : Antitone f := fun x y hxy ↦
    qc_antitone d hd hl hlk (Set.monotone_projIcc zero_le_one hxy)
  intro x₀ hx₀
  rcases hx₀ with ⟨hx₀_ge, hx₀_le⟩
  have hx₀_lt1 : x₀ < 1 := lt_of_le_of_lt hx₀_le hinv_dl_lt1
  let px₀ : unitInterval := Set.projIcc 0 1 zero_le_one x₀
  have hpx₀_val : (px₀ : ℝ) = x₀ :=
    congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hx₀_ge, hx₀_lt1.le⟩)
  have hleft : Tendsto f (𝓝[<] x₀) (𝓝 (f x₀)) := by
    by_cases hx₀_zero : x₀ = 0
    · subst hx₀_zero
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one x = Set.projIcc (0 : ℝ) 1 zero_le_one 0 := by
        ext
        rw [Set.projIcc_of_le_left zero_le_one (le_of_lt hx), Set.projIcc_left]
      dsimp only [f]
      rw [hproj]
    · have hx₀_pos : 0 < x₀ := lt_of_le_of_ne hx₀_ge (Ne.symm hx₀_zero)
      have hlim := hf_anti.tendsto_nhdsLT x₀
      set L := sInf (f '' Set.Iio x₀)
      have hfx₀_le_L : f x₀ ≤ L := by
        refine le_csInf ⟨f 0, 0, hx₀_pos, rfl⟩ ?_
        rintro _ ⟨x, hx_lt, rfl⟩
        exact hf_anti hx_lt.le
      have hL_le_one : L ≤ 1 :=
        (csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact qc_nonneg d l k _⟩
          (Set.mem_image_of_mem f hx₀_pos)).trans (qc_le_one d l k _)
      have hL_eq : L = f x₀ := by
        by_contra hne
        have hlt : f x₀ < L := lt_of_le_of_ne hfx₀_le_L (Ne.symm hne)
        let q₁ : ℝ := (2 * f x₀ + L) / 3
        let q₂ : ℝ := (f x₀ + 2 * L) / 3
        have hfx₀_nonneg : 0 ≤ f x₀ := qc_nonneg d l k px₀
        have hq₁_pos : 0 < q₁ := by dsimp [q₁]; linarith
        have hq₁_lt_q₂ : q₁ < q₂ := by dsimp [q₁, q₂]; linarith
        have hq₂_lt1 : q₂ < 1 := by dsimp [q₂]; linarith
        let u₁ : unitInterval := ⟨q₁, hq₁_pos.le, (hq₁_lt_q₂.trans hq₂_lt1).le⟩
        let u₂ : unitInterval := ⟨q₂, (hq₁_pos.trans hq₁_lt_q₂).le, hq₂_lt1.le⟩
        have hpc1_le : pc d l k u₁ ≤ x₀ := by
          have hq₁_gt : qc d l k px₀ < (u₁ : ℝ) := by dsimp [u₁, q₁, f, px₀]; linarith
          have htheta := thetaTwo_pos_of_gt_qc (qc_supercritSet_nonempty d hd hl hlk px₀) hq₁_gt
          have hmem : x₀ ∈ pcSupercritSet d l k u₁ := ⟨hx₀_pos, hx₀_lt1, htheta⟩
          exact csInf_le (pcSupercritSet_bddBelow d l k u₁) hmem
        have hx₀_le_pc2 : x₀ ≤ pc d l k u₂ := by
          refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          let x : ℝ := max (x₀ / 2) (x₀ - ε)
          have hx_pos : 0 < x := lt_max_of_lt_left (half_pos hx₀_pos)
          have hx_lt_x₀ : x < x₀ := max_lt (half_lt_self hx₀_pos) (by linarith)
          have hx_lt1 : x < 1 := hx_lt_x₀.trans hx₀_lt1
          let px : unitInterval := Set.projIcc 0 1 zero_le_one x
          have hpx_val : (px : ℝ) = x :=
            congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hx_pos.le, hx_lt1.le⟩)
          have hq₂_lt : (u₂ : ℝ) < qc d l k px := by
            have hL_le : L ≤ f x := csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact qc_nonneg d l k _⟩
              ⟨x, hx_lt_x₀, rfl⟩
            dsimp [u₂, q₂, f, px] at hL_le ⊢
            linarith
          have h0 := thetaTwo_eq_zero_of_lt_qc (hq₁_pos.trans hq₁_lt_q₂) hq₂_lt1 hq₂_lt
          have hle_pc : x ≤ pc d l k u₂ := by
            refine le_csInf (pc_supercritSet_nonempty d hd hl hlk u₂) ?_
            rintro r ⟨hr0, hr1, htr⟩
            by_contra hlt_r
            push Not at hlt_r
            have hle_u : Set.projIcc 0 1 zero_le_one r ≤ px := by
              rw [← Subtype.coe_le_coe, hpx_val,
                congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hr0.le, hr1.le⟩)]
              exact hlt_r.le
            have hpos_r := lt_of_lt_of_le htr (thetaTwo_mono d l k hle_u le_rfl)
            linarith
          have : x₀ - ε ≤ x := le_max_right _ _
          linarith
        have hpc2_le1 : pc d l k u₂ ≤ pc d l k u₁ :=
          pc_antitone d hd hl hlk hq₁_lt_q₂.le
        have hpc1_pos : 0 < pc d l k u₁ := by linarith
        have hq1_lt_q2_sub : (u₁ : ℝ) < (u₂ : ℝ) := hq₁_lt_q₂
        have hstrict := pc_strictAnti d hd hl hlk hq₁_pos hq1_lt_q2_sub hpc1_pos
        linarith
      rwa [hL_eq] at hlim
  have hright : Tendsto f (𝓝[>] x₀) (𝓝 (f x₀)) := by
    by_cases hx₀_top : x₀ = 1 / (d : ℝ) ^ l
    · have hfx₀_zero : f x₀ = 0 := qc_inv_d_pow_eq_zero d hd hl hlk px₀ (hpx₀_val.trans hx₀_top)
      rw [hfx₀_zero]
      refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
      · filter_upwards [self_mem_nhdsWithin] with x _
        exact lt_of_lt_of_le ha (qc_nonneg d l k _)
      · filter_upwards [self_mem_nhdsWithin] with x hx
        have hle0 : f x ≤ f x₀ := hf_anti (le_of_lt hx)
        linarith
    · have hx₀_lt_top : x₀ < 1 / (d : ℝ) ^ l := lt_of_le_of_ne hx₀_le hx₀_top
      have hlim := hf_anti.tendsto_nhdsGT x₀
      set L := sSup (f '' Set.Ioi x₀)
      have hL_le_fx₀ : L ≤ f x₀ := by
        refine csSup_le ⟨f 1, 1, hx₀_lt1, rfl⟩ ?_
        rintro _ ⟨x, hx_gt, rfl⟩
        exact hf_anti hx_gt.le
      have hfx₀_pos : 0 < f x₀ := by
        have hlb := prop_easybounds_lower d hd hl hlk px₀ (hpx₀_val.le.trans hx₀_lt_top.le)
        rw [hpx₀_val] at hlb
        have hdl_pos : (0 : ℝ) < (d : ℝ) ^ l := pow_pos hd_pos l
        have hdk_pos : (0 : ℝ) < (d : ℝ) ^ k := pow_pos hd_pos k
        have hnum_pos : 0 < 1 - x₀ * (d : ℝ) ^ l := by
          have := (lt_div_iff₀ hdl_pos).mp hx₀_lt_top
          linarith
        exact lt_of_lt_of_le (div_pos hnum_pos hdk_pos) hlb
      have hL_eq : L = f x₀ := by
        by_contra hne
        have hlt : L < f x₀ := lt_of_le_of_ne hL_le_fx₀ hne
        let M : ℝ := max 0 L
        have hM_nonneg : 0 ≤ M := le_max_left _ _
        have hM_lt : M < f x₀ := max_lt hfx₀_pos hlt
        let q₁ : ℝ := (2 * M + f x₀) / 3
        let q₂ : ℝ := (M + 2 * f x₀) / 3
        have hfx₀_le1 : f x₀ ≤ 1 := qc_le_one d l k px₀
        have hq₁_pos : 0 < q₁ := by dsimp [q₁]; linarith
        have hq₁_lt_q₂ : q₁ < q₂ := by dsimp [q₁, q₂]; linarith
        have hq₂_lt1 : q₂ < 1 := by dsimp [q₂]; linarith
        let u₁ : unitInterval := ⟨q₁, hq₁_pos.le, (hq₁_lt_q₂.trans hq₂_lt1).le⟩
        let u₂ : unitInterval := ⟨q₂, (hq₁_pos.trans hq₁_lt_q₂).le, hq₂_lt1.le⟩
        have hpc1_le : pc d l k u₁ ≤ x₀ := by
          refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          let y : ℝ := min (x₀ + ε) ((x₀ + 1) / 2)
          have hy_gt : x₀ < y := lt_min (by linarith) (by linarith)
          have hy_pos : 0 < y := lt_of_le_of_lt hx₀_ge hy_gt
          have hy1 : y < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
          let py : unitInterval := Set.projIcc 0 1 zero_le_one y
          have hfy_le : f y ≤ M := by
            have hle_L : f y ≤ L := le_csSup ⟨f x₀, by rintro _ ⟨_, hx', rfl⟩; exact hf_anti hx'.le⟩
              ⟨y, hy_gt, rfl⟩
            exact hle_L.trans (le_max_right _ _)
          have hq₁_gt : qc d l k py < (u₁ : ℝ) := by dsimp [u₁, q₁, f, py] at hfy_le ⊢; linarith
          have htheta := thetaTwo_pos_of_gt_qc (qc_supercritSet_nonempty d hd hl hlk py) hq₁_gt
          have hle := csInf_le (pcSupercritSet_bddBelow d l k u₁) ⟨hy_pos, hy1, htheta⟩
          exact hle.trans (min_le_left _ _)
        have hx₀_le_pc2 : x₀ ≤ pc d l k u₂ := by
          have hq₂_lt : (u₂ : ℝ) < qc d l k px₀ := by dsimp [u₂, q₂, f, px₀]; linarith
          have h0 := thetaTwo_eq_zero_of_lt_qc (hq₁_pos.trans hq₁_lt_q₂) hq₂_lt1 hq₂_lt
          refine le_csInf (pc_supercritSet_nonempty d hd hl hlk u₂) ?_
          rintro r ⟨hr0, hr1, htr⟩
          by_contra hlt_r
          push Not at hlt_r
          have hle_u : Set.projIcc 0 1 zero_le_one r ≤ px₀ := by
            rw [← Subtype.coe_le_coe, hpx₀_val,
              congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hr0.le, hr1.le⟩)]
            exact hlt_r.le
          have hpos_r := lt_of_lt_of_le htr (thetaTwo_mono d l k hle_u le_rfl)
          linarith
        have hpc2_le1 : pc d l k u₂ ≤ pc d l k u₁ :=
          pc_antitone d hd hl hlk hq₁_lt_q₂.le
        have hpc1_pos : 0 < pc d l k u₁ := by
          have hq₁_lt_dk : (u₁ : ℝ) < 1 / (d : ℝ) ^ k := by
            have hfx₀_le_dk : f x₀ ≤ 1 / (d : ℝ) ^ k := by
              have h0 := qc_zero_eq d hd hl hlk
              have hle0 : f x₀ ≤ f 0 := hf_anti hx₀_ge
              have hf0 : f 0 = qc d l k 0 :=
                congrArg (qc d l k) (Set.projIcc_left zero_le_one)
              linarith
            dsimp [u₁, q₁]
            linarith
          have hrho0 : rhoQ (twoEdgeLengths l k) (twoEdgeProb 0 u₁) (km := k) < (d : ℝ)⁻¹ := by
            rw [rhoQ_twoEdge_p_zero d hd hl hlk u₁]
            have h1 : (u₁ : ℝ) ^ ((k : ℝ)⁻¹) < (1 / (d : ℝ) ^ k) ^ ((k : ℝ)⁻¹) :=
              Real.rpow_lt_rpow hq₁_pos.le hq₁_lt_dk (inv_pos.mpr (Nat.cast_pos.mpr hk_pos_nat))
            have h2 : (1 / (d : ℝ) ^ k) ^ ((k : ℝ)⁻¹) = (d : ℝ)⁻¹ := by
              rw [one_div, ← Real.rpow_natCast (d : ℝ) k, ← Real.rpow_neg hd_pos.le,
                ← Real.rpow_mul hd_pos.le]
              have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos_nat.ne'
              rw [neg_mul, mul_inv_cancel₀ hk_ne, Real.rpow_neg_one]
            linarith
          have hcont : Continuous (fun p : unitInterval ↦
              rhoQ (twoEdgeLengths l k) (twoEdgeProb p u₁) (km := k)) := by
            refine (continuous_rhoQ (twoEdgeLengths l k) hk_pos_nat).comp ?_
            refine continuous_pi fun j ↦ ?_
            fin_cases j
            · exact continuous_id
            · exact continuous_const
          obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp
            (isOpen_lt hcont continuous_const) 0 hrho0
          refine lt_of_lt_of_le (lt_min hδ_pos hinv_dl_pos) ?_
          refine le_csInf (pc_supercritSet_nonempty d hd hl hlk u₁) ?_
          rintro r ⟨hr0, hr1, htr⟩
          by_contra hlt_r
          push Not at hlt_r
          let pr : unitInterval := Set.projIcc 0 1 zero_le_one r
          have hpr_val : (pr : ℝ) = r :=
            congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hr0.le, hr1.le⟩)
          have hdist : dist pr 0 < δ := by
            rw [Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero, abs_of_nonneg pr.2.1,
              hpr_val]
            exact lt_of_lt_of_le hlt_r (min_le_left _ _)
          have h0 := theta_eq_zero_of_rhoQ_lt_inv_d d hd (twoEdgeLengths l k) hk_mono hk_pos hk_le
            (twoEdgeProb pr u₁) hk_pos_nat (hball hdist)
          change thetaTwo d l k pr u₁ = 0 at h0
          linarith
        have hq1_lt_q2_sub : (u₁ : ℝ) < (u₂ : ℝ) := hq₁_lt_q₂
        have hstrict := pc_strictAnti d hd hl hlk hq₁_pos hq1_lt_q2_sub hpc1_pos
        linarith
      rwa [hL_eq] at hlim
  exact (continuousAt_of_tendsto_nhdsLT_and_nhdsGT hleft hright).continuousWithinAt

/-- **Continuity of the critical curve $p_c$ (`arXiv:2510.03922`, Section 1, line 239)**:
For every $d \ge 2$ and $1 \le l < k$, the function $q \mapsto p_c(q)$ is continuous on
$[0, d^{-k}]$. -/
theorem continuousOn_pc (d : ℕ) (hd : 2 ≤ d) {l k : ℕ} (hl : 0 < l) (hlk : l < k) :
    ContinuousOn (fun y : ℝ ↦ pc d l k (Set.projIcc 0 1 zero_le_one y))
      (Set.Icc 0 (1 / (d : ℝ) ^ k)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hk_pos_nat : 0 < k := lt_trans hl hlk
  have hdl_gt1 : (1 : ℝ) < (d : ℝ) ^ l := one_lt_pow₀ hd_gt1 hl.ne'
  have hdk_gt1 : (1 : ℝ) < (d : ℝ) ^ k := one_lt_pow₀ hd_gt1 hk_pos_nat.ne'
  have hinv_dl_lt1 : 1 / (d : ℝ) ^ l < 1 := (div_lt_one (pow_pos hd_pos l)).mpr hdl_gt1
  have hinv_dk_lt1 : 1 / (d : ℝ) ^ k < 1 := (div_lt_one (pow_pos hd_pos k)).mpr hdk_gt1
  have hinv_dk_pos : 0 < 1 / (d : ℝ) ^ k := div_pos zero_lt_one (pow_pos hd_pos k)
  obtain ⟨hk_mono, hk_pos, hk_le⟩ := twoEdgeLengths_props hl hlk
  let g : ℝ → ℝ := fun y ↦ pc d l k (Set.projIcc 0 1 zero_le_one y)
  have hg_anti : Antitone g := fun x y hxy ↦
    pc_antitone d hd hl hlk (Set.monotone_projIcc zero_le_one hxy)
  intro y₀ hy₀
  rcases hy₀ with ⟨hy₀_ge, hy₀_le⟩
  have hy₀_lt1 : y₀ < 1 := lt_of_le_of_lt hy₀_le hinv_dk_lt1
  let qy₀ : unitInterval := Set.projIcc 0 1 zero_le_one y₀
  have hqy₀_val : (qy₀ : ℝ) = y₀ :=
    congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hy₀_ge, hy₀_lt1.le⟩)
  have hleft : Tendsto g (𝓝[<] y₀) (𝓝 (g y₀)) := by
    by_cases hy₀_zero : y₀ = 0
    · subst hy₀_zero
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one y = Set.projIcc (0 : ℝ) 1 zero_le_one 0 := by
        ext
        rw [Set.projIcc_of_le_left zero_le_one (le_of_lt hy), Set.projIcc_left]
      dsimp only [g]
      rw [hproj]
    · have hy₀_pos : 0 < y₀ := lt_of_le_of_ne hy₀_ge (Ne.symm hy₀_zero)
      have hlim := hg_anti.tendsto_nhdsLT y₀
      set L := sInf (g '' Set.Iio y₀)
      have hgy₀_le_L : g y₀ ≤ L := by
        refine le_csInf ⟨g 0, 0, hy₀_pos, rfl⟩ ?_
        rintro _ ⟨y, hy_lt, rfl⟩
        exact hg_anti hy_lt.le
      have hL_le_one : L ≤ 1 :=
        (csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact pc_nonneg d l k _⟩
          (Set.mem_image_of_mem g hy₀_pos)).trans (pc_le_one d l k _)
      have hL_eq : L = g y₀ := by
        by_contra hne
        have hlt : g y₀ < L := lt_of_le_of_ne hgy₀_le_L (Ne.symm hne)
        let p₁ : ℝ := (2 * g y₀ + L) / 3
        let p₂ : ℝ := (g y₀ + 2 * L) / 3
        have hgy₀_nonneg : 0 ≤ g y₀ := pc_nonneg d l k qy₀
        have hp₁_pos : 0 < p₁ := by dsimp [p₁]; linarith
        have hp₁_lt_p₂ : p₁ < p₂ := by dsimp [p₁, p₂]; linarith
        have hp₂_lt1 : p₂ < 1 := by dsimp [p₂]; linarith
        let u₁ : unitInterval := ⟨p₁, hp₁_pos.le, (hp₁_lt_p₂.trans hp₂_lt1).le⟩
        let u₂ : unitInterval := ⟨p₂, (hp₁_pos.trans hp₁_lt_p₂).le, hp₂_lt1.le⟩
        have hqc1_le : qc d l k u₁ ≤ y₀ := by
          have hp₁_gt : pc d l k qy₀ < (u₁ : ℝ) := by dsimp [u₁, p₁, g, qy₀]; linarith
          have htheta := thetaTwo_pos_of_gt_pc (pc_supercritSet_nonempty d hd hl hlk qy₀) hp₁_gt
          have hmem : y₀ ∈ qcSupercritSet d l k u₁ := ⟨hy₀_pos, hy₀_lt1, htheta⟩
          exact csInf_le (qcSupercritSet_bddBelow d l k u₁) hmem
        have hy₀_le_qc2 : y₀ ≤ qc d l k u₂ := by
          refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          let y : ℝ := max (y₀ / 2) (y₀ - ε)
          have hy_pos : 0 < y := lt_max_of_lt_left (half_pos hy₀_pos)
          have hy_lt_y₀ : y < y₀ := max_lt (half_lt_self hy₀_pos) (by linarith)
          have hy_lt1 : y < 1 := hy_lt_y₀.trans hy₀_lt1
          let qy : unitInterval := Set.projIcc 0 1 zero_le_one y
          have hqy_val : (qy : ℝ) = y :=
            congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hy_pos.le, hy_lt1.le⟩)
          have hp₂_lt : (u₂ : ℝ) < pc d l k qy := by
            have hL_le : L ≤ g y := csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact pc_nonneg d l k _⟩
              ⟨y, hy_lt_y₀, rfl⟩
            dsimp [u₂, p₂, g, qy] at hL_le ⊢
            linarith
          have h0 := thetaTwo_eq_zero_of_lt_pc (hp₁_pos.trans hp₁_lt_p₂) hp₂_lt1 hp₂_lt
          have hle_qc : y ≤ qc d l k u₂ := by
            refine le_csInf (qc_supercritSet_nonempty d hd hl hlk u₂) ?_
            rintro r ⟨hr0, hr1, htr⟩
            by_contra hlt_r
            push Not at hlt_r
            have hle_u : Set.projIcc 0 1 zero_le_one r ≤ qy := by
              rw [← Subtype.coe_le_coe, hqy_val,
                congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hr0.le, hr1.le⟩)]
              exact hlt_r.le
            have hpos_r := lt_of_lt_of_le htr (thetaTwo_mono d l k le_rfl hle_u)
            linarith
          have : y₀ - ε ≤ y := le_max_right _ _
          linarith
        have hqc2_le1 : qc d l k u₂ ≤ qc d l k u₁ :=
          qc_antitone d hd hl hlk hp₁_lt_p₂.le
        have hqc1_pos : 0 < qc d l k u₁ := by linarith
        have hp1_lt_p2_sub : (u₁ : ℝ) < (u₂ : ℝ) := hp₁_lt_p₂
        have hstrict := qc_strictAnti d hd hl hlk hp₁_pos hp1_lt_p2_sub hqc1_pos
        linarith
      rwa [hL_eq] at hlim
  have hright : Tendsto g (𝓝[>] y₀) (𝓝 (g y₀)) := by
    by_cases hy₀_top : y₀ = 1 / (d : ℝ) ^ k
    · have hgy₀_zero : g y₀ = 0 := pc_inv_d_pow_eq_zero d hd hl hlk qy₀ (hqy₀_val.trans hy₀_top)
      rw [hgy₀_zero]
      refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
      · filter_upwards [self_mem_nhdsWithin] with y _
        exact lt_of_lt_of_le ha (pc_nonneg d l k _)
      · filter_upwards [self_mem_nhdsWithin] with y hy
        have hle0 : g y ≤ g y₀ := hg_anti (le_of_lt hy)
        linarith
    · have hy₀_lt_top : y₀ < 1 / (d : ℝ) ^ k := lt_of_le_of_ne hy₀_le hy₀_top
      have hlim := hg_anti.tendsto_nhdsGT y₀
      set L := sSup (g '' Set.Ioi y₀)
      have hL_le_gy₀ : L ≤ g y₀ := by
        refine csSup_le ⟨g 1, 1, hy₀_lt1, rfl⟩ ?_
        rintro _ ⟨y, hy_gt, rfl⟩
        exact hg_anti hy_gt.le
      have hgy₀_pos : 0 < g y₀ := by
        have hdl_pos : (0 : ℝ) < (d : ℝ) ^ l := pow_pos hd_pos l
        have hdk_pos : (0 : ℝ) < (d : ℝ) ^ k := pow_pos hd_pos k
        have hnum_pos : 0 < 1 - y₀ * (d : ℝ) ^ k := by
          have := (lt_div_iff₀ hdk_pos).mp hy₀_lt_top
          linarith
        let r_mid : ℝ := (1 - y₀ * (d : ℝ) ^ k) / (2 * (d : ℝ) ^ l)
        have hr_pos : 0 < r_mid := div_pos hnum_pos (by positivity)
        have hr_lt_dl : r_mid < 1 / (d : ℝ) ^ l := by
          dsimp [r_mid]
          rw [div_lt_div_iff₀ (by positivity) hdl_pos]
          have : 1 - y₀ * (d : ℝ) ^ k ≤ 1 := by nlinarith
          nlinarith
        refine lt_of_lt_of_le (lt_min hr_pos (div_pos zero_lt_one hdl_pos)) ?_
        refine le_csInf (pc_supercritSet_nonempty d hd hl hlk qy₀) ?_
        rintro r ⟨hr0, hr1, htr⟩
        by_contra hlt_r
        push Not at hlt_r
        let pr : unitInterval := Set.projIcc 0 1 zero_le_one r
        have hpr_val : (pr : ℝ) = r :=
          congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hr0.le, hr1.le⟩)
        have hpr_le_dl : (pr : ℝ) ≤ 1 / (d : ℝ) ^ l :=
          hpr_val.le.trans (hlt_r.le.trans (min_le_right _ _))
        have hsub : (pr : ℝ) * (d : ℝ) ^ l + (qy₀ : ℝ) * (d : ℝ) ^ k < 1 := by
          have h1 : (pr : ℝ) * (d : ℝ) ^ l < r_mid * (d : ℝ) ^ l :=
            mul_lt_mul_of_pos_right (hpr_val.trans_lt (hlt_r.trans_le (min_le_left _ _))) hdl_pos
          have h2 : r_mid * (d : ℝ) ^ l = (1 - y₀ * (d : ℝ) ^ k) / 2 := by
            dsimp [r_mid]
            field_simp [hdl_pos.ne']
          rw [hqy₀_val]
          linarith
        have h0 : thetaTwo d l k pr qy₀ = 0 := by
          by_cases hy₀_zero : y₀ = 0
          · have hqy₀_zero : qy₀ = 0 := Subtype.ext (hqy₀_val.trans hy₀_zero)
            rw [hqy₀_zero]
            have hpr_lt_dl : (pr : ℝ) < 1 / (d : ℝ) ^ l :=
              hpr_val.trans_lt (hlt_r.trans_le (min_le_right _ _))
            have hrho0 : rhoQ (twoEdgeLengths l k) (twoEdgeProb pr 0) (km := k) < (d : ℝ)⁻¹ := by
              rw [rhoQ_twoEdge_q_zero d hd hl hlk pr]
              have h1 : (pr : ℝ) ^ ((l : ℝ)⁻¹) < (1 / (d : ℝ) ^ l) ^ ((l : ℝ)⁻¹) :=
                Real.rpow_lt_rpow pr.2.1 hpr_lt_dl (inv_pos.mpr (Nat.cast_pos.mpr hl))
              have h2 : (1 / (d : ℝ) ^ l) ^ ((l : ℝ)⁻¹) = (d : ℝ)⁻¹ := by
                rw [one_div, ← Real.rpow_natCast (d : ℝ) l, ← Real.rpow_neg hd_pos.le,
                  ← Real.rpow_mul hd_pos.le]
                have hl_ne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
                rw [neg_mul, mul_inv_cancel₀ hl_ne, Real.rpow_neg_one]
              linarith
            exact theta_eq_zero_of_rhoQ_lt_inv_d d hd (twoEdgeLengths l k) hk_mono hk_pos hk_le
              (twoEdgeProb pr 0) hk_pos_nat hrho0
          · have hy₀_pos : 0 < y₀ := lt_of_le_of_ne hy₀_ge (Ne.symm hy₀_zero)
            have hqc_gt : y₀ < qc d l k pr := by
              rw [← hqy₀_val]
              have hlb := prop_easybounds_lower d hd hl hlk pr hpr_le_dl
              have hlt_lb : (qy₀ : ℝ) < (1 - (pr : ℝ) * (d : ℝ) ^ l) / (d : ℝ) ^ k := by
                rw [lt_div_iff₀ hdk_pos]
                linarith
              exact lt_of_lt_of_le hlt_lb hlb
            exact thetaTwo_eq_zero_of_lt_qc (hqy₀_val ▸ hy₀_pos) (hqy₀_val ▸ hy₀_lt1)
              (hqy₀_val ▸ hqc_gt)
        change thetaTwo d l k pr qy₀ = 0 at h0
        linarith
      have hL_eq : L = g y₀ := by
        by_contra hne
        have hlt : L < g y₀ := lt_of_le_of_ne hL_le_gy₀ hne
        let M : ℝ := max 0 L
        have hM_nonneg : 0 ≤ M := le_max_left _ _
        have hM_lt : M < g y₀ := max_lt hgy₀_pos hlt
        let p₁ : ℝ := (2 * M + g y₀) / 3
        let p₂ : ℝ := (M + 2 * g y₀) / 3
        have hgy₀_le1 : g y₀ ≤ 1 := pc_le_one d l k qy₀
        have hp₁_pos : 0 < p₁ := by dsimp [p₁]; linarith
        have hp₁_lt_p₂ : p₁ < p₂ := by dsimp [p₁, p₂]; linarith
        have hp₂_lt1 : p₂ < 1 := by dsimp [p₂]; linarith
        let u₁ : unitInterval := ⟨p₁, hp₁_pos.le, (hp₁_lt_p₂.trans hp₂_lt1).le⟩
        let u₂ : unitInterval := ⟨p₂, (hp₁_pos.trans hp₁_lt_p₂).le, hp₂_lt1.le⟩
        have hqc1_le : qc d l k u₁ ≤ y₀ := by
          refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          let y : ℝ := min (y₀ + ε) ((y₀ + 1) / 2)
          have hy_gt : y₀ < y := lt_min (by linarith) (by linarith)
          have hy_pos : 0 < y := lt_of_le_of_lt hy₀_ge hy_gt
          have hy1 : y < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
          let qy : unitInterval := Set.projIcc 0 1 zero_le_one y
          have hgy_le : g y ≤ M := by
            have hle_L : g y ≤ L := le_csSup ⟨g y₀, by rintro _ ⟨_, hy', rfl⟩; exact hg_anti hy'.le⟩
              ⟨y, hy_gt, rfl⟩
            exact hle_L.trans (le_max_right _ _)
          have hp₁_gt : pc d l k qy < (u₁ : ℝ) := by dsimp [u₁, p₁, g, qy] at hgy_le ⊢; linarith
          have htheta := thetaTwo_pos_of_gt_pc (pc_supercritSet_nonempty d hd hl hlk qy) hp₁_gt
          have hle := csInf_le (qcSupercritSet_bddBelow d l k u₁) ⟨hy_pos, hy1, htheta⟩
          exact hle.trans (min_le_left _ _)
        have hy₀_le_qc2 : y₀ ≤ qc d l k u₂ := by
          have hp₂_lt : (u₂ : ℝ) < pc d l k qy₀ := by dsimp [u₂, p₂, g, qy₀]; linarith
          have h0 := thetaTwo_eq_zero_of_lt_pc (hp₁_pos.trans hp₁_lt_p₂) hp₂_lt1 hp₂_lt
          refine le_csInf (qc_supercritSet_nonempty d hd hl hlk u₂) ?_
          rintro r ⟨hr0, hr1, htr⟩
          by_contra hlt_r
          push Not at hlt_r
          have hle_u : Set.projIcc 0 1 zero_le_one r ≤ qy₀ := by
            rw [← Subtype.coe_le_coe, hqy₀_val,
              congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hr0.le, hr1.le⟩)]
            exact hlt_r.le
          have hpos_r := lt_of_lt_of_le htr (thetaTwo_mono d l k le_rfl hle_u)
          linarith
        have hqc2_le1 : qc d l k u₂ ≤ qc d l k u₁ :=
          qc_antitone d hd hl hlk hp₁_lt_p₂.le
        have hqc1_pos : 0 < qc d l k u₁ := by
          have hp₁_lt_dl : (u₁ : ℝ) < 1 / (d : ℝ) ^ l := by
            have hgy₀_le_dl : g y₀ ≤ 1 / (d : ℝ) ^ l := by
              have h0 := pc_zero_eq d hd hl hlk
              have hle0 : g y₀ ≤ g 0 := hg_anti hy₀_ge
              have hg0 : g 0 = pc d l k 0 :=
                congrArg (pc d l k) (Set.projIcc_left zero_le_one)
              linarith
            dsimp [u₁, p₁]
            linarith
          have hrho0 : rhoQ (twoEdgeLengths l k) (twoEdgeProb u₁ 0) (km := k) < (d : ℝ)⁻¹ := by
            rw [rhoQ_twoEdge_q_zero d hd hl hlk u₁]
            have h1 : (u₁ : ℝ) ^ ((l : ℝ)⁻¹) < (1 / (d : ℝ) ^ l) ^ ((l : ℝ)⁻¹) :=
              Real.rpow_lt_rpow hp₁_pos.le hp₁_lt_dl (inv_pos.mpr (Nat.cast_pos.mpr hl))
            have h2 : (1 / (d : ℝ) ^ l) ^ ((l : ℝ)⁻¹) = (d : ℝ)⁻¹ := by
              rw [one_div, ← Real.rpow_natCast (d : ℝ) l, ← Real.rpow_neg hd_pos.le,
                ← Real.rpow_mul hd_pos.le]
              have hl_ne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
              rw [neg_mul, mul_inv_cancel₀ hl_ne, Real.rpow_neg_one]
            linarith
          have hcont : Continuous (fun q : unitInterval ↦
              rhoQ (twoEdgeLengths l k) (twoEdgeProb u₁ q) (km := k)) := by
            refine (continuous_rhoQ (twoEdgeLengths l k) hk_pos_nat).comp ?_
            refine continuous_pi fun j ↦ ?_
            fin_cases j
            · exact continuous_const
            · exact continuous_id
          obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp
            (isOpen_lt hcont continuous_const) 0 hrho0
          refine lt_of_lt_of_le (lt_min hδ_pos hinv_dk_pos) ?_
          refine le_csInf (qc_supercritSet_nonempty d hd hl hlk u₁) ?_
          rintro r ⟨hr0, hr1, htr⟩
          by_contra hlt_r
          push Not at hlt_r
          let qr : unitInterval := Set.projIcc 0 1 zero_le_one r
          have hqr_val : (qr : ℝ) = r :=
            congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hr0.le, hr1.le⟩)
          have hdist : dist qr 0 < δ := by
            rw [Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero, abs_of_nonneg qr.2.1,
              hqr_val]
            exact lt_of_lt_of_le hlt_r (min_le_left _ _)
          have h0 := theta_eq_zero_of_rhoQ_lt_inv_d d hd (twoEdgeLengths l k) hk_mono hk_pos hk_le
            (twoEdgeProb u₁ qr) hk_pos_nat (hball hdist)
          change thetaTwo d l k u₁ qr = 0 at h0
          linarith
        have hp1_lt_p2_sub : (u₁ : ℝ) < (u₂ : ℝ) := hp₁_lt_p₂
        have hstrict := qc_strictAnti d hd hl hlk hp₁_pos hp1_lt_p2_sub hqc1_pos
        linarith
      rwa [hL_eq] at hlim
  exact (continuousAt_of_tendsto_nhdsLT_and_nhdsGT hleft hright).continuousWithinAt

end StrictMonotonicity

end Papers.arxiv_2510_03922
