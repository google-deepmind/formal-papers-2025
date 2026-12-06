module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaetano Agazzotti, Jean-Philippe Aguilar,
   "Fast and explicit European option pricing under tempered stable processes", arXiv:2510.01211
   (v1), https://arxiv.org/abs/2510.01211. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01211.BilateralGammaSeries

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Bilateral Gamma ATM Connection Identity (Appendix C) and Source Discrepancy Witnesses

Formalization of Appendix C (`sections/10_appendix.tex`, lines 343–399) and compiled source
counterexample / joint-domain witnesses for Section 5.3 (`sections/6_particular_cases.tex`) of
Agazzotti and Aguilar (`arXiv:2510.01211v1`) under standard Lean axioms:

- **Appendix C**: Gamma reciprocal-ratio identity
  `Gamma_neg_div_Gamma_one_sub_eq_neg_inv`, Küchler–Tappe ATM connection identity
  `kuchlerTappe_atm_cn_eq_one_sub_bgHyperH` for $0 < \lambda_- < \lambda_+$, and time-$T$
  bridge `bgCNPrice_atm_eq_kuchlerTappe`.
- **Compiled source discrepancy witnesses**: disproofs `bgCNPrice_ne_source_omitted_T_coeff` and
  `bgEURPrice_atm_ne_source_omitted_T_zeta`, resonant breakdown witnesses
  `bgCNPrice_resonant_alpha_pos_T_eq_one` and `bgCNPrice_resonant_two_alpha_under_T_eq_one`, and
  Appendix C sign/reciprocal counterexample `Gamma_neg_div_Gamma_one_sub_ne_neg`.
- **Joint domain witness**: `bg_series_joint_domain_witness`.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_01211

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory Real Topology

/-! ### Part 1: Appendix C (Küchler–Tappe ATM Identity) -/

/-- Exact Gamma reciprocal-ratio identity $\Gamma(-\alpha_+) / \Gamma(1 - \alpha_+) =
-1 / \alpha_+$ whenever $\alpha_+ \ne 0$ and $\alpha_+ \notin \mathbb{N}_{\ge 1}$ (correcting
the typo $-\alpha_+$ on line 385 of `sections/10_appendix.tex`). -/
theorem Gamma_neg_div_Gamma_one_sub_eq_neg_inv {αPos : ℝ} (hα : αPos ≠ 0)
    (hα_nr : ∀ m : ℕ, 1 ≤ m → αPos ≠ m) :
    Real.Gamma (-αPos) / Real.Gamma (1 - αPos) = -1 / αPos := by
  have hG1 : Real.Gamma (1 - αPos) ≠ 0 := by
    rw [ne_eq, Real.Gamma_eq_zero_iff]; rintro ⟨m, hm⟩
    exact hα_nr (m + 1) (by omega) (by push_cast; linarith)
  have hrec := Real.Gamma_add_one (neg_ne_zero.mpr hα)
  rw [show -αPos + 1 = 1 - αPos by ring] at hrec
  have hGn : Real.Gamma (-αPos) ≠ 0 := fun h ↦ hG1 (by rw [hrec, h, mul_zero])
  rw [hrec]; field_simp [hα, hG1, hGn]

private lemma ordinaryHypergeometric_zero_right (a c x : ℝ) :
    ordinaryHypergeometric a 0 c x = 1 := by
  rw [ordinaryHypergeometric_eq_tsum]; dsimp only
  rw [tsum_eq_single 0]
  · simp
  · intro n hn; simp [ascPochhammer_ne_zero_eval_zero ℝ hn]

private lemma ordinaryHypergeometric_eq_one_sub_rpow_neg {a c x : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hx : |x| < 1) :
    ordinaryHypergeometric a c c x = (1 - x) ^ (-a) := by
  rw [Real.ordinaryHypergeometric_euler_transform a c hc hx, sub_self,
    ordinaryHypergeometric_zero_right, mul_one, show c - a - c = -a by ring]

private lemma kuchlerTappe_atm_cn_eq_one_sub_bgHyperH_of_nr {αPos lamPos αNeg lamNeg : ℝ}
    (hαPos : 0 < αPos) (hαNeg : 0 < αNeg) (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg)
    (hlam : lamNeg < lamPos) (hα_nr : ∀ m : ℕ, 1 ≤ m → αPos ≠ m) :
    (lamPos ^ αPos * lamNeg ^ αNeg * Real.Gamma (αPos + αNeg) /
        (Real.Gamma αPos * Real.Gamma (1 + αNeg) * lamPos ^ (αPos + αNeg))) *
      ordinaryHypergeometric (αPos + αNeg) αNeg (1 + αNeg) (-(lamNeg / lamPos)) =
      1 - bgHyperH αPos lamPos αNeg lamNeg 1 lamPos := by
  let Lam : ℝ := lamNeg / lamPos
  have hLam0 : 0 < Lam := div_pos hlamNeg hlamPos
  have hLam1 : Lam < 1 := (div_lt_one hlamPos).mpr hlam
  have h1Lam : 0 < 1 + Lam := by linarith
  have h1mLam : (-Lam - 1 : ℝ) ≠ 0 := by linarith
  have hc1 : ∀ n : ℕ, (1 + αNeg) + n ≠ 0 := fun n h ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hcab : ∀ k : ℤ, (1 + αNeg) - αNeg - (1 - αPos) ≠ k := fun k h ↦ by
    have hk' : αPos = (k : ℝ) := by linarith
    rcases le_or_gt k 0 with hle | hgt
    · linarith [show (k : ℝ) ≤ 0 by exact_mod_cast hle]
    · lift k to ℕ using hgt.le with m hm; exact hα_nr m (by omega) (by simpa [← hm] using hk')
  have hx_pf : ordinaryHypergeometric (αPos + αNeg) αNeg (1 + αNeg) (-Lam) =
      (1 + Lam) ^ (-αNeg) *
        ordinaryHypergeometric αNeg (1 - αPos) (1 + αNeg) (Lam / (1 + Lam)) := by
    rw [ordinaryHypergeometric_symm,
      Real.ordinaryHypergeometric_pfaff_transform αNeg (αPos + αNeg) hc1
        (by linarith) (by linarith),
      show 1 - (-Lam) = 1 + Lam by ring, show (1 + αNeg) - (αPos + αNeg) = 1 - αPos by ring,
      show (-Lam) / (-Lam - 1) = Lam / (1 + Lam) by field_simp [h1Lam.ne', h1mLam]; ring]
  have hconn := Real.ordinaryHypergeometric_connection_one_sub hc1 hcab
    (x := Lam / (1 + Lam)) ⟨div_pos hLam0 h1Lam, (div_lt_one h1Lam).mpr (by linarith)⟩
  have h1mx : 1 - Lam / (1 + Lam) = (1 + Lam)⁻¹ := by field_simp [h1Lam.ne']; ring
  have hc_1m : ∀ n : ℕ, (1 - αPos) + n ≠ 0 := fun n h ↦
    hα_nr (n + 1) (by omega) (by push_cast; linarith)
  have hhg1 : ordinaryHypergeometric αNeg (1 - αPos) (αNeg + (1 - αPos) - (1 + αNeg) + 1)
      (1 - Lam / (1 + Lam)) = (Lam / (1 + Lam)) ^ (-αNeg) := by
    rw [show αNeg + (1 - αPos) - (1 + αNeg) + 1 = 1 - αPos by ring, h1mx,
      ordinaryHypergeometric_eq_one_sub_rpow_neg hc_1m (by
        rw [abs_of_pos (inv_pos.mpr h1Lam), inv_lt_one_iff₀]; right; linarith),
      show 1 - (1 + Lam)⁻¹ = Lam / (1 + Lam) by field_simp [h1Lam.ne']; ring]
  have hpow1 : Lam ^ αNeg * (1 + Lam) ^ (-αNeg) * (Lam / (1 + Lam)) ^ (-αNeg) = 1 := by
    rw [Real.div_rpow hLam0.le h1Lam.le, Real.rpow_neg hLam0.le, Real.rpow_neg h1Lam.le]
    field_simp [(Real.rpow_pos_of_pos hLam0 _).ne', (Real.rpow_pos_of_pos h1Lam _).ne']
  have hpow2 : lamPos ^ αPos * lamNeg ^ αNeg / lamPos ^ (αPos + αNeg) = Lam ^ αNeg := by
    rw [Real.rpow_add hlamPos, Real.div_rpow hlamNeg.le hlamPos.le]
    field_simp [(Real.rpow_pos_of_pos hlamPos _).ne']
  have hpow3 : Lam ^ αNeg * ((1 + Lam) ^ (-αNeg) * (1 + Lam)⁻¹ ^ αPos) =
      lamPos ^ αPos * lamNeg ^ αNeg / (lamPos + lamNeg) ^ (αPos + αNeg) := by
    have h1L_eq : 1 + Lam = (lamPos + lamNeg) / lamPos := by dsimp [Lam]; field_simp [hlamPos.ne']
    rw [Real.inv_rpow h1Lam.le, ← Real.rpow_neg h1Lam.le, ← Real.rpow_add h1Lam, h1L_eq,
      show Lam ^ αNeg = lamNeg ^ αNeg / lamPos ^ αNeg from Real.div_rpow hlamNeg.le hlamPos.le αNeg,
      show -αNeg + -αPos = -(αPos + αNeg) by ring,
      Real.rpow_neg (div_pos (add_pos hlamPos hlamNeg) hlamPos).le,
      Real.div_rpow (add_pos hlamPos hlamNeg).le hlamPos.le, inv_div, Real.rpow_add hlamPos]
    field_simp [(Real.rpow_pos_of_pos hlamPos _).ne',
      (Real.rpow_pos_of_pos (add_pos hlamPos hlamNeg) _).ne']
  have hGa_pos : Real.Gamma αPos ≠ 0 := (Real.Gamma_pos_of_pos hαPos).ne'
  have hGb_pos : Real.Gamma αNeg ≠ 0 := (Real.Gamma_pos_of_pos hαNeg).ne'
  have hGab_pos : Real.Gamma (αPos + αNeg) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hαPos hαNeg)).ne'
  have hG1a : Real.Gamma (1 + αPos) = αPos * Real.Gamma αPos := by
    rw [add_comm, Real.Gamma_add_one hαPos.ne']
  have hG1b : Real.Gamma (1 + αNeg) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGneg := Gamma_neg_div_Gamma_one_sub_eq_neg_inv hαPos.ne' hα_nr
  let P := Lam ^ αNeg * (Real.Gamma (αPos + αNeg) / (Real.Gamma αPos * Real.Gamma (1 + αNeg)))
  rw [show lamPos ^ αPos * lamNeg ^ αNeg * Real.Gamma (αPos + αNeg) /
        (Real.Gamma αPos * Real.Gamma (1 + αNeg) * lamPos ^ (αPos + αNeg)) = P by
        dsimp [P]; rw [← hpow2]; ring,
    show lamNeg / lamPos = Lam from rfl, hx_pf, hconn, hhg1, h1mx,
    show 1 + αNeg - αNeg - (1 - αPos) = αPos by ring,
    show 1 + αNeg - αNeg = 1 by ring, show 1 + αNeg - (1 - αPos) = αPos + αNeg by ring,
    show αNeg + (1 - αPos) - (1 + αNeg) = -αPos by ring, Real.Gamma_one, one_mul,
    ordinaryHypergeometric_symm 1 (αPos + αNeg) (αPos + 1) (1 + Lam)⁻¹]
  have harg : (1 + Lam)⁻¹ = lamPos / bgLamUnder lamPos lamNeg := by
    dsimp [Lam]; rw [bgLamUnder_def]; field_simp [hlamPos.ne', (add_pos hlamPos hlamNeg).ne']
  rw [bgHyperH_def, ← harg]
  simp only [mul_one, bgAlphaUnder_def, show 2 * ((αPos + αNeg) / 2) = αPos + αNeg by ring,
    show αPos + 1 = 1 + αPos by ring]
  let H := ordinaryHypergeometric (αPos + αNeg) 1 (1 + αPos) (1 + Lam)⁻¹
  have hterm1 : P * ((1 + Lam) ^ (-αNeg) * ((Real.Gamma (1 + αNeg) * Real.Gamma αPos /
      Real.Gamma (αPos + αNeg)) * (Lam / (1 + Lam)) ^ (-αNeg))) = 1 := by
    have hdiv : P * (Real.Gamma (1 + αNeg) * Real.Gamma αPos / Real.Gamma (αPos + αNeg)) =
        Lam ^ αNeg := by dsimp only [P]; field_simp [hGab_pos, hG1b, hGa_pos]
    linear_combination (1 + Lam) ^ (-αNeg) * (Lam / (1 + Lam)) ^ (-αNeg) * hdiv + hpow1
  have hterm2 : P * ((1 + Lam) ^ (-αNeg) * ((1 + Lam)⁻¹ ^ αPos *
      (Real.Gamma (1 + αNeg) * Real.Gamma (-αPos) / (Real.Gamma αNeg * Real.Gamma (1 - αPos))) *
      H)) = -(lamPos ^ αPos * lamNeg ^ αNeg * Real.Gamma (αPos + αNeg) /
        (bgLamUnder lamPos lamNeg ^ (αPos + αNeg) * Real.Gamma (1 + αPos) * Real.Gamma αNeg) *
        H) := by
    have hP : P * ((1 + Lam) ^ (-αNeg) * ((1 + Lam)⁻¹ ^ αPos *
        (Real.Gamma (1 + αNeg) * Real.Gamma (-αPos) /
          (Real.Gamma αNeg * Real.Gamma (1 - αPos))))) =
        -(lamPos ^ αPos * lamNeg ^ αNeg * Real.Gamma (αPos + αNeg) /
          (bgLamUnder lamPos lamNeg ^ (αPos + αNeg) * Real.Gamma (1 + αPos) *
            Real.Gamma αNeg)) := by
      rw [bgLamUnder_def]
      calc _ = (Lam ^ αNeg * ((1 + Lam) ^ (-αNeg) * (1 + Lam)⁻¹ ^ αPos)) *
              (Real.Gamma (-αPos) / Real.Gamma (1 - αPos)) *
              (Real.Gamma (1 + αNeg) / Real.Gamma (1 + αNeg)) *
              (Real.Gamma (αPos + αNeg) / (Real.Gamma αPos * Real.Gamma αNeg)) := by
            dsimp only [P]; ring
        _ = _ := by
            rw [hpow3, hGneg, div_self hG1b, mul_one, hG1a]
            field_simp [hαPos.ne', hGa_pos, hGb_pos]
    linear_combination H * hP
  rw [mul_add, mul_add, hterm1, hterm2, sub_eq_add_neg]

private lemma continuous_ascPochhammer_eval (n : ℕ) :
    Continuous fun x : ℝ ↦ (ascPochhammer ℝ n).eval x := by
  induction n with
  | zero => simp only [ascPochhammer_zero, Polynomial.eval_one]; exact continuous_const
  | succ n ih =>
    simp_rw [ascPochhammer_succ_eval]; exact ih.mul (continuous_id.add continuous_const)

private lemma ascPochhammer_eval_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (n : ℕ) :
    0 ≤ (ascPochhammer ℝ n).eval x ∧ (ascPochhammer ℝ n).eval x ≤ (ascPochhammer ℝ n).eval y := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [ascPochhammer_succ_eval]
    have hxn : 0 ≤ x + n := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨mul_nonneg ih.1 hxn, mul_le_mul ih.2 (by linarith) hxn (ih.1.trans ih.2)⟩

private lemma continuousAt_ordinaryHypergeometric_linear {αPos αNeg b c₁ c₂ z : ℝ}
    (hαPos : 0 < αPos) (hαNeg : 0 < αNeg) (hb : 0 < b) (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (hz : |z| < 1) :
    ContinuousAt (fun u : ℝ ↦ ordinaryHypergeometric (u + αNeg) b (c₁ + c₂ * u) z) αPos := by
  have hsum : Summable fun n : ℕ ↦
      ordinaryHypergeometricCoefficient (αPos + 1 + αNeg) b (c₁ + c₂ * (αPos / 2)) n * |z| ^ n :=
    (hasSum_ordinaryHypergeometric (αPos + 1 + αNeg) b (c₁ + c₂ * (αPos / 2))
      (by rw [Real.norm_eq_abs, abs_abs]; exact hz)).summable
  rw [show (fun u : ℝ ↦ ordinaryHypergeometric (u + αNeg) b (c₁ + c₂ * u) z) = fun u ↦ ∑' n : ℕ,
      ordinaryHypergeometricCoefficient (u + αNeg) b (c₁ + c₂ * u) n * z ^ n from funext fun u ↦
    (hasSum_ordinaryHypergeometric _ _ _ (by rw [Real.norm_eq_abs]; exact hz)).tsum_eq.symm]
  refine tendsto_tsum_of_dominated_convergence hsum (fun n ↦ ContinuousAt.tendsto ?_) ?_
  · have hp1 : ContinuousAt (fun u : ℝ ↦ (ascPochhammer ℝ n).eval (u + αNeg)) αPos :=
      (continuous_ascPochhammer_eval n).continuousAt.comp ((continuousAt_id' αPos).add_const αNeg)
    have hp2 : ContinuousAt (fun u : ℝ ↦ (ascPochhammer ℝ n).eval (c₁ + c₂ * u)) αPos :=
      (continuous_ascPochhammer_eval n).continuousAt.comp
        (((continuousAt_id' αPos).const_mul c₂).const_add c₁)
    exact (((hp1.const_mul (n.factorial : ℝ)⁻¹).mul_const ((ascPochhammer ℝ n).eval b)).mul
      (hp2.inv₀ (ascPochhammer_pos n (c₁ + c₂ * αPos) (by nlinarith)).ne')).mul_const (z ^ n)
  · filter_upwards [Icc_mem_nhds (by linarith : αPos / 2 < αPos) (by linarith : αPos < αPos + 1)]
      with u hu n
    have hnum := ascPochhammer_eval_mono (by linarith [hu.1] : 0 ≤ u + αNeg)
      (by linarith [hu.2] : u + αNeg ≤ αPos + 1 + αNeg) n
    have hdp := ascPochhammer_pos n (c₁ + c₂ * (αPos / 2)) (by nlinarith)
    have hd := ascPochhammer_eval_mono (by nlinarith : 0 ≤ c₁ + c₂ * (αPos / 2))
      (by nlinarith [hu.1] : c₁ + c₂ * (αPos / 2) ≤ c₁ + c₂ * u) n
    have hiv : 0 ≤ ((ascPochhammer ℝ n).eval (c₁ + c₂ * u))⁻¹ := inv_nonneg.mpr (hdp.le.trans hd.2)
    have hpb : 0 ≤ (ascPochhammer ℝ n).eval b := (ascPochhammer_pos n b hb).le
    have hfc : 0 ≤ (n.factorial : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    rw [Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hfc hnum.1) hpb) hiv)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hnum.2 hfc) hpb) (inv_anti₀ hdp hd.2) hiv
      (mul_nonneg (mul_nonneg hfc (hnum.1.trans hnum.2)) hpb)) (pow_nonneg (abs_nonneg z) n)

/-- **Appendix C**: equivalence of Küchler–Tappe's ATM
cash-or-nothing formula (at $T = 1$, $r = q = 0$, $0 < \lambda_- < \lambda_+$) with
$1 - h(\lambda_+)$ via Pfaff's transform, Gauss's $z \mapsto 1 - z$ connection, and series
continuity. -/
theorem kuchlerTappe_atm_cn_eq_one_sub_bgHyperH {αPos lamPos αNeg lamNeg : ℝ}
    (hαPos : 0 < αPos) (hαNeg : 0 < αNeg) (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg)
    (hlam : lamNeg < lamPos) :
    (lamPos ^ αPos * lamNeg ^ αNeg * Real.Gamma (αPos + αNeg) /
        (Real.Gamma αPos * Real.Gamma (1 + αNeg) * lamPos ^ (αPos + αNeg))) *
      ordinaryHypergeometric (αPos + αNeg) αNeg (1 + αNeg) (-(lamNeg / lamPos)) =
      1 - bgHyperH αPos lamPos αNeg lamNeg 1 lamPos := by
  let αSeq : ℕ → ℝ := fun k ↦ αPos + 1 / ((k : ℝ) + 2)
  let L : ℝ → ℝ := fun u ↦ (lamPos ^ u * lamNeg ^ αNeg * Real.Gamma (u + αNeg) /
      (Real.Gamma u * Real.Gamma (1 + αNeg) * lamPos ^ (u + αNeg))) *
    ordinaryHypergeometric (u + αNeg) αNeg (1 + αNeg) (-(lamNeg / lamPos))
  let R : ℝ → ℝ := fun u ↦ 1 - bgHyperH u lamPos αNeg lamNeg 1 lamPos
  have hinv_lim : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    ((tendsto_add_atTop_iff_nat 1).mpr tendsto_one_div_add_atTop_nhds_zero_nat).congr fun k ↦ by
      push_cast; ring
  have hαSeq_lim : Tendsto αSeq atTop (𝓝 αPos) := by
    rw [show αPos = αPos + 0 from (add_zero αPos).symm]; exact tendsto_const_nhds.add hinv_lim
  have hev_nr : ∀ᶠ k in atTop, ∀ m : ℕ, 1 ≤ m → αSeq k ≠ m := by
    filter_upwards [hinv_lim (Iio_mem_nhds (sub_pos.mpr (Nat.lt_floor_add_one αPos)))]
      with k hlt m _ hm
    change 1 / ((k : ℝ) + 2) < (Nat.floor αPos : ℝ) + 1 - αPos at hlt
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    have hfl := Nat.floor_le hαPos.le; dsimp only [αSeq] at hm
    have h1 : Nat.floor αPos < m := (Nat.cast_lt (α := ℝ)).mp (by linarith)
    have h2 : m < Nat.floor αPos + 1 :=
      (Nat.cast_lt (α := ℝ)).mp (by push_cast; linarith)
    omega
  have hg_pos : ∀ {x : ℝ}, 0 < x → ContinuousAt Real.Gamma x := fun hx ↦
    (Real.differentiableAt_Gamma fun m h ↦
      by linarith [hx, Nat.cast_nonneg (α := ℝ) m]).continuousAt
  have h1 : ContinuousAt (fun u : ℝ ↦ lamPos ^ u) αPos := Real.continuousAt_const_rpow hlamPos.ne'
  have h2 : ContinuousAt (fun u : ℝ ↦ Real.Gamma (u + αNeg)) αPos :=
    (hg_pos (add_pos hαPos hαNeg)).comp_of_eq ((continuousAt_id' αPos).add_const αNeg) rfl
  have hL_cont : ContinuousAt L αPos := by
    have h4 : ContinuousAt (fun u : ℝ ↦ lamPos ^ (u + αNeg)) αPos :=
      (Real.continuous_const_rpow hlamPos.ne').continuousAt.comp
        ((continuousAt_id' αPos).add_const αNeg)
    have hden_ne : Real.Gamma αPos * Real.Gamma (1 + αNeg) * lamPos ^ (αPos + αNeg) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Real.Gamma_pos_of_pos hαPos).ne'
        (Real.Gamma_pos_of_pos (add_pos one_pos hαNeg)).ne') (Real.rpow_pos_of_pos hlamPos _).ne'
    have hpre := ((h1.mul_const (lamNeg ^ αNeg)).mul h2).div₀
      (((hg_pos hαPos).mul_const (Real.Gamma (1 + αNeg))).mul h4) hden_ne
    have hhg := continuousAt_ordinaryHypergeometric_linear (c₁ := 1 + αNeg) (c₂ := 0)
      (z := -(lamNeg / lamPos)) hαPos hαNeg hαNeg (add_pos one_pos hαNeg) le_rfl (by
        rw [abs_neg, abs_of_pos (div_pos hlamNeg hlamPos), div_lt_one hlamPos]; exact hlam)
    simp only [zero_mul, add_zero] at hhg; exact hpre.mul hhg
  have hR_cont : ContinuousAt R αPos := by
    have hR_eq : R = fun u : ℝ ↦ 1 - (lamPos ^ u * lamNeg ^ αNeg * Real.Gamma (u + αNeg) /
          ((lamPos + lamNeg) ^ (u + αNeg) * Real.Gamma (1 + u) * Real.Gamma αNeg)) *
        ordinaryHypergeometric (u + αNeg) 1 (1 + u) (lamPos / (lamPos + lamNeg)) := by
      ext u; simp only [R, bgHyperH_def, mul_one, bgAlphaUnder_def, bgLamUnder_def,
        show 2 * ((u + αNeg) / 2) = u + αNeg by ring]
    rw [hR_eq]
    have h3' : ContinuousAt (fun u : ℝ ↦ (lamPos + lamNeg) ^ (u + αNeg)) αPos :=
      (Real.continuous_const_rpow (add_pos hlamPos hlamNeg).ne').continuousAt.comp
        ((continuousAt_id' αPos).add_const αNeg)
    have h4' : ContinuousAt (fun u : ℝ ↦ Real.Gamma (1 + u)) αPos :=
      (hg_pos (add_pos one_pos hαPos)).comp ((continuousAt_id' αPos).const_add 1)
    have hden_ne' :
        (lamPos + lamNeg) ^ (αPos + αNeg) * Real.Gamma (1 + αPos) * Real.Gamma αNeg ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos (add_pos hlamPos hlamNeg) _).ne'
        (Real.Gamma_pos_of_pos (add_pos one_pos hαPos)).ne') (Real.Gamma_pos_of_pos hαNeg).ne'
    have hpre' := ((h1.mul_const (lamNeg ^ αNeg)).mul h2).div₀
      ((h3'.mul h4').mul_const (Real.Gamma αNeg)) hden_ne'
    have hhg' := continuousAt_ordinaryHypergeometric_linear (c₁ := 1) (c₂ := 1)
      (z := lamPos / (lamPos + lamNeg)) hαPos hαNeg one_pos one_pos zero_le_one (by
        rw [abs_of_pos (div_pos hlamPos (add_pos hlamPos hlamNeg)),
          div_lt_one (add_pos hlamPos hlamNeg)]; linarith)
    simp only [one_mul] at hhg'; exact continuousAt_const.sub (hpre'.mul hhg')
  refine tendsto_nhds_unique_of_eventuallyEq (hL_cont.tendsto.comp hαSeq_lim)
    (hR_cont.tendsto.comp hαSeq_lim) ?_
  filter_upwards [hev_nr] with k hnr
  exact kuchlerTappe_atm_cn_eq_one_sub_bgHyperH_of_nr
    (by dsimp only [αSeq]; positivity) hαNeg hlamPos hlamNeg hlam hnr

/-- Time-$T$ ATM cash-or-nothing bridge to Küchler–Tappe's formula at $r = q = 0$ and $k = 0$
when $\lambda_- < \lambda_+$. -/
theorem bgCNPrice_atm_eq_kuchlerTappe {S₀ K αPos lamPos αNeg lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hlamPos : 1 < lamPos)
    (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg) (hT : 0 < T) (hlam : lamNeg < lamPos)
    (hk : logForwardMoneyness S₀ K 0 0 (bgCompensator αPos lamPos αNeg lamNeg) T = 0) :
    bgCNPrice S₀ K 0 0 αPos lamPos αNeg lamNeg T =
      (lamPos ^ (αPos * T) * lamNeg ^ (αNeg * T) * Real.Gamma (αPos * T + αNeg * T) /
          (Real.Gamma (αPos * T) * Real.Gamma (1 + αNeg * T) *
            lamPos ^ (αPos * T + αNeg * T))) *
        ordinaryHypergeometric (αPos * T + αNeg * T) (αNeg * T) (1 + αNeg * T)
          (-(lamNeg / lamPos)) := by
  rw [bgCNPrice_atm hS₀ hK hαPos hlamPos hαNeg hlamNeg hT hk, ← bgHyperH_mul_time,
    ← kuchlerTappe_atm_cn_eq_one_sub_bgHyperH (mul_pos hαPos hT) (mul_pos hαNeg hT)
      (zero_lt_one.trans hlamPos) hlamNeg hlam]; simp

/-! ### Part 2: Compiled Source Discrepancy Disproofs and Joint Domain Non-Vacuity -/

private lemma bgCompensator_half_two_half_one : bgCompensator (1 / 2) 2 (1 / 2) 1 = 0 := by
  rw [bgCompensator_def, ← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num

private lemma bgCompensator_half_three_half_one_pos :
    0 < bgCompensator (1 / 2) 3 (1 / 2) 1 := by
  rw [bgCompensator_def, ← Real.mul_rpow (by norm_num) (by norm_num),
    show (3 / (3 - 1 : ℝ)) * (1 / (1 + 1)) = 3 / 4 by norm_num]
  exact neg_pos.mpr (Real.log_neg (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)))

private lemma bg_half_nr :
    (∀ m : ℕ, 1 ≤ m → (1 / 2 : ℝ) * (1 / 2) ≠ m) ∧
      (∀ m : ℕ, 1 ≤ m → 2 * bgAlphaUnder (1 / 2) (1 / 2) * (1 / 2) ≠ m) :=
  ⟨fun m hm h ↦ by have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm; linarith,
   fun m hm h ↦ by
     have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm; rw [bgAlphaUnder_def] at h; linarith⟩

/-- Counterexample refuting the omitted $T$ in $x_2^{-n - 2\underline{\alpha}}$ of
`\eqref{eq:bg-series-coefficients}` (line 185 of `sections/6_particular_cases.tex`,
`arXiv:2510.01211v1`) at $\alpha_+ = \alpha_- = 1/2$, $\lambda_+ = 2$, $\lambda_- = 1$, $T = 1/2$,
$S_0 = 1/10$, $K = 1$, $r = q = 0$. -/
theorem bgCNPrice_ne_source_omitted_T_coeff :
    let k := logForwardMoneyness (1 / 10) 1 0 0 (bgCompensator (1 / 2) 2 (1 / 2) 1) (1 / 2)
    bgCNPrice (1 / 10) 1 0 0 (1 / 2) 2 (1 / 2) 1 (1 / 2) ≠
      Real.exp (-(0 : ℝ) * (1 / 2)) * (1 - bgHyperH (1 / 2) 2 (1 / 2) 1 (1 / 2) 2 -
        bgMultiplier (1 / 2) 2 (1 / 2) 1 (1 / 2) * ∑' n : ℕ, (-1 : ℝ) ^ n / (n.factorial : ℝ) *
          (Real.Gamma (1 - 2 * bgAlphaUnder (1 / 2) (1 / 2) * (1 / 2) - n) *
              Real.Gamma ((1 / 2) * (1 / 2) + n) *
              bgLamUnder 2 1 ^ ((n : ℝ) + bgAlphaUnder (1 / 2) (1 / 2) * (1 / 2)) *
              (2 : ℝ) ^ (-(n : ℝ) - 2 * bgAlphaUnder (1 / 2) (1 / 2)) *
              Real.analyticLowerGamma
                ((n : ℝ) + 2 * bgAlphaUnder (1 / 2) (1 / 2) * (1 / 2)) (-k * 2) +
            bgCoeffTwo (1 / 2) (1 / 2) 2 1 (1 / 2) k 2 n)) := by
  intro k heq
  let m := bgMultiplier (1 / 2) 2 (1 / 2) 1 (1 / 2); let aU := bgAlphaUnder (1 / 2) (1 / 2)
  have hk : k < 0 := by
    dsimp only [k]; rw [logForwardMoneyness_def, bgCompensator_half_two_half_one]
    simpa using Real.log_neg (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num)
  have htrue := bgCNPrice_eq_tsum (r := 0) (q := 0) (by norm_num : (0 : ℝ) < 1 / 10)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2)
    hk bg_half_nr.1 bg_half_nr.2
  have hhs1 := hasSum_integral_Ioc_bgCoeffOne (k := k) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 2) hk
  have hhs2 := hasSum_integral_Ioc_bgCoeffTwo (k := k) (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1) hk bg_half_nr.1 bg_half_nr.2
  have hlu : (0 : ℝ) < bgLamUnder 2 1 := by rw [bgLamUnder_def]; norm_num
  have hm_pos : 0 < m := by
    dsimp [m]; rw [bgMultiplier_def, bgAlphaUnder_def, bgLamUnder_def]; norm_num
    have := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 4)
    have := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 4); positivity
  have hs1 : Summable (fun n : ℕ ↦ (-1 : ℝ) ^ n / (n.factorial : ℝ) *
      bgCoeffOne (1 / 2) (1 / 2) 2 1 (1 / 2) k 2 n) :=
    (hhs1.summable.mul_left m⁻¹).congr fun n ↦ by
      dsimp only [m]; rw [← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
  have hs2 : Summable (fun n : ℕ ↦ (-1 : ℝ) ^ n / (n.factorial : ℝ) *
      bgCoeffTwo (1 / 2) (1 / 2) 2 1 (1 / 2) k 2 n) :=
    (hhs2.summable.mul_left m⁻¹).congr fun n ↦ by
      dsimp only [m]; rw [← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
  let S1 := ∑' n : ℕ, (-1 : ℝ) ^ n / (n.factorial : ℝ) *
    bgCoeffOne (1 / 2) (1 / 2) 2 1 (1 / 2) k 2 n
  let S2 := ∑' n : ℕ, (-1 : ℝ) ^ n / (n.factorial : ℝ) *
    bgCoeffTwo (1 / 2) (1 / 2) 2 1 (1 / 2) k 2 n
  let fac : ℝ := (2 : ℝ) ^ (2 * aU * (1 / 2 - 1))
  have hsplit_true : (∑' n : ℕ, (-1 : ℝ) ^ n / (n.factorial : ℝ) *
      bgCoeff (1 / 2) (1 / 2) 2 1 (1 / 2) k 2 n) = S1 + S2 := by
    simp only [bgCoeff_def, mul_add]; exact hs1.tsum_add hs2
  have hsplit_err : (∑' n : ℕ, (-1 : ℝ) ^ n / (n.factorial : ℝ) *
      (Real.Gamma (1 - 2 * aU * (1 / 2) - n) * Real.Gamma ((1 / 2) * (1 / 2) + n) *
        bgLamUnder 2 1 ^ ((n : ℝ) + aU * (1 / 2)) * (2 : ℝ) ^ (-(n : ℝ) - 2 * aU) *
        Real.analyticLowerGamma ((n : ℝ) + 2 * aU * (1 / 2)) (-k * 2) +
      bgCoeffTwo (1 / 2) (1 / 2) 2 1 (1 / 2) k 2 n)) = fac * S1 + S2 := by
    have hterm : ∀ n : ℕ, (-1 : ℝ) ^ n / (n.factorial : ℝ) *
        (Real.Gamma (1 - 2 * aU * (1 / 2) - n) * Real.Gamma ((1 / 2) * (1 / 2) + n) *
          bgLamUnder 2 1 ^ ((n : ℝ) + aU * (1 / 2)) * (2 : ℝ) ^ (-(n : ℝ) - 2 * aU) *
          Real.analyticLowerGamma ((n : ℝ) + 2 * aU * (1 / 2)) (-k * 2)) =
        fac * ((-1 : ℝ) ^ n / (n.factorial : ℝ) *
          bgCoeffOne (1 / 2) (1 / 2) 2 1 (1 / 2) k 2 n) := fun n ↦ by
      rw [bgCoeffOne_def, show (2 : ℝ) ^ (-(n : ℝ) - 2 * aU) =
          fac * (2 : ℝ) ^ (-(n : ℝ) - 2 * aU * (1 / 2)) by
        dsimp only [fac, aU]; rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring]
      ring
    simp_rw [mul_add, hterm]; rw [(hs1.mul_left fac).tsum_add hs2, tsum_mul_left]
  rw [htrue, hsplit_true] at heq
  change _ = Real.exp (-(0 : ℝ) * (1 / 2)) * (1 - bgHyperH (1 / 2) 2 (1 / 2) 1 (1 / 2) 2 -
    m * _) at heq
  rw [hsplit_err] at heq
  have hdiff : m * (fac - 1) * S1 = 0 := by
    have hsub := mul_left_cancel₀ (Real.exp_pos (-(0 : ℝ) * (1 / 2))).ne' heq; dsimp [m]; linarith
  have hfac_ne : fac - 1 ≠ 0 := sub_ne_zero.mpr (Real.rpow_lt_one_of_one_lt_of_neg
    (by norm_num : (1 : ℝ) < 2) (by dsimp [fac, aU]; rw [bgAlphaUnder_def]; norm_num)).ne
  have hS1_pos : 0 < m * S1 := by
    have hts1 := hhs1.tsum_eq; rw [tsum_mul_left] at hts1; rw [hts1]
    have h2u_eq : 2 * (aU * (1 / 2)) = 1 / 2 := by dsimp [aU]; rw [bgAlphaUnder_def]; norm_num
    have hC1 : 0 < m * Real.Gamma (1 - 2 * (aU * (1 / 2))) *
        Real.Gamma ((1 / 2) * (1 / 2)) * bgLamUnder 2 1 ^ (aU * (1 / 2)) := by
      rw [h2u_eq]
      have := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 2)
      have := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < (1 / 2) * (1 / 2)); positivity
    have hint_pos : 0 < ∫ x in Ioc 0 (-k), x ^ (2 * (aU * (1 / 2)) - 1) * Real.exp (-(2 * x)) *
        Real.kummerM ((1 / 2) * (1 / 2)) (2 * (aU * (1 / 2))) (bgLamUnder 2 1 * x) := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae]
      · refine lt_of_lt_of_le ?_ (measure_mono (subset_inter (fun x (hx : x ∈ Ioc 0 (-k)) ↦
          (mul_pos (mul_pos (Real.rpow_pos_of_pos hx.1 _) (Real.exp_pos _))
            (Real.kummerM_pos (by norm_num) (by rw [h2u_eq]; norm_num) _)).ne') Subset.rfl))
        rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_pos]; exact neg_pos.mpr hk
      · exact (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun x hx ↦
          mul_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.exp_nonneg _))
            (Real.kummerM_pos (by norm_num) (by rw [h2u_eq]; norm_num) _).le)
      · exact integrableOn_rpow_exp_mul_kummerM (by rw [h2u_eq]; norm_num)
          (by norm_num : (0 : ℝ) < 2) fun n h ↦ by linarith [Nat.cast_nonneg (α := ℝ) n, h2u_eq]
    exact mul_pos hC1 hint_pos
  exact mul_ne_zero hfac_ne hS1_pos.ne' (by linarith)

/-- Counterexample refuting the omitted $T$ in $e^{-\zeta_{\mathrm{BG}}}$ of Remark 8,
`\eqref{eq:atm-bg}` (line 369 of `sections/6_particular_cases.tex`, `arXiv:2510.01211v1`) at ATM
moneyness $k = 0$ with $\alpha_+ = \alpha_- = 1/2$, $\lambda_+ = 3$, $\lambda_- = 1$,
$T = 1/2$, $K = 1$, $r = q = 0$, $S_0 = e^{-\zeta_{\mathrm{BG}} T}$. -/
theorem bgEURPrice_atm_ne_source_omitted_T_zeta :
    let ζ := bgCompensator (1 / 2) 3 (1 / 2) 1
    let S₀ := Real.exp (-ζ * (1 / 2))
    bgEURPrice S₀ 1 0 0 (1 / 2) 3 (1 / 2) 1 (1 / 2) ≠
      1 * Real.exp (-(0 : ℝ) * (1 / 2)) * (Real.exp (-ζ) +
        bgHyperH (1 / 2) 3 (1 / 2) 1 (1 / 2) 3 -
        bgHyperH (1 / 2) 3 (1 / 2) 1 (1 / 2) (3 - 1) - 1) := by
  intro ζ S₀ heq
  have hζ := bgCompensator_half_three_half_one_pos
  have hk : logForwardMoneyness S₀ 1 0 0 ζ (1 / 2) = 0 := by
    rw [logForwardMoneyness_def]; dsimp only [S₀]; rw [div_one, Real.log_exp]; ring
  rw [bgEURPrice_atm (Real.exp_pos _) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hk] at heq
  have h1 := mul_left_cancel₀ (mul_ne_zero (by norm_num : (1 : ℝ) ≠ 0) (Real.exp_pos _).ne') heq
  have harg : -ζ * (1 / 2) = -ζ := Real.exp_injective (by linarith); linarith

private lemma bgCNPrice_lt_exp_mul_one_sub_bgHyperH {S₀ K r q αPos lamPos αNeg lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hlamPos : 1 < lamPos)
    (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg) (hT : 0 < T)
    (hk : logForwardMoneyness S₀ K r q (bgCompensator αPos lamPos αNeg lamNeg) T < 0) :
    bgCNPrice S₀ K r q αPos lamPos αNeg lamNeg T <
      Real.exp (-r * T) * (1 - bgHyperH αPos lamPos αNeg lamNeg T lamPos) := by
  let k := logForwardMoneyness S₀ K r q (bgCompensator αPos lamPos αNeg lamNeg) T
  have hA : 0 < αPos * T := mul_pos hαPos hT; have hB : 0 < αNeg * T := mul_pos hαNeg hT
  have hp0 : 0 < lamPos := zero_lt_one.trans hlamPos
  have hsplit := integral_Iio_bgDensity_split (k := k) hαPos hp0 hαNeg hlamNeg hT hk
  have hIoc_pos :
      0 < ∫ x in Ioc 0 (-k), tsDensity (αPos * T) 0 lamPos (αNeg * T) 0 lamNeg x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · refine lt_of_lt_of_le ?_ (measure_mono (subset_inter (fun x (hx : x ∈ Ioc 0 (-k)) ↦
        (tsDensity_zero_beta_pos hA hp0 hB hlamNeg hx.1).ne') Subset.rfl))
      rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_pos]; exact neg_pos.mpr hk
    · exact ae_of_all _ fun x ↦ tsDensity_nonneg hA le_rfl zero_lt_one hp0 hB le_rfl
        zero_lt_one hlamNeg x
    · exact (integrable_tsDensity hA le_rfl zero_lt_one hp0 hB le_rfl zero_lt_one
        hlamNeg).integrableOn
  rw [bgCNPrice_eq_integral_Ioi (r := r) (q := q) hS₀ hK hαPos hlamPos hαNeg hlamNeg hT]
  change Real.exp (-r * T) *
    ∫ x in Ioi (-k), tsDensity (αPos * T) 0 lamPos (αNeg * T) 0 lamNeg x < _
  have hlt : ∫ x in Ioi (-k), tsDensity (αPos * T) 0 lamPos (αNeg * T) 0 lamNeg x <
      1 - bgHyperH αPos lamPos αNeg lamNeg T lamPos := by linarith
  exact mul_lt_mul_of_pos_left hlt (Real.exp_pos _)

/-- Resonant breakdown witness at $\alpha_+ T = 1$: `bgMultiplier` vanishes via
$\Gamma(1 - \alpha_+ T) = \Gamma(0) = 0$ (and $c_0^{\mathrm{BG},(2)}$ hits the pole $\Gamma(0)$),
collapsing the literal series RHS of Proposition 5.2 to $e^{-r T}(1 - h(\lambda_+))$ strictly
above $C_{\mathrm{CN}}^{\mathrm{BG}}$. -/
theorem bgCNPrice_resonant_alpha_pos_T_eq_one :
    let k := logForwardMoneyness (1 / 10) 1 0 0 (bgCompensator 1 2 (1 / 2) 1) 1
    bgMultiplier 1 2 (1 / 2) 1 1 = 0 ∧
      bgCNPrice (1 / 10) 1 0 0 1 2 (1 / 2) 1 1 ≠
        Real.exp (-(0 : ℝ) * 1) * (1 - bgHyperH 1 2 (1 / 2) 1 1 2 -
          bgMultiplier 1 2 (1 / 2) 1 1 * ∑' n : ℕ, (-1 : ℝ) ^ n / (n.factorial : ℝ) *
            bgCoeff 1 (1 / 2) 2 1 1 k 2 n) := by
  intro k
  have hm0 : bgMultiplier 1 2 (1 / 2) 1 1 = 0 := by simp [bgMultiplier_def]
  refine ⟨hm0, fun heq ↦ ?_⟩
  have hcomp : bgCompensator 1 2 (1 / 2) 1 < 0 := by
    rw [bgCompensator_def]
    refine neg_lt_zero.mpr (Real.log_pos ?_)
    rw [show (2 / (2 - 1 : ℝ)) ^ (1 : ℝ) * (1 / (1 + 1 : ℝ)) ^ (1 / 2 : ℝ) =
        2 / Real.sqrt 2 by
      rw [Real.sqrt_eq_rpow, show (2 / (2 - 1 : ℝ)) ^ (1 : ℝ) = 2 by norm_num,
        show (1 / (1 + 1 : ℝ)) = 2⁻¹ by norm_num, Real.inv_rpow (by norm_num),
        div_eq_mul_inv]; ring,
      one_lt_div (Real.sqrt_pos.mpr (by norm_num)), Real.sqrt_lt' (by norm_num)]
    norm_num
  have hk : k < 0 := by
    dsimp only [k]; rw [logForwardMoneyness_def, div_one, mul_one]
    linarith [Real.log_neg (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (1 / 10 : ℝ) < 1)]
  have hlt := bgCNPrice_lt_exp_mul_one_sub_bgHyperH (r := 0) (q := 0)
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1) hk
  rw [hm0, zero_mul, sub_zero] at heq; linarith

/-- Resonant breakdown witness at $2 \underline{\alpha} T = 1$: every coefficient
$c_n^{\mathrm{BG}}$ collapses via the pole family $\Gamma(-n) = 0$ in `bgCoeffOne` and
`bgCoeffTwo`, collapsing the literal series RHS of Proposition 5.2 to $e^{-r T}(1 - h(\lambda_+))$
strictly above $C_{\mathrm{CN}}^{\mathrm{BG}}$. -/
theorem bgCNPrice_resonant_two_alpha_under_T_eq_one :
    let k := logForwardMoneyness (1 / 10) 1 0 0 (bgCompensator (1 / 2) 2 (1 / 2) 1) 1
    (∀ n : ℕ, bgCoeff (1 / 2) (1 / 2) 2 1 1 k 2 n = 0) ∧
      bgCNPrice (1 / 10) 1 0 0 (1 / 2) 2 (1 / 2) 1 1 ≠
        Real.exp (-(0 : ℝ) * 1) * (1 - bgHyperH (1 / 2) 2 (1 / 2) 1 1 2 -
          bgMultiplier (1 / 2) 2 (1 / 2) 1 1 * ∑' n : ℕ, (-1 : ℝ) ^ n / (n.factorial : ℝ) *
            bgCoeff (1 / 2) (1 / 2) 2 1 1 k 2 n) := by
  intro k
  have h0 : ∀ n : ℕ, bgCoeff (1 / 2) (1 / 2) 2 1 1 k 2 n = 0 := fun n ↦ by
    have h2u : 2 * bgAlphaUnder (1 / 2) (1 / 2) * 1 = 1 := by rw [bgAlphaUnder_def]; norm_num
    have hGn : Real.Gamma (-(n : ℝ)) = 0 := Real.Gamma_neg_nat_eq_zero n
    simp only [bgCoeff_def, bgCoeffOne_def, bgCoeffTwo_def, h2u]
    rw [show (1 : ℝ) - 1 - n = -(n : ℝ) by ring, hGn, zero_mul, zero_mul, zero_mul, zero_mul,
      zero_add, mul_zero, zero_mul, zero_mul, zero_mul]
  refine ⟨h0, fun heq ↦ ?_⟩
  have hk : k < 0 := by
    dsimp only [k]; rw [logForwardMoneyness_def, bgCompensator_half_two_half_one]
    simpa using Real.log_neg (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num)
  have hlt := bgCNPrice_lt_exp_mul_one_sub_bgHyperH (r := 0) (q := 0)
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1) hk
  simp_rw [h0, mul_zero, tsum_zero, mul_zero, sub_zero] at heq; linarith

/-- Counterexample refuting the printed identity $\Gamma(-\alpha_+) / \Gamma(1 - \alpha_+) =
-\alpha_+$ on line 385 of `sections/10_appendix.tex` (`arXiv:2510.01211v1`) at $\alpha_+ = 1/2$
($-2 \ne -1/2$). -/
theorem Gamma_neg_div_Gamma_one_sub_ne_neg :
    Real.Gamma (-(1 / 2 : ℝ)) / Real.Gamma (1 - (1 / 2 : ℝ)) ≠ -(1 / 2 : ℝ) := by
  have hnr : ∀ m : ℕ, 1 ≤ m → (1 / 2 : ℝ) ≠ m := fun m hm h ↦ by
    have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm; linarith
  rw [Gamma_neg_div_Gamma_one_sub_eq_neg_inv (by norm_num) hnr]; norm_num

/-- Joint intended-domain witness showing all hypotheses of Proposition 5.2 and Appendix C hold
simultaneously ($S_0 = 1/10$, $K = 1$, $r = q = 0$, $\alpha_\pm = 1/2$, $\lambda_+ = 2$,
$\lambda_- = 1$, $T = 1/2$). -/
theorem bg_series_joint_domain_witness :
    ∃ S₀ K r q αPos lamPos αNeg lamNeg T : ℝ,
      0 < S₀ ∧ 0 < K ∧ 0 < αPos ∧ 1 < lamPos ∧ 0 < αNeg ∧ 0 < lamNeg ∧ 0 < T ∧
        lamNeg < lamPos ∧
        logForwardMoneyness S₀ K r q (bgCompensator αPos lamPos αNeg lamNeg) T < 0 ∧
        (∀ m : ℕ, 1 ≤ m → αPos * T ≠ m) ∧
        (∀ m : ℕ, 1 ≤ m → 2 * bgAlphaUnder αPos αNeg * T ≠ m) ∧
        (∀ m : ℕ, 1 ≤ m → αPos ≠ m) := by
  refine ⟨1 / 10, 1, 0, 0, 1 / 2, 2, 1 / 2, 1, 1 / 2,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, bg_half_nr.1, bg_half_nr.2,
    fun m hm h ↦ by have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm; linarith⟩
  rw [logForwardMoneyness_def, bgCompensator_half_two_half_one]
  simpa using Real.log_neg (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num)

end Papers.arxiv_2510_01211

end
end
