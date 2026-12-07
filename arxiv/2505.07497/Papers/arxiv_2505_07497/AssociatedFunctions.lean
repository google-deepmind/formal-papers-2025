module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "Generalized upper and
   lower Legendre conjugates for weight functions", arXiv:2505.07497 (v2),
   https://arxiv.org/abs/2505.07497, DOI: https://doi.org/10.36045/j.bbms.250615. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Order.OrderClosed
public import Papers.arxiv_2505_07497.SequenceConstants
public import Papers.arxiv_2505_07497.WeightFunctions

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Basic.ENNReal.Lemmas
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Associated Weight Functions

Formalization of the associated weight function theory from Section 2.5 and Example
`Gevreyweightfctexample` of Gerhard Schindl, *Generalized upper and lower Legendre conjugates for
weight functions* (`arXiv:2505.07497v2`).

## Main declarations

* `assocFun`, `assocWeightFun`: the associated weight function $\omega_{\mathbf{M}}$ in
  `ℝ≥0∞` and `ℝ≥0`, with monotonicity, boundary blowup (`tendsto_assocFun_atTop`), and the three
  domain regimes (`assofunctsectlemma_i`, `assofunctsectlemma_ii`, `assofunctsectlemma_iii`).
* Piecewise representation and regularity (`assocFun_eq_zero_of_le_seqQuot_one`,
  `assocFun_eq_of_mem_Icc_seqQuot`, `assocFun_eq_piecewise_of_lt_seqIota`,
  `continuousOn_assocWeightFun_below_seqIota`, `tendsto_assocFun_nhdsLT_seqIota`,
  `assocFun_eq_of_eventually_seqQuot_eq`).
* `logConvexMinorant` and reversal formula (`logConvexMinorant_eq_sSup_Ioo`,
  `isLogConvexSeq_logConvexMinorant`, `logConvexMinorant_eq_self`, `assocFun_logConvexMinorant`,
  and the degenerate $\mathbf{M}_\iota = 0$ case).
* Gevrey example (`weightEquiv_assocWeightFun_gevreySeq`, `gammaIndex_assocWeightFun_gevreySeq`,
  `gammaBarIndex_assocWeightFun_gevreySeq`) and associated-function comparison (`assocfctrel`).

## Source correspondence

* `GeneralizedLegendreenvelope.tex`, Section 2.5 ("Associated
  function", `assofunctsect`): `assocFun`, `assocWeightFun`, `assofunctsectlemma`, `lemma1`,
  `lemma1stabrem`, `logConvexMinorant` and Eq. `(reverseformula)`, comment `(d)`,
  `Gevreyweightfctexample`, and `assocfctrel`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

namespace Papers.arxiv_2505_07497

section AssociatedFunctions

/-- The associated function $\omega_{\mathbf{M}}(t) := \sup_{p \in \mathbb{N}}
\log\left(\frac{M_0 t^p}{M_p}\right) \in [0, +\infty]$ of a sequence $M$. -/
noncomputable def assocFun (M : ℕ → ℝ) (t : ℝ≥0) : ℝ≥0∞ :=
  ⨆ p : ℕ, ENNReal.ofReal (Real.log (M 0 * (t : ℝ) ^ p / M p))

lemma assocFun_def (M : ℕ → ℝ) (t : ℝ≥0) :
    assocFun M t = ⨆ p : ℕ, ENNReal.ofReal (Real.log (M 0 * (t : ℝ) ^ p / M p)) := rfl

lemma assocFun_zero (M : ℕ → ℝ) : assocFun M 0 = 0 := by
  rw [assocFun_def]; refine le_antisymm (iSup_le fun p ↦ ?_) zero_le
  cases p with
  | zero => by_cases h0 : M 0 = 0 <;> simp [h0]
  | succ q => simp

lemma assocFun_monotone {M : ℕ → ℝ} (hM : IsPosSeq M) : Monotone (assocFun M) := by
  intro t₁ t₂ ht
  rcases eq_or_ne t₁ 0 with rfl | ht₁
  · rw [assocFun_zero]; exact zero_le
  · have ht₁0 : (0 : ℝ) < (t₁ : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht₁)
    exact iSup_mono fun p ↦ ENNReal.ofReal_le_ofReal (Real.log_le_log
      (div_pos (mul_pos (hM 0) (pow_pos ht₁0 p)) (hM p))
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ht₁0.le (NNReal.coe_le_coe.2 ht) p) (hM 0).le) (hM p).le))

lemma tendsto_assocFun_atTop {M : ℕ → ℝ} (hM : IsPosSeq M) :
    Tendsto (assocFun M) atTop (𝓝 ⊤) := by
  refine tendsto_order.2 ⟨fun x hx ↦ ?_, fun _ hx ↦ absurd hx not_top_lt⟩
  have hcoeTop : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨Real.toNNReal (max b 0), fun t ht ↦
      (le_max_left b 0).trans (Real.toNNReal_le_iff_le_coe.1 ht)⟩
  have hlog : Tendsto (fun t : ℝ≥0 ↦ Real.log (M 0 * (t : ℝ) / M 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp ((hcoeTop.const_mul_atTop (hM 0)).atTop_div_const (hM 1))
  filter_upwards [hlog.eventually_gt_atTop x.toReal] with t ht
  refine lt_of_lt_of_le ?_ (assocFun_def M t ▸ le_iSup
    (fun p : ℕ ↦ ENNReal.ofReal (Real.log (M 0 * (t : ℝ) ^ p / M p))) 1 |> fun h ↦ by
      simpa only [pow_one] using h)
  rw [← ENNReal.ofReal_toReal hx.ne]
  exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt ht)).2 ht

/-- The real-valued associated weight function $\omega_{\mathbf{M}}(t) \in [0, \infty)$, equal to
`assocFun M t` whenever `assocFun M t < ⊤`. -/
noncomputable def assocWeightFun (M : ℕ → ℝ) (t : ℝ≥0) : ℝ≥0 :=
  (assocFun M t).toNNReal

lemma assocWeightFun_def (M : ℕ → ℝ) (t : ℝ≥0) :
    assocWeightFun M t = (assocFun M t).toNNReal := rfl

lemma assocFun_eq_coe_assocWeightFun {M : ℕ → ℝ} {t : ℝ≥0} (ht : assocFun M t < ⊤) :
    assocFun M t = (assocWeightFun M t : ℝ≥0∞) :=
  (ENNReal.coe_toNNReal ht.ne).symm

lemma assocFun_eq_zero_of_le_seqInf {M : ℕ → ℝ} (hM : IsPosSeq M) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) ≤ seqInf M) : assocFun M t = 0 := by
  rcases eq_or_ne t 0 with rfl | ht0
  · exact assocFun_zero M
  · rw [assocFun_def]; refine le_antisymm (iSup_le fun p ↦ ?_) zero_le
    cases p with
    | zero => simp [div_self (hM.ne_zero 0)]
    | succ q =>
      set p := q + 1
      have hp1 : 1 ≤ p := Nat.succ_pos q
      have hpR : (0 : ℝ) < p := by exact_mod_cast hp1
      have htp : (t : ℝ≥0∞) ≤ ENNReal.ofReal ((M p / M 0) ^ ((p : ℝ)⁻¹)) :=
        ht.trans (seqInf_def M ▸ iInf_le (fun r : {r : ℕ // 1 ≤ r} ↦
          ENNReal.ofReal ((M r.1 / M 0) ^ ((r.1 : ℝ)⁻¹))) ⟨p, hp1⟩)
      rw [← ENNReal.ofReal_coe_nnreal] at htp
      have htr := (ENNReal.ofReal_le_ofReal_iff
        (Real.rpow_pos_of_pos (div_pos (hM p) (hM 0)) _).le).1 htp
      have hpow := Real.rpow_le_rpow t.coe_nonneg htr hpR.le
      rw [Real.rpow_natCast, ← Real.rpow_mul (div_pos (hM p) (hM 0)).le,
        inv_mul_cancel₀ hpR.ne', Real.rpow_one] at hpow
      have hdiv1 : M 0 * (t : ℝ) ^ p / M p ≤ 1 := (div_le_one (hM p)).2
        ((mul_le_mul_of_nonneg_left hpow (hM 0).le).trans_eq (mul_div_cancel₀ _ (hM.ne_zero 0)))
      exact (ENNReal.ofReal_eq_zero.2 (Real.log_nonpos
        (div_pos (mul_pos (hM 0) (pow_pos (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht0)) p))
          (hM p)).le hdiv1)).le

/-- Lemma `assofunctsectlemma` `(i)`. -/
lemma assofunctsectlemma_i {M : ℕ → ℝ} (hM : IsPosSeq M) :
    0 < seqIota M → ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ seqInf M → assocFun M t = 0 :=
  fun _ _ ht ↦ assocFun_eq_zero_of_le_seqInf hM ht

/-- Lemma `assofunctsectlemma` `(ii)`. -/
lemma assofunctsectlemma_ii {M : ℕ → ℝ} (hM : IsPosSeq M) (hlt : seqIota M < ⊤) :
    ∀ t : ℝ≥0, seqIota M < (t : ℝ≥0∞) → assocFun M t = ⊤ := by
  intro t ht
  have ht0 : 0 < t := by
    by_contra hle; rw [not_lt, nonpos_iff_eq_zero] at hle; subst hle; exact not_lt_bot ht
  set s : ℝ≥0 := ((seqIota M).toNNReal + t) / 2
  have h1 : ((seqIota M).toNNReal : ℝ) < (t : ℝ) := by
    rw [NNReal.coe_lt_coe, ← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hlt.ne]; exact ht
  have hs_lt_t : s < t := by
    rw [← NNReal.coe_lt_coe]; dsimp only [s]; simp only [NNReal.coe_div, NNReal.coe_add,
      NNReal.coe_ofNat]; linarith
  have hs0 : 0 < s := by
    rw [← NNReal.coe_pos]; dsimp only [s]; simp only [NNReal.coe_div, NNReal.coe_add,
      NNReal.coe_ofNat]; linarith [((seqIota M).toNNReal).coe_nonneg, NNReal.coe_pos.2 ht0]
  have hι_lt_s : seqIota M < (s : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal hlt.ne, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
    dsimp only [s]; simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]; linarith
  have hfreq : ∃ᶠ p in atTop, ENNReal.ofReal ((M p / M 0) ^ ((p : ℝ)⁻¹)) < (s : ℝ≥0∞) := by
    by_contra h; push Not at h
    exact not_lt_of_ge (Filter.le_liminf_of_le (by isBoundedDefault) h) hι_lt_s
  have hlog_pos : 0 < Real.log ((t : ℝ) / (s : ℝ)) :=
    Real.log_pos ((one_lt_div (NNReal.coe_pos.2 hs0)).2 (NNReal.coe_lt_coe.2 hs_lt_t))
  rw [assocFun_def, eq_top_iff]; refine le_of_forall_lt fun y hy ↦ ?_
  obtain ⟨P, hP⟩ := exists_nat_gt (y.toReal / Real.log ((t : ℝ) / (s : ℝ)))
  obtain ⟨p, hps, hpP⟩ := (hfreq.and_eventually (eventually_ge_atTop (max P 1))).exists
  have hpR : (0 : ℝ) < p := by exact_mod_cast (le_max_right P 1).trans hpP
  have hMp_lt : (M p / M 0) ^ ((p : ℝ)⁻¹) < (s : ℝ) := by
    rw [← ENNReal.ofReal_coe_nnreal] at hps
    exact (ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.2 hs0)).1 hps
  have hMp_pow : M p / M 0 ≤ (s : ℝ) ^ p := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (div_pos (hM p) (hM 0)).le _) hMp_lt.le hpR.le
    rwa [← Real.rpow_mul (div_pos (hM p) (hM 0)).le, inv_mul_cancel₀ hpR.ne', Real.rpow_one,
      Real.rpow_natCast] at h
  have hterm : ((t : ℝ) / (s : ℝ)) ^ p ≤ M 0 * (t : ℝ) ^ p / M p := by
    rw [div_pow, div_le_div_iff₀ (pow_pos (NNReal.coe_pos.2 hs0) p) (hM p)]
    calc (t : ℝ) ^ p * M p = (t : ℝ) ^ p * (M 0 * (M p / M 0)) := by
          rw [mul_div_cancel₀ _ (hM.ne_zero 0)]
      _ ≤ (t : ℝ) ^ p * (M 0 * (s : ℝ) ^ p) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMp_pow (hM 0).le)
            (pow_nonneg t.coe_nonneg p)
      _ = M 0 * (t : ℝ) ^ p * (s : ℝ) ^ p := by ring
  have hlog_ge : (p : ℝ) * Real.log ((t : ℝ) / (s : ℝ)) ≤ Real.log (M 0 * (t : ℝ) ^ p / M p) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (div_pos (NNReal.coe_pos.2 ht0) (NNReal.coe_pos.2 hs0)) p) hterm
  have hy_lt : y.toReal < (p : ℝ) * Real.log ((t : ℝ) / (s : ℝ)) :=
    (div_lt_iff₀ hlog_pos).1 (hP.trans_le (by exact_mod_cast (le_max_left P 1).trans hpP))
  have hy_ofReal : y < ENNReal.ofReal (Real.log (M 0 * (t : ℝ) ^ p / M p)) := by
    rw [← ENNReal.ofReal_toReal hy.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt (hy_lt.trans_le hlog_ge))).2
      (hy_lt.trans_le hlog_ge)
  exact hy_ofReal.trans_le (le_iSup
    (fun q : ℕ ↦ ENNReal.ofReal (Real.log (M 0 * (t : ℝ) ^ q / M q))) p)

lemma assocFun_lt_top_of_lt_seqIota {M : ℕ → ℝ} (hM : IsPosSeq M) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < seqIota M) : assocFun M t < ⊤ := by
  set u : ℝ≥0 := if seqIota M = ⊤ then t + 1 else (t + (seqIota M).toNNReal) / 2
  have htu : t < u := by
    dsimp only [u]; split_ifs with htop
    · exact lt_add_one t
    · have h1 : (t : ℝ) < ((seqIota M).toNNReal : ℝ) := by
        rw [NNReal.coe_lt_coe, ← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal htop]; exact ht
      rw [← NNReal.coe_lt_coe]; simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]
      linarith
  have hu_lt : (u : ℝ≥0∞) < seqIota M := by
    dsimp only [u]; split_ifs with htop
    · rw [htop]; exact ENNReal.coe_lt_top
    · have h1 : (t : ℝ) < ((seqIota M).toNNReal : ℝ) := by
        rw [NNReal.coe_lt_coe, ← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal htop]; exact ht
      nth_rw 2 [← ENNReal.coe_toNNReal htop]
      rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
      simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]; linarith
  have hev := Filter.eventually_lt_of_lt_liminf (by simpa [seqIota_def] using hu_lt)
  obtain ⟨P, hP⟩ := eventually_atTop.1 (hev.and (eventually_ge_atTop (1 : ℕ)))
  have htail : ∀ p ≥ P, ENNReal.ofReal (Real.log (M 0 * (t : ℝ) ^ p / M p)) = 0 := fun p hp ↦ by
    obtain ⟨h1, hp1⟩ := hP p hp
    rw [← ENNReal.ofReal_coe_nnreal] at h1
    have hu_lt' := (ENNReal.ofReal_lt_ofReal_iff
      (Real.rpow_pos_of_pos (div_pos (hM p) (hM 0)) _)).1 h1
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp1
    have hpow : (t : ℝ) ^ p ≤ M p / M 0 := by
      have h := Real.rpow_le_rpow t.coe_nonneg ((NNReal.coe_lt_coe.2 htu).le.trans hu_lt'.le) hpR.le
      rwa [Real.rpow_natCast, ← Real.rpow_mul (div_pos (hM p) (hM 0)).le,
        inv_mul_cancel₀ hpR.ne', Real.rpow_one] at h
    have hdiv1 : M 0 * (t : ℝ) ^ p / M p ≤ 1 := (div_le_one (hM p)).2
      ((mul_le_mul_of_nonneg_left hpow (hM 0).le).trans_eq (mul_div_cancel₀ _ (hM.ne_zero 0)))
    rcases eq_or_ne t 0 with rfl | ht0
    · simp [Nat.pos_iff_ne_zero.1 hp1]
    · exact ENNReal.ofReal_eq_zero.2 (Real.log_nonpos
        (div_pos (mul_pos (hM 0) (pow_pos (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht0)) p))
          (hM p)).le hdiv1)
  have hle_sup : assocFun M t ≤
      (Finset.range (P + 1)).sup (fun p ↦ ENNReal.ofReal (Real.log (M 0 * (t : ℝ) ^ p / M p))) := by
    rw [assocFun_def]; refine iSup_le fun p ↦ ?_
    rcases lt_or_ge p P with hpP | hpP
    · exact Finset.le_sup (f := fun p ↦ ENNReal.ofReal (Real.log (M 0 * (t : ℝ) ^ p / M p)))
        (Finset.mem_range.2 (Nat.lt_succ_of_lt hpP))
    · rw [htail p hpP]; exact zero_le
  exact hle_sup.trans_lt ((Finset.sup_lt_iff ENNReal.zero_lt_top).2 fun _ _ ↦ ENNReal.ofReal_lt_top)

/-- Lemma `assofunctsectlemma` `(iii)`. -/
lemma assofunctsectlemma_iii {M : ℕ → ℝ} (hM : IsPosSeq M)
    (htop : Tendsto (fun p : ℕ ↦ (M p) ^ ((p : ℝ)⁻¹)) atTop atTop) :
    ∀ t : ℝ≥0, assocFun M t < ⊤ := fun t ↦
  assocFun_lt_top_of_lt_seqIota hM
    ((seqIota_eq_top_iff_tendsto hM).2 htop ▸ (ENNReal.coe_lt_top : (t : ℝ≥0∞) < ⊤))

lemma forall_assocFun_lt_top_iff_tendsto_root {M : ℕ → ℝ} (hM : IsPosSeq M) :
    (∀ t : ℝ≥0, assocFun M t < ⊤) ↔ Tendsto (fun p : ℕ ↦ (M p) ^ ((p : ℝ)⁻¹)) atTop atTop := by
  refine ⟨fun hall ↦ (seqIota_eq_top_iff_tendsto hM).1 ?_, assofunctsectlemma_iii hM⟩
  by_contra hne
  have ht : seqIota M < (((seqIota M).toNNReal + 1 : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal hne, ENNReal.coe_lt_coe]; exact lt_add_one _
  exact (hall _).ne (assofunctsectlemma_ii hM (lt_top_iff_ne_top.2 hne) _ ht)

lemma assocFun_eq_coe_assocWeightFun_of_tendsto {M : ℕ → ℝ} (hM : IsPosSeq M)
    (htop : Tendsto (fun p : ℕ ↦ (M p) ^ ((p : ℝ)⁻¹)) atTop atTop) (t : ℝ≥0) :
    assocFun M t = (assocWeightFun M t : ℝ≥0∞) :=
  assocFun_eq_coe_assocWeightFun (assofunctsectlemma_iii hM htop t)

lemma isWeightFun_assocWeightFun {M : ℕ → ℝ} (hM : IsPosSeq M)
    (htop : Tendsto (fun p : ℕ ↦ (M p) ^ ((p : ℝ)⁻¹)) atTop atTop) :
    IsWeightFun (assocWeightFun M) := by
  refine ⟨fun t₁ t₂ ht ↦ ENNReal.toNNReal_mono (assofunctsectlemma_iii hM htop t₂).ne
    (assocFun_monotone hM ht), tendsto_atTop_atTop.2 fun b ↦ ?_⟩
  have hev := (tendsto_assocFun_atTop hM).eventually (Ioi_mem_nhds (ENNReal.coe_lt_top (r := b)))
  refine (eventually_atTop.1 hev).imp fun T hT t ht ↦ ?_
  exact (ENNReal.coe_lt_coe.1 ((hT t ht).trans_eq
    (assocFun_eq_coe_assocWeightFun_of_tendsto hM htop t))).le

/-! ### Piecewise Formula, Continuity, and Stabilization (Lemma `lemma1`) -/

private lemma div_eq_prod_Icc_seqQuot' {M : ℕ → ℝ} (hM : IsPosSeq M) {a b : ℕ} (hab : a ≤ b) :
    M b / M a = ∏ i ∈ Finset.Icc (a + 1) b, seqQuot M i := by
  rw [← div_div_div_cancel_right₀ (hM.ne_zero 0) (M b) (M a),
    div_eq_prod_seqQuot hM b, div_eq_prod_seqQuot hM a]
  have hsplit := Finset.prod_sdiff (Finset.Icc_subset_Icc_right (a := 1) hab) (f := seqQuot M)
  have hsdiff : Finset.Icc 1 b \ Finset.Icc 1 a = Finset.Icc (a + 1) b := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_Icc]; omega
  rw [hsdiff] at hsplit
  rw [← hsplit, mul_div_cancel_right₀ _
    (Finset.prod_ne_zero_iff.2 fun x _ ↦ (seqQuot_pos hM x).ne')]

private lemma div_term_le_of_le_seqQuot {M : ℕ → ℝ} (hM : IsPosSeq M) (hlog : IsLogConvexSeq M)
    {p q : ℕ} (hqp : q ≤ p) {t : ℝ≥0} (ht0 : 0 < t) (hpt : seqQuot M p ≤ (t : ℝ)) :
    M 0 * (t : ℝ) ^ q / M q ≤ M 0 * (t : ℝ) ^ p / M p := by
  have htR : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.2 ht0
  have hdiv : M p / M q ≤ (t : ℝ) ^ (p - q) := by
    rw [div_eq_prod_Icc_seqQuot' hM hqp]
    have hcard : (Finset.Icc (q + 1) p).card = p - q := by rw [Nat.card_Icc]; omega
    exact (Finset.prod_le_prod₀ (fun i _ ↦ (seqQuot_pos hM i).le) fun i hi ↦
      (seqQuot_mono hM hlog (by have := (Finset.mem_Icc.1 hi).1; omega)
        (Finset.mem_Icc.1 hi).2).trans hpt).trans_eq (by rw [Finset.prod_const, hcard])
  rw [div_le_iff₀ (hM q)] at hdiv
  have hmul : (t : ℝ) ^ q * M p ≤ (t : ℝ) ^ p * M q :=
    (mul_le_mul_of_nonneg_left hdiv (pow_nonneg htR.le q)).trans_eq
      (by rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hqp])
  rw [div_le_div_iff₀ (hM q) (hM p)]; nlinarith [(hM 0).le]

private lemma div_term_le_of_seqQuot_le {M : ℕ → ℝ} (hM : IsPosSeq M) (hlog : IsLogConvexSeq M)
    {p q : ℕ} (hpq : p ≤ q) {t : ℝ≥0} (ht0 : 0 < t) (htp : (t : ℝ) ≤ seqQuot M (p + 1)) :
    M 0 * (t : ℝ) ^ q / M q ≤ M 0 * (t : ℝ) ^ p / M p := by
  have htR : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.2 ht0
  have hdiv : (t : ℝ) ^ (q - p) ≤ M q / M p := by
    rw [div_eq_prod_Icc_seqQuot' hM hpq]
    have hcard : (Finset.Icc (p + 1) q).card = q - p := by rw [Nat.card_Icc]; omega
    exact (by rw [Finset.prod_const, hcard] :
      (t : ℝ) ^ (q - p) = ∏ _ ∈ Finset.Icc (p + 1) q, (t : ℝ)).trans_le
      (Finset.prod_le_prod₀ (fun _ _ ↦ htR.le) fun i hi ↦
        htp.trans (seqQuot_mono hM hlog (Nat.succ_pos p) (Finset.mem_Icc.1 hi).1))
  rw [le_div_iff₀ (hM p)] at hdiv
  have hmul : (t : ℝ) ^ q * M p ≤ (t : ℝ) ^ p * M q :=
    (by rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hpq] :
      (t : ℝ) ^ q * M p = (t : ℝ) ^ p * ((t : ℝ) ^ (q - p) * M p)).trans_le
      (mul_le_mul_of_nonneg_left hdiv (pow_nonneg htR.le p))
  rw [div_le_div_iff₀ (hM q) (hM p)]; nlinarith [(hM 0).le]

lemma assocFun_eq_zero_of_le_seqQuot_one {M : ℕ → ℝ} (hM : IsPosSeq M) (hlog : IsLogConvexSeq M)
    {t : ℝ≥0} (ht : (t : ℝ) ≤ seqQuot M 1) : assocFun M t = 0 := by
  refine assocFun_eq_zero_of_le_seqInf hM ?_
  rw [seqInf_eq_seqQuot_one hM hlog, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal ht

lemma assocFun_eq_of_mem_Icc_seqQuot {M : ℕ → ℝ} (hM : IsPosSeq M) (hlog : IsLogConvexSeq M)
    {p : ℕ} (_ : 1 ≤ p) {t : ℝ≥0} (hpt : seqQuot M p ≤ (t : ℝ))
    (htp : (t : ℝ) ≤ seqQuot M (p + 1)) :
    assocFun M t = ENNReal.ofReal (Real.log (M 0 * (t : ℝ) ^ p / M p)) := by
  have ht0 : 0 < t := NNReal.coe_pos.1 ((seqQuot_pos hM p).trans_le hpt)
  rw [assocFun_def]
  refine le_antisymm (iSup_le fun q ↦ ENNReal.ofReal_le_ofReal ?_) (le_iSup
    (fun q : ℕ ↦ ENNReal.ofReal (Real.log (M 0 * (t : ℝ) ^ q / M q))) p)
  refine Real.log_le_log (div_pos (mul_pos (hM 0) (pow_pos (NNReal.coe_pos.2 ht0) q)) (hM q)) ?_
  rcases le_total q p with hqp | hpq
  · exact div_term_le_of_le_seqQuot hM hlog hqp ht0 hpt
  · exact div_term_le_of_seqQuot_le hM hlog hpq ht0 htp

private lemma exists_seqQuot_gt_of_lt_seqIota {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hlog : IsLogConvexSeq M) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < seqIota M) :
    ∃ P : ℕ, 1 ≤ P ∧ (t : ℝ) < seqQuot M (P + 1) := by
  obtain ⟨Q, hQ⟩ := eventually_atTop.1
    ((tendsto_seqQuot_seqIota hM hlog).eventually (Ioi_mem_nhds ht))
  set P := max Q 1
  have hlt : (t : ℝ≥0∞) < ENNReal.ofReal (seqQuot M (P + 1)) :=
    hQ (P + 1) ((le_max_left Q 1).trans (Nat.le_succ P))
  rw [← ENNReal.ofReal_coe_nnreal] at hlt
  exact ⟨P, le_max_right Q 1, (ENNReal.ofReal_lt_ofReal_iff (seqQuot_pos hM (P + 1))).1 hlt⟩

lemma assocFun_eq_piecewise_of_lt_seqIota {M : ℕ → ℝ} (hM : IsPosSeq M) (hlog : IsLogConvexSeq M)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < seqIota M) :
    ((t : ℝ) ≤ seqQuot M 1 ∧ assocFun M t = 0) ∨
      (∃ p ≥ 1, seqQuot M p ≤ (t : ℝ) ∧ (t : ℝ) ≤ seqQuot M (p + 1) ∧
        assocFun M t = ENNReal.ofReal (Real.log (M 0 * (t : ℝ) ^ p / M p))) := by
  by_cases ht1 : (t : ℝ) ≤ seqQuot M 1
  · exact Or.inl ⟨ht1, assocFun_eq_zero_of_le_seqQuot_one hM hlog ht1⟩
  · right; push Not at ht1
    obtain ⟨P, _, hPt⟩ := exists_seqQuot_gt_of_lt_seqIota hM hlog ht
    classical
    have hex : ∃ q, 1 ≤ q ∧ (t : ℝ) < seqQuot M q := ⟨P + 1, by omega, hPt⟩
    let q₀ := Nat.find hex
    have hq₀ := Nat.find_spec hex
    have hq₀_ne1 : q₀ ≠ 1 := fun h ↦ by
      have h1 : 1 ≤ q₀ ∧ (t : ℝ) < seqQuot M q₀ := hq₀
      rw [show q₀ = 1 from h] at h1; exact h1.2.not_ge ht1.le
    obtain ⟨p, hp⟩ : ∃ p, q₀ = p + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have hpt : seqQuot M p ≤ (t : ℝ) := by
      by_contra hlt; push Not at hlt
      exact Nat.find_min hex (show p < q₀ by omega) ⟨by omega, hlt⟩
    have htp : (t : ℝ) ≤ seqQuot M (p + 1) := hp ▸ hq₀.2.le
    exact ⟨p, by omega, hpt, htp, assocFun_eq_of_mem_Icc_seqQuot hM hlog (by omega) hpt htp⟩

private lemma continuous_assocTerm {M : ℕ → ℝ} (hM : IsPosSeq M) (p : ℕ) :
    Continuous (fun t : ℝ≥0 ↦ Real.toNNReal (Real.log (M 0 * (t : ℝ) ^ p / M p))) := by
  cases p with
  | zero =>
    have hconst : (fun t : ℝ≥0 ↦ Real.toNNReal (Real.log (M 0 * (t : ℝ) ^ 0 / M 0))) =
        fun _ ↦ 0 := by funext t; simp [div_self (hM.ne_zero 0)]
    rw [hconst]; exact continuous_const
  | succ q =>
    set n := q + 1
    set f : ℝ≥0 → ℝ≥0 := fun t ↦ Real.toNNReal (Real.log (M 0 * (t : ℝ) ^ n / M n))
    set c : ℝ≥0 := Real.toNNReal ((M n / M 0) ^ ((n : ℝ)⁻¹))
    have hc_pos : 0 < c := Real.toNNReal_pos.2 (Real.rpow_pos_of_pos (div_pos (hM n) (hM 0)) _)
    have hc_on1 : ContinuousOn f (Set.Iio c) :=
      (continuousOn_const (c := (0 : ℝ≥0))).congr fun t ht ↦ by
        rcases eq_or_ne t 0 with rfl | ht0
        · simp [f, n]
        · have ht_lt := NNReal.coe_lt_coe.2 ht
          rw [Real.coe_toNNReal _ (Real.rpow_nonneg (div_pos (hM n) (hM 0)).le _)] at ht_lt
          have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.succ_pos q
          have hpow := Real.rpow_le_rpow t.coe_nonneg ht_lt.le hnR.le
          rw [Real.rpow_natCast, ← Real.rpow_mul (div_pos (hM n) (hM 0)).le,
            inv_mul_cancel₀ hnR.ne', Real.rpow_one] at hpow
          have hdiv1 : M 0 * (t : ℝ) ^ n / M n ≤ 1 := (div_le_one (hM n)).2
            ((mul_le_mul_of_nonneg_left hpow (hM 0).le).trans_eq (mul_div_cancel₀ _ (hM.ne_zero 0)))
          exact Real.toNNReal_of_nonpos (Real.log_nonpos
            (div_pos (mul_pos (hM 0) (pow_pos (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht0)) n))
              (hM n)).le hdiv1)
    have hc_on2 : ContinuousOn f (Set.Ioi 0) := continuous_real_toNNReal.comp_continuousOn
      (ContinuousOn.log
        ((continuous_const.mul (NNReal.continuous_coe.pow n)).div_const _).continuousOn
        fun t ht ↦ (div_pos (mul_pos (hM 0) (pow_pos (NNReal.coe_pos.2 ht) n)) (hM n)).ne')
    have huniv : Set.Iio c ∪ Set.Ioi (0 : ℝ≥0) = Set.univ := by
      ext t; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_univ, iff_true]
      exact (le_or_gt t 0).imp (fun h ↦ h.trans_lt hc_pos) id
    rw [← continuousOn_univ, ← huniv]
    exact hc_on1.union_of_isOpen hc_on2 isOpen_Iio isOpen_Ioi

private lemma assocWeightFun_eq_sup_of_lt_seqQuot {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hlog : IsLogConvexSeq M) {P : ℕ} (hP : 1 ≤ P) {t : ℝ≥0}
    (ht : (t : ℝ) ≤ seqQuot M (P + 1)) :
    assocWeightFun M t =
      (Finset.range (P + 1)).sup
        (fun p ↦ Real.toNNReal (Real.log (M 0 * (t : ℝ) ^ p / M p))) := by
  let g : ℕ → ℝ≥0 := fun p ↦ Real.toNNReal (Real.log (M 0 * (t : ℝ) ^ p / M p))
  have hfun : assocFun M t = (Finset.range (P + 1)).sup (fun p ↦ (g p : ℝ≥0∞)) := by
    rw [assocFun_def]
    refine le_antisymm (iSup_le fun q ↦ ?_) (Finset.sup_le fun q _ ↦
      le_iSup (fun r ↦ ENNReal.ofReal (Real.log (M 0 * (t : ℝ) ^ r / M r))) q)
    rcases lt_or_ge q (P + 1) with hq | hq
    · exact Finset.le_sup (f := fun p ↦ (g p : ℝ≥0∞)) (Finset.mem_range.2 hq)
    · refine le_trans (ENNReal.ofReal_le_ofReal ?_)
        (Finset.le_sup (f := fun p ↦ (g p : ℝ≥0∞)) (Finset.mem_range.2 (Nat.lt_succ_self P)))
      rcases eq_or_ne t 0 with rfl | ht0
      · simp [show P ≠ 0 by omega, show q ≠ 0 by omega]
      · exact Real.log_le_log (div_pos (mul_pos (hM 0)
          (pow_pos (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht0)) q)) (hM q))
          (div_term_le_of_seqQuot_le hM hlog (by omega : P ≤ q) (pos_iff_ne_zero.2 ht0) ht)
  have hcoe : ∀ s : Finset ℕ, ((s.sup g : ℝ≥0) : ℝ≥0∞) = s.sup (fun p ↦ (g p : ℝ≥0∞)) := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp
    | insert a s _ ih => simp [Finset.sup_insert, ih, ENNReal.coe_max]
  rw [assocWeightFun_def, hfun, ← hcoe, ENNReal.toNNReal_coe]

lemma continuousOn_assocWeightFun_below_seqIota {M : ℕ → ℝ}
    (hM : IsPosSeq M) (hlog : IsLogConvexSeq M) :
    ContinuousOn (assocWeightFun M) {t : ℝ≥0 | (t : ℝ≥0∞) < seqIota M} := by
  refine fun t₀ ht₀ ↦ ContinuousAt.continuousWithinAt ?_
  obtain ⟨P, hP1, hPt⟩ := exists_seqQuot_gt_of_lt_seqIota hM hlog ht₀
  let f : ℝ≥0 → ℝ≥0 := fun t ↦
    (Finset.range (P + 1)).sup (fun p ↦ Real.toNNReal (Real.log (M 0 * (t : ℝ) ^ p / M p)))
  have hf_cont : Continuous f := by
    change Continuous fun t ↦ (Finset.range (P + 1)).sup _
    induction (Finset.range (P + 1)) using Finset.induction with
    | empty => simp [continuous_const]
    | insert a s _ ih =>
      simp only [Finset.sup_insert]
      exact (continuous_assocTerm hM a).max ih
  have heq : assocWeightFun M =ᶠ[𝓝 t₀] f :=
    Filter.eventually_iff.2 (Filter.mem_of_superset
      ((isOpen_lt NNReal.continuous_coe continuous_const).mem_nhds hPt)
      fun _ h ↦ assocWeightFun_eq_sup_of_lt_seqQuot hM hlog hP1 h.le)
  exact hf_cont.continuousAt.congr heq.symm

lemma tendsto_assocFun_nhdsLT {M : ℕ → ℝ} (hM : IsPosSeq M) {c : ℝ≥0} (_ : 0 < c) :
    Tendsto (assocFun M) (𝓝[<] c) (𝓝 (assocFun M c)) := by
  refine tendsto_order.2 ⟨fun y hy ↦ ?_, fun z hz ↦ ?_⟩
  · rw [assocFun_def, lt_iSup_iff] at hy; obtain ⟨p, hp⟩ := hy
    let g : ℝ≥0 → ℝ≥0∞ := fun t ↦ (Real.toNNReal (Real.log (M 0 * (t : ℝ) ^ p / M p)) : ℝ≥0∞)
    have hg_cont : Continuous g := ENNReal.continuous_coe.comp (continuous_assocTerm hM p)
    have hev := (hg_cont.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Iio c))).eventually
      (Ioi_mem_nhds (by simpa [g, ENNReal.ofReal] using hp))
    refine hev.mono fun t ht ↦ ht.trans_le ?_
    rw [assocFun_def]
    simpa [g, ENNReal.ofReal] using
      le_iSup (fun q : ℕ ↦ ENNReal.ofReal (Real.log (M 0 * (t : ℝ) ^ q / M q))) p
  · exact Filter.eventually_iff.2 (Filter.mem_of_superset self_mem_nhdsWithin fun t ht ↦
      (assocFun_monotone hM (le_of_lt ht)).trans_lt hz)

lemma tendsto_assocFun_nhdsLT_seqIota {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hlog : IsLogConvexSeq M) (hlt : seqIota M < ⊤) :
    Tendsto (assocFun M) (𝓝[<] (seqIota M).toNNReal) (𝓝 (assocFun M (seqIota M).toNNReal)) :=
  tendsto_assocFun_nhdsLT hM (ENNReal.toNNReal_pos (zero_lt_seqIota hM hlog).ne' hlt.ne)

/-- Remark `lemma1stabrem`: when the quotient sequence `seqQuot M` stabilizes at `C` from index
`p₀ ≥ 1` onward, `seqIota M = ENNReal.ofReal C`, the piecewise formula holds on `[0, C)`, and at
`C` the value is given explicitly by the `p`-th term for every `p ≥ p₀`. -/
lemma assocFun_eq_of_eventually_seqQuot_eq {M : ℕ → ℝ} (hM : IsPosSeq M) (hlog : IsLogConvexSeq M)
    {p₀ : ℕ} (hp₀ : 1 ≤ p₀) {C : ℝ} (hstab : ∀ p ≥ p₀, seqQuot M p = C) :
    seqIota M = ENNReal.ofReal C ∧
      (∀ t : ℝ≥0, (t : ℝ) < C →
        ((t : ℝ) ≤ seqQuot M 1 ∧ assocFun M t = 0) ∨
        (∃ p ≥ 1, p < p₀ ∧ seqQuot M p ≤ (t : ℝ) ∧ (t : ℝ) ≤ seqQuot M (p + 1) ∧
          assocFun M t = ENNReal.ofReal (Real.log (M 0 * (t : ℝ) ^ p / M p)))) ∧
      (∀ p ≥ p₀, assocFun M (Real.toNNReal C) = ENNReal.ofReal (Real.log (M 0 * C ^ p / M p))) := by
  have hCpos : 0 < C := hstab p₀ le_rfl ▸ seqQuot_pos hM p₀
  have hiota : seqIota M = ENNReal.ofReal C := tendsto_nhds_unique (tendsto_seqQuot_seqIota hM hlog)
    (tendsto_const_nhds.congr' ((eventually_ge_atTop p₀).mono fun p hp ↦ by simp [hstab p hp]))
  refine ⟨hiota, fun t ht ↦ ?_, fun p hp ↦ ?_⟩
  · have ht_lt : (t : ℝ≥0∞) < seqIota M := by
      rw [hiota, ← ENNReal.ofReal_coe_nnreal]; exact (ENNReal.ofReal_lt_ofReal_iff hCpos).2 ht
    rcases assocFun_eq_piecewise_of_lt_seqIota hM hlog ht_lt with h0 | ⟨p, hp1, hpt, htp, heq⟩
    · exact Or.inl h0
    · refine Or.inr ⟨p, hp1, ?_, hpt, htp, heq⟩
      by_contra hge; push Not at hge; rw [hstab p hge] at hpt; linarith
  · have hC_eq : (Real.toNNReal C : ℝ) = C := Real.coe_toNNReal C hCpos.le
    have h := assocFun_eq_of_mem_Icc_seqQuot hM hlog (hp₀.trans hp)
      (by rw [hC_eq, hstab p hp]) (by rw [hC_eq, hstab (p + 1) (by omega)])
    rwa [hC_eq] at h

/-! ### Reversal Formula and Log-Convex Minorant -/

/-- The log-convex minorant $\mathbf{M}^{\mathrm{lc}}$ of a sequence $M$, defined by the reversal
formula Eq. `(reverseformula)` extended to all $t \ge 0$ with $1/(+\infty) = 0$. -/
noncomputable def logConvexMinorant (M : ℕ → ℝ) (p : ℕ) : ℝ :=
  M 0 * ⨆ t : ℝ≥0, if assocFun M t = ⊤ then 0 else (t : ℝ) ^ p / Real.exp (assocFun M t).toReal

lemma logConvexMinorant_def (M : ℕ → ℝ) (p : ℕ) :
    logConvexMinorant M p =
      M 0 * ⨆ t : ℝ≥0,
        if assocFun M t = ⊤ then 0 else (t : ℝ) ^ p / Real.exp (assocFun M t).toReal := rfl

private lemma minorant_term_le {M : ℕ → ℝ} (hM : IsPosSeq M) (p : ℕ) (t : ℝ≥0) :
    (if assocFun M t = ⊤ then 0 else (t : ℝ) ^ p / Real.exp (assocFun M t).toReal) ≤ M p / M 0 := by
  split_ifs with htop
  · exact (div_pos (hM p) (hM 0)).le
  · rcases eq_or_ne t 0 with rfl | ht0
    · cases p with
      | zero => simp [assocFun_zero, div_self (hM.ne_zero 0)]
      | succ q => simp [(div_pos (hM (q + 1)) (hM 0)).le]
    · have htR : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht0)
      have hle : ENNReal.ofReal (Real.log (M 0 * (t : ℝ) ^ p / M p)) ≤ assocFun M t :=
        assocFun_def M t ▸ le_iSup
          (fun q : ℕ ↦ ENNReal.ofReal (Real.log (M 0 * (t : ℝ) ^ q / M q))) p
      have hleR : Real.log (M 0 * (t : ℝ) ^ p / M p) ≤ (assocFun M t).toReal := by
        have h := ENNReal.toReal_mono htop hle
        rw [ENNReal.toReal_ofReal'] at h; exact (le_max_left _ _).trans h
      have hexp := Real.exp_le_exp.2 hleR
      rw [Real.exp_log (div_pos (mul_pos (hM 0) (pow_pos htR p)) (hM p)),
        div_le_iff₀ (hM p)] at hexp
      rw [div_le_div_iff₀ (Real.exp_pos _) (hM 0)]; nlinarith

private lemma minorant_term_bddAbove {M : ℕ → ℝ} (hM : IsPosSeq M) (p : ℕ) :
    BddAbove (Set.range fun t : ℝ≥0 ↦
      if assocFun M t = ⊤ then 0 else (t : ℝ) ^ p / Real.exp (assocFun M t).toReal) :=
  ⟨M p / M 0, by rintro _ ⟨t, rfl⟩; exact minorant_term_le hM p t⟩

lemma logConvexMinorant_zero {M : ℕ → ℝ} (hM : IsPosSeq M) : logConvexMinorant M 0 = M 0 := by
  rw [logConvexMinorant_def]
  have h1 : (⨆ t : ℝ≥0,
      if assocFun M t = ⊤ then 0 else (t : ℝ) ^ 0 / Real.exp (assocFun M t).toReal) = 1 :=
    le_antisymm (ciSup_le fun t ↦ by
      split_ifs
      · exact zero_le_one
      · simpa using inv_le_one_of_one_le₀ (Real.one_le_exp ENNReal.toReal_nonneg))
      (by simpa [assocFun_zero] using le_ciSup (minorant_term_bddAbove hM 0) 0)
  rw [h1, mul_one]

lemma logConvexMinorant_le_self {M : ℕ → ℝ} (hM : IsPosSeq M) (p : ℕ) :
    logConvexMinorant M p ≤ M p := by
  rw [logConvexMinorant_def]
  exact (mul_le_mul_of_nonneg_left (ciSup_le (minorant_term_le hM p)) (hM 0).le).trans_eq
    (mul_div_cancel₀ _ (hM.ne_zero 0))

/-- Reversal formula Eq. `(reverseformula)` restricted to $(0, \mathbf{M}_\iota)$. -/
lemma logConvexMinorant_eq_sSup_Ioo {M : ℕ → ℝ} (hM : IsPosSeq M) (hι : 0 < seqIota M)
    (p : ℕ) :
    logConvexMinorant M p =
      M 0 * sSup {x : ℝ | ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ≥0∞) < seqIota M ∧
        x = (t : ℝ) ^ p / Real.exp (assocFun M t).toReal} := by
  set S : Set ℝ := {x : ℝ | ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ≥0∞) < seqIota M ∧
    x = (t : ℝ) ^ p / Real.exp (assocFun M t).toReal}
  have hinf_pos : 0 < seqInf M := (zero_lt_seqInf_iff_zero_lt_seqIota hM).2 hι
  obtain ⟨t₀, ht₀_pos, ht₀_lt, ht₀_inf⟩ :
      ∃ t₀ : ℝ≥0, 0 < t₀ ∧ (t₀ : ℝ≥0∞) < seqIota M ∧ (t₀ : ℝ≥0∞) ≤ seqInf M := by
    rcases eq_or_ne (seqInf M) ⊤ with htop | hne
    · exact ⟨1, zero_lt_one, (eq_top_iff.2 (htop ▸ seqInf_le_seqIota M)) ▸ ENNReal.coe_lt_top,
        htop ▸ le_top⟩
    · set t := (seqInf M).toNNReal / 2
      have htle : (t : ℝ≥0∞) < seqInf M := by
        rw [← ENNReal.coe_toNNReal hne, ENNReal.coe_lt_coe]
        exact half_lt_self (ENNReal.toNNReal_pos hinf_pos.ne' hne)
      exact ⟨t, half_pos (ENNReal.toNNReal_pos hinf_pos.ne' hne),
        htle.trans_le (seqInf_le_seqIota M), htle.le⟩
  have hS_ne : S.Nonempty :=
    ⟨(t₀ : ℝ) ^ p / Real.exp (assocFun M t₀).toReal, t₀, ht₀_pos, ht₀_lt, rfl⟩
  have hS_bdd : BddAbove S := ⟨M p / M 0, by
    rintro _ ⟨t, _, ht_lt, rfl⟩
    simpa [(assocFun_lt_top_of_lt_seqIota hM ht_lt).ne] using minorant_term_le hM p t⟩
  rw [logConvexMinorant_def]; congr 1
  apply le_antisymm
  · refine ciSup_le fun t ↦ ?_
    split_ifs with htop
    · exact le_trans (div_nonneg (pow_nonneg t₀.coe_nonneg p) (Real.exp_pos _).le)
        (le_csSup hS_bdd ⟨t₀, ht₀_pos, ht₀_lt, rfl⟩)
    · rcases eq_or_ne t 0 with rfl | ht0
      · cases p with
        | zero =>
          have ht₀0 := assocFun_eq_zero_of_le_seqInf hM ht₀_inf
          simpa [assocFun_zero] using le_csSup hS_bdd ⟨t₀, ht₀_pos, ht₀_lt, by simp [ht₀0]⟩
        | succ q =>
          simpa using le_trans (div_nonneg (pow_nonneg t₀.coe_nonneg _) (Real.exp_pos _).le)
            (le_csSup hS_bdd ⟨t₀, ht₀_pos, ht₀_lt, rfl⟩)
      · rcases lt_trichotomy (t : ℝ≥0∞) (seqIota M) with hlt | heq | hgt
        · exact le_csSup hS_bdd ⟨t, pos_iff_ne_zero.2 ht0, hlt, rfl⟩
        · have hι_lt : seqIota M < ⊤ := heq ▸ ENNReal.coe_lt_top
          have hc_eq : (seqIota M).toNNReal = t := by rw [← heq, ENNReal.toNNReal_coe]
          have hlim_fun := tendsto_assocFun_nhdsLT hM (pos_iff_ne_zero.2 ht0)
          have hlim_real : Tendsto (fun s : ℝ≥0 ↦ (s : ℝ) ^ p / Real.exp (assocFun M s).toReal)
              (𝓝[<] (seqIota M).toNNReal)
              (𝓝 ((t : ℝ) ^ p / Real.exp (assocFun M t).toReal)) := by
            have htoR : Tendsto (fun s : ℝ≥0 ↦ (assocFun M s).toReal)
                (𝓝[<] (seqIota M).toNNReal) (𝓝 (assocFun M t).toReal) :=
              (ENNReal.continuousAt_toReal (hc_eq.symm ▸ htop)).tendsto.comp (hc_eq ▸ hlim_fun)
            have hs_coe : Tendsto (fun s : ℝ≥0 ↦ (s : ℝ))
                (𝓝[<] (seqIota M).toNNReal) (𝓝 (t : ℝ)) :=
              hc_eq ▸ (NNReal.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
            exact (hs_coe.pow p).div (Real.continuous_exp.continuousAt.tendsto.comp htoR)
              (Real.exp_pos _).ne'
          refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          have hnb : (𝓝[<] (seqIota M).toNNReal).NeBot :=
            nhdsLT_neBot_of_exists_lt ⟨0, hc_eq ▸ pos_iff_ne_zero.2 ht0⟩
          have hmem : {s : ℝ≥0 | s ∈ Set.Ioo 0 (seqIota M).toNNReal ∧
              (s : ℝ) ^ p / Real.exp (assocFun M s).toReal ∈
                Metric.ball ((t : ℝ) ^ p / Real.exp (assocFun M t).toReal) ε} ∈
              𝓝[<] (seqIota M).toNNReal :=
            Filter.inter_mem (Ioo_mem_nhdsLT (hc_eq ▸ pos_iff_ne_zero.2 ht0))
              (hlim_real.eventually (Metric.ball_mem_nhds _ hε))
          obtain ⟨s, hsIoo, hsball⟩ := @Filter.nonempty_of_mem _ _ hnb _ hmem
          have hs_lt : (s : ℝ≥0∞) < seqIota M := by
            rw [← ENNReal.coe_toNNReal hι_lt.ne, ENNReal.coe_lt_coe]; exact hsIoo.2
          have hdist : |(s : ℝ) ^ p / Real.exp (assocFun M s).toReal -
              (t : ℝ) ^ p / Real.exp (assocFun M t).toReal| < ε := by
            simpa [Real.dist_eq] using hsball
          linarith [(abs_lt.1 hdist).1, le_csSup hS_bdd ⟨s, hsIoo.1, hs_lt, rfl⟩]
        · exact absurd (assofunctsectlemma_ii hM (hgt.trans ENNReal.coe_lt_top) t hgt) htop
  · refine csSup_le hS_ne ?_
    rintro _ ⟨t, _, ht_lt, rfl⟩
    simpa [(assocFun_lt_top_of_lt_seqIota hM ht_lt).ne] using
      le_ciSup (minorant_term_bddAbove hM p) t

lemma isPosSeq_logConvexMinorant {M : ℕ → ℝ} (hM : IsPosSeq M) (hι : 0 < seqIota M) :
    IsPosSeq (logConvexMinorant M) := by
  intro p
  have hinf_pos : 0 < seqInf M := (zero_lt_seqInf_iff_zero_lt_seqIota hM).2 hι
  obtain ⟨t₀, ht₀_pos, ht₀_inf⟩ : ∃ t₀ : ℝ≥0, 0 < t₀ ∧ (t₀ : ℝ≥0∞) ≤ seqInf M := by
    rcases eq_or_ne (seqInf M) ⊤ with htop | hne
    · exact ⟨1, zero_lt_one, htop ▸ le_top⟩
    · exact ⟨(seqInf M).toNNReal, ENNReal.toNNReal_pos hinf_pos.ne' hne,
        (ENNReal.coe_toNNReal hne).le⟩
  have ht₀0 : assocFun M t₀ = 0 := assocFun_eq_zero_of_le_seqInf hM ht₀_inf
  have hle := le_ciSup (minorant_term_bddAbove hM p) t₀
  simp only [ht₀0, ENNReal.zero_ne_top, ↓reduceIte, ENNReal.toReal_zero, Real.exp_zero,
    div_one] at hle
  exact mul_pos (hM 0) ((pow_pos (NNReal.coe_pos.2 ht₀_pos) p).trans_le hle)

lemma isLogConvexSeq_logConvexMinorant {M : ℕ → ℝ} (hM : IsPosSeq M) (hι : 0 < seqIota M) :
    IsLogConvexSeq (logConvexMinorant M) := by
  intro p hp
  have hpos := isPosSeq_logConvexMinorant hM hι
  have hprod_nn : 0 ≤ logConvexMinorant M (p - 1) * logConvexMinorant M (p + 1) :=
    mul_nonneg (hpos (p - 1)).le (hpos (p + 1)).le
  have hsq_le : ∀ t : ℝ≥0,
      (M 0 * (if assocFun M t = ⊤ then 0 else (t : ℝ) ^ p / Real.exp (assocFun M t).toReal)) ^ 2 ≤
        logConvexMinorant M (p - 1) * logConvexMinorant M (p + 1) := fun t ↦ by
    split_ifs with htop
    · simpa using hprod_nn
    · have h1 : M 0 * ((t : ℝ) ^ (p - 1) / Real.exp (assocFun M t).toReal) ≤
          logConvexMinorant M (p - 1) := mul_le_mul_of_nonneg_left
        (by simpa [htop] using le_ciSup (minorant_term_bddAbove hM (p - 1)) t) (hM 0).le
      have h2 : M 0 * ((t : ℝ) ^ (p + 1) / Real.exp (assocFun M t).toReal) ≤
          logConvexMinorant M (p + 1) := mul_le_mul_of_nonneg_left
        (by simpa [htop] using le_ciSup (minorant_term_bddAbove hM (p + 1)) t) (hM 0).le
      have hpow : ((t : ℝ) ^ p) ^ 2 = (t : ℝ) ^ (p - 1) * (t : ℝ) ^ (p + 1) := by
        rw [← pow_mul, ← pow_add, show p * 2 = p - 1 + (p + 1) by omega]
      calc (M 0 * ((t : ℝ) ^ p / Real.exp (assocFun M t).toReal)) ^ 2
          = (M 0 * ((t : ℝ) ^ (p - 1) / Real.exp (assocFun M t).toReal)) *
              (M 0 * ((t : ℝ) ^ (p + 1) / Real.exp (assocFun M t).toReal)) := by
              calc _ = (M 0) ^ 2 * ((t : ℝ) ^ p) ^ 2 / (Real.exp (assocFun M t).toReal) ^ 2 := by
                        ring
                _ = (M 0) ^ 2 * ((t : ℝ) ^ (p - 1) * (t : ℝ) ^ (p + 1)) /
                      (Real.exp (assocFun M t).toReal) ^ 2 := by rw [hpow]
                _ = _ := by ring
        _ ≤ logConvexMinorant M (p - 1) * logConvexMinorant M (p + 1) := mul_le_mul h1 h2
            (mul_nonneg (hM 0).le (div_nonneg (pow_nonneg t.coe_nonneg _) (Real.exp_pos _).le))
            (hpos (p - 1)).le
  have hsup_eq : (⨆ t : ℝ≥0, M 0 * (if assocFun M t = ⊤ then 0 else
      (t : ℝ) ^ p / Real.exp (assocFun M t).toReal)) = logConvexMinorant M p :=
    (Monotone.map_ciSup_of_continuousAt
      (f := fun x : ℝ ↦ M 0 * x) (continuous_const_mul (M 0)).continuousAt
      (fun _ _ h ↦ mul_le_mul_of_nonneg_left h (hM 0).le) (minorant_term_bddAbove hM p)).symm
  exact (pow_le_pow_left₀ (hpos p).le (hsup_eq ▸ ciSup_le fun t ↦
    Real.le_sqrt_of_sq_le (hsq_le t)) 2).trans_eq (Real.sq_sqrt hprod_nn)

lemma logConvexMinorant_eq_self {M : ℕ → ℝ} (hM : IsPosSeq M) (hlog : IsLogConvexSeq M)
    (p : ℕ) : logConvexMinorant M p = M p := by
  apply le_antisymm (logConvexMinorant_le_self hM p)
  cases p with
  | zero => rw [logConvexMinorant_zero hM]
  | succ q =>
    set n := q + 1
    set t : ℝ≥0 := Real.toNNReal (seqQuot M n)
    have ht_pos : 0 < seqQuot M n := seqQuot_pos hM n
    have ht_eq : (t : ℝ) = seqQuot M n := Real.coe_toNNReal _ ht_pos.le
    have hω := assocFun_eq_of_mem_Icc_seqQuot hM hlog (Nat.succ_pos q) ht_eq.ge
      (ht_eq.le.trans (seqQuot_mono hM hlog (Nat.succ_pos q) (Nat.le_succ n)))
    have hroot : 1 ≤ M 0 * (t : ℝ) ^ n / M n := by
      have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.succ_pos q
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (div_pos (hM n) (hM 0)).le _)
        (hlog.root_le_seqQuot hM (Nat.succ_pos q)) hnR.le
      rw [← Real.rpow_mul (div_pos (hM n) (hM 0)).le, inv_mul_cancel₀ hnR.ne', Real.rpow_one,
        Real.rpow_natCast, ← ht_eq, div_le_iff₀ (hM 0)] at hpow
      rw [one_le_div (hM n)]; linarith
    have htoReal : (assocFun M t).toReal = Real.log (M 0 * (t : ℝ) ^ n / M n) := by
      rw [hω, ENNReal.toReal_ofReal (Real.log_nonneg hroot)]
    have htne : (t : ℝ) ≠ 0 := (ht_eq.symm ▸ ht_pos).ne'
    have hval : M 0 * ((t : ℝ) ^ n / Real.exp (assocFun M t).toReal) = M n := by
      rw [htoReal, Real.exp_log (div_pos (mul_pos (hM 0) (pow_pos (ht_eq.symm ▸ ht_pos) n)) (hM n))]
      field_simp [hM.ne_zero 0, hM.ne_zero n, htne]
    rw [← hval, logConvexMinorant_def]
    refine mul_le_mul_of_nonneg_left ?_ (hM 0).le
    simpa [show assocFun M t ≠ ⊤ by rw [hω]; exact ENNReal.ofReal_ne_top] using
      le_ciSup (minorant_term_bddAbove hM n) t

lemma assocFun_logConvexMinorant {M : ℕ → ℝ} (hM : IsPosSeq M) (hι : 0 < seqIota M) :
    assocFun (logConvexMinorant M) = assocFun M := by
  have hpos := isPosSeq_logConvexMinorant hM hι
  funext t; apply le_antisymm
  · rcases eq_or_ne (assocFun M t) ⊤ with htop | hne
    · rw [htop]; exact le_top
    · rw [assocFun_def]; refine iSup_le fun p ↦ ?_
      rcases eq_or_ne t 0 with rfl | ht0
      · cases p <;> simp [div_self (hpos.ne_zero 0)]
      · have htR : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht0)
        have hle_p : M 0 * ((t : ℝ) ^ p / Real.exp (assocFun M t).toReal) ≤
            logConvexMinorant M p := mul_le_mul_of_nonneg_left
          (by simpa [hne] using le_ciSup (minorant_term_bddAbove hM p) t) (hM 0).le
        have hdiv_le : logConvexMinorant M 0 * (t : ℝ) ^ p / logConvexMinorant M p ≤
            Real.exp (assocFun M t).toReal := by
          rw [logConvexMinorant_zero hM, div_le_iff₀ (hpos p)]
          rw [mul_div_assoc', div_le_iff₀ (Real.exp_pos _)] at hle_p; linarith
        exact (ENNReal.ofReal_le_ofReal ((Real.log_le_log
          (div_pos (mul_pos (hpos 0) (pow_pos htR p)) (hpos p)) hdiv_le).trans_eq
          (Real.log_exp _))).trans_eq (ENNReal.ofReal_toReal hne)
  · rw [assocFun_def, assocFun_def]; refine iSup_mono fun p ↦ ?_
    rcases eq_or_ne t 0 with rfl | ht0
    · cases p <;> simp [div_self (hM.ne_zero 0), div_self (hpos.ne_zero 0)]
    · have htR : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht0)
      refine ENNReal.ofReal_le_ofReal (Real.log_le_log
        (div_pos (mul_pos (hM 0) (pow_pos htR p)) (hM p)) ?_)
      rw [logConvexMinorant_zero hM]
      exact div_le_div_of_nonneg_left (mul_nonneg (hM 0).le (pow_nonneg htR.le p))
        (hpos p) (logConvexMinorant_le_self hM p)

/-- Comment `(d)` part 1: when $\mathbf{M}_\iota = 0$, $\omega_{\mathbf{M}}(0) = 0$ and
$\omega_{\mathbf{M}}(t) = +\infty$ for all $t > 0$. -/
lemma assocFun_of_seqIota_eq_zero {M : ℕ → ℝ} (hM : IsPosSeq M) (hι : seqIota M = 0) :
    assocFun M 0 = 0 ∧ ∀ t : ℝ≥0, 0 < t → assocFun M t = ⊤ :=
  ⟨assocFun_zero M, fun t ht ↦
    assofunctsectlemma_ii hM (hι ▸ ENNReal.zero_lt_top) t (hι ▸ ENNReal.coe_pos.2 ht)⟩

/-- Comment `(d)` part 2: when $\mathbf{M}_\iota = 0$, $M^{\mathrm{lc}}_p = 0$ for all $p \ge 1$. -/
lemma logConvexMinorant_eq_zero_of_seqIota_eq_zero {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hι : seqIota M = 0) {p : ℕ} (hp : 1 ≤ p) : logConvexMinorant M p = 0 := by
  rw [logConvexMinorant_def]
  have hzero : ∀ t : ℝ≥0,
      (if assocFun M t = ⊤ then 0 else
        (t : ℝ) ^ p / Real.exp (assocFun M t).toReal) = 0 := fun t ↦ by
    rcases eq_or_ne t 0 with rfl | ht0
    · simp [Nat.pos_iff_ne_zero.1 hp]
    · simp [(assocFun_of_seqIota_eq_zero hM hι).2 t (pos_iff_ne_zero.2 ht0)]
  simp [hzero]

/-! ### Example `Gevreyweightfctexample` -/

lemma assocFun_gevreySeq_le_one {s : ℝ} (hs : 0 < s) {t : ℝ≥0} (ht : (t : ℝ) ≤ 1) :
    assocFun (gevreySeq s) t = 0 := by
  have hlc := inLC_gevreySeq hs
  refine assocFun_eq_zero_of_le_seqQuot_one hlc.isPosSeq hlc.isLogConvexSeq ?_
  rwa [seqQuot_gevreySeq s le_rfl, Nat.cast_one, Real.one_rpow]

lemma assocFun_gevreySeq_Icc {s : ℝ} (hs : 0 < s) {p : ℕ} (hp : 1 ≤ p) {t : ℝ≥0}
    (hpt : (p : ℝ) ^ s ≤ (t : ℝ)) (htp : (t : ℝ) ≤ ((p + 1 : ℕ) : ℝ) ^ s) :
    assocFun (gevreySeq s) t = ENNReal.ofReal (Real.log ((t : ℝ) ^ p / (p.factorial : ℝ) ^ s)) := by
  have hlc := inLC_gevreySeq hs
  simpa only [gevreySeq_apply, Nat.factorial_zero, Nat.cast_one, Real.one_rpow, one_mul] using
    assocFun_eq_of_mem_Icc_seqQuot hlc.isPosSeq hlc.isLogConvexSeq hp
      (by rwa [seqQuot_gevreySeq s hp]) (by rwa [seqQuot_gevreySeq s (Nat.succ_pos p)])

theorem weightEquiv_assocWeightFun_gevreySeq {s : ℝ} (hs : 0 < s) :
    WeightEquiv (assocWeightFun (gevreySeq s)) (idRpow s) := by
  have hlc := inLC_gevreySeq hs
  have hw1 := isWeightFun_assocWeightFun hlc.isPosSeq hlc.tendsto_root
  have hw2 := isWeightFun_idRpow hs
  set C := max 2 (4 / (s * Real.log 2))
  have hC1 : 1 ≤ C := by linarith [le_max_left 2 (4 / (s * Real.log 2))]
  have hpow_ts : ∀ (t : ℝ≥0) (p : ℕ), 0 < t → (((t : ℝ) ^ (1 / s)) ^ p) ^ s = (t : ℝ) ^ p := by
    intro t p ht
    have htpos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.2 ht
    rw [← Real.rpow_natCast ((t : ℝ) ^ (1 / s)) p, ← Real.rpow_mul (Real.rpow_nonneg htpos.le _),
      ← Real.rpow_mul htpos.le,
      show 1 / s * ((p : ℝ) * s) = (p : ℝ) by field_simp [hs.ne'], Real.rpow_natCast]
  refine ⟨(weightPreceq_iff_exists_single hw1 hw2).2 ⟨C, hC1, fun t ↦ ?_⟩,
    (weightPreceq_iff_exists_single hw2 hw1).2 ⟨max 1 s, le_max_left _ _, fun t ↦ ?_⟩⟩
  · set u : ℝ := (t : ℝ) ^ (1 / s)
    have hid : (idRpow s t : ℝ) = u := rfl
    rcases lt_or_ge u 2 with hu2 | hu2
    · rw [hid]; linarith [le_max_left 2 (4 / (s * Real.log 2)),
        mul_nonneg (zero_le_one.trans hC1) (assocWeightFun (gevreySeq s) t).coe_nonneg]
    · set p : ℕ := ⌊u / 2⌋₊
      have hp1 : 1 ≤ p := Nat.le_floor (by norm_num; linarith)
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp1
      have hpu : (p : ℝ) ≤ u / 2 := Nat.floor_le (by linarith)
      have hup : u < 4 * (p : ℝ) := by
        have hlt := Nat.lt_floor_add_one (u / 2)
        have hp1R : (1 : ℝ) ≤ p := by exact_mod_cast hp1
        linarith
      have ht0 : 0 < t := by
        by_contra hle; rw [not_lt, nonpos_iff_eq_zero] at hle; subst hle
        dsimp only [u] at hu2; rw [NNReal.coe_zero, Real.zero_rpow (by positivity)] at hu2
        linarith
      have hterm : (2 : ℝ) ^ (s * (p : ℝ)) ≤ (t : ℝ) ^ p / (p.factorial : ℝ) ^ s := by
        have h1 : (2 : ℝ) ^ (s * (p : ℝ)) ≤ ((u / (p : ℝ)) ^ p) ^ s := by
          rw [← Real.rpow_natCast (u / (p : ℝ)) p, ← Real.rpow_mul (by positivity),
            mul_comm (p : ℝ) s]
          exact Real.rpow_le_rpow (by norm_num) ((le_div_iff₀ hp_pos).2 (by linarith))
            (mul_pos hs hp_pos).le
        have h2 : ((u / (p : ℝ)) ^ p) ^ s = (u ^ p) ^ s / ((p : ℝ) ^ p) ^ s := by
          rw [div_pow, Real.div_rpow (pow_nonneg (by linarith) p) (pow_nonneg hp_pos.le p)]
        exact h1.trans (h2 ▸ (hpow_ts t p ht0).symm ▸ div_le_div_of_nonneg_left (by positivity)
          (Real.rpow_pos_of_pos (by exact_mod_cast Nat.factorial_pos p) s)
          (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.factorial_le_pow p) hs.le))
      have hlog_ge : s * (p : ℝ) * Real.log 2 ≤
          Real.log (gevreySeq s 0 * (t : ℝ) ^ p / gevreySeq s p) := by
        rw [← Real.log_rpow (by norm_num)]
        exact Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _)
          (by simpa [gevreySeq_apply] using hterm)
      have hω_ge : s * (p : ℝ) * Real.log 2 ≤ (assocWeightFun (gevreySeq s) t : ℝ) := by
        have hle := assocFun_def (gevreySeq s) t ▸ le_iSup
          (fun q : ℕ ↦ ENNReal.ofReal (Real.log (gevreySeq s 0 * (t : ℝ) ^ q / gevreySeq s q))) p
        rw [assocFun_eq_coe_assocWeightFun (assofunctsectlemma_iii hlc.isPosSeq
          hlc.tendsto_root t)] at hle
        have hle' := ENNReal.toReal_mono ENNReal.coe_ne_top hle
        rw [ENNReal.coe_toReal, ENNReal.toReal_ofReal (le_trans (by positivity) hlog_ge)] at hle'
        exact hlog_ge.trans hle'
      have hslog : 0 < s * Real.log 2 := mul_pos hs (Real.log_pos (by norm_num))
      calc (idRpow s t : ℝ) = u := hid
        _ ≤ 4 * (p : ℝ) := hup.le
        _ = (4 / (s * Real.log 2)) * (s * (p : ℝ) * Real.log 2) := by field_simp [hslog.ne']
        _ ≤ C * (assocWeightFun (gevreySeq s) t : ℝ) :=
            mul_le_mul (le_max_right _ _) hω_ge (by positivity) (zero_le_one.trans hC1)
        _ ≤ C * (assocWeightFun (gevreySeq s) t : ℝ) + C :=
            le_add_of_nonneg_right (zero_le_one.trans hC1)
  · set u : ℝ := (t : ℝ) ^ (1 / s)
    have hbd : ∀ p : ℕ, Real.log (gevreySeq s 0 * (t : ℝ) ^ p / gevreySeq s p) ≤ s * u := fun p ↦ by
      rcases eq_or_ne t 0 with rfl | ht0
      · cases p with
        | zero =>
          simp only [gevreySeq_apply, Nat.factorial_zero, Nat.cast_one, Real.one_rpow,
            NNReal.coe_zero, pow_zero, mul_one, ne_eq, one_ne_zero, not_false_eq_true,
            div_self, Real.log_one]
          exact mul_nonneg hs.le (Real.rpow_nonneg (NNReal.coe_nonneg (0 : ℝ≥0)) _)
        | succ q =>
          simp only [gevreySeq_apply, Nat.factorial_zero, Nat.cast_one, Real.one_rpow,
            NNReal.coe_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            not_false_eq_true, zero_pow, mul_zero, zero_div, Real.log_zero]
          exact mul_nonneg hs.le (Real.rpow_nonneg (NNReal.coe_nonneg (0 : ℝ≥0)) _)
      · have htpos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht0)
        have hpow_s := Real.rpow_le_rpow
          (div_nonneg (pow_nonneg (Real.rpow_nonneg htpos.le _) p) (by positivity))
          (Real.pow_div_factorial_le_exp u (Real.rpow_nonneg htpos.le _) p) hs.le
        have htu : (u ^ p / (p.factorial : ℝ)) ^ s =
            gevreySeq s 0 * (t : ℝ) ^ p / gevreySeq s p := by
          rw [Real.div_rpow (pow_nonneg (Real.rpow_nonneg htpos.le _) p) (by positivity),
            hpow_ts t p (pos_iff_ne_zero.2 ht0)]
          simp [gevreySeq_apply]
        rw [htu, ← Real.exp_mul, mul_comm u s] at hpow_s
        exact (Real.log_le_log (div_pos (mul_pos (hlc.isPosSeq 0) (pow_pos htpos p))
          (hlc.isPosSeq p)) hpow_s).trans_eq (Real.log_exp _)
    have hω_le : (assocWeightFun (gevreySeq s) t : ℝ) ≤ s * u := by
      have hsup : assocFun (gevreySeq s) t ≤ ENNReal.ofReal (s * u) :=
        assocFun_def (gevreySeq s) t ▸ iSup_le fun p ↦ ENNReal.ofReal_le_ofReal (hbd p)
      rw [assocFun_eq_coe_assocWeightFun (assofunctsectlemma_iii hlc.isPosSeq hlc.tendsto_root t)]
        at hsup
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup
      rwa [ENNReal.coe_toReal, ENNReal.toReal_ofReal (mul_nonneg hs.le
        (Real.rpow_nonneg t.coe_nonneg _))] at h1
    exact hω_le.trans (le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_right (le_max_right 1 s) (idRpow s t).coe_nonneg)
      (zero_le_one.trans (le_max_left 1 s)))

lemma gammaIndex_assocWeightFun_gevreySeq {s : ℝ} (hs : 0 < s) :
    gammaIndex (assocWeightFun (gevreySeq s)) = ENNReal.ofReal s :=
  (gammaIndex_congr (isWeightFun_assocWeightFun (inLC_gevreySeq hs).isPosSeq
    (inLC_gevreySeq hs).tendsto_root) (isWeightFun_idRpow hs)
    (weightEquiv_assocWeightFun_gevreySeq hs)).trans (gammaIndex_idRpow hs)

lemma gammaBarIndex_assocWeightFun_gevreySeq {s : ℝ} (hs : 0 < s) :
    gammaBarIndex (assocWeightFun (gevreySeq s)) = ENNReal.ofReal s :=
  (gammaBarIndex_congr (isWeightFun_assocWeightFun (inLC_gevreySeq hs).isPosSeq
    (inLC_gevreySeq hs).tendsto_root) (isWeightFun_idRpow hs)
    (weightEquiv_assocWeightFun_gevreySeq hs)).trans (gammaBarIndex_idRpow hs)

/-! ### Comparison of Associated Functions (`assocfctrel`) -/

lemma assocFun_le_assocFun_mul_of_le_pow {M N : ℕ → ℝ} (hM : IsPosSeq M) (hN : IsPosSeq N)
    {C : ℝ≥0} (hC : ∀ p : ℕ, M p / M 0 ≤ (C : ℝ) ^ p * (N p / N 0)) (t : ℝ≥0) :
    assocFun N t ≤ assocFun M (t * C) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [assocFun_zero]; exact zero_le
  · have htR : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht0)
    rw [assocFun_def, assocFun_def]
    refine iSup_mono fun p ↦ ENNReal.ofReal_le_ofReal (Real.log_le_log
      (div_pos (mul_pos (hN 0) (pow_pos htR p)) (hN p)) ?_)
    rw [NNReal.coe_mul, mul_pow, div_le_div_iff₀ (hN p) (hM p)]
    calc N 0 * (t : ℝ) ^ p * M p
        = (t : ℝ) ^ p * (M 0 * N 0) * (M p / M 0) := by field_simp [hM.ne_zero 0]
      _ ≤ (t : ℝ) ^ p * (M 0 * N 0) * ((C : ℝ) ^ p * (N p / N 0)) :=
          mul_le_mul_of_nonneg_left (hC p)
            (mul_nonneg (pow_nonneg htR.le p) (mul_pos (hM 0) (hN 0)).le)
      _ = M 0 * ((t : ℝ) ^ p * (C : ℝ) ^ p) * N p := by field_simp [hN.ne_zero 0]

lemma assocFun_le_assocFun_mul_seqConstSup {M N : ℕ → ℝ} (hM : IsPosSeq M) (hN : IsPosSeq N)
    (hMN : SeqPreceq M N) (t : ℝ≥0) :
    assocFun N t ≤ assocFun M (t * (seqConstSup M N).toNNReal) := by
  have hlt := (seqPreceq_iff_seqConstSup_lt_top hM hN).1 hMN
  refine assocFun_le_assocFun_mul_of_le_pow hM hN (fun p ↦ ?_) t
  have h := hMN.div_zero_le_seqConstSup_pow hM hN p
  rwa [← ENNReal.coe_toReal, ENNReal.coe_toNNReal hlt.ne]

lemma assocfctrel_case_i {M N : ℕ → ℝ} (hM : IsPosSeq M) (hN : IsPosSeq N)
    (hMtop : seqIota M = ⊤) (hMN : SeqPreceq M N) :
    seqIota N = ⊤ ∧ ∀ t : ℝ≥0,
      assocFun N t < ⊤ ∧ assocFun M (t * (seqConstSup M N).toNNReal) < ⊤ := by
  have hNtop : seqIota N = ⊤ := by
    rcases eq_or_ne (seqConstLimsup M N) 0 with h0 | hpos
    · exact ((seqConstLimsup_eq_zero_iff_seqTriangle hM hN).1 h0).seqIota_eq_top hM hN
        (hMtop ▸ ENNReal.zero_lt_top)
    · have hlt := (seqPreceq_iff_seqConstLimsup_lt_top hM hN).1 hMN
      have hle := seqIota_le_seqConstLimsup_mul_seqIota hM hN (pos_iff_ne_zero.2 hpos) hlt
      rw [hMtop, top_le_iff] at hle
      by_contra hNne
      exact ENNReal.mul_ne_top hlt.ne hNne hle
  exact ⟨hNtop, fun t ↦ ⟨assocFun_lt_top_of_lt_seqIota hN (hNtop ▸ ENNReal.coe_lt_top),
    assocFun_lt_top_of_lt_seqIota hM (hMtop ▸ ENNReal.coe_lt_top)⟩⟩

lemma assocfctrel_case_ii {M N : ℕ → ℝ} (hM : IsPosSeq M) (hMlog : IsLogConvexSeq M)
    (hN : IsPosSeq N) (hNlog : IsLogConvexSeq N)
    (hMlt : seqIota M < ⊤) (hNtop : seqIota N = ⊤) :
    SeqTriangle M N ∧ seqConstLimsup M N = 0 ∧ (∀ t : ℝ≥0, assocFun N t < ⊤) ∧
      ∀ t : ℝ≥0, seqIota M < ((t * (seqConstSup M N).toNNReal : ℝ≥0) : ℝ≥0∞) →
        assocFun M (t * (seqConstSup M N).toNNReal) = ⊤ := by
  have htri := (seqIota_div_of_lt_top_of_eq_top hM hMlog hN hNlog hMlt hNtop).2
  exact ⟨htri, (seqConstLimsup_eq_zero_iff_seqTriangle hM hN).2 htri,
    fun t ↦ assocFun_lt_top_of_lt_seqIota hN (hNtop ▸ ENNReal.coe_lt_top),
    fun _ ht ↦ assofunctsectlemma_ii hM hMlt _ ht⟩

lemma assocfctrel_case_iii {M N : ℕ → ℝ} (hM : IsPosSeq M) (hMlog : IsLogConvexSeq M)
    (hN : IsPosSeq N) (hNlog : IsLogConvexSeq N)
    (hMlt : seqIota M < ⊤) (hNlt : seqIota N < ⊤) :
    SeqPreceq M N ∧ 0 < seqConstLimsup M N ∧ seqConstLimsup M N < ⊤ ∧
      ∀ t : ℝ≥0, seqIota N < (t : ℝ≥0∞) →
        assocFun N t = ⊤ ∧ assocFun M (t * (seqConstSup M N).toNNReal) = ⊤ := by
  have hMN := (seqIota_div_of_lt_top hM hMlog hN hNlog hMlt hNlt).2.1
  have hlt := (seqPreceq_iff_seqConstLimsup_lt_top hM hN).1 hMN
  have hpos : 0 < seqConstLimsup M N := by
    by_contra h0
    have htri := (seqConstLimsup_eq_zero_iff_seqTriangle hM hN).1 (le_antisymm (not_lt.1 h0) bot_le)
    exact hNlt.ne (htri.seqIota_eq_top hM hN (zero_lt_seqIota hM hMlog))
  refine ⟨hMN, hpos, hlt, fun t ht ↦ ⟨assofunctsectlemma_ii hN hNlt t ht, ?_⟩⟩
  have hsup_lt : seqConstSup M N < ⊤ := (seqPreceq_iff_seqConstSup_lt_top hM hN).1 hMN
  have hmul_lt : seqIota M < ((t * (seqConstSup M N).toNNReal : ℝ≥0) : ℝ≥0∞) := by
    calc seqIota M ≤ seqConstLimsup M N * seqIota N :=
          seqIota_le_seqConstLimsup_mul_seqIota hM hN hpos hlt
      _ ≤ seqConstSup M N * seqIota N := mul_le_mul' (seqConstLimsup_le_seqConstSup M N) le_rfl
      _ < seqConstSup M N * (t : ℝ≥0∞) :=
          ENNReal.mul_lt_mul_right (zero_lt_seqConstSup hM hN).ne' hsup_lt.ne ht
      _ = ((t * (seqConstSup M N).toNNReal : ℝ≥0) : ℝ≥0∞) := by
          rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hsup_lt.ne, mul_comm]
  exact assofunctsectlemma_ii hM hMlt _ hmul_lt

end AssociatedFunctions

end Papers.arxiv_2505_07497

end
