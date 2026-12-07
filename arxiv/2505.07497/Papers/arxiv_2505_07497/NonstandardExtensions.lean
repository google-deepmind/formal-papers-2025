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

public import Papers.arxiv_2505_07497.NonstandardCases

import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Non-Standard Upper Conjugate Regimes and Inversion Extensions

Formalization of Appendix A.2 (`nonstandardsection`) and Appendix A.3 (`invnonstandardsection`)
of Gerhard Schindl, *Generalized upper and lower Legendre conjugates for weight functions*
(`arXiv:2505.07497v2`).

## Main declarations

* `nonstandard_upperConj_eq_top_left`, `nonstandard_upperConj_eq_top_right`,
  `nonstandard_upperConj_finite_both`, `nonstandard_upperConj_seqIota_zero`: non-standard upper
  conjugate regimes (`0 < N_ι < M_ι = ∞`, `0 < M_ι < N_ι = ∞`, `0 < M_ι, N_ι < ∞`) and the
  extreme `seqIota = 0` cases.
* `propBomanLemma4combvar_i`, `propBomanLemma4combvar_ii`: non-standard weight-sequence
  inversion theorems extending Theorem `propBomanLemma4comb`.
* `propBomanLemma4combvar_ii_proof_counterexample`: explicit witness (`M = G^2`, `N = G^1`)
  showing that `M / N` log-convex and `N ≼ M` need not imply `((M / N)_ι)⁻¹ > 0` in the proof
  of Case I of Theorem `propBomanLemma4combvar` `(ii)`.

## Source correspondence

* `GeneralizedLegendreenvelope.tex`: Appendix A.2
  (`nonstandardsection`) and Appendix A.3 (`invnonstandardsection`).

## Formalization Notes

* Appendix A.3 (`invnonstandardsection`), Case I of the proof of Theorem `propBomanLemma4combvar`
  `(ii)` (`arXiv:2505.07497v2`): the proof states that `M / N` log-convex and `N ≼ M` imply
  `((M / N)_ι)⁻¹ > 0`. Whenever `N ◁ M`, one instead has `(M / N)_ι = +∞` and
  `((M / N)_ι)⁻¹ = 0`, as witnessed by `M = G^2`, `N = G^1` in
  `propBomanLemma4combvar_ii_proof_counterexample`. Theorem `propBomanLemma4combvar` `(ii)` itself
  remains valid because `ω_M ⋆̂ ω_N = ω_{M/N}` globally on `[0, ∞)` in both subcases.
-/

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

namespace Papers.arxiv_2505_07497

/-! ### Appendix A.2: Non-Standard Upper Conjugate (`nonstandardsection`) -/

section NonstandardUpper

private lemma upperConjEReal_assocFun_eq_iSup_lt {M N : ℕ → ℝ}
    (hM : IsPosSeq M) (hMlog : IsLogConvexSeq M)
    (hN : IsPosSeq N) (hNlog : IsLogConvexSeq N)
    (hNlt : seqIota N < ⊤) {t : ℝ≥0} (ht : 0 < t)
    (ht_lt : (t : ℝ≥0∞) * seqIota N < seqIota M) :
    upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t =
      ⨆ s : {s : ℝ≥0 // (s : ℝ≥0∞) < seqIota N * t},
        erealDiff (assocFun M s.1) (assocFun N (s.1 / t)) := by
  have hNι : 0 < seqIota N := zero_lt_seqIota hN hNlog
  have hNt_pos : (0 : ℝ≥0∞) < seqIota N * t :=
    ENNReal.mul_pos hNι.ne' (ENNReal.coe_ne_zero.2 ht.ne')
  have h0_le_rhs : (0 : EReal) ≤ ⨆ s : {s : ℝ≥0 // (s : ℝ≥0∞) < seqIota N * t},
      erealDiff (assocFun M s.1) (assocFun N (s.1 / t)) := by
    have h0 := le_iSup (fun s : {s : ℝ≥0 // (s : ℝ≥0∞) < seqIota N * t} ↦
      erealDiff (assocFun M s.1) (assocFun N (s.1 / t))) ⟨0, hNt_pos⟩
    simpa [assocFun_zero] using h0
  rw [upperConjEReal_pos _ _ ht]
  refine le_antisymm (iSup_le fun s ↦ ?_)
    (iSup_le fun s ↦ le_iSup (fun u ↦ erealDiff (assocFun M u) (assocFun N (u / t))) s.1)
  rcases lt_trichotomy (s : ℝ≥0∞) (seqIota N * t) with hs_lt | hs_eq | hs_gt
  · exact le_iSup (fun u : {u : ℝ≥0 // (u : ℝ≥0∞) < seqIota N * t} ↦
      erealDiff (assocFun M u.1) (assocFun N (u.1 / t))) ⟨s, hs_lt⟩
  · set s₀ : ℝ≥0 := (seqIota N).toNNReal * t
    have hs₀_eq : (s₀ : ℝ≥0∞) = seqIota N * t := by
      simp only [s₀, ENNReal.coe_mul, ENNReal.coe_toNNReal hNlt.ne]
    have hs_eq_s₀ : s = s₀ := ENNReal.coe_injective (hs_eq.trans hs₀_eq.symm)
    subst hs_eq_s₀
    have hs₀_pos : 0 < s₀ :=
      mul_pos (ENNReal.toNNReal_pos hNι.ne' hNlt.ne) ht
    have hst_eq : s₀ / t = (seqIota N).toNNReal := mul_div_cancel_right₀ _ ht.ne'
    rcases eq_or_ne (assocFun N (s₀ / t)) ⊤ with hNtop | hNfin
    · rcases eq_or_ne (assocFun M s₀) ⊤ with hMtop | hMne
      · simpa [hMtop, hNtop] using h0_le_rhs
      · simp [hNtop, hMne]
    · have hsM : ((seqIota N).toNNReal * t : ℝ≥0∞) < seqIota M := by
        rw [ENNReal.coe_toNNReal hNlt.ne, mul_comm]; exact ht_lt
      have hlim := tendsto_erealDiff_assocFun_nhdsLT hM hMlog hN hNlog hNlt ht hsM
        (hst_eq ▸ hNfin)
      have hnb : (𝓝[<] s₀).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs₀_pos⟩
      refine le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun u hu ↦ ?_)
      have hu_lt : (u : ℝ≥0∞) < seqIota N * t := hs₀_eq ▸ ENNReal.coe_lt_coe.2 hu
      exact le_iSup (fun v : {v : ℝ≥0 // (v : ℝ≥0∞) < seqIota N * t} ↦
        erealDiff (assocFun M v.1) (assocFun N (v.1 / t))) ⟨u, hu_lt⟩
  · have hdiv_gt : seqIota N < ((s / t : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_div ht.ne',
        ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.coe_ne_zero.2 ht.ne'))
          (Or.inl ENNReal.coe_ne_top)]
      exact hs_gt
    have hNtop : assocFun N (s / t) = ⊤ := assofunctsectlemma_ii hN hNlt (s / t) hdiv_gt
    rcases eq_or_ne (assocFun M s) ⊤ with hMtop | hMne
    · simpa [hMtop, hNtop] using h0_le_rhs
    · simp [hNtop, hMne]

private lemma erealDiff_sub_const_of_ne_top {x : ℝ≥0∞} {k : ℝ≥0∞} (hk : k ≠ ⊤) :
    erealDiff x k = (x : EReal) + ((-k.toReal : ℝ) : EReal) := by
  rcases eq_or_ne x ⊤ with rfl | hx
  · rw [erealDiff_top_of_ne_top hk, EReal.coe_ennreal_top, EReal.top_add_coe]
  · rw [erealDiff_def, ite_eq_right (fun hc ↦ hx hc.1), ite_eq_right hx, ite_eq_right hk,
      ← EReal.coe_ennreal_toReal hx, ← EReal.coe_add, sub_eq_add_neg]

private lemma tendsto_upperConjEReal_assocFun_nhdsLT {M N : ℕ → ℝ}
    (hM : IsPosSeq M) (hMlog : IsLogConvexSeq M) (hMlt : seqIota M < ⊤)
    (hN : IsPosSeq N) (hNlog : IsLogConvexSeq N) (hNlt : seqIota N < ⊤) :
    let c : ℝ≥0 := (seqIota M / seqIota N).toNNReal
    Tendsto (upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s))
      (𝓝[<] c) (𝓝 (upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) c)) := by
  intro c
  have hMι : 0 < seqIota M := zero_lt_seqIota hM hMlog
  have hNι : 0 < seqIota N := zero_lt_seqIota hN hNlog
  have hc_lt : seqIota M / seqIota N < ⊤ := ENNReal.div_lt_top hMlt.ne hNι.ne'
  have hc_pos_enn : 0 < seqIota M / seqIota N := ENNReal.div_pos hMι.ne' hNlt.ne
  have hc_pos : 0 < c := ENNReal.toNNReal_pos hc_pos_enn.ne' hc_lt.ne
  have hc_coe : (c : ℝ≥0∞) = seqIota M / seqIota N := ENNReal.coe_toNNReal hc_lt.ne
  have hmul_eq : (c : ℝ≥0∞) * seqIota N = seqIota M := by
    rw [hc_coe, ENNReal.div_mul_cancel hNι.ne' hNlt.ne]
  let f := upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s)
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rcases lt_or_ge a 0 with ha0 | ha_nn
    · filter_upwards [Ioo_mem_nhdsLT (half_lt_self hc_pos)] with t ⟨ht0, _⟩
      have ht_pos : 0 < t := (half_pos hc_pos).trans ht0
      have h0 : (0 : EReal) ≤ erealDiff (assocFun M 0) (assocFun N (0 / t)) := by
        simp [assocFun_zero]
      exact ha0.trans_le (h0.trans (le_upperConjEReal _ _ ht_pos 0))
    · rw [upperConjEReal_pos _ _ hc_pos] at ha
      obtain ⟨s, hs_gt⟩ := lt_iSup_iff.1 ha
      have hs_pos : 0 < s := by
        by_contra hs0
        have hs0' : s = 0 := le_antisymm (not_lt.1 hs0) bot_le
        subst hs0'
        simp only [zero_div, assocFun_zero, erealDiff_zero_right,
          EReal.coe_ennreal_zero] at hs_gt
        exact not_lt_of_ge ha_nn hs_gt
      have hs_le_M : (s : ℝ≥0∞) ≤ seqIota M := by
        by_contra hgt; push Not at hgt
        have hsc_gt : seqIota N < ((s / c : ℝ≥0) : ℝ≥0∞) := by
          rw [ENNReal.coe_div hc_pos.ne',
            ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.coe_ne_zero.2 hc_pos.ne'))
              (Or.inl ENNReal.coe_ne_top)]
          rwa [mul_comm, hmul_eq]
        rw [assofunctsectlemma_ii hM hMlt s hgt, assofunctsectlemma_ii hN hNlt (s / c) hsc_gt,
          erealDiff_top_top] at hs_gt
        exact not_lt_of_ge ha_nn hs_gt
      rcases lt_or_eq_of_le hs_le_M with hs_lt | hs_eq
      · have hsc_lt : ((s / c : ℝ≥0) : ℝ≥0∞) < seqIota N := by
          rw [ENNReal.coe_div hc_pos.ne',
            ENNReal.div_lt_iff (Or.inl (ENNReal.coe_ne_zero.2 hc_pos.ne'))
              (Or.inl ENNReal.coe_ne_top)]
          rwa [mul_comm, hmul_eq]
        have hMfin : assocFun M s ≠ ⊤ := (assocFun_lt_top_of_lt_seqIota hM hs_lt).ne
        have hNfin : assocFun N (s / c) ≠ ⊤ := (assocFun_lt_top_of_lt_seqIota hN hsc_lt).ne
        have hNcont := continuousAt_assocFun_of_lt_seqIota hN hNlog hsc_lt
        have hdiv : Tendsto (fun t : ℝ≥0 ↦ s / t) (𝓝[<] c) (𝓝 (s / c)) :=
          ((tendsto_const_nhds.div tendsto_id hc_pos.ne').mono_left nhdsWithin_le_nhds)
        have hNlim : Tendsto (fun t : ℝ≥0 ↦ assocFun N (s / t)) (𝓝[<] c)
            (𝓝 (assocFun N (s / c))) := hNcont.tendsto.comp hdiv
        have hNreal : Tendsto (fun t : ℝ≥0 ↦ (assocFun N (s / t)).toReal) (𝓝[<] c)
            (𝓝 (assocFun N (s / c)).toReal) :=
          (ENNReal.continuousAt_toReal hNfin).tendsto.comp hNlim
        have hlim_real : Tendsto (fun t : ℝ≥0 ↦
            (((assocFun M s).toReal - (assocFun N (s / t)).toReal : ℝ) : EReal))
            (𝓝[<] c) (𝓝 (erealDiff (assocFun M s) (assocFun N (s / c)))) := by
          have heq_c : erealDiff (assocFun M s) (assocFun N (s / c)) =
              (((assocFun M s).toReal - (assocFun N (s / c)).toReal : ℝ) : EReal) := by
            rw [erealDiff_def, ite_eq_right (fun hc ↦ hMfin hc.1), ite_eq_right hMfin,
              ite_eq_right hNfin]
          rw [heq_c]
          exact continuous_coe_real_ereal.continuousAt.tendsto.comp
            (tendsto_const_nhds.sub hNreal)
        have hopenN : IsOpen {u : ℝ≥0 | (u : ℝ≥0∞) < seqIota N} :=
          isOpen_Iio.preimage ENNReal.continuous_coe
        have hev_eq : (fun t : ℝ≥0 ↦ erealDiff (assocFun M s) (assocFun N (s / t))) =ᶠ[𝓝[<] c]
            fun t : ℝ≥0 ↦
              (((assocFun M s).toReal - (assocFun N (s / t)).toReal : ℝ) : EReal) := by
          filter_upwards [hdiv.eventually (hopenN.mem_nhds hsc_lt)] with t htN
          have hfinNt := (assocFun_lt_top_of_lt_seqIota hN htN).ne
          rw [erealDiff_def, ite_eq_right (fun hc ↦ hMfin hc.1), ite_eq_right hMfin,
            ite_eq_right hfinNt]
        have hlim := hlim_real.congr' hev_eq.symm
        filter_upwards [Ioo_mem_nhdsLT (half_lt_self hc_pos),
          hlim.eventually (Ioi_mem_nhds hs_gt)] with t ⟨ht0, _⟩ hlt_t
        exact hlt_t.trans_le (le_upperConjEReal _ _ ((half_pos hc_pos).trans ht0) s)
      · have hNfin : assocFun N (s / c) ≠ ⊤ := by
          intro htop
          rw [htop] at hs_gt
          rcases eq_or_ne (assocFun M s) ⊤ with hMtop | hMne
          · rw [hMtop, erealDiff_top_top] at hs_gt; exact not_lt_of_ge ha_nn hs_gt
          · rw [erealDiff_of_ne_top_top hMne] at hs_gt
            exact not_lt_of_ge (bot_le.trans ha_nn) hs_gt
        have hs_toNN : (seqIota M).toNNReal = s := by rw [← hs_eq, ENNReal.toNNReal_coe]
        have hMlim : Tendsto (assocFun M) (𝓝[<] s) (𝓝 (assocFun M s)) :=
          hs_toNN ▸ tendsto_assocFun_nhdsLT_seqIota hM hMlog hMlt
        have hu_tend : Tendsto (fun t : ℝ≥0 ↦ (s / c) * t) (𝓝[<] c) (𝓝[<] s) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun t ht ↦ ?_⟩
          · have hmul : (s / c) * c = s := div_mul_cancel₀ s hc_pos.ne'
            have ht0 : Tendsto (fun t : ℝ≥0 ↦ (s / c) * t) (𝓝[<] c) (𝓝 s) := by
              have ht1 := (tendsto_const_nhds (x := s / c).mul tendsto_id).mono_left
                (nhdsWithin_le_nhds (a := c) (s := Set.Iio c))
              rwa [hmul] at ht1
            exact ht0
          · calc (s / c) * t < (s / c) * c := mul_lt_mul_of_pos_left ht (div_pos hs_pos hc_pos)
              _ = s := div_mul_cancel₀ s hc_pos.ne'
        have hMlim_comp : Tendsto (fun t : ℝ≥0 ↦ (assocFun M ((s / c) * t) : EReal))
            (𝓝[<] c) (𝓝 (assocFun M s : EReal)) :=
          continuous_coe_ennreal_ereal.continuousAt.tendsto.comp (hMlim.comp hu_tend)
        set r : ℝ := (assocFun N (s / c)).toReal
        have hadd_cont : ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2)
            ((assocFun M s : EReal), ((-r : ℝ) : EReal)) :=
          EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
        have hdiff_lim : Tendsto (fun t : ℝ≥0 ↦
            erealDiff (assocFun M ((s / c) * t)) (assocFun N (s / c))) (𝓝[<] c)
            (𝓝 (erealDiff (assocFun M s) (assocFun N (s / c)))) := by
          simp_rw [erealDiff_sub_const_of_ne_top hNfin]
          exact (hadd_cont.tendsto.mono_left nhds_prod_eq.ge).comp
            (hMlim_comp.prodMk (tendsto_const_nhds (x := ((-r : ℝ) : EReal))))
        filter_upwards [Ioo_mem_nhdsLT (half_lt_self hc_pos),
          hdiff_lim.eventually (Ioi_mem_nhds hs_gt)] with t ⟨ht0, _⟩ hlt_t
        have ht_pos : 0 < t := (half_pos hc_pos).trans ht0
        have hdiv_u : ((s / c) * t) / t = s / c := mul_div_cancel_right₀ _ ht_pos.ne'
        have hle := le_upperConjEReal (fun u ↦ assocFun M u) (fun u ↦ assocFun N u)
          ht_pos ((s / c) * t)
        rw [hdiv_u] at hle
        exact hlt_t.trans_le hle
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (monotone_upperConjEReal (assocFun_monotone hN) ht.le).trans_lt hb

/-- Appendix A.2 `(a)`: non-standard upper Legendre conjugate regime `0 < N_ι < M_ι = ∞`. -/
theorem nonstandard_upperConj_eq_top_left {M N : ℕ → ℝ}
    (hM : IsPosSeq M) (hMlog : IsLogConvexSeq M) (hMtop : seqIota M = ⊤)
    (hN : IsPosSeq N) (hNlog : IsLogConvexSeq N) (hNlt : seqIota N < ⊤) :
    SeqTriangle N M ∧
      upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) 0 = 0 ∧
      (∀ t : ℝ≥0, 0 < t →
        upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t =
          ⨆ s : {s : ℝ≥0 // (s : ℝ≥0∞) < seqIota N * t},
            erealDiff (assocFun M s.1) (assocFun N (s.1 / t)) ∧
        (∀ s : ℝ≥0, assocFun M s ≤ assocFun M ((seqIota N).toNNReal * t) + assocFun N (s / t)) ∧
        upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t ≤
          (assocFun M ((seqIota N).toNNReal * t) : EReal) ∧
        upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t < ⊤) ∧
      (∀ t u : ℝ≥0, (seqIota N)⁻¹ < (t : ℝ≥0∞) → (seqIota N)⁻¹ < (u : ℝ≥0∞) →
        max (erealDiff (assocFun M t) (assocFun N u⁻¹))
          (erealDiff (assocFun M u) (assocFun N t⁻¹)) ≤
          upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) (t * u) ∧
        assocFun M t < ⊤ ∧ assocFun N u⁻¹ < ⊤ ∧ assocFun M u < ⊤ ∧ assocFun N t⁻¹ < ⊤) ∧
      (IsLogConvexSeq (M / N) →
        seqIota (M / N) = ⊤ ∧
        ∀ t : ℝ≥0, upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t =
          (assocFun (M / N) t : EReal)) := by
  have hdiv := seqIota_div_of_eq_top_of_lt_top hM hMlog hN hNlog hMtop hNlt
  refine ⟨hdiv.2, by simp [upperConjEReal_zero, assocFun_zero], fun t ht ↦ ?_,
    fun t u ht hu ↦ ?_, fun hdiv_log ↦ ⟨hdiv.1, fun t ↦ ?_⟩⟩
  · have htl : (t : ℝ≥0∞) * seqIota N < seqIota M := by
      rw [hMtop]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top hNlt
    have hiSup := upperConjEReal_assocFun_eq_iSup_lt hM hMlog hN hNlog hNlt ht htl
    set s₀ : ℝ≥0 := (seqIota N).toNNReal * t
    have hs₀_eq : (s₀ : ℝ≥0∞) = seqIota N * t := by
      simp only [s₀, ENNReal.coe_mul, ENNReal.coe_toNNReal hNlt.ne]
    have hbd : ∀ s : ℝ≥0, assocFun M s ≤ assocFun M s₀ + assocFun N (s / t) := fun s ↦ by
      rcases le_or_gt s s₀ with hs | hs
      · exact (assocFun_monotone hM hs).trans le_self_add
      · have hdiv_gt : seqIota N < ((s / t : ℝ≥0) : ℝ≥0∞) := by
          rw [ENNReal.coe_div ht.ne',
            ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.coe_ne_zero.2 ht.ne'))
              (Or.inl ENNReal.coe_ne_top)]
          rw [← hs₀_eq, ENNReal.coe_lt_coe]; exact hs
        rw [assofunctsectlemma_ii hN hNlt (s / t) hdiv_gt, add_top]; exact le_top
    have hle : upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t ≤
        (assocFun M s₀ : EReal) := by
      rw [hiSup]
      refine iSup_le fun s ↦ ?_
      have hs_le : s.1 ≤ s₀ := by
        rw [← ENNReal.coe_le_coe, hs₀_eq]; exact s.2.le
      calc erealDiff (assocFun M s.1) (assocFun N (s.1 / t))
          ≤ erealDiff (assocFun M s.1) 0 := erealDiff_anti_right bot_le
        _ = (assocFun M s.1 : EReal) := erealDiff_zero_right _
        _ ≤ (assocFun M s₀ : EReal) :=
            EReal.coe_ennreal_le_coe_ennreal_iff.2 (assocFun_monotone hM hs_le)
    have hfinM : assocFun M s₀ < ⊤ := assocFun_lt_top_of_lt_seqIota hM (hMtop ▸ ENNReal.coe_lt_top)
    exact ⟨hiSup, hbd, hle, hle.trans_lt (EReal.coe_ennreal_lt_coe_ennreal_iff.2 hfinM)⟩
  · have hinv_pos : 0 < (seqIota N)⁻¹ := ENNReal.inv_pos.2 hNlt.ne
    have ht0 : 0 < t := ENNReal.coe_pos.1 (hinv_pos.trans ht)
    have hu0 : 0 < u := ENNReal.coe_pos.1 (hinv_pos.trans hu)
    have ht_inv : ((t⁻¹ : ℝ≥0) : ℝ≥0∞) < seqIota N := by
      rw [ENNReal.coe_inv ht0.ne', ENNReal.inv_lt_iff_inv_lt]; exact ht
    have hu_inv : ((u⁻¹ : ℝ≥0) : ℝ≥0∞) < seqIota N := by
      rw [ENNReal.coe_inv hu0.ne', ENNReal.inv_lt_iff_inv_lt]; exact hu
    exact ⟨upperConjEReal_mul_ge _ _ ht0 hu0,
      assocFun_lt_top_of_lt_seqIota hM (hMtop ▸ ENNReal.coe_lt_top),
      assocFun_lt_top_of_lt_seqIota hN hu_inv,
      assocFun_lt_top_of_lt_seqIota hM (hMtop ▸ ENNReal.coe_lt_top),
      assocFun_lt_top_of_lt_seqIota hN ht_inv⟩
  · refine upperConjEReal_assocFun_eq_of_isLogConvexSeq hM hMlog hN hNlog hdiv_log
      (hdiv.1 ▸ ENNReal.coe_lt_top) ?_
    rcases eq_or_ne t 0 with rfl | ht0
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (hMtop ▸ ENNReal.mul_lt_top ENNReal.coe_lt_top hNlt))

/-- Appendix A.2 `(b)`: non-standard upper Legendre conjugate regime `0 < M_ι < N_ι = ∞`. -/
theorem nonstandard_upperConj_eq_top_right {M N : ℕ → ℝ}
    (hM : IsPosSeq M) (hMlog : IsLogConvexSeq M) (hMlt : seqIota M < ⊤)
    (hN : IsPosSeq N) (hNlog : IsLogConvexSeq N) (hNtop : seqIota N = ⊤) :
    ¬ SeqTriangle N M ∧ ¬ SeqPreceq N M ∧ seqIota (M / N) = 0 ∧
      upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) 0 = 0 ∧
      (∀ t : ℝ≥0, 0 < t →
        upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t = ⊤) ∧
      (∀ t : ℝ≥0, upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t =
        (assocFun (M / N) t : EReal)) := by
  have hdiv := seqIota_div_of_lt_top_of_eq_top hM hMlog hN hNlog hMlt hNtop
  have hnot_pre : ¬ SeqPreceq N M := by
    intro hpre
    have hlim_lt := (seqPreceq_iff_seqConstLimsup_lt_top hN hM).1 hpre
    have hntri : ¬ SeqTriangle N M := fun htri ↦ hdiv.2.asymm hM hN htri
    have hlim_pos : 0 < seqConstLimsup N M := by
      by_contra h0
      exact hntri ((seqConstLimsup_eq_zero_iff_seqTriangle hN hM).1
        (le_antisymm (not_lt.1 h0) bot_le))
    have hle := seqIota_le_seqConstLimsup_mul_seqIota hN hM hlim_pos hlim_lt
    rw [hNtop, top_le_iff] at hle
    exact (ENNReal.mul_lt_top hlim_lt hMlt).ne hle
  have htop : ∀ t : ℝ≥0, 0 < t →
      upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t = ⊤ := fun t ht ↦ by
    set s : ℝ≥0 := (seqIota M).toNNReal + 1
    have hsM : seqIota M < (s : ℝ≥0∞) := by
      rw [← ENNReal.coe_toNNReal hMlt.ne, ENNReal.coe_lt_coe]; exact lt_add_one _
    have hsN : assocFun N (s / t) ≠ ⊤ :=
      (assocFun_lt_top_of_lt_seqIota hN (hNtop ▸ ENNReal.coe_lt_top)).ne
    have hge := le_upperConjEReal (fun u ↦ assocFun M u) (fun u ↦ assocFun N u) ht s
    rw [assofunctsectlemma_ii hM hMlt s hsM, erealDiff_top_of_ne_top hsN] at hge
    exact top_le_iff.1 hge
  refine ⟨fun htri ↦ hdiv.2.asymm hM hN htri, hnot_pre, hdiv.1,
    by simp [upperConjEReal_zero, assocFun_zero], htop, fun t ↦ ?_⟩
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [upperConjEReal_zero, assocFun_zero]
  · have ht : 0 < t := pos_iff_ne_zero.2 ht0
    rw [htop t ht, (assocFun_of_seqIota_eq_zero (hM.div hN) hdiv.1).2 t ht, EReal.coe_ennreal_top]

/-- Appendix A.2 `(c)`: non-standard upper Legendre conjugate regime `0 < M_ι, N_ι < ∞`. -/
theorem nonstandard_upperConj_finite_both {M N : ℕ → ℝ}
    (hM : IsPosSeq M) (hMlog : IsLogConvexSeq M) (hMlt : seqIota M < ⊤)
    (hN : IsPosSeq N) (hNlog : IsLogConvexSeq N) (hNlt : seqIota N < ⊤) :
    let c : ℝ≥0 := (seqIota M / seqIota N).toNNReal
    ¬ SeqTriangle N M ∧ SeqPreceq N M ∧ SeqEquiv M N ∧
      seqIota (M / N) = seqIota M / seqIota N ∧
      (seqConstLimsup N M)⁻¹ = seqIota (M / N) ∧
      upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) 0 = 0 ∧
      (∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < seqIota M / seqIota N →
        upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t =
          ⨆ s : {s : ℝ≥0 // (s : ℝ≥0∞) < seqIota N * t},
            erealDiff (assocFun M s.1) (assocFun N (s.1 / t)) ∧
        upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t < ⊤ ∧
        upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t ≤
          (assocFun (M / N) t : EReal)) ∧
      Tendsto (upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s))
        (𝓝[<] c) (𝓝 (upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) c)) ∧
      (∀ t : ℝ≥0, seqIota M / seqIota N < (t : ℝ≥0∞) →
        upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t = ⊤ ∧
        assocFun (M / N) t = ⊤) ∧
      (IsLogConvexSeq (M / N) →
        (∀ t : ℝ≥0, (t : ℝ≥0∞) < seqIota (M / N) →
          upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t =
            (assocFun (M / N) t : EReal)) ∧
        upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) c =
          (assocFun (M / N) c : EReal) ∧
        (∀ t : ℝ≥0, upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t =
          (assocFun (M / N) t : EReal))) ∧
      (1 < seqIota M * seqIota N →
        (∃ t : ℝ≥0, (seqIota N)⁻¹ < (t : ℝ≥0∞) ∧
          ((t * t : ℝ≥0) : ℝ≥0∞) < seqIota M / seqIota N) ∧
        ∀ t u : ℝ≥0, (seqIota N)⁻¹ < (t : ℝ≥0∞) → (seqIota N)⁻¹ < (u : ℝ≥0∞) →
          ((t * u : ℝ≥0) : ℝ≥0∞) < seqIota M / seqIota N →
          max (erealDiff (assocFun M t) (assocFun N u⁻¹))
            (erealDiff (assocFun M u) (assocFun N t⁻¹)) ≤
            upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) (t * u) ∧
          assocFun M t < ⊤ ∧ assocFun N u⁻¹ < ⊤ ∧ assocFun M u < ⊤ ∧ assocFun N t⁻¹ < ⊤) := by
  intro c
  have hMι : 0 < seqIota M := zero_lt_seqIota hM hMlog
  have hNι : 0 < seqIota N := zero_lt_seqIota hN hNlog
  have hdiv := seqIota_div_of_lt_top hM hMlog hN hNlog hMlt hNlt
  have hntri : ¬ SeqTriangle N M := fun htri ↦
    hMlt.ne (htri.seqIota_eq_top hN hM hNι)
  have hinv_eq : (seqConstLimsup N M)⁻¹ = seqIota (M / N) :=
    inv_seqConstLimsup_eq_seqIota_div hM hN
  have hc_lt : seqIota M / seqIota N < ⊤ := ENNReal.div_lt_top hMlt.ne hNι.ne'
  have hc_pos_enn : 0 < seqIota M / seqIota N := ENNReal.div_pos hMι.ne' hNlt.ne
  have hc_pos : 0 < c := ENNReal.toNNReal_pos hc_pos_enn.ne' hc_lt.ne
  have hc_coe : (c : ℝ≥0∞) = seqIota M / seqIota N := ENNReal.coe_toNNReal hc_lt.ne
  have hbelow : ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < seqIota M / seqIota N →
      upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t =
        ⨆ s : {s : ℝ≥0 // (s : ℝ≥0∞) < seqIota N * t},
          erealDiff (assocFun M s.1) (assocFun N (s.1 / t)) ∧
      upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t < ⊤ ∧
      upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t ≤
        (assocFun (M / N) t : EReal) := by
    intro t ht hlt
    have hmul_lt : (t : ℝ≥0∞) * seqIota N < seqIota M := by
      rwa [← ENNReal.lt_div_iff_mul_lt (Or.inl hNι.ne') (Or.inl hNlt.ne)]
    have hle := upperConjEReal_assocFun_le hM hMlog hN hNlog ht (Or.inl hmul_lt)
    have hdiv_lt : (t : ℝ≥0∞) < seqIota (M / N) := by rwa [hdiv.1]
    have hfin_div : assocFun (M / N) t < ⊤ := assocFun_lt_top_of_lt_seqIota (hM.div hN) hdiv_lt
    exact ⟨upperConjEReal_assocFun_eq_iSup_lt hM hMlog hN hNlog hNlt ht hmul_lt,
      hle.trans_lt (EReal.coe_ennreal_lt_coe_ennreal_iff.2 hfin_div), hle⟩
  have habove : ∀ t : ℝ≥0, seqIota M / seqIota N < (t : ℝ≥0∞) →
      upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t = ⊤ ∧
      assocFun (M / N) t = ⊤ := fun t ht ↦
    ⟨upperConjEReal_assocFun_eq_top_of_inv_seqConstLimsup_lt hM hN hNlog
        (hinv_eq.symm ▸ hdiv.1.symm ▸ ht),
      assofunctsectlemma_ii (hM.div hN) (hdiv.1 ▸ hc_lt) t (hdiv.1 ▸ ht)⟩
  have hcont_c := tendsto_upperConjEReal_assocFun_nhdsLT hM hMlog hMlt hN hNlog hNlt
  refine ⟨hntri, hdiv.2.2, hdiv.2, hdiv.1, hinv_eq,
    by simp [upperConjEReal_zero, assocFun_zero], hbelow, hcont_c, habove,
    fun hdiv_log ↦ ?_, fun hgt1 ↦ ?_⟩
  · have heq_below : ∀ t : ℝ≥0, (t : ℝ≥0∞) < seqIota (M / N) →
        upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t =
          (assocFun (M / N) t : EReal) := by
      intro t ht
      rcases eq_or_ne t 0 with rfl | ht0
      · simp [upperConjEReal_zero, assocFun_zero]
      · have hmul_lt : (t : ℝ≥0∞) * seqIota N < seqIota M := by
          rw [← ENNReal.lt_div_iff_mul_lt (Or.inl hNι.ne') (Or.inl hNlt.ne), ← hdiv.1]; exact ht
        exact upperConjEReal_assocFun_eq_of_isLogConvexSeq hM hMlog hN hNlog hdiv_log ht
          (Or.inr (Or.inl hmul_lt))
    have hc_toNN : (seqIota (M / N)).toNNReal = c := by simp [c, hdiv.1]
    have hlim_rhs : Tendsto (fun t : ℝ≥0 ↦ (assocFun (M / N) t : EReal))
        (𝓝[<] c) (𝓝 (assocFun (M / N) c : EReal)) :=
      continuous_coe_ennreal_ereal.continuousAt.tendsto.comp
        (hc_toNN ▸ tendsto_assocFun_nhdsLT_seqIota (hM.div hN) hdiv_log (hdiv.1 ▸ hc_lt))
    have hev_eq : upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) =ᶠ[𝓝[<] c]
        fun t : ℝ≥0 ↦ (assocFun (M / N) t : EReal) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact heq_below t (hdiv.1 ▸ hc_coe ▸ ENNReal.coe_lt_coe.2 ht)
    have hnb : (𝓝[<] c).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hc_pos⟩
    have heq_c : upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) c =
        (assocFun (M / N) c : EReal) :=
      tendsto_nhds_unique (hcont_c.congr' hev_eq) hlim_rhs
    refine ⟨heq_below, heq_c, fun t ↦ ?_⟩
    rcases lt_trichotomy (t : ℝ≥0∞) (seqIota (M / N)) with hlt | heq | hgt
    · exact heq_below t hlt
    · have htc : t = c := by
        apply ENNReal.coe_injective
        rw [hc_coe, ← hdiv.1, heq]
      exact htc ▸ heq_c
    · have h := habove t (hdiv.1 ▸ hgt)
      rw [h.1, h.2, EReal.coe_ennreal_top]
  · set a : ℝ≥0 := (seqIota N)⁻¹.toNNReal
    have ha_lt_top : (seqIota N)⁻¹ < ⊤ := ENNReal.inv_lt_top.2 hNι
    have ha_coe : (a : ℝ≥0∞) = (seqIota N)⁻¹ := ENNReal.coe_toNNReal ha_lt_top.ne
    have hasq : a * a < c := by
      rw [← ENNReal.coe_lt_coe, ENNReal.coe_mul, ha_coe, hc_coe]
      calc (seqIota N)⁻¹ * (seqIota N)⁻¹
          = (seqIota N)⁻¹ * 1 * (seqIota N)⁻¹ := by rw [mul_one]
        _ < (seqIota N)⁻¹ * (seqIota M * seqIota N) * (seqIota N)⁻¹ := by
            refine ENNReal.mul_lt_mul_left (ENNReal.inv_ne_zero.2 hNlt.ne)
              ha_lt_top.ne ?_
            exact ENNReal.mul_lt_mul_right (ENNReal.inv_ne_zero.2 hNlt.ne) ha_lt_top.ne hgt1
        _ = seqIota M * (seqIota N * (seqIota N)⁻¹) * (seqIota N)⁻¹ := by ring
        _ = seqIota M / seqIota N := by
            rw [ENNReal.mul_inv_cancel hNι.ne' hNlt.ne, mul_one, div_eq_mul_inv]
    have hcont : ContinuousAt (fun x : ℝ≥0 ↦ x * x) a := continuousAt_id.mul continuousAt_id
    have hev : ∀ᶠ x in 𝓝[>] a, x * x < c :=
      (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hasq)
    have hnb' : (𝓝[>] a).NeBot := nhdsGT_neBot a
    obtain ⟨t₀, ht₀a, ht₀b⟩ := hnb'.nonempty_of_mem (inter_mem self_mem_nhdsWithin hev)
    refine ⟨⟨t₀, by rw [← ha_coe, ENNReal.coe_lt_coe]; exact ht₀a,
      by rw [← hc_coe, ENNReal.coe_lt_coe]; exact ht₀b⟩, fun t u ht hu htu ↦ ?_⟩
    have hinv_pos : 0 < (seqIota N)⁻¹ := ENNReal.inv_pos.2 hNlt.ne
    have ht0 : 0 < t := ENNReal.coe_pos.1 (hinv_pos.trans ht)
    have hu0 : 0 < u := ENNReal.coe_pos.1 (hinv_pos.trans hu)
    have ht_inv : ((t⁻¹ : ℝ≥0) : ℝ≥0∞) < seqIota N := by
      rw [ENNReal.coe_inv ht0.ne', ENNReal.inv_lt_iff_inv_lt]; exact ht
    have hu_inv : ((u⁻¹ : ℝ≥0) : ℝ≥0∞) < seqIota N := by
      rw [ENNReal.coe_inv hu0.ne', ENNReal.inv_lt_iff_inv_lt]; exact hu
    have htu_N : (t : ℝ≥0∞) * (u : ℝ≥0∞) * seqIota N < seqIota M := by
      rw [← ENNReal.coe_mul, ← ENNReal.lt_div_iff_mul_lt (Or.inl hNι.ne') (Or.inl hNlt.ne)]
      exact htu
    have htM : (t : ℝ≥0∞) < seqIota M := by
      calc (t : ℝ≥0∞) = (t : ℝ≥0∞) * ((seqIota N)⁻¹ * seqIota N) := by
            rw [ENNReal.inv_mul_cancel hNι.ne' hNlt.ne, mul_one]
        _ < (t : ℝ≥0∞) * ((u : ℝ≥0∞) * seqIota N) :=
            ENNReal.mul_lt_mul_right (ENNReal.coe_ne_zero.2 ht0.ne') ENNReal.coe_ne_top
              (ENNReal.mul_lt_mul_left hNι.ne' hNlt.ne hu)
        _ = (t : ℝ≥0∞) * (u : ℝ≥0∞) * seqIota N := by ring
        _ < seqIota M := htu_N
    have huM : (u : ℝ≥0∞) < seqIota M := by
      calc (u : ℝ≥0∞) = (u : ℝ≥0∞) * ((seqIota N)⁻¹ * seqIota N) := by
            rw [ENNReal.inv_mul_cancel hNι.ne' hNlt.ne, mul_one]
        _ < (u : ℝ≥0∞) * ((t : ℝ≥0∞) * seqIota N) :=
            ENNReal.mul_lt_mul_right (ENNReal.coe_ne_zero.2 hu0.ne') ENNReal.coe_ne_top
              (ENNReal.mul_lt_mul_left hNι.ne' hNlt.ne ht)
        _ = (t : ℝ≥0∞) * (u : ℝ≥0∞) * seqIota N := by ring
        _ < seqIota M := htu_N
    exact ⟨upperConjEReal_mul_ge _ _ ht0 hu0,
      assocFun_lt_top_of_lt_seqIota hM htM, assocFun_lt_top_of_lt_seqIota hN hu_inv,
      assocFun_lt_top_of_lt_seqIota hM huM, assocFun_lt_top_of_lt_seqIota hN ht_inv⟩

/-- Appendix A.2 (extreme `seqIota = 0` cases): behavior of `ω_M ⋆̂ ω_N` when `M_ι = 0` or
`N_ι = 0`. -/
theorem nonstandard_upperConj_seqIota_zero {M N : ℕ → ℝ} (hM : IsPosSeq M) (hN : IsPosSeq N) :
    (seqIota M = 0 → 0 < seqIota N →
      upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) 0 = 0 ∧
      (∀ t : ℝ≥0, 0 < t →
        upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t = ⊤) ∧
      ∀ t : ℝ≥0, upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t =
        (assocFun M t : EReal)) ∧
    (seqIota N = 0 → 0 < seqIota M →
      ∀ t : ℝ≥0, upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t = 0) ∧
    (seqIota M = 0 → seqIota N = 0 →
      ∀ t : ℝ≥0, upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t = 0) := by
  refine ⟨fun hM0 hNpos ↦ ?_, fun hN0 _ t ↦ ?_, fun hM0 hN0 t ↦ ?_⟩
  · have htop : ∀ t : ℝ≥0, 0 < t →
        upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t = ⊤ := fun t ht ↦ by
      obtain ⟨y, hy0, hyN⟩ := exists_between hNpos
      have hy_ne : y ≠ ⊤ := (lt_of_lt_of_le hyN le_top).ne
      set u₀ : ℝ≥0 := y.toNNReal
      have hu₀_pos : 0 < u₀ := ENNReal.toNNReal_pos hy0.ne' hy_ne
      have hu₀_lt : (u₀ : ℝ≥0∞) < seqIota N := by rwa [ENNReal.coe_toNNReal hy_ne]
      have hs_pos : 0 < t * u₀ := mul_pos ht hu₀_pos
      have hMtop : assocFun M (t * u₀) = ⊤ := (assocFun_of_seqIota_eq_zero hM hM0).2 _ hs_pos
      have hNfin : assocFun N ((t * u₀) / t) ≠ ⊤ := by
        rw [mul_div_cancel_left₀ _ ht.ne']
        exact (assocFun_lt_top_of_lt_seqIota hN hu₀_lt).ne
      have hge := le_upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) ht (t * u₀)
      rw [hMtop, erealDiff_top_of_ne_top hNfin] at hge
      exact top_le_iff.1 hge
    refine ⟨by simp [upperConjEReal_zero, assocFun_zero], htop, fun t ↦ ?_⟩
    rcases eq_or_ne t 0 with rfl | ht0
    · simp [upperConjEReal_zero, assocFun_zero]
    · have ht : 0 < t := pos_iff_ne_zero.2 ht0
      rw [htop t ht, (assocFun_of_seqIota_eq_zero hM hM0).2 t ht, EReal.coe_ennreal_top]
  · rcases eq_or_ne t 0 with rfl | ht0
    · simp [upperConjEReal_zero, assocFun_zero]
    · have ht : 0 < t := pos_iff_ne_zero.2 ht0
      refine le_antisymm ?_ ?_
      · rw [upperConjEReal_pos _ _ ht]
        refine iSup_le fun s ↦ ?_
        rcases eq_or_ne s 0 with rfl | hs0
        · simp [assocFun_zero]
        · have hNtop : assocFun N (s / t) = ⊤ :=
            (assocFun_of_seqIota_eq_zero hN hN0).2 _ (div_pos (pos_iff_ne_zero.2 hs0) ht)
          rcases eq_or_ne (assocFun M s) ⊤ with hMtop | hMne
          · simp [hMtop, hNtop]
          · simp [hNtop, hMne]
      · simpa [assocFun_zero] using
          le_upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) ht 0
  · rcases eq_or_ne t 0 with rfl | ht0
    · simp [upperConjEReal_zero, assocFun_zero]
    · have ht : 0 < t := pos_iff_ne_zero.2 ht0
      refine le_antisymm ?_ ?_
      · rw [upperConjEReal_pos _ _ ht]
        refine iSup_le fun s ↦ ?_
        rcases eq_or_ne s 0 with rfl | hs0
        · simp [assocFun_zero]
        · have hs : 0 < s := pos_iff_ne_zero.2 hs0
          rw [(assocFun_of_seqIota_eq_zero hM hM0).2 s hs,
            (assocFun_of_seqIota_eq_zero hN hN0).2 _ (div_pos hs ht), erealDiff_top_top]
      · simpa [assocFun_zero] using
          le_upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) ht 0

end NonstandardUpper

/-! ### Appendix A.3: Non-Standard Inversion Identities (`invnonstandardsection`) -/

section NonstandardInverse

/-- Appendix A.3, Theorem `propBomanLemma4combvar` `(i)`: for positive log-convex sequences
`M, N`, if `N_ι = ∞` then `(ω_M ⋆̌ ω_N) ⋆̂ ω_N = ω_M` on `[0, M_ι)`, and symmetrically if
`M_ι = ∞` then `(ω_M ⋆̌ ω_N) ⋆̂ ω_M = ω_N` on `[0, N_ι)`. -/
theorem propBomanLemma4combvar_i {M N : ℕ → ℝ}
    (hMpos : IsPosSeq M) (hMlog : IsLogConvexSeq M)
    (hNpos : IsPosSeq N) (hNlog : IsLogConvexSeq N) :
    (seqIota N = ⊤ → ∀ t : ℝ≥0, (t : ℝ≥0∞) < seqIota M →
      upperConjEReal (fun s ↦ lowerConjENN (assocFun M) (assocFun N) s)
        (fun s ↦ assocFun N s) t = (assocFun M t : EReal)) ∧
    (seqIota M = ⊤ → ∀ t : ℝ≥0, (t : ℝ≥0∞) < seqIota N →
      upperConjEReal (fun s ↦ lowerConjENN (assocFun M) (assocFun N) s)
        (fun s ↦ assocFun M s) t = (assocFun N t : EReal)) := by
  have hstep : ∀ {P Q : ℕ → ℝ},
      IsPosSeq P → IsLogConvexSeq P → IsPosSeq Q → IsLogConvexSeq Q → seqIota Q = ⊤ →
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < seqIota P →
      upperConjEReal (fun s ↦ lowerConjENN (assocFun P) (assocFun Q) s)
        (fun s ↦ assocFun Q s) t = (assocFun P t : EReal) := by
    intro P Q hPpos hPlog hQpos hQlog hQtop t ht
    have hPι : 0 < seqIota P := zero_lt_seqIota hPpos hPlog
    have hPQ_eq : (fun s ↦ lowerConjENN (assocFun P) (assocFun Q) s) = assocFun (P * Q) := by
      funext s
      have hs_lt : (s : ℝ≥0∞) < seqIota P * seqIota Q := by
        rw [hQtop, ENNReal.mul_top hPι.ne']; exact ENNReal.coe_lt_top
      exact (lowerConjENN_assocFun_eq_of_lt_seqIota_mul hPpos hPlog hQpos hQlog hs_lt).1.symm
    have hdiv_eq : (P * Q) / Q = P := funext fun p ↦ by
      simp only [Pi.div_apply, Pi.mul_apply]; exact mul_div_cancel_right₀ _ (hQpos.ne_zero p)
    have hPQι : seqIota (P * Q) = ⊤ := by
      rw [seqIota_mul_eq hPpos hPlog hQpos hQlog, hQtop, ENNReal.mul_top hPι.ne']
    have hup := upperConjEReal_assocFun_eq_of_isLogConvexSeq (hPpos.mul hQpos) (hPlog.mul hQlog)
      hQpos hQlog (by rw [hdiv_eq]; exact hPlog) (t := t) (by rw [hdiv_eq]; exact ht)
      (Or.inr (Or.inr ⟨hPQι, hQtop⟩))
    rw [hPQ_eq]
    rwa [hdiv_eq] at hup
  refine ⟨fun hNtop t ht ↦ hstep hMpos hMlog hNpos hNlog hNtop t ht,
    fun hMtop t ht ↦ ?_⟩
  have hcomm : (fun s ↦ lowerConjENN (assocFun M) (assocFun N) s) =
      fun s ↦ lowerConjENN (assocFun N) (assocFun M) s := lowerConjENN_comm _ _
  rw [hcomm]
  exact hstep hNpos hNlog hMpos hMlog hMtop t ht

/-- Appendix A.3, Theorem `propBomanLemma4combvar` `(ii)`: for positive log-convex sequences
`M, N` with `M_ι = ∞`, `M / N` log-convex, and `N ≼ M` (with `N_ι ∈ (0, ∞]` unrestricted),
`ω_M ⋆̂ ω_N = ω_{M/N}` globally on `[0, ∞)` and
`ω_M = ω_N ⋆̌ (ω_M ⋆̂ ω_N) = (ω_M ⋆̂ ω_N) ⋆̌ ω_N`. -/
theorem propBomanLemma4combvar_ii {M N : ℕ → ℝ}
    (hMpos : IsPosSeq M) (hMlog : IsLogConvexSeq M) (hMtop : seqIota M = ⊤)
    (hNpos : IsPosSeq N) (hNlog : IsLogConvexSeq N)
    (hdiv_log : IsLogConvexSeq (M / N)) (hpre : SeqPreceq N M) :
    let uConj : ℝ≥0 → ℝ≥0∞ := fun u ↦
      (upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) u).toENNReal
    (∀ t : ℝ≥0, (t : ℝ≥0∞) < seqIota (M / N) →
      (uConj t : EReal) = upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t ∧
      uConj t = assocFun (M / N) t) ∧
    (∀ t : ℝ≥0, upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t =
      (assocFun (M / N) t : EReal)) ∧
    (∀ t : ℝ≥0, assocFun M t = lowerConjENN (assocFun N) uConj t ∧
      lowerConjENN (assocFun N) uConj t = lowerConjENN uConj (assocFun N) t) := by
  intro uConj
  have hdiv_pos : IsPosSeq (M / N) := hMpos.div hNpos
  have hdiv_ι : 0 < seqIota (M / N) := zero_lt_seqIota hdiv_pos hdiv_log
  have hNι : 0 < seqIota N := zero_lt_seqIota hNpos hNlog
  have heq_global : ∀ t : ℝ≥0,
      upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t =
        (assocFun (M / N) t : EReal) := by
    rcases eq_top_or_lt_top (seqIota N) with hNtop | hNlt
    · intro t
      rcases lt_trichotomy (t : ℝ≥0∞) (seqIota (M / N)) with hlt | heq | hgt
      · exact upperConjEReal_assocFun_eq_of_isLogConvexSeq hMpos hMlog hNpos hNlog hdiv_log hlt
          (Or.inr (Or.inr ⟨hMtop, hNtop⟩))
      · have hdiv_lt : seqIota (M / N) < ⊤ := heq ▸ ENNReal.coe_lt_top
        have hc := (propBomanLemma4inv_c hMpos hMlog hMtop hNpos hNlog hNtop hpre).2.2.2 hdiv_log
        have ht_c : t = (seqIota (M / N)).toNNReal := by
          apply ENNReal.coe_injective; rw [ENNReal.coe_toNNReal hdiv_lt.ne, heq]
        exact ht_c ▸ (hc.2.2 hdiv_lt).2.2
      · have hth := (sequencenotslowly_II_threshold hMpos hNpos hNlog hpre).2.1
        have hgt' : (seqConstLimsup N M)⁻¹ < (t : ℝ≥0∞) := hth.symm ▸ hgt
        have hdiv_lt : seqIota (M / N) < ⊤ := hgt.trans ENNReal.coe_lt_top
        rw [upperConjEReal_assocFun_eq_top_of_inv_seqConstLimsup_lt hMpos hNpos hNlog hgt',
          assofunctsectlemma_ii hdiv_pos hdiv_lt t hgt, EReal.coe_ennreal_top]
    · exact (nonstandard_upperConj_eq_top_left hMpos hMlog hMtop hNpos hNlog hNlt).2.2.2.2
        hdiv_log |>.2
  have huConj_eq : uConj = assocFun (M / N) := funext fun t ↦ by
    simp only [uConj, heq_global t, EReal.toENNReal_coe]
  have hmul_eq : N * (M / N) = M := funext fun p ↦ by
    simp only [Pi.mul_apply, Pi.div_apply]; exact mul_div_cancel₀ _ (hNpos.ne_zero p)
  have hprod_top : seqIota N * seqIota (M / N) = ⊤ := by
    rcases eq_top_or_lt_top (seqIota N) with hNtop | hNlt
    · rw [hNtop, ENNReal.top_mul hdiv_ι.ne']
    · have hdiv_top := (seqIota_div_of_eq_top_of_lt_top hMpos hMlog hNpos hNlog hMtop hNlt).1
      rw [hdiv_top, ENNReal.mul_top hNι.ne']
  refine ⟨fun t _ ↦ ⟨by rw [heq_global t, huConj_eq], congrFun huConj_eq t⟩, heq_global,
    fun t ↦ ?_⟩
  rw [huConj_eq]
  have hlow := (lowerConjENN_assocFun_eq_of_lt_seqIota_mul hNpos hNlog hdiv_pos hdiv_log
    (hprod_top ▸ ENNReal.coe_lt_top : (t : ℝ≥0∞) < seqIota N * seqIota (M / N))).1
  rw [hmul_eq] at hlow
  exact ⟨hlow, congrFun (lowerConjENN_comm _ _) t⟩

/-- Counterexample witnessing the proof gap in Case I of Appendix A.3 (`propBomanLemma4combvar`
`(ii)`): for `M = G^2` and `N = G^1`, all standing hypotheses (`M, N` positive log-convex,
`M_ι = N_ι = +∞`, `M / N` log-convex, and `N ≼ M`) hold, yet `(M / N)_ι = +∞` so
`((M / N)_ι)⁻¹ = 0`, contradicting the proof's claim `((M / N)_ι)⁻¹ > 0`. -/
theorem propBomanLemma4combvar_ii_proof_counterexample :
    let M : ℕ → ℝ := gevreySeq 2
    let N : ℕ → ℝ := gevreySeq 1
    IsPosSeq M ∧ IsLogConvexSeq M ∧ seqIota M = ⊤ ∧
    IsPosSeq N ∧ IsLogConvexSeq N ∧ seqIota N = ⊤ ∧
    IsLogConvexSeq (M / N) ∧ SeqPreceq N M ∧
    seqIota (M / N) = ⊤ ∧ ¬ (0 : ℝ≥0∞) < (seqIota (M / N))⁻¹ := by
  intro M N
  have hM := inLC_gevreySeq (by norm_num : (0 : ℝ) < 2)
  have hN := inLC_gevreySeq (by norm_num : (0 : ℝ) < 1)
  have hdiv_eq : M / N = gevreySeq 1 := by
    simpa only [M, N, show (2 : ℝ) - 1 = 1 by norm_num] using gevreySeq_div_gevreySeq 2 1
  have hdiv_ι : seqIota (M / N) = ⊤ := hdiv_eq ▸ hN.seqIota_eq_top
  have hpre : SeqPreceq N M := by
    rw [seqPreceq_iff_exists hN.isPosSeq hM.isPosSeq]
    refine ⟨1, le_rfl, fun p ↦ ?_⟩
    simp only [gevreySeq_apply, Real.rpow_one, one_pow, one_mul]
    have hp1 : (1 : ℝ) ≤ (p.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos p
    simpa [sq] using mul_le_mul_of_nonneg_left hp1 (zero_le_one.trans hp1)
  exact ⟨hM.isPosSeq, hM.isLogConvexSeq, hM.seqIota_eq_top,
    hN.isPosSeq, hN.isLogConvexSeq, hN.seqIota_eq_top,
    hdiv_eq ▸ hN.isLogConvexSeq, hpre, hdiv_ι, by simp [hdiv_ι]⟩

end NonstandardInverse

end Papers.arxiv_2505_07497

end
