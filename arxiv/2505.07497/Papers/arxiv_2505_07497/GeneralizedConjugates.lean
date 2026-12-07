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

public import Papers.arxiv_2505_07497.AssociatedFunctions
public import Papers.arxiv_2505_07497.LowerConjugate
public import Papers.arxiv_2505_07497.UpperConjugate

/-!
# Generalized Conjugates of Associated Weight Functions (Part 1: Lower and Upper Conjugates)

Formalization of Sections 5.1, 5.2, and Appendix A.1–A.2 of Gerhard Schindl, *Generalized upper
and lower Legendre conjugates for weight functions* (`arXiv:2505.07497v2`).

## Main declarations

* Section 5.1 & Appendix A.1 (`propBomanLemma4`, `sequencelowerlemma1`,
  `sequencelowercommlemma`, `exoticlowertrafolemma`): `lowerConj_assocWeightFun_eq`,
  `lowerConjENN_assocFun_eq_of_lt_seqIota_mul`, `lowerConjENN_assocFun_eq_top_of_gt`,
  `lowerConjENN_assocFun_comm`, `lowerConjENN_assocFun_of_seqIota_zero`.
* Section 5.2 & Appendix A.2 (`sequencenotslowly`, `sequencenotslowlycor`, `propBomanLemma4inv`):
  `seqTriangle_iff_assocFun_bound`, `seqPreceq_iff_assocFun_bound`,
  `not_isWeightFun_upperConj_assocWeightFun_self`, `upperConjEReal_assocFun_le`,
  `upperConjEReal_assocFun_eq_of_isLogConvexSeq`, and Gevrey index example `uppertrafoGevreyex`.

## Source correspondence

* `GeneralizedLegendreenvelope.tex`, Section 5.1 (`lowertrafosect`),
  Section 5.2 (`uppertrafosect`), and Appendix A.1–A.2 (`nonstandardlowersection`,
  `nonstandardsection`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

namespace Papers.arxiv_2505_07497

section LowerAssociatedConjugates

private lemma iInf_assocFun_seqIota_pos {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hlog : IsLogConvexSeq M) :
    ⨅ s : {s : ℝ≥0 // 0 < s ∧ (s : ℝ≥0∞) < seqIota M}, assocFun M s.1 = 0 := by
  have hι : 0 < seqIota M := zero_lt_seqIota hM hlog
  have hinf : 0 < seqInf M := (zero_lt_seqInf_iff_zero_lt_seqIota hM).2 hι
  rcases eq_or_ne (seqInf M) ⊤ with htop | hne
  · exact le_antisymm
      ((iInf_le (fun s : {s : ℝ≥0 // 0 < s ∧ (s : ℝ≥0∞) < seqIota M} ↦ assocFun M s.1)
        ⟨1, zero_lt_one,
          (eq_top_iff.2 (htop ▸ seqInf_le_seqIota M)) ▸ ENNReal.coe_lt_top⟩).trans
        (le_of_eq (assocFun_eq_zero_of_le_seqInf hM (by simp [htop]))))
      (le_iInf fun _ ↦ zero_le)
  · have hinf_pos : 0 < (seqInf M).toNNReal := ENNReal.toNNReal_pos hinf.ne' hne
    set t₀ : ℝ≥0 := (seqInf M).toNNReal / 2
    have ht₀_inf : (t₀ : ℝ≥0∞) < seqInf M := by
      rw [← ENNReal.coe_toNNReal hne, ENNReal.coe_lt_coe]; exact half_lt_self hinf_pos
    exact le_antisymm
      ((iInf_le (fun s : {s : ℝ≥0 // 0 < s ∧ (s : ℝ≥0∞) < seqIota M} ↦ assocFun M s.1)
        ⟨t₀, half_pos hinf_pos, ht₀_inf.trans_le (seqInf_le_seqIota M)⟩).trans
        (le_of_eq (assocFun_eq_zero_of_le_seqInf hM ht₀_inf.le)))
      (le_iInf fun _ ↦ zero_le)

/-- Natural open interval `I_t = (t * N_ι⁻¹, M_ι)` in `ℝ≥0`. -/
def seqConjInterval (M N : ℕ → ℝ) (t : ℝ≥0) : Set ℝ≥0 :=
  {s : ℝ≥0 | (t : ℝ≥0∞) * (seqIota N)⁻¹ < (s : ℝ≥0∞) ∧ (s : ℝ≥0∞) < seqIota M}

lemma seqConjInterval_def (M N : ℕ → ℝ) (t : ℝ≥0) :
    seqConjInterval M N t =
      {s : ℝ≥0 | (t : ℝ≥0∞) * (seqIota N)⁻¹ < (s : ℝ≥0∞) ∧ (s : ℝ≥0∞) < seqIota M} := rfl

lemma seqConjInterval_nonempty {M N : ℕ → ℝ} (hM : 0 < seqIota M) (hN : 0 < seqIota N)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < seqIota M * seqIota N) :
    (seqConjInterval M N t).Nonempty := by
  have hlt : (t : ℝ≥0∞) * (seqIota N)⁻¹ < seqIota M := by
    rcases eq_or_ne (seqIota N) ⊤ with hNt | hNn
    · simp [hNt, hM]
    · rw [← div_eq_mul_inv, ENNReal.div_lt_iff (Or.inl hN.ne') (Or.inl hNn)]; exact ht
  obtain ⟨y, hy1, hy2⟩ := exists_between hlt
  have hy_ne : y ≠ ⊤ := (lt_of_lt_of_le hy2 le_top).ne
  refine ⟨y.toNNReal, ?_, ?_⟩ <;> rwa [ENNReal.coe_toNNReal hy_ne]

lemma seqConjInterval_eq_Ioi_of_seqIota_top {M N : ℕ → ℝ}
    (hM : seqIota M = ⊤) (hN : seqIota N = ⊤) (t : ℝ≥0) :
    seqConjInterval M N t = Set.Ioi 0 := by
  ext s; simp [seqConjInterval, hM, hN, ENNReal.coe_lt_top, ENNReal.coe_pos]

private lemma assocFun_mul_le_add_div {M N : ℕ → ℝ} (hM : IsPosSeq M) (hN : IsPosSeq N)
    (t : ℝ≥0) {s : ℝ≥0} (hs : 0 < s) :
    assocFun (M * N) t ≤ assocFun M s + assocFun N (t / s) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [assocFun_zero]
  · have htR : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht0)
    have hsR : (0 : ℝ) < (s : ℝ) := NNReal.coe_pos.2 hs
    rw [assocFun_def]; refine iSup_le fun p ↦ ?_
    rcases eq_or_ne (assocFun M s) ⊤ with hMs | hMs
    · simp [hMs]
    · rcases eq_or_ne (assocFun N (t / s)) ⊤ with hNs | hNs
      · simp [hNs]
      · have hlogM : Real.log (M 0 * (s : ℝ) ^ p / M p) ≤ (assocFun M s).toReal := by
          have := ENNReal.toReal_mono hMs (assocFun_def M s ▸ le_iSup
            (fun q : ℕ ↦ ENNReal.ofReal (Real.log (M 0 * (s : ℝ) ^ q / M q))) p)
          rw [ENNReal.toReal_ofReal'] at this; exact (le_max_left _ _).trans this
        have hlogN : Real.log (N 0 * ((t / s : ℝ≥0) : ℝ) ^ p / N p) ≤
            (assocFun N (t / s)).toReal := by
          have := ENNReal.toReal_mono hNs (assocFun_def N (t / s) ▸ le_iSup
            (fun q : ℕ ↦ ENNReal.ofReal (Real.log (N 0 * ((t / s : ℝ≥0) : ℝ) ^ q / N q))) p)
          rw [ENNReal.toReal_ofReal'] at this; exact (le_max_left _ _).trans this
        have hsum_log : Real.log ((M * N) 0 * (t : ℝ) ^ p / (M * N) p) =
            Real.log (M 0 * (s : ℝ) ^ p / M p) +
              Real.log (N 0 * ((t / s : ℝ≥0) : ℝ) ^ p / N p) := by
          rw [NNReal.coe_div, div_pow, ← Real.log_mul
            (div_pos (mul_pos (hM 0) (pow_pos hsR p)) (hM p)).ne'
            (div_pos (mul_pos (hN 0) (div_pos (pow_pos htR p) (pow_pos hsR p))) (hN p)).ne']
          congr 1; simp only [Pi.mul_apply]; field_simp [hsR.ne', (hM p).ne', (hN p).ne']
        calc ENNReal.ofReal (Real.log ((M * N) 0 * (t : ℝ) ^ p / (M * N) p))
            ≤ ENNReal.ofReal ((assocFun M s).toReal + (assocFun N (t / s)).toReal) :=
              ENNReal.ofReal_le_ofReal (by rw [hsum_log]; linarith)
          _ = assocFun M s + assocFun N (t / s) := by
              rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
                ENNReal.ofReal_toReal hMs, ENNReal.ofReal_toReal hNs]

private lemma interp_geometric_bounds {a b c d t : ℝ} (ha : 0 < a) (hb : a ≤ b)
    (hc : 0 < c) (hd : c ≤ d) (ht1 : a * c ≤ t) (ht2 : t ≤ b * d) :
    ∃ s : ℝ, 0 < s ∧ a ≤ s ∧ s ≤ b ∧ c ≤ t / s ∧ t / s ≤ d := by
  have hac_pos : 0 < a * c := mul_pos ha hc
  have hd_pos : 0 < d := hc.trans_le hd
  rcases eq_or_ne (a * c) (b * d) with heq | hne
  · have hteq : t = a * c := le_antisymm (ht2.trans heq.symm.le) ht1
    refine ⟨a, ha, le_rfl, hb, ?_, ?_⟩
    · rw [hteq, mul_div_cancel_left₀ _ ha.ne']
    · rw [hteq, mul_div_cancel_left₀ _ ha.ne']; exact hd
  · have hlt : a * c < b * d := lt_of_le_of_ne (mul_le_mul hb hd hc.le (ha.trans_le hb).le) hne
    have hlog_pos : 0 < Real.log (b * d) - Real.log (a * c) :=
      sub_pos.2 (Real.log_lt_log hac_pos hlt)
    set θ : ℝ := (Real.log t - Real.log (a * c)) / (Real.log (b * d) - Real.log (a * c))
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.2 (Real.log_le_log hac_pos ht1)) hlog_pos.le
    have hθ1 : θ ≤ 1 :=
      (div_le_one hlog_pos).2 (sub_le_sub_right (Real.log_le_log (hac_pos.trans_le ht1) ht2) _)
    set s : ℝ := a ^ (1 - θ) * b ^ θ
    have hs_pos : 0 < s :=
      mul_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos (ha.trans_le hb) _)
    have hlog_s : Real.log s = (1 - θ) * Real.log a + θ * Real.log b := by
      rw [Real.log_mul (Real.rpow_pos_of_pos ha _).ne'
        (Real.rpow_pos_of_pos (ha.trans_le hb) _).ne',
        Real.log_rpow ha, Real.log_rpow (ha.trans_le hb)]
    have hlog_t : Real.log t = (1 - θ) * Real.log (a * c) + θ * Real.log (b * d) := by
      have hmul : θ * (Real.log (b * d) - Real.log (a * c)) = Real.log t - Real.log (a * c) :=
        div_mul_cancel₀ _ hlog_pos.ne'
      linarith
    have hlog_ts : Real.log (t / s) = (1 - θ) * Real.log c + θ * Real.log d := by
      rw [Real.log_div (hac_pos.trans_le ht1).ne' hs_pos.ne', hlog_t, hlog_s,
        Real.log_mul ha.ne' hc.ne', Real.log_mul (ha.trans_le hb).ne' hd_pos.ne']
      ring
    have hs_ge : a ≤ s := by
      rw [← Real.log_le_log_iff ha hs_pos, hlog_s]; nlinarith [Real.log_le_log ha hb]
    have hs_le : s ≤ b := by
      rw [← Real.log_le_log_iff hs_pos (ha.trans_le hb), hlog_s]
      nlinarith [Real.log_le_log ha hb]
    have hts_pos : 0 < t / s := div_pos (hac_pos.trans_le ht1) hs_pos
    have hts_ge : c ≤ t / s := by
      rw [← Real.log_le_log_iff hc hts_pos, hlog_ts]; nlinarith [Real.log_le_log hc hd]
    have hts_le : t / s ≤ d := by
      rw [← Real.log_le_log_iff hts_pos hd_pos, hlog_ts]
      nlinarith [Real.log_le_log hc hd]
    exact ⟨s, hs_pos, hs_ge, hs_le, hts_ge, hts_le⟩

private lemma seqQuot_pos_le_seqIota {M : ℕ → ℝ} (hM : IsPosSeq M) (hlog : IsLogConvexSeq M)
    {p : ℕ} (hp : 1 ≤ p) : ENNReal.ofReal (seqQuot M p) ≤ seqIota M := by
  refine ge_of_tendsto (tendsto_seqQuot_seqIota hM hlog)
    ((eventually_ge_atTop p).mono fun q hq ↦ ?_)
  exact ENNReal.ofReal_le_ofReal (seqQuot_mono hM hlog hp hq)

private lemma iInf_seqConjInterval_le_of_left_or_right {M N : ℕ → ℝ}
    (hM : IsPosSeq M) (hMlog : IsLogConvexSeq M)
    (hN : IsPosSeq N) (hNlog : IsLogConvexSeq N)
    {t s₀ : ℝ≥0} (ht : 0 < t) (hs₀ : 0 < s₀)
    (hs₀_mem : (t : ℝ≥0∞) * (seqIota N)⁻¹ ≤ (s₀ : ℝ≥0∞) ∧ (s₀ : ℝ≥0∞) ≤ seqIota M)
    (ht_lt : (t : ℝ≥0∞) < seqIota M * seqIota N) :
    ⨅ s : seqConjInterval M N t, assocFun M s.1 + assocFun N (t / s.1) ≤
      assocFun M s₀ + assocFun N (t / s₀) := by
  have hMι : 0 < seqIota M := zero_lt_seqIota hM hMlog
  have hNι : 0 < seqIota N := zero_lt_seqIota hN hNlog
  by_cases hI : s₀ ∈ seqConjInterval M N t
  · exact iInf_le (fun s : seqConjInterval M N t ↦ assocFun M s.1 + assocFun N (t / s.1))
      ⟨s₀, hI⟩
  · have hleft_le_right : (t : ℝ≥0∞) * (seqIota N)⁻¹ < seqIota M := by
      rcases eq_or_ne (seqIota N) ⊤ with hNt | hNn
      · simp [hNt, hMι]
      · rw [← div_eq_mul_inv, ENNReal.div_lt_iff (Or.inl hNι.ne') (Or.inl hNn)]; exact ht_lt
    have hnot_both : ¬ ((s₀ : ℝ≥0∞) = (t : ℝ≥0∞) * (seqIota N)⁻¹ ∧ (s₀ : ℝ≥0∞) = seqIota M) :=
      fun h ↦ hleft_le_right.ne (h.1.symm.trans h.2)
    have hadd_cont : ∀ ε : ℝ, 0 < ε → ∃ s ∈ seqConjInterval M N t,
        assocFun M s + assocFun N (t / s) ≤
          assocFun M s₀ + assocFun N (t / s₀) + ENNReal.ofReal ε := by
      intro ε hε
      simp only [seqConjInterval, Set.mem_ofPred_eq, not_and, not_lt] at hI
      by_cases hright : (s₀ : ℝ≥0∞) = seqIota M
      · have hleft : (t : ℝ≥0∞) * (seqIota N)⁻¹ < (s₀ : ℝ≥0∞) := by
          rcases lt_or_eq_of_le hs₀_mem.1 with h1 | h1; · exact h1
          · exact absurd ⟨h1.symm, hright⟩ hnot_both
        have hM_lt : seqIota M < ⊤ := hright ▸ ENNReal.coe_lt_top
        have hMs₀ : (seqIota M).toNNReal = s₀ := by rw [← hright, ENNReal.toNNReal_coe]
        have hts₀_lt : ((t / s₀ : ℝ≥0) : ℝ≥0∞) < seqIota N := by
          rw [ENNReal.coe_div hs₀.ne', ENNReal.div_lt_iff (Or.inl (ENNReal.coe_ne_zero.2 hs₀.ne'))
            (Or.inl ENNReal.coe_ne_top)]
          rw [hright, mul_comm]; exact ht_lt
        have hMlim : Tendsto (assocFun M) (𝓝[<] s₀) (𝓝 (assocFun M s₀)) :=
          hMs₀ ▸ tendsto_assocFun_nhdsLT_seqIota hM hMlog hM_lt
        have hNcont : ContinuousAt (assocFun N) (t / s₀) := by
          have hsub : (fun x : ℝ≥0 ↦ (assocWeightFun N x : ℝ≥0∞)) =ᶠ[𝓝 (t / s₀)] assocFun N := by
            filter_upwards [(isOpen_Iio.preimage ENNReal.continuous_coe).mem_nhds hts₀_lt] with x hx
            exact (assocFun_eq_coe_assocWeightFun (assocFun_lt_top_of_lt_seqIota hN hx)).symm
          have hcN := (continuousOn_assocWeightFun_below_seqIota hN hNlog (t / s₀)
            hts₀_lt).continuousAt ((isOpen_Iio.preimage ENNReal.continuous_coe).mem_nhds hts₀_lt)
          have hlim_coe := (ENNReal.continuous_coe.continuousAt.tendsto.comp hcN.tendsto).congr'
            hsub
          rwa [← assocFun_eq_coe_assocWeightFun
            (assocFun_lt_top_of_lt_seqIota hN hts₀_lt)] at hlim_coe
        have hdiv_tend : Tendsto (fun s : ℝ≥0 ↦ assocFun M s + assocFun N (t / s)) (𝓝[<] s₀)
            (𝓝 (assocFun M s₀ + assocFun N (t / s₀))) := by
          have hdiv : Tendsto (fun s : ℝ≥0 ↦ t / s) (𝓝[<] s₀) (𝓝 (t / s₀)) :=
            (tendsto_const_nhds.div tendsto_id hs₀.ne').mono_left nhdsWithin_le_nhds
          exact hMlim.add (hNcont.tendsto.comp hdiv)
        have hnb : (𝓝[<] s₀).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs₀⟩
        have hI_mem : {s : ℝ≥0 | s ∈ seqConjInterval M N t} ∈ 𝓝[<] s₀ := by
          have hopen : IsOpen {s : ℝ≥0 | (t : ℝ≥0∞) * (seqIota N)⁻¹ < (s : ℝ≥0∞)} :=
            isOpen_Ioi.preimage ENNReal.continuous_coe
          filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hleft), self_mem_nhdsWithin] with
            s hs1 hs2
          exact ⟨hs1, hright ▸ ENNReal.coe_lt_coe.2 hs2⟩
        by_cases htop_sum : assocFun M s₀ + assocFun N (t / s₀) + ENNReal.ofReal ε = ⊤
        · obtain ⟨s, hs⟩ := hnb.nonempty_of_mem hI_mem
          exact ⟨s, hs, htop_sum ▸ le_top⟩
        · have hMne : assocFun M s₀ ≠ ⊤ := fun h ↦ by simp [h] at htop_sum
          have hsum_lt : assocFun M s₀ + assocFun N (t / s₀) <
              assocFun M s₀ + assocFun N (t / s₀) + ENNReal.ofReal ε :=
            ENNReal.lt_add_right
              (ENNReal.add_ne_top.2 ⟨hMne, (assocFun_lt_top_of_lt_seqIota hN hts₀_lt).ne⟩)
              (ENNReal.ofReal_pos.2 hε).ne'
          obtain ⟨s, hs1, hs2⟩ := hnb.nonempty_of_mem
            (inter_mem hI_mem (hdiv_tend.eventually (gt_mem_nhds hsum_lt)))
          exact ⟨s, hs1, hs2.le⟩
      · have hright_lt : (s₀ : ℝ≥0∞) < seqIota M := lt_of_le_of_ne hs₀_mem.2 hright
        have hleft_eq : (s₀ : ℝ≥0∞) = (t : ℝ≥0∞) * (seqIota N)⁻¹ := by
          rcases lt_or_eq_of_le hs₀_mem.1 with h1 | h1
          · exact absurd (hI h1) (not_le_of_gt hright_lt)
          · exact h1.symm
        have hN_ne : seqIota N ≠ ⊤ := fun htop ↦ by simp [htop, hs₀.ne'] at hleft_eq
        have htu_eq : ((t / s₀ : ℝ≥0) : ℝ≥0∞) = seqIota N := by
          rw [ENNReal.coe_div hs₀.ne', hleft_eq, div_eq_mul_inv, ENNReal.mul_inv
            (Or.inl (ENNReal.coe_ne_zero.2 ht.ne')) (Or.inl ENNReal.coe_ne_top), inv_inv,
            ← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.2 ht.ne') ENNReal.coe_ne_top,
            one_mul]
        have hN_lt : seqIota N < ⊤ := htu_eq ▸ ENNReal.coe_lt_top
        have hN_toNN : (seqIota N).toNNReal = t / s₀ := by rw [← htu_eq, ENNReal.toNNReal_coe]
        have hMcont : ContinuousAt (assocFun M) s₀ := by
          have hsub : (fun x : ℝ≥0 ↦ (assocWeightFun M x : ℝ≥0∞)) =ᶠ[𝓝 s₀] assocFun M := by
            filter_upwards [(isOpen_Iio.preimage ENNReal.continuous_coe).mem_nhds hright_lt] with
              x hx
            exact (assocFun_eq_coe_assocWeightFun (assocFun_lt_top_of_lt_seqIota hM hx)).symm
          have hcM := (continuousOn_assocWeightFun_below_seqIota hM hMlog s₀
            hright_lt).continuousAt
            ((isOpen_Iio.preimage ENNReal.continuous_coe).mem_nhds hright_lt)
          have hlim_coe := (ENNReal.continuous_coe.continuousAt.tendsto.comp hcM.tendsto).congr'
            hsub
          rwa [← assocFun_eq_coe_assocWeightFun
            (assocFun_lt_top_of_lt_seqIota hM hright_lt)] at hlim_coe
        have hNlim : Tendsto (assocFun N) (𝓝[<] (t / s₀)) (𝓝 (assocFun N (t / s₀))) :=
          hN_toNN ▸ tendsto_assocFun_nhdsLT_seqIota hN hNlog hN_lt
        have hdiv_tend : Tendsto (fun s : ℝ≥0 ↦ assocFun M s + assocFun N (t / s)) (𝓝[>] s₀)
            (𝓝 (assocFun M s₀ + assocFun N (t / s₀))) := by
          have hdiv : Tendsto (fun s : ℝ≥0 ↦ t / s) (𝓝[>] s₀) (𝓝[<] (t / s₀)) := by
            refine tendsto_nhdsWithin_iff.2 ⟨(tendsto_const_nhds.div tendsto_id hs₀.ne').mono_left
              nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun s hs ↦ ?_⟩
            exact div_lt_div_of_pos_left ht hs₀ hs
          exact (hMcont.tendsto.mono_left nhdsWithin_le_nhds).add (hNlim.comp hdiv)
        have hnb : (𝓝[>] s₀).NeBot := nhdsGT_neBot s₀
        have hI_mem : {s : ℝ≥0 | s ∈ seqConjInterval M N t} ∈ 𝓝[>] s₀ := by
          have hopen : IsOpen {s : ℝ≥0 | (s : ℝ≥0∞) < seqIota M} :=
            isOpen_Iio.preimage ENNReal.continuous_coe
          filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hright_lt), self_mem_nhdsWithin] with
            s hs1 hs2
          exact ⟨hleft_eq ▸ ENNReal.coe_lt_coe.2 hs2, hs1⟩
        by_cases htop_sum : assocFun M s₀ + assocFun N (t / s₀) + ENNReal.ofReal ε = ⊤
        · obtain ⟨s, hs⟩ := hnb.nonempty_of_mem hI_mem
          exact ⟨s, hs, htop_sum ▸ le_top⟩
        · have hne_N : assocFun N (t / s₀) ≠ ⊤ := fun h ↦ by simp [h] at htop_sum
          have hsum_lt : assocFun M s₀ + assocFun N (t / s₀) <
              assocFun M s₀ + assocFun N (t / s₀) + ENNReal.ofReal ε :=
            ENNReal.lt_add_right
              (ENNReal.add_ne_top.2 ⟨(assocFun_lt_top_of_lt_seqIota hM hright_lt).ne, hne_N⟩)
              (ENNReal.ofReal_pos.2 hε).ne'
          obtain ⟨s, hs1, hs2⟩ := hnb.nonempty_of_mem
            (inter_mem hI_mem (hdiv_tend.eventually (gt_mem_nhds hsum_lt)))
          exact ⟨s, hs1, hs2.le⟩
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨s, hs_mem, hs_le⟩ := hadd_cont (ε : ℝ) (NNReal.coe_pos.2 hε)
    rw [ENNReal.ofReal_coe_nnreal] at hs_le
    exact (iInf_le (fun u : seqConjInterval M N t ↦ assocFun M u.1 + assocFun N (t / u.1))
      ⟨s, hs_mem⟩).trans hs_le

/-- Theorem `propBomanLemma4` extended to all non-degenerate log-convex sequences (`M_ι, N_ι > 0`):
on `[0, M_ι * N_ι)`, `ω_{M·N}(t) = (ω_M ⋆̌ ω_N)(t) = inf_{s ∈ I_t} (ω_M(s) + ω_N(t/s))`. -/
theorem lowerConjENN_assocFun_eq_of_lt_seqIota_mul {M N : ℕ → ℝ}
    (hM : IsPosSeq M) (hMlog : IsLogConvexSeq M)
    (hN : IsPosSeq N) (hNlog : IsLogConvexSeq N)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < seqIota M * seqIota N) :
    assocFun (M * N) t = lowerConjENN (assocFun M) (assocFun N) t ∧
      assocFun (M * N) t =
        ⨅ s : seqConjInterval M N t, assocFun M s.1 + assocFun N (t / s.1) := by
  have hMNpos : IsPosSeq (M * N) := hM.mul hN
  have hMNlog : IsLogConvexSeq (M * N) := hMlog.mul hNlog
  have hMι : 0 < seqIota M := zero_lt_seqIota hM hMlog
  have hNι : 0 < seqIota N := zero_lt_seqIota hN hNlog
  have hle_full : assocFun (M * N) t ≤ lowerConjENN (assocFun M) (assocFun N) t := by
    rcases eq_or_ne t 0 with rfl | ht0
    · simp [assocFun_zero]
    · rw [lowerConjENN_pos _ _ (pos_iff_ne_zero.2 ht0)]
      exact le_iInf fun s ↦ assocFun_mul_le_add_div hM hN t s.2
  have hle_int : lowerConjENN (assocFun M) (assocFun N) t ≤
      ⨅ s : seqConjInterval M N t, assocFun M s.1 + assocFun N (t / s.1) := by
    rcases eq_or_ne t 0 with rfl | ht0
    · simp [lowerConjENN_zero, assocFun_zero]
    · rw [lowerConjENN_pos _ _ (pos_iff_ne_zero.2 ht0)]
      refine le_iInf fun s ↦ ?_
      exact iInf_le (fun u : {u : ℝ≥0 // 0 < u} ↦ assocFun M u.1 + assocFun N (t / u.1))
        ⟨s.1, ENNReal.coe_pos.1 (lt_of_le_of_lt bot_le s.2.1)⟩
  suffices hrev : ⨅ s : seqConjInterval M N t, assocFun M s.1 + assocFun N (t / s.1) ≤
      assocFun (M * N) t from
    ⟨le_antisymm hle_full (hle_int.trans hrev), le_antisymm (hle_full.trans hle_int) hrev⟩
  have hι_eq : seqIota (M * N) = seqIota M * seqIota N := seqIota_mul_eq hM hMlog hN hNlog
  have ht_ι : (t : ℝ≥0∞) < seqIota (M * N) := hι_eq ▸ ht
  rcases assocFun_eq_piecewise_of_lt_seqIota hMNpos hMNlog ht_ι with h0 | ⟨p, hp1, hpt, htp, heq⟩
  · rw [h0.2]
    rcases eq_or_ne t 0 with rfl | ht0
    · have heq0 : ⨅ s : seqConjInterval M N 0, assocFun M s.1 + assocFun N (0 / s.1) =
          ⨅ s : {s : ℝ≥0 // 0 < s ∧ (s : ℝ≥0∞) < seqIota M}, assocFun M s.1 := by
        let e : seqConjInterval M N 0 ≃ {s : ℝ≥0 // 0 < s ∧ (s : ℝ≥0∞) < seqIota M} :=
          ⟨fun s ↦ ⟨s.1, ENNReal.coe_pos.1 (by simpa using s.2.1), s.2.2⟩,
            fun s ↦ ⟨s.1, by simpa using ENNReal.coe_pos.2 s.2.1, s.2.2⟩,
            fun _ ↦ rfl, fun _ ↦ rfl⟩
        rw [← e.iInf_comp]; refine iInf_congr fun s ↦ ?_; simp [assocFun_zero, e]
      rw [heq0, iInf_assocFun_seqIota_pos hM hMlog]
    · have htpos : 0 < t := pos_iff_ne_zero.2 ht0
      have hq1 : (t : ℝ) ≤ seqQuot M 1 * seqQuot N 1 := by
        have h := h0.1; rw [seqQuot_mul] at h; exact h
      have hM1 : 0 < seqQuot M 1 := seqQuot_pos hM 1
      have hN1 : 0 < seqQuot N 1 := seqQuot_pos hN 1
      have hM1_ι : ENNReal.ofReal (seqQuot M 1) ≤ seqIota M := by
        rw [← seqInf_eq_seqQuot_one hM hMlog]; exact seqInf_le_seqIota M
      have hN1_ι : ENNReal.ofReal (seqQuot N 1) ≤ seqIota N := by
        rw [← seqInf_eq_seqQuot_one hN hNlog]; exact seqInf_le_seqIota N
      set μ₁ : ℝ≥0 := Real.toNNReal (seqQuot M 1)
      have hμ₁_pos : 0 < μ₁ := Real.toNNReal_pos.2 hM1
      have hμ₁_R : (μ₁ : ℝ) = seqQuot M 1 := Real.coe_toNNReal _ hM1.le
      have hts_le : ((t / μ₁ : ℝ≥0) : ℝ) ≤ seqQuot N 1 := by
        rw [NNReal.coe_div, hμ₁_R, div_le_iff₀ hM1, mul_comm]; exact hq1
      have hμ₁_zero : assocFun M μ₁ = 0 :=
        assocFun_eq_zero_of_le_seqQuot_one hM hMlog hμ₁_R.le
      have hν₁_zero : assocFun N (t / μ₁) = 0 :=
        assocFun_eq_zero_of_le_seqQuot_one hN hNlog hts_le
      have hμ₁_mem : (t : ℝ≥0∞) * (seqIota N)⁻¹ ≤ (μ₁ : ℝ≥0∞) ∧ (μ₁ : ℝ≥0∞) ≤ seqIota M := by
        refine ⟨?_, ?_⟩
        · have h1 : (t : ℝ≥0∞) ≤ (μ₁ : ℝ≥0∞) * seqIota N := by
            calc (t : ℝ≥0∞) ≤ (μ₁ : ℝ≥0∞) * ENNReal.ofReal (seqQuot N 1) := by
                  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
                    ← ENNReal.ofReal_mul (NNReal.coe_nonneg _), hμ₁_R]
                  exact ENNReal.ofReal_le_ofReal hq1
              _ ≤ (μ₁ : ℝ≥0∞) * seqIota N := mul_le_mul_right hN1_ι _
          rcases eq_or_ne (seqIota N) ⊤ with hNt | hNn
          · simp [hNt]
          · rw [← div_eq_mul_inv, ENNReal.div_le_iff_le_mul (Or.inl hNι.ne') (Or.inl hNn)]
            exact h1
        · rwa [← ENNReal.ofReal_coe_nnreal, hμ₁_R]
      calc ⨅ s : seqConjInterval M N t, assocFun M s.1 + assocFun N (t / s.1)
          ≤ assocFun M μ₁ + assocFun N (t / μ₁) :=
            iInf_seqConjInterval_le_of_left_or_right hM hMlog hN hNlog htpos hμ₁_pos hμ₁_mem ht
        _ = 0 := by rw [hμ₁_zero, hν₁_zero, zero_add]
  · rw [heq]
    have htpos : 0 < t := NNReal.coe_pos.1 ((seqQuot_pos hMNpos p).trans_le hpt)
    have ha : 0 < seqQuot M p := seqQuot_pos hM p
    have hb : seqQuot M p ≤ seqQuot M (p + 1) := seqQuot_mono hM hMlog hp1 (Nat.le_succ p)
    have hc : 0 < seqQuot N p := seqQuot_pos hN p
    have hd : seqQuot N p ≤ seqQuot N (p + 1) := seqQuot_mono hN hNlog hp1 (Nat.le_succ p)
    have hpt' : seqQuot M p * seqQuot N p ≤ (t : ℝ) := by
      have h := hpt; rw [seqQuot_mul] at h; exact h
    have htp' : (t : ℝ) ≤ seqQuot M (p + 1) * seqQuot N (p + 1) := by
      have h := htp; rw [seqQuot_mul] at h; exact h
    obtain ⟨sR, hsR_pos, hsR_a, hsR_b, htsR_c, htsR_d⟩ :=
      interp_geometric_bounds ha hb hc hd hpt' htp'
    set s₀ : ℝ≥0 := Real.toNNReal sR
    have hs₀_pos : 0 < s₀ := Real.toNNReal_pos.2 hsR_pos
    have hs₀_R : (s₀ : ℝ) = sR := Real.coe_toNNReal sR hsR_pos.le
    have hts₀_R : ((t / s₀ : ℝ≥0) : ℝ) = (t : ℝ) / sR := by rw [NNReal.coe_div, hs₀_R]
    have hMs₀ := assocFun_eq_of_mem_Icc_seqQuot hM hMlog hp1 (hs₀_R.symm ▸ hsR_a)
      (hs₀_R.symm ▸ hsR_b)
    have hNts₀ := assocFun_eq_of_mem_Icc_seqQuot hN hNlog hp1 (hts₀_R.symm ▸ htsR_c)
      (hts₀_R.symm ▸ htsR_d)
    have hs₀_le_ι : (s₀ : ℝ≥0∞) ≤ seqIota M := by
      calc (s₀ : ℝ≥0∞) ≤ ENNReal.ofReal (seqQuot M (p + 1)) := by
            rw [← ENNReal.ofReal_coe_nnreal, hs₀_R]; exact ENNReal.ofReal_le_ofReal hsR_b
        _ ≤ seqIota M := seqQuot_pos_le_seqIota hM hMlog (by omega)
    have hts₀_le_ι : ((t / s₀ : ℝ≥0) : ℝ≥0∞) ≤ seqIota N := by
      calc ((t / s₀ : ℝ≥0) : ℝ≥0∞) ≤ ENNReal.ofReal (seqQuot N (p + 1)) := by
            rw [← ENNReal.ofReal_coe_nnreal, hts₀_R]; exact ENNReal.ofReal_le_ofReal htsR_d
        _ ≤ seqIota N := seqQuot_pos_le_seqIota hN hNlog (by omega)
    have hleft_mem : (t : ℝ≥0∞) * (seqIota N)⁻¹ ≤ (s₀ : ℝ≥0∞) := by
      have h1 : (t : ℝ≥0∞) ≤ (s₀ : ℝ≥0∞) * seqIota N := by
        calc (t : ℝ≥0∞) = (s₀ : ℝ≥0∞) * ((t / s₀ : ℝ≥0) : ℝ≥0∞) := by
              rw [ENNReal.coe_div hs₀_pos.ne',
                ENNReal.mul_div_cancel (ENNReal.coe_ne_zero.2 hs₀_pos.ne') ENNReal.coe_ne_top]
          _ ≤ (s₀ : ℝ≥0∞) * seqIota N := mul_le_mul_right hts₀_le_ι _
      rcases eq_or_ne (seqIota N) ⊤ with hNt | hNn
      · simp [hNt]
      · rw [← div_eq_mul_inv, ENNReal.div_le_iff_le_mul (Or.inl hNι.ne') (Or.inl hNn)]
        exact h1
    have hsum_eq : assocFun M s₀ + assocFun N (t / s₀) =
        ENNReal.ofReal (Real.log ((M * N) 0 * (t : ℝ) ^ p / (M * N) p)) := by
      have hdivM : 1 ≤ M 0 * (s₀ : ℝ) ^ p / M p := by
        rw [one_le_div (hM p)]
        have hpR : (0 : ℝ) < p := by exact_mod_cast hp1
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (div_pos (hM p) (hM 0)).le _)
          ((hMlog.root_le_seqQuot hM hp1).trans (hs₀_R.symm ▸ hsR_a)) hpR.le
        rw [← Real.rpow_mul (div_pos (hM p) (hM 0)).le, inv_mul_cancel₀ hpR.ne', Real.rpow_one,
          Real.rpow_natCast, div_le_iff₀ (hM 0)] at hpow
        linarith
      have hdivN : 1 ≤ N 0 * ((t / s₀ : ℝ≥0) : ℝ) ^ p / N p := by
        rw [one_le_div (hN p)]
        have hpR : (0 : ℝ) < p := by exact_mod_cast hp1
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (div_pos (hN p) (hN 0)).le _)
          ((hNlog.root_le_seqQuot hN hp1).trans (hts₀_R.symm ▸ htsR_c)) hpR.le
        rw [← Real.rpow_mul (div_pos (hN p) (hN 0)).le, inv_mul_cancel₀ hpR.ne', Real.rpow_one,
          Real.rpow_natCast, div_le_iff₀ (hN 0)] at hpow
        linarith
      rw [hMs₀, hNts₀, ← ENNReal.ofReal_add (Real.log_nonneg hdivM) (Real.log_nonneg hdivN)]
      congr 1
      have htR : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.2 htpos
      have hsR : (0 : ℝ) < (s₀ : ℝ) := NNReal.coe_pos.2 hs₀_pos
      have htsR : (0 : ℝ) < ((t / s₀ : ℝ≥0) : ℝ) := NNReal.coe_pos.2 (div_pos htpos hs₀_pos)
      rw [← Real.log_mul (div_pos (mul_pos (hM 0) (pow_pos hsR p)) (hM p)).ne'
        (div_pos (mul_pos (hN 0) (pow_pos htsR p)) (hN p)).ne']
      congr 1; simp only [Pi.mul_apply, NNReal.coe_div, div_pow]
      field_simp [hsR.ne', (hM p).ne', (hN p).ne']
    calc ⨅ s : seqConjInterval M N t, assocFun M s.1 + assocFun N (t / s.1)
        ≤ assocFun M s₀ + assocFun N (t / s₀) :=
          iInf_seqConjInterval_le_of_left_or_right hM hMlog hN hNlog htpos hs₀_pos
            ⟨hleft_mem, hs₀_le_ι⟩ ht
      _ = ENNReal.ofReal (Real.log ((M * N) 0 * (t : ℝ) ^ p / (M * N) p)) := hsum_eq

/-- Theorem `propBomanLemma4` in the standard setting `M_ι = N_ι = ∞` on `ℝ≥0`. -/
theorem lowerConj_assocWeightFun_eq {M N : ℕ → ℝ} (hM : IsPosSeq M) (hMlog : IsLogConvexSeq M)
    (hMtop : seqIota M = ⊤) (hN : IsPosSeq N) (hNlog : IsLogConvexSeq N)
    (hNtop : seqIota N = ⊤) (t : ℝ≥0) :
    assocWeightFun (M * N) t = lowerConj (assocWeightFun M) (assocWeightFun N) t := by
  have hMNtop : seqIota (M * N) = ⊤ := by
    rw [seqIota_mul_eq hM hMlog hN hNlog, hMtop, hNtop, ENNReal.top_mul_top]
  have ht_lt : (t : ℝ≥0∞) < seqIota M * seqIota N := by
    rw [hMtop, hNtop, ENNReal.top_mul_top]; exact ENNReal.coe_lt_top
  have heq := (lowerConjENN_assocFun_eq_of_lt_seqIota_mul hM hMlog hN hNlog ht_lt).1
  apply ENNReal.coe_injective
  have htM : Tendsto (fun p : ℕ ↦ (M p) ^ ((p : ℝ)⁻¹)) atTop atTop :=
    (seqIota_eq_top_iff_tendsto hM).1 hMtop
  have htN : Tendsto (fun p : ℕ ↦ (N p) ^ ((p : ℝ)⁻¹)) atTop atTop :=
    (seqIota_eq_top_iff_tendsto hN).1 hNtop
  have htMN : Tendsto (fun p : ℕ ↦ ((M * N) p) ^ ((p : ℝ)⁻¹)) atTop atTop :=
    (seqIota_eq_top_iff_tendsto (hM.mul hN)).1 hMNtop
  rw [← assocFun_eq_coe_assocWeightFun_of_tendsto (hM.mul hN) htMN t, heq,
    coe_lowerConj_eq_lowerConjENN]
  congr 1 <;> funext s
  · exact assocFun_eq_coe_assocWeightFun_of_tendsto hM htM s
  · exact assocFun_eq_coe_assocWeightFun_of_tendsto hN htN s

/-- Appendix A.1, Lemma `sequencelowerlemma1` `(c)`: when `M_ι, N_ι ∈ (0, ∞)` and
`t > M_ι * N_ι`, `lowerConjENN (assocFun M) (assocFun N) t = ∞`. -/
lemma lowerConjENN_assocFun_eq_top_of_gt {M N : ℕ → ℝ} (hM : IsPosSeq M) (hN : IsPosSeq N)
    (hMlt : seqIota M < ⊤) (hNlt : seqIota N < ⊤)
    {t : ℝ≥0} (ht : seqIota M * seqIota N < (t : ℝ≥0∞)) :
    lowerConjENN (assocFun M) (assocFun N) t = ⊤ := by
  have ht0 : 0 < t := ENNReal.coe_pos.1 (lt_of_le_of_lt bot_le ht)
  rw [lowerConjENN_pos _ _ ht0, iInf_eq_top]
  intro s
  by_cases hsM : seqIota M < (s.1 : ℝ≥0∞)
  · simp [assofunctsectlemma_ii hM hMlt s.1 hsM]
  · push Not at hsM
    have hs_ne : (s.1 : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 s.2.ne'
    have hdiv_gt : seqIota N < ((t / s.1 : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_div s.2.ne',
        ENNReal.lt_div_iff_mul_lt (Or.inl hs_ne) (Or.inl ENNReal.coe_ne_top)]
      calc seqIota N * (s.1 : ℝ≥0∞) ≤ seqIota N * seqIota M := mul_le_mul_right hsM _
        _ = seqIota M * seqIota N := mul_comm _ _
        _ < (t : ℝ≥0∞) := ht
    simp [assofunctsectlemma_ii hN hNlt (t / s.1) hdiv_gt]

/-- Appendix A.1, Lemma `sequencelowercommlemma`: commutativity of `lowerConjENN` on `assocFun`
for all non-degenerate log-convex sequences on `[0, M_ι * N_ι)`. -/
lemma lowerConjENN_assocFun_comm {M N : ℕ → ℝ}
    (hM : IsPosSeq M) (hMlog : IsLogConvexSeq M)
    (hN : IsPosSeq N) (hNlog : IsLogConvexSeq N)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < seqIota M * seqIota N) :
    lowerConjENN (assocFun M) (assocFun N) t = lowerConjENN (assocFun N) (assocFun M) t := by
  have ht' : (t : ℝ≥0∞) < seqIota N * seqIota M := by rwa [mul_comm]
  rw [← (lowerConjENN_assocFun_eq_of_lt_seqIota_mul hM hMlog hN hNlog ht).1,
    ← (lowerConjENN_assocFun_eq_of_lt_seqIota_mul hN hNlog hM hMlog ht').1, mul_comm]

/-- Appendix A.1, Lemma `exoticlowertrafolemma`: when `M_ι = 0` or `N_ι = 0`,
`lowerConjENN (assocFun M) (assocFun N) 0 = 0` and equals `∞` for all `t > 0`. -/
lemma lowerConjENN_assocFun_of_seqIota_zero {M N : ℕ → ℝ} (hM : IsPosSeq M) (hN : IsPosSeq N)
    (h0 : seqIota M = 0 ∨ seqIota N = 0) :
    lowerConjENN (assocFun M) (assocFun N) 0 = 0 ∧
      ∀ t : ℝ≥0, 0 < t → lowerConjENN (assocFun M) (assocFun N) t = ⊤ := by
  refine ⟨by simp [lowerConjENN_zero, assocFun_zero], fun t ht ↦ ?_⟩
  rw [lowerConjENN_pos _ _ ht, iInf_eq_top]
  intro s
  rcases h0 with hM0 | hN0
  · simp [(assocFun_of_seqIota_eq_zero hM hM0).2 s.1 s.2]
  · simp [(assocFun_of_seqIota_eq_zero hN hN0).2 (t / s.1) (div_pos ht s.2)]

end LowerAssociatedConjugates

/-! ### Generalized Upper Legendre Conjugate of Associated Functions (Section 5.2, App. A.2) -/

section UpperAssociatedConjugates

private lemma assocFun_exp_le_of_pow {M : ℕ → ℝ} (hM : IsPosSeq M) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < seqIota M) :
    Real.exp (assocFun M t).toReal = ⨆ p : ℕ, M 0 * (t : ℝ) ^ p / M p := by
  have hfin : assocFun M t ≠ ⊤ := (assocFun_lt_top_of_lt_seqIota hM ht).ne
  have hbdd : BddAbove (Set.range fun p : ℕ ↦ M 0 * (t : ℝ) ^ p / M p) := by
    refine ⟨Real.exp (assocFun M t).toReal, ?_⟩
    rintro _ ⟨p, rfl⟩
    rcases eq_or_ne t 0 with rfl | ht0
    · cases p with
      | zero => simp [div_self (hM.ne_zero 0), Real.one_le_exp ENNReal.toReal_nonneg]
      | succ q => simp [(Real.exp_pos _).le]
    · have htR : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht0)
      have hle : ENNReal.ofReal (Real.log (M 0 * (t : ℝ) ^ p / M p)) ≤ assocFun M t :=
        assocFun_def M t ▸ le_iSup
          (fun q : ℕ ↦ ENNReal.ofReal (Real.log (M 0 * (t : ℝ) ^ q / M q))) p
      have hleR := ENNReal.toReal_mono hfin hle
      rw [ENNReal.toReal_ofReal'] at hleR
      have hexp := Real.exp_le_exp.2 ((le_max_left _ _).trans hleR)
      rwa [Real.exp_log (div_pos (mul_pos (hM 0) (pow_pos htR p)) (hM p))] at hexp
  refine le_antisymm ?_ (ciSup_le fun p ↦ ?_)
  · by_cases h0 : (assocFun M t).toReal = 0
    · rw [h0, Real.exp_zero]
      exact le_ciSup_of_le hbdd 0 (by simp [div_self (hM.ne_zero 0)])
    · rw [← Real.log_le_log_iff (Real.exp_pos _)
        (lt_of_lt_of_le zero_lt_one (by simpa [div_self (hM.ne_zero 0)] using le_ciSup hbdd 0)),
        Real.log_exp]
      have hsub : assocFun M t ≤ ENNReal.ofReal (Real.log (⨆ p : ℕ, M 0 * (t : ℝ) ^ p / M p)) := by
        rw [assocFun_def]; refine iSup_le fun p ↦ ENNReal.ofReal_le_ofReal ?_
        rcases eq_or_ne t 0 with rfl | ht0
        · cases p with
          | zero =>
            simp only [NNReal.coe_zero, pow_zero, mul_one, div_self (hM.ne_zero 0), Real.log_one]
            exact Real.log_nonneg (by simpa [div_self (hM.ne_zero 0)] using le_ciSup hbdd 0)
          | succ q =>
            simp only [NNReal.coe_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              not_false_eq_true, zero_pow, mul_zero, zero_div, Real.log_zero]
            exact Real.log_nonneg (by simpa [div_self (hM.ne_zero 0)] using le_ciSup hbdd 0)
        · exact Real.log_le_log (div_pos (mul_pos (hM 0) (pow_pos
            (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht0)) p)) (hM p)) (le_ciSup hbdd p)
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsub
      rw [ENNReal.toReal_ofReal (Real.log_nonneg
        (by simpa [div_self (hM.ne_zero 0)] using le_ciSup hbdd 0))] at h1
      exact h1
  · rcases eq_or_ne t 0 with rfl | ht0
    · cases p with
      | zero => simp [div_self (hM.ne_zero 0), Real.one_le_exp ENNReal.toReal_nonneg]
      | succ q => simp [(Real.exp_pos _).le]
    · have htR : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht0)
      have hle : ENNReal.ofReal (Real.log (M 0 * (t : ℝ) ^ p / M p)) ≤ assocFun M t :=
        assocFun_def M t ▸ le_iSup
          (fun q : ℕ ↦ ENNReal.ofReal (Real.log (M 0 * (t : ℝ) ^ q / M q))) p
      have hleR := ENNReal.toReal_mono hfin hle
      rw [ENNReal.toReal_ofReal'] at hleR
      have hexp := Real.exp_le_exp.2 ((le_max_left _ _).trans hleR)
      rwa [Real.exp_log (div_pos (mul_pos (hM 0) (pow_pos htR p)) (hM p))] at hexp

private lemma rpow_inv_tendsto_one' {c : ℝ} (hc : 0 < c) :
    Tendsto (fun p : ℕ ↦ c ^ ((p : ℝ)⁻¹)) atTop (𝓝 1) := by
  have heq : (fun p : ℕ ↦ c ^ ((p : ℝ)⁻¹)) = fun p : ℕ ↦ Real.exp (((p : ℝ)⁻¹) * Real.log c) :=
    funext fun p ↦ by rw [Real.rpow_def_of_pos hc, mul_comm]
  rw [heq]
  have h1 : Tendsto (fun p : ℕ ↦ ((p : ℝ)⁻¹) * Real.log c) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (Real.log c)
  have h2 := Real.continuous_exp.continuousAt.tendsto.comp h1
  simpa only [Function.comp_def, Real.exp_zero] using h2

private lemma seqPreceq_of_assocFun_bound {M N : ℕ → ℝ} (hM : IsPosSeq M) (hN : IsPosSeq N)
    (hNlog : IsLogConvexSeq N) {t₀ : ℝ≥0∞} (ht₀ : 0 < t₀)
    (h : ∀ t : ℝ≥0, (t : ℝ≥0∞) < t₀ → ∃ D ≥ (1 : ℝ), ∀ u : ℝ≥0,
      (u : ℝ≥0∞) < seqIota N → assocFun M (t * u) ≤ assocFun N u + ENNReal.ofReal D) :
    SeqPreceq N M ∧ t₀ ≤ (seqConstLimsup N M)⁻¹ := by
  have hNι : 0 < seqIota N := zero_lt_seqIota hN hNlog
  have hMN_lt : ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < t₀ →
      ∃ C ≥ (1 : ℝ), ∀ p : ℕ, N p ≤ C * ((t : ℝ)⁻¹) ^ p * M p := by
    intro t ht htt₀
    obtain ⟨D, hD1, hD⟩ := h t htt₀
    have ht_ι : (t : ℝ≥0∞) * seqIota N ≤ seqIota M := by
      by_contra hgt; push Not at hgt
      have hM_ne : seqIota M ≠ ⊤ := by intro htop; simp [htop] at hgt
      have hdiv_lt : seqIota M * (t : ℝ≥0∞)⁻¹ < seqIota N := by
        rw [← div_eq_mul_inv, ENNReal.div_lt_iff (Or.inl (ENNReal.coe_ne_zero.2 ht.ne'))
          (Or.inl ENNReal.coe_ne_top)]
        rwa [mul_comm]
      obtain ⟨y, hy1, hy2⟩ := exists_between hdiv_lt
      have hy_ne : y ≠ ⊤ := (lt_of_lt_of_le hy2 le_top).ne
      set u : ℝ≥0 := y.toNNReal
      have hu_lt : (u : ℝ≥0∞) < seqIota N := by rwa [ENNReal.coe_toNNReal hy_ne]
      have htu_gt : seqIota M < ((t * u : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.coe_mul, mul_comm, ← ENNReal.div_lt_iff (Or.inl (ENNReal.coe_ne_zero.2 ht.ne'))
          (Or.inl ENNReal.coe_ne_top), div_eq_mul_inv]
        rwa [ENNReal.coe_toNNReal hy_ne]
      have h1 := hD u hu_lt
      rw [assofunctsectlemma_ii hM (lt_top_iff_ne_top.2 hM_ne) (t * u) htu_gt, top_le_iff] at h1
      exact ENNReal.add_ne_top.2 ⟨(assocFun_lt_top_of_lt_seqIota hN hu_lt).ne,
        ENNReal.ofReal_ne_top⟩ h1
    have hD_bound : ∀ p : ℕ, N p / N 0 ≤ Real.exp D * (((t : ℝ)⁻¹) ^ p * (M p / M 0)) := by
      intro p
      have hrev := logConvexMinorant_eq_self hN hNlog p
      rw [logConvexMinorant_eq_sSup_Ioo hN hNι p] at hrev
      have hS_ne : {x : ℝ | ∃ u : ℝ≥0, 0 < u ∧ (u : ℝ≥0∞) < seqIota N ∧
          x = (u : ℝ) ^ p / Real.exp (assocFun N u).toReal}.Nonempty := by
        obtain ⟨y, hy0, hyN⟩ := exists_between hNι
        have hy_ne : y ≠ ⊤ := (lt_of_lt_of_le hyN le_top).ne
        exact ⟨_, y.toNNReal, ENNReal.toNNReal_pos hy0.ne' hy_ne,
          by rwa [ENNReal.coe_toNNReal hy_ne], rfl⟩
      have hle_sup : sSup {x : ℝ | ∃ u : ℝ≥0, 0 < u ∧ (u : ℝ≥0∞) < seqIota N ∧
          x = (u : ℝ) ^ p / Real.exp (assocFun N u).toReal} ≤
          Real.exp D * ((t : ℝ)⁻¹ ^ p * (M p / M 0)) := by
        refine csSup_le hS_ne ?_
        rintro _ ⟨u, hu0, huN, rfl⟩
        have htu_lt : ((t * u : ℝ≥0) : ℝ≥0∞) < seqIota M := by
          rw [ENNReal.coe_mul]
          exact ((ENNReal.mul_lt_mul_iff_right (ENNReal.coe_ne_zero.2 ht.ne') ENNReal.coe_ne_top
            ).2 huN).trans_le ht_ι
        have hfinM := (assocFun_lt_top_of_lt_seqIota hM htu_lt).ne
        have hfinN := (assocFun_lt_top_of_lt_seqIota hN huN).ne
        have h1 : (assocFun M (t * u)).toReal ≤ (assocFun N u).toReal + D := by
          have hm := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfinN, ENNReal.ofReal_ne_top⟩)
            (hD u huN)
          rwa [ENNReal.toReal_add hfinN ENNReal.ofReal_ne_top,
            ENNReal.toReal_ofReal (zero_le_one.trans hD1)] at hm
        have hexp : Real.exp (assocFun M (t * u)).toReal ≤
            Real.exp D * Real.exp (assocFun N u).toReal := by
          calc Real.exp (assocFun M (t * u)).toReal ≤ Real.exp ((assocFun N u).toReal + D) :=
                Real.exp_le_exp.2 h1
            _ = Real.exp D * Real.exp (assocFun N u).toReal := by rw [Real.exp_add, mul_comm]
        have htuR : (0 : ℝ) < (t * u : ℝ≥0) := NNReal.coe_pos.2 (mul_pos ht hu0)
        have hM_term : M 0 * ((t * u : ℝ≥0) : ℝ) ^ p / M p ≤
            Real.exp (assocFun M (t * u)).toReal := by
          have hle := ENNReal.toReal_mono hfinM (assocFun_def M (t * u) ▸ le_iSup
            (fun q : ℕ ↦ ENNReal.ofReal (Real.log (M 0 * ((t * u : ℝ≥0) : ℝ) ^ q / M q))) p)
          rw [ENNReal.toReal_ofReal'] at hle
          have h2 := Real.exp_le_exp.2 ((le_max_left _ _).trans hle)
          rwa [Real.exp_log (div_pos (mul_pos (hM 0) (pow_pos htuR p)) (hM p))] at h2
        have hmul_term : (t : ℝ) ^ p * (u : ℝ) ^ p * (M 0 / M p) ≤
            Real.exp D * Real.exp (assocFun N u).toReal := by
          calc (t : ℝ) ^ p * (u : ℝ) ^ p * (M 0 / M p)
              = M 0 * ((t * u : ℝ≥0) : ℝ) ^ p / M p := by rw [NNReal.coe_mul, mul_pow]; ring
            _ ≤ Real.exp (assocFun M (t * u)).toReal := hM_term
            _ ≤ Real.exp D * Real.exp (assocFun N u).toReal := hexp
        have htR_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.2 ht
        rw [div_le_iff₀ (Real.exp_pos _)]
        have h3 := mul_le_mul_of_nonneg_left hmul_term
          (mul_nonneg (pow_nonneg (inv_pos.2 htR_pos).le p) (div_pos (hM p) (hM 0)).le)
        have heq_l : (t : ℝ)⁻¹ ^ p * (M p / M 0) *
            ((t : ℝ) ^ p * (u : ℝ) ^ p * (M 0 / M p)) = (u : ℝ) ^ p := by
          have hkt : (t : ℝ)⁻¹ ^ p * (t : ℝ) ^ p = 1 := by
            rw [← mul_pow, inv_mul_cancel₀ htR_pos.ne', one_pow]
          calc (t : ℝ)⁻¹ ^ p * (M p / M 0) * ((t : ℝ) ^ p * (u : ℝ) ^ p * (M 0 / M p))
              = ((t : ℝ)⁻¹ ^ p * (t : ℝ) ^ p) * ((M p / M 0) * (M 0 / M p)) *
                  (u : ℝ) ^ p := by ring
            _ = 1 * 1 * (u : ℝ) ^ p := by
                rw [hkt, div_mul_div_cancel₀ (hM.ne_zero 0), div_self (hM.ne_zero p)]
            _ = (u : ℝ) ^ p := by ring
        have heq_r : (t : ℝ)⁻¹ ^ p * (M p / M 0) *
            (Real.exp D * Real.exp (assocFun N u).toReal) =
            Real.exp D * ((t : ℝ)⁻¹ ^ p * (M p / M 0)) *
              Real.exp (assocFun N u).toReal := by ring
        linarith
      rw [div_le_iff₀ (hN 0), mul_comm _ (N 0), ← hrev]
      exact mul_le_mul_of_nonneg_left hle_sup (hN 0).le
    refine ⟨max (N 0 * Real.exp D / M 0) 1, le_max_right _ _, fun p ↦ ?_⟩
    have h1 : N p ≤ (N 0 * Real.exp D / M 0) * ((t : ℝ)⁻¹) ^ p * M p := by
      have hp := hD_bound p
      rw [div_le_iff₀ (hN 0)] at hp
      calc N p ≤ Real.exp D * ((t : ℝ)⁻¹ ^ p * (M p / M 0)) * N 0 := hp
        _ = (N 0 * Real.exp D / M 0) * ((t : ℝ)⁻¹) ^ p * M p := by
            field_simp [hM.ne_zero 0]
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (inv_nonneg.2 t.coe_nonneg) p))
      (hM p).le)
  have h_le_inv : ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < t₀ → seqConstLimsup N M ≤ (t : ℝ≥0∞)⁻¹ := by
    intro t ht htt₀
    obtain ⟨C, hC1, hC⟩ := hMN_lt t ht htt₀
    rw [seqConstLimsup_def]
    have htR_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.2 ht
    have hc0 : 0 < C * M 0 / N 0 := div_pos (mul_pos (zero_lt_one.trans_le hC1) (hM 0)) (hN 0)
    have hlimC : Tendsto (fun p : ℕ ↦ ENNReal.ofReal ((C * M 0 / N 0) ^ ((p : ℝ)⁻¹) * (t : ℝ)⁻¹))
        atTop (𝓝 ((t : ℝ≥0∞)⁻¹)) := by
      have ht1 := (rpow_inv_tendsto_one' hc0).mul_const (t : ℝ)⁻¹
      rw [one_mul] at ht1
      simpa only [← ENNReal.ofReal_coe_nnreal, ENNReal.coe_inv ht.ne',
        ENNReal.ofReal_inv_of_pos htR_pos] using ENNReal.tendsto_ofReal ht1
    refine (Filter.limsup_le_limsup ((eventually_ge_atTop (1 : ℕ)).mono fun p hp ↦ ?_)
      (by isBoundedDefault) (by isBoundedDefault)).trans_eq hlimC.limsup_eq
    apply ENNReal.ofReal_le_ofReal
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp
    have hdiv_le : (N p / N 0) / (M p / M 0) ≤ (C * M 0 / N 0) * ((t : ℝ)⁻¹) ^ p := by
      have hCp := hC p
      rw [div_div_div_comm, div_le_iff₀ (div_pos (hN 0) (hM 0))]
      calc N p / M p ≤ C * ((t : ℝ)⁻¹) ^ p := (div_le_iff₀ (hM p)).2 (by linarith)
        _ = (C * M 0 / N 0) * ((t : ℝ)⁻¹) ^ p * (N 0 / M 0) := by
            field_simp [hN.ne_zero 0, hM.ne_zero 0]
    have hpow := Real.rpow_le_rpow
      (div_nonneg (div_pos (hN p) (hN 0)).le (div_pos (hM p) (hM 0)).le) hdiv_le
      (inv_nonneg.2 hpR.le)
    rw [Real.mul_rpow hc0.le (pow_nonneg (inv_nonneg.2 t.coe_nonneg) p),
      ← Real.rpow_natCast ((t : ℝ)⁻¹) p, ← Real.rpow_mul (inv_nonneg.2 t.coe_nonneg),
      mul_inv_cancel₀ hpR.ne', Real.rpow_one] at hpow
    exact hpow
  obtain ⟨y, hy0, hy_lt⟩ := exists_between ht₀
  have hy_ne : y ≠ ⊤ := (lt_of_lt_of_le hy_lt le_top).ne
  set t₁ : ℝ≥0 := y.toNNReal
  have ht₁_pos : 0 < t₁ := ENNReal.toNNReal_pos hy0.ne' hy_ne
  have ht₁_lt : (t₁ : ℝ≥0∞) < t₀ := by rwa [ENNReal.coe_toNNReal hy_ne]
  obtain ⟨C₁, hC₁1, hC₁⟩ := hMN_lt t₁ ht₁_pos ht₁_lt
  have hpre : SeqPreceq N M := by
    rw [seqPreceq_iff_exists hN hM]
    refine ⟨max C₁ (t₁ : ℝ)⁻¹, le_trans hC₁1 (le_max_left _ _), fun p ↦ ?_⟩
    have hmax_le : C₁ * ((t₁ : ℝ)⁻¹) ^ p ≤ max C₁ (t₁ : ℝ)⁻¹ ^ (p + 1) := by
      rw [pow_succ']
      exact mul_le_mul (le_max_left _ _)
        (pow_le_pow_left₀ (inv_nonneg.2 t₁.coe_nonneg) (le_max_right _ _) p)
        (pow_nonneg (inv_nonneg.2 t₁.coe_nonneg) p)
        (zero_le_one.trans (le_trans hC₁1 (le_max_left _ _)))
    exact (hC₁ p).trans (mul_le_mul_of_nonneg_right hmax_le (hM p).le)
  refine ⟨hpre, le_of_forall_lt fun x hx ↦ ?_⟩
  obtain ⟨z, hxz, hzt₀⟩ := exists_between hx
  have hz_ne : z ≠ ⊤ := (lt_of_lt_of_le hzt₀ le_top).ne
  have hz_pos : 0 < z := lt_of_le_of_lt bot_le hxz
  have hinv_le := h_le_inv z.toNNReal (ENNReal.toNNReal_pos hz_pos.ne' hz_ne)
    (by rwa [ENNReal.coe_toNNReal hz_ne])
  rw [ENNReal.coe_toNNReal hz_ne] at hinv_le
  exact hxz.trans_le (ENNReal.le_inv_iff_le_inv.1 hinv_le)

private lemma assocFun_bound_of_seqPreceq {M N : ℕ → ℝ} (hM : IsPosSeq M)
    (hN : IsPosSeq N) (_ : IsLogConvexSeq N) (_ : SeqPreceq N M) :
    ∀ t : ℝ≥0, (t : ℝ≥0∞) < (seqConstLimsup N M)⁻¹ → ∃ D ≥ (1 : ℝ), ∀ u : ℝ≥0,
      (u : ℝ≥0∞) < seqIota N → assocFun M (t * u) ≤ assocFun N u + ENNReal.ofReal D := by
  intro t ht
  rcases eq_or_ne t 0 with rfl | ht0
  · refine ⟨1, le_rfl, fun u _ ↦ ?_⟩; simp [assocFun_zero]
  · have ht_pos : 0 < t := pos_iff_ne_zero.2 ht0
    have hlt_limsup : seqConstLimsup N M < (t : ℝ≥0∞)⁻¹ :=
      ENNReal.lt_inv_iff_lt_inv.1 ht
    have hlt_ofReal : seqConstLimsup N M < ENNReal.ofReal (t : ℝ)⁻¹ := by
      have heq : (t : ℝ≥0∞)⁻¹ = ENNReal.ofReal (t : ℝ)⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos (NNReal.coe_pos.2 ht_pos), ENNReal.ofReal_coe_nnreal]
      rwa [← heq]
    obtain ⟨C, hCpos, hC⟩ := exists_le_mul_pow_of_seqConstLimsup_lt_ofReal hN hM hlt_ofReal
    have hC1 : 0 < C := hCpos
    refine ⟨max (Real.log (C * M 0 / N 0)) 1, le_max_right _ _, fun u hu ↦ ?_⟩
    have hfinN := (assocFun_lt_top_of_lt_seqIota hN hu).ne
    rw [← ENNReal.ofReal_toReal hfinN, ← ENNReal.ofReal_add ENNReal.toReal_nonneg
      (zero_le_one.trans (le_max_right _ _)), assocFun_def]
    refine iSup_le fun p ↦ ENNReal.ofReal_le_ofReal ?_
    rcases eq_or_ne u 0 with rfl | hu0
    · cases p with
      | zero =>
        simp only [mul_zero, NNReal.coe_zero, pow_zero, mul_one, div_self (hM.ne_zero 0),
          Real.log_one]
        exact add_nonneg ENNReal.toReal_nonneg (zero_le_one.trans (le_max_right _ _))
      | succ q =>
        simp only [mul_zero, NNReal.coe_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          not_false_eq_true, zero_pow, mul_zero, zero_div, Real.log_zero]
        exact add_nonneg ENNReal.toReal_nonneg (zero_le_one.trans (le_max_right _ _))
    · have huR : (0 : ℝ) < (u : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hu0)
      have htR : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.2 ht_pos
      have hterm_le : M 0 * ((t * u : ℝ≥0) : ℝ) ^ p / M p ≤
          (C * M 0 / N 0) * (N 0 * (u : ℝ) ^ p / N p) := by
        have hCp := hC p
        rw [inv_pow] at hCp
        calc M 0 * ((t * u : ℝ≥0) : ℝ) ^ p / M p
            = M 0 * (((t : ℝ) ^ p * (u : ℝ) ^ p) / M p) := by rw [NNReal.coe_mul, mul_pow]; ring
          _ ≤ M 0 * (C * (u : ℝ) ^ p / N p) := by
              refine mul_le_mul_of_nonneg_left ?_ (hM 0).le
              rw [div_le_div_iff₀ (hM p) (hN p)]
              have hmul : N p * (t : ℝ) ^ p ≤ C * M p := by
                rw [← le_div_iff₀ (pow_pos htR p), div_eq_mul_inv]; linarith
              calc (t : ℝ) ^ p * (u : ℝ) ^ p * N p = (N p * (t : ℝ) ^ p) * (u : ℝ) ^ p := by ring
                _ ≤ (C * M p) * (u : ℝ) ^ p := mul_le_mul_of_nonneg_right hmul (pow_nonneg huR.le p)
                _ = C * (u : ℝ) ^ p * M p := by ring
          _ = (C * M 0 / N 0) * (N 0 * (u : ℝ) ^ p / N p) := by field_simp [hN.ne_zero 0]
      have hN_term : N 0 * (u : ℝ) ^ p / N p ≤ Real.exp (assocFun N u).toReal := by
        have hle := ENNReal.toReal_mono hfinN (assocFun_def N u ▸ le_iSup
          (fun q : ℕ ↦ ENNReal.ofReal (Real.log (N 0 * (u : ℝ) ^ q / N q))) p)
        rw [ENNReal.toReal_ofReal'] at hle
        have h2 := Real.exp_le_exp.2 ((le_max_left _ _).trans hle)
        rwa [Real.exp_log (div_pos (mul_pos (hN 0) (pow_pos huR p)) (hN p))] at h2
      have hlog_le : Real.log (M 0 * ((t * u : ℝ≥0) : ℝ) ^ p / M p) ≤
          Real.log (C * M 0 / N 0) + (assocFun N u).toReal := by
        calc Real.log (M 0 * ((t * u : ℝ≥0) : ℝ) ^ p / M p)
            ≤ Real.log ((C * M 0 / N 0) * Real.exp (assocFun N u).toReal) :=
              Real.log_le_log (div_pos (mul_pos (hM 0) (pow_pos (mul_pos htR huR) p)) (hM p))
                (hterm_le.trans (mul_le_mul_of_nonneg_left hN_term
                  (div_pos (mul_pos hC1 (hM 0)) (hN 0)).le))
          _ = Real.log (C * M 0 / N 0) + (assocFun N u).toReal := by
              rw [Real.log_mul (div_pos (mul_pos hC1 (hM 0)) (hN 0)).ne' (Real.exp_pos _).ne',
                Real.log_exp]
      exact hlog_le.trans (by rw [add_comm]; exact add_le_add_right (le_max_left _ _) _)

/-- Proposition `sequencenotslowly` `(I)`: for `N` log-convex (`N_ι > 0`), `N ◁ M` holds iff for
every `t ≥ 0` there exists `D_t ≥ 1` with `ω_M(tu) ≤ ω_N(u) + D_t` on `[0, N_ι)`. -/
theorem seqTriangle_iff_assocFun_bound {M N : ℕ → ℝ} (hM : IsPosSeq M) (hN : IsPosSeq N)
    (hNlog : IsLogConvexSeq N) :
    SeqTriangle N M ↔ ∀ t : ℝ≥0, ∃ D ≥ (1 : ℝ), ∀ u : ℝ≥0,
      (u : ℝ≥0∞) < seqIota N → assocFun M (t * u) ≤ assocFun N u + ENNReal.ofReal D := by
  constructor
  · intro htri t
    have hpre := htri.seqPreceq hN hM
    have h0 := (seqConstLimsup_eq_zero_iff_seqTriangle hN hM).2 htri
    exact assocFun_bound_of_seqPreceq hM hN hNlog hpre t
      (by rw [h0, ENNReal.inv_zero]; exact ENNReal.coe_lt_top)
  · intro h
    have hres := seqPreceq_of_assocFun_bound hM hN hNlog (t₀ := ⊤) ENNReal.zero_lt_top
      (fun t _ ↦ h t)
    rw [← seqConstLimsup_eq_zero_iff_seqTriangle hN hM]
    exact ENNReal.inv_eq_top.1 (top_le_iff.1 hres.2)

/-- Proposition `sequencenotslowly` `(II)`: for `N` log-convex (`N_ι > 0`), `N ≼ M` holds iff
there exists `t₀ > 0` such that `ω_M(tu) ≤ ω_N(u) + D_t` on `[0, N_ι)` for all `t ∈ [0, t₀)`. -/
theorem seqPreceq_iff_assocFun_bound {M N : ℕ → ℝ} (hM : IsPosSeq M) (hN : IsPosSeq N)
    (hNlog : IsLogConvexSeq N) :
    SeqPreceq N M ↔ ∃ t₀ : ℝ≥0∞, 0 < t₀ ∧ ∀ t : ℝ≥0, (t : ℝ≥0∞) < t₀ → ∃ D ≥ (1 : ℝ), ∀ u : ℝ≥0,
      (u : ℝ≥0∞) < seqIota N → assocFun M (t * u) ≤ assocFun N u + ENNReal.ofReal D := by
  constructor
  · intro hpre
    exact ⟨(seqConstLimsup N M)⁻¹, ENNReal.inv_pos.2
      (seqPreceq_iff_seqConstLimsup_lt_top hN hM |>.1 hpre).ne,
      assocFun_bound_of_seqPreceq hM hN hNlog hpre⟩
  · rintro ⟨t₀, ht₀, h⟩
    exact (seqPreceq_of_assocFun_bound hM hN hNlog ht₀ h).1

/-- Explicit `assocFun` bound for `SeqPreceq N M` up to `(seqConstLimsup N M)⁻¹`. -/
lemma seqPreceq_assocFun_bound_explicit {M N : ℕ → ℝ} (hM : IsPosSeq M) (hN : IsPosSeq N)
    (hNlog : IsLogConvexSeq N) (hpre : SeqPreceq N M) :
    ∀ t : ℝ≥0, (t : ℝ≥0∞) < (seqConstLimsup N M)⁻¹ → ∃ D ≥ (1 : ℝ), ∀ u : ℝ≥0,
      (u : ℝ≥0∞) < seqIota N → assocFun M (t * u) ≤ assocFun N u + ENNReal.ofReal D :=
  assocFun_bound_of_seqPreceq hM hN hNlog hpre

/-- Optimality of the threshold `t₀ = (seqConstLimsup N M)⁻¹` in Proposition `sequencenotslowly`
`(II)`. -/
lemma le_inv_seqConstLimsup_of_assocFun_bound {M N : ℕ → ℝ} (hM : IsPosSeq M) (hN : IsPosSeq N)
    (hNlog : IsLogConvexSeq N) {t₀ : ℝ≥0∞} (ht₀ : 0 < t₀)
    (h : ∀ t : ℝ≥0, (t : ℝ≥0∞) < t₀ → ∃ D ≥ (1 : ℝ), ∀ u : ℝ≥0,
      (u : ℝ≥0∞) < seqIota N → assocFun M (t * u) ≤ assocFun N u + ENNReal.ofReal D) :
    t₀ ≤ (seqConstLimsup N M)⁻¹ :=
  (seqPreceq_of_assocFun_bound hM hN hNlog ht₀ h).2

/-- Blow-up of `ω_M ★^ ω_N` beyond the threshold `(seqConstLimsup N M)⁻¹` for log-convex `N`. -/
lemma upperConjEReal_assocFun_eq_top_of_inv_seqConstLimsup_lt {M N : ℕ → ℝ}
    (hM : IsPosSeq M) (hN : IsPosSeq N) (hNlog : IsLogConvexSeq N)
    {t : ℝ≥0} (ht : (seqConstLimsup N M)⁻¹ < (t : ℝ≥0∞)) :
    upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t = ⊤ := by
  by_contra hne
  have hlt_top : upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t < ⊤ :=
    lt_top_iff_ne_top.2 hne
  have ht_pos : 0 < t := ENNReal.coe_pos.1 (lt_of_le_of_lt bot_le ht)
  have hbd : ∀ t' : ℝ≥0, (t' : ℝ≥0∞) < (t : ℝ≥0∞) → ∃ D ≥ (1 : ℝ), ∀ u : ℝ≥0,
      (u : ℝ≥0∞) < seqIota N → assocFun M (t' * u) ≤ assocFun N u + ENNReal.ofReal D := by
    intro t' ht'
    rcases eq_or_ne t' 0 with rfl | ht'0
    · exact ⟨1, le_rfl, fun _ _ ↦ by simp [assocFun_zero]⟩
    · have ht'pos : 0 < t' := pos_iff_ne_zero.2 ht'0
      have hle_top : upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t' < ⊤ :=
        (monotone_upperConjEReal (assocFun_monotone hN)
          (ENNReal.coe_lt_coe.1 ht').le).trans_lt hlt_top
      have hge_zero : (0 : EReal) ≤
          upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t' := by
        simpa [assocFun_zero] using
          le_upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) ht'pos 0
      have hne_bot : upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t' ≠ ⊥ :=
        (lt_of_lt_of_le EReal.bot_lt_zero hge_zero).ne'
      set x : ℝ := (upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t').toReal
      refine ⟨max x 1, le_max_right _ _, fun u hu ↦ ?_⟩
      have hfinN := (assocFun_lt_top_of_lt_seqIota hN hu).ne
      have hdiff := le_upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) ht'pos
        (t' * u)
      rw [mul_div_cancel_left₀ u ht'pos.ne', ← EReal.coe_toReal hle_top.ne hne_bot] at hdiff
      have hfinM : assocFun M (t' * u) ≠ ⊤ := by
        intro htop
        rw [htop, erealDiff_top_of_ne_top hfinN] at hdiff
        exact not_le_of_gt (EReal.coe_lt_top x) hdiff
      rw [erealDiff_def, ite_eq_right (fun hc ↦ hfinM hc.1), ite_eq_right hfinM,
        ite_eq_right hfinN, EReal.coe_le_coe_iff] at hdiff
      rw [← ENNReal.ofReal_toReal hfinM, ← ENNReal.ofReal_toReal hfinN,
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg (zero_le_one.trans (le_max_right x 1))]
      exact ENNReal.ofReal_le_ofReal (by linarith [le_max_left x 1])
  have hle := le_inv_seqConstLimsup_of_assocFun_bound hM hN hNlog (ENNReal.coe_pos.2 ht_pos) hbd
  exact not_lt_of_ge hle ht

/-- Corollary `sequencenotslowlycor`: for a log-convex sequence `M` with `M_ι = ∞`,
`ω_M ⋆̂ ω_M` is never a finite weight function on `(0, ∞)`. -/
lemma not_isWeightFun_upperConj_assocWeightFun_self {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hMlog : IsLogConvexSeq M) (hMtop : seqIota M = ⊤) :
    ¬ IsUpperConjWellDef (assocWeightFun M) (assocWeightFun M) := by
  intro hwd
  have htop : Tendsto (fun p : ℕ ↦ (M p) ^ ((p : ℝ)⁻¹)) atTop atTop :=
    (seqIota_eq_top_iff_tendsto hM).1 hMtop
  have hbd : ∀ t : ℝ≥0, ∃ D ≥ (1 : ℝ), ∀ u : ℝ≥0,
      (u : ℝ≥0∞) < seqIota M → assocFun M (t * u) ≤ assocFun M u + ENNReal.ofReal D := by
    intro t
    rcases eq_or_ne t 0 with rfl | ht0
    · exact ⟨1, le_rfl, fun _ _ ↦ by simp [assocFun_zero]⟩
    · have ht : 0 < t := pos_iff_ne_zero.2 ht0
      obtain ⟨D, hDpos, hD⟩ := (isUpperConjWellDef_iff_exists _ _).1 hwd t ht
      refine ⟨max D 1, le_max_right _ _, fun u _ ↦ ?_⟩
      rw [assocFun_eq_coe_assocWeightFun_of_tendsto hM htop (t * u),
        assocFun_eq_coe_assocWeightFun_of_tendsto hM htop u,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_add (NNReal.coe_nonneg _) (zero_le_one.trans (le_max_right D 1))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hDu := (hD (t * u)).trans (le_max_left D 1)
      rw [mul_div_cancel_left₀ _ ht.ne'] at hDu
      linarith
  exact not_seqTriangle_self hM ((seqTriangle_iff_assocFun_bound hM hM hMlog).2 hbd)

private lemma erealDiff_coe_nnreal_le_coe_nnreal {a b c : ℝ≥0} :
    erealDiff (a : ℝ≥0∞) (b : ℝ≥0∞) ≤ (c : EReal) ↔ (a : ℝ) - (b : ℝ) ≤ (c : ℝ) := by
  rw [erealDiff_coe, EReal.coe_nnreal_eq_coe_real, EReal.coe_le_coe_iff]

/-- Pointwise extended-real difference bound `ω_M(s) - ω_N(s / t) ≤ ω_{M/N}(t)` whenever
`ω_M(s) < ∞` and `ω_N(s / t) < ∞`. -/
lemma erealDiff_assocFun_le_assocFun_div_of_lt_top {M N : ℕ → ℝ} (hM : IsPosSeq M)
    (hN : IsPosSeq N) {t s : ℝ≥0} (ht : 0 < t)
    (hs : assocFun M s < ⊤) (hst : assocFun N (s / t) < ⊤) :
    erealDiff (assocFun M s) (assocFun N (s / t)) ≤ (assocFun (M / N) t : EReal) := by
  have hfinM := hs.ne
  have hfinN := hst.ne
  rcases eq_or_ne (assocFun (M / N) t) ⊤ with htop | hfinMN
  · rw [htop]; exact le_top
  · have hM_le : assocFun M s ≤ assocFun (M / N) t + assocFun N (s / t) := by
      rw [← ENNReal.ofReal_toReal hfinMN, ← ENNReal.ofReal_toReal hfinN,
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, assocFun_def]
      refine iSup_le fun p ↦ ENNReal.ofReal_le_ofReal ?_
      rcases eq_or_ne s 0 with rfl | hs0
      · cases p with
        | zero =>
          simp only [NNReal.coe_zero, pow_zero, mul_one, Real.log_div_self, zero_div]
          exact add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
        | succ q =>
          simp only [NNReal.coe_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            not_false_eq_true, zero_pow, mul_zero, zero_div, Real.log_zero]
          exact add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      · have hsR : (0 : ℝ) < (s : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs0)
        have htR : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.2 ht
        have hstR : (0 : ℝ) < ((s / t : ℝ≥0) : ℝ) :=
          NNReal.coe_pos.2 (div_pos (pos_iff_ne_zero.2 hs0) ht)
        have h1 : (M / N) 0 * (t : ℝ) ^ p / (M / N) p ≤
            Real.exp (assocFun (M / N) t).toReal := by
          have hle := ENNReal.toReal_mono hfinMN (assocFun_def (M / N) t ▸ le_iSup
            (fun q : ℕ ↦ ENNReal.ofReal (Real.log ((M / N) 0 * (t : ℝ) ^ q / (M / N) q))) p)
          rw [ENNReal.toReal_ofReal'] at hle
          have hexp := Real.exp_le_exp.2 ((le_max_left _ _).trans hle)
          rwa [Real.exp_log
            (div_pos (mul_pos (hM.div hN 0) (pow_pos htR p)) (hM.div hN p))] at hexp
        have h2 : N 0 * ((s / t : ℝ≥0) : ℝ) ^ p / N p ≤ Real.exp (assocFun N (s / t)).toReal := by
          have hle := ENNReal.toReal_mono hfinN (assocFun_def N (s / t) ▸ le_iSup
            (fun q : ℕ ↦ ENNReal.ofReal (Real.log (N 0 * ((s / t : ℝ≥0) : ℝ) ^ q / N q))) p)
          rw [ENNReal.toReal_ofReal'] at hle
          have hexp := Real.exp_le_exp.2 ((le_max_left _ _).trans hle)
          rwa [Real.exp_log (div_pos (mul_pos (hN 0) (pow_pos hstR p)) (hN p))] at hexp
        have hsplit : M 0 * (s : ℝ) ^ p / M p =
            ((M / N) 0 * (t : ℝ) ^ p / (M / N) p) * (N 0 * ((s / t : ℝ≥0) : ℝ) ^ p / N p) := by
          simp only [Pi.div_apply, NNReal.coe_div, div_pow]
          field_simp [htR.ne', (hM p).ne', (hN p).ne', (hN 0).ne']
        have hprod : M 0 * (s : ℝ) ^ p / M p ≤
            Real.exp ((assocFun (M / N) t).toReal + (assocFun N (s / t)).toReal) := by
          rw [hsplit, Real.exp_add]
          exact mul_le_mul h1 h2
            (div_pos (mul_pos (hN 0) (pow_pos hstR p)) (hN p)).le (Real.exp_pos _).le
        exact (Real.log_le_log (div_pos (mul_pos (hM 0) (pow_pos hsR p)) (hM p)) hprod).trans_eq
          (Real.log_exp _)
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfinMN, hfinN⟩) hM_le
    rw [ENNReal.toReal_add hfinMN hfinN] at h1
    rw [erealDiff_def, ite_eq_right (fun hc ↦ hfinM hc.1), ite_eq_right hfinM,
      ite_eq_right hfinN, ← ENNReal.ofReal_toReal hfinMN, EReal.coe_ennreal_ofReal,
      max_eq_left ENNReal.toReal_nonneg, EReal.coe_le_coe_iff]
    linarith

private lemma erealDiff_assocFun_le_assocFun_div {M N : ℕ → ℝ} (hM : IsPosSeq M) (hN : IsPosSeq N)
    {t s : ℝ≥0} (ht : 0 < t)
    (hs : (s : ℝ≥0∞) < seqIota M) (hst : ((s / t : ℝ≥0) : ℝ≥0∞) < seqIota N) :
    erealDiff (assocFun M s) (assocFun N (s / t)) ≤ (assocFun (M / N) t : EReal) :=
  erealDiff_assocFun_le_assocFun_div_of_lt_top hM hN ht
    (assocFun_lt_top_of_lt_seqIota hM hs) (assocFun_lt_top_of_lt_seqIota hN hst)

/-- Theorem `propBomanLemma4inv` (universal upper bound, covering standard `(b)` and non-standard
`(a)`/`(c)` on `[0, M_ι / N_ι)`): `ω_M ⋆̂ ω_N ≤ ω_{M/N}`. -/
theorem upperConjEReal_assocFun_le {M N : ℕ → ℝ} (hM : IsPosSeq M) (hMlog : IsLogConvexSeq M)
    (hN : IsPosSeq N) (hNlog : IsLogConvexSeq N) {t : ℝ≥0} (ht : 0 < t)
    (ht_lt : (t : ℝ≥0∞) * seqIota N < seqIota M ∨ (seqIota M = ⊤ ∧ seqIota N = ⊤)) :
    upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t ≤
      (assocFun (M / N) t : EReal) := by
  have hMι : 0 < seqIota M := zero_lt_seqIota hM hMlog
  have hNι : 0 < seqIota N := zero_lt_seqIota hN hNlog
  rw [upperConjEReal_pos _ _ ht]
  refine iSup_le fun s ↦ ?_
  rcases ht_lt with hlt | ⟨hMt, hNt⟩
  · by_cases hst : ((s / t : ℝ≥0) : ℝ≥0∞) < seqIota N
    · have hsM : (s : ℝ≥0∞) < seqIota M := by
        calc (s : ℝ≥0∞) = (t : ℝ≥0∞) * ((s / t : ℝ≥0) : ℝ≥0∞) := by
              rw [ENNReal.coe_div ht.ne',
                ENNReal.mul_div_cancel (ENNReal.coe_ne_zero.2 ht.ne') ENNReal.coe_ne_top]
          _ ≤ (t : ℝ≥0∞) * seqIota N := mul_le_mul_right hst.le _
          _ < seqIota M := hlt
      exact erealDiff_assocFun_le_assocFun_div hM hN ht hsM hst
    · push Not at hst
      rcases lt_or_eq_of_le hst with hgt | heq
      · have hN_lt : seqIota N < ⊤ := hgt.trans ENNReal.coe_lt_top
        have hNtop : assocFun N (s / t) = ⊤ := assofunctsectlemma_ii hN hN_lt (s / t) hgt
        rcases eq_or_ne (assocFun M s) ⊤ with hMtop | hMne
        · rw [hMtop, hNtop, erealDiff_top_top]; exact EReal.coe_ennreal_nonneg _
        · rw [hNtop, erealDiff_of_ne_top_top hMne]; exact bot_le
      · have hsM : (s : ℝ≥0∞) < seqIota M := by
          calc (s : ℝ≥0∞) = (t : ℝ≥0∞) * ((s / t : ℝ≥0) : ℝ≥0∞) := by
                rw [ENNReal.coe_div ht.ne',
                  ENNReal.mul_div_cancel (ENNReal.coe_ne_zero.2 ht.ne') ENNReal.coe_ne_top]
            _ = (t : ℝ≥0∞) * seqIota N := by rw [heq]
            _ < seqIota M := hlt
        have hfinM := (assocFun_lt_top_of_lt_seqIota hM hsM).ne
        rcases eq_or_ne (assocFun N (s / t)) ⊤ with hNtop | hNne
        · rw [hNtop, erealDiff_of_ne_top_top hfinM]; exact bot_le
        · have hN_lt : seqIota N < ⊤ := heq ▸ ENNReal.coe_lt_top
          have hs_pos : 0 < s := by
            by_contra h0; simp only [not_lt, nonpos_iff_eq_zero] at h0; subst h0
            simp only [zero_div, ENNReal.coe_zero] at heq; exact hNι.ne heq.symm
          have hNlim : Tendsto (assocFun N) (𝓝[<] (s / t)) (𝓝 (assocFun N (s / t))) := by
            have heq' : (seqIota N).toNNReal = s / t := by rw [heq, ENNReal.toNNReal_coe]
            exact heq' ▸ tendsto_assocFun_nhdsLT_seqIota hN hNlog hN_lt
          have hMcont : ContinuousAt (assocFun M) s := by
            have hsub : (fun x : ℝ≥0 ↦ (assocWeightFun M x : ℝ≥0∞)) =ᶠ[𝓝 s] assocFun M := by
              filter_upwards [(isOpen_Iio.preimage ENNReal.continuous_coe).mem_nhds hsM] with x hx
              exact (assocFun_eq_coe_assocWeightFun (assocFun_lt_top_of_lt_seqIota hM hx)).symm
            have hcM := (continuousOn_assocWeightFun_below_seqIota hM hMlog s hsM).continuousAt
              ((isOpen_Iio.preimage ENNReal.continuous_coe).mem_nhds hsM)
            have hlim_coe := (ENNReal.continuous_coe.continuousAt.tendsto.comp hcM.tendsto).congr'
              hsub
            rwa [← assocFun_eq_coe_assocWeightFun
              (assocFun_lt_top_of_lt_seqIota hM hsM)] at hlim_coe
          have hlim_ereal :
              Tendsto (fun u : ℝ≥0 ↦ erealDiff (assocFun M u) (assocFun N (u / t)))
                (𝓝[<] s) (𝓝 (erealDiff (assocFun M s) (assocFun N (s / t)))) := by
            have hdiv : Tendsto (fun u : ℝ≥0 ↦ u / t) (𝓝[<] s) (𝓝[<] (s / t)) := by
              refine tendsto_nhdsWithin_iff.2
                ⟨(tendsto_id.div_const t).mono_left nhdsWithin_le_nhds,
                  eventually_nhdsWithin_of_forall fun u hu ↦ div_lt_div_of_pos_right hu ht⟩
            have hMreal : Tendsto (fun u : ℝ≥0 ↦ (assocFun M u).toReal) (𝓝[<] s)
                (𝓝 (assocFun M s).toReal) :=
              (ENNReal.continuousAt_toReal hfinM).tendsto.comp (hMcont.tendsto.mono_left
                nhdsWithin_le_nhds)
            have hNreal : Tendsto (fun u : ℝ≥0 ↦ (assocFun N (u / t)).toReal) (𝓝[<] s)
                (𝓝 (assocFun N (s / t)).toReal) :=
              (ENNReal.continuousAt_toReal hNne).tendsto.comp (hNlim.comp hdiv)
            have heq_f : (fun u : ℝ≥0 ↦ erealDiff (assocFun M u) (assocFun N (u / t))) =ᶠ[𝓝[<] s]
                fun u : ℝ≥0 ↦ ((assocFun M u).toReal - (assocFun N (u / t)).toReal : EReal) := by
              have hopen : IsOpen {u : ℝ≥0 | (u : ℝ≥0∞) < seqIota M} :=
                isOpen_Iio.preimage ENNReal.continuous_coe
              filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hsM), self_mem_nhdsWithin] with
                u huM hus
              have huN : ((u / t : ℝ≥0) : ℝ≥0∞) < seqIota N := by
                rw [heq, ENNReal.coe_lt_coe]; exact div_lt_div_of_pos_right hus ht
              have hfinMu := (assocFun_lt_top_of_lt_seqIota hM huM).ne
              have hfinNu := (assocFun_lt_top_of_lt_seqIota hN huN).ne
              rw [erealDiff_def, ite_eq_right (fun hc ↦ hfinMu hc.1), ite_eq_right hfinMu,
                ite_eq_right hfinNu, EReal.coe_sub]
            have heq_s : erealDiff (assocFun M s) (assocFun N (s / t)) =
                ((assocFun M s).toReal - (assocFun N (s / t)).toReal : EReal) := by
              rw [erealDiff_def, ite_eq_right (fun hc ↦ hfinM hc.1), ite_eq_right hfinM,
                ite_eq_right hNne, EReal.coe_sub]
            rw [heq_s]
            exact (continuous_coe_real_ereal.continuousAt.tendsto.comp
              (hMreal.sub hNreal)).congr' heq_f.symm
          have hnb : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs_pos⟩
          refine le_of_tendsto hlim_ereal (eventually_nhdsWithin_of_forall fun u hu ↦ ?_)
          have huN : ((u / t : ℝ≥0) : ℝ≥0∞) < seqIota N := by
            rw [heq, ENNReal.coe_lt_coe]; exact div_lt_div_of_pos_right hu ht
          have huM : (u : ℝ≥0∞) < seqIota M := (ENNReal.coe_lt_coe.2 hu).trans hsM
          exact erealDiff_assocFun_le_assocFun_div hM hN ht huM huN
  · exact erealDiff_assocFun_le_assocFun_div hM hN ht (hMt ▸ ENNReal.coe_lt_top)
      (hNt ▸ ENNReal.coe_lt_top)

/-- Theorem `propBomanLemma4inv` equality: when `M / N` is also log-convex,
`ω_M ⋆̂ ω_N = ω_{M/N}` on `[0, (M/N)_ι)`. -/
theorem upperConjEReal_assocFun_eq_of_isLogConvexSeq {M N : ℕ → ℝ}
    (hM : IsPosSeq M) (hMlog : IsLogConvexSeq M)
    (hN : IsPosSeq N) (hNlog : IsLogConvexSeq N)
    (hdiv_log : IsLogConvexSeq (M / N)) {t : ℝ≥0}
    (ht_lt : (t : ℝ≥0∞) < seqIota (M / N))
    (ht_dom : t = 0 ∨ (t : ℝ≥0∞) * seqIota N < seqIota M ∨ (seqIota M = ⊤ ∧ seqIota N = ⊤)) :
    upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t =
      (assocFun (M / N) t : EReal) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [upperConjEReal_zero, assocFun_zero]
  · have ht : 0 < t := pos_iff_ne_zero.2 ht0
    have h_le := upperConjEReal_assocFun_le hM hMlog hN hNlog ht (ht_dom.resolve_left ht0)
    refine le_antisymm h_le ?_
    have hdiv_pos : IsPosSeq (M / N) := hM.div hN
    rcases assocFun_eq_piecewise_of_lt_seqIota hdiv_pos hdiv_log ht_lt with
      h0 | ⟨p, hp1, hpt, htp, heq⟩
    · rw [h0.2, EReal.coe_ennreal_zero]
      exact le_trans (by simp [assocFun_zero])
        (le_upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) ht 0)
    · have ha : 0 < seqQuot N p := seqQuot_pos hN p
      have hb : seqQuot N p ≤ seqQuot N (p + 1) := seqQuot_mono hN hNlog hp1 (Nat.le_succ p)
      have hdiv_M : seqQuot M p = seqQuot (M / N) p * seqQuot N p := by
        rw [seqQuot_div]; simp only [Pi.div_apply]; field_simp [(seqQuot_pos hN p).ne']
      have hdiv_M1 : seqQuot M (p + 1) = seqQuot (M / N) (p + 1) * seqQuot N (p + 1) := by
        rw [seqQuot_div]; simp only [Pi.div_apply]
        rw [div_mul_cancel₀ _ (seqQuot_pos hN (p + 1)).ne']
      have hμ_ge : seqQuot M p ≤ seqQuot M (p + 1) := seqQuot_mono hM hMlog hp1 (Nat.le_succ p)
      set u₀ : ℝ := seqQuot (M / N) p
      set u₁ : ℝ := seqQuot (M / N) (p + 1)
      have hu₀ : 0 < u₀ := seqQuot_pos hdiv_pos p
      have hu₁ : u₀ ≤ u₁ := seqQuot_mono hdiv_pos hdiv_log hp1 (Nat.le_succ p)
      have ht_ge : u₀ ≤ (t : ℝ) := hpt
      have ht_le : (t : ℝ) ≤ u₁ := htp
      obtain ⟨sR, hsR_pos, hsR_a, hsR_b, hstR_c, hstR_d⟩ :
          ∃ sR : ℝ, 0 < sR ∧ seqQuot M p ≤ sR ∧ sR ≤ seqQuot M (p + 1) ∧
            seqQuot N p ≤ sR / (t : ℝ) ∧ sR / (t : ℝ) ≤ seqQuot N (p + 1) := by
        rcases eq_or_ne u₀ u₁ with hequ | hneu
        · have hteq : (t : ℝ) = u₀ := le_antisymm (ht_le.trans hequ.symm.le) ht_ge
          refine ⟨seqQuot M p, seqQuot_pos hM p, le_rfl, hμ_ge, ?_, ?_⟩
          · rw [hteq, hdiv_M, mul_div_cancel_left₀ _ hu₀.ne']
          · rw [hteq, hdiv_M, mul_div_cancel_left₀ _ hu₀.ne']; exact hb
        · have hult : u₀ < u₁ := lt_of_le_of_ne hu₁ hneu
          have hlog_pos : 0 < Real.log u₁ - Real.log u₀ := sub_pos.2 (Real.log_lt_log hu₀ hult)
          set θ : ℝ := (Real.log (t : ℝ) - Real.log u₀) / (Real.log u₁ - Real.log u₀)
          have htR : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.2 ht
          have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.2 (Real.log_le_log hu₀ ht_ge)) hlog_pos.le
          have hθ1 : θ ≤ 1 :=
            (div_le_one hlog_pos).2 (sub_le_sub_right (Real.log_le_log htR ht_le) _)
          have hlog_t : Real.log (t : ℝ) = (1 - θ) * Real.log u₀ + θ * Real.log u₁ := by
            have hm : θ * (Real.log u₁ - Real.log u₀) = Real.log (t : ℝ) - Real.log u₀ :=
              div_mul_cancel₀ _ hlog_pos.ne'
            linarith
          set sR : ℝ := (seqQuot M p) ^ (1 - θ) * (seqQuot M (p + 1)) ^ θ
          have hM0_pos : 0 < seqQuot M p := seqQuot_pos hM p
          have hM1_pos : 0 < seqQuot M (p + 1) := seqQuot_pos hM (p + 1)
          have hs_pos : 0 < sR := mul_pos (Real.rpow_pos_of_pos hM0_pos _)
            (Real.rpow_pos_of_pos hM1_pos _)
          have hlog_s : Real.log sR =
              (1 - θ) * Real.log (seqQuot M p) + θ * Real.log (seqQuot M (p + 1)) := by
            rw [Real.log_mul (Real.rpow_pos_of_pos hM0_pos _).ne'
              (Real.rpow_pos_of_pos hM1_pos _).ne', Real.log_rpow hM0_pos, Real.log_rpow hM1_pos]
          have hlog_st : Real.log (sR / (t : ℝ)) =
              (1 - θ) * Real.log (seqQuot N p) + θ * Real.log (seqQuot N (p + 1)) := by
            rw [Real.log_div hs_pos.ne' htR.ne', hlog_s, hlog_t, hdiv_M, hdiv_M1,
              Real.log_mul hu₀.ne' ha.ne', Real.log_mul (hu₀.trans_le hu₁).ne' (ha.trans_le hb).ne']
            ring
          refine ⟨sR, hs_pos, ?_, ?_, ?_, ?_⟩
          · rw [← Real.log_le_log_iff hM0_pos hs_pos, hlog_s]
            nlinarith [Real.log_le_log hM0_pos hμ_ge]
          · rw [← Real.log_le_log_iff hs_pos hM1_pos, hlog_s]
            nlinarith [Real.log_le_log hM0_pos hμ_ge]
          · rw [← Real.log_le_log_iff ha (div_pos hs_pos htR), hlog_st]
            nlinarith [Real.log_le_log ha hb]
          · rw [← Real.log_le_log_iff (div_pos hs_pos htR) (ha.trans_le hb), hlog_st]
            nlinarith [Real.log_le_log ha hb]
      set s₀ : ℝ≥0 := Real.toNNReal sR
      have hs₀_R : (s₀ : ℝ) = sR := Real.coe_toNNReal sR hsR_pos.le
      have hst₀_R : ((s₀ / t : ℝ≥0) : ℝ) = sR / (t : ℝ) := by rw [NNReal.coe_div, hs₀_R]
      have hMs₀ := assocFun_eq_of_mem_Icc_seqQuot hM hMlog hp1 (hs₀_R.symm ▸ hsR_a)
        (hs₀_R.symm ▸ hsR_b)
      have hNs₀ := assocFun_eq_of_mem_Icc_seqQuot hN hNlog hp1 (hst₀_R.symm ▸ hstR_c)
        (hst₀_R.symm ▸ hstR_d)
      have h1M : 1 ≤ M 0 * (s₀ : ℝ) ^ p / M p := by
        rw [one_le_div (hM p)]
        have hpR : (0 : ℝ) < p := by exact_mod_cast hp1
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (div_pos (hM p) (hM 0)).le _)
          ((hMlog.root_le_seqQuot hM hp1).trans (hs₀_R.symm ▸ hsR_a)) hpR.le
        rw [← Real.rpow_mul (div_pos (hM p) (hM 0)).le, inv_mul_cancel₀ hpR.ne', Real.rpow_one,
          Real.rpow_natCast, div_le_iff₀ (hM 0)] at hpow
        linarith
      have h1N : 1 ≤ N 0 * ((s₀ / t : ℝ≥0) : ℝ) ^ p / N p := by
        rw [one_le_div (hN p)]
        have hpR : (0 : ℝ) < p := by exact_mod_cast hp1
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (div_pos (hN p) (hN 0)).le _)
          ((hNlog.root_le_seqQuot hN hp1).trans (hst₀_R.symm ▸ hstR_c)) hpR.le
        rw [← Real.rpow_mul (div_pos (hN p) (hN 0)).le, inv_mul_cancel₀ hpR.ne', Real.rpow_one,
          Real.rpow_natCast, div_le_iff₀ (hN 0)] at hpow
        linarith
      have h1div : 1 ≤ (M / N) 0 * (t : ℝ) ^ p / (M / N) p := by
        rw [one_le_div (hdiv_pos p)]
        have hpR : (0 : ℝ) < p := by exact_mod_cast hp1
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (div_pos (hdiv_pos p) (hdiv_pos 0)).le _)
          ((hdiv_log.root_le_seqQuot hdiv_pos hp1).trans hpt) hpR.le
        rw [← Real.rpow_mul (div_pos (hdiv_pos p) (hdiv_pos 0)).le, inv_mul_cancel₀ hpR.ne',
          Real.rpow_one, Real.rpow_natCast, div_le_iff₀ (hdiv_pos 0)] at hpow
        linarith
      have hsub_log : Real.log ((M / N) 0 * (t : ℝ) ^ p / (M / N) p) =
          Real.log (M 0 * (s₀ : ℝ) ^ p / M p) -
            Real.log (N 0 * ((s₀ / t : ℝ≥0) : ℝ) ^ p / N p) := by
        have htR : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.2 ht
        have hs₀_pos : 0 < s₀ := Real.toNNReal_pos.2 hsR_pos
        rw [← Real.log_div (div_pos (mul_pos (hM 0) (pow_pos (NNReal.coe_pos.2 hs₀_pos) p))
          (hM p)).ne' (div_pos (mul_pos (hN 0) (pow_pos (NNReal.coe_pos.2 (div_pos hs₀_pos ht))
          p)) (hN p)).ne']
        congr 1; simp only [Pi.div_apply, NNReal.coe_div, div_pow]
        field_simp [htR.ne', (NNReal.coe_pos.2 hs₀_pos).ne', (hM p).ne', (hN p).ne', (hN 0).ne']
      rw [heq]
      calc (ENNReal.ofReal (Real.log ((M / N) 0 * (t : ℝ) ^ p / (M / N) p)) : EReal)
          = (Real.log ((M / N) 0 * (t : ℝ) ^ p / (M / N) p) : ℝ) := by
            rw [EReal.coe_ennreal_ofReal, max_eq_left (Real.log_nonneg h1div)]
        _ = ((Real.log (M 0 * (s₀ : ℝ) ^ p / M p) : ℝ) -
              (Real.log (N 0 * ((s₀ / t : ℝ≥0) : ℝ) ^ p / N p) : ℝ)) := by
            rw [hsub_log, EReal.coe_sub]
        _ = erealDiff (assocFun M s₀) (assocFun N (s₀ / t)) := by
            rw [hMs₀, hNs₀, erealDiff_def, ite_eq_right (fun hc ↦ ENNReal.ofReal_ne_top hc.1),
              ite_eq_right ENNReal.ofReal_ne_top, ite_eq_right ENNReal.ofReal_ne_top,
              ENNReal.toReal_ofReal (Real.log_nonneg h1M),
              ENNReal.toReal_ofReal (Real.log_nonneg h1N), EReal.coe_sub]
        _ ≤ upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) t :=
            le_upperConjEReal (fun s ↦ assocFun M s) (fun s ↦ assocFun N s) ht s₀

lemma seqTriangle_tendsto_div_root {M N : ℕ → ℝ} (hM : IsPosSeq M) (hN : IsPosSeq N)
    (htri : SeqTriangle N M) :
    Tendsto (fun p : ℕ ↦ ((M / N) p) ^ ((p : ℝ)⁻¹)) atTop atTop := by
  have hlim0 := (seqConstLimsup_eq_zero_iff_seqTriangle hN hM).2 htri
  have htop_div : Tendsto (fun p : ℕ ↦ ENNReal.ofReal (((M p / M 0) / (N p / N 0)) ^ ((p : ℝ)⁻¹)))
      atTop (𝓝 ⊤) := by
    have heq : (fun p : ℕ ↦ ENNReal.ofReal (((M p / M 0) / (N p / N 0)) ^ ((p : ℝ)⁻¹))) =
        fun p : ℕ ↦ (ENNReal.ofReal (((N p / N 0) / (M p / M 0)) ^ ((p : ℝ)⁻¹)))⁻¹ := by
      funext p
      have hpos : 0 < ((N p / N 0) / (M p / M 0)) ^ ((p : ℝ)⁻¹) :=
        Real.rpow_pos_of_pos (div_pos (div_pos (hN p) (hN 0)) (div_pos (hM p) (hM 0))) _
      rw [← ENNReal.ofReal_inv_of_pos hpos,
        ← Real.inv_rpow (div_pos (div_pos (hN p) (hN 0)) (div_pos (hM p) (hM 0))).le, inv_div]
    rw [heq]
    have h0 : Tendsto (fun p : ℕ ↦ ENNReal.ofReal (((N p / N 0) / (M p / M 0)) ^ ((p : ℝ)⁻¹)))
        atTop (𝓝 0) :=
      tendsto_order.2 ⟨fun _ hx ↦ absurd hx not_lt_bot, fun b hb ↦ by
        rw [seqConstLimsup_def] at hlim0
        exact Filter.eventually_lt_of_limsup_lt (hlim0 ▸ hb)⟩
    refine ENNReal.tendsto_nhds_top_iff_nnreal.2 fun B ↦ ?_
    have hbpos : 0 < (B : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.2 ENNReal.coe_ne_top
    filter_upwards [h0.eventually (gt_mem_nhds hbpos)] with p hp
    exact ENNReal.lt_inv_iff_lt_inv.1 hp
  rw [← seqIota_eq_top_iff_tendsto (hM.div hN), seqIota_def]
  have heq' : (fun p : ℕ ↦ ENNReal.ofReal (((M / N) p / (M / N) 0) ^ ((p : ℝ)⁻¹))) =
      fun p : ℕ ↦ ENNReal.ofReal (((M p / M 0) / (N p / N 0)) ^ ((p : ℝ)⁻¹)) := funext fun p ↦ by
    simp only [Pi.div_apply, div_div_div_comm]
  exact heq' ▸ htop_div.liminf_eq

lemma isUpperConjWellDef_assocWeightFun_of_seqTriangle {M N : ℕ → ℝ}
    (hM : IsPosSeq M) (hMtop : seqIota M = ⊤)
    (hN : IsPosSeq N) (hNlog : IsLogConvexSeq N) (hNtop : seqIota N = ⊤)
    (htri : SeqTriangle N M) :
    IsUpperConjWellDef (assocWeightFun M) (assocWeightFun N) := by
  have htopM := (seqIota_eq_top_iff_tendsto hM).1 hMtop
  have htopN := (seqIota_eq_top_iff_tendsto hN).1 hNtop
  rw [isUpperConjWellDef_iff_exists]
  intro t ht
  obtain ⟨D, hD1, hD⟩ := (seqTriangle_iff_assocFun_bound hM hN hNlog).1 htri t
  refine ⟨D, zero_lt_one.trans_le hD1, fun s ↦ ?_⟩
  have h1 := hD (s / t) (hNtop ▸ ENNReal.coe_lt_top)
  rw [mul_div_cancel₀ _ ht.ne', assocFun_eq_coe_assocWeightFun_of_tendsto hM htopM s,
    assocFun_eq_coe_assocWeightFun_of_tendsto hN htopN (s / t), ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_add (NNReal.coe_nonneg _) (zero_le_one.trans hD1)] at h1
  have h2 := (ENNReal.ofReal_le_ofReal_iff (add_nonneg (NNReal.coe_nonneg _)
    (zero_le_one.trans hD1))).1 h1
  linarith

private lemma coe_upperConj_eq_upperConjEReal_of_nonneg {σ τ : ℝ≥0 → ℝ≥0} {t : ℝ≥0}
    (ht : 0 < t) (hτ0 : τ 0 = 0)
    (hfin : upperConjEReal (fun s ↦ σ s) (fun s ↦ τ s) t < ⊤) :
    ((upperConj σ τ t : ℝ≥0) : EReal) = upperConjEReal (fun s ↦ σ s) (fun s ↦ τ s) t :=
  coe_upperConj (le_trans (by simp [hτ0, EReal.coe_ennreal_nonneg])
    (le_upperConjEReal (fun s ↦ (σ s : ℝ≥0∞)) (fun s ↦ (τ s : ℝ≥0∞)) ht 0)) hfin

/-- Theorem `propBomanLemma4inv` in the standard setting (`M_ι = N_ι = ∞` and `N ◁ M`)
on `ℝ≥0` for `upperConj`. -/
theorem upperConj_assocWeightFun_le {M N : ℕ → ℝ} (hM : IsPosSeq M) (hMlog : IsLogConvexSeq M)
    (hMtop : seqIota M = ⊤) (hN : IsPosSeq N) (hNlog : IsLogConvexSeq N)
    (hNtop : seqIota N = ⊤) (htri : SeqTriangle N M) (t : ℝ≥0) :
    upperConj (assocWeightFun M) (assocWeightFun N) t ≤ assocWeightFun (M / N) t := by
  have htopM := (seqIota_eq_top_iff_tendsto hM).1 hMtop
  have htopN := (seqIota_eq_top_iff_tendsto hN).1 hNtop
  have htopMN := seqTriangle_tendsto_div_root hM hN htri
  have hwd := isUpperConjWellDef_assocWeightFun_of_seqTriangle hM hMtop hN hNlog hNtop htri
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [upperConj_zero, assocFun_zero, assocWeightFun_def]
  · have ht : 0 < t := pos_iff_ne_zero.2 ht0
    have h_le := upperConjEReal_assocFun_le hM hMlog hN hNlog ht (Or.inr ⟨hMtop, hNtop⟩)
    rw [assocFun_eq_coe_assocWeightFun_of_tendsto (hM.div hN) htopMN t] at h_le
    have hfin := (isUpperConjWellDef_iff _ _).1 hwd t ht
    have hN0 : assocWeightFun N 0 = 0 := by simp [assocWeightFun_def, assocFun_zero]
    have hcoe : (upperConj (assocWeightFun M) (assocWeightFun N) t : EReal) ≤
        ((assocWeightFun (M / N) t : ℝ≥0∞) : EReal) := by
      have heq : (fun s ↦ (assocWeightFun M s : ℝ≥0∞)) = fun s ↦ assocFun M s := funext fun s ↦
        (assocFun_eq_coe_assocWeightFun_of_tendsto hM htopM s).symm
      have heq' : (fun s ↦ (assocWeightFun N s : ℝ≥0∞)) = fun s ↦ assocFun N s := funext fun s ↦
        (assocFun_eq_coe_assocWeightFun_of_tendsto hN htopN s).symm
      rwa [coe_upperConj_eq_upperConjEReal_of_nonneg ht hN0 hfin, heq, heq']
    have hcoe' : ((upperConj (assocWeightFun M) (assocWeightFun N) t : ℝ) : EReal) ≤
        ((assocWeightFun (M / N) t : ℝ) : EReal) := by simpa using hcoe
    exact NNReal.coe_le_coe.1 (EReal.coe_le_coe_iff.1 hcoe')

/-- Theorem `propBomanLemma4inv` equality in the standard setting (`M_ι = N_ι = ∞`, `N ◁ M`,
and `M / N` log-convex) on `ℝ≥0`. -/
theorem upperConj_assocWeightFun_eq_of_isLogConvexSeq {M N : ℕ → ℝ}
    (hM : IsPosSeq M) (hMlog : IsLogConvexSeq M) (hMtop : seqIota M = ⊤)
    (hN : IsPosSeq N) (hNlog : IsLogConvexSeq N) (hNtop : seqIota N = ⊤)
    (hdiv_log : IsLogConvexSeq (M / N)) (htri : SeqTriangle N M) (t : ℝ≥0) :
    upperConj (assocWeightFun M) (assocWeightFun N) t = assocWeightFun (M / N) t := by
  have htopM := (seqIota_eq_top_iff_tendsto hM).1 hMtop
  have htopN := (seqIota_eq_top_iff_tendsto hN).1 hNtop
  have htopMN := seqTriangle_tendsto_div_root hM hN htri
  have hdiv_iota : seqIota (M / N) = ⊤ := (seqIota_eq_top_iff_tendsto (hM.div hN)).2 htopMN
  have hwd := isUpperConjWellDef_assocWeightFun_of_seqTriangle hM hMtop hN hNlog hNtop htri
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [upperConj_zero, assocFun_zero, assocWeightFun_def]
  · have ht : 0 < t := pos_iff_ne_zero.2 ht0
    have heq := upperConjEReal_assocFun_eq_of_isLogConvexSeq hM hMlog hN hNlog hdiv_log
      (t := t) (hdiv_iota ▸ ENNReal.coe_lt_top) (Or.inr (Or.inr ⟨hMtop, hNtop⟩))
    have hfin := (isUpperConjWellDef_iff _ _).1 hwd t ht
    have hN0 : assocWeightFun N 0 = 0 := by simp [assocWeightFun_def, assocFun_zero]
    have hcoe : (upperConj (assocWeightFun M) (assocWeightFun N) t : EReal) =
        ((assocWeightFun (M / N) t : ℝ≥0∞) : EReal) := by
      have heqM : (fun s ↦ (assocWeightFun M s : ℝ≥0∞)) = fun s ↦ assocFun M s := funext fun s ↦
        (assocFun_eq_coe_assocWeightFun_of_tendsto hM htopM s).symm
      have heqN : (fun s ↦ (assocWeightFun N s : ℝ≥0∞)) = fun s ↦ assocFun N s := funext fun s ↦
        (assocFun_eq_coe_assocWeightFun_of_tendsto hN htopN s).symm
      rw [coe_upperConj_eq_upperConjEReal_of_nonneg ht hN0 hfin, heqM, heqN, heq,
        assocFun_eq_coe_assocWeightFun_of_tendsto (hM.div hN) htopMN t]
    exact NNReal.coe_injective (EReal.coe_eq_coe_iff.1 (by simpa using hcoe))

/-- Appendix A.2 `(c)` for `M = N`: when `M` is log-convex, `ω_{M/M}(t) = 0` on `[0, 1]` and
`+∞` on `(1, ∞)`, and `ω_M ⋆̂ ω_M ≤ ω_{M/M}` on `[0, 1)` (while diverging on `(1, ∞)`). -/
lemma assocFun_div_self_eq_piecewise {M : ℕ → ℝ} (hM : IsPosSeq M) :
    (∀ t : ℝ≥0, t ≤ 1 → assocFun (M / M) t = 0) ∧
      (∀ t : ℝ≥0, 1 < t → assocFun (M / M) t = ⊤) := by
  have h1 : M / M = (1 : ℕ → ℝ) := funext fun p ↦ by simp [Pi.div_apply, div_self (hM.ne_zero p)]
  rw [h1]
  have h1pos : IsPosSeq (1 : ℕ → ℝ) := fun _ ↦ one_pos
  have hiota : seqIota (1 : ℕ → ℝ) = 1 := by
    have ht : Tendsto (fun p : ℕ ↦ ENNReal.ofReal (((1 : ℕ → ℝ) p / (1 : ℕ → ℝ) 0) ^ ((p : ℝ)⁻¹)))
        atTop (𝓝 1) := by simp
    exact ht.liminf_eq
  refine ⟨fun t ht ↦ assocFun_eq_zero_of_le_seqInf h1pos ?_,
    fun t ht ↦ assofunctsectlemma_ii h1pos (hiota ▸ ENNReal.one_lt_top) t
      (hiota ▸ ENNReal.one_lt_coe_iff.2 ht)⟩
  · have h1log : IsLogConvexSeq (1 : ℕ → ℝ) := fun p _ ↦ by simp
    rw [seqInf_eq_seqQuot_one h1pos h1log, seqQuot_succ]
    simpa [ENNReal.ofReal_one] using ENNReal.coe_le_coe.2 ht

/-- Example `uppertrafoGevreyex`: for `0 < α < β`, `ω_{G^β} ⋆̂ ω_{G^α} = ω_{G^{β - α}}`, and
`β = γ(ω_{G^β} ⋆̂ ω_{G^α}) + α = γ̄(ω_{G^β} ⋆̂ ω_{G^α}) + α`. -/
theorem uppertrafoGevreyex {α β : ℝ} (hα : 0 < α) (hβ : α < β) :
    (∀ t : ℝ≥0, upperConj (assocWeightFun (gevreySeq β)) (assocWeightFun (gevreySeq α)) t =
        assocWeightFun (gevreySeq (β - α)) t) ∧
      ENNReal.ofReal β =
        gammaIndex (upperConj (assocWeightFun (gevreySeq β)) (assocWeightFun (gevreySeq α))) +
          ENNReal.ofReal α ∧
      gammaIndex (upperConj (assocWeightFun (gevreySeq β)) (assocWeightFun (gevreySeq α))) +
          ENNReal.ofReal α =
        gammaBarIndex (upperConj (assocWeightFun (gevreySeq β)) (assocWeightFun (gevreySeq α))) +
          ENNReal.ofReal α := by
  have hβpos : 0 < β := hα.trans hβ
  have hlcα := inLC_gevreySeq hα
  have hlcβ := inLC_gevreySeq hβpos
  have hlc_div := inLC_gevreySeq (sub_pos.2 hβ)
  have htri : SeqTriangle (gevreySeq α) (gevreySeq β) := by
    rw [← seqConstLimsup_eq_zero_iff_seqTriangle hlcα.isPosSeq hlcβ.isPosSeq]
    rw [seqConstLimsup_def]
    have h0 : Tendsto (fun p : ℕ ↦ ENNReal.ofReal
        (((gevreySeq α p / gevreySeq α 0) / (gevreySeq β p / gevreySeq β 0)) ^ ((p : ℝ)⁻¹)))
        atTop (𝓝 0) := by
      have heq : (fun p : ℕ ↦ ENNReal.ofReal
          (((gevreySeq α p / gevreySeq α 0) / (gevreySeq β p / gevreySeq β 0)) ^ ((p : ℝ)⁻¹))) =
          fun p : ℕ ↦ (ENNReal.ofReal ((gevreySeq (β - α) p) ^ ((p : ℝ)⁻¹)))⁻¹ := by
        funext p
        have hpos : 0 < (gevreySeq (β - α) p) ^ ((p : ℝ)⁻¹) :=
          Real.rpow_pos_of_pos (hlc_div.isPosSeq p) _
        rw [← ENNReal.ofReal_inv_of_pos hpos, ← Real.inv_rpow (hlc_div.isPosSeq p).le]
        congr 2; simp only [gevreySeq_apply, Nat.factorial_zero, Nat.cast_one, Real.one_rpow,
          div_one]
        rw [Real.rpow_sub (by exact_mod_cast Nat.factorial_pos p), inv_div]
      rw [heq]
      refine tendsto_order.2 ⟨fun _ hx ↦ absurd hx not_lt_bot, fun b hb ↦ ?_⟩
      filter_upwards [(ENNReal.tendsto_ofReal_nhds_top.2 hlc_div.tendsto_root).eventually
        (lt_mem_nhds (ENNReal.inv_lt_top.2 hb))] with p hp
      exact ENNReal.inv_lt_iff_inv_lt.1 hp
    exact h0.limsup_eq
  have heq : upperConj (assocWeightFun (gevreySeq β)) (assocWeightFun (gevreySeq α)) =
      assocWeightFun (gevreySeq (β - α)) := by
    funext t
    rw [← gevreySeq_div_gevreySeq]
    exact upperConj_assocWeightFun_eq_of_isLogConvexSeq hlcβ.isPosSeq hlcβ.isLogConvexSeq
      hlcβ.seqIota_eq_top hlcα.isPosSeq hlcα.isLogConvexSeq hlcα.seqIota_eq_top
      (by rw [gevreySeq_div_gevreySeq]; exact hlc_div.isLogConvexSeq) htri t
  have h1 : gammaIndex (upperConj (assocWeightFun (gevreySeq β)) (assocWeightFun (gevreySeq α))) +
      ENNReal.ofReal α = ENNReal.ofReal β := by
    rw [heq, gammaIndex_assocWeightFun_gevreySeq (sub_pos.2 hβ),
      ← ENNReal.ofReal_add (sub_pos.2 hβ).le hα.le, sub_add_cancel]
  have h2 :
      gammaBarIndex (upperConj (assocWeightFun (gevreySeq β)) (assocWeightFun (gevreySeq α))) +
        ENNReal.ofReal α = ENNReal.ofReal β := by
    rw [heq, gammaBarIndex_assocWeightFun_gevreySeq (sub_pos.2 hβ),
      ← ENNReal.ofReal_add (sub_pos.2 hβ).le hα.le, sub_add_cancel]
  exact ⟨fun t ↦ congrFun heq t, h1.symm, h1.trans h2.symm⟩

end UpperAssociatedConjugates

end Papers.arxiv_2505_07497

end

