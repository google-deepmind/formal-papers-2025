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

public import Papers.arxiv_2505_07497.SupplementaryResults

/-!
# Inverse Operations Between Generalized Legendre Conjugates

Formalization of Section 6 (`inversection`) of Gerhard Schindl, *Generalized upper and lower
Legendre conjugates for weight functions* (`arXiv:2505.07497v2`).

## Main declarations

* `propBomanLemma4comb_i`, `propBomanLemma4comb_ii`: exact inversion identities in the
  weight-sequence setting (`(ω_M ⋆̌ ω_N) ⋆̂ ω_N = ω_M` and `ω_M = ω_N ⋆̌ (ω_M ⋆̂ ω_N)`).
* `inversethm`, `bddBelow_sub_iff_exists_pos_bound`, `le_lowerConj_upperConj_self`,
  `inversethmcor`: general weight-function bounds, asymptotic comparisons, and the pointwise
  sandwich for `ω ⋆̌ (σ ⋆̂ τ)` and `τ ⋆̌ (σ ⋆̂ τ)`.
* `inversethm1_i`, `inversethm1_ii`, `inversethm1_iii`, `inversethm1`: pointwise estimates and
  weight-function stability for `(ω ⋆̌ σ) ⋆̂ τ`, `(σ ⋆̌ τ) ⋆̂ τ`, and `(σ ⋆̌ τ) ⋆̂ σ`.
* `inversethm1cor_of_jump`, `inversethm1cor`: counterexample showing
  `lim_{t → 0⁺} (ω ⋆̂ ω₁)(t) ≠ ω(0) - ω₁(0) = (ω ⋆̂ ω₁)(0)` even when `ω ⋆̂ ω₁` is a weight
  function and `ω₁(0) = 0`.

## Source correspondence

* `GeneralizedLegendreenvelope.tex`, Section 6 (`inversection`).
  Section 5.3 (`supplsection`) appears in `SupplementaryResults`, Appendix A.1 appears in
  `NonstandardCases`, and Appendix A.2–A.3 appear in `NonstandardExtensions`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

namespace Papers.arxiv_2505_07497

section InverseOperations

/-! ### Weight-Sequence Inversion Identities (`propBomanLemma4comb`) -/

/-- Theorem `propBomanLemma4comb` `(i)`: for positive log-convex sequences `M, N` with
`M_ι = N_ι = ∞`, `(ω_M ⋆̌ ω_N) ⋆̂ ω_N = ω_M` and `(ω_M ⋆̌ ω_N) ⋆̂ ω_M = ω_N`. -/
theorem propBomanLemma4comb_i {M N : ℕ → ℝ}
    (hMpos : IsPosSeq M) (hMlog : IsLogConvexSeq M) (hMtop : seqIota M = ⊤)
    (hNpos : IsPosSeq N) (hNlog : IsLogConvexSeq N) (hNtop : seqIota N = ⊤) :
    upperConj (lowerConj (assocWeightFun M) (assocWeightFun N)) (assocWeightFun N) =
        assocWeightFun M ∧
      upperConj (lowerConj (assocWeightFun M) (assocWeightFun N)) (assocWeightFun M) =
        assocWeightFun N := by
  have hstep : ∀ {P Q : ℕ → ℝ},
      IsPosSeq P → IsLogConvexSeq P → seqIota P = ⊤ →
      IsPosSeq Q → IsLogConvexSeq Q → seqIota Q = ⊤ →
      upperConj (lowerConj (assocWeightFun P) (assocWeightFun Q)) (assocWeightFun Q) =
        assocWeightFun P := by
    intro P Q hPpos hPlog hPtop hQpos hQlog hQtop
    have hPtop' := (seqIota_eq_top_iff_tendsto hPpos).1 hPtop
    have hPQpos := hPpos.mul hQpos
    have hPQlog := hPlog.mul hQlog
    have hPQtop : seqIota (P * Q) = ⊤ := by
      rw [seqIota_mul_eq hPpos hPlog hQpos hQlog, hPtop, hQtop, ENNReal.top_mul_top]
    have htri : SeqTriangle Q (P * Q) := by
      rw [seqTriangle_iff_forall hQpos hPQpos]
      intro h hh
      obtain ⟨A, hA1, hA⟩ := exists_const_mul_le_of_tendsto_root hPpos hPtop'
        (B := h⁻¹) (inv_pos.2 hh)
      refine ⟨A, hA1, fun p ↦ ?_⟩
      simp only [Pi.mul_apply]
      calc Q p = (h⁻¹) ^ p * h ^ p * Q p := by
            rw [← mul_pow, inv_mul_cancel₀ hh.ne', one_pow, one_mul]
        _ ≤ (A * P p) * h ^ p * Q p :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hA p) (pow_nonneg hh.le _))
              (hQpos p).le
        _ = A * h ^ p * (P p * Q p) := by ring
    have hdiv_eq : (P * Q) / Q = P := funext fun p ↦ by
      simp only [Pi.div_apply, Pi.mul_apply]; exact mul_div_cancel_right₀ _ (hQpos.ne_zero p)
    have hdiv_log : IsLogConvexSeq ((P * Q) / Q) := by rw [hdiv_eq]; exact hPlog
    have heq_low : lowerConj (assocWeightFun P) (assocWeightFun Q) = assocWeightFun (P * Q) :=
      funext fun t ↦ (lowerConj_assocWeightFun_eq hPpos hPlog hPtop hQpos hQlog hQtop t).symm
    rw [heq_low]
    funext t
    have hup := upperConj_assocWeightFun_eq_of_isLogConvexSeq
      hPQpos hPQlog hPQtop hQpos hQlog hQtop hdiv_log htri t
    rwa [hdiv_eq] at hup
  exact ⟨hstep hMpos hMlog hMtop hNpos hNlog hNtop,
    by rw [lowerConj_comm]; exact hstep hNpos hNlog hNtop hMpos hMlog hMtop⟩

/-- Theorem `propBomanLemma4comb` `(ii)`: for positive log-convex sequences `M, N` with
`M_ι = N_ι = ∞`, `N ◁ M`, and `M / N` log-convex,
`ω_M = ω_N ⋆̌ (ω_M ⋆̂ ω_N) = (ω_M ⋆̂ ω_N) ⋆̌ ω_N`. -/
theorem propBomanLemma4comb_ii {M N : ℕ → ℝ}
    (hMpos : IsPosSeq M) (hMlog : IsLogConvexSeq M) (hMtop : seqIota M = ⊤)
    (hNpos : IsPosSeq N) (hNlog : IsLogConvexSeq N) (hNtop : seqIota N = ⊤)
    (hdiv_log : IsLogConvexSeq (M / N)) (htri : SeqTriangle N M) :
    assocWeightFun M =
        lowerConj (assocWeightFun N) (upperConj (assocWeightFun M) (assocWeightFun N)) ∧
      lowerConj (assocWeightFun N) (upperConj (assocWeightFun M) (assocWeightFun N)) =
        lowerConj (upperConj (assocWeightFun M) (assocWeightFun N)) (assocWeightFun N) := by
  have hdiv_pos : IsPosSeq (M / N) := hMpos.div hNpos
  have hdiv_tend := seqTriangle_tendsto_div_root hMpos hNpos htri
  have hdiv_iota : seqIota (M / N) = ⊤ := (seqIota_eq_top_iff_tendsto hdiv_pos).2 hdiv_tend
  have heq_up : upperConj (assocWeightFun M) (assocWeightFun N) = assocWeightFun (M / N) :=
    funext fun t ↦ upperConj_assocWeightFun_eq_of_isLogConvexSeq
      hMpos hMlog hMtop hNpos hNlog hNtop hdiv_log htri t
  have hmul_eq : N * (M / N) = M := funext fun p ↦ by
    simp only [Pi.mul_apply, Pi.div_apply]; exact mul_div_cancel₀ _ (hNpos.ne_zero p)
  refine ⟨?_, lowerConj_comm _ _⟩
  rw [heq_up]
  funext t
  have hlow := lowerConj_assocWeightFun_eq hNpos hNlog hNtop hdiv_pos hdiv_log hdiv_iota t
  rwa [hmul_eq] at hlow

/-! ### General Weight-Function Inversion Bounds (`inversethm`, `inversethmcor`) -/

/-- Proposition `inversethm`: general bounds and asymptotic comparisons for `ω ⋆̌ (σ ⋆̂ τ)`
when `τ(0) = 0` and `σ ⋆̂ τ` is well defined. -/
theorem inversethm {ω σ τ : ℝ≥0 → ℝ≥0} (hω : IsWeightFun ω) (hσ : IsWeightFun σ)
    (hτ : IsWeightFun τ) (hτ0 : τ 0 = 0) (hwd : IsUpperConjWellDef σ τ) :
    IsWeightFun (lowerConj ω (upperConj σ τ)) ∧
    lowerConj ω (upperConj σ τ) 0 = ω 0 + σ 0 ∧
    (∀ t : ℝ≥0, 0 < t →
      (σ t : EReal) + ⨅ u : {u : ℝ≥0 // 0 < u}, ((ω u.1 : EReal) - (τ u.1 : EReal)) ≤
        (lowerConj ω (upperConj σ τ) t : EReal)) ∧
    (∀ t : ℝ≥0, lowerConj ω (upperConj σ τ) t ≤
      min (ω t + upperConj σ τ 1) (upperConj σ τ t + ω 1)) ∧
    Filter.limsup (fun t : ℝ≥0 ↦ ENNReal.ofReal
      ((lowerConj ω (upperConj σ τ) t : ℝ) / (min (ω t) (upperConj σ τ t) : ℝ))) atTop ≤ 1 ∧
    WeightPreceq (upperConj σ τ) (lowerConj ω (upperConj σ τ)) ∧
    WeightPreceq ω (lowerConj ω (upperConj σ τ)) := by
  have hw_up : IsWeightFun (upperConj σ τ) := isWeightFun_upperConj hσ hτ hτ0 hwd
  have hw_lc : IsWeightFun (lowerConj ω (upperConj σ τ)) := hω.lowerConj hw_up
  have h0 : lowerConj ω (upperConj σ τ) 0 = ω 0 + σ 0 := by
    rw [lowerConj_zero, upperConj_zero_of_zero hτ0]
  have h_le : ∀ t : ℝ≥0, lowerConj ω (upperConj σ τ) t ≤
      min (ω t + upperConj σ τ 1) (upperConj σ τ t + ω 1) := fun t ↦ by
    simpa only [mul_one, add_comm (ω 1)] using
      lowerConj_mul_le_min hω.monotone hw_up.monotone t 1
  have h_lim : Filter.limsup (fun t : ℝ≥0 ↦ ENNReal.ofReal
      ((lowerConj ω (upperConj σ τ) t : ℝ) / (min (ω t) (upperConj σ τ t) : ℝ))) atTop ≤ 1 := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    set M₀ : ℝ := max (upperConj σ τ 1 : ℝ) (ω 1 : ℝ)
    have hM₀_nn : 0 ≤ M₀ := le_trans (NNReal.coe_nonneg _) (le_max_right _ _)
    have hmin_top : Tendsto (fun t : ℝ≥0 ↦ (min (ω t) (upperConj σ τ t) : ℝ)) atTop atTop :=
      tendsto_atTop.2 fun b ↦
        ((hω.tendsto_coe_real_atTop.eventually_ge_atTop b).and
          (hw_up.tendsto_coe_real_atTop.eventually_ge_atTop b)).mono fun t ⟨h1, h2⟩ ↦
          le_min h1 h2
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hmin_top.eventually_gt_atTop (max 0 (M₀ / (ε : ℝ)))] with t ht
    have hm_pos : (0 : ℝ) < (min (ω t) (upperConj σ τ t) : ℝ) :=
      (le_max_left _ _).trans_lt ht
    have hM₀_le : M₀ ≤ (ε : ℝ) * (min (ω t) (upperConj σ τ t) : ℝ) := by
      have h1 := (le_max_right 0 (M₀ / (ε : ℝ))).trans_lt ht
      rw [div_lt_iff₀ (NNReal.coe_pos.2 hε), mul_comm] at h1
      exact h1.le
    have hmin_bound : (lowerConj ω (upperConj σ τ) t : ℝ) ≤
        (min (ω t) (upperConj σ τ t) : ℝ) + M₀ := by
      have h1 : (lowerConj ω (upperConj σ τ) t : ℝ) ≤
          min ((ω t : ℝ) + (upperConj σ τ 1 : ℝ)) ((upperConj σ τ t : ℝ) + (ω 1 : ℝ)) := by
        exact_mod_cast h_le t
      rcases le_total (ω t) (upperConj σ τ t) with hωu | hωu
      · rw [min_eq_left (NNReal.coe_le_coe.2 hωu)]
        exact h1.trans ((min_le_left _ _).trans (add_le_add le_rfl (le_max_left _ _)))
      · rw [min_eq_right (NNReal.coe_le_coe.2 hωu)]
        exact h1.trans ((min_le_right _ _).trans (add_le_add le_rfl (le_max_right _ _)))
    have hdiv : (lowerConj ω (upperConj σ τ) t : ℝ) / (min (ω t) (upperConj σ τ t) : ℝ) ≤
        1 + (ε : ℝ) := by
      rw [div_le_iff₀ hm_pos]
      calc (lowerConj ω (upperConj σ τ) t : ℝ)
          ≤ (min (ω t) (upperConj σ τ t) : ℝ) + M₀ := hmin_bound
        _ ≤ (min (ω t) (upperConj σ τ t) : ℝ) +
              (ε : ℝ) * (min (ω t) (upperConj σ τ t) : ℝ) := add_le_add le_rfl hM₀_le
        _ = (1 + (ε : ℝ)) * (min (ω t) (upperConj σ τ t) : ℝ) := by ring
    rw [← ENNReal.coe_one, ← ENNReal.coe_add, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_add,
      NNReal.coe_one]
    exact ENNReal.ofReal_le_ofReal hdiv
  refine ⟨hw_lc, h0, fun t ht ↦ ?_, h_le, h_lim,
      weightPreceq_right_lowerConj hω.monotone hw_up,
      weightPreceq_left_lowerConj hω hw_up.monotone⟩
  set I : EReal := ⨅ u : {u : ℝ≥0 // 0 < u}, ((ω u.1 : EReal) - (τ u.1 : EReal))
  have hI_ne_top : I ≠ ⊤ := by
    have hle1 : I ≤ (((ω 1 : ℝ) - (τ 1 : ℝ) : ℝ) : EReal) :=
      iInf_le (fun u : {u : ℝ≥0 // 0 < u} ↦ ((ω u.1 : EReal) - (τ u.1 : EReal))) ⟨1, one_pos⟩
    exact (lt_of_le_of_lt hle1 (EReal.coe_lt_top _)).ne
  rcases eq_or_ne I ⊥ with hbot | hnbot
  · rw [hbot, EReal.add_bot]; exact bot_le
  · have hI_coe : I = (I.toReal : EReal) := (EReal.coe_toReal hI_ne_top hnbot).symm
    have hI_le : ∀ s : {s : ℝ≥0 // 0 < s}, I.toReal ≤ (ω s.1 : ℝ) - (τ s.1 : ℝ) := fun s ↦ by
      have h1 : I ≤ ((ω s.1 : EReal) - (τ s.1 : EReal)) :=
        iInf_le (fun u : {u : ℝ≥0 // 0 < u} ↦ ((ω u.1 : EReal) - (τ u.1 : EReal))) s
      rw [hI_coe] at h1
      simpa only [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub, EReal.coe_le_coe_iff] using h1
    set a : ℝ≥0 := Real.toNNReal ((σ t : ℝ) + I.toReal)
    have ha_le : a ≤ lowerConj ω (upperConj σ τ) t := by
      rw [lowerConj_pos _ _ ht]
      refine le_ciInf fun s ↦ ?_
      rw [← NNReal.coe_le_coe]
      refine Real.toNNReal_le_iff_le_coe.2 ?_
      have hts0 : 0 < t / s.1 := div_pos ht s.2
      have hdiff := sub_le_upperConj_real hts0 ((isUpperConjWellDef_iff _ _).1 hwd (t / s.1) hts0) t
      rw [div_div_eq_mul_div, mul_div_cancel_left₀ s.1 ht.ne'] at hdiff
      have hsI := hI_le s
      rw [NNReal.coe_add]; linarith
    have hcoe : (σ t : EReal) + I = (((σ t : ℝ) + I.toReal : ℝ) : EReal) := by
      conv_lhs => rw [hI_coe, EReal.coe_nnreal_eq_coe_real, ← EReal.coe_add]
    rw [hcoe, EReal.coe_nnreal_eq_coe_real, EReal.coe_le_coe_iff]
    exact (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.2 ha_le)

/-- Characterization of `C_{ω,τ} = ⨅ u > 0, (ω(u) - τ(u)) > -∞` via a global additive bound
`∃ C > 0, ∀ u ≥ 0, τ(u) ≤ ω(u) + C` when `τ(0) = 0`. -/
lemma bddBelow_sub_iff_exists_pos_bound {ω τ : ℝ≥0 → ℝ≥0} (hτ0 : τ 0 = 0) :
    (⊥ : EReal) < ⨅ u : {u : ℝ≥0 // 0 < u}, ((ω u.1 : EReal) - (τ u.1 : EReal)) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ≥0, (τ u : ℝ) ≤ (ω u : ℝ) + C := by
  set I : EReal := ⨅ u : {u : ℝ≥0 // 0 < u}, ((ω u.1 : EReal) - (τ u.1 : EReal))
  have hI_ne_top : I ≠ ⊤ := by
    have h1 :=
      iInf_le (fun u : {u : ℝ≥0 // 0 < u} ↦ ((ω u.1 : EReal) - (τ u.1 : EReal))) ⟨1, one_pos⟩
    exact (lt_of_le_of_lt h1 (EReal.coe_lt_top _)).ne
  constructor
  · intro hbot
    refine ⟨max (-I.toReal) 1, zero_lt_one.trans_le (le_max_right _ _), fun u ↦ ?_⟩
    rcases eq_or_ne u 0 with rfl | hu0
    · rw [hτ0, NNReal.coe_zero]
      exact add_nonneg (NNReal.coe_nonneg _) (zero_le_one.trans (le_max_right _ _))
    · have hu : 0 < u := pos_iff_ne_zero.2 hu0
      have h1 : I ≤ ((ω u : EReal) - (τ u : EReal)) :=
        iInf_le (fun v : {v : ℝ≥0 // 0 < v} ↦ ((ω v.1 : EReal) - (τ v.1 : EReal))) ⟨u, hu⟩
      rw [← EReal.coe_toReal hI_ne_top hbot.ne'] at h1
      have h1R : I.toReal ≤ (ω u : ℝ) - (τ u : ℝ) := by
        simpa only [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub, EReal.coe_le_coe_iff] using h1
      linarith [le_max_left (-I.toReal) 1]
  · rintro ⟨C, _, hC⟩
    have hge : ((-C : ℝ) : EReal) ≤ I := le_iInf fun u ↦ by
      have hu : -C ≤ (ω u.1 : ℝ) - (τ u.1 : ℝ) := by linarith [hC u.1]
      simpa only [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub, EReal.coe_le_coe_iff] using hu
    exact (EReal.bot_lt_coe _).trans_le hge

/-- Pointwise lower bound `σ(t) ≤ (τ ⋆̌ (σ ⋆̂ τ))(t)` for all `t ≥ 0` when `τ(0) = 0` and
`σ ⋆̂ τ` is well defined. -/
lemma le_lowerConj_upperConj_self {σ τ : ℝ≥0 → ℝ≥0} (hσ : IsWeightFun σ) (hτ : IsWeightFun τ)
    (hτ0 : τ 0 = 0) (hwd : IsUpperConjWellDef σ τ) (t : ℝ≥0) :
    σ t ≤ lowerConj τ (upperConj σ τ) t := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [lowerConj_zero, hτ0, upperConj_zero_of_zero hτ0]
  · have ht : 0 < t := pos_iff_ne_zero.2 ht0
    obtain ⟨_, _, h1, -, -, -, -⟩ := inversethm hτ hσ hτ hτ0 hwd
    have hinf : (0 : EReal) ≤ ⨅ u : {u : ℝ≥0 // 0 < u}, ((τ u.1 : EReal) - (τ u.1 : EReal)) :=
      le_iInf fun u ↦ by simp
    have h2 := (h1 t ht).trans' (by simpa only [add_zero] using add_le_add le_rfl hinf)
    simpa only [EReal.coe_nnreal_eq_coe_real, EReal.coe_le_coe_iff, NNReal.coe_le_coe] using h2

/-- Corollary `inversethmcor`: full asymptotic sandwich `σ ⋆̂ τ, ω ≼ ω ⋆̌ (σ ⋆̂ τ) ≼ σ`
under `C_{ω,τ} > -∞`, together with pointwise inequality `(inversethmcorequ1)` for `ω = τ`. -/
theorem inversethmcor {ω σ τ : ℝ≥0 → ℝ≥0} (hω : IsWeightFun ω) (hσ : IsWeightFun σ)
    (hτ : IsWeightFun τ) (hτ0 : τ 0 = 0) (hwd : IsUpperConjWellDef σ τ)
    (hC : ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ≥0, (τ u : ℝ) ≤ (ω u : ℝ) + C) :
    WeightPreceq (upperConj σ τ) (lowerConj ω (upperConj σ τ)) ∧
    WeightPreceq ω (lowerConj ω (upperConj σ τ)) ∧
    WeightPreceq (lowerConj ω (upperConj σ τ)) σ ∧
    (∀ t : ℝ≥0, σ t ≤ lowerConj τ (upperConj σ τ) t ∧
      lowerConj τ (upperConj σ τ) t ≤ min (τ t + upperConj σ τ 1) (upperConj σ τ t + τ 1)) := by
  obtain ⟨hw_lc, h0, h1, -, -, hpre1, hpre2⟩ := inversethm hω hσ hτ hτ0 hwd
  obtain ⟨C, hCpos, hCb⟩ := hC
  have hpre3 : WeightPreceq (lowerConj ω (upperConj σ τ)) σ := by
    refine (weightPreceq_iff_exists hw_lc hσ).2 ⟨1, le_rfl, max C 1, le_max_right _ _, fun t ↦ ?_⟩
    rcases eq_or_ne t 0 with rfl | ht0
    · rw [h0, NNReal.coe_add, one_mul]
      linarith [NNReal.coe_nonneg (ω 0), hCpos, le_max_left C 1]
    · have ht : 0 < t := pos_iff_ne_zero.2 ht0
      have hge_I : ((-C : ℝ) : EReal) ≤
          ⨅ u : {u : ℝ≥0 // 0 < u}, ((ω u.1 : EReal) - (τ u.1 : EReal)) := le_iInf fun u ↦ by
        have hu : -C ≤ (ω u.1 : ℝ) - (τ u.1 : ℝ) := by linarith [hCb u.1]
        simpa only [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub, EReal.coe_le_coe_iff] using hu
      have h2 := (add_le_add le_rfl hge_I).trans (h1 t ht)
      rw [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_add, EReal.coe_nnreal_eq_coe_real,
        EReal.coe_le_coe_iff] at h2
      linarith [le_max_left C 1]
  have hle_self : ∀ t : ℝ≥0, lowerConj τ (upperConj σ τ) t ≤
      min (τ t + upperConj σ τ 1) (upperConj σ τ t + τ 1) :=
    (inversethm hτ hσ hτ hτ0 hwd).2.2.2.1
  exact ⟨hpre1, hpre2, hpre3, fun t ↦ ⟨le_lowerConj_upperConj_self hσ hτ hτ0 hwd t, hle_self t⟩⟩

/-! ### Reverse Composition Bounds and Discontinuity at `0` (`inversethm1`, `inversethm1cor`) -/

/-- Proposition `inversethm1` `(i)`: when `τ(0) = 0` (`τ : ℝ≥0 → ℝ≥0`),
`0 ≤ (ω ⋆̌ σ) ⋆̂ τ (t)` and `(ω ⋆̌ σ)(t) - τ(1) ≤ (ω ⋆̌ σ) ⋆̂ τ (t)` for all `t ≥ 0`. -/
lemma inversethm1_i {ω σ τ : ℝ≥0 → ℝ≥0} (hτ0 : τ 0 = 0) (t : ℝ≥0) :
    (0 : EReal) ≤ upperConjEReal (fun s ↦ lowerConj ω σ s) (fun s ↦ τ s) t ∧
      ((lowerConj ω σ t : ℝ≥0) : EReal) - ((τ 1 : ℝ≥0) : EReal) ≤
        upperConjEReal (fun s ↦ lowerConj ω σ s) (fun s ↦ τ s) t := by
  refine ⟨upperConjEReal_nonneg_of_zero hτ0 t, ?_⟩
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [upperConjEReal_zero_of_zero hτ0, lowerConj_zero]
    simp only [NNReal.coe_add, EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith [NNReal.coe_nonneg (τ 1)]
  · have ht : 0 < t := pos_iff_ne_zero.2 ht0
    have h := le_upperConjEReal (fun s ↦ (lowerConj ω σ s : ℝ≥0∞)) (fun s ↦ (τ s : ℝ≥0∞)) ht t
    simpa [div_self ht0, erealDiff_coe, EReal.coe_sub, EReal.coe_nnreal_eq_coe_real] using h

/-- Proposition `inversethm1` `(ii)`: for monotone `ω, σ` and arbitrary `τ`,
`(ω ⋆̌ σ) ⋆̂ τ (t) ≤ min (ω(t) + sup_{u ≥ 0} (σ(u/t) - τ(u/t)))
(σ(t) + sup_{u ≥ 0} (ω(u/t) - τ(u/t)))` for all `t > 0`. -/
lemma inversethm1_ii {ω σ : ℝ≥0 → ℝ≥0} (hω : Monotone ω) (hσ : Monotone σ) (τ : ℝ≥0 → ℝ≥0)
    {t : ℝ≥0} (ht : 0 < t) :
    upperConjEReal (fun s ↦ lowerConj ω σ s) (fun s ↦ τ s) t ≤
      min ((ω t : EReal) + ⨆ u : ℝ≥0, erealDiff (σ (u / t)) (τ (u / t)))
        ((σ t : EReal) + ⨆ u : ℝ≥0, erealDiff (ω (u / t)) (τ (u / t))) := by
  have hbranch : ∀ {α β : ℝ≥0 → ℝ≥0}, Monotone α → Monotone β →
      (∀ u : ℝ≥0, lowerConj ω σ u ≤ α t + β (u / t)) →
      upperConjEReal (fun s ↦ lowerConj ω σ s) (fun s ↦ τ s) t ≤
        (α t : EReal) + ⨆ u : ℝ≥0, erealDiff (β (u / t)) (τ (u / t)) := by
    intro α β _ _ hbound
    rw [upperConjEReal_pos _ _ ht]
    refine iSup_le fun u ↦ ?_
    have hdiff : erealDiff (lowerConj ω σ u : ℝ≥0∞) (τ (u / t) : ℝ≥0∞) ≤
        (α t : EReal) + erealDiff (β (u / t) : ℝ≥0∞) (τ (u / t) : ℝ≥0∞) := by
      rw [erealDiff_coe, erealDiff_coe, EReal.coe_nnreal_eq_coe_real, ← EReal.coe_add]
      rw [EReal.coe_le_coe_iff]
      have hR : (lowerConj ω σ u : ℝ) ≤ (α t : ℝ) + (β (u / t) : ℝ) := by exact_mod_cast hbound u
      linarith
    exact hdiff.trans (add_le_add le_rfl
      (le_iSup (fun v : ℝ≥0 ↦ erealDiff (β (v / t) : ℝ≥0∞) (τ (v / t) : ℝ≥0∞)) u))
  refine le_min (hbranch hω hσ fun u ↦ ?_) (hbranch hσ hω fun u ↦ ?_)
  · simpa only [mul_div_cancel₀ u ht.ne'] using lowerConj_mul_le_left hω hσ t (u / t)
  · simpa only [mul_div_cancel₀ u ht.ne', add_comm (ω (u / t))] using
      lowerConj_mul_le_right hω hσ t (u / t)

/-- Auxiliary identity: for `t > 0`, the shifted supremum `⨆ u ≥ 0, (σ(u/t) - τ(u/t))` equals
`⨆ v ≥ 0, (σ(v) - τ(v))`. -/
lemma iSup_erealDiff_div_eq {σ τ : ℝ≥0 → ℝ≥0} {t : ℝ≥0} (ht : 0 < t) :
    (⨆ u : ℝ≥0, erealDiff (σ (u / t) : ℝ≥0∞) (τ (u / t) : ℝ≥0∞)) =
      ⨆ v : ℝ≥0, erealDiff (σ v : ℝ≥0∞) (τ v : ℝ≥0∞) := by
  refine le_antisymm (iSup_le fun u ↦ le_iSup (fun v : ℝ≥0 ↦ erealDiff (σ v) (τ v)) (u / t))
    (iSup_le fun v ↦ ?_)
  have hv := le_iSup (fun u : ℝ≥0 ↦ erealDiff (σ (u / t)) (τ (u / t))) (v * t)
  rwa [mul_div_cancel_right₀ v ht.ne'] at hv

/-- Proposition `inversethm1` `(iii)`: for weight functions `σ, τ`, both `(σ ⋆̌ τ) ⋆̂ τ` and
`(σ ⋆̌ τ) ⋆̂ σ` are weight functions satisfying the two-sided estimates
`(σ ⋆̌ τ)(t) - τ(1) ≤ ((σ ⋆̌ τ) ⋆̂ τ)(t) ≤ σ(t)` and
`(σ ⋆̌ τ)(t) - σ(1) ≤ ((σ ⋆̌ τ) ⋆̂ σ)(t) ≤ τ(t)` for all `t ≥ 0`. -/
lemma inversethm1_iii {σ τ : ℝ≥0 → ℝ≥0} (hσ : IsWeightFun σ) (hτ : IsWeightFun τ) :
    IsUpperConjWellDef (lowerConj σ τ) τ ∧
    IsUpperConjWellDef (lowerConj σ τ) σ ∧
    IsWeightFun (upperConj (lowerConj σ τ) τ) ∧
    IsWeightFun (upperConj (lowerConj σ τ) σ) ∧
    upperConj (lowerConj σ τ) τ 0 = σ 0 ∧
    upperConj (lowerConj σ τ) σ 0 = τ 0 ∧
    (∀ t : ℝ≥0, (lowerConj σ τ t : ℝ) - (τ 1 : ℝ) ≤ (upperConj (lowerConj σ τ) τ t : ℝ) ∧
      upperConj (lowerConj σ τ) τ t ≤ σ t) ∧
    (∀ t : ℝ≥0, (lowerConj σ τ t : ℝ) - (σ 1 : ℝ) ≤ (upperConj (lowerConj σ τ) σ t : ℝ) ∧
      upperConj (lowerConj σ τ) σ t ≤ τ t) := by
  have hsingle : ∀ {α β : ℝ≥0 → ℝ≥0}, IsWeightFun α → IsWeightFun β →
      IsUpperConjWellDef (lowerConj α β) β ∧
      IsWeightFun (upperConj (lowerConj α β) β) ∧
      upperConj (lowerConj α β) β 0 = α 0 ∧
      (∀ t : ℝ≥0, (lowerConj α β t : ℝ) - (β 1 : ℝ) ≤ (upperConj (lowerConj α β) β t : ℝ) ∧
        upperConj (lowerConj α β) β t ≤ α t) := by
    intro α β hα hβ
    have hwd : IsUpperConjWellDef (lowerConj α β) β :=
      (isUpperConjWellDef_iff_exists _ _).2 fun t ht ↦ ⟨(α t : ℝ) + 1, by positivity, fun s ↦ by
        have h1 : lowerConj α β s ≤ α t + β (s / t) := by
          simpa only [mul_div_cancel₀ s ht.ne'] using
            lowerConj_mul_le_left hα.monotone hβ.monotone t (s / t)
        have h1R : (lowerConj α β s : ℝ) ≤ (α t : ℝ) + (β (s / t) : ℝ) := by exact_mod_cast h1
        linarith⟩
    have h0_ereal : upperConjEReal (fun s ↦ lowerConj α β s) (fun s ↦ β s) 0 =
        ((α 0 : ℝ) : EReal) := by
      rw [upperConjEReal_zero, erealDiff_coe, lowerConj_zero, NNReal.coe_add]
      ring_nf
    have h0 : upperConj (lowerConj α β) β 0 = α 0 := by
      rw [upperConj_def, h0_ereal, EReal.toReal_coe, Real.toNNReal_coe]
    have hnonneg : ∀ t : ℝ≥0, 0 ≤ upperConjEReal (fun s ↦ lowerConj α β s) (fun s ↦ β s) t := by
      intro t
      calc (0 : EReal) ≤ ((α 0 : ℝ) : EReal) := EReal.coe_nonneg.2 (NNReal.coe_nonneg _)
        _ = upperConjEReal (fun s ↦ lowerConj α β s) (fun s ↦ β s) 0 := h0_ereal.symm
        _ ≤ upperConjEReal (fun s ↦ lowerConj α β s) (fun s ↦ β s) t :=
            monotone_upperConjEReal (ENNReal.coe_strictMono.monotone.comp hβ.monotone) bot_le
    have hbounds : ∀ t : ℝ≥0, (lowerConj α β t : ℝ) - (β 1 : ℝ) ≤
        (upperConj (lowerConj α β) β t : ℝ) ∧ upperConj (lowerConj α β) β t ≤ α t := by
      intro t
      rcases eq_or_ne t 0 with rfl | ht0
      · rw [h0, lowerConj_zero, NNReal.coe_add]
        exact ⟨by linarith [NNReal.coe_le_coe.2 (hβ.monotone zero_le_one)], le_rfl⟩
      · have ht : 0 < t := pos_iff_ne_zero.2 ht0
        have hfin := (isUpperConjWellDef_iff _ _).1 hwd t ht
        refine ⟨?_, ?_⟩
        · have hsub := sub_le_upperConj_real ht hfin t
          rwa [div_self ht0] at hsub
        · have hdiag : (⨆ u : ℝ≥0, erealDiff (β (u / t) : ℝ≥0∞) (β (u / t) : ℝ≥0∞)) = 0 := by
            refine le_antisymm (iSup_le fun u ↦ ?_) ?_
            · simp [erealDiff_coe]
            · simp [erealDiff_coe]
          have hup := (inversethm1_ii hα.monotone hβ.monotone β ht).trans (min_le_left _ _)
          rw [hdiag, add_zero, ← coe_upperConj (hnonneg t) hfin, EReal.coe_nnreal_eq_coe_real,
            EReal.coe_nnreal_eq_coe_real, EReal.coe_le_coe_iff, NNReal.coe_le_coe] at hup
          exact hup
    have hw_conj : IsWeightFun (upperConj (lowerConj α β) β) := by
      refine ⟨monotone_upperConj hβ.monotone hwd, tendsto_atTop.2 fun b ↦ ?_⟩
      have hlc := hα.lowerConj hβ
      filter_upwards [hlc.tendsto_coe_real_atTop.eventually_ge_atTop ((b : ℝ) + (β 1 : ℝ))]
        with t ht
      rw [← NNReal.coe_le_coe]
      linarith [(hbounds t).1]
    exact ⟨hwd, hw_conj, h0, hbounds⟩
  obtain ⟨hwd1, hw1, h01, hbd1⟩ := hsingle hσ hτ
  obtain ⟨hwd2, hw2, h02, hbd2⟩ := hsingle hτ hσ
  have hcomm : lowerConj τ σ = lowerConj σ τ := lowerConj_comm τ σ
  rw [hcomm] at hwd2 hw2 h02 hbd2
  exact ⟨hwd1, hwd2, hw1, hw2, h01, h02, hbd1, hbd2⟩

/-- Proposition `inversethm1`: combined statement for weight functions `ω, σ, τ` covering `(i)`,
`(ii)`, and `(iii)`. -/
theorem inversethm1 {ω σ τ : ℝ≥0 → ℝ≥0} (hω : IsWeightFun ω) (hσ : IsWeightFun σ)
    (hτ : IsWeightFun τ) :
    (τ 0 = 0 → ∀ t : ℝ≥0,
      (0 : EReal) ≤ upperConjEReal (fun s ↦ lowerConj ω σ s) (fun s ↦ τ s) t ∧
      ((lowerConj ω σ t : ℝ≥0) : EReal) - ((τ 1 : ℝ≥0) : EReal) ≤
        upperConjEReal (fun s ↦ lowerConj ω σ s) (fun s ↦ τ s) t) ∧
    (∀ t : ℝ≥0, 0 < t →
      upperConjEReal (fun s ↦ lowerConj ω σ s) (fun s ↦ τ s) t ≤
        min ((ω t : EReal) + ⨆ u : ℝ≥0, erealDiff (σ (u / t)) (τ (u / t)))
          ((σ t : EReal) + ⨆ u : ℝ≥0, erealDiff (ω (u / t)) (τ (u / t)))) ∧
    IsWeightFun (upperConj (lowerConj σ τ) τ) ∧
    IsWeightFun (upperConj (lowerConj σ τ) σ) ∧
    IsWeightFun (upperConj (lowerConj ω σ) ω) ∧
    (∀ t : ℝ≥0, (lowerConj σ τ t : ℝ) - (τ 1 : ℝ) ≤ (upperConj (lowerConj σ τ) τ t : ℝ) ∧
      upperConj (lowerConj σ τ) τ t ≤ σ t) ∧
    (∀ t : ℝ≥0, (lowerConj σ τ t : ℝ) - (σ 1 : ℝ) ≤ (upperConj (lowerConj σ τ) σ t : ℝ) ∧
      upperConj (lowerConj σ τ) σ t ≤ τ t) := by
  obtain ⟨-, -, hw1, hw2, -, -, hbd1, hbd2⟩ := inversethm1_iii hσ hτ
  obtain ⟨-, -, -, hw3, -, -, -, -⟩ := inversethm1_iii hω hσ
  exact ⟨fun hτ0 t ↦ inversethm1_i hτ0 t,
    fun _ ht ↦ inversethm1_ii hω.monotone hσ.monotone τ ht,
    hw1, hw2, hw3, hbd1, hbd2⟩

/-- Constructive form of Corollary `inversethm1cor`: for weight functions `σ, τ` with a jump at
`0` for `σ` (`σ 0 < inf_{s > 0} σ(s)`) and `τ 1 = 0`, `ω := σ ⋆̌ τ` and `ω₁ := τ` satisfy
`ω₁ 0 = 0`, `ω ⋆̂ ω₁` is a weight function, yet `lim_{t → 0⁺} (ω ⋆̂ ω₁)(t) ≠ ω(0) - ω₁(0)`. -/
lemma inversethm1cor_of_jump {σ τ : ℝ≥0 → ℝ≥0} (hσ : IsWeightFun σ) (hτ : IsWeightFun τ)
    (hjump : σ 0 < ⨅ s : {s : ℝ≥0 // 0 < s}, σ s) (hτ1 : τ 1 = 0) :
    let ω := lowerConj σ τ
    let ω₁ := τ
    IsWeightFun ω ∧ IsWeightFun ω₁ ∧ ω₁ 0 = 0 ∧
      IsUpperConjWellDef ω ω₁ ∧ IsWeightFun (upperConj ω ω₁) ∧
      ∃ L : ℝ≥0, Tendsto (upperConj ω ω₁) (𝓝[Set.Ioi 0] 0) (𝓝 L) ∧
        (L : ℝ) ≠ (ω 0 : ℝ) - (ω₁ 0 : ℝ) ∧
        (ω 0 : ℝ) - (ω₁ 0 : ℝ) = (upperConj ω ω₁ 0 : ℝ) := by
  intro ω ω₁
  have hτ0 : τ 0 = 0 := le_antisymm ((hτ.monotone zero_le_one).trans_eq hτ1) bot_le
  obtain ⟨hwd, -, hw_up, -, h0, -, hbd, -⟩ := inversethm1_iii hσ hτ
  set σ₀ : ℝ≥0 := ⨅ s : {s : ℝ≥0 // 0 < s}, σ s
  set L : ℝ≥0 := ⨅ t : {t : ℝ≥0 // 0 < t}, upperConj ω ω₁ t
  have hlim : Tendsto (upperConj ω ω₁) (𝓝[Set.Ioi 0] 0) (𝓝 L) :=
    tendsto_nhdsWithin_Ioi_zero_of_monotone (upperConj ω ω₁) hw_up.monotone
  have hσ₀_le : ∀ t : ℝ≥0, 0 < t → σ₀ ≤ upperConj ω ω₁ t := fun t ht ↦ by
    have hlc_ge : σ₀ ≤ ω t := by
      dsimp only [ω]
      rw [lowerConj_pos σ τ ht]
      exact le_ciInf fun s ↦ (ciInf_le (OrderBot.bddBelow _) s).trans le_self_add
    have h1 := (hbd t).1
    rw [show τ 1 = 0 from hτ1, NNReal.coe_zero, sub_zero, NNReal.coe_le_coe] at h1
    exact hlc_ge.trans h1
  have hσ₀_le_L : σ₀ ≤ L := le_ciInf fun t ↦ hσ₀_le t.1 t.2
  have hval0 : (ω 0 : ℝ) - (ω₁ 0 : ℝ) = (σ 0 : ℝ) := by
    simp [ω, ω₁, lowerConj_zero, hτ0]
  refine ⟨hσ.lowerConj hτ, hτ, hτ0, hwd, hw_up, L, hlim, ?_, ?_⟩
  · have hlt : (σ 0 : ℝ) < (L : ℝ) := NNReal.coe_lt_coe.2 (hjump.trans_le hσ₀_le_L)
    rw [hval0]; exact hlt.ne'
  · rw [h0, hval0]

/-- Corollary `inversethm1cor`: there exist weight functions `ω, ω₁` with `ω₁(0) = 0` such that
`ω ⋆̂ ω₁` is a weight function, yet `lim_{t → 0⁺} (ω ⋆̂ ω₁)(t) ≠ ω(0) - ω₁(0) = (ω ⋆̂ ω₁)(0)`. -/
theorem inversethm1cor :
    ∃ ω ω₁ : ℝ≥0 → ℝ≥0, IsWeightFun ω ∧ IsWeightFun ω₁ ∧ ω₁ 0 = 0 ∧
      IsUpperConjWellDef ω ω₁ ∧ IsWeightFun (upperConj ω ω₁) ∧
      ∃ L : ℝ≥0, Tendsto (upperConj ω ω₁) (𝓝[Set.Ioi 0] 0) (𝓝 L) ∧
        (L : ℝ) ≠ (ω 0 : ℝ) - (ω₁ 0 : ℝ) ∧
        (ω 0 : ℝ) - (ω₁ 0 : ℝ) = (upperConj ω ω₁ 0 : ℝ) := by
  let σ : ℝ≥0 → ℝ≥0 := fun t ↦ if t = 0 then 0 else t + 1
  let τ : ℝ≥0 → ℝ≥0 := fun t ↦ t - 1
  have hσ : IsWeightFun σ := by
    refine ⟨fun a b hab ↦ ?_, ?_⟩
    · dsimp only [σ]
      split_ifs with ha hb hb
      · exact le_rfl
      · exact bot_le
      · exact False.elim (ha (le_antisymm (hab.trans hb.le) bot_le))
      · gcongr
    · refine tendsto_atTop_mono' atTop (eventually_ge_atTop (1 : ℝ≥0) |>.mono fun t ht ↦ ?_)
        tendsto_id
      simp only [σ, (zero_lt_one.trans_le ht).ne', ↓reduceIte]
      exact le_self_add
  have hτ : IsWeightFun τ := by
    refine ⟨fun a b hab ↦ tsub_le_tsub_right hab 1, tendsto_atTop.2 fun M ↦ ?_⟩
    refine eventually_atTop.2 ⟨M + 1, fun t ht ↦ ?_⟩
    dsimp only [τ]
    exact le_tsub_of_add_le_right ht
  have hjump : σ 0 < ⨅ s : {s : ℝ≥0 // 0 < s}, σ s := by
    have h0 : σ 0 = 0 := by simp [σ]
    have h1 : (1 : ℝ≥0) ≤ ⨅ s : {s : ℝ≥0 // 0 < s}, σ s := le_ciInf fun s ↦ by
      simp only [σ, s.2.ne', ↓reduceIte]
      exact le_add_self
    rw [h0]; exact zero_lt_one.trans_le h1
  have hτ1 : τ 1 = 0 := by simp [τ]
  exact ⟨lowerConj σ τ, τ, inversethm1cor_of_jump hσ hτ hjump hτ1⟩

end InverseOperations

end Papers.arxiv_2505_07497

end
