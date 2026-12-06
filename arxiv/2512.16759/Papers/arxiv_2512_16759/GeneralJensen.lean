module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dante de Roos, Ben Chugg, Peter Grünwald,
   Aaditya Ramdas, "Rao-Blackwellized e-variables", arXiv:2512.16759,
   https://arxiv.org/abs/2512.16759. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_16759.CondExpCalculus
public import Papers.arxiv_2512_16759.ConcaveUtility

import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-!
# General Conditional Jensen's Inequality

This module proves the general conditional Jensen's inequality (`lem:general-jensen-ineq`) of
`arXiv:2512.16759` for nonnegative random variables `X : Ω → ℝ≥0∞` and concave utility functions
`f : (0, ∞) → ℝ`, together with its unconditional consequence and the log-utility bound
`erealExpectation_extendLogUtility_le_zero`.

## Main declarations

- `Papers.arxiv_2512_16759.condExp_extendConcaveUtility_le`
- `Papers.arxiv_2512_16759.erealExpectation_extendConcaveUtility_le`
- `erealExpectation_extendConcaveUtility_le_extendConcaveUtility_lintegral`
- `Papers.arxiv_2512_16759.erealExpectation_extendLogUtility_le_zero`

## Source correspondence

From `main.tex` (`arXiv:2512.16759v2`),
Appendix C (`main.tex:444-531`, `lem:general-jensen-ineq`).

## Formalization Notes

None.
-/

public section

open Filter Function Set Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2512_16759

/-! ### General Conditional and Unconditional Jensen's Inequality -/

section GeneralJensen

private lemma condExp_extendConcaveUtility_trunc_le {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {P : Measure[mΩ] Ω} [IsFiniteMeasure P] {X : Ω → ℝ≥0∞}
    (hX : Measurable[mΩ] X) {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ioi 0) f)
    {ε δ : ℝ} (hε : 0 < ε) (hεδ : ε < δ) :
    erealCondExp m P (fun ω ↦ extendConcaveUtility f
        (min (X ω + ENNReal.ofReal ε) (ENNReal.ofReal δ))) ≤ᵐ[P]
      fun ω ↦ extendConcaveUtility f
        (nonnegCondExp m P (fun ω' ↦ min (X ω' + ENNReal.ofReal ε) (ENNReal.ofReal δ)) ω) := by
  let X_t : Ω → ℝ≥0∞ := fun ω ↦ min (X ω + ENNReal.ofReal ε) (ENNReal.ofReal δ)
  have hX_tm : Measurable[mΩ] X_t := (hX.add measurable_const).min measurable_const
  have h_bounds : ∀ ω, ε ≤ (X_t ω).toReal ∧ (X_t ω).toReal ≤ δ := fun ω ↦ by
    have htop : X_t ω ≠ ⊤ := (min_le_right _ _ |>.trans_lt ENNReal.ofReal_lt_top).ne
    refine ⟨?_, ENNReal.toReal_le_of_le_ofReal (hε.trans hεδ).le (min_le_right _ _)⟩
    calc ε = (ENNReal.ofReal ε).toReal := (ENNReal.toReal_ofReal hε.le).symm
      _ ≤ (X_t ω).toReal :=
          ENNReal.toReal_mono htop (le_min le_add_self (ENNReal.ofReal_le_ofReal hεδ.le))
  let Y : Ω → ℝ := fun ω ↦ (X_t ω).toReal
  let f_c : ℝ → ℝ := fun t ↦ f (max ε (min t δ))
  have hf_c_cont : Continuous f_c :=
    (hf.continuousOn isOpen_Ioi).comp_continuous
      (continuous_const.max (continuous_id.min continuous_const))
      fun t ↦ mem_Ioi.mpr (lt_of_lt_of_le hε (le_max_left _ _))
  have hfY_eq : (fun ω ↦ f (Y ω)) = fun ω ↦ f_c (Y ω) := by
    ext ω; dsimp only [f_c]; rw [min_eq_left (h_bounds ω).2, max_eq_right (h_bounds ω).1]
  have hY_meas : Measurable[mΩ] Y := hX_tm.ennreal_toReal
  have hY_int : Integrable Y P := (integrable_const δ).mono' hY_meas.aestronglyMeasurable
    (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact (h_bounds ω).2)
  have hsub_Ioi : Icc ε δ ⊆ Ioi 0 := fun _ hx ↦ mem_Ioi.mpr (hε.trans_le hx.1)
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.bddAbove_image ((hf.continuousOn isOpen_Ioi).mono hsub_Ioi)
  obtain ⟨m₁, hm₁⟩ := isCompact_Icc.bddBelow_image ((hf.continuousOn isOpen_Ioi).mono hsub_Ioi)
  have hfYc_int : Integrable (fun ω ↦ f_c (Y ω)) P := (integrable_const (max |m₁| |M₁|)).mono'
    (hf_c_cont.measurable.comp hY_meas).aestronglyMeasurable
    (.of_forall fun ω ↦ by
      rw [← congrFun hfY_eq ω, Real.norm_eq_abs, abs_le]
      have h1 : m₁ ≤ f (Y ω) := hm₁ ⟨Y ω, h_bounds ω, rfl⟩
      have h2 : f (Y ω) ≤ M₁ := hM₁ ⟨Y ω, h_bounds ω, rfl⟩
      exact ⟨by linarith [neg_abs_le m₁, le_max_left |m₁| |M₁|],
        by linarith [le_abs_self M₁, le_max_right |m₁| |M₁|]⟩)
  have hfY_int : Integrable (f ∘ Y) P := hfYc_int.congr (EventuallyEq.of_eq hfY_eq.symm)
  have hjensen : P[f ∘ Y | m] ≤ᵐ[P] f ∘ P[Y | m] :=
    (hf.subset hsub_Ioi (convex_Icc ε δ)).condExp_map_le hm
      ((hf.continuousOn isOpen_Ioi).mono hsub_Ioi).upperSemicontinuousOn
      (.of_forall h_bounds) isClosed_Icc hY_int hfY_int
  have hce_lo : (fun _ ↦ ε) ≤ᵐ[P] P[Y | m] :=
    (EventuallyEq.of_eq (condExp_const (μ := P) hm ε).symm).le.trans
      (condExp_mono (integrable_const ε) hY_int (.of_forall fun ω ↦ (h_bounds ω).1))
  have hX_t_eq : X_t = fun ω ↦ ENNReal.ofReal (Y ω) := by
    ext ω
    exact (ENNReal.ofReal_toReal (min_le_right _ _ |>.trans_lt ENNReal.ofReal_lt_top).ne).symm
  have hce_nn := nonnegCondExp_ofReal_eq hm hY_meas hY_int
    (.of_forall fun ω ↦ hε.le.trans (h_bounds ω).1)
  have hce_eq : erealCondExp m P (fun ω ↦ (f_c (Y ω) : EReal)) =ᵐ[P]
      fun ω ↦ ((P[fun ω' ↦ f_c (Y ω') | m]) ω : EReal) :=
    erealCondExp_eq_condExp hm (hf_c_cont.measurable.comp hY_meas) hfYc_int
  have hL_eq : (fun ω ↦ extendConcaveUtility f (X_t ω)) = fun ω ↦ (f_c (Y ω) : EReal) := by
    ext ω
    rw [hX_t_eq, extendConcaveUtility_ofReal (hε.trans_le (h_bounds ω).1), congrFun hfY_eq ω]
  have hf_cond_eq : P[fun ω ↦ f_c (Y ω) | m] =ᵐ[P] P[f ∘ Y | m] :=
    condExp_congr_ae (EventuallyEq.of_eq hfY_eq.symm)
  filter_upwards [hjensen, hce_lo, hce_nn, hce_eq, hf_cond_eq] with ω hj hlo hnn hce hfc
  change erealCondExp m P (fun ω' ↦ extendConcaveUtility f (X_t ω')) ω ≤
    extendConcaveUtility f (nonnegCondExp m P X_t ω)
  rw [hL_eq, hce, hfc, hX_t_eq, hnn, extendConcaveUtility_ofReal (hε.trans_le hlo)]
  exact EReal.coe_le_coe_iff.mpr hj

private lemma tendsto_ofReal_add_nat_top (c : ℝ) :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal (c + n)) atTop (𝓝 ⊤) := by
  rw [ENNReal.tendsto_nhds_top_iff_nat]; intro k
  obtain ⟨m, hm⟩ := exists_nat_ge (k + 1 - c)
  filter_upwards [Ici_mem_atTop m] with n hn
  have hlt : (k : ℝ) < c + n := by linarith [show (m : ℝ) ≤ n from Nat.cast_le.mpr hn]
  have hc : 0 < c + n := by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
  exact (ENNReal.ofReal_natCast k) ▸ (ENNReal.ofReal_lt_ofReal_iff hc).mpr hlt

private lemma condExp_extendConcaveUtility_le_of_antitone_tail {Ω : Type*}
    {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ) {P : Measure[mΩ] Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ≥0∞} (hX : Measurable[mΩ] X) {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ioi 0) f)
    {M b₀ : ℝ} (hb₀ : 0 < b₀) (hM : ∀ x : ℝ≥0∞, extendConcaveUtility f x ≤ (M : EReal))
    (hanti : AntitoneOn f (Ici b₀))
    (htrunc : ∀ δ : ℝ, b₀ ≤ δ →
      erealCondExp m P (fun ω ↦ extendConcaveUtility f (min (X ω) (ENNReal.ofReal δ))) ≤ᵐ[P]
        fun ω ↦ extendConcaveUtility f
          (nonnegCondExp m P (fun ω' ↦ min (X ω') (ENNReal.ofReal δ)) ω)) :
    erealCondExp m P (fun ω ↦ extendConcaveUtility f (X ω)) ≤ᵐ[P]
      fun ω ↦ extendConcaveUtility f (nonnegCondExp m P X ω) := by
  let δ : ℕ → ℝ := fun n ↦ b₀ + n
  let Xn : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ min (X ω) (ENNReal.ofReal (δ n))
  have hXn_m : ∀ n, Measurable[mΩ] (Xn n) := fun n ↦ hX.min measurable_const
  have hXn_mono : ∀ᵐ ω ∂P, Monotone fun n ↦ Xn n ω := .of_forall fun ω a b hab ↦
    min_le_min_left (X ω) (ENNReal.ofReal_le_ofReal
      (by linarith [show (a : ℝ) ≤ b from Nat.cast_le.mpr hab]))
  have hXn_tend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Xn n ω) atTop (𝓝 (X ω)) := .of_forall fun ω ↦ by
    simpa only [min_top_right] using
      (tendsto_const_nhds (x := X ω)).min (tendsto_ofReal_add_nat_top b₀)
  have hfXn_anti : ∀ᵐ ω ∂P, Antitone fun n ↦ extendConcaveUtility f (Xn n ω) :=
    .of_forall fun ω a b hab ↦ by
      dsimp only
      have hab' : δ a ≤ δ b := by linarith [show (a : ℝ) ≤ b from Nat.cast_le.mpr hab]
      rcases le_or_gt (X ω) (ENNReal.ofReal (δ a)) with hle | hlt
      · rw [show Xn a ω = X ω from min_eq_left hle,
          show Xn b ω = X ω from min_eq_left (hle.trans (ENNReal.ofReal_le_ofReal hab'))]
      · have ha_ge : b₀ ≤ δ a := by simp only [δ]; linarith
        have ha_pos : 0 < δ a := hb₀.trans_le ha_ge
        have htop_b : Xn b ω ≠ ⊤ := (min_le_right _ _ |>.trans_lt ENNReal.ofReal_lt_top).ne
        have ha_le : δ a ≤ (Xn b ω).toReal := calc
          δ a = (ENNReal.ofReal (δ a)).toReal := (ENNReal.toReal_ofReal ha_pos.le).symm
          _ ≤ (Xn b ω).toReal := ENNReal.toReal_mono htop_b
              (le_min hlt.le (ENNReal.ofReal_le_ofReal hab'))
        rw [show Xn a ω = ENNReal.ofReal (δ a) from min_eq_right hlt.le,
          extendConcaveUtility_ofReal ha_pos]
        conv_lhs => rw [← ENNReal.ofReal_toReal htop_b,
          extendConcaveUtility_ofReal (ha_pos.trans_le ha_le)]
        exact EReal.coe_le_coe_iff.mpr (hanti (mem_Ici.mpr ha_ge)
          (mem_Ici.mpr (ha_ge.trans ha_le)) ha_le)
  have h0_pos : ∫⁻ ω, erealPosPart (extendConcaveUtility f (Xn 0 ω)) ∂P ≠ ⊤ := by
    have hle : ∀ ω, erealPosPart (extendConcaveUtility f (Xn 0 ω)) ≤ ENNReal.ofReal M :=
      fun ω ↦ by
        rw [erealPosPart_def]; exact (EReal.toENNReal_le_toENNReal (hM _)).trans (by simp)
    refine ne_of_lt ((lintegral_mono hle).trans_lt ?_)
    rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P univ)
  have hcont := continuous_extendConcaveUtility hf
  have ht_lhs := ae_tendsto_erealCondExp_of_antitone hm
    (fun n ↦ hcont.measurable.comp (hXn_m n)) (hcont.measurable.comp hX) hfXn_anti h0_pos
    (hXn_tend.mono fun ω h ↦ hcont.continuousAt.tendsto.comp h)
  have ht_rhs := (ae_tendsto_nonnegCondExp_of_monotone hm hXn_m hX hXn_mono hXn_tend).mono
    fun ω h ↦ hcont.continuousAt.tendsto.comp h
  have hall := ae_all_iff.mpr fun (n : ℕ) ↦ htrunc (δ n) (by simp [δ])
  filter_upwards [ht_lhs, ht_rhs, hall] with ω hl hr ha
  exact le_of_tendsto_of_tendsto' hl hr ha

private lemma condExp_extendConcaveUtility_min_le {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {P : Measure[mΩ] Ω} [IsFiniteMeasure P] {X : Ω → ℝ≥0∞}
    (hX : Measurable[mΩ] X) {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ioi 0) f)
    {M δ : ℝ} (hM : ∀ x : ℝ≥0∞, extendConcaveUtility f x ≤ (M : EReal))
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lt : ∀ k, ε k < δ)
    (hε_tend : Tendsto ε atTop (𝓝 0))
    (ht_neg : ∀ᵐ ω ∂P, Tendsto (fun k ↦ nonnegCondExp m P (fun ω' ↦ erealNegPart
        (extendConcaveUtility f (min (X ω' + ENNReal.ofReal (ε k)) (ENNReal.ofReal δ)))) ω)
      atTop (𝓝 (nonnegCondExp m P (fun ω' ↦ erealNegPart
        (extendConcaveUtility f (min (X ω') (ENNReal.ofReal δ)))) ω))) :
    erealCondExp m P (fun ω ↦ extendConcaveUtility f (min (X ω) (ENNReal.ofReal δ))) ≤ᵐ[P]
      fun ω ↦ extendConcaveUtility f
        (nonnegCondExp m P (fun ω' ↦ min (X ω') (ENNReal.ofReal δ)) ω) := by
  have hcont := continuous_extendConcaveUtility hf
  let Xk : ℕ → Ω → ℝ≥0∞ := fun k ω ↦ min (X ω + ENNReal.ofReal (ε k)) (ENNReal.ofReal δ)
  let Xδ : Ω → ℝ≥0∞ := fun ω ↦ min (X ω) (ENNReal.ofReal δ)
  have hXk_m : ∀ k, Measurable[mΩ] (Xk k) := fun k ↦ (hX.add measurable_const).min measurable_const
  have hXδ_m : Measurable[mΩ] Xδ := hX.min measurable_const
  have hXk_tend : ∀ ω, Tendsto (fun k ↦ Xk k ω) atTop (𝓝 (Xδ ω)) := fun ω ↦ by
    have h1 : Tendsto (fun k ↦ X ω + ENNReal.ofReal (ε k)) atTop (𝓝 (X ω + 0)) :=
      tendsto_const_nhds.add (by
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp hε_tend)
    rw [add_zero] at h1; exact h1.min tendsto_const_nhds
  have hfin_δ : ∫⁻ _ : Ω, ENNReal.ofReal δ ∂P ≠ ⊤ := by
    rw [lintegral_const]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P univ)).ne
  have hfin_M : ∫⁻ _ : Ω, ENNReal.ofReal M ∂P ≠ ⊤ := by
    rw [lintegral_const]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P univ)).ne
  have ht_rhs := (ae_tendsto_nonnegCondExp_of_dominated hm hXk_m hXδ_m
    (fun k ↦ .of_forall fun ω ↦ min_le_right _ _) hfin_δ (.of_forall hXk_tend)).mono
    fun ω h ↦ hcont.continuousAt.tendsto.comp h
  have ht_pos := ae_tendsto_nonnegCondExp_of_dominated hm
    (fun k ↦ measurable_erealPosPart.comp (hcont.measurable.comp (hXk_m k)))
    (measurable_erealPosPart.comp (hcont.measurable.comp hXδ_m))
    (fun k ↦ .of_forall fun ω ↦ by
      dsimp only [Function.comp_def]
      rw [erealPosPart_def]
      exact (EReal.toENNReal_le_toENNReal (hM _)).trans_eq (EReal.real_coe_toENNReal M))
    hfin_M (.of_forall fun ω ↦ by
      simpa only [erealPosPart_def, Function.comp_def] using
        EReal.continuous_toENNReal.continuousAt.tendsto.comp
          (hcont.continuousAt.tendsto.comp (hXk_tend ω)))
  have hfin_pos : ∫⁻ ω, erealPosPart (extendConcaveUtility f (Xδ ω)) ∂P ≠ ⊤ := by
    have hle : ∀ ω, erealPosPart (extendConcaveUtility f (Xδ ω)) ≤ ENNReal.ofReal M :=
      fun ω ↦ by
        rw [erealPosPart_def]
        exact (EReal.toENNReal_le_toENNReal (hM _)).trans_eq (EReal.real_coe_toENNReal M)
    exact ((lintegral_mono hle).trans_lt hfin_M.lt_top).ne
  have ht_lhs := ae_tendsto_erealCondExp_of_parts hm (hcont.measurable.comp hXδ_m)
    ht_pos ht_neg (.inl hfin_pos)
  have hall := ae_all_iff.mpr fun (k : ℕ) ↦
    condExp_extendConcaveUtility_trunc_le (P := P) hm hX hf (hε_pos k) (hε_lt k)
  filter_upwards [ht_lhs, ht_rhs, hall] with ω hl hr ha
  exact le_of_tendsto_of_tendsto' hl hr ha

private lemma condExp_extendConcaveUtility_le_of_posPart_lt_top {Ω : Type*}
    {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ) {P : Measure[mΩ] Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ≥0∞} (hX : Measurable[mΩ] X) {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ioi 0) f)
    (hpos : ∫⁻ ω, erealPosPart (extendConcaveUtility f (X ω)) ∂P < ⊤) :
    erealCondExp m P (fun ω ↦ extendConcaveUtility f (X ω)) ≤ᵐ[P]
      fun ω ↦ extendConcaveUtility f (nonnegCondExp m P X ω) := by
  have hcont := continuous_extendConcaveUtility hf
  rcases monotoneOn_or_eventually_decreasing hf with
    ⟨_, hmono_Ioi, hmono_ext⟩ |
    ⟨_, _, ⟨M, hM⟩, ⟨a₀, ha₀, hmono_a₀⟩, ⟨b₀, hb₀, hanti_b₀⟩⟩ |
    ⟨_, ⟨L, _⟩, ⟨M, hM⟩, ⟨b₀, hb₀, hanti_b₀⟩, hbdd_loc⟩
  · have h_eps : ∀ k : ℕ, erealCondExp m P (fun ω ↦
        extendConcaveUtility f (X ω + ENNReal.ofReal ((1 : ℝ) / (k + 1)))) ≤ᵐ[P]
        fun ω ↦ extendConcaveUtility f
          (nonnegCondExp m P (fun ω' ↦ X ω' + ENNReal.ofReal ((1 : ℝ) / (k + 1))) ω) := by
      intro k; set ε : ℝ := 1 / (k + 1); have hε : 0 < ε := by positivity
      have hε1 : ε ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      let Xn : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ min (X ω + ENNReal.ofReal ε) (ENNReal.ofReal (2 + n))
      let Xε : Ω → ℝ≥0∞ := fun ω ↦ X ω + ENNReal.ofReal ε
      have hXn_m : ∀ n, Measurable[mΩ] (Xn n) := fun n ↦
        (hX.add measurable_const).min measurable_const
      have hXε_m : Measurable[mΩ] Xε := hX.add measurable_const
      have hXn_mono : ∀ᵐ ω ∂P, Monotone fun n ↦ Xn n ω := .of_forall fun ω a b hab ↦
        min_le_min_left _ (ENNReal.ofReal_le_ofReal
          (by linarith [show (a : ℝ) ≤ b from Nat.cast_le.mpr hab]))
      have hXn_tend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Xn n ω) atTop (𝓝 (Xε ω)) :=
        .of_forall fun ω ↦ by
          simpa only [min_top_right] using
            (tendsto_const_nhds (x := Xε ω)).min (tendsto_ofReal_add_nat_top 2)
      have h0_neg : ∫⁻ ω, erealNegPart (extendConcaveUtility f (Xn 0 ω)) ∂P ≠ ⊤ := by
        have hle : ∀ ω, erealNegPart (extendConcaveUtility f (Xn 0 ω)) ≤ ENNReal.ofReal (-f ε) :=
          fun ω ↦ by
            have hge : (f ε : EReal) ≤ extendConcaveUtility f (Xn 0 ω) := by
              rw [← extendConcaveUtility_ofReal hε]
              exact hmono_ext (le_min le_add_self (ENNReal.ofReal_le_ofReal (by linarith)))
            rw [erealNegPart_def]
            exact (EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr hge)).trans (by simp)
        refine ne_of_lt ((lintegral_mono hle).trans_lt ?_)
        rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P univ)
      have ht_lhs := ae_tendsto_erealCondExp_of_monotone hm
        (fun n ↦ hcont.measurable.comp (hXn_m n)) (hcont.measurable.comp hXε_m)
        (hXn_mono.mono fun ω h a b hab ↦ hmono_ext (h hab)) h0_neg
        (hXn_tend.mono fun ω h ↦ hcont.continuousAt.tendsto.comp h)
      have ht_rhs := (ae_tendsto_nonnegCondExp_of_monotone hm hXn_m hXε_m hXn_mono hXn_tend).mono
        fun ω h ↦ hcont.continuousAt.tendsto.comp h
      have hall := ae_all_iff.mpr fun (n : ℕ) ↦
        condExp_extendConcaveUtility_trunc_le (P := P) hm hX hf hε (δ := 2 + (n : ℝ))
          (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
      filter_upwards [ht_lhs, ht_rhs, hall] with ω hl hr ha
      exact le_of_tendsto_of_tendsto' hl hr ha
    let Xk : ℕ → Ω → ℝ≥0∞ := fun k ω ↦ X ω + ENNReal.ofReal ((1 : ℝ) / (k + 1))
    have hXk_m : ∀ k, Measurable[mΩ] (Xk k) := fun k ↦ hX.add measurable_const
    have hXk_anti : ∀ᵐ ω ∂P, Antitone fun k ↦ Xk k ω := .of_forall fun ω a b hab ↦ by
      dsimp only [Xk]; gcongr
    have ht_inv : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((1 : ℝ) / (k + 1))) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
    have hXk_tend : ∀ᵐ ω ∂P, Tendsto (fun k ↦ Xk k ω) atTop (𝓝 (X ω)) := .of_forall fun ω ↦ by
      simpa only [add_zero] using (tendsto_const_nhds (x := X ω)).add ht_inv
    obtain ⟨M₁, _, hM₁⟩ := exists_add_bound_of_concaveOn_monotoneOn hf hmono_Ioi zero_lt_one
    have h0_pos : ∫⁻ ω, erealPosPart (extendConcaveUtility f (Xk 0 ω)) ∂P ≠ ⊤ := by
      have hle : ∀ ω, erealPosPart (extendConcaveUtility f (Xk 0 ω)) ≤
          erealPosPart (extendConcaveUtility f (X ω)) + ENNReal.ofReal M₁ := fun ω ↦ by
        simpa [Xk] using hM₁ (X ω)
      have hfin_rhs : ∫⁻ ω, (erealPosPart (extendConcaveUtility f (X ω)) +
          ENNReal.ofReal M₁) ∂P < ⊤ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const]
        exact ENNReal.add_lt_top.mpr ⟨hpos, ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (measure_lt_top P univ)⟩
      exact ((lintegral_mono hle).trans_lt hfin_rhs).ne
    have ht_lhs := ae_tendsto_erealCondExp_of_antitone hm
      (fun k ↦ hcont.measurable.comp (hXk_m k)) (hcont.measurable.comp hX)
      (hXk_anti.mono fun ω h a b hab ↦ hmono_ext (h hab)) h0_pos
      (hXk_tend.mono fun ω h ↦ hcont.continuousAt.tendsto.comp h)
    have hce_add : ∀ k : ℕ, nonnegCondExp m P (Xk k) =ᵐ[P]
        fun ω ↦ nonnegCondExp m P X ω + ENNReal.ofReal ((1 : ℝ) / (k + 1)) := fun k ↦
      (nonnegCondExp_add hm hX measurable_const).trans
        (EventuallyEq.add Filter.EventuallyEq.rfl (nonnegCondExp_const hm _))
    have ht_rhs : ∀ᵐ ω ∂P, Tendsto (fun k ↦ extendConcaveUtility f (nonnegCondExp m P (Xk k) ω))
        atTop (𝓝 (extendConcaveUtility f (nonnegCondExp m P X ω))) := by
      filter_upwards [ae_all_iff.mpr hce_add] with ω hω
      have ht0 : Tendsto (fun k : ℕ ↦ nonnegCondExp m P X ω + ENNReal.ofReal ((1 : ℝ) / (k + 1)))
          atTop (𝓝 (nonnegCondExp m P X ω)) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := nonnegCondExp m P X ω)).add ht_inv
      exact (hcont.continuousAt.tendsto.comp ht0).congr fun k ↦ congrArg _ (hω k).symm
    filter_upwards [ht_lhs, ht_rhs, ae_all_iff.mpr h_eps] with ω hl hr ha
    exact le_of_tendsto_of_tendsto' hl hr ha
  · refine condExp_extendConcaveUtility_le_of_antitone_tail hm hX hf (lt_max_of_lt_left ha₀) hM
      (hanti_b₀.mono (Ici_subset_Ici.mpr (le_max_right a₀ b₀))) fun δ hδ ↦ ?_
    have ha₀δ : a₀ ≤ δ := (le_max_left a₀ b₀).trans hδ
    let s : Set Ω := {ω | X ω < ENNReal.ofReal (a₀ / 2)}
    have hs : MeasurableSet[mΩ] s := hX measurableSet_Iio
    let ε : ℕ → ℝ := fun k ↦ (a₀ / 2) / (k + 2)
    have hε_pos : ∀ k, 0 < ε k := fun k ↦ div_pos (half_pos ha₀) (by positivity)
    have hε_a₀ : ∀ k, ε k < a₀ / 2 := fun k ↦ div_lt_self (half_pos ha₀) (by linarith)
    have hε_anti : Antitone ε := fun a b hab ↦
      div_le_div_of_nonneg_left (half_pos ha₀).le (by positivity)
        (by linarith [show (a : ℝ) ≤ b from Nat.cast_le.mpr hab])
    let Xk : ℕ → Ω → ℝ≥0∞ := fun k ω ↦ min (X ω + ENNReal.ofReal (ε k)) (ENNReal.ofReal δ)
    let Xδ : Ω → ℝ≥0∞ := fun ω ↦ min (X ω) (ENNReal.ofReal δ)
    have hXk_m : ∀ k, Measurable[mΩ] (Xk k) := fun k ↦
      (hX.add measurable_const).min measurable_const
    have hXδ_m : Measurable[mΩ] Xδ := hX.min measurable_const
    let neg_k : ℕ → Ω → ℝ≥0∞ := fun k ω ↦ erealNegPart (extendConcaveUtility f (Xk k ω))
    let neg_δ : Ω → ℝ≥0∞ := fun ω ↦ erealNegPart (extendConcaveUtility f (Xδ ω))
    have hneg_m : ∀ k, Measurable[mΩ] (neg_k k) := fun k ↦
      measurable_erealNegPart.comp (hcont.measurable.comp (hXk_m k))
    have hneg_δm : Measurable[mΩ] neg_δ :=
      measurable_erealNegPart.comp (hcont.measurable.comp hXδ_m)
    have hε_tend : Tendsto ε atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    have hXk_tend : ∀ ω, Tendsto (fun k ↦ Xk k ω) atTop (𝓝 (Xδ ω)) := fun ω ↦ by
      have h1 : Tendsto (fun k ↦ X ω + ENNReal.ofReal (ε k)) atTop (𝓝 (X ω + 0)) :=
        tendsto_const_nhds.add (by
          simpa only [Function.comp_def, ENNReal.ofReal_zero] using
            ENNReal.continuous_ofReal.continuousAt.tendsto.comp hε_tend)
      rw [add_zero] at h1; exact h1.min tendsto_const_nhds
    have hneg_tend : ∀ ω, Tendsto (fun k ↦ neg_k k ω) atTop (𝓝 (neg_δ ω)) := fun ω ↦ by
      simpa only [neg_k, neg_δ, erealNegPart_def, Function.comp_def] using
        EReal.continuous_toENNReal.continuousAt.tendsto.comp
          (continuous_neg.continuousAt.tendsto.comp (hcont.continuousAt.tendsto.comp (hXk_tend ω)))
    have hs_mono : ∀ ω, Monotone fun k ↦ s.indicator (neg_k k) ω := fun ω a b hab ↦ by
      by_cases hω : ω ∈ s
      · simp only [indicator_of_mem hω]
        have hlt_a₀ : ∀ k, X ω + ENNReal.ofReal (ε k) < ENNReal.ofReal a₀ := fun k ↦ calc
          X ω + ENNReal.ofReal (ε k) < ENNReal.ofReal (a₀ / 2) + ENNReal.ofReal (a₀ / 2) :=
            ENNReal.add_lt_add hω ((ENNReal.ofReal_lt_ofReal_iff (half_pos ha₀)).mpr (hε_a₀ k))
          _ = ENNReal.ofReal a₀ := by
            rw [← ENNReal.ofReal_add (half_pos ha₀).le (half_pos ha₀).le]; ring_nf
        have htop_k : ∀ k, Xk k ω ≠ ⊤ := fun k ↦
          (min_le_right _ _ |>.trans_lt ENNReal.ofReal_lt_top).ne
        have hpos_k : ∀ k, 0 < (Xk k ω).toReal := fun k ↦ ENNReal.toReal_pos
          (lt_min (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (hε_pos k)) le_add_self)
            (ENNReal.ofReal_pos.mpr (ha₀.trans_le ha₀δ))).ne' (htop_k k)
        have hle_val : extendConcaveUtility f (Xk b ω) ≤ extendConcaveUtility f (Xk a ω) := by
          rw [← ENNReal.ofReal_toReal (htop_k a), extendConcaveUtility_ofReal (hpos_k a)]
          conv_lhs =>
            rw [← ENNReal.ofReal_toReal (htop_k b), extendConcaveUtility_ofReal (hpos_k b)]
          exact EReal.coe_le_coe_iff.mpr (hmono_a₀
            ⟨hpos_k b, ENNReal.toReal_le_of_le_ofReal ha₀.le
              ((min_le_left _ _).trans (hlt_a₀ b).le)⟩
            ⟨hpos_k a, ENNReal.toReal_le_of_le_ofReal ha₀.le
              ((min_le_left _ _).trans (hlt_a₀ a).le)⟩
            (ENNReal.toReal_mono (htop_k a) (min_le_min_right _
              (add_le_add_right (ENNReal.ofReal_le_ofReal (hε_anti hab)) _))))
        dsimp only [neg_k]
        rw [erealNegPart_def, erealNegPart_def]
        exact EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr hle_val)
      · simp [indicator_of_notMem hω]
    obtain ⟨m₁, hm₁⟩ := isCompact_Icc.bddBelow_image
      ((hf.continuousOn isOpen_Ioi).mono fun _ hx ↦ mem_Ioi.mpr ((half_pos ha₀).trans_le hx.1))
    have hsc_bound : ∀ k, sᶜ.indicator (neg_k k) ≤ᵐ[P] fun _ ↦ ENNReal.ofReal (-m₁) :=
      fun k ↦ .of_forall fun ω ↦ by
        by_cases hω : ω ∈ sᶜ
        · simp only [indicator_of_mem hω]
          have hx_ge : ENNReal.ofReal (a₀ / 2) ≤ X ω := by
            by_contra hlt; push Not at hlt; exact hω hlt
          have htop_k : Xk k ω ≠ ⊤ := (min_le_right _ _ |>.trans_lt ENNReal.ofReal_lt_top).ne
          have hlo : a₀ / 2 ≤ (Xk k ω).toReal := calc
            a₀ / 2 = (ENNReal.ofReal (a₀ / 2)).toReal :=
              (ENNReal.toReal_ofReal (half_pos ha₀).le).symm
            _ ≤ (Xk k ω).toReal := ENNReal.toReal_mono htop_k
                (le_min (hx_ge.trans le_self_add) (ENNReal.ofReal_le_ofReal (by linarith)))
          have hhi : (Xk k ω).toReal ≤ δ :=
            ENNReal.toReal_le_of_le_ofReal (ha₀.trans_le ha₀δ).le (min_le_right _ _)
          have hm_le : m₁ ≤ f (Xk k ω).toReal := hm₁ ⟨(Xk k ω).toReal, ⟨hlo, hhi⟩, rfl⟩
          dsimp only [neg_k]
          rw [← ENNReal.ofReal_toReal htop_k,
            extendConcaveUtility_ofReal ((half_pos ha₀).trans_le hlo), erealNegPart_coe]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        · simp [indicator_of_notMem hω]
    have hfin_m₁ : ∫⁻ _ : Ω, ENNReal.ofReal (-m₁) ∂P ≠ ⊤ := by
      rw [lintegral_const]
      exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P univ)).ne
    have ht_n1 := ae_tendsto_nonnegCondExp_of_monotone (P := P) hm
      (fun k ↦ (hneg_m k).indicator hs) (hneg_δm.indicator hs) (.of_forall hs_mono)
      (.of_forall fun ω ↦ by by_cases hω : ω ∈ s <;> simp [hω, hneg_tend ω])
    have ht_n2 := ae_tendsto_nonnegCondExp_of_dominated hm (fun k ↦ (hneg_m k).indicator hs.compl)
      (hneg_δm.indicator hs.compl) hsc_bound hfin_m₁ (.of_forall fun ω ↦ by
        by_cases hω : ω ∈ sᶜ <;> simp [hω, hneg_tend ω])
    have hsplit_k : ∀ k, neg_k k = fun ω ↦ s.indicator (neg_k k) ω + sᶜ.indicator (neg_k k) ω :=
      fun k ↦ by ext ω; by_cases hω : ω ∈ s <;> simp [hω]
    have hsplit_δ : neg_δ = fun ω ↦ s.indicator neg_δ ω + sᶜ.indicator neg_δ ω := by
      ext ω; by_cases hω : ω ∈ s <;> simp [hω]
    have hadd_k := ae_all_iff.mpr fun k ↦ (nonnegCondExp_congr_ae (P := P) hm (hneg_m k)
      (((hneg_m k).indicator hs).add ((hneg_m k).indicator hs.compl))
      (.of_forall (congrFun (hsplit_k k)))).trans
      (nonnegCondExp_add (P := P) hm ((hneg_m k).indicator hs) ((hneg_m k).indicator hs.compl))
    have hadd_δ := (nonnegCondExp_congr_ae (P := P) hm hneg_δm
      ((hneg_δm.indicator hs).add (hneg_δm.indicator hs.compl))
      (.of_forall (congrFun hsplit_δ))).trans
      (nonnegCondExp_add (P := P) hm (hneg_δm.indicator hs) (hneg_δm.indicator hs.compl))
    have ht_neg : ∀ᵐ ω ∂P, Tendsto (fun k ↦ nonnegCondExp m P (neg_k k) ω) atTop
        (𝓝 (nonnegCondExp m P neg_δ ω)) := by
      filter_upwards [ht_n1, ht_n2, hadd_k, hadd_δ] with ω h1 h2 hk hδ'
      rw [hδ']; exact (Tendsto.add h1 h2).congr fun k ↦ (hk k).symm
    exact condExp_extendConcaveUtility_min_le hm hX hf hM hε_pos
      (fun k ↦ (hε_a₀ k).trans_le (by linarith)) hε_tend ht_neg
  · refine condExp_extendConcaveUtility_le_of_antitone_tail hm hX hf hb₀ hM hanti_b₀ fun δ hδ ↦ ?_
    obtain ⟨C, hC⟩ := hbdd_loc δ (hb₀.trans_le hδ)
    let ε : ℕ → ℝ := fun k ↦ δ / (k + 2)
    have hε_pos : ∀ k, 0 < ε k := fun k ↦ div_pos (hb₀.trans_le hδ) (by positivity)
    have hε_lt : ∀ k, ε k < δ := fun k ↦ div_lt_self (hb₀.trans_le hδ) (by linarith)
    have hε_tend : Tendsto ε atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    let Xk : ℕ → Ω → ℝ≥0∞ := fun k ω ↦ min (X ω + ENNReal.ofReal (ε k)) (ENNReal.ofReal δ)
    let Xδ : Ω → ℝ≥0∞ := fun ω ↦ min (X ω) (ENNReal.ofReal δ)
    have hXk_m : ∀ k, Measurable[mΩ] (Xk k) := fun k ↦
      (hX.add measurable_const).min measurable_const
    have hXδ_m : Measurable[mΩ] Xδ := hX.min measurable_const
    have hXk_tend : ∀ ω, Tendsto (fun k ↦ Xk k ω) atTop (𝓝 (Xδ ω)) := fun ω ↦ by
      have h1 : Tendsto (fun k ↦ X ω + ENNReal.ofReal (ε k)) atTop (𝓝 (X ω + 0)) :=
        tendsto_const_nhds.add (by
          simpa only [Function.comp_def, ENNReal.ofReal_zero] using
            ENNReal.continuous_ofReal.continuousAt.tendsto.comp hε_tend)
      rw [add_zero] at h1; exact h1.min tendsto_const_nhds
    have hfin_C : ∫⁻ _ : Ω, ENNReal.ofReal C ∂P ≠ ⊤ := by
      rw [lintegral_const]
      exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P univ)).ne
    have ht_neg := ae_tendsto_nonnegCondExp_of_dominated hm
      (fun k ↦ measurable_erealNegPart.comp (hcont.measurable.comp (hXk_m k)))
      (measurable_erealNegPart.comp (hcont.measurable.comp hXδ_m))
      (fun k ↦ .of_forall fun ω ↦ (hC (Xk k ω) (min_le_right _ _)).2) hfin_C
      (.of_forall fun ω ↦ by
        simpa only [erealNegPart_def, Function.comp_def] using
          EReal.continuous_toENNReal.continuousAt.tendsto.comp
            (continuous_neg.continuousAt.tendsto.comp
              (hcont.continuousAt.tendsto.comp (hXk_tend ω))))
    exact condExp_extendConcaveUtility_min_le hm hX hf hM hε_pos hε_lt hε_tend ht_neg

theorem condExp_extendConcaveUtility_le {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {P : Measure[mΩ] Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ≥0∞} (hX : Measurable[mΩ] X)
    {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ioi 0) f)
    (hwell : HasWellDefinedExpectation P (fun ω ↦ extendConcaveUtility f (X ω))) :
    erealCondExp m P (fun ω ↦ extendConcaveUtility f (X ω)) ≤ᵐ[P]
      fun ω ↦ extendConcaveUtility f (nonnegCondExp m P X ω) := by
  rcases hasWellDefinedExpectation_iff.mp hwell with hpos | hneg
  · exact condExp_extendConcaveUtility_le_of_posPart_lt_top hm hX hf hpos
  let g : ℕ → ℝ → ℝ := fun n x ↦ min (f x) (n : ℝ)
  have hg_ccv : ∀ n, ConcaveOn ℝ (Ioi 0) (g n) := fun n ↦
    hf.inf (concaveOn_const (n : ℝ) (convex_Ioi (0 : ℝ)))
  have hcont := continuous_extendConcaveUtility hf
  have hg_ext : ∀ (n : ℕ) (x : ℝ≥0∞),
      extendConcaveUtility (g n) x = min (extendConcaveUtility f x) ((n : ℝ) : EReal) := by
    intro n x
    by_cases hx0 : x = 0
    · subst hx0; rw [extendConcaveUtility_zero]
      have ht :=
        (tendsto_extendConcaveUtility_zero hf).min
          (tendsto_const_nhds (x := ((n : ℝ) : EReal)))
      refine (ht.congr fun t ↦ ?_).liminf_eq
      dsimp only [g]
      rcases le_total (f t) (n : ℝ) with h | h
      · rw [min_eq_left h, min_eq_left (EReal.coe_le_coe_iff.mpr h)]
      · rw [min_eq_right h, min_eq_right (EReal.coe_le_coe_iff.mpr h)]
    by_cases hxtop : x = ⊤
    · subst hxtop; rw [extendConcaveUtility_top]
      have ht :=
        (tendsto_extendConcaveUtility_top hf).min
          (tendsto_const_nhds (x := ((n : ℝ) : EReal)))
      refine (ht.congr fun t ↦ ?_).liminf_eq
      dsimp only [g]
      rcases le_total (f t) (n : ℝ) with h | h
      · rw [min_eq_left h, min_eq_left (EReal.coe_le_coe_iff.mpr h)]
      · rw [min_eq_right h, min_eq_right (EReal.coe_le_coe_iff.mpr h)]
    have hxr := ENNReal.toReal_pos hx0 hxtop
    rw [← ENNReal.ofReal_toReal hxtop, extendConcaveUtility_ofReal hxr,
      extendConcaveUtility_ofReal hxr]
    dsimp only [g]
    rcases le_total (f x.toReal) (n : ℝ) with h | h
    · rw [min_eq_left h, min_eq_left (EReal.coe_le_coe_iff.mpr h)]
    · rw [min_eq_right h, min_eq_right (EReal.coe_le_coe_iff.mpr h)]
  have hg_pos_fin : ∀ n : ℕ,
      ∫⁻ ω, erealPosPart (extendConcaveUtility (g n) (X ω)) ∂P < ⊤ := fun n ↦ by
    have hle : ∀ ω, erealPosPart (extendConcaveUtility (g n) (X ω)) ≤ (n : ℝ≥0∞) := fun ω ↦ by
      rw [hg_ext, erealPosPart_def]
      exact (EReal.toENNReal_le_toENNReal (min_le_right _ _)).trans_eq
        ((EReal.real_coe_toENNReal (n : ℝ)).trans (ENNReal.ofReal_natCast n))
    refine (lintegral_mono hle).trans_lt ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top (ENNReal.natCast_ne_top n).lt_top (measure_lt_top P univ)
  have hgn_le : ∀ n : ℕ,
      erealCondExp m P (fun ω ↦ min (extendConcaveUtility f (X ω)) ((n : ℝ) : EReal)) ≤ᵐ[P]
        fun ω ↦ min (extendConcaveUtility f (nonnegCondExp m P X ω)) ((n : ℝ) : EReal) :=
    fun n ↦ by
      simpa only [hg_ext] using
        condExp_extendConcaveUtility_le_of_posPart_lt_top hm hX (hg_ccv n) (hg_pos_fin n)
  have hmin_tend : ∀ a : EReal, Tendsto (fun n : ℕ ↦ min a ((n : ℝ) : EReal)) atTop (𝓝 a) :=
    fun a ↦ by
      induction a with
      | bot => simp
      | top => simpa using EReal.tendsto_coe_nhds_top_iff.mpr tendsto_natCast_atTop_atTop
      | coe r =>
          obtain ⟨N, hN⟩ := exists_nat_ge r
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
          exact (min_eq_left (EReal.coe_le_coe_iff.mpr (hN.trans (Nat.cast_le.mpr hn)))).symm
  have hneg0 :
      ∫⁻ ω, erealNegPart (min (extendConcaveUtility f (X ω)) (((0 : ℕ) : ℝ) : EReal)) ∂P ≠ ⊤ := by
    have hle : ∀ ω, erealNegPart (min (extendConcaveUtility f (X ω)) (((0 : ℕ) : ℝ) : EReal)) =
        erealNegPart (extendConcaveUtility f (X ω)) := fun ω ↦ by
      rw [Nat.cast_zero, EReal.coe_zero, erealNegPart_def, erealNegPart_def]
      rcases le_total (extendConcaveUtility f (X ω)) 0 with h | h
      · simp [min_eq_left h]
      · simp [min_eq_right h,
          EReal.toENNReal_of_nonpos (by simpa only [neg_zero] using EReal.neg_le_neg_iff.mpr h)]
    simpa only [hle] using hneg.ne
  have ht_lhs := ae_tendsto_erealCondExp_of_monotone hm
    (fun (n : ℕ) ↦ (hcont.measurable.comp hX).min measurable_const) (hcont.measurable.comp hX)
    (.of_forall fun ω a b hab ↦
      min_le_min_left _ (EReal.coe_le_coe_iff.mpr (Nat.cast_le.mpr hab)))
    hneg0 (.of_forall fun ω ↦ hmin_tend (extendConcaveUtility f (X ω)))
  filter_upwards [ht_lhs, ae_all_iff.mpr hgn_le] with ω hl ha
  exact le_of_tendsto_of_tendsto' hl (hmin_tend _) ha

theorem erealExpectation_extendConcaveUtility_le {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {P : Measure[mΩ] Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ≥0∞} (hX : Measurable[mΩ] X)
    {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ioi 0) f)
    (hwell : HasWellDefinedExpectation P (fun ω ↦ extendConcaveUtility f (X ω)))
    (hwell_cond : HasWellDefinedExpectation P
      (fun ω ↦ extendConcaveUtility f (nonnegCondExp m P X ω))) :
    erealExpectation P (fun ω ↦ extendConcaveUtility f (X ω)) ≤
      erealExpectation P (fun ω ↦ extendConcaveUtility f (nonnegCondExp m P X ω)) := by
  have hm_fX : Measurable[mΩ] (fun ω ↦ extendConcaveUtility f (X ω)) :=
    (continuous_extendConcaveUtility hf).measurable.comp hX
  rw [← erealExpectation_erealCondExp hm hm_fX hwell]
  exact erealExpectation_mono_ae_of_hasWellDefinedExpectation
    (hasWellDefinedExpectation_erealCondExp hm hm_fX hwell) hwell_cond
    (condExp_extendConcaveUtility_le hm hX hf hwell)

theorem erealExpectation_extendConcaveUtility_le_extendConcaveUtility_lintegral {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ≥0∞} (hX : Measurable[mΩ] X) {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ioi 0) f)
    (hwell : HasWellDefinedExpectation P (fun ω ↦ extendConcaveUtility f (X ω))) :
    erealExpectation P (fun ω ↦ extendConcaveUtility f (X ω)) ≤
      extendConcaveUtility f (∫⁻ ω, X ω ∂P) := by
  have hbot : (fun ω ↦ extendConcaveUtility f (nonnegCondExp ⊥ P X ω)) =ᵐ[P]
      fun _ ↦ extendConcaveUtility f (∫⁻ ω, X ω ∂P) :=
    (nonnegCondExp_bot hX).mono fun _ h ↦ by dsimp only; rw [h]
  have hwell_bot : HasWellDefinedExpectation P
      (fun ω ↦ extendConcaveUtility f (nonnegCondExp ⊥ P X ω)) :=
    (hasWellDefinedExpectation_congr_ae hbot).mpr (hasWellDefinedExpectation_const _)
  have hle := erealExpectation_extendConcaveUtility_le bot_le hX hf hwell hwell_bot
  exact hle.trans_eq ((erealExpectation_congr_ae hbot).trans (erealExpectation_const _))

theorem erealExpectation_extendLogUtility_le_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P] {X : Ω → ℝ≥0∞}
    (hX : Measurable[mΩ] X) (h_le : ∫⁻ ω, X ω ∂P ≤ 1) :
    HasWellDefinedExpectation P (fun ω ↦ extendLogUtility (X ω)) ∧
      erealExpectation P (fun ω ↦ extendLogUtility (X ω)) ≤ 0 := by
  have hpos_le : ∀ x : ℝ≥0∞, erealPosPart (extendLogUtility x) ≤ x := fun x ↦ by
    by_cases hx0 : x = 0; · subst hx0; simp
    by_cases hxtop : x = ⊤; · subst hxtop; simp
    have hxr : 0 < x.toReal := ENNReal.toReal_pos hx0 hxtop
    rw [← ENNReal.ofReal_toReal hxtop, extendLogUtility_ofReal hxr, erealPosPart_coe]
    exact ENNReal.ofReal_le_ofReal ((Real.log_le_sub_one_of_pos hxr).trans (by linarith))
  have hwell : HasWellDefinedExpectation P (fun ω ↦ extendLogUtility (X ω)) := by
    rw [hasWellDefinedExpectation_iff]; left
    exact (lintegral_mono fun ω ↦ hpos_le (X ω)).trans_lt (h_le.trans_lt ENNReal.one_lt_top)
  refine ⟨hwell, ?_⟩
  rw [← extendConcaveUtility_log] at hwell ⊢
  refine (erealExpectation_extendConcaveUtility_le_extendConcaveUtility_lintegral hX
    strictConcaveOn_log_Ioi.concaveOn hwell).trans ?_
  rw [extendConcaveUtility_log]
  by_cases h0 : (∫⁻ ω, X ω ∂P) = 0
  · rw [h0, extendLogUtility_zero]; exact bot_le
  have htop : (∫⁻ ω, X ω ∂P) ≠ ⊤ := (h_le.trans_lt ENNReal.one_lt_top).ne
  have hr : 0 < (∫⁻ ω, X ω ∂P).toReal := ENNReal.toReal_pos h0 htop
  have hr1 : (∫⁻ ω, X ω ∂P).toReal ≤ 1 := by
    calc (∫⁻ ω, X ω ∂P).toReal ≤ (1 : ℝ≥0∞).toReal := ENNReal.toReal_mono ENNReal.one_ne_top h_le
      _ = 1 := ENNReal.toReal_one
  rw [← ENNReal.ofReal_toReal htop, extendLogUtility_ofReal hr]
  exact EReal.coe_le_coe_iff.mpr (Real.log_nonpos hr.le hr1)

end GeneralJensen

end Papers.arxiv_2512_16759
