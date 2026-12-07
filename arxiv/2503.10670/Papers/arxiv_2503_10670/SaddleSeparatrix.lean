module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis A. Fernández, Isabel Lasheras, Cecilia
   Pola, "A mathematical perspective on the paradox that chemotherapy sometimes works
   backwards", arXiv:2503.10670 (v1), https://arxiv.org/abs/2503.10670v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_10670.Model
public import Papers.arxiv_2503_10670.ConstantTherapy

import Papers.arxiv_2503_10670.GlobalExistence
import Papers.arxiv_2503_10670.AsymptoticsNeg
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Connected.Basic
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Saddle Separatrix and Sharp Dichotomy Failure for `b > λ₂`

When `λ₁ < 0`, `λ₂ ≥ 0`, `b, d > 0`, and `b > λ₂`, the positive equilibrium `(V_c, V_c)` is a
hyperbolic saddle. Using continuous dependence on initial conditions, phase-plane invariance
barriers, and connectedness of the vertical ray `{V₀} × (V₀, ∞)` (`V₀ = V_c + 1`), we prove under
standard Lean axioms that there exists `(V₀, K₀) ∈ (0, ∞)² \ {(V_c, V_c)}` whose unique global
forward solution converges to `(V_c, V_c)`. Consequently, the strict two-way dichotomy claimed in
Theorem 2 for `b > λ₂`, and its constant-therapy corollary in Section 2, both fail.

## Main declarations

- `Papers.arxiv_2503_10670.exists_saddle_separatrix_point`: existence of an off-equilibrium
  initial state `(V₀, K₀)` converging to `(V_c, V_c)` for any `b > λ₂`.
- `Papers.arxiv_2503_10670.theorem2_gt_strict_dichotomy_false`: formal refutation of the
  universally quantified strict two-way dichotomy when `b > λ₂`.
- `Papers.arxiv_2503_10670.theorem2_gt_strict_dichotomy_false_concrete`: concrete refutation at
  `(λ₁, λ₂, b, d) = (-2, 0, 1, 1)`.
- `Papers.arxiv_2503_10670.constantTherapy_supercritical_strict_dichotomy_false`: formal
  refutation of the Section 2 supercritical strict dichotomy when `E_c > 1` and `λ₂ (1 + E_a) < b`.

## Source correspondence

* `arxiv.tex`: Theorem 2 (lines 175–184) and Section 2 supercritical corollary (lines 253–255).

## Formalization Notes

Theorem 2 (`arxiv.tex:175-184`) and Section 2 (`arxiv.tex:253-255`) state an unconditional
dichotomy (`V(t) → 0` or `(V(t), K(t)) → (+∞, +∞)`) for all off-equilibrium initial states when
`b > λ₂` (resp. `λ₂ (1 + E_a) < b`). `exists_saddle_separatrix_point`,
`theorem2_gt_strict_dichotomy_false`, and `constantTherapy_supercritical_strict_dichotomy_false`
prove that the stable separatrix forms a genuine counterexample branch.
-/

public section

noncomputable section

open Filter Real Set
open scoped Topology

namespace Papers.arxiv_2503_10670

private def posQuad : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}

private lemma isOpen_posQuad : IsOpen posQuad :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)

private lemma exists_first_zero_Ioc {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hab : a ≤ b) (hfa : f a < 0) (hfb : 0 ≤ f b) :
    ∃ tstar ∈ Ioc a b, f tstar = 0 ∧ ∀ s ∈ Ico a tstar, f s < 0 := by
  let S : Set ℝ := {s ∈ Icc a b | 0 ≤ f s}
  have hS_closed : IsClosed S := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let tstar : ℝ := sInf S
  have hmem : tstar ∈ S := hS_closed.csInf_mem ⟨b, ⟨hab, le_rfl⟩, hfb⟩ ⟨a, fun _ hs ↦ hs.1.1⟩
  have hlt_a : a < tstar := lt_of_le_of_ne hmem.1.1 fun h ↦ by linarith [h ▸ hmem.2]
  have hneg : ∀ s ∈ Ico a tstar, f s < 0 := fun s hs ↦ by
    by_contra hge
    exact (not_le_of_gt hs.2)
      (csInf_le ⟨a, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.mp hge⟩)
  have htend : Tendsto f (𝓝[<] tstar) (𝓝 (f tstar)) :=
    (hf tstar hmem.1).mono_left (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hlt_a)
      fun s hs ↦ ⟨hs.1.le, hs.2.le.trans hmem.1.2⟩))
  have hle0 : f tstar ≤ 0 := le_of_tendsto htend
    (mem_of_superset (Ioo_mem_nhdsLT hlt_a) fun s hs ↦ (hneg s ⟨hs.1.le, hs.2⟩).le)
  exact ⟨tstar, ⟨hlt_a, hmem.1.2⟩, le_antisymm hle0 hmem.2, hneg⟩

private lemma deriv_nonneg_of_le_left {a tstar df : ℝ} {f : ℝ → ℝ}
    (hat : a < tstar) (hdf : HasDerivAt f df tstar) (hle : ∀ s ∈ Ioo a tstar, f s ≤ f tstar) :
    0 ≤ df := by
  have hslope : Tendsto (slope f tstar) (𝓝[<] tstar) (𝓝 df) :=
    (hasDerivAt_iff_tendsto_slope.mp hdf).mono_left
      (nhdsWithin_mono tstar fun _ (hr : _ < tstar) ↦ ne_of_lt hr)
  exact ge_of_tendsto hslope (mem_of_superset (Ioo_mem_nhdsLT hat) fun s hs ↦
    show 0 ≤ slope f tstar s by
      rw [slope_def_field]
      exact div_nonneg_of_nonpos (sub_nonpos.mpr (hle s hs)) (sub_nonpos.mpr hs.2.le))

private lemma eventually_lt_of_hasDerivWithinAt_Ici_neg {t₀ df : ℝ} {f : ℝ → ℝ}
    (hf0 : f t₀ = 0) (hdf : HasDerivWithinAt f df (Ici t₀) t₀) (hdf_neg : df < 0) :
    ∀ᶠ t in 𝓝[>] t₀, f t < 0 := by
  have hslope : Tendsto (slope f t₀) (𝓝[>] t₀) (𝓝 df) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hdf).mono_left
      (nhdsWithin_mono t₀ fun _ ht ↦ ⟨ht.le, ne_of_gt ht⟩)
  filter_upwards [hslope.eventually (Iio_mem_nhds hdf_neg), self_mem_nhdsWithin] with t ht hgt
  rw [slope_def_field, hf0, sub_zero, div_lt_iff₀ (sub_pos.mpr hgt), zero_mul] at ht
  exact ht

private lemma sol_hasDerivAt_of_pos {lam1 lam2 b d : ℝ} {V K : ℝ → ℝ}
    (hsol : IsUntreatedSolOn lam1 lam2 b d (Ici 0) V K) {t : ℝ} (ht : 0 < t) :
    HasDerivAt V (untreatedTumorRHS lam1 (V t) (K t)) t ∧
    HasDerivAt K (untreatedVasculatureRHS lam2 b d (V t) (K t)) t :=
  ⟨(hsol t ht.le).2.2.1.hasDerivAt (Ici_mem_nhds ht),
   (hsol t ht.le).2.2.2.hasDerivAt (Ici_mem_nhds ht)⟩

private lemma sol_continuousOn_Ici {lam1 lam2 b d : ℝ} {V K : ℝ → ℝ}
    (hsol : IsUntreatedSolOn lam1 lam2 b d (Ici 0) V K) :
    ContinuousOn V (Ici 0) ∧ ContinuousOn K (Ici 0) :=
  ⟨fun t ht ↦ (hsol t ht).2.2.1.continuousWithinAt,
   fun t ht ↦ (hsol t ht).2.2.2.continuousWithinAt⟩

private lemma untreatedField_continuous_dependence {lam1 lam2 b d V0 K0 t₁ : ℝ}
    {V K : ℝ → ℝ} (ht₁ : 0 ≤ t₁) (hV0 : V 0 = V0) (hK0 : K 0 = K0)
    (hsol : IsUntreatedSolOn lam1 lam2 b d (Ici 0) V K)
    {W : Set (ℝ × ℝ)} (hW : IsOpen W) (hW_mem : (V t₁, K t₁) ∈ W) :
    ∃ δ > 0, ∀ V0' K0' : ℝ, 0 < V0' → 0 < K0' → |V0' - V0| < δ → |K0' - K0| < δ →
      ∀ V' K' : ℝ → ℝ, V' 0 = V0' → K' 0 = K0' →
      IsUntreatedSolOn lam1 lam2 b d (Ici 0) V' K' → (V' t₁, K' t₁) ∈ W := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW _ hW_mem
  have hIcc_sub : Icc 0 t₁ ⊆ Ici 0 := fun _ hs ↦ hs.1
  have hIcc_ne : (Icc (0 : ℝ) t₁).Nonempty := ⟨0, le_rfl, ht₁⟩
  obtain ⟨hV_cont, hK_cont⟩ := sol_continuousOn_Ici hsol
  obtain ⟨s₁, hs₁, hs₁_min⟩ := isCompact_Icc.exists_isMinOn hIcc_ne (hV_cont.mono hIcc_sub)
  obtain ⟨s₂, _, hs₂_max⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne (hV_cont.mono hIcc_sub)
  obtain ⟨s₃, hs₃, hs₃_min⟩ := isCompact_Icc.exists_isMinOn hIcc_ne (hK_cont.mono hIcc_sub)
  obtain ⟨s₄, _, hs₄_max⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne (hK_cont.mono hIcc_sub)
  let Vmin : ℝ := V s₁
  let Vmax : ℝ := V s₂
  let Kmin : ℝ := K s₃
  let Kmax : ℝ := K s₄
  have hVmin_pos : 0 < Vmin := (hsol s₁ hs₁.1).1
  have hKmin_pos : 0 < Kmin := (hsol s₃ hs₃.1).2.1
  let B' : Set (ℝ × ℝ) := Icc (Vmin / 2) (Vmax + 1) ×ˢ Icc (Kmin / 2) (Kmax + 1)
  have hB'_sub : B' ⊆ posQuad := fun _ hp ↦ ⟨by linarith [hp.1.1], by linarith [hp.2.1]⟩
  have hB'_comp : IsCompact B' := isCompact_Icc.prod isCompact_Icc
  have hB'_conv : Convex ℝ B' := (convex_Icc _ _).prod (convex_Icc _ _)
  let F : ℝ × ℝ → ℝ × ℝ := untreatedField lam1 lam2 b d
  have hF1 : ContDiffOn ℝ 1 F posQuad :=
    (contDiffOn_untreatedField lam1 lam2 b d).of_le
      (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have hF_diff : ∀ p ∈ B', DifferentiableAt ℝ F p := fun p hp ↦
    (hF1.differentiableOn (by simp) p (hB'_sub hp)).differentiableAt
      (isOpen_posQuad.mem_nhds (hB'_sub hp))
  have hF_deriv_cont : ContinuousOn (fderiv ℝ F) B' :=
    ((hF1.continuousOn_fderivWithin isOpen_posQuad.uniqueDiffOn (by simp)).mono hB'_sub).congr
      fun p hp ↦ (fderivWithin_of_isOpen isOpen_posQuad (hB'_sub hp)).symm
  obtain ⟨L₀, hL₀⟩ := hB'_comp.exists_bound_of_continuousOn hF_deriv_cont
  let L : ℝ := max L₀ 0
  have hL_nn : 0 ≤ L := le_max_right L₀ 0
  have hF_lip : ∀ p ∈ B', ∀ q ∈ B', ‖F q - F p‖ ≤ L * ‖q - p‖ := fun p hp q hq ↦
    Convex.norm_image_sub_le_of_norm_fderiv_le hF_diff
      (fun x hx ↦ (hL₀ x hx).trans (le_max_left L₀ 0)) hB'_conv hp hq
  let r : ℝ := min (Vmin / 2) (min (Kmin / 2) 1)
  have hr_pos : 0 < r := lt_min (half_pos hVmin_pos) (lt_min (half_pos hKmin_pos) zero_lt_one)
  have hr_mem : ∀ s ∈ Icc 0 t₁, ∀ q : ℝ × ℝ, ‖q - (V s, K s)‖ ≤ r → q ∈ B' := by
    intro s hs q hq
    have hq1 : |q.1 - V s| ≤ r := (norm_fst_le (q - (V s, K s))).trans hq
    have hq2 : |q.2 - K s| ≤ r := (norm_snd_le (q - (V s, K s))).trans hq
    obtain ⟨h1a, h1b⟩ := abs_le.mp hq1
    obtain ⟨h2a, h2b⟩ := abs_le.mp hq2
    have hr1 : r ≤ Vmin / 2 := min_le_left _ _
    have hr2 : r ≤ Kmin / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hr3 : r ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
    have hVs_min : Vmin ≤ V s := hs₁_min hs
    have hVs_max : V s ≤ Vmax := hs₂_max hs
    have hKs_min : Kmin ≤ K s := hs₃_min hs
    have hKs_max : K s ≤ Kmax := hs₄_max hs
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hmem_self : ∀ s ∈ Icc 0 t₁, (V s, K s) ∈ B' := fun s hs ↦
    hr_mem s hs (V s, K s) (by simp [hr_pos.le])
  let η : ℝ := min (r / 2) (ε / 2)
  have hη_pos : 0 < η := lt_min (half_pos hr_pos) (half_pos hε)
  let δ : ℝ := η * Real.exp (-L * t₁)
  have hδ_pos : 0 < δ := mul_pos hη_pos (Real.exp_pos _)
  refine ⟨δ, hδ_pos, fun V0' K0' _ _ hV0_lt hK0_lt V' K' hV'0 hK'0 hsol' ↦ ?_⟩
  let γ : ℝ → ℝ × ℝ := fun s ↦ (V s, K s)
  let γ' : ℝ → ℝ × ℝ := fun s ↦ (V' s, K' s)
  have h0_lt : ‖γ' 0 - γ 0‖ < δ := by
    change ‖(V' 0 - V 0, K' 0 - K 0)‖ < δ
    rw [Prod.norm_def, hV'0, hK'0, hV0, hK0, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_lt hV0_lt hK0_lt
  have hδ_le_η : δ ≤ η := by
    dsimp [δ]
    exact mul_le_of_le_one_right hη_pos.le (Real.exp_le_one_iff.mpr (by nlinarith))
  have hη_r : η < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
  have hη_ε : η < ε := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
  obtain ⟨hV'_cont, hK'_cont⟩ := sol_continuousOn_Ici hsol'
  have hdiff_cont : ContinuousOn (fun s ↦ γ' s - γ s) (Icc 0 t₁) :=
    ((hV'_cont.mono hIcc_sub).prodMk (hK'_cont.mono hIcc_sub)).sub
      ((hV_cont.mono hIcc_sub).prodMk (hK_cont.mono hIcc_sub))
  have hstay : ∀ s ∈ Icc 0 t₁, ‖γ' s - γ s‖ < r := by
    by_contra hnot; push Not at hnot
    obtain ⟨sbad, hsbad, hge⟩ := hnot
    have hφ_cont : ContinuousOn (fun s ↦ ‖γ' s - γ s‖ - r) (Icc 0 sbad) :=
      (hdiff_cont.mono (Icc_subset_Icc_right hsbad.2)).norm.sub continuousOn_const
    obtain ⟨tstar, htstar, hts_eq, hlt_before⟩ := exists_first_zero_Ioc hφ_cont hsbad.1
      (by linarith [h0_lt.trans_le hδ_le_η]) (sub_nonneg.mpr hge)
    have hts_le : tstar ≤ t₁ := htstar.2.trans hsbad.2
    have hsub_ts : Icc 0 tstar ⊆ Icc 0 t₁ := Icc_subset_Icc_right hts_le
    have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (a := 0) (b := tstar) (t₀ := 0)
      (δ := δ) (K := L) (ε := 0) ⟨le_rfl, htstar.1.le⟩ (hdiff_cont.mono hsub_ts)
      (f' := fun τ ↦ F (γ' τ) - F (γ τ))
      (fun τ hτ ↦ by
        obtain ⟨hVd, hKd⟩ := sol_hasDerivAt_of_pos hsol hτ.1
        obtain ⟨hVd', hKd'⟩ := sol_hasDerivAt_of_pos hsol' hτ.1
        exact (HasDerivAt.prodMk hVd' hKd').sub (HasDerivAt.prodMk hVd hKd))
      h0_lt.le
      (fun τ hτ ↦ by
        have hτ_Icc : τ ∈ Icc 0 t₁ := hsub_ts (Ioo_subset_Icc_self hτ)
        have hτ_lt : ‖γ' τ - γ τ‖ < r := by linarith [hlt_before τ ⟨hτ.1.le, hτ.2⟩]
        rw [add_zero]
        exact hF_lip (γ τ) (hmem_self τ hτ_Icc) (γ' τ) (hr_mem τ hτ_Icc (γ' τ) hτ_lt.le))
      tstar ⟨htstar.1.le, le_rfl⟩
    rw [gronwallBound_ε0, sub_zero, abs_of_pos htstar.1] at hgr
    have hexp_le : Real.exp (L * tstar) ≤ Real.exp (L * t₁) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hts_le hL_nn)
    have hδ_exp : δ * Real.exp (L * t₁) = η := by
      dsimp [δ]; rw [mul_assoc, ← Real.exp_add]; simp
    have hle_η : ‖γ' tstar - γ tstar‖ ≤ η :=
      hgr.trans ((mul_le_mul_of_nonneg_left hexp_le hδ_pos.le).trans_eq hδ_exp)
    linarith [hts_eq]
  have hgr₁ := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (a := 0) (b := t₁) (t₀ := 0)
    (δ := δ) (K := L) (ε := 0) ⟨le_rfl, ht₁⟩ hdiff_cont
    (f' := fun τ ↦ F (γ' τ) - F (γ τ))
    (fun τ hτ ↦ by
      obtain ⟨hVd, hKd⟩ := sol_hasDerivAt_of_pos hsol hτ.1
      obtain ⟨hVd', hKd'⟩ := sol_hasDerivAt_of_pos hsol' hτ.1
      exact (HasDerivAt.prodMk hVd' hKd').sub (HasDerivAt.prodMk hVd hKd))
    h0_lt.le
    (fun τ hτ ↦ by
      have hτ_Icc : τ ∈ Icc 0 t₁ := Ioo_subset_Icc_self hτ
      rw [add_zero]
      exact hF_lip (γ τ) (hmem_self τ hτ_Icc) (γ' τ)
        (hr_mem τ hτ_Icc (γ' τ) (hstay τ hτ_Icc).le))
    t₁ ⟨ht₁, le_rfl⟩
  rw [gronwallBound_ε0, sub_zero, abs_of_nonneg ht₁] at hgr₁
  have hδ_exp : δ * Real.exp (L * t₁) = η := by
    dsimp [δ]; rw [mul_assoc, ← Real.exp_add]; simp
  rw [hδ_exp] at hgr₁
  exact hball (lt_of_le_of_lt hgr₁ hη_ε)

private lemma tendsto_zero_of_lt_K_lt_Vc {lam1 lam2 b d t₁ : ℝ} {V K : ℝ → ℝ}
    (hlam1 : lam1 < 0) (hlam2 : 0 ≤ lam2) (hb : 0 < b) (hd : 0 < d) (hbl : lam2 < b)
    (hsol : IsUntreatedSolOn lam1 lam2 b d (Ici 0) V K) (ht₁ : 0 ≤ t₁)
    (hVK : V t₁ < K t₁) (hVc : V t₁ < criticalVolume lam2 b d) :
    Tendsto V atTop (𝓝 0) := by
  let Vc : ℝ := criticalVolume lam2 b d
  let α : ℝ := -lam1
  have hα : 0 < α := neg_pos.mpr hlam1
  have hVK_all : ∀ t ≥ t₁, V t < K t := by
    intro t ht
    by_contra hnot; push Not at hnot
    have hsub : Icc t₁ t ⊆ Ici 0 := fun _ hs ↦ ht₁.trans hs.1
    obtain ⟨hV_cont, hK_cont⟩ := sol_continuousOn_Ici hsol
    have hcont : ContinuousOn (fun s ↦ V s - K s) (Icc t₁ t) :=
      (hV_cont.mono hsub).sub (hK_cont.mono hsub)
    obtain ⟨tstar, htstar, heq0, hneg_before⟩ :=
      exists_first_zero_Ioc hcont ht (sub_neg.mpr hVK) (sub_nonneg.mpr hnot)
    have hts_pos : 0 < tstar := lt_of_le_of_lt ht₁ htstar.1
    have hV_lt_ts : V tstar < V t₁ := by
      obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope V
        (fun s ↦ untreatedTumorRHS lam1 (V s) (K s)) htstar.1
        (hV_cont.mono fun s hs ↦ ht₁.trans hs.1)
        (fun s hs ↦ (sol_hasDerivAt_of_pos hsol (lt_of_le_of_lt ht₁ hs.1)).1)
      have hξ0 : 0 ≤ ξ := ht₁.trans hξ.1.le
      have hVK_ξ : V ξ < K ξ := sub_neg.mp (hneg_before ξ ⟨hξ.1.le, hξ.2⟩)
      have hneg : untreatedTumorRHS lam1 (V ξ) (K ξ) < 0 := by
        rw [untreatedTumorRHS_def, show -lam1 * V ξ * Real.log (V ξ / K ξ) =
          α * V ξ * Real.log (V ξ / K ξ) by ring]
        exact mul_neg_of_pos_of_neg (mul_pos hα (hsol ξ hξ0).1)
          (Real.log_neg (div_pos (hsol ξ hξ0).1 (hsol ξ hξ0).2.1)
            ((div_lt_one (hsol ξ hξ0).2.1).mpr hVK_ξ))
      rw [hξ_eq, div_neg_iff] at hneg
      rcases hneg with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith [htstar.1]
    have hVts_lt_Vc : V tstar < Vc := hV_lt_ts.trans hVc
    have heq_ts : V tstar = K tstar := sub_eq_zero.mp heq0
    obtain ⟨hVd_ts, hKd_ts⟩ := sol_hasDerivAt_of_pos hsol hts_pos
    have hV'_ts : untreatedTumorRHS lam1 (V tstar) (K tstar) = 0 := by
      rw [untreatedTumorRHS_def, heq_ts, div_self (hsol tstar hts_pos.le).2.1.ne',
        Real.log_one, mul_zero]
    have hK'_ts : 0 < untreatedVasculatureRHS lam2 b d (V tstar) (K tstar) := by
      have hVts_pos : 0 < V tstar := (hsol tstar hts_pos.le).1
      rw [← heq_ts, untreatedVasculatureRHS_eq_mul_sub_nullcline hlam2 hd hVts_pos]
      exact mul_pos (add_pos_of_nonneg_of_pos hlam2 (mul_pos hd (rpow_pos_of_pos hVts_pos _)))
        (sub_pos.mpr ((vasculatureNullcline_gt_self_iff hlam2 hd hVts_pos).mpr ⟨hbl, hVts_lt_Vc⟩))
    have hnn := deriv_nonneg_of_le_left htstar.1 (hVd_ts.sub hKd_ts) fun s hs ↦ by
      have h1 : V s - K s < 0 := hneg_before s ⟨hs.1.le, hs.2⟩
      change V s - K s ≤ V tstar - K tstar; linarith
    linarith
  have hV_le : ∀ t ≥ t₁, V t ≤ V t₁ := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · exact le_rfl
    · obtain ⟨hV_cont, _⟩ := sol_continuousOn_Ici hsol
      obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope V
        (fun s ↦ untreatedTumorRHS lam1 (V s) (K s)) hlt
        (hV_cont.mono fun s hs ↦ ht₁.trans hs.1)
        (fun s hs ↦ (sol_hasDerivAt_of_pos hsol (lt_of_le_of_lt ht₁ hs.1)).1)
      have hξ0 : 0 ≤ ξ := ht₁.trans hξ.1.le
      have hneg : untreatedTumorRHS lam1 (V ξ) (K ξ) < 0 := by
        rw [untreatedTumorRHS_def, show -lam1 * V ξ * Real.log (V ξ / K ξ) =
          α * V ξ * Real.log (V ξ / K ξ) by ring]
        exact mul_neg_of_pos_of_neg (mul_pos hα (hsol ξ hξ0).1)
          (Real.log_neg (div_pos (hsol ξ hξ0).1 (hsol ξ hξ0).2.1)
            ((div_lt_one (hsol ξ hξ0).2.1).mpr (hVK_all ξ hξ.1.le)))
      rw [hξ_eq, div_neg_iff] at hneg
      rcases hneg with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith
  rcases theorem2_untreated_neg_lam1_gt_trichotomy hlam1 hlam2 hb hd hbl hsol with
    h0 | hinf | hVc_lim
  · exact h0
  · exfalso
    have hV_atTop : Tendsto V atTop atTop := (tendsto_fst.comp hinf)
    obtain ⟨t, ht₁_le, ht_gt⟩ :=
      (eventually_ge_atTop t₁ |>.and (tendsto_atTop.mp hV_atTop (V t₁ + 1))).exists
    linarith [hV_le t ht₁_le]
  · exfalso
    have hV_lim : Tendsto V atTop (𝓝 Vc) := (continuous_fst.tendsto _).comp hVc_lim
    have hVc_le : Vc ≤ V t₁ := le_of_tendsto hV_lim ((eventually_ge_atTop t₁).mono hV_le)
    linarith

private lemma exists_lt_K_lt_Vc_of_tendsto_zero {lam1 lam2 b d : ℝ} {V K : ℝ → ℝ}
    (hlam1 : lam1 < 0) (hbl : lam2 < b) (hd : 0 < d)
    (hsol : IsUntreatedSolOn lam1 lam2 b d (Ici 0) V K)
    (hlim : Tendsto V atTop (𝓝 0)) :
    ∃ t₁ ≥ (0 : ℝ), V t₁ < K t₁ ∧ V t₁ < criticalVolume lam2 b d := by
  have hVc_pos : 0 < criticalVolume lam2 b d := criticalVolume_pos hbl hd
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hVc_pos))
  let T : ℝ := max T₀ 0
  have hT_nn : 0 ≤ T := le_max_right T₀ 0
  by_contra hnot; push Not at hnot
  have hKV : ∀ t ≥ T, K t ≤ V t := fun t ht ↦ by
    by_contra! hlt
    exact not_le_of_gt (hT₀ t ((le_max_left _ _).trans ht)) (hnot t (hT_nn.trans ht) hlt)
  have hV_ge : ∀ t ≥ T, V T ≤ V t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · exact le_rfl
    · obtain ⟨hV_cont, _⟩ := sol_continuousOn_Ici hsol
      obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope V
        (fun s ↦ untreatedTumorRHS lam1 (V s) (K s)) hlt
        (hV_cont.mono fun s hs ↦ hT_nn.trans hs.1)
        (fun s hs ↦ (sol_hasDerivAt_of_pos hsol (lt_of_le_of_lt hT_nn hs.1)).1)
      have hξ0 : 0 ≤ ξ := hT_nn.trans hξ.1.le
      have hpos : 0 ≤ untreatedTumorRHS lam1 (V ξ) (K ξ) := by
        rw [untreatedTumorRHS_def, show -lam1 * V ξ * Real.log (V ξ / K ξ) =
          (-lam1) * V ξ * Real.log (V ξ / K ξ) by ring]
        exact mul_nonneg (mul_nonneg (neg_pos.mpr hlam1).le (hsol ξ hξ0).1.le)
          (Real.log_nonneg ((one_le_div (hsol ξ hξ0).2.1).mpr (hKV ξ hξ.1.le)))
      rw [hξ_eq, div_nonneg_iff] at hpos
      rcases hpos with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith
  have hVT_le : V T ≤ 0 := ge_of_tendsto hlim ((eventually_ge_atTop T).mono hV_ge)
  linarith [(hsol T hT_nn).1]

private def escapeOpen (lam2 b d : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.2 ∧ p.2 < p.1 ∧ criticalVolume lam2 b d < p.1}

private lemma isOpen_escapeOpen (lam2 b d : ℝ) : IsOpen (escapeOpen lam2 b d) :=
  (isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_lt continuous_snd continuous_fst).inter (isOpen_lt continuous_const continuous_fst))

private lemma tendsto_atTop_of_mem_escapeOpen {lam1 lam2 b d t₁ : ℝ} {V K : ℝ → ℝ}
    (hlam1 : lam1 < 0) (hlam2 : 0 ≤ lam2) (hb : 0 < b) (hd : 0 < d) (hbl : lam2 < b)
    (hsol : IsUntreatedSolOn lam1 lam2 b d (Ici 0) V K) (ht₁ : 0 ≤ t₁)
    (hesc : (V t₁, K t₁) ∈ escapeOpen lam2 b d) :
    Tendsto (fun t ↦ (V t, K t)) atTop (atTop ×ˢ atTop) := by
  let Vc : ℝ := criticalVolume lam2 b d
  let α : ℝ := -lam1
  have hα : 0 < α := neg_pos.mpr hlam1
  obtain ⟨_, hKV₁, hVc₁⟩ := hesc
  have hKV_all : ∀ t ≥ t₁, K t < V t := by
    intro t ht
    by_contra hnot; push Not at hnot
    have hsub : Icc t₁ t ⊆ Ici 0 := fun _ hs ↦ ht₁.trans hs.1
    obtain ⟨hV_cont, hK_cont⟩ := sol_continuousOn_Ici hsol
    have hcont : ContinuousOn (fun s ↦ K s - V s) (Icc t₁ t) :=
      (hK_cont.mono hsub).sub (hV_cont.mono hsub)
    obtain ⟨tstar, htstar, heq0, hneg_before⟩ :=
      exists_first_zero_Ioc hcont ht (sub_neg.mpr hKV₁) (sub_nonneg.mpr hnot)
    have hts_pos : 0 < tstar := lt_of_le_of_lt ht₁ htstar.1
    have hVt₁_lt : V t₁ < V tstar := by
      obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope V
        (fun s ↦ untreatedTumorRHS lam1 (V s) (K s)) htstar.1
        (hV_cont.mono fun s hs ↦ ht₁.trans hs.1)
        (fun s hs ↦ (sol_hasDerivAt_of_pos hsol (lt_of_le_of_lt ht₁ hs.1)).1)
      have hξ0 : 0 ≤ ξ := ht₁.trans hξ.1.le
      have hKV_ξ : K ξ < V ξ := sub_neg.mp (hneg_before ξ ⟨hξ.1.le, hξ.2⟩)
      have hpos : 0 < untreatedTumorRHS lam1 (V ξ) (K ξ) := by
        rw [untreatedTumorRHS_def, show -lam1 * V ξ * Real.log (V ξ / K ξ) =
          α * V ξ * Real.log (V ξ / K ξ) by ring]
        exact mul_pos (mul_pos hα (hsol ξ hξ0).1)
          (Real.log_pos ((one_lt_div (hsol ξ hξ0).2.1).mpr hKV_ξ))
      rw [hξ_eq, div_pos_iff] at hpos
      rcases hpos with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith [htstar.1]
    have hVc_ts : Vc < V tstar := hVc₁.trans hVt₁_lt
    have heq_ts : K tstar = V tstar := sub_eq_zero.mp heq0
    obtain ⟨hVd_ts, hKd_ts⟩ := sol_hasDerivAt_of_pos hsol hts_pos
    have hV'_ts : untreatedTumorRHS lam1 (V tstar) (K tstar) = 0 := by
      rw [untreatedTumorRHS_def, heq_ts, div_self (hsol tstar hts_pos.le).1.ne',
        Real.log_one, mul_zero]
    have hK'_ts : untreatedVasculatureRHS lam2 b d (V tstar) (K tstar) < 0 := by
      have hVts_pos : 0 < V tstar := (hsol tstar hts_pos.le).1
      rw [untreatedVasculatureRHS_eq_mul_sub_nullcline hlam2 hd hVts_pos, heq_ts]
      exact mul_neg_of_pos_of_neg
        (add_pos_of_nonneg_of_pos hlam2 (mul_pos hd (rpow_pos_of_pos hVts_pos _)))
        (sub_neg.mpr ((vasculatureNullcline_lt_self_iff hlam2 hd hVts_pos).mpr (Or.inr hVc_ts)))
    have hnn := deriv_nonneg_of_le_left htstar.1 (hKd_ts.sub hVd_ts) fun s hs ↦ by
      have h1 : K s - V s < 0 := hneg_before s ⟨hs.1.le, hs.2⟩
      change K s - V s ≤ K tstar - V tstar; linarith
    linarith
  have hV_ge : ∀ t ≥ t₁, V t₁ ≤ V t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · exact le_rfl
    · obtain ⟨hV_cont, _⟩ := sol_continuousOn_Ici hsol
      obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope V
        (fun s ↦ untreatedTumorRHS lam1 (V s) (K s)) hlt
        (hV_cont.mono fun s hs ↦ ht₁.trans hs.1)
        (fun s hs ↦ (sol_hasDerivAt_of_pos hsol (lt_of_le_of_lt ht₁ hs.1)).1)
      have hξ0 : 0 ≤ ξ := ht₁.trans hξ.1.le
      have hpos : 0 < untreatedTumorRHS lam1 (V ξ) (K ξ) := by
        rw [untreatedTumorRHS_def, show -lam1 * V ξ * Real.log (V ξ / K ξ) =
          α * V ξ * Real.log (V ξ / K ξ) by ring]
        exact mul_pos (mul_pos hα (hsol ξ hξ0).1)
          (Real.log_pos ((one_lt_div (hsol ξ hξ0).2.1).mpr (hKV_all ξ hξ.1.le)))
      rw [hξ_eq, div_pos_iff] at hpos
      rcases hpos with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith
  rcases theorem2_untreated_neg_lam1_gt_trichotomy hlam1 hlam2 hb hd hbl hsol with
    h0 | hinf | hVc_lim
  · exfalso
    have hVt₁_le : V t₁ ≤ 0 := ge_of_tendsto h0 ((eventually_ge_atTop t₁).mono hV_ge)
    linarith [(hsol t₁ ht₁).1]
  · exact hinf
  · exfalso
    have hV_lim : Tendsto V atTop (𝓝 Vc) := (continuous_fst.tendsto _).comp hVc_lim
    have hVt₁_le : V t₁ ≤ Vc := ge_of_tendsto hV_lim ((eventually_ge_atTop t₁).mono hV_ge)
    linarith

private lemma exists_mem_escapeOpen_of_tendsto_atTop {lam1 lam2 b d : ℝ} {V K : ℝ → ℝ}
    (hlam1 : lam1 < 0) (hsol : IsUntreatedSolOn lam1 lam2 b d (Ici 0) V K)
    (hlim : Tendsto (fun t ↦ (V t, K t)) atTop (atTop ×ˢ atTop)) :
    ∃ t₁ ≥ (0 : ℝ), (V t₁, K t₁) ∈ escapeOpen lam2 b d := by
  have hV_atTop : Tendsto V atTop atTop := tendsto_fst.comp hlim
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (tendsto_atTop.mp hV_atTop (criticalVolume lam2 b d + 1))
  let T : ℝ := max T₀ 0
  have hT_nn : 0 ≤ T := le_max_right T₀ 0
  by_contra hnot; push Not at hnot
  have hVK : ∀ t ≥ T, V t ≤ K t := fun t ht ↦ by
    have hVc_lt : criticalVolume lam2 b d < V t := by linarith [hT₀ t ((le_max_left _ _).trans ht)]
    by_contra hlt; push Not at hlt
    exact hnot t (hT_nn.trans ht) ⟨(hsol t (hT_nn.trans ht)).2.1, hlt, hVc_lt⟩
  have hV_le : ∀ t ≥ T, V t ≤ V T := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · exact le_rfl
    · obtain ⟨hV_cont, _⟩ := sol_continuousOn_Ici hsol
      obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope V
        (fun s ↦ untreatedTumorRHS lam1 (V s) (K s)) hlt
        (hV_cont.mono fun s hs ↦ hT_nn.trans hs.1)
        (fun s hs ↦ (sol_hasDerivAt_of_pos hsol (lt_of_le_of_lt hT_nn hs.1)).1)
      have hξ0 : 0 ≤ ξ := hT_nn.trans hξ.1.le
      have hnonpos : untreatedTumorRHS lam1 (V ξ) (K ξ) ≤ 0 := by
        rw [untreatedTumorRHS_def, show -lam1 * V ξ * Real.log (V ξ / K ξ) =
          (-lam1) * V ξ * Real.log (V ξ / K ξ) by ring]
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (neg_pos.mpr hlam1).le (hsol ξ hξ0).1.le)
          (Real.log_nonpos (div_nonneg (hsol ξ hξ0).1.le (hsol ξ hξ0).2.1.le)
            ((div_le_one (hsol ξ hξ0).2.1).mpr (hVK ξ hξ.1.le)))
      rw [hξ_eq, div_nonpos_iff] at hnonpos
      rcases hnonpos with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith
  obtain ⟨t, ht_ge, ht_gt⟩ :=
    (eventually_ge_atTop T |>.and (tendsto_atTop.mp hV_atTop (V T + 1))).exists
  linarith [hV_le t ht_ge]

private lemma exists_diag_enters_escapeOpen {lam1 lam2 b d V0 : ℝ} {V K : ℝ → ℝ}
    (hlam2 : 0 ≤ lam2) (hd : 0 < d) (hVc_lt : criticalVolume lam2 b d < V0)
    (hV0 : V 0 = V0) (hK0 : K 0 = V0) (hsol : IsUntreatedSolOn lam1 lam2 b d (Ici 0) V K) :
    ∃ t₁ > (0 : ℝ), (V t₁, K t₁) ∈ escapeOpen lam2 b d := by
  have hV0_pos : 0 < V0 := by rw [← hV0]; exact (hsol 0 le_rfl).1
  have hnull_lt : vasculatureNullcline lam2 b d V0 < V0 :=
    (vasculatureNullcline_lt_self_iff hlam2 hd hV0_pos).mpr (Or.inr hVc_lt)
  have hV'_zero : untreatedTumorRHS lam1 (V 0) (K 0) = 0 := by
    rw [untreatedTumorRHS_def, hV0, hK0, div_self hV0_pos.ne', Real.log_one, mul_zero]
  have hK'_neg : untreatedVasculatureRHS lam2 b d (V 0) (K 0) < 0 := by
    rw [hV0, hK0, untreatedVasculatureRHS_eq_mul_sub_nullcline hlam2 hd hV0_pos]
    exact mul_neg_of_pos_of_neg
      (add_pos_of_nonneg_of_pos hlam2 (mul_pos hd (rpow_pos_of_pos hV0_pos _)))
      (sub_neg.mpr hnull_lt)
  have hev_lt : ∀ᶠ t in 𝓝[>] 0, K t - V t < 0 :=
    eventually_lt_of_hasDerivWithinAt_Ici_neg (by linarith)
      ((hsol 0 le_rfl).2.2.2.sub (hsol 0 le_rfl).2.2.1) (by linarith)
  have hev_Vc : ∀ᶠ t in 𝓝[>] 0, criticalVolume lam2 b d < V t :=
    ((hsol 0 le_rfl).2.2.1.continuousWithinAt.mono (Ioi_subset_Ici_self)).eventually
      (Ioi_mem_nhds (by linarith : criticalVolume lam2 b d < V 0))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (hev_lt.and hev_Vc))
  let t₁ : ℝ := δ / 2
  have ht₁_pos : 0 < t₁ := half_pos hδ
  have hdist : dist t₁ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht₁_pos]; dsimp [t₁]; linarith
  obtain ⟨hKV₁, hVc₁⟩ := hball hdist ht₁_pos
  exact ⟨t₁, ht₁_pos, (hsol t₁ ht₁_pos.le).2.1, by linarith, hVc₁⟩

private lemma large_K0_tendsto_zero {lam1 lam2 b d : ℝ}
    (hlam1 : lam1 < 0) (hlam2 : 0 ≤ lam2) (hb : 0 < b) (hd : 0 < d) (hbl : lam2 < b) :
    let V0 := criticalVolume lam2 b d + 1
    ∃ K0 > V0, ∀ V K : ℝ → ℝ, V 0 = V0 → K 0 = K0 →
      IsUntreatedSolOn lam1 lam2 b d (Ici 0) V K → Tendsto V atTop (𝓝 0) := by
  intro V0
  let Vc : ℝ := criticalVolume lam2 b d
  have hVc_pos : 0 < Vc := criticalVolume_pos hbl hd
  have hV0_pos : 0 < V0 := by dsimp [V0]; linarith
  let α : ℝ := -lam1
  have hα : 0 < α := neg_pos.mpr hlam1
  let cV : ℝ := α * Real.log 2
  have hcV : 0 < cV := mul_pos hα (Real.log_pos (by norm_num))
  let T : ℝ := (Real.log (V0 / Vc) + 1) / cV
  have hlog_pos : 0 < Real.log (V0 / Vc) :=
    Real.log_pos ((one_lt_div hVc_pos).mpr (by dsimp [V0]; linarith))
  have hT_pos : 0 < T := div_pos (by linarith) hcV
  have hcVT : Real.log (V0 / Vc) < cV * T := by
    dsimp [T]; rw [mul_div_cancel₀ _ hcV.ne']; linarith
  have hV0_exp : V0 * Real.exp (-cV * T) < Vc := by
    have h1 : Real.exp (-cV * T) < Vc / V0 := by
      have h2 : -cV * T < Real.log (Vc / V0) := by
        rw [Real.log_div hVc_pos.ne' hV0_pos.ne', Real.log_div hV0_pos.ne' hVc_pos.ne'] at *
        linarith
      simpa only [Real.exp_log (div_pos hVc_pos hV0_pos)] using Real.exp_lt_exp.mpr h2
    calc V0 * Real.exp (-cV * T) < V0 * (Vc / V0) := mul_lt_mul_of_pos_left h1 hV0_pos
      _ = Vc := mul_div_cancel₀ Vc hV0_pos.ne'
  let cK : ℝ := lam2 + d * V0 ^ ((2 : ℝ) / 3)
  have hcK : 0 < cK := add_pos_of_nonneg_of_pos hlam2 (mul_pos hd (rpow_pos_of_pos hV0_pos _))
  let K0 : ℝ := max (2 * V0 * Real.exp (cK * T)) V0 + 1
  refine ⟨K0, by dsimp [K0]; linarith [le_max_right (2 * V0 * Real.exp (cK * T)) V0],
    fun V K hV0 hK0 hsol ↦ ?_⟩
  have hK0_gt_exp : 2 * V0 * Real.exp (cK * T) < K0 := by
    dsimp [K0]; linarith [le_max_left (2 * V0 * Real.exp (cK * T)) V0]
  have hK0_gt_2V0 : 2 * V0 < K0 := by
    have h1 : 1 ≤ Real.exp (cK * T) := Real.one_le_exp (mul_nonneg hcK.le hT_pos.le)
    nlinarith
  have hbox : ∀ t ∈ Icc 0 T, V t < (3 / 2 : ℝ) * V0 ∧ 2 * V0 < K t := by
    by_contra hnot; push Not at hnot
    obtain ⟨tbad, htbad, hge⟩ := hnot
    obtain ⟨hV_cont, hK_cont⟩ := sol_continuousOn_Ici hsol
    have hsub : Icc 0 tbad ⊆ Ici 0 := fun _ hs ↦ hs.1
    have hφ_cont : ContinuousOn (fun s ↦ max (V s - (3 / 2 : ℝ) * V0) (2 * V0 - K s))
        (Icc 0 tbad) :=
      ((hV_cont.mono hsub).sub continuousOn_const).sup
        (continuousOn_const.sub (hK_cont.mono hsub))
    have hφ0 : max (V 0 - (3 / 2 : ℝ) * V0) (2 * V0 - K 0) < 0 := by
      rw [hV0, hK0]; exact max_lt (by linarith) (by linarith)
    have hφ_bad : 0 ≤ max (V tbad - (3 / 2 : ℝ) * V0) (2 * V0 - K tbad) := by
      rcases le_or_gt ((3 / 2 : ℝ) * V0) (V tbad) with h1 | h1
      · exact le_trans (sub_nonneg.mpr h1) (le_max_left _ _)
      · exact le_trans (sub_nonneg.mpr (hge h1)) (le_max_right _ _)
    obtain ⟨tstar, htstar, hts_eq, hlt_before⟩ :=
      exists_first_zero_Ioc hφ_cont htbad.1 hφ0 hφ_bad
    have hts_le_T : tstar ≤ T := htstar.2.trans htbad.2
    have hVK_before : ∀ s ∈ Ico 0 tstar, V s < K s := fun s hs ↦ by
      have hs_lt := hlt_before s hs
      have h1 : V s - (3 / 2 : ℝ) * V0 < 0 := lt_of_le_of_lt (le_max_left _ _) hs_lt
      have h2 : 2 * V0 - K s < 0 := lt_of_le_of_lt (le_max_right _ _) hs_lt
      linarith
    have hV_le_ts : ∀ s ∈ Icc 0 tstar, V s ≤ V0 := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.1 with rfl | h0s
      · exact hV0.le
      · obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope V
          (fun r ↦ untreatedTumorRHS lam1 (V r) (K r)) h0s
          (hV_cont.mono fun r hr ↦ hr.1) (fun r hr ↦ (sol_hasDerivAt_of_pos hsol hr.1).1)
        have hneg : untreatedTumorRHS lam1 (V ξ) (K ξ) < 0 := by
          rw [untreatedTumorRHS_def, show -lam1 * V ξ * Real.log (V ξ / K ξ) =
            α * V ξ * Real.log (V ξ / K ξ) by ring]
          exact mul_neg_of_pos_of_neg (mul_pos hα (hsol ξ hξ.1.le).1)
            (Real.log_neg (div_pos (hsol ξ hξ.1.le).1 (hsol ξ hξ.1.le).2.1)
              ((div_lt_one (hsol ξ hξ.1.le).2.1).mpr
                (hVK_before ξ ⟨hξ.1.le, hξ.2.trans_le hs.2⟩)))
        rw [hξ_eq, div_neg_iff] at hneg
        rcases hneg with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith
    rcases max_choice (V tstar - (3 / 2 : ℝ) * V0) (2 * V0 - K tstar) with h1 | h2
    · have hVts_le : V tstar ≤ V0 := hV_le_ts tstar ⟨htstar.1.le, le_rfl⟩
      linarith [hts_eq]
    · have hKts_eq : K tstar = 2 * V0 := by linarith [hts_eq]
      let g : ℝ → ℝ := fun s ↦ K s * Real.exp (cK * s)
      have hg_cont : ContinuousOn g (Icc 0 tstar) :=
        ContinuousOn.mul (hK_cont.mono fun s hs ↦ hs.1)
          (continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      have hg_deriv : ∀ s ∈ Ioo 0 tstar,
          HasDerivAt g ((untreatedVasculatureRHS lam2 b d (V s) (K s) + cK * K s) *
            Real.exp (cK * s)) s := fun s hs ↦ by
        have hd_e : HasDerivAt (fun r ↦ Real.exp (cK * r)) (cK * Real.exp (cK * s)) s :=
          ((hasDerivAt_id' s).const_mul cK).exp.congr_deriv (by simp only [mul_one]; ring)
        exact ((sol_hasDerivAt_of_pos hsol hs.1).2.mul hd_e).congr_deriv (by ring)
      obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope g _ htstar.1 hg_cont hg_deriv
      have hξ_ge : 0 ≤ (untreatedVasculatureRHS lam2 b d (V ξ) (K ξ) + cK * K ξ) *
          Real.exp (cK * ξ) := by
        have hVξ_le : V ξ ≤ V0 := hV_le_ts ξ (Ioo_subset_Icc_self hξ)
        have hpow : V ξ ^ ((2 : ℝ) / 3) ≤ V0 ^ ((2 : ℝ) / 3) :=
          rpow_le_rpow (hsol ξ hξ.1.le).1.le hVξ_le (by norm_num)
        have hRHS : 0 ≤ untreatedVasculatureRHS lam2 b d (V ξ) (K ξ) + cK * K ξ := by
          rw [untreatedVasculatureRHS_def]; dsimp [cK]
          nlinarith [mul_pos hb (hsol ξ hξ.1.le).1, mul_pos hd (hsol ξ hξ.1.le).2.1]
        exact mul_nonneg hRHS (Real.exp_pos _).le
      have hg0_le : g 0 ≤ g tstar := by
        rw [hξ_eq, div_nonneg_iff] at hξ_ge
        rcases hξ_ge with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith [htstar.1]
      dsimp [g] at hg0_le
      rw [mul_zero, Real.exp_zero, mul_one, hK0, hKts_eq] at hg0_le
      have hexp_le : Real.exp (cK * tstar) ≤ Real.exp (cK * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hts_le_T hcK.le)
      linarith [mul_le_mul_of_nonneg_left hexp_le (by linarith : 0 ≤ 2 * V0)]
  have hV_le_T : ∀ t ∈ Icc 0 T, V t ≤ V0 := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | h0t
    · exact hV0.le
    · obtain ⟨hV_cont, _⟩ := sol_continuousOn_Ici hsol
      obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope V
        (fun s ↦ untreatedTumorRHS lam1 (V s) (K s)) h0t
        (hV_cont.mono fun s hs ↦ hs.1) (fun s hs ↦ (sol_hasDerivAt_of_pos hsol hs.1).1)
      have hVK_ξ : V ξ < K ξ := by
        have h1 := hbox ξ ⟨hξ.1.le, hξ.2.le.trans ht.2⟩; linarith
      have hneg : untreatedTumorRHS lam1 (V ξ) (K ξ) < 0 := by
        rw [untreatedTumorRHS_def, show -lam1 * V ξ * Real.log (V ξ / K ξ) =
          α * V ξ * Real.log (V ξ / K ξ) by ring]
        exact mul_neg_of_pos_of_neg (mul_pos hα (hsol ξ hξ.1.le).1)
          (Real.log_neg (div_pos (hsol ξ hξ.1.le).1 (hsol ξ hξ.1.le).2.1)
            ((div_lt_one (hsol ξ hξ.1.le).2.1).mpr hVK_ξ))
      rw [hξ_eq, div_neg_iff] at hneg
      rcases hneg with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith
  let u : ℝ → ℝ := fun s ↦ V s * Real.exp (cV * s)
  obtain ⟨hV_cont, _⟩ := sol_continuousOn_Ici hsol
  have hu_cont : ContinuousOn u (Icc 0 T) :=
    ContinuousOn.mul (hV_cont.mono fun s hs ↦ hs.1)
      (continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hu_deriv : ∀ s ∈ Ioo 0 T,
      HasDerivAt u ((untreatedTumorRHS lam1 (V s) (K s) + cV * V s) *
        Real.exp (cV * s)) s := fun s hs ↦ by
    have hd_e : HasDerivAt (fun r ↦ Real.exp (cV * r)) (cV * Real.exp (cV * s)) s :=
      ((hasDerivAt_id' s).const_mul cV).exp.congr_deriv (by simp only [mul_one]; ring)
    exact ((sol_hasDerivAt_of_pos hsol hs.1).1.mul hd_e).congr_deriv (by ring)
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope u _ hT_pos hu_cont hu_deriv
  have hξ_le : (untreatedTumorRHS lam1 (V ξ) (K ξ) + cV * V ξ) * Real.exp (cV * ξ) ≤ 0 := by
    have hVξ_le : V ξ ≤ V0 := hV_le_T ξ (Ioo_subset_Icc_self hξ)
    have hKξ_gt : 2 * V0 < K ξ := (hbox ξ (Ioo_subset_Icc_self hξ)).2
    have hdiv_le : V ξ / K ξ ≤ 1 / 2 := by
      have hKξ_pos : 0 < K ξ := (hsol ξ hξ.1.le).2.1
      rw [div_le_div_iff₀ hKξ_pos two_pos]
      linarith
    have hlog_le : Real.log (V ξ / K ξ) ≤ -Real.log 2 := by
      calc Real.log (V ξ / K ξ) ≤ Real.log (1 / 2) :=
            Real.log_le_log (div_pos (hsol ξ hξ.1.le).1 (hsol ξ hξ.1.le).2.1) hdiv_le
        _ = -Real.log 2 := by rw [one_div, Real.log_inv]
    have hRHS : untreatedTumorRHS lam1 (V ξ) (K ξ) + cV * V ξ ≤ 0 := by
      rw [untreatedTumorRHS_def, show -lam1 * V ξ * Real.log (V ξ / K ξ) + cV * V ξ =
        α * V ξ * (Real.log (V ξ / K ξ) + Real.log 2) by dsimp [cV, α]; ring]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hα.le (hsol ξ hξ.1.le).1.le) (by linarith)
    exact mul_nonpos_of_nonpos_of_nonneg hRHS (Real.exp_pos _).le
  have huT_le : u T ≤ u 0 := by
    rw [hξ_eq, div_nonpos_iff] at hξ_le
    rcases hξ_le with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith [hT_pos]
  dsimp [u] at huT_le
  rw [mul_zero, Real.exp_zero, mul_one, hV0] at huT_le
  have hVT_lt_Vc : V T < Vc := by
    have h1 := mul_le_mul_of_nonneg_right huT_le (Real.exp_pos (-cV * T)).le
    rw [mul_assoc, ← Real.exp_add, show cV * T + -cV * T = 0 by ring, Real.exp_zero,
      mul_one] at h1
    linarith
  have hVT_lt_KT : V T < K T := by
    have hT_box := hbox T ⟨hT_pos.le, le_rfl⟩; linarith
  exact tendsto_zero_of_lt_K_lt_Vc hlam1 hlam2 hb hd hbl hsol hT_pos.le hVT_lt_KT hVT_lt_Vc

/-- **Existence of a saddle separatrix trajectory (`b > λ₂`)**: for any `λ₁ < 0`, `λ₂ ≥ 0`,
`b, d > 0` with `b > λ₂`, there exists an off-equilibrium positive initial state
`(V₀, K₀) ≠ (V_c, V_c)` such that every global forward solution starting at `(V₀, K₀)` converges
to `(V_c, V_c)` and neither collapses (`V(t) → 0`) nor escapes (`(V(t), K(t)) → (+∞, +∞)`). -/
theorem exists_saddle_separatrix_point {lam1 lam2 b d : ℝ}
    (hlam1 : lam1 < 0) (hlam2 : 0 ≤ lam2) (hb : 0 < b) (hd : 0 < d) (hbl : lam2 < b) :
    ∃ V0 K0 : ℝ, 0 < V0 ∧ 0 < K0 ∧
      (V0, K0) ≠ (criticalVolume lam2 b d, criticalVolume lam2 b d) ∧
      ∀ V K : ℝ → ℝ, V 0 = V0 → K 0 = K0 → IsUntreatedSolOn lam1 lam2 b d (Ici 0) V K →
        Tendsto (fun t ↦ (V t, K t)) atTop
          (𝓝 (criticalVolume lam2 b d, criticalVolume lam2 b d)) ∧
        ¬ Tendsto V atTop (𝓝 0) ∧
        ¬ Tendsto (fun t ↦ (V t, K t)) atTop (atTop ×ˢ atTop) := by
  let Vc : ℝ := criticalVolume lam2 b d
  let V0 : ℝ := Vc + 1
  have hVc_pos : 0 < Vc := criticalVolume_pos hbl hd
  have hV0_pos : 0 < V0 := by dsimp [V0]; linarith
  have hVc_lt : Vc < V0 := by dsimp [V0]; linarith
  let S0 : Set ℝ := {K0 : ℝ | V0 < K0 ∧ ∃ V K : ℝ → ℝ, V 0 = V0 ∧ K 0 = K0 ∧
    IsUntreatedSolOn lam1 lam2 b d (Ici 0) V K ∧ Tendsto V atTop (𝓝 0)}
  let Sinf : Set ℝ := {K0 : ℝ | V0 < K0 ∧ ∃ V K : ℝ → ℝ, V 0 = V0 ∧ K 0 = K0 ∧
    IsUntreatedSolOn lam1 lam2 b d (Ici 0) V K ∧
    Tendsto (fun t ↦ (V t, K t)) atTop (atTop ×ˢ atTop)}
  have hS0_open : IsOpen S0 := by
    rw [Metric.isOpen_iff]
    rintro K0 ⟨hK0_gt, V, K, hV_init, hK_init, hsol, hV_lim⟩
    obtain ⟨t₁, ht₁, hVK₁, hVc₁⟩ :=
      exists_lt_K_lt_Vc_of_tendsto_zero hlam1 hbl hd hsol hV_lim
    let W : Set (ℝ × ℝ) := {p | p.1 < p.2 ∧ p.1 < Vc}
    have hW_open : IsOpen W :=
      (isOpen_lt continuous_fst continuous_snd).inter (isOpen_lt continuous_fst continuous_const)
    obtain ⟨δ, hδ, hcont⟩ := untreatedField_continuous_dependence ht₁ hV_init hK_init hsol hW_open
      ⟨hVK₁, hVc₁⟩
    refine ⟨min δ (K0 - V0), lt_min hδ (sub_pos.mpr hK0_gt), fun K0' hball ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hball
    have hK0'_gt : V0 < K0' := by
      linarith [(abs_lt.mp (lt_of_lt_of_le hball (min_le_right _ _))).1]
    obtain ⟨V', K', hV'0, hK'0, hsol', -, -, -, -⟩ :=
      existsUnique_global_untreated_neg_lam1 hlam1 hlam2 hb hd hV0_pos (hV0_pos.trans hK0'_gt)
    have hW_mem' := hcont V0 K0' hV0_pos (hV0_pos.trans hK0'_gt)
      (by simpa [sub_self, abs_zero] using hδ) (lt_of_lt_of_le hball (min_le_left _ _))
      V' K' hV'0 hK'0 hsol'
    exact ⟨hK0'_gt, V', K', hV'0, hK'0, hsol',
      tendsto_zero_of_lt_K_lt_Vc hlam1 hlam2 hb hd hbl hsol' ht₁ hW_mem'.1 hW_mem'.2⟩
  have hSinf_open : IsOpen Sinf := by
    rw [Metric.isOpen_iff]
    rintro K0 ⟨hK0_gt, V, K, hV_init, hK_init, hsol, hVK_lim⟩
    obtain ⟨t₁, ht₁, hmem₁⟩ := exists_mem_escapeOpen_of_tendsto_atTop hlam1 hsol hVK_lim
    obtain ⟨δ, hδ, hcont⟩ := untreatedField_continuous_dependence ht₁ hV_init hK_init hsol
      (isOpen_escapeOpen lam2 b d) hmem₁
    refine ⟨min δ (K0 - V0), lt_min hδ (sub_pos.mpr hK0_gt), fun K0' hball ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hball
    have hK0'_gt : V0 < K0' := by
      linarith [(abs_lt.mp (lt_of_lt_of_le hball (min_le_right _ _))).1]
    obtain ⟨V', K', hV'0, hK'0, hsol', -, -, -, -⟩ :=
      existsUnique_global_untreated_neg_lam1 hlam1 hlam2 hb hd hV0_pos (hV0_pos.trans hK0'_gt)
    have hmem' := hcont V0 K0' hV0_pos (hV0_pos.trans hK0'_gt)
      (by simpa [sub_self, abs_zero] using hδ) (lt_of_lt_of_le hball (min_le_left _ _))
      V' K' hV'0 hK'0 hsol'
    exact ⟨hK0'_gt, V', K', hV'0, hK'0, hsol',
      tendsto_atTop_of_mem_escapeOpen hlam1 hlam2 hb hd hbl hsol' ht₁ hmem'⟩
  have hdisj : Disjoint S0 Sinf := by
    rw [Set.disjoint_left]
    rintro K0 ⟨_, V₁, K₁, hV1, hK1, hsol1, hlim1⟩ ⟨_, V₂, K₂, hV2, hK2, hsol2, hlim2⟩
    obtain ⟨heqV, _⟩ := untreated_eqOn_Ici hsol1 hsol2 (hV1.trans hV2.symm) (hK1.trans hK2.symm)
    have hV2_lim0 : Tendsto V₂ atTop (𝓝 0) :=
      hlim1.congr' ((eventually_ge_atTop 0).mono fun t ht ↦ heqV ht)
    have hV2_limTop : Tendsto V₂ atTop atTop := tendsto_fst.comp hlim2
    obtain ⟨t, ht1, ht2⟩ := (hV2_lim0.eventually (Iio_mem_nhds one_pos) |>.and
      (tendsto_atTop.mp hV2_limTop 1)).exists
    linarith [ht1, ht2]
  have hS0_ne : (Ioi V0 ∩ S0).Nonempty := by
    obtain ⟨K0, hK0, hlim0⟩ := large_K0_tendsto_zero hlam1 hlam2 hb hd hbl
    obtain ⟨V, K, hV0_eq, hK0_eq, hsol, -, -, -, -⟩ :=
      existsUnique_global_untreated_neg_lam1 hlam1 hlam2 hb hd hV0_pos (hV0_pos.trans hK0)
    exact ⟨K0, hK0, hK0, V, K, hV0_eq, hK0_eq, hsol, hlim0 V K hV0_eq hK0_eq hsol⟩
  have hSinf_ne : (Ioi V0 ∩ Sinf).Nonempty := by
    obtain ⟨Veq, Keq, hVeq0, hKeq0, hsol_eq, -, -, -, -⟩ :=
      existsUnique_global_untreated_neg_lam1 hlam1 hlam2 hb hd hV0_pos hV0_pos
    obtain ⟨t₁, ht₁, hmem₁⟩ :=
      exists_diag_enters_escapeOpen hlam2 hd hVc_lt hVeq0 hKeq0 hsol_eq
    obtain ⟨δ, hδ, hcont⟩ := untreatedField_continuous_dependence ht₁.le hVeq0 hKeq0 hsol_eq
      (isOpen_escapeOpen lam2 b d) hmem₁
    let K0 : ℝ := V0 + δ / 2
    have hK0_gt : V0 < K0 := by dsimp [K0]; linarith
    obtain ⟨V, K, hV0_eq, hK0_eq, hsol, -, -, -, -⟩ :=
      existsUnique_global_untreated_neg_lam1 hlam1 hlam2 hb hd hV0_pos (hV0_pos.trans hK0_gt)
    have hmem' := hcont V0 K0 hV0_pos (hV0_pos.trans hK0_gt)
      (by simpa [sub_self, abs_zero] using hδ)
      (by dsimp [K0]; rw [add_sub_cancel_left, abs_of_pos (half_pos hδ)]; linarith)
      V K hV0_eq hK0_eq hsol
    exact ⟨K0, hK0_gt, hK0_gt, V, K, hV0_eq, hK0_eq, hsol,
      tendsto_atTop_of_mem_escapeOpen hlam1 hlam2 hb hd hbl hsol ht₁.le hmem'⟩
  have hnot_cov : ¬ Ioi V0 ⊆ S0 ∪ Sinf := fun hcov ↦ by
    have hsub : Ioi V0 ⊆ S0 :=
      isPreconnected_Ioi.subset_left_of_subset_union hS0_open hSinf_open hdisj hcov hS0_ne
    obtain ⟨K0, hK0_mem, hK0_inf⟩ := hSinf_ne
    exact Set.disjoint_left.mp hdisj (hsub hK0_mem) hK0_inf
  rw [Set.not_subset] at hnot_cov
  obtain ⟨K0, hK0_gt, hK0_not⟩ := hnot_cov
  have hK0_pos : 0 < K0 := hV0_pos.trans hK0_gt
  have hnot_S0 : K0 ∉ S0 := fun h ↦ hK0_not (Or.inl h)
  have hnot_Sinf : K0 ∉ Sinf := fun h ↦ hK0_not (Or.inr h)
  refine ⟨V0, K0, hV0_pos, hK0_pos, ?_, fun V K hV_eq hK_eq hsol ↦ ?_⟩
  · intro heq
    have := congrArg Prod.fst heq
    dsimp [V0] at this; linarith
  · have hn0 : ¬ Tendsto V atTop (𝓝 0) := fun h0 ↦ hnot_S0 ⟨hK0_gt, V, K, hV_eq, hK_eq, hsol, h0⟩
    have hninf : ¬ Tendsto (fun t ↦ (V t, K t)) atTop (atTop ×ˢ atTop) :=
      fun hinf ↦ hnot_Sinf ⟨hK0_gt, V, K, hV_eq, hK_eq, hsol, hinf⟩
    rcases theorem2_untreated_neg_lam1_gt_trichotomy hlam1 hlam2 hb hd hbl hsol with
      h0 | hinf | hVc_lim
    · exact absurd h0 hn0
    · exact absurd hinf hninf
    · exact ⟨hVc_lim, hn0, hninf⟩

/-- **Refutation of the strict two-way dichotomy for `b > λ₂`**: the universally quantified
statement that every off-equilibrium positive solution satisfies `V(t) → 0` or
`(V(t), K(t)) → (+∞, +∞)` is false. -/
theorem theorem2_gt_strict_dichotomy_false :
    ¬ (∀ lam1 lam2 b d V0 K0 : ℝ,
      lam1 < 0 → 0 ≤ lam2 → 0 < b → 0 < d → 0 < V0 → 0 < K0 →
      (lam2 < b → (V0, K0) ≠ (criticalVolume lam2 b d, criticalVolume lam2 b d)) →
      ∀ V K : ℝ → ℝ, V 0 = V0 → K 0 = K0 → IsUntreatedSolOn lam1 lam2 b d (Ici 0) V K →
        Tendsto V atTop (𝓝 0) ∨ Tendsto (fun t ↦ (V t, K t)) atTop (atTop ×ˢ atTop)) := by
  intro hall
  obtain ⟨V0, K0, hV0, hK0, hneq, hsep⟩ := exists_saddle_separatrix_point
    (lam1 := -2) (lam2 := 0) (b := 1) (d := 1) (by norm_num) le_rfl one_pos one_pos zero_lt_one
  obtain ⟨V, K, hV_eq, hK_eq, hsol, -, -, -, -⟩ := existsUnique_global_untreated_neg_lam1
    (lam1 := -2) (lam2 := 0) (b := 1) (d := 1) (by norm_num) le_rfl one_pos one_pos hV0 hK0
  obtain ⟨-, hn0, hninf⟩ := hsep V K hV_eq hK_eq hsol
  rcases hall (-2) 0 1 1 V0 K0 (by norm_num) le_rfl one_pos one_pos hV0 hK0 (fun _ ↦ hneq)
      V K hV_eq hK_eq hsol with h0 | hinf
  · exact hn0 h0
  · exact hninf hinf

/-- **Concrete refutation at `(λ₁, λ₂, b, d) = (-2, 0, 1, 1)`**: exhibits an explicit
off-equilibrium positive initial state `(V₀, K₀) ≠ (V_c, V_c)` and global solution failing the
strict two-way dichotomy. -/
theorem theorem2_gt_strict_dichotomy_false_concrete :
    ∃ V0 K0 : ℝ, 0 < V0 ∧ 0 < K0 ∧
      (V0, K0) ≠ (criticalVolume 0 1 1, criticalVolume 0 1 1) ∧
      ∃ V K : ℝ → ℝ, V 0 = V0 ∧ K 0 = K0 ∧
        IsUntreatedSolOn (-2) 0 1 1 (Ici 0) V K ∧
        ¬ (Tendsto V atTop (𝓝 0) ∨ Tendsto (fun t ↦ (V t, K t)) atTop (atTop ×ˢ atTop)) := by
  obtain ⟨V0, K0, hV0, hK0, hneq, hsep⟩ := exists_saddle_separatrix_point
    (lam1 := -2) (lam2 := 0) (b := 1) (d := 1) (by norm_num) le_rfl one_pos one_pos zero_lt_one
  obtain ⟨V, K, hV_eq, hK_eq, hsol, -, -, -, -⟩ := existsUnique_global_untreated_neg_lam1
    (lam1 := -2) (lam2 := 0) (b := 1) (d := 1) (by norm_num) le_rfl one_pos one_pos hV0 hK0
  obtain ⟨-, hn0, hninf⟩ := hsep V K hV_eq hK_eq hsol
  exact ⟨V0, K0, hV0, hK0, hneq, V, K, hV_eq, hK_eq, hsol, fun h ↦ h.elim hn0 hninf⟩

/-- **Refutation of the Section 2 supercritical strict dichotomy (`E_c > 1`, `λ₂ (1 + E_a) < b`)**:
Section 2 (`arxiv.tex:253-255`) inherits the missing stable-separatrix branch from Theorem 2:
there exist valid parameters and an off-equilibrium positive state
`(V₀, K₀) ≠ (\hat{V}_c, \hat{V}_c)` whose solution converges to `(\hat{V}_c, \hat{V}_c)`,
violating `V(t) → 0 ∨ V(t) → +∞`. -/
theorem constantTherapy_supercritical_strict_dichotomy_false :
    ¬ (∀ lam1 lam2 b d Ec Ea V0 K0 : ℝ,
      0 < lam1 → 0 ≤ lam2 → 0 < b → 0 < d → 1 < Ec → 0 ≤ Ea →
      lam2 * (1 + Ea) < b → 0 < V0 → 0 < K0 →
      (V0, K0) ≠ (criticalVolumeConst lam2 b d Ea, criticalVolumeConst lam2 b d Ea) →
      ∀ V K : ℝ → ℝ, V 0 = V0 → K 0 = K0 →
        IsConstantTreatedSolOn lam1 lam2 b d Ec Ea (Ici 0) V K →
        Tendsto V atTop (𝓝 0) ∨ Tendsto V atTop atTop) := by
  intro hall
  obtain ⟨V0, K0, hV0, hK0, hneq, hsep⟩ := exists_saddle_separatrix_point
    (lam1 := -2) (lam2 := 0) (b := 1) (d := 1) (by norm_num) le_rfl one_pos one_pos zero_lt_one
  obtain ⟨V, K, hV_eq, hK_eq, hsol_unt, -, -, -, -⟩ := existsUnique_global_untreated_neg_lam1
    (lam1 := -2) (lam2 := 0) (b := 1) (d := 1) (by norm_num) le_rfl one_pos one_pos hV0 hK0
  obtain ⟨hlim_Vc, hn0, -⟩ := hsep V K hV_eq hK_eq hsol_unt
  have hsol : IsConstantTreatedSolOn 1 0 1 1 3 0 (Ici 0) V K := by
    rw [isConstantTreatedSolOn_iff_isUntreatedSolOn]
    simpa [show (1 : ℝ) * (1 - 3) = -2 by norm_num, show (1 : ℝ) / (1 + 0) = 1 by norm_num]
      using hsol_unt
  have hneq' : (V0, K0) ≠ (criticalVolumeConst 0 1 1 0, criticalVolumeConst 0 1 1 0) := by
    simpa [criticalVolumeConst_def] using hneq
  rcases hall 1 0 1 1 3 0 V0 K0 one_pos le_rfl one_pos one_pos (by norm_num) le_rfl (by norm_num)
      hV0 hK0 hneq' V K hV_eq hK_eq hsol with h0 | hinf
  · exact hn0 h0
  · have hVlim : Tendsto V atTop (𝓝 (criticalVolume 0 1 1)) :=
      (continuous_fst.tendsto _).comp hlim_Vc
    exact not_tendsto_atTop_of_tendsto_nhds hVlim hinf

end Papers.arxiv_2503_10670

end
