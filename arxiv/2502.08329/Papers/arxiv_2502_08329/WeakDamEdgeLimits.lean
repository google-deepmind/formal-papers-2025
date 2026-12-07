module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dalal Daw, Marko Nedeljkov, Sanja Ružičić,
   "Maximal dissipation and shallow water flow -- the dam-break problem", arXiv:2502.08329,
   https://arxiv.org/abs/2502.08329. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08329.WeakDamRates

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Edge-Trace Recovery Along `x = 0⁻` and `x = 0⁺` for `IsSWChain`

Provides `StatL`, `statL_isClosed`, `isSWChain_right_edge_at_zero_of_lim`, and
`isSWChain_left_edge_at_zero_of_lim`, recovering the interfacial states `V₀(t)` and `V₁(t)` of a
piecewise-smooth PDE solution `IsWeakDamSolution` from interior agreement with an admissible
dam-break Riemann profile.
-/

public section
noncomputable section

namespace Papers.arxiv_2502_08329

open MeasureTheory Set Filter Topology

section EdgeTraceRecovery

/-- Stationary left-interface relation at `x = 0⁻`: either equality `B = U₀` or a stationary
$1$-shock `IsOneShock g U₀ B` with shock speed `0`. -/
@[expose] def StatL (g : ℝ) (U₀ B : Fin 2 → ℝ) : Prop :=
  B = U₀ ∨ (IsOneShock g U₀ B ∧ oneShockSpeed g (U₀ 0) (U₀ 1) (B 0) = 0)

private lemma ae_ne_real_rates (c : ℝ) : ∀ᵐ x : ℝ ∂volume, x ≠ c := by
  simp [ae_iff]

private lemma no_static_laxShock_of_nonneg_right {g : ℝ} {B A : Fin 2 → ℝ} (hg : 0 < g)
    (hLax : IsLaxShock g 0 B A) (hA : 0 ≤ PDE.ShallowWater.swEigenvalues g A 0) : False := by
  have hA0 : 0 < A 0 := hLax.2.2.1
  rcases hLax.2.2.2 with ⟨h1, _⟩ | ⟨h2, _⟩
  · linarith
  · have hsq : 0 < Real.sqrt (g * A 0) := Real.sqrt_pos.mpr (mul_pos hg hA0)
    rw [PDE.ShallowWater.swEigenvalues_zero, PDE.ShallowWater.waveSpeed_def] at hA
    rw [PDE.ShallowWater.swEigenvalues_one, PDE.ShallowWater.waveSpeed_def] at h2
    linarith

private lemma isLaxShock_zero_of_nonneg_left_vel {g : ℝ} {B A : Fin 2 → ℝ} (hg : 0 < g)
    (hLax : IsLaxShock g 0 B A) (hB1 : 0 ≤ B 1) :
    IsOneShock g B A ∧ oneShockSpeed g (B 0) (B 1) (A 0) = 0 ∧
      0 < A 0 ∧ 0 ≤ A 1 ∧ PDE.ShallowWater.swEigenvalues g A 0 < 0 := by
  have hB0 : 0 < B 0 := hLax.2.1
  have hA0 : 0 < A 0 := hLax.2.2.1
  have hmass : A 0 * A 1 = B 0 * B 1 := by
    have hrh := hLax.1.1
    rw [zero_mul] at hrh
    linarith
  have hA1 : 0 ≤ A 1 := by
    have hmul : 0 ≤ A 0 * A 1 := by rw [hmass]; exact mul_nonneg hB0.le hB1
    exact nonneg_of_mul_nonneg_right hmul hA0
  have hnot2 : ¬ (IsTwoShock g B A ∧ (0 : ℝ) = twoShockSpeed g (B 0) (B 1) (A 0)) := by
    rintro ⟨_, hc2⟩
    linarith [twoShockSpeed_pos hg hB0 hA0 hB1]
  have h1 := ((isLaxShock_iff_oneOrTwoShock hg).mp hLax).resolve_right hnot2
  have hlamA : PDE.ShallowWater.swEigenvalues g A 0 < 0 := by
    have hL := (isOneShock_isLaxShock hg h1.1).2.2.2
    rcases hL with ⟨hlam, _⟩ | ⟨hlam2, _⟩
    · rwa [← h1.2] at hlam
    · have hsq : 0 < Real.sqrt (g * A 0) := Real.sqrt_pos.mpr (mul_pos hg hA0)
      rw [← h1.2, PDE.ShallowWater.swEigenvalues_one, PDE.ShallowWater.waveSpeed_def] at hlam2
      rw [PDE.ShallowWater.swEigenvalues_zero, PDE.ShallowWater.waveSpeed_def]
      linarith
  exact ⟨h1.1, h1.2.symm, hA0, hA1, hlamA⟩

private lemma no_static_laxShock_of_nonpos_left {g : ℝ} {B A : Fin 2 → ℝ} (hg : 0 < g)
    (hLax : IsLaxShock g 0 B A) (hB1 : 0 ≤ B 1)
    (hB_lam : PDE.ShallowWater.swEigenvalues g B 0 ≤ 0) : False := by
  have ⟨hS1, hc1, _, _, _⟩ := isLaxShock_zero_of_nonneg_left_vel hg hLax hB1
  have hB0 : 0 < B 0 := hS1.1
  have hc_lt : oneShockSpeed g (B 0) (B 1) (A 0) < PDE.ShallowWater.swEigenvalues g B 0 := by
    rw [oneShockSpeed_def, PDE.ShallowWater.swEigenvalues_zero, PDE.ShallowWater.waveSpeed_def]
    have h1 : g * B 0 < g * (A 0 + B 0) * A 0 / (2 * B 0) := by
      have hsub : g * (A 0 + B 0) * A 0 / (2 * B 0) - g * B 0 =
          g * ((A 0 - B 0) * (A 0 + 2 * B 0)) / (2 * B 0) := by
        field_simp [hB0.ne']; ring
      have hpos : 0 < g * ((A 0 - B 0) * (A 0 + 2 * B 0)) / (2 * B 0) :=
        div_pos (mul_pos hg (mul_pos (sub_pos.mpr hS1.2.1) (by linarith))) (by linarith)
      linarith
    linarith [Real.sqrt_lt_sqrt (mul_pos hg hB0).le h1]
  linarith

theorem statL_isClosed {g : ℝ} {Vₗ : Fin 2 → ℝ} (hg : 0 < g) (hhₗ : 0 < Vₗ 0) :
    IsClosed { B : Fin 2 → ℝ | StatL g Vₗ B } := by
  have hsub : { B : Fin 2 → ℝ | IsOneShock g Vₗ B ∧
      oneShockSpeed g (Vₗ 0) (Vₗ 1) (B 0) = 0 }.Subsingleton := by
    intro B₁ h1 B₂ h2
    have hh1 : 0 < B₁ 0 := hhₗ.trans h1.1.2.1
    have hh2 : 0 < B₂ 0 := hhₗ.trans h2.1.2.1
    have hc1 := h1.2
    have hc2 := h2.2
    rw [oneShockSpeed_def] at hc1 hc2
    have hsq_eq : Real.sqrt (g * (B₁ 0 + Vₗ 0) * B₁ 0 / (2 * Vₗ 0)) =
        Real.sqrt (g * (B₂ 0 + Vₗ 0) * B₂ 0 / (2 * Vₗ 0)) := by linarith
    have hrad1 : 0 ≤ g * (B₁ 0 + Vₗ 0) * B₁ 0 / (2 * Vₗ 0) := by positivity
    have hrad2 : 0 ≤ g * (B₂ 0 + Vₗ 0) * B₂ 0 / (2 * Vₗ 0) := by positivity
    have hrad_eq : g * (B₁ 0 + Vₗ 0) * B₁ 0 / (2 * Vₗ 0) =
        g * (B₂ 0 + Vₗ 0) * B₂ 0 / (2 * Vₗ 0) := by
      have hsq2 := congrArg (fun x ↦ x * x) hsq_eq
      rwa [Real.mul_self_sqrt hrad1, Real.mul_self_sqrt hrad2] at hsq2
    have hpoly : (B₁ 0 - B₂ 0) * (B₁ 0 + B₂ 0 + Vₗ 0) = 0 := by
      have hmul' : (B₁ 0 + Vₗ 0) * B₁ 0 = (B₂ 0 + Vₗ 0) * B₂ 0 := by
        field_simp [hg.ne', hhₗ.ne'] at hrad_eq
        linear_combination hrad_eq
      linarith
    have hpos_sum : B₁ 0 + B₂ 0 + Vₗ 0 ≠ 0 := by positivity
    have h0_eq : B₁ 0 = B₂ 0 := sub_eq_zero.mp ((mul_eq_zero.mp hpoly).resolve_right hpos_sum)
    have h1_eq : B₁ 1 = B₂ 1 := by
      rw [h1.1.2.2, h2.1.2.2, h0_eq]
    ext i; fin_cases i <;> assumption
  have hfin : { B : Fin 2 → ℝ | StatL g Vₗ B }.Finite := by
    have heq : { B : Fin 2 → ℝ | StatL g Vₗ B } =
        insert Vₗ { B : Fin 2 → ℝ | IsOneShock g Vₗ B ∧
          oneShockSpeed g (Vₗ 0) (Vₗ 1) (B 0) = 0 } := by
      ext B; simp [StatL, eq_comm]
    rw [heq]
    exact hsub.finite.insert Vₗ
  exact hfin.isClosed

private lemma isDegenerateStripWave_eq_of_eq_deriv {g : ℝ} {α' β' : ℝ → ℝ} {τ : ℝ}
    {A B : Fin 2 → ℝ} {segs : List WaveSeg} (hg : 0 < g)
    (hwave : IsDegenerateStripWave g α' β' τ A B segs) (hderiv : α' τ = β' τ) :
    A = B := by
  rcases hwave with ⟨hAB, _⟩ | ⟨hR1, _, hα', hβ'⟩ | ⟨hR2, _, hα', hβ'⟩ |
      ⟨hVac, _, _, hα', hβ'⟩
  · exact hAB
  · exfalso
    have hlt : PDE.ShallowWater.swEigenvalues g A 0 < PDE.ShallowWater.swEigenvalues g B 0 := by
      rw [PDE.ShallowWater.swEigenvalues_zero, PDE.ShallowWater.swEigenvalues_zero,
        PDE.ShallowWater.waveSpeed_def, PDE.ShallowWater.waveSpeed_def, hR1.2.2,
        oneRarefactionVelocity_def]
      have hsq : Real.sqrt (g * B 0) < Real.sqrt (g * A 0) :=
        Real.sqrt_lt_sqrt (mul_pos hg hR1.1).le (mul_lt_mul_of_pos_left hR1.2.1 hg)
      linarith
    linarith
  · exfalso
    have hlt : PDE.ShallowWater.swEigenvalues g A 1 < PDE.ShallowWater.swEigenvalues g B 1 := by
      rw [PDE.ShallowWater.swEigenvalues_one, PDE.ShallowWater.swEigenvalues_one,
        PDE.ShallowWater.waveSpeed_def, PDE.ShallowWater.waveSpeed_def, hR2.2.2,
        twoRarefactionVelocity_def]
      have hsq : Real.sqrt (g * A 0) < Real.sqrt (g * B 0) :=
        Real.sqrt_lt_sqrt (mul_pos hg hR2.1).le (mul_lt_mul_of_pos_left hR2.2.1 hg)
      linarith
    linarith
  · exfalso
    have hsq : 0 < Real.sqrt (g * A 0) := Real.sqrt_pos.mpr (mul_pos hg hVac.1)
    rw [PDE.ShallowWater.swEigenvalues_zero, PDE.ShallowWater.waveSpeed_def] at hα'
    linarith

private lemma isSWStrip_right_sub_eq_fn_of_integral {g b_bed τ δ : ℝ} {W : ℝ → ℝ → Fin 2 → ℝ}
    {α β α' β' : ℝ → ℝ} {A B : Fin 2 → ℝ} {U_ref : ℝ → Fin 2 → ℝ} {x₀ : ℝ}
    (hs : IsSWStrip g b_bed τ δ W α β α' β' A B)
    (hx₀_ge : α τ ≤ x₀) (hx₀_lt : x₀ < β τ)
    (hcont_ref : ContinuousOn U_ref (Icc x₀ (β τ)))
    (hint : ∀ p q : ℝ, x₀ ≤ p → p ≤ q → q ≤ β τ → ∀ i : Fin 2,
      ∫ x in p..q, W x τ i = ∫ x in p..q, U_ref x i) :
    B = U_ref (β τ) := by
  have hlt : α τ < β τ := hx₀_ge.trans_lt hx₀_lt
  obtain ⟨W_ext, U, hU, hSW, _, _, _, hB_tend, htau⟩ := hs.has_ext
  obtain ⟨hsub_tau, hW_tau⟩ := htau hlt
  have hW_ext_cont : ContinuousOn (fun x ↦ W_ext x τ) (Icc x₀ (β τ)) :=
    (hSW.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ hsub_tau x ⟨hx₀_ge.trans hx.1, hx.2⟩)
  have hW_ext_eq : W_ext (β τ) τ = U_ref (β τ) := by
    ext i
    have h1 : ContinuousOn (fun y ↦ W_ext y τ i) (Icc x₀ (β τ)) :=
      (continuous_apply i).comp_continuousOn hW_ext_cont
    have h2 : ContinuousOn (fun y ↦ U_ref y i) (Icc x₀ (β τ)) :=
      (continuous_apply i).comp_continuousOn hcont_ref
    refine eq_of_continuousOn_integral_eq hx₀_lt h1 h2 (fun p q hp hpq hqb ↦ ?_)
      (β τ) (right_mem_Icc.mpr hx₀_lt.le)
    have h_ae : ∀ᵐ y ∂volume, y ∈ uIoc p q → W_ext y τ i = W y τ i := by
      rw [uIoc_of_le hpq]
      filter_upwards [ae_ne_real_rates q] with y hyq hy_mem
      have hy_oo : y ∈ Ioo (α τ) (β τ) :=
        ⟨(hx₀_ge.trans hp).trans_lt hy_mem.1, (lt_of_le_of_ne hy_mem.2 hyq).trans_le hqb⟩
      exact congrArg (fun V ↦ V i) (hW_tau y hy_oo).symm
    rw [intervalIntegral.integral_congr_ae h_ae, hint p q hp hpq hqb i]
  have hcont_U : ContinuousOn (fun q : ℝ × ℝ ↦ W_ext q.1 q.2) U := hSW.1.continuousOn
  have hβ_lim : Tendsto (fun t ↦ (β t, t)) (𝓝[>] τ) (𝓝 (β τ, τ)) :=
    ((hs.hβ_tau.continuousWithinAt.mono Ioi_subset_Ici_self).tendsto).prodMk_nhds
      continuousWithinAt_id.tendsto
  have hW_β : Tendsto (fun t ↦ W_ext (β t) t) (𝓝[>] τ) (𝓝 (W_ext (β τ) τ)) :=
    (hcont_U.continuousAt (hU.mem_nhds (hsub_tau (β τ) (right_mem_Icc.mpr hlt.le)))).tendsto.comp
      hβ_lim
  exact (tendsto_nhds_unique hB_tend hW_β).trans hW_ext_eq

private lemma isSWStrip_left_sub_eq_fn_of_integral {g b_bed τ δ : ℝ} {W : ℝ → ℝ → Fin 2 → ℝ}
    {α β α' β' : ℝ → ℝ} {A B : Fin 2 → ℝ} {U_ref : ℝ → Fin 2 → ℝ} {x₁ : ℝ}
    (hs : IsSWStrip g b_bed τ δ W α β α' β' A B)
    (hx₁_gt : α τ < x₁) (hx₁_le : x₁ ≤ β τ)
    (hcont_ref : ContinuousOn U_ref (Icc (α τ) x₁))
    (hint : ∀ p q : ℝ, α τ ≤ p → p ≤ q → q ≤ x₁ → ∀ i : Fin 2,
      ∫ x in p..q, W x τ i = ∫ x in p..q, U_ref x i) :
    A = U_ref (α τ) := by
  have hlt : α τ < β τ := hx₁_gt.trans_le hx₁_le
  obtain ⟨W_ext, U, hU, hSW, _, _, hA_tend, _, htau⟩ := hs.has_ext
  obtain ⟨hsub_tau, hW_tau⟩ := htau hlt
  have hW_ext_cont : ContinuousOn (fun x ↦ W_ext x τ) (Icc (α τ) x₁) :=
    (hSW.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ hsub_tau x ⟨hx.1, hx.2.trans hx₁_le⟩)
  have hW_ext_eq : W_ext (α τ) τ = U_ref (α τ) := by
    ext i
    have h1 : ContinuousOn (fun y ↦ W_ext y τ i) (Icc (α τ) x₁) :=
      (continuous_apply i).comp_continuousOn hW_ext_cont
    have h2 : ContinuousOn (fun y ↦ U_ref y i) (Icc (α τ) x₁) :=
      (continuous_apply i).comp_continuousOn hcont_ref
    refine eq_of_continuousOn_integral_eq hx₁_gt h1 h2 (fun p q hp hpq hqb ↦ ?_)
      (α τ) (left_mem_Icc.mpr hx₁_gt.le)
    have h_ae : ∀ᵐ y ∂volume, y ∈ uIoc p q → W_ext y τ i = W y τ i := by
      rw [uIoc_of_le hpq]
      filter_upwards [ae_ne_real_rates q] with y hyq hy_mem
      have hy_oo : y ∈ Ioo (α τ) (β τ) :=
        ⟨hp.trans_lt hy_mem.1, (lt_of_le_of_ne hy_mem.2 hyq).trans_le (hqb.trans hx₁_le)⟩
      exact congrArg (fun V ↦ V i) (hW_tau y hy_oo).symm
    rw [intervalIntegral.integral_congr_ae h_ae, hint p q hp hpq hqb i]
  have hcont_U : ContinuousOn (fun q : ℝ × ℝ ↦ W_ext q.1 q.2) U := hSW.1.continuousOn
  have hα_lim : Tendsto (fun t ↦ (α t, t)) (𝓝[>] τ) (𝓝 (α τ, τ)) :=
    ((hs.hα_tau.continuousWithinAt.mono Ioi_subset_Ici_self).tendsto).prodMk_nhds
      continuousWithinAt_id.tendsto
  have hW_α : Tendsto (fun t ↦ W_ext (α t) t) (𝓝[>] τ) (𝓝 (W_ext (α τ) τ)) :=
    (hcont_U.continuousAt (hU.mem_nhds (hsub_tau (α τ) (left_mem_Icc.mpr hlt.le)))).tendsto.comp
      hα_lim
  exact (tendsto_nhds_unique hA_tend hW_α).trans hW_ext_eq

private lemma isSWChain_hasDerivWithinAt_alpha {g b_bed t' δ : ℝ} {W : ℝ → ℝ → Fin 2 → ℝ}
    {α β α' β' : ℝ → ℝ} {A B : Fin 2 → ℝ} {segs : List WaveSeg}
    (hc : IsSWChain g b_bed t' δ W α β α' β' A B segs) :
    HasDerivWithinAt α (α' t') (Ici t') t' := by
  induction hc with
  | nondeg _ hs => exact hs.hα_tau
  | deg _ _ hs => exact hs.hα_tau
  | join _ _ _ ihL _ => exact ihL

private lemma isSWChain_hasDerivWithinAt_beta {g b_bed t' δ : ℝ} {W : ℝ → ℝ → Fin 2 → ℝ}
    {α β α' β' : ℝ → ℝ} {A B : Fin 2 → ℝ} {segs : List WaveSeg}
    (hc : IsSWChain g b_bed t' δ W α β α' β' A B segs) :
    HasDerivWithinAt β (β' t') (Ici t') t' := by
  induction hc with
  | nondeg _ hs => exact hs.hβ_tau
  | deg _ _ hs => exact hs.hβ_tau
  | join _ _ _ _ ihR => exact ihR

private lemma isSWStrip_right_edge_of_freq_lt {g b_bed t' δ δ' x₀ : ℝ}
    {W : ℝ → ℝ → Fin 2 → ℝ} {α β α' β' : ℝ → ℝ} {A B U₀ : Fin 2 → ℝ}
    {U_ref : ℝ → ℝ → Fin 2 → ℝ}
    (hδ' : 0 < δ') (hδ'_le : δ' ≤ δ) (hx₀ : x₀ < 0)
    (hU_cont : ContinuousOn (fun p : ℝ × ℝ ↦ U_ref p.1 p.2) (Icc x₀ 0 ×ˢ Ico t' (t' + δ')))
    (hU_lim : U_ref 0 t' = U₀)
    (hW_eq : ∀ t ∈ Ioo t' (t' + δ'), ∀ x ∈ Ioo x₀ 0, W x t = U_ref x t)
    (hs : IsSWStrip g b_bed t' δ W α β α' β' A B)
    (hα_tau : α t' = 0) (hβ_tau : β t' = 0) (hβ_le : ∀ᶠ t in 𝓝[>] t', β t ≤ 0)
    (hfreq : ∃ᶠ t in 𝓝[>] t', α t < β t) :
    B = U₀ := by
  let S : Filter ℝ := 𝓝[>] t' ⊓ Filter.principal { t | α t < β t }
  have hS_ne : S.NeBot := Filter.inf_principal_neBot_iff.mpr fun s hs_mem ↦ by
    obtain ⟨t, ht_lt, ht_mem⟩ :=
      (hfreq.and_eventually (Filter.eventually_mem_set.mpr hs_mem)).exists
    exact ⟨t, ht_mem, ht_lt⟩
  obtain ⟨W_ext, _, _, hSW, hsub, hW_ext_eq, _, hB_tend, _⟩ := hs.has_ext
  have hα_lim : Tendsto α (𝓝[>] t') (𝓝 0) := by
    simpa [hα_tau] using (hs.hα_tau.continuousWithinAt.mono Ioi_subset_Ici_self).tendsto
  have hβ_lim : Tendsto β (𝓝[>] t') (𝓝 0) := by
    simpa [hβ_tau] using (hs.hβ_tau.continuousWithinAt.mono Ioi_subset_Ici_self).tendsto
  have hIoo_mem : ∀ᶠ t in 𝓝[>] t', t ∈ Ioo t' (t' + δ') := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds (lt_add_of_pos_right t' hδ')] with t ht_lt ht_gt
    exact ⟨ht_gt, ht_lt⟩
  have hα_gt_x₀ : ∀ᶠ t in 𝓝[>] t', x₀ < α t := hα_lim.eventually (Ioi_mem_nhds hx₀)
  have hev_S : (fun t ↦ W_ext (β t) t) =ᶠ[S] (fun t ↦ U_ref (β t) t) := by
    have h1 : ∀ᶠ t in S, t ∈ Ioo t' (t' + δ') := hIoo_mem.filter_mono inf_le_left
    have h2 : ∀ᶠ t in S, x₀ < α t := hα_gt_x₀.filter_mono inf_le_left
    have h3 : ∀ᶠ t in S, β t ≤ 0 := hβ_le.filter_mono inf_le_left
    have h4 : ∀ᶠ t in S, α t < β t := Filter.eventually_inf_principal.mpr
      (Eventually.of_forall fun _ h ↦ h)
    filter_upwards [h1, h2, h3, h4] with t ht_oo hxα hβ0 hαβ
    have ht_d : t ∈ Ioo t' (t' + δ) := ⟨ht_oo.1, ht_oo.2.trans_le (add_le_add_right hδ'_le t')⟩
    have hW_slice : ContinuousOn (fun x ↦ W_ext x t) (Icc (α t) (β t)) :=
      hSW.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun x hx ↦ hsub t ht_d x hx
    have hU_slice : ContinuousOn (fun x ↦ U_ref x t) (Icc (α t) (β t)) :=
      hU_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x hx ↦ ⟨⟨hxα.le.trans hx.1, hx.2.trans hβ0⟩, ⟨ht_oo.1.le, ht_oo.2⟩⟩)
    have h_eq_Ioo : EqOn (fun x ↦ W_ext x t) (fun x ↦ U_ref x t) (Ioo (α t) (β t)) := by
      intro x hx
      dsimp only
      rw [← hW_ext_eq t ht_d x hx]
      exact hW_eq t ht_oo x ⟨hxα.trans hx.1, hx.2.trans_le hβ0⟩
    refine continuousOn_eqOn_closure hW_slice hU_slice h_eq_Ioo Ioo_subset_Icc_self ?_
    rw [closure_Ioo hαβ.ne]
    exact ⟨right_mem_Icc.mpr hαβ.le, right_mem_Icc.mpr hαβ.le⟩
  have hB_S : Tendsto (fun t ↦ W_ext (β t) t) S (𝓝 B) := hB_tend.mono_left inf_le_left
  have hU_S : Tendsto (fun t ↦ U_ref (β t) t) S (𝓝 U₀) := by
    have hpair : Tendsto (fun t ↦ (β t, t)) S (𝓝[Icc x₀ 0 ×ˢ Ico t' (t' + δ')] (0, t')) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(hβ_lim.prodMk_nhds continuousWithinAt_id.tendsto).mono_left inf_le_left, ?_⟩
      have h1 : ∀ᶠ t in S, t ∈ Ioo t' (t' + δ') := hIoo_mem.filter_mono inf_le_left
      have h2 : ∀ᶠ t in S, x₀ < α t := hα_gt_x₀.filter_mono inf_le_left
      have h3 : ∀ᶠ t in S, β t ≤ 0 := hβ_le.filter_mono inf_le_left
      have h4 : ∀ᶠ t in S, α t < β t := Filter.eventually_inf_principal.mpr
        (Eventually.of_forall fun _ h ↦ h)
      filter_upwards [h1, h2, h3, h4] with t ht_oo hxα hβ0 hαβ
      exact ⟨⟨(hxα.trans hαβ).le, hβ0⟩, ⟨ht_oo.1.le, ht_oo.2⟩⟩
    have hcont_at : ContinuousWithinAt (fun p : ℝ × ℝ ↦ U_ref p.1 p.2)
        (Icc x₀ 0 ×ˢ Ico t' (t' + δ')) (0, t') :=
      hU_cont (0, t') ⟨⟨hx₀.le, le_rfl⟩, ⟨le_rfl, lt_add_of_pos_right t' hδ'⟩⟩
    have hcomp : Tendsto (fun t ↦ U_ref (β t) t) S (𝓝 (U_ref 0 t')) :=
      hcont_at.tendsto.comp hpair
    rwa [hU_lim] at hcomp
  exact tendsto_nhds_unique (hB_S.congr' hev_S) hU_S

theorem isSWChain_right_edge_at_zero_of_lim {g b_bed t' δ δ' x₀ : ℝ}
    {W : ℝ → ℝ → Fin 2 → ℝ} {α β α' β' : ℝ → ℝ} {A B U₀ : Fin 2 → ℝ}
    {U_ref : ℝ → ℝ → Fin 2 → ℝ} {segs : List WaveSeg}
    (hg : 0 < g) (hδ : 0 < δ) (hδ' : 0 < δ') (hδ'_le : δ' ≤ δ) (hx₀ : x₀ < 0)
    (hU_cont : ContinuousOn (fun p : ℝ × ℝ ↦ U_ref p.1 p.2) (Icc x₀ 0 ×ˢ Ico t' (t' + δ')))
    (hU_lim : U_ref 0 t' = U₀)
    (hW_eq : ∀ t ∈ Ioo t' (t' + δ'), ∀ x ∈ Ioo x₀ 0, W x t = U_ref x t)
    (hc : IsSWChain g b_bed t' δ W α β α' β' A B segs)
    (hα_le : α t' ≤ 0) (hβ_tau : β t' = 0) (hβ_le : ∀ᶠ t in 𝓝[>] t', β t ≤ 0)
    (hβ' : β' t' = 0) (hB_pos : 0 < B 0) (hB_nn : 0 ≤ B 1)
    (hint : ∀ p q : ℝ, max (α t') x₀ ≤ p → p ≤ q → q ≤ 0 → ∀ i : Fin 2,
      ∫ x in p..q, W x t' i = ∫ x in p..q, U_ref x t' i) :
    StatL g U₀ B ∨ (α t' = 0 ∧ (∀ᶠ t in 𝓝[>] t', α t = β t) ∧ StatL g A B) := by
  induction hc with
  | @nondeg α β α' β' A B hlt hs =>
    left
    have hx_ge : α t' ≤ max (α t') x₀ := le_max_left _ _
    have hx_lt : max (α t') x₀ < β t' := by rw [hβ_tau]; exact max_lt (hlt.trans_eq hβ_tau) hx₀
    have hsub : Icc (max (α t') x₀) (β t') ⊆ Icc x₀ 0 := by
      rw [hβ_tau]; exact Icc_subset_Icc (le_max_right _ _) le_rfl
    have hcont_slice : ContinuousOn (fun x ↦ U_ref x t') (Icc (max (α t') x₀) (β t')) :=
      hU_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun x hx ↦ ⟨hsub hx, ⟨le_rfl, lt_add_of_pos_right t' hδ'⟩⟩
    have hB_eq := isSWStrip_right_sub_eq_fn_of_integral hs hx_ge hx_lt hcont_slice
      (fun p q hp hpq hqb i ↦ hint p q hp hpq (hqb.trans hβ_tau.le) i)
    rw [hβ_tau, hU_lim] at hB_eq
    exact Or.inl hB_eq
  | @deg α β α' β' A B segs heq hwave hs =>
    have hα_tau : α t' = 0 := heq.trans hβ_tau
    by_cases hfreq : ∃ᶠ t in 𝓝[>] t', α t < β t
    · left
      exact Or.inl (isSWStrip_right_edge_of_freq_lt hδ' hδ'_le hx₀ hU_cont hU_lim hW_eq hs
        hα_tau hβ_tau hβ_le hfreq)
    · right
      have hev_le : ∀ᶠ t in 𝓝[>] t', α t ≤ β t := by
        rw [eventually_nhdsWithin_iff]
        filter_upwards [Iio_mem_nhds (lt_add_of_pos_right t' hδ)] with t ht_lt ht_gt
        exact hs.hle t ⟨ht_gt.le, ht_lt⟩
      have hev_nlt : ∀ᶠ t in 𝓝[>] t', ¬ α t < β t := Filter.not_frequently.mp hfreq
      have hev_eq : ∀ᶠ t in 𝓝[>] t', α t = β t := by
        filter_upwards [hev_le, hev_nlt] with t hle hnlt
        exact le_antisymm hle (not_lt.mp hnlt)
      have hev_Ici : α =ᶠ[𝓝[≥] t'] β := by
        rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
        rw [eventually_nhdsWithin_iff] at hev_eq
        filter_upwards [hev_eq] with t ht hmem
        rcases eq_or_lt_of_le hmem with rfl | hgt
        · exact heq
        · exact ht hgt
      have hderiv : α' t' = β' t' := (uniqueDiffWithinAt_Ici t').eq_deriv _ hs.hα_tau
        (hs.hβ_tau.congr_of_eventuallyEq hev_Ici heq)
      exact ⟨hα_tau, hev_eq, Or.inl (isDegenerateStripWave_eq_of_eq_deriv hg hwave hderiv).symm⟩
  | @join α γ β α' γ' β' A B_L A_R B segs₁ iface segs₂ hc₁ hc₂ hif ih1 ih2 =>
    have hαγ : α t' ≤ γ t' := isSWChain_hle hc₁ t' ⟨le_rfl, lt_add_of_pos_right t' hδ⟩
    have hγβ : γ t' ≤ β t' := isSWChain_hle hc₂ t' ⟨le_rfl, lt_add_of_pos_right t' hδ⟩
    have hγ_le0 : γ t' ≤ 0 := hγβ.trans hβ_tau.le
    rcases lt_or_eq_of_le hγ_le0 with hγ_lt | hγ_eq
    · have ih2' := ih2 hγ_le0 hβ_tau hβ_le hβ' hB_pos hB_nn
        (fun p q hp hpq hq i ↦ hint p q ((max_le_max_right x₀ hαγ).trans hp) hpq hq i)
      rcases ih2' with hstat | ⟨hγ_0, _⟩
      · exact Or.inl hstat
      · exact absurd hγ_0 hγ_lt.ne
    · have ih2' := ih2 hγ_eq.le hβ_tau hβ_le hβ' hB_pos hB_nn
        (fun p q hp hpq hq i ↦ hint p q ((max_le_max_right x₀ hαγ).trans hp) hpq hq i)
      rcases ih2' with hstat | ⟨_, hev_γβ, hstat_R⟩
      · exact Or.inl hstat
      · have hγ_nhds_le : ∀ᶠ t in 𝓝[>] t', γ t ≤ 0 := by
          filter_upwards [hev_γβ, hβ_le] with t h1 h2; linarith
        have hγ_Ici : γ =ᶠ[𝓝[≥] t'] β := by
          rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
          rw [eventually_nhdsWithin_iff] at hev_γβ
          filter_upwards [hev_γβ] with t ht hmem
          rcases eq_or_lt_of_le hmem with rfl | hgt
          · exact hγ_eq.trans hβ_tau.symm
          · exact ht hgt
        have hγ'_0 : γ' t' = 0 := by
          have hhc := isSWChain_hasDerivWithinAt_alpha hc₂
          have hhcR := isSWChain_hasDerivWithinAt_beta hc₂
          have hderiv := (uniqueDiffWithinAt_Ici t').eq_deriv _ hhc
            (hhcR.congr_of_eventuallyEq hγ_Ici (hγ_eq.trans hβ_tau.symm))
          exact hderiv.trans hβ'
        have hAR_prop : 0 < A_R 0 ∧ 0 ≤ A_R 1 := by
          rcases hstat_R with rfl | ⟨hS1, hc1⟩
          · exact ⟨hB_pos, hB_nn⟩
          · refine ⟨hS1.1, ?_⟩
            by_contra hneg
            have hlt : A_R 1 < 0 := lt_of_not_ge hneg
            have hlam : PDE.ShallowWater.swEigenvalues g A_R 0 < 0 := by
              rw [PDE.ShallowWater.swEigenvalues_zero, PDE.ShallowWater.waveSpeed_def]
              have hsq : 0 ≤ Real.sqrt (g * A_R 0) := Real.sqrt_nonneg _
              linarith
            have hLax_c : oneShockSpeed g (A_R 0) (A_R 1) (B 0) <
                PDE.ShallowWater.swEigenvalues g A_R 0 := by
              have hL := (isOneShock_isLaxShock hg hS1).2.2.2
              rcases hL with ⟨_, hlt1⟩ | ⟨_, _⟩
              · exact hlt1
              · have hA0 : 0 < A_R 0 := hS1.1
                rw [PDE.ShallowWater.swEigenvalues_zero, PDE.ShallowWater.waveSpeed_def,
                  oneShockSpeed_def]
                have hmul : g * A_R 0 < g * (B 0 + A_R 0) * B 0 / (2 * A_R 0) := by
                  have hsub : g * (B 0 + A_R 0) * B 0 / (2 * A_R 0) - g * A_R 0 =
                      g * ((B 0 - A_R 0) * (B 0 + 2 * A_R 0)) / (2 * A_R 0) := by
                    field_simp [hA0.ne']; ring
                  have hpos : 0 < g * ((B 0 - A_R 0) * (B 0 + 2 * A_R 0)) / (2 * A_R 0) :=
                    div_pos (mul_pos hg (mul_pos (sub_pos.mpr hS1.2.1)
                      (by linarith [hS1.2.1]))) (by linarith)
                  linarith
                linarith [Real.sqrt_lt_sqrt (mul_pos hg hA0).le hmul]
            linarith
        have hjoin_stat : ∀ {X Y Z : Fin 2 → ℝ},
            0 < Y 0 → 0 ≤ Y 1 → StatL g X Y → StatL g Y Z → StatL g X Z := by
          intro X Y Z hY0 hY1 hXY hYZ
          rcases hXY with rfl | ⟨hS1_X, hc1_X⟩
          · exact hYZ
          · rcases hYZ with rfl | ⟨hS1_Z, hc1_Z⟩
            · exact Or.inr ⟨hS1_X, hc1_X⟩
            · exfalso
              have hLax : IsLaxShock g 0 Y Z := by
                have hL := isOneShock_isLaxShock hg hS1_Z
                rwa [← hc1_Z]
              have hlamY : PDE.ShallowWater.swEigenvalues g Y 0 ≤ 0 := by
                have hL := (isOneShock_isLaxShock hg hS1_X).2.2.2
                rcases hL with ⟨h1, _⟩ | ⟨h2, _⟩
                · linarith
                · have hsq : 0 < Real.sqrt (g * Y 0) := Real.sqrt_pos.mpr (mul_pos hg hY0)
                  rw [PDE.ShallowWater.swEigenvalues_zero, PDE.ShallowWater.waveSpeed_def]
                  rw [PDE.ShallowWater.swEigenvalues_one, PDE.ShallowWater.waveSpeed_def] at h2
                  linarith
              exact no_static_laxShock_of_nonpos_left hg hLax hY1 hlamY
        rcases hif with ⟨hBL_AR, _⟩ | ⟨_, hAR0, _⟩ | ⟨hLax, _⟩
        · subst hBL_AR
          have ih1' := ih1 hα_le hγ_eq hγ_nhds_le hγ'_0 hAR_prop.1 hAR_prop.2 hint
          rcases ih1' with hstatL | ⟨hα0, hev_αγ, hstatLA⟩
          · exact Or.inl (hjoin_stat hAR_prop.1 hAR_prop.2 hstatL hstat_R)
          · right
            have hev_αβ : ∀ᶠ t in 𝓝[>] t', α t = β t := by
              filter_upwards [hev_αγ, hev_γβ] with t h1 h2; exact h1.trans h2
            exact ⟨hα0, hev_αβ, hjoin_stat hAR_prop.1 hAR_prop.2 hstatLA hstat_R⟩
        · exfalso; linarith [hAR_prop.1]
        · rw [hγ'_0] at hLax
          have hBL0 : 0 < B_L 0 := hLax.2.1
          have hBL1 : 0 ≤ B_L 1 := by
            have hmass : B_L 0 * B_L 1 = A_R 0 * A_R 1 := by
              have hrh := hLax.1.1; rw [zero_mul] at hrh; linarith
            exact nonneg_of_mul_nonneg_right
              (by rw [hmass]; exact mul_nonneg hAR_prop.1.le hAR_prop.2) hBL0
          have hstat_BL_AR : StatL g B_L A_R := by
            have ⟨hS1, hc1, _⟩ := isLaxShock_zero_of_nonneg_left_vel hg hLax hBL1
            exact Or.inr ⟨hS1, hc1⟩
          have hstat_BL_B : StatL g B_L B :=
            hjoin_stat hAR_prop.1 hAR_prop.2 hstat_BL_AR hstat_R
          have ih1' := ih1 hα_le hγ_eq hγ_nhds_le hγ'_0 hBL0 hBL1 hint
          rcases ih1' with hstatL | ⟨hα0, hev_αγ, hstatLA⟩
          · exact Or.inl (hjoin_stat hBL0 hBL1 hstatL hstat_BL_B)
          · right
            have hev_αβ : ∀ᶠ t in 𝓝[>] t', α t = β t := by
              filter_upwards [hev_αγ, hev_γβ] with t h1 h2; exact h1.trans h2
            exact ⟨hα0, hev_αβ, hjoin_stat hBL0 hBL1 hstatLA hstat_BL_B⟩

private lemma isSWStrip_left_edge_of_freq_lt {g b_bed t' δ δ' x₁ : ℝ}
    {W : ℝ → ℝ → Fin 2 → ℝ} {α β α' β' : ℝ → ℝ} {A B V₁ : Fin 2 → ℝ}
    {U_ref : ℝ → ℝ → Fin 2 → ℝ}
    (hδ' : 0 < δ') (hδ'_le : δ' ≤ δ) (hx₁ : 0 < x₁)
    (hU_cont : ContinuousOn (fun p : ℝ × ℝ ↦ U_ref p.1 p.2) (Icc 0 x₁ ×ˢ Ico t' (t' + δ')))
    (hU_lim : U_ref 0 t' = V₁)
    (hW_eq : ∀ t ∈ Ioo t' (t' + δ'), ∀ x ∈ Ioo 0 x₁, W x t = U_ref x t)
    (hs : IsSWStrip g b_bed t' δ W α β α' β' A B)
    (hα_tau : α t' = 0) (hβ_tau : β t' = 0) (hα_ge : ∀ᶠ t in 𝓝[>] t', 0 ≤ α t)
    (hfreq : ∃ᶠ t in 𝓝[>] t', α t < β t) :
    A = V₁ := by
  let S : Filter ℝ := 𝓝[>] t' ⊓ Filter.principal { t | α t < β t }
  have hS_ne : S.NeBot := Filter.inf_principal_neBot_iff.mpr fun s hs_mem ↦ by
    obtain ⟨t, ht_lt, ht_mem⟩ :=
      (hfreq.and_eventually (Filter.eventually_mem_set.mpr hs_mem)).exists
    exact ⟨t, ht_mem, ht_lt⟩
  obtain ⟨W_ext, _, _, hSW, hsub, hW_ext_eq, hA_tend, _, _⟩ := hs.has_ext
  have hα_lim : Tendsto α (𝓝[>] t') (𝓝 0) := by
    simpa [hα_tau] using (hs.hα_tau.continuousWithinAt.mono Ioi_subset_Ici_self).tendsto
  have hβ_lim : Tendsto β (𝓝[>] t') (𝓝 0) := by
    simpa [hβ_tau] using (hs.hβ_tau.continuousWithinAt.mono Ioi_subset_Ici_self).tendsto
  have hIoo_mem : ∀ᶠ t in 𝓝[>] t', t ∈ Ioo t' (t' + δ') := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds (lt_add_of_pos_right t' hδ')] with t ht_lt ht_gt
    exact ⟨ht_gt, ht_lt⟩
  have hβ_lt_x₁ : ∀ᶠ t in 𝓝[>] t', β t < x₁ := hβ_lim.eventually (Iio_mem_nhds hx₁)
  have hev_S : (fun t ↦ W_ext (α t) t) =ᶠ[S] (fun t ↦ U_ref (α t) t) := by
    have h1 : ∀ᶠ t in S, t ∈ Ioo t' (t' + δ') := hIoo_mem.filter_mono inf_le_left
    have h2 : ∀ᶠ t in S, β t < x₁ := hβ_lt_x₁.filter_mono inf_le_left
    have h3 : ∀ᶠ t in S, 0 ≤ α t := hα_ge.filter_mono inf_le_left
    have h4 : ∀ᶠ t in S, α t < β t := Filter.eventually_inf_principal.mpr
      (Eventually.of_forall fun _ h ↦ h)
    filter_upwards [h1, h2, h3, h4] with t ht_oo hβx hα0 hαβ
    have ht_d : t ∈ Ioo t' (t' + δ) := ⟨ht_oo.1, ht_oo.2.trans_le (add_le_add_right hδ'_le t')⟩
    have hW_slice : ContinuousOn (fun x ↦ W_ext x t) (Icc (α t) (β t)) :=
      hSW.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun x hx ↦ hsub t ht_d x hx
    have hU_slice : ContinuousOn (fun x ↦ U_ref x t) (Icc (α t) (β t)) :=
      hU_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x hx ↦ ⟨⟨hα0.trans hx.1, hx.2.trans hβx.le⟩, ⟨ht_oo.1.le, ht_oo.2⟩⟩)
    have h_eq_Ioo : EqOn (fun x ↦ W_ext x t) (fun x ↦ U_ref x t) (Ioo (α t) (β t)) := by
      intro x hx
      dsimp only
      rw [← hW_ext_eq t ht_d x hx]
      exact hW_eq t ht_oo x ⟨hα0.trans_lt hx.1, hx.2.trans hβx⟩
    refine continuousOn_eqOn_closure hW_slice hU_slice h_eq_Ioo Ioo_subset_Icc_self ?_
    rw [closure_Ioo hαβ.ne]
    exact ⟨left_mem_Icc.mpr hαβ.le, left_mem_Icc.mpr hαβ.le⟩
  have hA_S : Tendsto (fun t ↦ W_ext (α t) t) S (𝓝 A) := hA_tend.mono_left inf_le_left
  have hU_S : Tendsto (fun t ↦ U_ref (α t) t) S (𝓝 V₁) := by
    have hpair : Tendsto (fun t ↦ (α t, t)) S (𝓝[Icc 0 x₁ ×ˢ Ico t' (t' + δ')] (0, t')) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(hα_lim.prodMk_nhds continuousWithinAt_id.tendsto).mono_left inf_le_left, ?_⟩
      have h1 : ∀ᶠ t in S, t ∈ Ioo t' (t' + δ') := hIoo_mem.filter_mono inf_le_left
      have h2 : ∀ᶠ t in S, β t < x₁ := hβ_lt_x₁.filter_mono inf_le_left
      have h3 : ∀ᶠ t in S, 0 ≤ α t := hα_ge.filter_mono inf_le_left
      have h4 : ∀ᶠ t in S, α t < β t := Filter.eventually_inf_principal.mpr
        (Eventually.of_forall fun _ h ↦ h)
      filter_upwards [h1, h2, h3, h4] with t ht_oo hβx hα0 hαβ
      exact ⟨⟨hα0, (hαβ.trans hβx).le⟩, ⟨ht_oo.1.le, ht_oo.2⟩⟩
    have hcont_at : ContinuousWithinAt (fun p : ℝ × ℝ ↦ U_ref p.1 p.2)
        (Icc 0 x₁ ×ˢ Ico t' (t' + δ')) (0, t') :=
      hU_cont (0, t') ⟨⟨le_rfl, hx₁.le⟩, ⟨le_rfl, lt_add_of_pos_right t' hδ'⟩⟩
    have hcomp : Tendsto (fun t ↦ U_ref (α t) t) S (𝓝 (U_ref 0 t')) :=
      hcont_at.tendsto.comp hpair
    rwa [hU_lim] at hcomp
  exact tendsto_nhds_unique (hA_S.congr' hev_S) hU_S

theorem isSWChain_left_edge_at_zero_of_lim {g b_bed t' δ δ' x₁ : ℝ}
    {W : ℝ → ℝ → Fin 2 → ℝ} {α β α' β' : ℝ → ℝ} {A B V₁ : Fin 2 → ℝ}
    {U_ref : ℝ → ℝ → Fin 2 → ℝ} {segs : List WaveSeg}
    (hg : 0 < g) (hδ : 0 < δ) (hδ' : 0 < δ') (hδ'_le : δ' ≤ δ) (hx₁ : 0 < x₁)
    (hV₁ : V₁ = ![0, 0] ∨ IsPosOneRarefactionVacuum g V₁)
    (hU_cont : ContinuousOn (fun p : ℝ × ℝ ↦ U_ref p.1 p.2) (Icc 0 x₁ ×ˢ Ico t' (t' + δ')))
    (hU_lim : U_ref 0 t' = V₁)
    (hW_eq : ∀ t ∈ Ioo t' (t' + δ'), ∀ x ∈ Ioo 0 x₁, W x t = U_ref x t)
    (hc : IsSWChain g b_bed t' δ W α β α' β' A B segs)
    (hα_tau : α t' = 0) (hβ_ge : 0 ≤ β t') (hα_ge : ∀ᶠ t in 𝓝[>] t', 0 ≤ α t)
    (hα' : α' t' = 0)
    (hint : ∀ p q : ℝ, 0 ≤ p → p ≤ q → q ≤ min (β t') x₁ → ∀ i : Fin 2,
      ∫ x in p..q, W x t' i = ∫ x in p..q, U_ref x t' i) :
    VacEq A V₁ ∨
      (β t' = 0 ∧ (∀ᶠ t in 𝓝[>] t', α t = β t) ∧
        ((0 < B 0 ∧ 0 ≤ PDE.ShallowWater.swEigenvalues g B 0 → A = B) ∧
          (B 0 = 0 → A 0 = 0))) := by
  induction hc with
  | @nondeg α β α' β' A B hlt hs =>
    left
    have hx_gt : α t' < min (β t') x₁ := by rw [hα_tau]; exact lt_min (hα_tau ▸ hlt) hx₁
    have hx_le : min (β t') x₁ ≤ β t' := min_le_left _ _
    have hsub : Icc (α t') (min (β t') x₁) ⊆ Icc 0 x₁ := by
      rw [hα_tau]; exact Icc_subset_Icc le_rfl (min_le_right _ _)
    have hcont_slice : ContinuousOn (fun x ↦ U_ref x t') (Icc (α t') (min (β t') x₁)) :=
      hU_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun x hx ↦ ⟨hsub hx, ⟨le_rfl, lt_add_of_pos_right t' hδ'⟩⟩
    have hA_eq := isSWStrip_left_sub_eq_fn_of_integral hs hx_gt hx_le hcont_slice
      (fun p q hp hpq hqb i ↦ hint p q (hα_tau.symm.le.trans hp) hpq hqb i)
    rw [hα_tau, hU_lim] at hA_eq
    exact Or.inl hA_eq
  | @deg α β α' β' A B segs heq hwave hs =>
    have hβ_tau : β t' = 0 := heq.symm.trans hα_tau
    by_cases hfreq : ∃ᶠ t in 𝓝[>] t', α t < β t
    · left
      exact Or.inl (isSWStrip_left_edge_of_freq_lt hδ' hδ'_le hx₁ hU_cont hU_lim hW_eq hs
        hα_tau hβ_tau hα_ge hfreq)
    · right
      have hev_le : ∀ᶠ t in 𝓝[>] t', α t ≤ β t := by
        rw [eventually_nhdsWithin_iff]
        filter_upwards [Iio_mem_nhds (lt_add_of_pos_right t' hδ)] with t ht_lt ht_gt
        exact hs.hle t ⟨ht_gt.le, ht_lt⟩
      have hev_nlt : ∀ᶠ t in 𝓝[>] t', ¬ α t < β t := Filter.not_frequently.mp hfreq
      have hev_eq : ∀ᶠ t in 𝓝[>] t', α t = β t := by
        filter_upwards [hev_le, hev_nlt] with t hle hnlt
        exact le_antisymm hle (not_lt.mp hnlt)
      have hev_Ici : α =ᶠ[𝓝[≥] t'] β := by
        rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
        rw [eventually_nhdsWithin_iff] at hev_eq
        filter_upwards [hev_eq] with t ht hmem
        rcases eq_or_lt_of_le hmem with rfl | hgt
        · exact heq
        · exact ht hgt
      have hderiv : α' t' = β' t' := (uniqueDiffWithinAt_Ici t').eq_deriv _ hs.hα_tau
        (hs.hβ_tau.congr_of_eventuallyEq hev_Ici heq)
      have hAB := isDegenerateStripWave_eq_of_eq_deriv hg hwave hderiv
      exact ⟨hβ_tau, hev_eq, fun _ ↦ hAB, fun hB0 ↦ by rw [hAB, hB0]⟩
  | @join α γ β α' γ' β' A B_L A_R B segs₁ iface segs₂ hc₁ hc₂ hif ih1 ih2 =>
    have hαγ : α t' ≤ γ t' := isSWChain_hle hc₁ t' ⟨le_rfl, lt_add_of_pos_right t' hδ⟩
    have hγβ : γ t' ≤ β t' := isSWChain_hle hc₂ t' ⟨le_rfl, lt_add_of_pos_right t' hδ⟩
    have hγ_ge0 : 0 ≤ γ t' := hα_tau.symm.le.trans hαγ
    rcases lt_or_eq_of_le hγ_ge0 with hγ_pos | hγ_eq
    · have ih1' := ih1 hα_tau hγ_ge0 hα_ge hα'
        (fun p q hp hpq hq i ↦ hint p q hp hpq (hq.trans (min_le_min_right x₁ hγβ)) i)
      rcases ih1' with hvac | ⟨hγ_0, _⟩
      · exact Or.inl hvac
      · exact absurd hγ_0 hγ_pos.ne'
    · have ih1' := ih1 hα_tau hγ_eq.le hα_ge hα'
        (fun p q hp hpq hq i ↦ hint p q hp hpq (hq.trans (min_le_min_right x₁ hγβ)) i)
      rcases ih1' with hvac | ⟨_, hev_αγ, hBL_eq, hBL_zero⟩
      · exact Or.inl hvac
      · have hγ_nhds_ge : ∀ᶠ t in 𝓝[>] t', 0 ≤ γ t := by
          filter_upwards [hev_αγ, hα_ge] with t h1 h2; linarith
        have hγ_Ici : γ =ᶠ[𝓝[≥] t'] α := by
          rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
          rw [eventually_nhdsWithin_iff] at hev_αγ
          filter_upwards [hev_αγ] with t ht hmem
          rcases eq_or_lt_of_le hmem with rfl | hgt
          · exact hγ_eq.symm.trans hα_tau.symm
          · exact (ht hgt).symm
        have hγ'_0 : γ' t' = 0 := by
          have hhc := isSWChain_hasDerivWithinAt_beta hc₁
          have hhcL := isSWChain_hasDerivWithinAt_alpha hc₁
          have hderiv := (uniqueDiffWithinAt_Ici t').eq_deriv _ hhc
            (hhcL.congr_of_eventuallyEq hγ_Ici (hγ_eq.symm.trans hα_tau.symm))
          exact hderiv.trans hα'
        have ih2' := ih2 hγ_eq.symm hβ_ge hγ_nhds_ge hγ'_0
          (fun p q hp hpq hq i ↦ hint p q hp hpq hq i)
        rcases ih2' with hvac_R | ⟨hβ_0, hev_γβ, hAR_eq, hAR_zero⟩
        · left
          rcases hif with ⟨hBL_AR, _⟩ | ⟨hBL0, hAR0, _⟩ | ⟨hLax, _⟩
          · rcases hV₁ with rfl | ⟨hV1_pos, _, hV1_lam⟩
            · have hAR0 : A_R 0 = 0 := by
                rcases hvac_R with heq | ⟨h, _⟩
                · simp [heq]
                · exact h
              rw [← hBL_AR] at hAR0
              exact Or.inr ⟨hBL_zero hAR0, rfl⟩
            · have hAR_eq_V1 : A_R = V₁ := vacEq_eq_of_pos_right hvac_R hV1_pos
              have hBL_eq_V1 : B_L = V₁ := hBL_AR.trans hAR_eq_V1
              exact Or.inl ((hBL_eq ⟨hBL_eq_V1.symm ▸ hV1_pos,
                hBL_eq_V1.symm ▸ hV1_lam⟩).trans hBL_eq_V1)
          · rcases hV₁ with rfl | ⟨hV1_pos, _⟩
            · exact Or.inr ⟨hBL_zero hBL0, rfl⟩
            · exfalso
              have hAR_eq_V1 := vacEq_eq_of_pos_right hvac_R hV1_pos
              linarith [hAR_eq_V1 ▸ hAR0]
          · exfalso
            rw [hγ'_0] at hLax
            rcases hV₁ with rfl | ⟨hV1_pos, _, hV1_lam⟩
            · have hAR0 : A_R 0 = 0 := by
                rcases hvac_R with heq | ⟨h, _⟩
                · simp [heq]
                · exact h
              linarith [hLax.2.2.1]
            · have hAR_eq_V1 : A_R = V₁ := vacEq_eq_of_pos_right hvac_R hV1_pos
              exact no_static_laxShock_of_nonneg_right hg (hAR_eq_V1 ▸ hLax) hV1_lam
        · right
          have hev_αβ : ∀ᶠ t in 𝓝[>] t', α t = β t := by
            filter_upwards [hev_αγ, hev_γβ] with t h1 h2; exact h1.trans h2
          refine ⟨hβ_0, hev_αβ, ?_, ?_⟩
          · intro ⟨hB_pos, hB_lam⟩
            have hAR_eq_B := hAR_eq ⟨hB_pos, hB_lam⟩
            rcases hif with ⟨hBL_AR, _⟩ | ⟨_, hAR0, _⟩ | ⟨hLax, _⟩
            · have hBL_eq_B : B_L = B := hBL_AR.trans hAR_eq_B
              exact (hBL_eq ⟨hBL_eq_B.symm ▸ hB_pos, hBL_eq_B.symm ▸ hB_lam⟩).trans hBL_eq_B
            · exfalso; linarith [hAR_eq_B ▸ hB_pos]
            · exfalso; rw [hγ'_0] at hLax
              exact no_static_laxShock_of_nonneg_right hg hLax (hAR_eq_B.symm ▸ hB_lam)
          · intro hB0
            have hAR0 := hAR_zero hB0
            rcases hif with ⟨hBL_AR, _⟩ | ⟨hBL0, _, _⟩ | ⟨hLax, _⟩
            · exact hBL_zero (hBL_AR ▸ hAR0)
            · exact hBL_zero hBL0
            · exfalso; linarith [hLax.2.2.1]

end EdgeTraceRecovery

end Papers.arxiv_2502_08329
