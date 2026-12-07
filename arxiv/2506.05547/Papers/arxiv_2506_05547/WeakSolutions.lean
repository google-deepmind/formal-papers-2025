module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. S. Lonardoni, F. Natali, "On the orbital
   stability of periodic snoidal waves for the $\phi^4$-equation", arXiv:2506.05547v4,
   https://arxiv.org/abs/2506.05547v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05547.WeakSolutionsBase

import PaperLib.Analysis.Fourier.PeriodicSobolev.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Distribution.DuBoisReymond

/-!
# Global Weak Solutions for `\eqref{CPKG}` (Theorem 1.3 and Remark 2.5)

This module proves global existence and uniqueness of weak solutions in
$Y = H^1_{\mathrm{per}, m}([0, L]) \times L^2_{\mathrm{per}, m}([0, L])$ for $L \in (0, 2\pi)$
(Theorem 1.3, `\label{lwpthm2}`), and the zero-mean test-function and kinematic equivalences
(Remark 2.5, `\label{remweaksol}`) of `klein-gordon-cubic4.tex`.

## Main declarations

* `Papers.«arxiv-2506.05547».lwpthm2`: Theorem 1.3 (`\label{lwpthm2}`, lines 272–274, 481–536).
* `Papers.«arxiv-2506.05547».remweaksol`: Remark 2.5 (`\label{remweaksol}`, lines 538–543).

## Source correspondence

* `klein-gordon-cubic4.tex`:
  * Theorem 1.3 (`\label{lwpthm2}`, lines 272–274, 481–536): `lwpthm2`.
  * Remark 2.5 (`\label{remweaksol}`, lines 538–543): `remweaksol`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology UnitAddTorus
open scoped ContDiff InnerProductSpace NNReal

namespace Papers.arxiv_2506_05547

/-! ### 3. Weak-to-Strong Derivative Lemma via Du Bois–Reymond -/

section WeakDeriv

private theorem l2Inner_toLower_left {L : ℝ} [Fact (0 < L)] {m : ℕ} (hm : 0 ≤ m)
    (u : HPer L m) (v : L2Per L) :
    l2Inner L (PeriodicSobolev.toLower hm u) v =
      ⟪PeriodicSobolev.toL2 u, PeriodicSobolev.toL2 v⟫_ℝ := by
  rw [l2Inner_def, PeriodicSobolev.toL2_toLower]

private theorem eq_integral_of_weak_deriv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {f g : ℝ → F}
    (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0))
    (hweak : ∀ (ψ : ℝ → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      Function.support ψ ⊆ Set.Ioi 0 →
        ∫ t in Set.Ioi (0 : ℝ), (deriv ψ t • f t + ψ t • g t) = 0) :
    ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt f (g t) (Set.Ici 0) t := by
  let G : ℝ → F := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  have hG_cont : ∀ T : ℝ, 0 < T → ContinuousOn G (Set.Icc 0 T) := fun T hT ↦ by
    have hint : IntervalIntegrable g volume 0 T :=
      (hg.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT.le
    simpa [G, Set.uIcc_of_le hT.le] using
      intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
  have hG_deriv : ∀ T : ℝ, 0 < T → ∀ s ∈ Set.Ioo 0 T, HasDerivWithinAt G (g s) (Set.Ioi s) s :=
    fun T hT s hs ↦ by
      have hint : IntervalIntegrable g volume 0 s :=
        (hg.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hs.1.le
      have hIci_mem : Set.Ici (0 : ℝ) ∈ 𝓝 s :=
        mem_of_superset (Ioi_mem_nhds hs.1) Ioi_subset_Ici_self
      have hmeas : StronglyMeasurableAtFilter g (𝓝 s) volume := by
        rw [← nhdsWithin_eq_nhds.mpr hIci_mem]
        exact hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ici s
      have hcat : ContinuousAt g s := (hg s hs.1.le).continuousAt hIci_mem
      exact (intervalIntegral.integral_hasDerivAt_right hint hmeas hcat).hasDerivWithinAt
  have hdiff_eq : ∀ T : ℝ, 0 < T → Set.EqOn (fun s ↦ f s - G s) (fun _ ↦ f 0) (Set.Icc 0 T) := by
    intro T hT
    have hconst : ∃ c : F, Set.EqOn (fun s ↦ f s - G s) (fun _ ↦ c) (Set.Ioo 0 T) := by
      refine ContinuousOn.exists_eqOn_const_Ioo_of_integral_deriv_smul_eq_zero
        ((hf.mono (Ioo_subset_Icc_self.trans Icc_subset_Ici_self)).sub
          ((hG_cont T hT).mono Ioo_subset_Icc_self)) fun ψ hψ hsupp_oo ↦ ?_
      have hcomp : HasCompactSupport ψ :=
        HasCompactSupport.of_support_subset_isCompact isCompact_Icc
          ((subset_tsupport ψ).trans (hsupp_oo.trans Ioo_subset_Icc_self))
      have hsub_ioi : Function.support ψ ⊆ Set.Ioi 0 :=
        (subset_tsupport ψ).trans (hsupp_oo.trans fun _ hx ↦ hx.1)
      have hzero_out : ∀ s : ℝ, s ∉ Set.Ioo 0 T → ψ s = 0 ∧ deriv ψ s = 0 := fun s hs ↦ by
        have hev := notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hs (hsupp_oo hm)
        exact ⟨hev.eq_of_nhds, by simp [hev.deriv_eq]⟩
      have hw_ioi := hweak ψ hψ hcomp hsub_ioi
      have h_ibp : ∫ s in (0 : ℝ)..T, (deriv ψ s • G s + ψ s • g s) = 0 := by
        have hcont_pG : ContinuousOn (fun s ↦ ψ s • G s) (Set.uIcc 0 T) := by
          rw [Set.uIcc_of_le hT.le]
          exact hψ.continuous.continuousOn.smul (hG_cont T hT)
        have hder_pG : ∀ s ∈ Set.Ioo (min 0 T) (max 0 T),
            HasDerivWithinAt (fun r ↦ ψ r • G r) (deriv ψ s • G s + ψ s • g s) (Set.Ioi s) s :=
          fun s hs ↦ by
            rw [min_eq_left hT.le, max_eq_right hT.le] at hs
            have hd1 := (hψ.differentiable (by simp) s).hasDerivAt.hasDerivWithinAt
              (s := Set.Ioi s)
            exact (hd1.smul (hG_deriv T hT s hs)).congr_deriv (add_comm _ _)
        have hint_pG : IntervalIntegrable (fun s ↦ deriv ψ s • G s + ψ s • g s) volume 0 T :=
          (((hψ.continuous_deriv (by simp)).continuousOn.smul (hG_cont T hT)).add
            (hψ.continuous.continuousOn.smul
              (hg.mono Icc_subset_Ici_self))).intervalIntegrable_of_Icc hT.le
        have hsub_eq := intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont_pG hder_pG hint_pG
        rw [(hzero_out T (fun h ↦ lt_irrefl T h.2)).1,
          (hzero_out 0 (fun h ↦ lt_irrefl 0 h.1)).1, zero_smul, zero_smul, sub_self] at hsub_eq
        exact hsub_eq
      have hto_int : ∫ s in Set.Ioi (0 : ℝ), (deriv ψ s • f s + ψ s • g s) =
          ∫ s in (0 : ℝ)..T, (deriv ψ s • f s + ψ s • g s) := by
        rw [intervalIntegral.integral_of_le hT.le, ← integral_indicator measurableSet_Ioi,
          ← integral_indicator measurableSet_Ioc]
        congr 1; ext s
        by_cases h1 : 0 < s <;> by_cases h2 : s ≤ T
        · simp [Set.indicator, h1, h2]
        · have hnot : s ∉ Set.Ioo 0 T := fun h ↦ h2 h.2.le
          simp [Set.indicator, h1, h2, (hzero_out s hnot).1, (hzero_out s hnot).2]
        · simp [Set.indicator, h1]
        · simp [Set.indicator, h1]
      have hR_int : ∫ s : ℝ, deriv ψ s • (f s - G s) =
          ∫ s in (0 : ℝ)..T, deriv ψ s • (f s - G s) := by
        rw [intervalIntegral.integral_of_le hT.le, ← integral_indicator measurableSet_Ioc]
        congr 1; ext s
        by_cases h1 : 0 < s <;> by_cases h2 : s ≤ T
        · simp [Set.indicator, h1, h2]
        · have hnot : s ∉ Set.Ioo 0 T := fun h ↦ h2 h.2.le
          simp [Set.indicator, h1, h2, (hzero_out s hnot).2]
        · have hnot : s ∉ Set.Ioo 0 T := fun h ↦ h1 h.1
          simp [Set.indicator, h1, (hzero_out s hnot).2]
        · have hnot : s ∉ Set.Ioo 0 T := fun h ↦ h1 h.1
          simp [Set.indicator, h1, (hzero_out s hnot).2]
      have hint1 : IntervalIntegrable (fun s ↦ deriv ψ s • f s + ψ s • g s) volume 0 T :=
        (((hψ.continuous_deriv (by simp)).continuousOn.smul (hf.mono Icc_subset_Ici_self)).add
          (hψ.continuous.continuousOn.smul (hg.mono Icc_subset_Ici_self))).intervalIntegrable_of_Icc
          hT.le
      have hint2 : IntervalIntegrable (fun s ↦ deriv ψ s • G s + ψ s • g s) volume 0 T :=
        (((hψ.continuous_deriv (by simp)).continuousOn.smul (hG_cont T hT)).add
          (hψ.continuous.continuousOn.smul (hg.mono Icc_subset_Ici_self))).intervalIntegrable_of_Icc
          hT.le
      rw [hto_int] at hw_ioi
      rw [hR_int, show (fun s ↦ deriv ψ s • (f s - G s)) =
          (fun s ↦ (deriv ψ s • f s + ψ s • g s) - (deriv ψ s • G s + ψ s • g s)) by
            ext s; rw [smul_sub]; abel,
        intervalIntegral.integral_sub hint1 hint2, hw_ioi, h_ibp, sub_zero]
    obtain ⟨c, hc⟩ := hconst
    have hcont_sub : ContinuousOn (fun s ↦ f s - G s) (Set.Icc 0 T) :=
      (hf.mono Icc_subset_Ici_self).sub (hG_cont T hT)
    have hne_oo : (𝓝[Set.Ioo 0 T] 0).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (closure_Ioo hT.ne ▸ left_mem_Icc.mpr hT.le)
    have hlim0 : Tendsto (fun s ↦ f s - G s) (𝓝[Set.Ioo 0 T] 0) (𝓝 (f 0 - G 0)) :=
      (hcont_sub 0 (left_mem_Icc.mpr hT.le)).tendsto.mono_left
        (nhdsWithin_mono _ Ioo_subset_Icc_self)
    have hc_eq : c = f 0 := by
      have hc0 : f 0 - G 0 = c :=
        tendsto_nhds_unique hlim0 (tendsto_const_nhds.congr'
          (eventually_nhdsWithin_of_forall fun s hs ↦ (hc hs).symm))
      have hG0 : G 0 = 0 := intervalIntegral.integral_same
      rw [hG0, sub_zero] at hc0; exact hc0.symm
    intro s hs
    have hne_s : (𝓝[Set.Ioo 0 T] s).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (closure_Ioo hT.ne ▸ hs)
    have hlims : Tendsto (fun r ↦ f r - G r) (𝓝[Set.Ioo 0 T] s) (𝓝 (f s - G s)) :=
      (hcont_sub s hs).tendsto.mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
    exact (tendsto_nhds_unique hlims (tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun r hr ↦ (hc hr).symm))).trans (by rw [hc_eq])
  intro t ht
  have hT : 0 < t + 1 := by linarith [show 0 ≤ t from ht]
  have hmem : t ∈ Set.Icc 0 (t + 1) := ⟨ht, by linarith⟩
  have : Fact (t ∈ Set.Icc 0 (t + 1)) := ⟨hmem⟩
  have hint_t : IntervalIntegrable g volume 0 t :=
    (hg.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  have hmeas_t : StronglyMeasurableAtFilter g (𝓝[Set.Icc 0 (t + 1)] t) volume :=
    (hg.mono Icc_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
  have hG_der : HasDerivWithinAt G (g t) (Set.Icc 0 (t + 1)) t :=
    intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Icc 0 (t + 1))
      (t := Set.Icc 0 (t + 1)) hint_t hmeas_t ((hg.mono Icc_subset_Ici_self) t hmem)
  have hf_eq : Set.EqOn f (fun s ↦ f 0 + G s) (Set.Icc 0 (t + 1)) := fun s hs ↦ by
    have hd := hdiff_eq (t + 1) hT hs
    dsimp only at hd
    rw [← hd]; abel
  have hf_der : HasDerivWithinAt f (g t) (Set.Icc 0 (t + 1)) t :=
    (((hasDerivWithinAt_const t (Set.Icc 0 (t + 1)) (f 0)).add hG_der).congr
      (fun s hs ↦ hf_eq hs) (hf_eq hmem)).congr_deriv (zero_add (g t))
  have hnhds : Set.Icc 0 (t + 1) ∈ 𝓝[Set.Ici 0] t := mem_of_superset
    (Filter.inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Iio_mem_nhds (by linarith [show 0 ≤ t from ht]))))
    fun _ hs ↦ ⟨hs.1, hs.2.le⟩
  exact hf_der.mono_of_mem_nhdsWithin hnhds

end WeakDeriv

/-! ### 4. Global Existence of Weak Solutions (`lwpthm2`) -/

section WeakExistence

private theorem strongSolution_weak_clauses {L : ℝ} [Fact (0 < L)]
    {W₀ : HPerM L 3 × HPerM L 2} {W : ℝ → HPerM L 3 × HPerM L 2}
    (hW : IsGlobalStrongSolutionCPKG3 L W₀ W) (p : HPerM L 1) (ψ : ℝ → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) (hsub : Function.support ψ ⊆ Set.Ioi 0) :
    let Φ : ℝ → EnergySpace L := fun t ↦ strongToEnergyState L (W t)
    (∫ t in Set.Ioi (0 : ℝ),
      (l2Inner L (Φ t).2.1 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) p.1) * (-deriv ψ t) +
        ψ t * (l2Inner L (dxCLM L 0 (Φ t).1.1) (dxCLM L 0 p.1) -
          l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (Φ t).1.1)
            (PeriodicSobolev.toLower (by omega : 0 ≤ 1) p.1) +
          ∫ x, ((Φ t).1.1.val : UnitAddTorus (Fin 1) → ℝ) x ^ 3 *
            (p.1.val : UnitAddTorus (Fin 1) → ℝ) x ∂(periodicBoxMeasure 1 L))) = 0) ∧
    (∫ t in Set.Ioi (0 : ℝ),
      (l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (Φ t).1.1)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) p.1) * (-deriv ψ t) -
        ψ t * l2Inner L (Φ t).2.1 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) p.1)) = 0) := by
  intro Φ
  obtain ⟨T, hT, hT_zero⟩ := exists_upper_bound_support hsupp
  have hψ0 : ψ 0 = 0 := Function.notMem_support.mp fun h ↦ absurd (hsub h) (lt_irrefl 0)
  have hψT : ψ T = 0 := (hT_zero T le_rfl).1
  have hΦ_eq : Φ = fun s ↦
      (toLowerHPerM (by omega : 1 ≤ 3) (W s).1, toLowerHPerM (by omega : 0 ≤ 2) (W s).2) :=
    funext fun s ↦ strongToEnergyState_def L (W s)
  have hΦ_cont : ContinuousOn Φ (Set.Ici 0) := hΦ_eq ▸
    ((toLowerHPerM (by omega : 1 ≤ 3)).continuous.comp continuous_fst |>.prodMk
      ((toLowerHPerM (by omega : 0 ≤ 2)).continuous.comp continuous_snd)).comp_continuousOn
        hW.continuousOn
  have hv_der : ∀ s ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun r ↦ -ψ r) (-deriv ψ s) (Set.uIcc 0 T) s := fun s _ ↦
    ((hψ.differentiable (by simp) s).hasDerivAt.neg).hasDerivWithinAt
  have hv_int : IntervalIntegrable (fun s ↦ -deriv ψ s) volume 0 T :=
    ((hψ.continuous_deriv (by simp)).neg).continuousOn.intervalIntegrable_of_Icc hT.le
  let p₀ : L2Per L := PeriodicSobolev.toLower (by omega : 0 ≤ 1) p.1
  let ℓ := l2InnerM_CLM L p₀
  have hFpde_cont : ContinuousOn (fun t ↦ gPdeFn L p (Φ t)) (Set.Icc 0 T) :=
    (continuous_gPdeFn L p).comp_continuousOn (hΦ_cont.mono Icc_subset_Ici_self)
  have hℓv_cont : ContinuousOn (fun t ↦ ℓ (Φ t).2) (Set.Icc 0 T) :=
    (ℓ.continuous.comp continuous_snd).comp_continuousOn (hΦ_cont.mono Icc_subset_Ici_self)
  have hu1_der : ∀ s ∈ Set.uIcc 0 T,
      HasDerivWithinAt (fun r ↦ ℓ (Φ r).2) (-gPdeFn L p (Φ s)) (Set.uIcc 0 T) s := by
    intro s hs
    rw [Set.uIcc_of_le hT.le] at hs ⊢
    have hs1 : s ∈ Set.Ico 0 (T + 1) := ⟨hs.1, by linarith [hs.2]⟩
    have hder := (strongSolution_toEnergy_hasDeriv hW (by linarith : 0 < T + 1) hs1).2
    have hlin := l2Inner_derivWithin hder (hasDerivWithinAt_const s (Set.Ico 0 (T + 1)) p₀)
    have hlin' := hlin.congr (fun r _ ↦ l2InnerM_CLM_apply p₀ (Φ r).2)
      (l2InnerM_CLM_apply p₀ (Φ s).2)
    refine (hlin'.mono fun x (hx : x ∈ Set.Icc 0 T) ↦ ⟨hx.1, by linarith [hx.2]⟩).congr_deriv ?_
    have hphi_sub : (Φ s).1.1 = PeriodicSobolev.toLower (by omega : 1 ≤ 2)
        (toLowerHPerM (by omega : 2 ≤ 3) (W s).1).1 := by
      apply PeriodicSobolev.ext; dsimp only [Φ]
      rw [strongToEnergyState_def, PeriodicSobolev.val_toLower, val_toLowerHPerM, val_toLowerHPerM]
    have hdx_eq : dxCLM L 0 (Φ s).1.1 = PeriodicSobolev.toLower (by omega : 0 ≤ 1)
        (dxZeroMeanCLM L 1 (toLowerHPerM (by omega : 2 ≤ 3) (W s).1)).1 := by
      rw [hphi_sub, dxCLM_toLower_one, coe_dxZeroMeanCLM]
    have hφ0_eq : (toLowerHPerM (by omega : 0 ≤ 3) (W s).1).1 =
        PeriodicSobolev.toLower (by omega : 0 ≤ 1) (Φ s).1.1 := by
      apply PeriodicSobolev.ext; dsimp only [Φ]
      rw [strongToEnergyState_def, PeriodicSobolev.val_toLower, val_toLowerHPerM, val_toLowerHPerM]
    have hφ1_eq : toLowerHPerM (by omega : 1 ≤ 3) (W s).1 = (Φ s).1 := by
      dsimp only [Φ]; rw [strongToEnergyState_def]
    simp only [gPdeFn_def, l2Inner_def, PeriodicSobolev.toL2.map_zero, inner_zero_right, add_zero,
      AddSubgroupClass.coe_sub, Submodule.coe_add, PeriodicSobolev.toL2.map_sub,
      PeriodicSobolev.toL2.map_add, inner_sub_left, inner_add_left, coe_dxZeroMeanCLM]
    have ht1 : ⟪PeriodicSobolev.toL2 (dxCLM L 0 (dxCLM L 1
          (toLowerHPerM (by omega : 2 ≤ 3) (W s).1).1)),
        PeriodicSobolev.toL2 p₀⟫_ℝ =
        -⟪PeriodicSobolev.toL2 (dxCLM L 0 (Φ s).1.1),
          PeriodicSobolev.toL2 (dxCLM L 0 p.1)⟫_ℝ := by
      dsimp only [p₀]
      rw [PeriodicSobolev.toL2_toLower, inner_toL2_dxCLM_skew, hdx_eq,
        PeriodicSobolev.toL2_toLower, coe_dxZeroMeanCLM]
    rw [ht1, hφ0_eq, hφ1_eq]; ring
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    hu1_der (fun s hs ↦ by rw [Set.uIcc_of_le hT.le] at hs; exact hv_der s hs)
    (hFpde_cont.neg.intervalIntegrable_of_Icc hT.le) hv_int
  simp only [hψT, hψ0, neg_zero, mul_zero, sub_zero, zero_sub] at hibp1
  have hpde_zero : ∫ t in Set.Ioi (0 : ℝ),
      (ℓ (Φ t).2 * (-deriv ψ t) + ψ t * gPdeFn L p (Φ t)) = 0 := by
    rw [setIntegral_Ioi_eq_intervalIntegral hT.le fun t ht ↦ by
      rw [(hT_zero t ht).1, (hT_zero t ht).2, neg_zero, mul_zero, zero_mul, add_zero]]
    have h1 : IntervalIntegrable (fun t ↦ ℓ (Φ t).2 * (-deriv ψ t)) volume 0 T :=
      (hℓv_cont.mul ((hψ.continuous_deriv (by simp)).neg).continuousOn).intervalIntegrable_of_Icc
        hT.le
    have h2 : IntervalIntegrable (fun t ↦ ψ t * gPdeFn L p (Φ t)) volume 0 T :=
      (hψ.continuous.continuousOn.mul hFpde_cont).intervalIntegrable_of_Icc hT.le
    rw [intervalIntegral.integral_add h1 h2, hibp1]
    have h3 : (∫ t in (0 : ℝ)..T, (-gPdeFn L p (Φ t)) * (-ψ t)) =
        ∫ t in (0 : ℝ)..T, ψ t * gPdeFn L p (Φ t) :=
      intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [h3]; ring
  have hu2_der : ∀ s ∈ Set.uIcc 0 T,
      HasDerivWithinAt (fun r ↦ l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (Φ r).1.1)
          p₀) (ℓ (Φ s).2) (Set.uIcc 0 T) s := by
    intro s hs
    rw [Set.uIcc_of_le hT.le] at hs ⊢
    have hs1 : s ∈ Set.Ico 0 (T + 1) := ⟨hs.1, by linarith [hs.2]⟩
    have hder := (PeriodicSobolev.toLower (by omega : 0 ≤ 1)).hasFDerivAt.comp_hasDerivWithinAt s
      (strongSolution_toEnergy_hasDeriv hW (by linarith : 0 < T + 1) hs1).1
    have hlin := l2Inner_derivWithin hder (hasDerivWithinAt_const s (Set.Ico 0 (T + 1)) p₀)
    have heq_v : (Φ s).2.1 = PeriodicSobolev.toLower (by omega : 0 ≤ 1)
        (toLowerHPerM (by omega : 1 ≤ 2) (W s).2).1 := by
      apply PeriodicSobolev.ext; dsimp only [Φ]
      rw [strongToEnergyState_def, PeriodicSobolev.val_toLower, val_toLowerHPerM, val_toLowerHPerM]
    refine (hlin.mono fun x (hx : x ∈ Set.Icc 0 T) ↦ ⟨hx.1, by linarith [hx.2]⟩).congr_deriv ?_
    simp only [Function.comp_apply, ℓ, l2InnerM_CLM_apply, l2Inner_def,
      PeriodicSobolev.toL2.map_zero, inner_zero_right, add_zero, heq_v]
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    hu2_der (fun s hs ↦ by rw [Set.uIcc_of_le hT.le] at hs; exact hv_der s hs)
    (hℓv_cont.intervalIntegrable_of_Icc hT.le) hv_int
  simp only [hψT, hψ0, neg_zero, mul_zero, sub_zero, zero_sub] at hibp2
  have hkin_zero : ∫ t in Set.Ioi (0 : ℝ),
      (l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (Φ t).1.1) p₀ * (-deriv ψ t) -
        ψ t * ℓ (Φ t).2) = 0 := by
    rw [setIntegral_Ioi_eq_intervalIntegral hT.le fun t ht ↦ by
      rw [(hT_zero t ht).1, (hT_zero t ht).2, neg_zero, mul_zero, zero_mul, sub_zero]]
    have h1 : IntervalIntegrable (fun t ↦
        l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (Φ t).1.1) p₀ * (-deriv ψ t))
        volume 0 T := by
      have hc : ContinuousOn
          (fun t ↦ l2InnerCLM L p₀ (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (Φ t).1.1))
          (Set.Icc 0 T) :=
        (l2InnerCLM L p₀ ∘L PeriodicSobolev.toLower (by omega : 0 ≤ 1)).continuous.comp
          (continuous_subtype_val.comp continuous_fst) |>.comp_continuousOn
            (hΦ_cont.mono Icc_subset_Ici_self)
      simp_rw [l2InnerCLM_apply] at hc
      exact (hc.mul ((hψ.continuous_deriv (by simp)).neg).continuousOn).intervalIntegrable_of_Icc
        hT.le
    have h2 : IntervalIntegrable (fun t ↦ ψ t * ℓ (Φ t).2) volume 0 T :=
      (hψ.continuous.continuousOn.mul hℓv_cont).intervalIntegrable_of_Icc hT.le
    rw [intervalIntegral.integral_sub h1 h2, hibp2]
    have h3 : (∫ t in (0 : ℝ)..T, ℓ (Φ t).2 * (-ψ t)) = -∫ t in (0 : ℝ)..T, ψ t * ℓ (Φ t).2 := by
      rw [← intervalIntegral.integral_neg]; congr 1; ext t; ring
    rw [h3]; ring
  refine ⟨?_, ?_⟩
  · simpa only [ℓ, l2InnerM_CLM_apply, gPdeFn_eq, p₀] using hpde_zero
  · simpa only [ℓ, l2InnerM_CLM_apply, p₀] using hkin_zero

private theorem lwpthm2_exists {L : ℝ} [hL : Fact (0 < L)] (hL2pi : L < 2 * Real.pi)
    (U₀ : EnergySpace L) :
    ∃ Φ : ℝ → EnergySpace L, IsGlobalWeakSolutionCPKG L U₀ Φ := by
  let W₀_seq : ℕ → HPerM L 3 × HPerM L 2 := fun n ↦
    (truncHPerM 3 (boxFinset n) U₀.1, truncHPerM 2 (boxFinset n) U₀.2)
  choose W_seq hW_seq using fun n ↦ gwp L (W₀_seq n)
  let Φ_seq : ℕ → ℝ → EnergySpace L := fun n t ↦ strongToEnergyState L (W_seq n t)
  have hΦ0_eq (n : ℕ) : Φ_seq n 0 =
      (toLowerHPerM (by omega : 1 ≤ 3) (truncHPerM 3 (boxFinset n) U₀.1),
        toLowerHPerM (by omega : 0 ≤ 2) (truncHPerM 2 (boxFinset n) U₀.2)) := by
    dsimp only [Φ_seq]; rw [(hW_seq n).1.initial, strongToEnergyState_def]
  have hΦ0_tend : Tendsto (fun n ↦ Φ_seq n 0) atTop (𝓝 U₀) := by
    simpa only [hΦ0_eq] using
      (tendsto_truncHPerM (by omega : 1 ≤ 3) U₀.1).prodMk_nhds
        (tendsto_truncHPerM (by omega : 0 ≤ 2) U₀.2)
  have hE0_tend : Tendsto (fun n ↦ energyFunctional L ((Φ_seq n 0).1.1, (Φ_seq n 0).2.1))
      atTop (𝓝 (energyFunctional L (U₀.1.1, U₀.2.1))) :=
    ((continuous_energyFunctional L).continuousAt.comp
      (((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)).continuousAt)).tendsto.comp hΦ0_tend
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hE0_tend 1 zero_lt_one
  let E_bd : ℝ := (|energyFunctional L (U₀.1.1, U₀.2.1)| + 1) +
    ∑ m ∈ Finset.range N₀, |energyFunctional L ((Φ_seq m 0).1.1, (Φ_seq m 0).2.1)|
  have hE0_bd : ∀ n : ℕ, energyFunctional L ((Φ_seq n 0).1.1, (Φ_seq n 0).2.1) ≤ E_bd :=
    fun n ↦ by
      by_cases hn : N₀ ≤ n
      · have h1 := hN₀ n hn
        rw [Real.dist_eq, abs_lt] at h1
        have hs : 0 ≤ ∑ m ∈ Finset.range N₀,
            |energyFunctional L ((Φ_seq m 0).1.1, (Φ_seq m 0).2.1)| :=
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        linarith [le_abs_self (energyFunctional L (U₀.1.1, U₀.2.1))]
      · have hle := Finset.single_le_sum (fun m _ ↦ abs_nonneg
          (energyFunctional L ((Φ_seq m 0).1.1, (Φ_seq m 0).2.1)))
          (Finset.mem_range.mpr (lt_of_not_ge hn))
        have hnn : 0 ≤ |energyFunctional L (U₀.1.1, U₀.2.1)| + 1 := by positivity
        linarith [le_abs_self (energyFunctional L ((Φ_seq n 0).1.1, (Φ_seq n 0).2.1))]
  have hEF_seq (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
      energyFunctional L ((Φ_seq n t).1.1, (Φ_seq n t).2.1) =
        energyFunctional L ((Φ_seq n 0).1.1, (Φ_seq n 0).2.1) ∧
      momentumFunctional L ((Φ_seq n t).1.1, (Φ_seq n t).2.1) =
        momentumFunctional L ((Φ_seq n 0).1.1, (Φ_seq n 0).2.1) := by
    have hcq := cqEF ((hW_seq n).1.restrict (by linarith : 0 < t + 1)) t ⟨ht, by linarith⟩
    simpa only [Φ_seq, (hW_seq n).1.initial] using hcq
  have hE_bd_nn : 0 ≤ 2 * E_bd + L / 2 := by
    have hb := gwp_energySpace_norm_bound (Φ_seq 0 0)
    have h0 := hE0_bd 0
    nlinarith [show 0 < 1 + (L / (2 * Real.pi)) ^ 2 by positivity,
      sq_nonneg ‖(Φ_seq 0 0).1‖, sq_nonneg ‖(Φ_seq 0 0).2‖]
  let R : ℝ := Real.sqrt ((1 + (L / (2 * Real.pi)) ^ 2) * (2 * E_bd + L / 2))
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = (1 + (L / (2 * Real.pi)) ^ 2) * (2 * E_bd + L / 2) :=
    Real.sq_sqrt (mul_nonneg (by positivity) hE_bd_nn)
  have hΦ_bd (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : ‖(Φ_seq n t).1‖ ≤ R ∧ ‖(Φ_seq n t).2‖ ≤ R := by
    have hb := gwp_energySpace_norm_bound (Φ_seq n t)
    rw [(hEF_seq n ht).1] at hb
    have hle : ‖(Φ_seq n t).1‖ ^ 2 + ‖(Φ_seq n t).2‖ ^ 2 ≤ R ^ 2 := by
      rw [hR_sq]
      exact hb.trans (mul_le_mul_of_nonneg_left (by linarith [hE0_bd n]) (by positivity))
    exact ⟨by nlinarith [norm_nonneg (Φ_seq n t).1, sq_nonneg ‖(Φ_seq n t).2‖],
      by nlinarith [norm_nonneg (Φ_seq n t).2, sq_nonneg ‖(Φ_seq n t).1‖]⟩
  have hΦ_cont_seq (n : ℕ) : ContinuousOn (Φ_seq n) (Set.Ici 0) := by
    have heq : Φ_seq n = fun s ↦
        (toLowerHPerM (by omega : 1 ≤ 3) (W_seq n s).1,
          toLowerHPerM (by omega : 0 ≤ 2) (W_seq n s).2) :=
      funext fun s ↦ strongToEnergyState_def L (W_seq n s)
    rw [heq]
    exact ((toLowerHPerM (by omega : 1 ≤ 3)).continuous.comp continuous_fst |>.prodMk
      ((toLowerHPerM (by omega : 0 ≤ 2)).continuous.comp continuous_snd)).comp_continuousOn
        (hW_seq n).1.continuousOn
  have hcauchy_T (T : ℝ) (hT : 0 < T) :
      ∃ C ≥ 0, ∀ n r : ℕ, ∀ t ∈ Set.Icc 0 T,
        dist (Φ_seq n t) (Φ_seq r t) ≤ C * dist (Φ_seq n 0) (Φ_seq r 0) := by
    let M₄ : ℝ := 1 - (L / (2 * Real.pi)) ^ 2
    let C_R : ℝ := (sobolevH1LInfConst L) ^ 2 * (3 * R ^ 2)
    let K : ℝ := C_R * (L / (2 * Real.pi)) / M₄
    let C_T : ℝ := Real.sqrt (2 * ((1 + (L / (2 * Real.pi)) ^ 2) / M₄) * Real.exp (K * T))
    refine ⟨C_T, Real.sqrt_nonneg _, fun n r t ht ↦ ?_⟩
    have hbd := diff_strongSolution_cauchy_bound hL2pi (hW_seq n).1 (hW_seq r).1 hR_nn hT
      (fun s hs ↦ (hΦ_bd n hs.1).1) (fun s hs ↦ (hΦ_bd r hs.1).1) t ht
    rw [← (hW_seq n).1.initial, ← (hW_seq r).1.initial] at hbd
    change ‖Φ_seq n t - Φ_seq r t‖ ^ 2 ≤ _ * ‖Φ_seq n 0 - Φ_seq r 0‖ ^ 2 at hbd
    have hM4_pos : 0 < M₄ := by
      dsimp only [M₄]
      have h1 : (L / (2 * Real.pi)) ^ 2 < 1 := by
        rw [div_pow, div_lt_one (sq_pos_of_pos (by positivity))]
        nlinarith [hL2pi, hL.out, Real.pi_pos]
      linarith
    have hC_nn : 0 ≤ 2 * ((1 + (L / (2 * Real.pi)) ^ 2) / M₄) * Real.exp (K * T) :=
      mul_nonneg (mul_nonneg zero_le_two (div_nonneg (by positivity) hM4_pos.le))
        (Real.exp_pos _).le
    have hsq_eq : C_T ^ 2 * ‖Φ_seq n 0 - Φ_seq r 0‖ ^ 2 =
        2 * ((1 + (L / (2 * Real.pi)) ^ 2) / M₄) * Real.exp (K * T) *
          ‖Φ_seq n 0 - Φ_seq r 0‖ ^ 2 := by rw [Real.sq_sqrt hC_nn]
    rw [dist_eq_norm, dist_eq_norm]
    nlinarith [norm_nonneg (Φ_seq n t - Φ_seq r t),
      mul_nonneg (Real.sqrt_nonneg (2 * ((1 + (L / (2 * Real.pi)) ^ 2) / M₄) * Real.exp (K * T)))
        (norm_nonneg (Φ_seq n 0 - Φ_seq r 0))]
  let Φ : ℝ → EnergySpace L := fun t ↦ atTop.limUnder (fun n ↦ Φ_seq n t)
  have hΦ_tend {t : ℝ} (ht : 0 ≤ t) : Tendsto (fun n ↦ Φ_seq n t) atTop (𝓝 (Φ t)) := by
    obtain ⟨C, hC0, hC⟩ := hcauchy_T (t + 1) (by linarith)
    have hcauchy : CauchySeq (fun n ↦ Φ_seq n t) := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      have hC1 : 0 < C + 1 := by linarith
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hΦ0_tend.cauchySeq (ε / (C + 1)) (div_pos hε hC1)
      refine ⟨N, fun n hn r hr ↦ ?_⟩
      calc dist (Φ_seq n t) (Φ_seq r t)
          ≤ C * dist (Φ_seq n 0) (Φ_seq r 0) := hC n r t ⟨ht, by linarith⟩
        _ ≤ (C + 1) * dist (Φ_seq n 0) (Φ_seq r 0) :=
            mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left (hN n hn r hr) hC1
        _ = ε := mul_div_cancel₀ ε hC1.ne'
    exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hcauchy)
  have hΦ_unif (T : ℝ) (hT : 0 < T) : TendstoUniformlyOn Φ_seq Φ atTop (Set.Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨C, hC0, hC⟩ := hcauchy_T T hT
    have hC1 : 0 < C + 1 := by linarith
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hΦ0_tend (ε / (C + 1)) (div_pos hε hC1)
    refine Filter.eventually_atTop.2 ⟨N, fun n hn t ht ↦ ?_⟩
    have hle : dist (Φ_seq n t) (Φ t) ≤ C * dist (Φ_seq n 0) U₀ :=
      le_of_tendsto_of_tendsto (tendsto_const_nhds.dist (hΦ_tend ht.1))
        (tendsto_const_nhds.mul (tendsto_const_nhds.dist hΦ0_tend))
        (Eventually.of_forall fun r ↦ hC n r t ht)
    rw [dist_comm]
    calc dist (Φ_seq n t) (Φ t)
        ≤ C * dist (Φ_seq n 0) U₀ := hle
      _ ≤ (C + 1) * dist (Φ_seq n 0) U₀ := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left (hN n hn) hC1
      _ = ε := mul_div_cancel₀ ε hC1.ne'
  have hΦ_cont : ContinuousOn Φ (Set.Ici 0) := fun t ht ↦ by
    have hcc := (hΦ_unif (t + 1) (by linarith [show 0 ≤ t from ht])).continuousOn
      (Eventually.of_forall fun n ↦ (hΦ_cont_seq n).mono Icc_subset_Ici_self).frequently
    have hnhds : Set.Icc 0 (t + 1) ∈ 𝓝[Set.Ici 0] t := mem_of_superset
      (Filter.inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (Iio_mem_nhds (by linarith [show 0 ≤ t from ht]))))
      fun _ hs ↦ ⟨hs.1, hs.2.le⟩
    exact (hcc t ⟨ht, by linarith [show 0 ≤ t from ht]⟩).mono_of_mem_nhdsWithin hnhds
  have hΦ0 : Φ 0 = U₀ := hΦ0_tend.limUnder_eq
  have hcons_fn {g : HPer L 1 × L2Per L → ℝ} (hg : Continuous g)
      (heq : ∀ n t, 0 ≤ t → g ((Φ_seq n t).1.1, (Φ_seq n t).2.1) =
        g ((Φ_seq n 0).1.1, (Φ_seq n 0).2.1)) :
      ∀ t : ℝ, 0 ≤ t → g ((Φ t).1.1, (Φ t).2.1) = g (U₀.1.1, U₀.2.1) := fun t ht ↦ by
    have hproj : Continuous fun U : EnergySpace L ↦ (U.1.1, U.2.1) :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)
    exact tendsto_nhds_unique
      (((hg.comp hproj).continuousAt.tendsto.comp (hΦ_tend ht)).congr fun n ↦ heq n t ht)
      ((hg.comp hproj).continuousAt.tendsto.comp hΦ0_tend)
  have pass_lim {T : ℝ} {F_n : ℕ → ℝ → ℝ} {F_lim : ℝ → ℝ} {C : ℝ}
      (hcont : ∀ n, ContinuousOn (F_n n) (Set.Icc 0 T))
      (hint0 : ∀ n, ∫ t in Set.Ioc 0 T, F_n n t = 0)
      (hdom : ∀ n, ∀ t ∈ Set.Ioc 0 T, ‖F_n n t‖ ≤ C)
      (hpt : ∀ t ∈ Set.Ioc 0 T, Tendsto (fun n ↦ F_n n t) atTop (𝓝 (F_lim t))) :
      ∫ t in Set.Ioc 0 T, F_lim t = 0 := by
    have ht := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (Set.Ioc 0 T)) (F := F_n) (f := F_lim) (bound := fun _ ↦ C)
      (Eventually.of_forall fun n ↦
        ((hcont n).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (Eventually.of_forall fun n ↦ ae_restrict_of_forall_mem measurableSet_Ioc (hdom n))
      (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).integrable
      (ae_restrict_of_forall_mem measurableSet_Ioc hpt)
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr fun n ↦ (hint0 n).symm)
  have hΦ_pde : ∀ (p : HPerM L 1) (ψ : ℝ → ℝ),
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ → Function.support ψ ⊆ Set.Ioi 0 →
        ∫ t in Set.Ioi (0 : ℝ),
          (l2Inner L (Φ t).2.1 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) p.1) * (-deriv ψ t) +
            ψ t * (l2Inner L (dxCLM L 0 (Φ t).1.1) (dxCLM L 0 p.1) -
              l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (Φ t).1.1)
                (PeriodicSobolev.toLower (by omega : 0 ≤ 1) p.1) +
              ∫ x, ((Φ t).1.1.val : UnitAddTorus (Fin 1) → ℝ) x ^ 3 *
                (p.1.val : UnitAddTorus (Fin 1) → ℝ) x ∂(periodicBoxMeasure 1 L))) = 0 := by
    intro p ψ hψ hsupp hsub
    obtain ⟨T, hT, hT_zero⟩ := exists_upper_bound_support hsupp
    let p₀ : L2Per L := PeriodicSobolev.toLower (by omega : 0 ≤ 1) p.1
    let ℓ := l2InnerM_CLM L p₀
    let F_n (n : ℕ) (t : ℝ) : ℝ := ℓ (Φ_seq n t).2 * (-deriv ψ t) + ψ t * gPdeFn L p (Φ_seq n t)
    let F_lim (t : ℝ) : ℝ := ℓ (Φ t).2 * (-deriv ψ t) + ψ t * gPdeFn L p (Φ t)
    obtain ⟨M_ψ, hM_ψ⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ.continuous.continuousOn
    obtain ⟨M_dψ, hM_dψ⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hψ.continuous_deriv (by simp)).continuousOn
    let M_g : ℝ := (‖dxCLM L 0‖ * R * ‖PeriodicSobolev.toL2 (dxCLM L 0 p.1)‖ +
        R * ‖PeriodicSobolev.toL2 p₀‖) +
      ((sobolevH1LInfConst L) ^ 2 * R ^ 3 + ‖cubicFluctL2M L 0‖) * ‖PeriodicSobolev.toL2 p₀‖
    have hlim0 := pass_lim (F_n := F_n) (F_lim := F_lim)
      (C := R * ‖PeriodicSobolev.toL2 p₀‖ * M_dψ + M_ψ * M_g)
      (fun n ↦ (((ℓ.continuous.comp continuous_snd).comp_continuousOn
          ((hΦ_cont_seq n).mono Icc_subset_Ici_self)).mul
          ((hψ.continuous_deriv (by simp)).neg).continuousOn).add
          (hψ.continuous.continuousOn.mul ((continuous_gPdeFn L p).comp_continuousOn
            ((hΦ_cont_seq n).mono Icc_subset_Ici_self))))
      (fun n ↦ by
        have h0 := (strongSolution_weak_clauses (hW_seq n).1 p ψ hψ hsupp hsub).1
        rw [setIntegral_Ioi_eq_intervalIntegral hT.le fun t ht ↦ by
            rw [(hT_zero t ht).1, (hT_zero t ht).2, neg_zero, mul_zero, zero_mul, add_zero],
          intervalIntegral.integral_of_le hT.le] at h0
        simpa only [F_n, ℓ, l2InnerM_CLM_apply, gPdeFn_eq, p₀] using h0)
      (fun n t ht ↦ by
        have ht_cc : t ∈ Set.Icc 0 T := Ioc_subset_Icc_self ht
        obtain ⟨hR1, hR2⟩ := hΦ_bd n ht.1.le
        have h_v : |ℓ (Φ_seq n t).2| ≤ R * ‖PeriodicSobolev.toL2 p₀‖ := by
          rw [l2InnerM_CLM_apply, l2Inner_def]
          exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
            (by rw [norm_toL2_eq_norm_L2Per]; exact hR2) (norm_nonneg _))
        have h_dx : |l2Inner L (dxCLM L 0 (Φ_seq n t).1.1) (dxCLM L 0 p.1)| ≤
            ‖dxCLM L 0‖ * R * ‖PeriodicSobolev.toL2 (dxCLM L 0 p.1)‖ := by
          rw [l2Inner_def]
          exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
            (by rw [norm_toL2_eq_norm_L2Per]
                exact ((dxCLM L 0).le_opNorm _).trans (mul_le_mul_of_nonneg_left hR1
                  (norm_nonneg _))) (norm_nonneg _))
        have h_u : |l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (Φ_seq n t).1.1) p₀| ≤
            R * ‖PeriodicSobolev.toL2 p₀‖ := by
          rw [l2Inner_def, PeriodicSobolev.toL2_toLower]
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right ((PeriodicSobolev.norm_toL2_le _).trans hR1)
              (norm_nonneg _))
        have h_q : |l2Inner L (cubicFluctL2M L (Φ_seq n t).1).1 p₀| ≤
            ((sobolevH1LInfConst L) ^ 2 * R ^ 3 + ‖cubicFluctL2M L 0‖) *
              ‖PeriodicSobolev.toL2 p₀‖ := by
          rw [l2Inner_def]
          refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          rw [norm_toL2_eq_norm_L2Per]
          have hsub0 : ‖PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1)
              ((Φ_seq n t).1.1 - (0 : HPerM L 1).1))‖ ≤ R := by
            rw [Submodule.coe_zero, sub_zero, PeriodicSobolev.toL2_toLower]
            exact (PeriodicSobolev.norm_toL2_le _).trans hR1
          have hpoly : ‖(Φ_seq n t).1‖ ^ 2 + ‖(Φ_seq n t).1‖ * ‖(0 : HPerM L 1)‖ +
              ‖(0 : HPerM L 1)‖ ^ 2 ≤ R ^ 2 := by
            simp only [norm_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
              zero_pow, add_zero]
            nlinarith [norm_nonneg (Φ_seq n t).1]
          have hq0 : ‖cubicFluctL2M L (Φ_seq n t).1 - cubicFluctL2M L 0‖ ≤
              (sobolevH1LInfConst L) ^ 2 * R ^ 3 :=
            (norm_cubicFluctL2M_sub_le (Φ_seq n t).1 0).trans
              ((mul_le_mul (mul_le_mul_of_nonneg_left hpoly (sq_nonneg _)) hsub0 (norm_nonneg _)
                (by positivity)).trans_eq (by ring))
          have hadd := norm_add_le (cubicFluctL2M L (Φ_seq n t).1 - cubicFluctL2M L 0)
            (cubicFluctL2M L 0)
          rw [sub_add_cancel] at hadd
          exact hadd.trans (by linarith)
        have hg_bd : |gPdeFn L p (Φ_seq n t)| ≤ M_g := by
          rw [gPdeFn_def]; dsimp only [M_g]
          exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h_dx h_u)) h_q)
        rw [Real.norm_eq_abs]
        have ht1 : |ℓ (Φ_seq n t).2 * (-deriv ψ t)| ≤ R * ‖PeriodicSobolev.toL2 p₀‖ * M_dψ := by
          rw [abs_mul, abs_neg, ← Real.norm_eq_abs (deriv ψ t)]
          exact mul_le_mul h_v (hM_dψ t ht_cc) (norm_nonneg _) (mul_nonneg hR_nn (norm_nonneg _))
        have ht2 : |ψ t * gPdeFn L p (Φ_seq n t)| ≤ M_ψ * M_g := by
          rw [abs_mul, ← Real.norm_eq_abs (ψ t)]
          exact mul_le_mul (hM_ψ t ht_cc) hg_bd (abs_nonneg _)
            ((norm_nonneg (ψ t)).trans (hM_ψ t ht_cc))
        exact (abs_add_le _ _).trans (add_le_add ht1 ht2))
      (fun t ht ↦ (((ℓ.continuous.comp continuous_snd).mul continuous_const).add
        (continuous_const.mul (continuous_gPdeFn L p))).continuousAt.tendsto.comp
          (hΦ_tend ht.1.le))
    rw [setIntegral_Ioi_eq_intervalIntegral hT.le fun t ht ↦ by
        rw [(hT_zero t ht).1, (hT_zero t ht).2, neg_zero, mul_zero, zero_mul, add_zero],
      intervalIntegral.integral_of_le hT.le]
    simpa only [F_lim, ℓ, l2InnerM_CLM_apply, gPdeFn_eq, p₀] using hlim0
  have hΦ_kin : ∀ (p : HPerM L 1) (ψ : ℝ → ℝ),
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ → Function.support ψ ⊆ Set.Ioi 0 →
        ∫ t in Set.Ioi (0 : ℝ),
          (l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (Φ t).1.1)
              (PeriodicSobolev.toLower (by omega : 0 ≤ 1) p.1) * (-deriv ψ t) -
            ψ t * l2Inner L (Φ t).2.1 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) p.1)) = 0 := by
    intro p ψ hψ hsupp hsub
    obtain ⟨T, hT, hT_zero⟩ := exists_upper_bound_support hsupp
    let p₀ : L2Per L := PeriodicSobolev.toLower (by omega : 0 ≤ 1) p.1
    let ℓ := l2InnerM_CLM L p₀
    let G_n (n : ℕ) (t : ℝ) : ℝ :=
      ℓ (toLowerHPerM (by omega : 0 ≤ 1) (Φ_seq n t).1) * (-deriv ψ t) - ψ t * ℓ (Φ_seq n t).2
    let G_lim (t : ℝ) : ℝ :=
      ℓ (toLowerHPerM (by omega : 0 ≤ 1) (Φ t).1) * (-deriv ψ t) - ψ t * ℓ (Φ t).2
    obtain ⟨M_ψ, hM_ψ⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ.continuous.continuousOn
    obtain ⟨M_dψ, hM_dψ⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hψ.continuous_deriv (by simp)).continuousOn
    have hlim0 := pass_lim (F_n := G_n) (F_lim := G_lim)
      (C := R * ‖PeriodicSobolev.toL2 p₀‖ * M_dψ + M_ψ * (R * ‖PeriodicSobolev.toL2 p₀‖))
      (fun n ↦ ((((ℓ ∘L toLowerHPerM (by omega : 0 ≤ 1)).continuous.comp
          continuous_fst |>.comp_continuousOn ((hΦ_cont_seq n).mono Icc_subset_Ici_self)).mul
          ((hψ.continuous_deriv (by simp)).neg).continuousOn)).sub
          (hψ.continuous.continuousOn.mul ((ℓ.continuous.comp continuous_snd).comp_continuousOn
            ((hΦ_cont_seq n).mono Icc_subset_Ici_self))))
      (fun n ↦ by
        have h0 := (strongSolution_weak_clauses (hW_seq n).1 p ψ hψ hsupp hsub).2
        rw [setIntegral_Ioi_eq_intervalIntegral hT.le fun t ht ↦ by
            rw [(hT_zero t ht).1, (hT_zero t ht).2, neg_zero, mul_zero, zero_mul, sub_zero],
          intervalIntegral.integral_of_le hT.le] at h0
        simpa only [G_n, ℓ, l2InnerM_CLM_apply, coe_toLowerHPerM] using h0)
      (fun n t ht ↦ by
        have ht_cc : t ∈ Set.Icc 0 T := Ioc_subset_Icc_self ht
        obtain ⟨hR1, hR2⟩ := hΦ_bd n ht.1.le
        have h_u : |ℓ (toLowerHPerM (by omega : 0 ≤ 1) (Φ_seq n t).1)| ≤
            R * ‖PeriodicSobolev.toL2 p₀‖ := by
          rw [l2InnerM_CLM_apply, coe_toLowerHPerM, l2Inner_def, PeriodicSobolev.toL2_toLower]
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right ((PeriodicSobolev.norm_toL2_le _).trans hR1)
              (norm_nonneg _))
        have h_v : |ℓ (Φ_seq n t).2| ≤ R * ‖PeriodicSobolev.toL2 p₀‖ := by
          rw [l2InnerM_CLM_apply, l2Inner_def]
          exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
            (by rw [norm_toL2_eq_norm_L2Per]; exact hR2) (norm_nonneg _))
        rw [Real.norm_eq_abs]
        have ht1 : |ℓ (toLowerHPerM (by omega : 0 ≤ 1) (Φ_seq n t).1) * (-deriv ψ t)| ≤
            R * ‖PeriodicSobolev.toL2 p₀‖ * M_dψ := by
          rw [abs_mul, abs_neg, ← Real.norm_eq_abs (deriv ψ t)]
          exact mul_le_mul h_u (hM_dψ t ht_cc) (norm_nonneg _) (mul_nonneg hR_nn (norm_nonneg _))
        have ht2 : |ψ t * ℓ (Φ_seq n t).2| ≤ M_ψ * (R * ‖PeriodicSobolev.toL2 p₀‖) := by
          rw [abs_mul, ← Real.norm_eq_abs (ψ t)]
          exact mul_le_mul (hM_ψ t ht_cc) h_v (abs_nonneg _)
            ((norm_nonneg (ψ t)).trans (hM_ψ t ht_cc))
        exact (abs_sub _ _).trans (add_le_add ht1 ht2))
      (fun t ht ↦ (((((ℓ ∘L toLowerHPerM (by omega : 0 ≤ 1)).continuous.comp
        continuous_fst).mul continuous_const)).sub (continuous_const.mul
          (ℓ.continuous.comp continuous_snd))).continuousAt.tendsto.comp (hΦ_tend ht.1.le))
    rw [setIntegral_Ioi_eq_intervalIntegral hT.le fun t ht ↦ by
        rw [(hT_zero t ht).1, (hT_zero t ht).2, neg_zero, mul_zero, zero_mul, sub_zero],
      intervalIntegral.integral_of_le hT.le]
    simpa only [G_lim, ℓ, l2InnerM_CLM_apply, coe_toLowerHPerM] using hlim0
  exact ⟨Φ, (IsGlobalWeakSolutionCPKG_def L U₀ Φ).2 ⟨hΦ_cont, hΦ0,
    hcons_fn (continuous_energyFunctional L) fun n t ht ↦ (hEF_seq n ht).1,
    hcons_fn (continuous_momentumFunctional L) fun n t ht ↦ (hEF_seq n ht).2,
    hΦ_pde, hΦ_kin⟩⟩

end WeakExistence

/-! ### 5. Uniqueness of Global Weak Solutions and Theorem 1.3 (`\label{lwpthm2}`) -/

section WeakUniqueness

private theorem intervalIntegral_finset_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ S, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ S, f i t = ∑ i ∈ S, ∫ t in a..b, f i t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    have hfS : ∀ j ∈ S, IntervalIntegrable (f j) volume a b :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have h2 : IntervalIntegrable (fun t ↦ ∑ j ∈ S, f j t) volume a b := by
      clear hf ih hi i
      induction S using Finset.induction_on with
      | empty => simp
      | insert j S' hj ih' =>
        simp only [Finset.sum_insert hj]
        exact (hfS j (Finset.mem_insert_self j S')).add
          (ih' fun k hk ↦ hfS k (Finset.mem_insert_of_mem hk))
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i S)) h2, ih hfS]

private theorem lwpthm2_unique {L : ℝ} [hL : Fact (0 < L)] {U₀ : EnergySpace L}
    {Φ Ψ : ℝ → EnergySpace L} (hΦ : IsGlobalWeakSolutionCPKG L U₀ Φ)
    (hΨ : IsGlobalWeakSolutionCPKG L U₀ Ψ) :
    Set.EqOn Φ Ψ (Set.Ici 0) := by
  obtain ⟨hΦ_cont, hΦ_0, _, _, hΦ_pde, hΦ_kin⟩ := (IsGlobalWeakSolutionCPKG_def L U₀ Φ).1 hΦ
  obtain ⟨hΨ_cont, hΨ_0, _, _, hΨ_pde, hΨ_kin⟩ := (IsGlobalWeakSolutionCPKG_def L U₀ Ψ).1 hΨ
  intro t_pt ht_pt
  let T : ℝ := t_pt + 1
  have hT : 0 < T := by dsimp only [T]; linarith [show 0 ≤ t_pt from ht_pt]
  let w : ℝ → HPerM L 1 := fun s ↦ (Φ s).1 - (Ψ s).1
  let v : ℝ → L2PerM L := fun s ↦ (Φ s).2 - (Ψ s).2
  let q : ℝ → L2PerM L := fun s ↦ cubicFluctL2M L (Φ s).1 - cubicFluctL2M L (Ψ s).1
  have hw_cont : ContinuousOn w (Set.Ici 0) :=
    (continuous_fst.comp_continuousOn hΦ_cont).sub (continuous_fst.comp_continuousOn hΨ_cont)
  have hv_cont : ContinuousOn v (Set.Ici 0) :=
    (continuous_snd.comp_continuousOn hΦ_cont).sub (continuous_snd.comp_continuousOn hΨ_cont)
  have hq_cont : ContinuousOn q (Set.Ici 0) :=
    ((continuous_cubicFluctL2M L).comp continuous_fst |>.comp_continuousOn hΦ_cont).sub
      ((continuous_cubicFluctL2M L).comp continuous_fst |>.comp_continuousOn hΨ_cont)
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_fst.comp_continuousOn hΦ_cont).mono Icc_subset_Ici_self)
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_fst.comp_continuousOn hΨ_cont).mono Icc_subset_Ici_self)
  let R : ℝ := max (max R₁ R₂) 0
  let C_R : ℝ := (sobolevH1LInfConst L) ^ 2 * (3 * R ^ 2)
  let M : ℝ := max 3 (2 + C_R ^ 2)
  have h2L : (2 * L : ℝ) ≠ 0 := by linarith [hL.out]
  let wc (k : Fin 1 → ℤ) (s : ℝ) : ℝ := torusCosCoeff (w s).1.val k
  let ws (k : Fin 1 → ℤ) (s : ℝ) : ℝ := torusSinCoeff (w s).1.val k
  let vc (k : Fin 1 → ℤ) (s : ℝ) : ℝ := torusCosCoeff (v s).1.val k
  let vs (k : Fin 1 → ℤ) (s : ℝ) : ℝ := torusSinCoeff (v s).1.val k
  let qc (k : Fin 1 → ℤ) (s : ℝ) : ℝ := torusCosCoeff (q s).1.val k
  let qs (k : Fin 1 → ℤ) (s : ℝ) : ℝ := torusSinCoeff (q s).1.val k
  have hwc_cont := continuousOn_cosCoeff hw_cont
  have hws_cont := continuousOn_sinCoeff hw_cont
  have hvc_cont := continuousOn_cosCoeff hv_cont
  have hvs_cont := continuousOn_sinCoeff hv_cont
  have hqc_cont := continuousOn_cosCoeff hq_cont
  have hqs_cont := continuousOn_sinCoeff hq_cont
  have hkin_diff (p : HPerM L 1) (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ)
      (hsub : Function.support ψ ⊆ Set.Ioi 0) :
      ∫ s in Set.Ioi (0 : ℝ),
        (deriv ψ s * l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (w s).1)
            (PeriodicSobolev.toLower (by omega : 0 ≤ 1) p.1) +
          ψ s * l2Inner L (v s).1 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) p.1)) = 0 := by
    obtain ⟨T₀, hT₀, hT₀_z⟩ := exists_upper_bound_support hsupp
    let p₀ := PeriodicSobolev.toLower (by omega : 0 ≤ 1) p.1
    let ℓ := l2InnerM_CLM L p₀
    let mk_kin (F : ℝ → EnergySpace L) (s : ℝ) : ℝ :=
      ℓ (toLowerHPerM (by omega : 0 ≤ 1) (F s).1) * (-deriv ψ s) - ψ s * ℓ (F s).2
    have mk_int {F : ℝ → EnergySpace L} (hF : ContinuousOn F (Set.Ici 0)) :
        IntervalIntegrable (mk_kin F) volume 0 T₀ := by
      refine ContinuousOn.intervalIntegrable_of_Icc hT₀.le ?_
      have h1 : ContinuousOn (fun s ↦ ℓ (toLowerHPerM (by omega : 0 ≤ 1) (F s).1)) (Set.Icc 0 T₀) :=
        (ℓ ∘L toLowerHPerM (by omega : 0 ≤ 1)).continuous.comp continuous_fst |>.comp_continuousOn
          (hF.mono Icc_subset_Ici_self)
      have h2 : ContinuousOn (fun s ↦ ℓ (F s).2) (Set.Icc 0 T₀) :=
        (ℓ.continuous.comp continuous_snd).comp_continuousOn (hF.mono Icc_subset_Ici_self)
      exact (h1.mul ((hψ.continuous_deriv (by simp)).neg).continuousOn).sub
        (hψ.continuous.continuousOn.mul h2)
    have h1 : ∫ s in (0 : ℝ)..T₀, mk_kin Φ s = 0 := by
      rw [← setIntegral_Ioi_eq_intervalIntegral hT₀.le fun s hs ↦ by
        simp [mk_kin, (hT₀_z s hs).1, (hT₀_z s hs).2]]
      simpa only [mk_kin, ℓ, l2InnerM_CLM_apply, coe_toLowerHPerM] using
        hΦ_kin p ψ hψ hsupp hsub
    have h2 : ∫ s in (0 : ℝ)..T₀, mk_kin Ψ s = 0 := by
      rw [← setIntegral_Ioi_eq_intervalIntegral hT₀.le fun s hs ↦ by
        simp [mk_kin, (hT₀_z s hs).1, (hT₀_z s hs).2]]
      simpa only [mk_kin, ℓ, l2InnerM_CLM_apply, coe_toLowerHPerM] using
        hΨ_kin p ψ hψ hsupp hsub
    have hdiff := congrArg Neg.neg ((intervalIntegral.integral_sub (mk_int hΦ_cont)
      (mk_int hΨ_cont)).trans (by rw [h1, h2, sub_self]))
    rw [neg_zero, ← intervalIntegral.integral_neg] at hdiff
    rw [setIntegral_Ioi_eq_intervalIntegral hT₀.le fun s hs ↦ by
      simp [(hT₀_z s hs).1, (hT₀_z s hs).2]]
    refine Eq.trans ?_ hdiff; congr 1; ext s
    simp only [mk_kin, ℓ, l2InnerM_CLM_apply, coe_toLowerHPerM, w, v, l2Inner_def,
      AddSubgroupClass.coe_sub, map_sub, PeriodicSobolev.toL2.map_sub, inner_sub_left]
    ring
  have hpde_diff (p : HPerM L 1) (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ)
      (hsub : Function.support ψ ⊆ Set.Ioi 0) :
      ∫ s in Set.Ioi (0 : ℝ),
        (deriv ψ s * l2Inner L (v s).1 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) p.1) +
          ψ s * (-(l2Inner L (dxCLM L 0 (w s).1) (dxCLM L 0 p.1) -
            l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (w s).1)
              (PeriodicSobolev.toLower (by omega : 0 ≤ 1) p.1) +
            l2Inner L (q s).1 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) p.1)))) = 0 := by
    obtain ⟨T₀, hT₀, hT₀_z⟩ := exists_upper_bound_support hsupp
    let p₀ := PeriodicSobolev.toLower (by omega : 0 ≤ 1) p.1
    let ℓ := l2InnerM_CLM L p₀
    let gp := gPdeFn L p
    let mk_pde (F : ℝ → EnergySpace L) (s : ℝ) : ℝ := ℓ (F s).2 * (-deriv ψ s) + ψ s * gp (F s)
    have mk_int {F : ℝ → EnergySpace L} (hF : ContinuousOn F (Set.Ici 0)) :
        IntervalIntegrable (mk_pde F) volume 0 T₀ :=
      ((((ℓ.continuous.comp continuous_snd).comp_continuousOn (hF.mono Icc_subset_Ici_self)).mul
        ((hψ.continuous_deriv (by simp)).neg).continuousOn).add
          (hψ.continuous.continuousOn.mul ((continuous_gPdeFn L p).comp_continuousOn
            (hF.mono Icc_subset_Ici_self)))).intervalIntegrable_of_Icc hT₀.le
    have h1 : ∫ s in (0 : ℝ)..T₀, mk_pde Φ s = 0 := by
      rw [← setIntegral_Ioi_eq_intervalIntegral hT₀.le fun s hs ↦ by
        simp [mk_pde, (hT₀_z s hs).1, (hT₀_z s hs).2]]
      simpa only [mk_pde, ℓ, gp, l2InnerM_CLM_apply, gPdeFn_eq] using
        hΦ_pde p ψ hψ hsupp hsub
    have h2 : ∫ s in (0 : ℝ)..T₀, mk_pde Ψ s = 0 := by
      rw [← setIntegral_Ioi_eq_intervalIntegral hT₀.le fun s hs ↦ by
        simp [mk_pde, (hT₀_z s hs).1, (hT₀_z s hs).2]]
      simpa only [mk_pde, ℓ, gp, l2InnerM_CLM_apply, gPdeFn_eq] using
        hΨ_pde p ψ hψ hsupp hsub
    have hdiff := congrArg Neg.neg ((intervalIntegral.integral_sub (mk_int hΦ_cont)
      (mk_int hΨ_cont)).trans (by rw [h1, h2, sub_self]))
    rw [neg_zero, ← intervalIntegral.integral_neg] at hdiff
    rw [setIntegral_Ioi_eq_intervalIntegral hT₀.le fun s hs ↦ by
      simp [(hT₀_z s hs).1, (hT₀_z s hs).2]]
    refine Eq.trans ?_ hdiff; congr 1; ext s
    simp only [mk_pde, ℓ, gp, gPdeFn_def, l2InnerM_CLM_apply, w, v, q, l2Inner_def,
      AddSubgroupClass.coe_sub, map_sub, PeriodicSobolev.toL2.map_sub, inner_sub_left]
    ring
  have mk_der {f₁ g₁ : ℝ → ℝ} (hf₁ : ContinuousOn f₁ (Set.Ici 0))
      (hg₁ : ContinuousOn g₁ (Set.Ici 0))
      (hwk : ∀ (ψ : ℝ → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        Function.support ψ ⊆ Set.Ioi 0 →
          ∫ s in Set.Ioi (0 : ℝ), (deriv ψ s * (2 * L * f₁ s) + ψ s * (2 * L * g₁ s)) = 0) :
      ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt f₁ (g₁ s) (Set.Ici 0) s := by
    have hd := eq_integral_of_weak_deriv (hf₁.const_smul (2 * L)) (hg₁.const_smul (2 * L))
      fun ψ hψ hs hsub ↦ by simpa only [Pi.smul_apply, smul_eq_mul] using hwk ψ hψ hs hsub
    have hcongr : ∀ r, (2 * L)⁻¹ * ((2 * L) • f₁) r = f₁ r := fun r ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact inv_mul_cancel_left₀ h2L (f₁ r)
    intro s hs
    exact (((hd s hs).const_mul (2 * L)⁻¹).congr (fun r _ ↦ (hcongr r).symm)
      (hcongr s).symm).congr_deriv (by
        simp only [Pi.smul_apply, smul_eq_mul]; exact inv_mul_cancel_left₀ h2L (g₁ s))
  have hwc_der (k : Fin 1 → ℤ) (hk : k ≠ 0) :
      ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (wc k) (vc k s) (Set.Ici 0) s :=
    mk_der (hwc_cont k) (hvc_cont k) fun ψ hψ hsupp hsub ↦ by
      have h0 := hkin_diff (cosModeHPerM L k hk) ψ hψ hsupp hsub
      refine Eq.trans ?_ h0; congr 1; ext s
      rw [l2Inner_cosModeHPerM _ k hk, PeriodicSobolev.val_toLower,
        l2Inner_cosModeHPerM (v s).1 k hk]
  have hws_der (k : Fin 1 → ℤ) (hk : k ≠ 0) :
      ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (ws k) (vs k s) (Set.Ici 0) s :=
    mk_der (hws_cont k) (hvs_cont k) fun ψ hψ hsupp hsub ↦ by
      have h0 := hkin_diff (sinModeHPerM L k hk) ψ hψ hsupp hsub
      refine Eq.trans ?_ h0; congr 1; ext s
      rw [l2Inner_sinModeHPerM _ k hk, PeriodicSobolev.val_toLower,
        l2Inner_sinModeHPerM (v s).1 k hk]
  have hvc_der (k : Fin 1 → ℤ) (hk : k ≠ 0) :
      ∀ s ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt (vc k) (-periodicFreqSq L k * wc k s + wc k s - qc k s) (Set.Ici 0) s :=
    mk_der (hvc_cont k)
      (((continuousOn_const.mul (hwc_cont k)).add (hwc_cont k)).sub (hqc_cont k))
      fun ψ hψ hsupp hsub ↦ by
        have h0 := hpde_diff (cosModeHPerM L k hk) ψ hψ hsupp hsub
        refine Eq.trans ?_ h0; congr 1; ext s
        rw [l2Inner_cosModeHPerM (v s).1 k hk, l2Inner_dx_cosModeHPerM (w s).1 k hk,
          l2Inner_cosModeHPerM _ k hk, PeriodicSobolev.val_toLower,
          l2Inner_cosModeHPerM (q s).1 k hk]
        dsimp only [wc, vc, qc]; ring
  have hvs_der (k : Fin 1 → ℤ) (hk : k ≠ 0) :
      ∀ s ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt (vs k) (-periodicFreqSq L k * ws k s + ws k s - qs k s) (Set.Ici 0) s :=
    mk_der (hvs_cont k)
      (((continuousOn_const.mul (hws_cont k)).add (hws_cont k)).sub (hqs_cont k))
      fun ψ hψ hsupp hsub ↦ by
        have h0 := hpde_diff (sinModeHPerM L k hk) ψ hψ hsupp hsub
        refine Eq.trans ?_ h0; congr 1; ext s
        rw [l2Inner_sinModeHPerM (v s).1 k hk, l2Inner_dx_sinModeHPerM (w s).1 k hk,
          l2Inner_sinModeHPerM _ k hk, PeriodicSobolev.val_toLower,
          l2Inner_sinModeHPerM (q s).1 k hk]
        dsimp only [ws, vs, qs]; ring
  let e_k (k : Fin 1 → ℤ) (s : ℝ) : ℝ :=
    L * (1 + periodicFreqSq L k) * (wc k s ^ 2 + ws k s ^ 2) + L * (vc k s ^ 2 + vs k s ^ 2)
  let e_k' (k : Fin 1 → ℤ) (s : ℝ) : ℝ :=
    4 * L * (wc k s * vc k s + ws k s * vs k s) - 2 * L * (vc k s * qc k s + vs k s * qs k s)
  have hek_cont (k : Fin 1 → ℤ) : ContinuousOn (e_k' k) (Set.Ici 0) :=
    (continuousOn_const.mul (((hwc_cont k).mul (hvc_cont k)).add
      ((hws_cont k).mul (hvs_cont k)))).sub (continuousOn_const.mul
        (((hvc_cont k).mul (hqc_cont k)).add ((hvs_cont k).mul (hqs_cont k))))
  have hek_0 (k : Fin 1 → ℤ) : e_k k 0 = 0 := by
    have hw0 : w 0 = 0 := by dsimp only [w]; rw [hΦ_0, hΨ_0, sub_self]
    have hv0 : v 0 = 0 := by dsimp only [v]; rw [hΦ_0, hΨ_0, sub_self]
    dsimp only [e_k, wc, ws, vc, vs]
    rw [hw0, hv0, Submodule.coe_zero, Submodule.coe_zero, PeriodicSobolev.val_zero,
      PeriodicSobolev.val_zero, torusCosCoeff_zero_periodic hL.out,
      torusSinCoeff_zero_periodic hL.out]
    ring
  have hek_int (k : Fin 1 → ℤ) (hk : k ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
      e_k k t = ∫ s in (0 : ℝ)..t, e_k' k s := by
    have he_cont : ContinuousOn (e_k k) (Set.uIcc 0 t) := by
      rw [Set.uIcc_of_le ht]
      exact ((continuousOn_const.mul (((hwc_cont k).pow 2).add ((hws_cont k).pow 2))).add
        (continuousOn_const.mul (((hvc_cont k).pow 2).add ((hvs_cont k).pow 2)))).mono
          Icc_subset_Ici_self
    have he_der : ∀ s ∈ Set.Ioo (min 0 t) (max 0 t),
        HasDerivWithinAt (e_k k) (e_k' k s) (Set.Ioi s) s := fun s hs ↦ by
      rw [min_eq_left ht, max_eq_right ht] at hs
      have h1 := (((hwc_der k hk s hs.1.le).pow 2).add ((hws_der k hk s hs.1.le).pow 2)).const_mul
        (L * (1 + periodicFreqSq L k))
      have h2 := (((hvc_der k hk s hs.1.le).pow 2).add ((hvs_der k hk s hs.1.le).pow 2)).const_mul L
      exact ((h1.add h2).mono fun (y : ℝ) (hy : y ∈ Set.Ioi s) ↦ hs.1.le.trans hy.le).congr_deriv
        (by dsimp only [e_k']; ring)
    have hsub := intervalIntegral.integral_eq_sub_of_hasDeriv_right he_cont he_der
      (((hek_cont k).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht)
    rw [hek_0 k, sub_zero] at hsub
    exact hsub.symm
  let E_w (s : ℝ) : ℝ := ‖(w s).1‖ ^ 2 + ‖(v s).1‖ ^ 2
  have hEw_cont : ContinuousOn E_w (Set.Ici 0) :=
    ((continuous_norm.pow 2).comp continuous_subtype_val |>.comp_continuousOn hw_cont).add
      ((continuous_norm.pow 2).comp continuous_subtype_val |>.comp_continuousOn hv_cont)
  have hEw_bound : ∀ t ∈ Set.Icc 0 T, E_w t ≤ M * ∫ s in (0 : ℝ)..t, E_w s := fun t ht ↦ by
    have hfin_bd : ∀ S : Finset (Fin 1 → ℤ), ∑ k ∈ S, e_k k t ≤ M * ∫ s in (0 : ℝ)..t, E_w s :=
      fun S ↦ by
        have hk0 : e_k 0 t = 0 := by
          have hwc0 : wc 0 t = 0 := by
            have hm := (mem_periodicZeroMeanSubspace_iff (w t).1).1 (w t).2
            rwa [isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply] at hm
          have hvc0 : vc 0 t = 0 := by
            have hm := (mem_periodicZeroMeanSubspace_iff (v t).1).1 (v t).2
            rwa [isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply] at hm
          dsimp only [e_k]; rw [hwc0, hvc0]; simp [ws, vs, torusSinCoeff_zero]
        have hsum_er : ∑ k ∈ S, e_k k t = ∑ k ∈ S.erase 0, e_k k t := by
          by_cases h0 : (0 : Fin 1 → ℤ) ∈ S
          · rw [← Finset.add_sum_erase S (fun k ↦ e_k k t) h0, hk0, zero_add]
          · rw [Finset.erase_eq_of_notMem h0]
        rw [hsum_er, Finset.sum_congr rfl fun k hk ↦ hek_int k (Finset.ne_of_mem_erase hk) ht.1,
          ← intervalIntegral_finset_sum _ _ fun k _ ↦
            ((hek_cont k).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.1]
        have hpt : ∀ s ∈ Set.Icc 0 t, ∑ k ∈ S.erase 0, e_k' k s ≤ M * E_w s := fun s hs ↦ by
          have hs_T : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
          have hL0 := hL.out.le
          have hnn_term : ∀ (m : ℕ) (z : HPer L m) k,
              0 ≤ L ^ 1 * (1 + periodicFreqSq L k) ^ m *
                (torusCosCoeff z.val k ^ 2 + torusSinCoeff z.val k ^ 2) := fun m z k ↦
            mul_nonneg (mul_nonneg (pow_nonneg hL0 1)
              (pow_nonneg (by linarith [one_le_one_add_periodicFreqSq L k]) m)) (by positivity)
          have hw_sum : ∑ k ∈ S.erase 0, L * (wc k s ^ 2 + ws k s ^ 2) ≤ ‖(w s).1‖ ^ 2 :=
            (Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hL0
                (one_le_one_add_periodicFreqSq L k)) (by positivity)).trans
              (by
                simpa only [pow_one] using
                  sum_le_hasSum (S.erase 0) (fun k _ ↦ hnn_term 1 (w s).1 k)
                    (PeriodicSobolev.hasSum_norm_sq (w s).1))
          have hv_sum : ∑ k ∈ S.erase 0, L * (vc k s ^ 2 + vs k s ^ 2) ≤ ‖(v s).1‖ ^ 2 := by
            simpa only [pow_one, pow_zero, mul_one] using
              sum_le_hasSum (S.erase 0) (fun k _ ↦ hnn_term 0 (v s).1 k)
                (PeriodicSobolev.hasSum_norm_sq (v s).1)
          have hq_sum : ∑ k ∈ S.erase 0, L * (qc k s ^ 2 + qs k s ^ 2) ≤ ‖(q s).1‖ ^ 2 := by
            simpa only [pow_one, pow_zero, mul_one] using
              sum_le_hasSum (S.erase 0) (fun k _ ↦ hnn_term 0 (q s).1 k)
                (PeriodicSobolev.hasSum_norm_sq (q s).1)
          have hq_bd : ‖(q s).1‖ ≤ C_R * ‖(w s).1‖ := by
            have h1 : ‖(Φ s).1‖ ≤ R :=
              (hR₁ s hs_T).trans ((le_max_left _ _).trans (le_max_left _ _))
            have h2 : ‖(Ψ s).1‖ ≤ R :=
              (hR₂ s hs_T).trans ((le_max_right _ _).trans (le_max_left _ _))
            have hpoly : ‖(Φ s).1‖ ^ 2 + ‖(Φ s).1‖ * ‖(Ψ s).1‖ + ‖(Ψ s).1‖ ^ 2 ≤ 3 * R ^ 2 := by
              nlinarith [norm_nonneg (Φ s).1, norm_nonneg (Ψ s).1, le_max_right (max R₁ R₂) 0]
            have hL2 : ‖PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1)
                ((Φ s).1.1 - (Ψ s).1.1))‖ ≤ ‖(w s).1‖ := by
              rw [PeriodicSobolev.toL2_toLower]
              exact (PeriodicSobolev.norm_toL2_le _).trans le_rfl
            change ‖cubicFluctL2M L (Φ s).1 - cubicFluctL2M L (Ψ s).1‖ ≤ _
            exact (norm_cubicFluctL2M_sub_le (Φ s).1 (Ψ s).1).trans
              (mul_le_mul (mul_le_mul_of_nonneg_left hpoly (sq_nonneg _)) hL2 (norm_nonneg _)
                (by dsimp only [C_R]; positivity))
          have hq_sq : ‖(q s).1‖ ^ 2 ≤ C_R ^ 2 * ‖(w s).1‖ ^ 2 := by
            have hCR0 : 0 ≤ C_R := by dsimp only [C_R]; positivity
            have := mul_self_le_mul_self (norm_nonneg (q s).1) hq_bd
            linarith [show (C_R * ‖(w s).1‖) * (C_R * ‖(w s).1‖) = C_R ^ 2 * ‖(w s).1‖ ^ 2 by ring,
              show ‖(q s).1‖ * ‖(q s).1‖ = ‖(q s).1‖ ^ 2 by ring]
          have hterm : ∀ k, e_k' k s ≤ 2 * (L * (wc k s ^ 2 + ws k s ^ 2)) +
              3 * (L * (vc k s ^ 2 + vs k s ^ 2)) + L * (qc k s ^ 2 + qs k s ^ 2) := fun k ↦ by
            dsimp only [e_k']
            nlinarith [hL.out, two_mul_le_add_sq (wc k s) (vc k s),
              two_mul_le_add_sq (ws k s) (vs k s), two_mul_le_add_sq (-vc k s) (qc k s),
              two_mul_le_add_sq (-vs k s) (qs k s)]
          calc ∑ k ∈ S.erase 0, e_k' k s
              ≤ ∑ k ∈ S.erase 0, (2 * (L * (wc k s ^ 2 + ws k s ^ 2)) +
                  3 * (L * (vc k s ^ 2 + vs k s ^ 2)) + L * (qc k s ^ 2 + qs k s ^ 2)) :=
                Finset.sum_le_sum fun k _ ↦ hterm k
            _ = 2 * ∑ k ∈ S.erase 0, L * (wc k s ^ 2 + ws k s ^ 2) +
                  3 * ∑ k ∈ S.erase 0, L * (vc k s ^ 2 + vs k s ^ 2) +
                  ∑ k ∈ S.erase 0, L * (qc k s ^ 2 + qs k s ^ 2) := by
                simp only [Finset.sum_add_distrib, Finset.mul_sum]
            _ ≤ 2 * ‖(w s).1‖ ^ 2 + 3 * ‖(v s).1‖ ^ 2 + C_R ^ 2 * ‖(w s).1‖ ^ 2 := by
                linarith [hq_sum.trans hq_sq]
            _ ≤ M * E_w s := by
                dsimp only [E_w, M]
                nlinarith [le_max_left (3 : ℝ) (2 + C_R ^ 2), le_max_right (3 : ℝ) (2 + C_R ^ 2),
                  sq_nonneg ‖(w s).1‖, sq_nonneg ‖(v s).1‖]
        have hint_sum : IntervalIntegrable (fun s ↦ ∑ k ∈ S.erase 0, e_k' k s) volume 0 t :=
          (continuousOn_sum (S.erase 0) e_k' fun k _ ↦
            (hek_cont k).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.1
        have hint_Ew : IntervalIntegrable (fun s ↦ M * E_w s) volume 0 t :=
          (continuousOn_const.mul (hEw_cont.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc
            ht.1
        exact (intervalIntegral.integral_mono_on ht.1 hint_sum hint_Ew hpt).trans_eq
          (intervalIntegral.integral_const_mul M E_w)
    have hhas : HasSum (fun k ↦ e_k k t) (E_w t) := by
      have h1 := PeriodicSobolev.hasSum_norm_sq (w t).1
      have h2 := PeriodicSobolev.hasSum_norm_sq (v t).1
      simpa only [e_k, E_w, pow_one, pow_zero, mul_one] using h1.add h2
    exact le_of_tendsto hhas (Eventually.of_forall hfin_bd)
  let F : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, E_w r
  let φ : ℝ → ℝ := fun s ↦ Real.exp (-M * s) * F s
  let φ' : ℝ → ℝ := fun s ↦ Real.exp (-M * s) * (E_w s - M * F s)
  have hF_cont : ContinuousOn F (Set.Ico 0 T) := by
    have hint : IntervalIntegrable E_w volume 0 T :=
      (hEw_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT.le
    have hc := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
    rw [Set.uIcc_of_le hT.le] at hc
    exact hc.mono Ico_subset_Icc_self
  have hφ_cont : ContinuousOn φ (Set.Ico 0 T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hF_cont
  have hφ0 : φ 0 ≤ 0 := by dsimp only [φ, F]; rw [intervalIntegral.integral_same, mul_zero]
  have hφ_der : ∀ s ∈ Set.Ico 0 T, HasDerivWithinAt φ (φ' s) (Set.Ico 0 T) s := fun s hs ↦ by
    have hs_cc : s ∈ Set.Icc 0 T := Ico_subset_Icc_self hs
    have hint_s : IntervalIntegrable E_w volume 0 s :=
      (hEw_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hs.1
    have : Fact (s ∈ Set.Icc 0 T) := ⟨hs_cc⟩
    have hmeas_s : StronglyMeasurableAtFilter E_w (𝓝[Set.Icc 0 T] s) volume :=
      (hEw_cont.mono Icc_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s
    have hF_d := (intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Icc 0 T)
      (t := Set.Icc 0 T) hint_s hmeas_s ((hEw_cont.mono Icc_subset_Ici_self) s hs_cc)).mono
        Ico_subset_Icc_self
    have hexp : HasDerivWithinAt (fun r ↦ Real.exp (-M * r)) (-M * Real.exp (-M * s))
        (Set.Ico 0 T) s := by
      have h1 := ((hasDerivAt_id s).const_mul (-M)).exp.hasDerivWithinAt (s := Set.Ico 0 T)
      simpa [Function.comp_def, mul_comm] using h1
    exact (hexp.mul hF_d).congr_deriv (by dsimp only [φ']; ring)
  have hφ'_bd : ∀ s ∈ Set.Ico 0 T, φ' s ≤ 0 * φ s := fun s hs ↦ by
    dsimp only [φ']; rw [zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr (hEw_bound s ⟨hs.1, hs.2.le⟩))
  have hgron := gronwall_of_derivWithin_Ico hφ_cont hφ0 hφ_der hφ'_bd
  have hFt : F t_pt ≤ 0 := by
    have hφt := hgron t_pt ⟨ht_pt, by dsimp only [T]; linarith⟩
    exact (mul_le_mul_iff_right₀ (Real.exp_pos (-M * t_pt))).mp
      (by simpa only [mul_zero] using hφt)
  have hEw_t : E_w t_pt ≤ 0 :=
    (hEw_bound t_pt ⟨ht_pt, by dsimp only [T]; linarith⟩).trans
      (mul_nonpos_of_nonneg_of_nonpos (by dsimp only [M]; positivity) hFt)
  have hw_eq0 : w t_pt = 0 := Subtype.ext (norm_eq_zero.mp (le_antisymm
    (by nlinarith [norm_nonneg (w t_pt).1, sq_nonneg ‖(v t_pt).1‖]) (norm_nonneg _)))
  have hv_eq0 : v t_pt = 0 := Subtype.ext (norm_eq_zero.mp (le_antisymm
    (by nlinarith [norm_nonneg (v t_pt).1, sq_nonneg ‖(w t_pt).1‖]) (norm_nonneg _)))
  exact Prod.ext (sub_eq_zero.mp hw_eq0) (sub_eq_zero.mp hv_eq0)

/-- **Theorem 1.3 (`\label{lwpthm2}`, lines 272–274, 481–536)**:
for every $L \in (0, 2\pi)$ and every initial datum $(\phi_0, \phi_1) \in Y =
H^1_{\mathrm{per}, m}([0, L]) \times L^2_{\mathrm{per}, m}([0, L])$, there exists a unique global
weak solution $\Phi = (\phi, \phi_t) \in C([0, +\infty), Y)$ of `\eqref{CPKG}`. -/
theorem lwpthm2 (L : ℝ) [Fact (0 < L)] (hL2pi : L < 2 * Real.pi) (U₀ : EnergySpace L) :
    ∃ Φ : ℝ → EnergySpace L,
      IsGlobalWeakSolutionCPKG L U₀ Φ ∧
      ∀ Φ' : ℝ → EnergySpace L, IsGlobalWeakSolutionCPKG L U₀ Φ' →
        Set.EqOn Φ Φ' (Set.Ici 0) :=
  ⟨(lwpthm2_exists hL2pi U₀).choose, (lwpthm2_exists hL2pi U₀).choose_spec,
    fun _ hΦ' ↦ lwpthm2_unique (lwpthm2_exists hL2pi U₀).choose_spec hΦ'⟩

end WeakUniqueness

/-! ### 6. Weak Formulation Equivalences (Remark 2.5, `\label{remweaksol}`) -/

section RemarkWeakSol

/-- **Remark 2.5 (`\label{remweaksol}`, lines 538–543)**:
(1) against any zero-mean test function $p \in H^1_{\mathrm{per}, m}([0, L])$, the spatial mean
projection $\frac{1}{L}\int_0^L \phi^3\,dx$ in `\eqref{zmphi4}` drops out;
(2) equivalently, the weak PDE integrand coincides with the `cubicFluctL2M` inner product;
(3) for continuous $\Phi : [0, +\infty) \to Y$, the weak kinematic equation holds if and only if
$\phi$ is strongly $C^1$ in $L^2_{\mathrm{per}, m}([0, L])$ on $[0, +\infty)$ with derivative
$\partial_t \phi = \phi_t$. -/
theorem remweaksol (L : ℝ) [Fact (0 < L)] :
    (∀ (φ p : HPerM L 1),
      ∫ x, ((φ.1.val : UnitAddTorus (Fin 1) → ℝ) x) ^ 3 *
          (p.1.val : UnitAddTorus (Fin 1) → ℝ) x ∂(periodicBoxMeasure 1 L) =
        l2Inner L (cubicFluctL2M L φ).1 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) p.1)) ∧
    (∀ (Φ : ℝ → EnergySpace L), ContinuousOn Φ (Set.Ici 0) →
      ((∀ (p : HPerM L 1) (ψ : ℝ → ℝ),
          ContDiff ℝ ∞ ψ → HasCompactSupport ψ → Function.support ψ ⊆ Set.Ioi 0 →
            ∫ t in Set.Ioi (0 : ℝ),
              (l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (Φ t).1.1)
                  (PeriodicSobolev.toLower (by omega : 0 ≤ 1) p.1) * (-deriv ψ t) -
                ψ t * l2Inner L (Φ t).2.1
                  (PeriodicSobolev.toLower (by omega : 0 ≤ 1) p.1)) = 0) ↔
        ∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt (fun s ↦ toLowerHPerM (by omega : 0 ≤ 1) (Φ s).1)
            (Φ t).2 (Set.Ici 0) t)) := by
  refine ⟨fun φ p ↦ (l2Inner_cubicFluctL2M_eq φ p).symm, fun Φ hΦ ↦ ⟨fun hweak ↦ ?_, fun hd ↦ ?_⟩⟩
  · let f : ℝ → L2PerM L := fun s ↦ toLowerHPerM (by omega : 0 ≤ 1) (Φ s).1
    let g : ℝ → L2PerM L := fun s ↦ (Φ s).2
    have hf : ContinuousOn f (Set.Ici 0) :=
      (toLowerHPerM (by omega : 0 ≤ 1)).continuous.comp continuous_fst |>.comp_continuousOn hΦ
    have hg : ContinuousOn g (Set.Ici 0) := continuous_snd.comp_continuousOn hΦ
    refine eq_integral_of_weak_deriv hf hg fun ψ hψ hsupp hsub ↦ ?_
    obtain ⟨T, hT, hT_z⟩ := exists_upper_bound_support hsupp
    let F : ℝ → L2PerM L := fun t ↦ deriv ψ t • f t + ψ t • g t
    have hI_ioc : IntegrableOn F (Set.Ioc 0 T) :=
      ((((hψ.continuous_deriv (by simp)).continuousOn.smul (hf.mono Icc_subset_Ici_self)).add
        (hψ.continuous.continuousOn.smul (hg.mono Icc_subset_Ici_self))).integrableOn_Icc).mono_set
        Ioc_subset_Icc_self
    have hI_ioi : IntegrableOn F (Set.Ioi T) :=
      IntegrableOn.congr_fun
        (MeasureTheory.integrableOn_zero :
          IntegrableOn (fun _ : ℝ ↦ (0 : L2PerM L)) (Set.Ioi T))
        (g := F)
        (fun t (ht : T < t) ↦ (by
          dsimp only [F]
          rw [(hT_z t ht.le).1, (hT_z t ht.le).2, zero_smul, zero_smul, add_zero] :
            F t = 0).symm)
        measurableSet_Ioi
    have hI_int : Integrable F (volume.restrict (Set.Ioi 0)) := by
      have hu := hI_ioc.union hI_ioi
      rwa [Set.Ioc_union_Ioi_eq_Ioi hT.le] at hu
    let I : L2PerM L := ∫ t in Set.Ioi (0 : ℝ), F t
    have mode_zero (p : HPerM L 1) :
        l2Inner L I.1 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) p.1) = 0 := by
      let ℓ := l2InnerM_CLM L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) p.1)
      rw [← l2InnerM_CLM_apply (PeriodicSobolev.toLower (by omega : 0 ≤ 1) p.1) I]
      rw [← ℓ.integral_comp_comm hI_int]
      have h0 := congrArg Neg.neg (hweak p ψ hψ hsupp hsub)
      rw [neg_zero, ← integral_neg] at h0
      refine Eq.trans ?_ h0; congr 1; ext t
      simp only [ℓ, F, map_add, map_smul, smul_eq_mul, l2InnerM_CLM_apply,
        f, g, coe_toLowerHPerM]
      ring
    exact eq_zero_of_inner_modes_eq_zero I
      (fun k hk ↦ mode_zero (cosModeHPerM L k hk)) (fun k hk ↦ mode_zero (sinModeHPerM L k hk))
  · intro p ψ hψ hsupp hsub
    obtain ⟨T, hT, hT_z⟩ := exists_upper_bound_support hsupp
    have hψ0 : ψ 0 = 0 := Function.notMem_support.mp fun h ↦ absurd (hsub h) (lt_irrefl 0)
    have hψT : ψ T = 0 := (hT_z T le_rfl).1
    let p₀ := PeriodicSobolev.toLower (by omega : 0 ≤ 1) p.1
    let ℓ := l2InnerM_CLM L p₀
    let u (s : ℝ) : ℝ := ℓ (toLowerHPerM (by omega : 0 ≤ 1) (Φ s).1)
    let u' (s : ℝ) : ℝ := ℓ (Φ s).2
    have hu_cont : ContinuousOn u (Set.Icc 0 T) :=
      (ℓ ∘L toLowerHPerM (by omega : 0 ≤ 1)).continuous.comp continuous_fst |>.comp_continuousOn
        (hΦ.mono Icc_subset_Ici_self)
    have hu'c : ContinuousOn u' (Set.Icc 0 T) :=
      (ℓ.continuous.comp continuous_snd).comp_continuousOn (hΦ.mono Icc_subset_Ici_self)
    have hu_der : ∀ s ∈ Set.uIcc 0 T, HasDerivWithinAt u (u' s) (Set.uIcc 0 T) s := fun s hs ↦ by
      rw [Set.uIcc_of_le hT.le] at hs ⊢
      exact ℓ.hasFDerivAt.comp_hasDerivWithinAt s ((hd s hs.1).mono Icc_subset_Ici_self)
    have hv_der : ∀ s ∈ Set.uIcc 0 T,
        HasDerivWithinAt (fun r ↦ -ψ r) (-deriv ψ s) (Set.uIcc 0 T) s := fun s _ ↦
      ((hψ.differentiable (by simp) s).hasDerivAt.neg).hasDerivWithinAt
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
      hu_der hv_der (hu'c.intervalIntegrable_of_Icc hT.le)
      (((hψ.continuous_deriv (by simp)).neg).continuousOn.intervalIntegrable_of_Icc hT.le)
    simp only [hψT, hψ0, neg_zero, mul_zero, sub_zero, zero_sub] at hibp
    rw [setIntegral_Ioi_eq_intervalIntegral hT.le fun t ht ↦ by
      rw [(hT_z t ht).1, (hT_z t ht).2, neg_zero, mul_zero, zero_mul, sub_zero]]
    have hu_int : IntervalIntegrable (fun t ↦ u t * (-deriv ψ t)) volume 0 T :=
      (hu_cont.mul ((hψ.continuous_deriv (by simp)).neg).continuousOn).intervalIntegrable_of_Icc
        hT.le
    have hv_int : IntervalIntegrable (fun t ↦ ψ t * u' t) volume 0 T :=
      (hψ.continuous.continuousOn.mul hu'c).intervalIntegrable_of_Icc hT.le
    have heq_sub : ∫ t in Set.Ioi (0 : ℝ),
        (l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (Φ t).1.1) p₀ * (-deriv ψ t) -
          ψ t * l2Inner L (Φ t).2.1 p₀) =
        ∫ t in (0 : ℝ)..T, (u t * (-deriv ψ t) - ψ t * u' t) := by
      rw [setIntegral_Ioi_eq_intervalIntegral hT.le fun t ht ↦ by
        rw [(hT_z t ht).1, (hT_z t ht).2, neg_zero, mul_zero, zero_mul, sub_zero]]
      congr 1; ext t
      simp only [u, u', ℓ, l2InnerM_CLM_apply, coe_toLowerHPerM]
    rw [← setIntegral_Ioi_eq_intervalIntegral hT.le fun t ht ↦ by
      rw [(hT_z t ht).1, (hT_z t ht).2, neg_zero, mul_zero, zero_mul, sub_zero], heq_sub,
      intervalIntegral.integral_sub hu_int hv_int, hibp]
    have h3 : (∫ t in (0 : ℝ)..T, u' t * (-ψ t)) = -∫ t in (0 : ℝ)..T, ψ t * u' t := by
      rw [← intervalIntegral.integral_neg]; congr 1; ext t; ring
    rw [h3]; ring

end RemarkWeakSol

end Papers.arxiv_2506_05547
