/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Guillermo Garrido, Maximiliano Lioi,
   Emilio Vilches, "Inexact Catching-Up Algorithm for Moreau's Sweeping Processes",
   arXiv:2501.04781, https://arxiv.org/abs/2501.04781. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04781.Defs

import Papers.arxiv_2501_04781.ApproxProjStability
import Papers.arxiv_2501_04781.CatchingUpScheme
import Papers.arxiv_2501_04781.ProxRegular
import Papers.arxiv_2501_04781.WeakCompactConvergence
import PaperLib.Analysis.ODE.LebesgueGronwall
import PaperLib.Analysis.ODE.SqrtDissipation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact

/-!
# Grönwall Bound, Normal-Cone Coincidence, and Uniqueness for Prox-Regular Sets

Helper lemmas and the uniqueness clause of Theorem 4.1 in Section 4 of Garrido–Lioi–Vilches
(`arXiv:2501.04781`):

- **Integral Grönwall bound (`norm_sq_le_of_isAbsolutelyContinuousOn_ae_inner_le`)**: $L^\infty$
  bound for $\|u(t)\|^2$ along an absolutely continuous curve satisfying
  $2\langle u(t), \dot{u}(t)\rangle \le A + w(t)\|u(t)\|^2$ a.e. on $[0, T]$.
- **Prox-regular normal-cone coincidence
  (`clarkeNormalCone_eq_proximalNormalCone_of_isUniformlyProxRegular`)**: Equality of Clarke and
  proximal normal cones for $\rho$-uniformly prox-regular sets ($\rho > 0$).
- **Theorem 4.1 uniqueness (`isSweepingProcessSol_unique_of_isUniformlyProxRegular`)**:
  Uniqueness of solutions to Eq. (6) when $C(t)$ is $\rho$-uniformly prox-regular,
  $F(t, \cdot)$ satisfies Eq. (15) on bounded balls, and
  $\sup_{y \in F(t, x)} \|y\| \le c(t)(\|x\| + 1)$ for all $x \in \mathcal{H}$ and a.e.
  $t \in [0, T]$.

## Main declarations

- `Papers.arxiv_2501_04781.norm_sq_le_of_isAbsolutelyContinuousOn_ae_inner_le`
- `Papers.arxiv_2501_04781.clarkeNormalCone_eq_proximalNormalCone_of_isUniformlyProxRegular`
- `Papers.arxiv_2501_04781.isSweepingProcessSol_unique_of_isUniformlyProxRegular`

## Source correspondence

- `Inexact_Catching-Up_Algorithm_for_Moreau_s_Sweeping_Processes_arxiv.tex` (`arXiv:2501.04781`):
  - Section 4, Theorem 4.1 (uniqueness).

## Formalization Notes

None.
-/

public section

open Filter intervalIntegral MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2501_04781

/-! ### Integral Grönwall Bound and Coincidence of Normal Cones -/

section GronwallAndNormalCone

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Integral Grönwall bound for `‖u t‖ ^ 2` along an absolutely continuous curve `u` on `[0, T]`
satisfying `2 * ⟪u t, du⟫ ≤ A + w t * ‖u t‖ ^ 2` almost everywhere on `[0, T]`. -/
lemma norm_sq_le_of_isAbsolutelyContinuousOn_ae_inner_le {T C A : ℝ}
    (hT : 0 < T) (hC : 0 ≤ C) (hA : 0 ≤ A)
    {u : ℝ → H} (hu_ac : ODE.IsAbsolutelyContinuousOn u 0 T)
    (hu0 : ‖u 0‖ ^ 2 ≤ C)
    {w : ℝ → ℝ} (hw_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ w t)
    (hw_int : IntervalIntegrable w volume 0 T)
    (hderiv : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
      ∀ du : H, HasDerivAt u du t → 2 * ⟪u t, du⟫ ≤ A + w t * ‖u t‖ ^ 2) :
    ∀ t ∈ Set.Icc 0 T, ‖u t‖ ^ 2 ≤ (C + A * T) * Real.exp (∫ s in (0 : ℝ)..t, w s) := by
  let V : ℝ → ℝ := fun s ↦ ‖u s‖ ^ 2
  have hV_ac : ODE.IsAbsolutelyContinuousOn V 0 T :=
    ODE.isAbsolutelyContinuousOn_norm_sq hT.le hu_ac
  have hV_cont : ContinuousOn V (Set.Icc 0 T) := hV_ac.continuousOn hT.le
  have hV_int : IntervalIntegrable (deriv V) volume 0 T :=
    hV_ac.intervalIntegrable_deriv hT.le
  have hV_ftc : ∀ t ∈ Set.Icc 0 T, V t = V 0 + ∫ s in (0 : ℝ)..t, deriv V s := by
    intro t ht
    have h := (hV_ac.mono le_rfl ht.1 ht.2).integral_deriv_eq_sub ht.1
    linarith
  have hwV_int : IntervalIntegrable (fun s ↦ w s * V s) volume 0 T := by
    have h1 : IntervalIntegrable (fun s ↦ V s * w s) volume 0 T :=
      hw_int.continuousOn_mul (by rwa [Set.uIcc_of_le hT.le])
    exact ⟨h1.1.congr_fun (fun s _ ↦ mul_comm _ _) measurableSet_Ioc,
      h1.2.congr_fun (fun s _ ↦ mul_comm _ _) measurableSet_Ioc⟩
  have hV_ae_deriv : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), deriv V s ≤ A + w s * V s := by
    filter_upwards [ODE.ae_deriv_norm_sq hT.le hu_ac,
      hu_ac.ae_hasDerivAt_deriv hT.le, hderiv] with s hs_eq hs_du hs_in
    rw [hs_eq]
    exact hs_in (deriv u s) hs_du
  have hV_int_bound : ∀ t ∈ Set.Icc 0 T, V t ≤ (C + A * T) + ∫ s in Set.Ioo 0 t, w s * V s := by
    intro t ht
    have hsub_t : Set.uIcc 0 t ⊆ Set.uIcc 0 T :=
      Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [Set.uIcc_of_le hT.le])
    have hae_Ioc : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 t)), deriv V s ≤ A + w s * V s := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [ae_restrict_iff' measurableSet_Icc |>.mp hV_ae_deriv] with s hs hmem
      exact hs (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2) hmem)
    have hint_rhs : IntervalIntegrable (fun s ↦ A + w s * V s) volume 0 t :=
      intervalIntegrable_const.add (hwV_int.mono_set hsub_t)
    have hmono : ∫ s in (0 : ℝ)..t, deriv V s ≤ ∫ s in (0 : ℝ)..t, (A + w s * V s) := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      exact MeasureTheory.integral_mono_ae (hV_int.mono_set hsub_t).1 hint_rhs.1 hae_Ioc
    rw [intervalIntegral.integral_add intervalIntegrable_const (hwV_int.mono_set hsub_t),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm t A] at hmono
    have hAT : A * t ≤ A * T := mul_le_mul_of_nonneg_left ht.2 hA
    have hIoo : ∫ s in (0 : ℝ)..t, w s * V s = ∫ s in Set.Ioo 0 t, w s * V s := by
      rw [intervalIntegral.integral_of_le ht.1, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hV0 : V 0 ≤ C := hu0
    linarith [hV_ftc t ht]
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hV_cont
  have hw_Ioo : IntegrableOn w (Set.Ioo 0 T) volume :=
    hw_int.1.mono_set Set.Ioo_subset_Ioc_self
  have hae_gron : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      V t ≤ (C + A * T) * Real.exp (∫ s in Set.Ioo 0 t, max (w s) 0) :=
    MeasureTheory.ae_le_mul_exp_of_ae_le_add_setIntegral (by positivity)
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      ⟨B, by
        rw [ae_restrict_iff' measurableSet_Ioo]
        filter_upwards with t ht
        have h1 := hB t (Set.Ioo_subset_Icc_self ht)
        rw [Real.norm_of_nonneg (sq_nonneg _)] at h1
        exact h1⟩
      hw_Ioo
      (by
        rw [ae_restrict_iff' measurableSet_Ioo]
        filter_upwards with t ht
        exact hV_int_bound t (Set.Ioo_subset_Icc_self ht))
  have hint_eq : ∀ t ∈ Set.Icc 0 T,
      ∫ s in Set.Ioo 0 t, max (w s) 0 = ∫ s in (0 : ℝ)..t, w s := by
    intro t ht
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hs
    have hs_mem : s ∈ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2 hs
    exact max_eq_left (hw_nn s hs_mem)
  let R : ℝ → ℝ := fun t ↦ (C + A * T) * Real.exp (∫ s in (0 : ℝ)..t, w s)
  have hprim_cont : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, w s) (Set.Icc 0 T) :=
    (ODE.isAbsolutelyContinuousOn_iff.mpr ⟨w, hw_int, fun t _ ↦ by simp⟩).continuousOn hT.le
  have hR_cont : ContinuousOn R (Set.Icc 0 T) :=
    continuousOn_const.mul (Real.continuous_exp.comp_continuousOn hprim_cont)
  have hae_VR : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), V t ≤ R t := by
    rw [ae_restrict_iff' measurableSet_Ioo] at hae_gron ⊢
    filter_upwards [hae_gron] with t ht_le ht_mem
    have h1 := ht_le ht_mem
    rwa [hint_eq t (Set.Ioo_subset_Icc_self ht_mem)] at h1
  intro t ht
  by_contra hnot
  push Not at hnot
  have hcont_diff : ContinuousWithinAt (fun s ↦ V s - R s) (Set.Icc 0 T) t :=
    (hV_cont.continuousWithinAt ht).sub (hR_cont.continuousWithinAt ht)
  have hnhds : {s : ℝ | 0 < V s - R s} ∈ 𝓝[Set.Icc 0 T] t :=
    hcont_diff (Ioi_mem_nhds (sub_pos.mpr hnot))
  rw [Metric.mem_nhdsWithin_iff] at hnhds
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hnhds
  let s₀ : ℝ := if t < T / 2 then min (t + δ / 2) (T / 2) else max (t - δ / 2) (T / 2)
  have hs₀_Ioo : s₀ ∈ Set.Ioo 0 T := by
    dsimp [s₀]
    split_ifs with hlt
    · refine ⟨lt_of_le_of_lt ht.1 (lt_min (by linarith) (by linarith)),
        lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
    · push Not at hlt
      have ht2 : t ≤ T := ht.2
      refine ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _),
        max_lt (by linarith) (by linarith)⟩
  have hs₀_ball : s₀ ∈ Metric.ball t δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp [s₀]
    split_ifs with hlt
    · constructor
      · have : t ≤ min (t + δ / 2) (T / 2) := le_min (by linarith) hlt.le
        linarith
      · have : min (t + δ / 2) (T / 2) ≤ t + δ / 2 := min_le_left _ _
        linarith
    · push Not at hlt
      constructor
      · have : t - δ / 2 ≤ max (t - δ / 2) (T / 2) := le_max_left _ _
        linarith
      · have : max (t - δ / 2) (T / 2) ≤ t := max_le (by linarith) hlt
        linarith
  have hU_open : IsOpen (Set.Ioo 0 T ∩ Metric.ball t δ) := isOpen_Ioo.inter Metric.isOpen_ball
  have hU_pos : 0 < volume (Set.Ioo 0 T ∩ Metric.ball t δ) :=
    hU_open.measure_pos volume ⟨s₀, hs₀_Ioo, hs₀_ball⟩
  have hzero : volume (Set.Ioo 0 T ∩ {s : ℝ | ¬ V s ≤ R s}) = 0 := by
    rwa [ae_iff, Measure.restrict_apply' measurableSet_Ioo, Set.inter_comm] at hae_VR
  have hsub_compl : Set.Ioo 0 T ∩ Metric.ball t δ ⊆ Set.Ioo 0 T ∩ {s : ℝ | ¬ V s ≤ R s} := by
    rintro s ⟨hs_Ioo, hs_ball⟩
    refine ⟨hs_Ioo, not_le.mpr ?_⟩
    have h1 := hδ_sub ⟨hs_ball, Set.Ioo_subset_Icc_self hs_Ioo⟩
    dsimp at h1
    linarith
  exact (ne_of_gt (lt_of_lt_of_le hU_pos (measure_mono hsub_compl))) hzero

omit [CompleteSpace H] in
/-- For a `ρ`-uniformly prox-regular set `S` (`0 < ρ`), `proximalNormalCone S x` is closed at
every `x ∈ S`. -/
lemma IsUniformlyProxRegular.isClosed_proximalNormalCone {ρ : ℝ≥0∞} {S : Set H}
    (hS : IsUniformlyProxRegular ρ S) (hρ : 0 < ρ) {x : H} (hx : x ∈ S) :
    IsClosed (proximalNormalCone S x) := by
  let r : ℝ := if ρ = ⊤ then 1 else ρ.toReal
  have hr_pos : 0 < r := by
    dsimp [r]
    split_ifs with htop
    · exact zero_lt_one
    · exact ENNReal.toReal_pos hρ.ne' htop
  have hr_le : ENNReal.ofReal r ≤ ρ := by
    dsimp [r]
    split_ifs with htop
    · subst htop; exact le_top
    · exact (ENNReal.ofReal_toReal htop).le
  have heq : proximalNormalCone S x =
      ⋂ x' ∈ S, {v : H | ⟪v, x' - x⟫ ≤ (‖v‖ / (2 * r)) * ‖x' - x‖ ^ 2} := by
    ext v
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun hv x' hx' ↦ hS.2 x hx v hv x' hx' r hr_pos hr_le, fun hall ↦ ?_⟩
    rw [mem_proximalNormalCone_iff]
    refine ⟨hx, ‖v‖ / (2 * r), by positivity, 1, zero_lt_one, fun x' hx' ↦ hall x' hx'.1⟩
  rw [heq]
  refine isClosed_biInter fun x' _ ↦ ?_
  have hcont : Continuous (fun v : H ↦ ⟪v, x' - x⟫) := continuous_id.inner continuous_const
  exact isClosed_le hcont ((continuous_norm.div_const (2 * r)).mul continuous_const)

omit [CompleteSpace H] in
/-- For a `ρ`-uniformly prox-regular set `S` (`0 < ρ`), `proximalNormalCone S x` is convex at
every `x ∈ S`. -/
lemma IsUniformlyProxRegular.convex_proximalNormalCone {ρ : ℝ≥0∞} {S : Set H}
    (hS : IsUniformlyProxRegular ρ S) (hρ : 0 < ρ) {x : H} (hx : x ∈ S) :
    Convex ℝ (proximalNormalCone S x) := by
  let r : ℝ := if ρ = ⊤ then 1 else ρ.toReal
  have hr_pos : 0 < r := by
    dsimp [r]
    split_ifs with htop
    · exact zero_lt_one
    · exact ENNReal.toReal_pos hρ.ne' htop
  have hr_le : ENNReal.ofReal r ≤ ρ := by
    dsimp [r]
    split_ifs with htop
    · subst htop; exact le_top
    · exact (ENNReal.ofReal_toReal htop).le
  intro v₁ hv₁ v₂ hv₂ a b ha hb _
  rw [mem_proximalNormalCone_iff]
  refine ⟨hx, (a * ‖v₁‖ + b * ‖v₂‖) / (2 * r), by positivity, 1, zero_lt_one, fun x' ⟨hx', _⟩ ↦ ?_⟩
  have h1 := hS.2 x hx v₁ hv₁ x' hx' r hr_pos hr_le
  have h2 := hS.2 x hx v₂ hv₂ x' hx' r hr_pos hr_le
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  calc a * ⟪v₁, x' - x⟫ + b * ⟪v₂, x' - x⟫
      ≤ a * ((‖v₁‖ / (2 * r)) * ‖x' - x‖ ^ 2) + b * ((‖v₂‖ / (2 * r)) * ‖x' - x‖ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    _ = ((a * ‖v₁‖ + b * ‖v₂‖) / (2 * r)) * ‖x' - x‖ ^ 2 := by ring

/-- For a `ρ`-uniformly prox-regular set `S` (`0 < ρ`), the Clarke normal cone and proximal
normal cone coincide at every `x ∈ S`. -/
lemma clarkeNormalCone_eq_proximalNormalCone_of_isUniformlyProxRegular {ρ : ℝ≥0∞}
    {S : Set H} (hS : IsUniformlyProxRegular ρ S) (hρ : 0 < ρ) {x : H} (hx : x ∈ S) :
    VariationalAnalysis.clarkeNormalCone S x = proximalNormalCone S x := by
  refine Set.Subset.antisymm (fun v hv ↦ ?_) (proximalNormalCone_subset_clarkeNormalCone S x)
  by_contra hv_not
  obtain ⟨φ, α, hφ_lt, hα_lt⟩ := geometric_hahn_banach_closed_point
    (hS.convex_proximalNormalCone hρ hx) (hS.isClosed_proximalNormalCone hρ hx) hv_not
  let d : H := (InnerProductSpace.toDual ℝ H).symm φ
  have hφ_eq : ∀ z : H, φ z = ⟪z, d⟫ := fun z ↦ by
    have h1 : InnerProductSpace.toDual ℝ H d = φ :=
      (InnerProductSpace.toDual ℝ H).apply_symm_apply φ
    rw [← h1, InnerProductSpace.toDual_apply_apply, real_inner_comm]
  have hα_pos : 0 < α := by
    have h0 := hφ_lt 0 (zero_mem_proximalNormalCone_iff.mpr hx)
    rwa [map_zero] at h0
  have hvd_pos : 0 < ⟪v, d⟫ := by linarith [hφ_eq v]
  have hcone_le : ∀ w ∈ proximalNormalCone S x, ⟪w, d⟫ ≤ 0 := by
    intro w hw
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set t : ℝ := (α + 1) / ε
    have ht_pos : 0 < t := by dsimp [t]; positivity
    have htw := hφ_lt (t • w) (smul_mem_proximalNormalCone ht_pos.le hw)
    rw [hφ_eq, real_inner_smul_left] at htw
    have hmul : t * ⟪w, d⟫ ≤ t * (0 + ε) := by
      have : t * (0 + ε) = α + 1 := by
        rw [zero_add]; dsimp [t]; field_simp [hε.ne']
      linarith
    exact le_of_mul_le_mul_left hmul ht_pos
  have hd_tan : d ∈ VariationalAnalysis.clarkeTangentCone S x := by
    refine ⟨hx, fun ε hε ↦ ?_⟩
    let r : ℝ := if ρ = ⊤ then 1 else ρ.toReal
    have hr_pos : 0 < r := by
      dsimp [r]; split_ifs with htop
      · exact zero_lt_one
      · exact ENNReal.toReal_pos hρ.ne' htop
    have hr_le : ENNReal.ofReal r ≤ ρ := by
      dsimp [r]; split_ifs with htop
      · subst htop; exact le_top
      · exact (ENNReal.ofReal_toReal htop).le
    have hex_δ₁ : ∃ δ₁ > 0, ∀ p ∈ S ∩ Metric.ball x δ₁,
        ∀ w ∈ proximalNormalCone S p ∩ Metric.closedBall (0 : H) 1, ⟪w, d⟫ < ε / 2 := by
      by_contra hnot
      push Not at hnot
      choose p_seq hp_mem w_seq hw_mem hw_ge using fun k : ℕ ↦
        hnot (1 / ((k : ℝ) + 1)) (by positivity)
      have hp_lim : Tendsto p_seq atTop (𝓝 x) := by
        rw [Metric.tendsto_atTop]
        intro η hη
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
        refine ⟨N, fun k hk ↦ ?_⟩
        have h1 : dist (p_seq k) x < 1 / ((k : ℝ) + 1) := Metric.mem_ball.mp (hp_mem k).2
        have hk_ge : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        have h2 : 1 / ((k : ℝ) + 1) < η := by
          rw [div_lt_iff₀ (by positivity)]
          nlinarith [(div_lt_iff₀ hη).mp hN]
        exact h1.trans h2
      have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
        intro Φ
        let Φ' : StrongDual ℝ H :=
          { toLinearMap := Φ.toLinearMap.comp (InnerProductSpace.toDual ℝ H).toLinearMap
            cont := Φ.continuous.comp (InnerProductSpace.toDual ℝ H).continuous }
        refine ⟨(InnerProductSpace.toDual ℝ H).symm Φ', ?_⟩
        ext ψ
        let y : H := (InnerProductSpace.toDual ℝ H).symm ψ
        have hy : InnerProductSpace.toDual ℝ H y = ψ :=
          (InnerProductSpace.toDual ℝ H).apply_symm_apply ψ
        change ψ ((InnerProductSpace.toDual ℝ H).symm Φ') = Φ ψ
        rw [← hy, InnerProductSpace.toDual_apply_apply, real_inner_comm,
          ← InnerProductSpace.toDual_apply_apply, (InnerProductSpace.toDual ℝ H).apply_symm_apply]
        rfl
      have hcomp : IsCompact (toWeakSpace ℝ H '' Metric.closedBall (0 : H) 1) :=
        TauCeti.isCompact_toWeakSpace_closedBall hrefl 0 1
      have hle_p : Filter.map (fun k ↦ toWeakSpace ℝ H (w_seq k)) atTop ≤
          Filter.principal (toWeakSpace ℝ H '' Metric.closedBall (0 : H) 1) :=
        Filter.le_principal_iff.mpr (Filter.eventually_map.mpr (Filter.Eventually.of_forall fun k ↦
          ⟨w_seq k, (hw_mem k).2, rfl⟩))
      obtain ⟨ww₀, _, hclust⟩ := hcomp.exists_clusterPt hle_p
      let w₀ : H := (toWeakSpace ℝ H).symm ww₀
      have hww₀ : toWeakSpace ℝ H w₀ = ww₀ := (toWeakSpace ℝ H).apply_symm_apply ww₀
      rw [← hww₀] at hclust
      have hw₀_cone : w₀ ∈ proximalNormalCone S x := by
        rw [mem_proximalNormalCone_iff]
        refine ⟨hx, 1 / (2 * r), by positivity, 1, zero_lt_one, fun x' ⟨hx', _⟩ ↦ ?_⟩
        refine le_of_forall_pos_le_add fun η hη ↦ ?_
        let W : Set (WeakSpace ℝ H) :=
          {q : WeakSpace ℝ H | |⟪w₀ - (toWeakSpace ℝ H).symm q, x' - x⟫| < η / 2}
        have hW_mem : W ∈ 𝓝 (toWeakSpace ℝ H w₀) := by
          have hcont_w : Continuous (fun q : WeakSpace ℝ H ↦
              |⟪w₀ - (toWeakSpace ℝ H).symm q, x' - x⟫|) := by
            have hlin : Continuous (fun q : WeakSpace ℝ H ↦
                ⟪x' - x, w₀⟫ - ⟪x' - x, (toWeakSpace ℝ H).symm q⟫) :=
              continuous_const.sub (WeakBilin.eval_continuous (topDualPairing ℝ H).flip
                (InnerProductSpace.toDual ℝ H (x' - x)))
            refine hlin.norm.congr fun q ↦ ?_
            rw [Real.norm_eq_abs, ← inner_sub_right, real_inner_comm]
          have h0 : |⟪w₀ - (toWeakSpace ℝ H).symm (toWeakSpace ℝ H w₀), x' - x⟫| < η / 2 := by
            simp [hη]
          exact hcont_w.continuousAt.preimage_mem_nhds (Iio_mem_nhds h0)
        have hev_p : ∀ᶠ k in atTop,
            (1 / (2 * r)) * ‖x' - p_seq k‖ ^ 2 + ‖x - p_seq k‖ ≤
              (1 / (2 * r)) * ‖x' - x‖ ^ 2 + η / 2 := by
          have hcont_p : Continuous (fun z : H ↦ (1 / (2 * r)) * ‖x' - z‖ ^ 2 + ‖x - z‖) :=
            (continuous_const.mul ((continuous_const.sub continuous_id).norm.pow 2)).add
              (continuous_const.sub continuous_id).norm
          have hlim_p := hcont_p.continuousAt.tendsto.comp hp_lim
          have h1 := hlim_p.eventually
            (Metric.ball_mem_nhds ((1 / (2 * r)) * ‖x' - x‖ ^ 2 + ‖x - x‖) (half_pos hη))
          filter_upwards [h1] with k hk
          dsimp only [Function.comp_apply] at hk
          rw [Real.dist_eq, sub_self, norm_zero, add_zero] at hk
          linarith [(abs_lt.mp hk).2]
        obtain ⟨k, hk_W, hk_p⟩ :=
          ((Filter.frequently_map.mp
            (hclust.frequently (Filter.eventually_mem_set.mpr hW_mem))).and_eventually hev_p).exists
        have hwk_n : ‖w_seq k‖ ≤ 1 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using (hw_mem k).2
        have hquad_k : ⟪w_seq k, x' - p_seq k⟫ ≤ (1 / (2 * r)) * ‖x' - p_seq k‖ ^ 2 := by
          have h1 := hS.2 (p_seq k) (hp_mem k).1 (w_seq k) (hw_mem k).1 x' hx' r hr_pos hr_le
          exact h1.trans (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hwk_n (by positivity)) (sq_nonneg _))
        have hwk_x : ⟪w_seq k, x' - x⟫ ≤ (1 / (2 * r)) * ‖x' - p_seq k‖ ^ 2 + ‖x - p_seq k‖ := by
          have hsplit : ⟪w_seq k, x' - x⟫ = ⟪w_seq k, x' - p_seq k⟫ + ⟪w_seq k, p_seq k - x⟫ := by
            rw [← inner_add_right, sub_add_sub_cancel]
          have hcs : ⟪w_seq k, p_seq k - x⟫ ≤ ‖x - p_seq k‖ := by
            rw [norm_sub_rev]
            exact (real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg (p_seq k - x)])
          linarith
        have hdiff_w : ⟪w₀, x' - x⟫ - ⟪w_seq k, x' - x⟫ < η / 2 := by
          rw [← inner_sub_left]
          exact lt_of_le_of_lt (le_abs_self _) (by simpa [W] using hk_W)
        linarith
      have hw₀_le : ⟪w₀, d⟫ ≤ 0 := hcone_le w₀ hw₀_cone
      have hW_d_mem : {q : WeakSpace ℝ H | |⟪w₀ - (toWeakSpace ℝ H).symm q, d⟫| < ε / 4} ∈
          𝓝 (toWeakSpace ℝ H w₀) := by
        have hcont_w : Continuous (fun q : WeakSpace ℝ H ↦
            |⟪w₀ - (toWeakSpace ℝ H).symm q, d⟫|) := by
          have hlin : Continuous (fun q : WeakSpace ℝ H ↦
              ⟪d, w₀⟫ - ⟪d, (toWeakSpace ℝ H).symm q⟫) :=
            continuous_const.sub (WeakBilin.eval_continuous (topDualPairing ℝ H).flip
              (InnerProductSpace.toDual ℝ H d))
          refine hlin.norm.congr fun q ↦ ?_
          rw [Real.norm_eq_abs, ← inner_sub_right, real_inner_comm]
        have h0 : |⟪w₀ - (toWeakSpace ℝ H).symm (toWeakSpace ℝ H w₀), d⟫| < ε / 4 := by
          simp [hε]
        exact hcont_w.continuousAt.preimage_mem_nhds (Iio_mem_nhds h0)
      obtain ⟨k, hk_Wd⟩ := (Filter.frequently_map.mp
        (hclust.frequently (Filter.eventually_mem_set.mpr hW_d_mem))).exists
      have hdiff_d : ⟪w_seq k, d⟫ - ⟪w₀, d⟫ < ε / 4 := by
        have h1 : |⟪w₀, d⟫ - ⟪w_seq k, d⟫| < ε / 4 := by
          rw [← inner_sub_left]; simpa using hk_Wd
        linarith [(abs_lt.mp h1).1]
      linarith [hw_ge k]
    obtain ⟨δ₁, hδ₁_pos, hδ₁_bound⟩ := hex_δ₁
    let M_d : ℝ := ‖d‖ + 1
    let δ₂ : ℝ := min (δ₁ / (3 * M_d)) (min (r / (2 * M_d)) (r * ε / (4 * M_d ^ 2)))
    have hδ₂_pos : 0 < δ₂ := by dsimp [δ₂]; positivity
    filter_upwards [prod_mem_prod
      (Filter.inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (Metric.ball_mem_nhds x (by positivity : 0 < δ₁ / 3))))
      (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hδ₂_pos)))] with
      p ⟨⟨hyS, hy_ball⟩, ht_pos, ht_lt⟩
    let z : H := p.1 + p.2 • d
    by_cases hzS : z ∈ S
    · exact ⟨d, by simpa using hε, hzS⟩
    · have hzy_norm : ‖z - p.1‖ = p.2 * ‖d‖ := by
        dsimp [z]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have hzy_lt_r : ‖z - p.1‖ < r := by
        have ht_le1 : p.2 ≤ r / (2 * M_d) :=
          ht_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
        calc ‖z - p.1‖ = p.2 * ‖d‖ := hzy_norm
          _ ≤ (r / (2 * M_d)) * M_d := mul_le_mul ht_le1 (by dsimp [M_d]; linarith)
              (norm_nonneg _) (by positivity)
          _ = r / 2 := by field_simp [show M_d ≠ 0 by dsimp [M_d]; positivity]
          _ < r := half_lt_self hr_pos
      have hz_en : z ∈ enlargement ρ S := by
        rw [mem_enlargement_iff]
        have h1 : Metric.infEDist z S ≤ edist z p.1 := Metric.infEDist_le_edist_of_mem hyS
        rw [edist_dist, dist_eq_norm] at h1
        exact lt_of_lt_of_le
          (lt_of_le_of_lt h1 ((ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr hzy_lt_r)) hr_le
      let q : H := Metric.nearestPointProj S z
      obtain ⟨z₀, hz₀, _⟩ := hS.existsUnique_mem_metricProjSet hρ hz_en
      have hq_proj : q ∈ Metric.metricProjSet S z :=
        Metric.nearestPointProj_mem_metricProjSet ⟨z₀, hz₀⟩
      obtain ⟨hqS, hzq_dist⟩ := Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hq_proj
      rw [dist_eq_norm] at hzq_dist
      have hzq_le_zy : ‖z - q‖ ≤ ‖z - p.1‖ := by
        rw [hzq_dist, ← dist_eq_norm]
        exact Metric.infDist_le_dist_of_mem hyS
      have hzq_pos : 0 < ‖z - q‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hzS (h ▸ hqS))
      have hq_ball : q ∈ Metric.ball x δ₁ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hyx : ‖p.1 - x‖ < δ₁ / 3 := by
          simpa [Metric.mem_ball, dist_eq_norm] using hy_ball
        have hzy_le_δ : ‖z - p.1‖ ≤ δ₁ / 3 := by
          have ht_le0 : p.2 ≤ δ₁ / (3 * M_d) := ht_lt.le.trans (min_le_left _ _)
          calc ‖z - p.1‖ = p.2 * ‖d‖ := hzy_norm
            _ ≤ (δ₁ / (3 * M_d)) * M_d := mul_le_mul ht_le0 (by dsimp [M_d]; linarith)
                (norm_nonneg _) (by positivity)
            _ = δ₁ / 3 := by field_simp [show M_d ≠ 0 by dsimp [M_d]; positivity]
        have htri : ‖q - x‖ ≤ ‖z - q‖ + ‖z - p.1‖ + ‖p.1 - x‖ := by
          calc ‖q - x‖ = ‖(p.1 - x) + (z - p.1) - (z - q)‖ := by congr 1; abel
            _ ≤ ‖(p.1 - x) + (z - p.1)‖ + ‖z - q‖ := norm_sub_le _ _
            _ ≤ ‖p.1 - x‖ + ‖z - p.1‖ + ‖z - q‖ := by gcongr; exact norm_add_le _ _
            _ = ‖z - q‖ + ‖z - p.1‖ + ‖p.1 - x‖ := by ring
        linarith
      have hzq_cone : z - q ∈ proximalNormalCone S q :=
        hS.sub_nearestPointProj_mem_proximalNormalCone hρ hz_en
      let w_z : H := ‖z - q‖⁻¹ • (z - q)
      have hw_z_mem : w_z ∈ proximalNormalCone S q ∩ Metric.closedBall (0 : H) 1 := by
        refine ⟨smul_mem_proximalNormalCone (inv_nonneg.mpr hzq_pos.le) hzq_cone, ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg
          (inv_nonneg.mpr hzq_pos.le), inv_mul_cancel₀ hzq_pos.ne']
      have hw_z_d : ⟪w_z, d⟫ < ε / 2 := hδ₁_bound q ⟨hqS, hq_ball⟩ w_z hw_z_mem
      have hzq_d : ⟪z - q, d⟫ ≤ ‖z - q‖ * (ε / 2) := by
        have h1 : ‖z - q‖⁻¹ * ⟪z - q, d⟫ ≤ ε / 2 := by
          rw [← real_inner_smul_left]; exact hw_z_d.le
        have h2 := mul_le_mul_of_nonneg_left h1 hzq_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hzq_pos.ne', one_mul] at h2
      have hzq_yq : ⟪z - q, p.1 - q⟫ ≤ ‖z - q‖ * ((p.2 * ε) / 2) := by
        have h1 := hS.2 q hqS (z - q) hzq_cone p.1 hyS r hr_pos hr_le
        have hyq_le : ‖p.1 - q‖ ≤ 2 * (p.2 * M_d) := by
          have htri : ‖p.1 - q‖ ≤ ‖z - q‖ + ‖z - p.1‖ := by
            calc ‖p.1 - q‖ = ‖(z - q) - (z - p.1)‖ := by congr 1; abel
              _ ≤ ‖z - q‖ + ‖z - p.1‖ := norm_sub_le _ _
          have h2 : ‖z - p.1‖ ≤ p.2 * M_d := by
            rw [hzy_norm]; exact mul_le_mul_of_nonneg_left (by dsimp [M_d]; linarith) ht_pos.le
          linarith
        have h2 : ‖p.1 - q‖ ^ 2 ≤ 4 * p.2 ^ 2 * M_d ^ 2 := by
          nlinarith [norm_nonneg (p.1 - q),
            show (2 * (p.2 * M_d)) ^ 2 = 4 * p.2 ^ 2 * M_d ^ 2 by ring]
        have ht_le2 : p.2 ≤ r * ε / (4 * M_d ^ 2) :=
          ht_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _))
        have h3 : (1 / (2 * r)) * (4 * p.2 ^ 2 * M_d ^ 2) ≤ (p.2 * ε) / 2 := by
          have hm : 4 * p.2 * M_d ^ 2 ≤ r * ε := by
            have := (le_div_iff₀ (by positivity : 0 < 4 * M_d ^ 2)).mp ht_le2
            linarith
          have hpos_p : 0 ≤ p.2 / (2 * r) := div_nonneg ht_pos.le (by positivity)
          calc (1 / (2 * r)) * (4 * p.2 ^ 2 * M_d ^ 2)
              = (p.2 / (2 * r)) * (4 * p.2 * M_d ^ 2) := by ring
            _ ≤ (p.2 / (2 * r)) * (r * ε) := mul_le_mul_of_nonneg_left hm hpos_p
            _ = (p.2 * ε) / 2 := by field_simp [hr_pos.ne']
        have hpos_inv : 0 ≤ 1 / (2 * r) := div_nonneg zero_le_one (mul_nonneg zero_le_two hr_pos.le)
        calc ⟪z - q, p.1 - q⟫ ≤ (‖z - q‖ / (2 * r)) * ‖p.1 - q‖ ^ 2 := h1
          _ = ‖z - q‖ * ((1 / (2 * r)) * ‖p.1 - q‖ ^ 2) := by ring
          _ ≤ ‖z - q‖ * ((1 / (2 * r)) * (4 * p.2 ^ 2 * M_d ^ 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hpos_inv) hzq_pos.le
          _ ≤ ‖z - q‖ * ((p.2 * ε) / 2) :=
              mul_le_mul_of_nonneg_left h3 hzq_pos.le
      have hzq_lt_pε : ‖z - q‖ < p.2 * ε := by
        have hstrict : p.2 * ⟪z - q, d⟫ < p.2 * (‖z - q‖ * (ε / 2)) := by
          refine mul_lt_mul_of_pos_left ?_ ht_pos
          have h1 : ‖z - q‖⁻¹ * ⟪z - q, d⟫ < ε / 2 := by
            rw [← real_inner_smul_left]; exact hw_z_d
          have h2 := mul_lt_mul_of_pos_left h1 hzq_pos
          rwa [← mul_assoc, mul_inv_cancel₀ hzq_pos.ne', one_mul] at h2
        have hsplit : z - q = (p.1 - q) + p.2 • d := by dsimp [z]; abel
        have hid : ‖z - q‖ ^ 2 = ⟪z - q, p.1 - q⟫ + p.2 * ⟪z - q, d⟫ := by
          calc ‖z - q‖ ^ 2 = ⟪z - q, z - q⟫ := (real_inner_self_eq_norm_sq _).symm
            _ = ⟪z - q, (p.1 - q) + p.2 • d⟫ := congrArg (inner ℝ (z - q)) hsplit
            _ = ⟪z - q, p.1 - q⟫ + p.2 * ⟪z - q, d⟫ := by
                rw [inner_add_right, real_inner_smul_right]
        have hlt_sq : ‖z - q‖ * ‖z - q‖ < ‖z - q‖ * (p.2 * ε) := by
          rw [← sq]
          linarith [show ‖z - q‖ * ((p.2 * ε) / 2) + p.2 * (‖z - q‖ * (ε / 2)) =
            ‖z - q‖ * (p.2 * ε) by ring]
        exact lt_of_mul_lt_mul_left hlt_sq hzq_pos.le
      refine ⟨p.2⁻¹ • (q - p.1), ?_, ?_⟩
      · rw [show p.2⁻¹ • (q - p.1) - d = -(p.2⁻¹ • (z - q)) by
          dsimp [z]; rw [smul_sub, smul_sub, smul_add, inv_smul_smul₀ ht_pos.ne']; abel]
        rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le),
          inv_mul_lt_iff₀ ht_pos]
        exact hzq_lt_pε
      · rw [smul_inv_smul₀ ht_pos.ne', add_sub_cancel]
        exact hqS
  exact not_lt_of_ge (Metric.mem_polarCone_iff.mp hv.2 d hd_tan) hvd_pos

/-- **Theorem 4.1 (Uniqueness, `arXiv:2501.04781`)**: when `C(t)` is `ρ`-uniformly prox-regular
(`0 < ρ`) for all `t ∈ [0, T]`, `F(t, ·)` satisfies the one-sided Lipschitz monotonicity condition
Eq. (15) on bounded balls, and `sup_{y ∈ F(t, x)} ‖y‖ ≤ c(t)(‖x‖ + 1)` for all
`x ∈ H` and a.e. `t ∈ [0, T]` with `c ∈ L¹([0, T]; ℝ₊)`, Eq. (6) has at
most one solution on `[0, T]`. -/
theorem isSweepingProcessSol_unique_of_isUniformlyProxRegular
    {C : ℝ → Set H} {F : ℝ → H → Set H} {T : ℝ} {ρ : ℝ≥0∞} {x₀ : H}
    (hT : 0 < T) (hρ : 0 < ρ)
    (hC_upr : ∀ t ∈ Set.Icc 0 T, IsUniformlyProxRegular ρ (C t))
    (hF_mon : ∀ r > 0, ∃ k_r : ℝ → ℝ,
      (∀ t ∈ Set.Icc 0 T, 0 ≤ k_r t) ∧
      IntervalIntegrable k_r volume 0 T ∧
      ∀ t ∈ Set.Icc 0 T, ∀ x₁ ∈ Metric.closedBall (0 : H) r, ∀ x₂ ∈ Metric.closedBall (0 : H) r,
        ∀ v₁ ∈ F t x₁, ∀ v₂ ∈ F t x₂, ⟪v₁ - v₂, x₁ - x₂⟫ ≤ k_r t * ‖x₁ - x₂‖ ^ 2)
    (hF_lin : ∃ c : ℝ → ℝ,
      (∀ t ∈ Set.Icc 0 T, 0 ≤ c t) ∧
      IntervalIntegrable c volume 0 T ∧
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc 0 T)),
        ∀ x : H, ∀ y ∈ F t x, ‖y‖ ≤ c t * (‖x‖ + 1))
    {x₁ x₂ : ℝ → H}
    (hx₁ : IsSweepingProcessSol C F T x₀ x₁)
    (hx₂ : IsSweepingProcessSol C F T x₀ x₂) :
    ∀ t ∈ Set.Icc 0 T, x₁ t = x₂ t := by
  obtain ⟨hx₁_0, hx₁_C, hx₁_ac, hx₁_sol⟩ := hx₁
  obtain ⟨hx₂_0, hx₂_C, hx₂_ac, hx₂_sol⟩ := hx₂
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (hx₁_ac.continuousOn hT.le)
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (hx₂_ac.continuousOn hT.le)
  let r : ℝ := max (max B₁ B₂) 0 + 1
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hx₁_ball : ∀ t ∈ Set.Icc 0 T, x₁ t ∈ Metric.closedBall (0 : H) r := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := hB₁ t ht
    dsimp [r]
    linarith [le_max_left B₁ B₂, le_max_left (max B₁ B₂) 0]
  have hx₂_ball : ∀ t ∈ Set.Icc 0 T, x₂ t ∈ Metric.closedBall (0 : H) r := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := hB₂ t ht
    dsimp [r]
    linarith [le_max_right B₁ B₂, le_max_left (max B₁ B₂) 0]
  obtain ⟨k_r, hk_nn, hk_int, hk_mon⟩ := hF_mon r hr_pos
  obtain ⟨c, hc_nn, hc_int, hc_bound⟩ := hF_lin
  obtain ⟨u₁, hu₁_int, hu₁_rep⟩ := ODE.isAbsolutelyContinuousOn_iff.mp hx₁_ac
  obtain ⟨u₂, hu₂_int, hu₂_rep⟩ := ODE.isAbsolutelyContinuousOn_iff.mp hx₂_ac
  let w_gron : ℝ → ℝ := fun t ↦
    2 * ((2 * c t * (r + 1) + ‖u₁ t‖ + ‖u₂ t‖) / (2 * ρ.toReal) + k_r t)
  have hw_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ w_gron t := fun t ht ↦ by
    have := hc_nn t ht
    have := hk_nn t ht
    have := norm_nonneg (u₁ t)
    have := norm_nonneg (u₂ t)
    dsimp [w_gron]
    positivity
  have hw_int : IntervalIntegrable w_gron volume 0 T := by
    have h1 : IntervalIntegrable (fun t ↦ 2 * c t * (r + 1)) volume 0 T :=
      (hc_int.const_mul 2).mul_const (r + 1)
    have h2 : IntervalIntegrable (fun t ↦ ‖u₁ t‖) volume 0 T := hu₁_int.norm
    have h3 : IntervalIntegrable (fun t ↦ ‖u₂ t‖) volume 0 T := hu₂_int.norm
    have h4 : IntervalIntegrable
        (fun t ↦ (2 * c t * (r + 1) + ‖u₁ t‖ + ‖u₂ t‖) / (2 * ρ.toReal)) volume 0 T :=
      ((h1.add h2).add h3).div_const (2 * ρ.toReal)
    exact (h4.add hk_int).const_mul 2
  have hdiff_ac : ODE.IsAbsolutelyContinuousOn (fun t ↦ x₁ t - x₂ t) 0 T :=
    ODE.isAbsolutelyContinuousOn_sub hx₁_ac hx₂_ac
  have hdiff_0 : ‖x₁ 0 - x₂ 0‖ ^ 2 ≤ 0 := by simp [hx₁_0, hx₂_0]
  have hderiv_ae : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
      ∀ du : H, HasDerivAt (fun s ↦ x₁ s - x₂ s) du t →
        2 * ⟪x₁ t - x₂ t, du⟫ ≤ 0 + w_gron t * ‖x₁ t - x₂ t‖ ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hx₁_sol, hx₂_sol,
      ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hu₁_int hu₁_rep,
      ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hu₂_int hu₂_rep,
      hc_bound] with
      t ht ⟨v₁, hv₁_nc, w₁, hw₁_F, hdx₁⟩ ⟨v₂, hv₂_nc, w₂, hw₂_F, hdx₂⟩
      hdu₁ hdu₂ hc_t du hdu
    have hdu_eq : du = (-v₁ + w₁) - (-v₂ + w₂) := hdu.unique (hdx₁.sub hdx₂)
    have hu₁_eq : -v₁ + w₁ = u₁ t := hdx₁.unique hdu₁
    have hu₂_eq : -v₂ + w₂ = u₂ t := hdx₂.unique hdu₂
    have hv₁_prox : v₁ ∈ proximalNormalCone (C t) (x₁ t) := by
      rwa [← clarkeNormalCone_eq_proximalNormalCone_of_isUniformlyProxRegular
        (hC_upr t ht) hρ (hx₁_C t ht)]
    have hv₂_prox : v₂ ∈ proximalNormalCone (C t) (x₂ t) := by
      rwa [← clarkeNormalCone_eq_proximalNormalCone_of_isUniformlyProxRegular
        (hC_upr t ht) hρ (hx₂_C t ht)]
    have hv₁_norm : ‖v₁‖ ≤ c t * (r + 1) + ‖u₁ t‖ := by
      have hv1 : v₁ = w₁ - u₁ t := by rw [← hu₁_eq]; abel
      have hw1 : ‖w₁‖ ≤ c t * (r + 1) := by
        have h1 := hc_t (x₁ t) w₁ hw₁_F
        have hx1 : ‖x₁ t‖ ≤ r := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hx₁_ball t ht
        exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (hc_nn t ht))
      rw [hv1]
      exact (norm_sub_le w₁ (u₁ t)).trans (by linarith)
    have hv₂_norm : ‖v₂‖ ≤ c t * (r + 1) + ‖u₂ t‖ := by
      have hv2 : v₂ = w₂ - u₂ t := by rw [← hu₂_eq]; abel
      have hw2 : ‖w₂‖ ≤ c t * (r + 1) := by
        have h1 := hc_t (x₂ t) w₂ hw₂_F
        have hx2 : ‖x₂ t‖ ≤ r := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hx₂_ball t ht
        exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (hc_nn t ht))
      rw [hv2]
      exact (norm_sub_le w₂ (u₂ t)).trans (by linarith)
    have h_for_r0 : ∀ r₀ : ℝ, 0 < r₀ → ENNReal.ofReal r₀ ≤ ρ →
        ⟪x₁ t - x₂ t, (-v₁) - (-v₂)⟫ ≤ ((‖v₁‖ + ‖v₂‖) / (2 * r₀)) * ‖x₁ t - x₂ t‖ ^ 2 := by
      intro r₀ hr₀ hr₀_le
      have h1 := (hC_upr t ht).2 (x₁ t) (hx₁_C t ht) v₁ hv₁_prox (x₂ t) (hx₂_C t ht) r₀ hr₀ hr₀_le
      have h2 := (hC_upr t ht).2 (x₂ t) (hx₂_C t ht) v₂ hv₂_prox (x₁ t) (hx₁_C t ht) r₀ hr₀ hr₀_le
      rw [norm_sub_rev (x₂ t) (x₁ t)] at h1
      have hid : ⟪x₁ t - x₂ t, (-v₁) - (-v₂)⟫ = ⟪v₁, x₂ t - x₁ t⟫ + ⟪v₂, x₁ t - x₂ t⟫ := by
        rw [show (-v₁) - (-v₂) = v₂ - v₁ by abel, inner_sub_right,
          real_inner_comm v₂ (x₁ t - x₂ t), real_inner_comm v₁ (x₁ t - x₂ t),
          show x₂ t - x₁ t = -(x₁ t - x₂ t) by abel, inner_neg_right]
        ring
      linarith [show (‖v₁‖ / (2 * r₀)) * ‖x₁ t - x₂ t‖ ^ 2 + (‖v₂‖ / (2 * r₀)) * ‖x₁ t - x₂ t‖ ^ 2 =
        ((‖v₁‖ + ‖v₂‖) / (2 * r₀)) * ‖x₁ t - x₂ t‖ ^ 2 by ring]
    have hcone_in : ⟪x₁ t - x₂ t, (-v₁) - (-v₂)⟫ ≤
        ((‖v₁‖ + ‖v₂‖) / (2 * ρ.toReal)) * ‖x₁ t - x₂ t‖ ^ 2 := by
      rcases eq_top_or_lt_top ρ with rfl | hρ_top
      · simp only [ENNReal.toReal_top, mul_zero, div_zero, zero_mul]
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        by_cases hxx : x₁ t = x₂ t
        · simp [hxx, hε.le]
        · have hxx_pos : 0 < ‖x₁ t - x₂ t‖ ^ 2 :=
            sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxx))
          have h1 := h_for_r0 (((‖v₁‖ + ‖v₂‖ + 1) * ‖x₁ t - x₂ t‖ ^ 2) / (2 * ε))
            (by positivity) le_top
          have hcalc : ((‖v₁‖ + ‖v₂‖) / (2 * (((‖v₁‖ + ‖v₂‖ + 1) * ‖x₁ t - x₂ t‖ ^ 2) / (2 * ε)))) *
              ‖x₁ t - x₂ t‖ ^ 2 ≤ ε := by
            have hnum_le : ‖v₁‖ + ‖v₂‖ ≤ ‖v₁‖ + ‖v₂‖ + 1 := by linarith
            calc ((‖v₁‖ + ‖v₂‖) / (2 * (((‖v₁‖ + ‖v₂‖ + 1) * ‖x₁ t - x₂ t‖ ^ 2) / (2 * ε)))) *
                  ‖x₁ t - x₂ t‖ ^ 2
                = ((‖v₁‖ + ‖v₂‖) / (‖v₁‖ + ‖v₂‖ + 1)) * ε := by
                    field_simp [hxx_pos.ne', hε.ne',
                      norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxx),
                      show ‖v₁‖ + ‖v₂‖ + 1 ≠ 0 by positivity]
              _ ≤ 1 * ε := mul_le_mul_of_nonneg_right
                    ((div_le_one (by positivity)).mpr hnum_le) hε.le
              _ = ε := one_mul _
          linarith
      · have hr₀_pos : 0 < ρ.toReal := ENNReal.toReal_pos hρ.ne' hρ_top.ne
        exact h_for_r0 ρ.toReal hr₀_pos (ENNReal.ofReal_toReal hρ_top.ne).le
    have hF_in : ⟪x₁ t - x₂ t, w₁ - w₂⟫ ≤ k_r t * ‖x₁ t - x₂ t‖ ^ 2 := by
      rw [real_inner_comm]
      exact hk_mon t ht (x₁ t) (hx₁_ball t ht) (x₂ t) (hx₂_ball t ht) w₁ hw₁_F w₂ hw₂_F
    have hsplit_du : ⟪x₁ t - x₂ t, du⟫ =
        ⟪x₁ t - x₂ t, (-v₁) - (-v₂)⟫ + ⟪x₁ t - x₂ t, w₁ - w₂⟫ := by
      rw [hdu_eq, show (-v₁ + w₁) - (-v₂ + w₂) = ((-v₁) - (-v₂)) + (w₁ - w₂) by abel,
        inner_add_right]
    have hsum_v : (‖v₁‖ + ‖v₂‖) / (2 * ρ.toReal) ≤
        (2 * c t * (r + 1) + ‖u₁ t‖ + ‖u₂ t‖) / (2 * ρ.toReal) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hmul_sq : ((‖v₁‖ + ‖v₂‖) / (2 * ρ.toReal)) * ‖x₁ t - x₂ t‖ ^ 2 ≤
        ((2 * c t * (r + 1) + ‖u₁ t‖ + ‖u₂ t‖) / (2 * ρ.toReal)) * ‖x₁ t - x₂ t‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hsum_v (sq_nonneg _)
    dsimp [w_gron]
    linarith
  have hgron := norm_sq_le_of_isAbsolutelyContinuousOn_ae_inner_le hT le_rfl le_rfl
    hdiff_ac hdiff_0 hw_nn hw_int hderiv_ae
  intro t ht
  have h0 := hgron t ht
  simp only [zero_add, zero_mul] at h0
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))))

end GronwallAndNormalCone

end Papers.arxiv_2501_04781
