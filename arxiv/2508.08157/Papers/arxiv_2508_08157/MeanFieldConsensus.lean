/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young-Pil Choi, Chiara Cicolani, Cristina
   Pignotti, "Time-delayed opinion dynamics with leader-follower interactions: consensus,
   stability, and mean-field limits", arXiv:2508.08157, https://arxiv.org/abs/2508.08157, DOI:
   https://doi.org/10.4310/CMS.260326190826. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_08157.MeanFieldExistence
public import Papers.arxiv_2508_08157.PathApprox
public import Papers.arxiv_2508_08157.WassersteinStability

/-!
# Mean-Field Exponential Consensus and Unified Well-Posedness Synthesis

Unconditional exponential consensus decay for both time-delayed leader-follower mean-field regimes
on `EuclideanSpace ℝ (Fin d)` via quantitative `W_1` empirical particle passage, together with the
unified global well-posedness, regularity, characteristic pushforward, uniqueness, and consensus
theorems (`arXiv:2508.08157v1`, Theorem `\ref{1.7}` and Section 4.2).

## Main declarations
* `caseOne_consensus_decay_of_isCaseOneSol`, `caseOne_consensus_decay_window`.
* `caseTwo_consensus_decay_of_isCaseTwoSol`, `caseTwo_consensus_decay_window`.
* `existsUnique_caseOneSol_and_consensus`, `existsUnique_caseOneSol_and_consensus_window`.
* `existsUnique_caseTwoSol_and_consensus`, `existsUnique_caseTwoSol_and_consensus_window`.

## Source correspondence
* Section 1 (`\label{sec1}`): `\eqref{pde1}`, `\eqref{pde2}`, support diameters (`d^ν`,
  `d^{μ,ν}`, `D_0^ν`, `D_0^{μ,ν}`), Theorem `\ref{1.7}` (`\eqref{pushf}`).
* Section 4.2 (`\label{sec4}`): Case (i) and Case (ii) particle passage (`\eqref{lt_dis}`).
-/

public section
noncomputable section

namespace Papers.arxiv_2508_08157

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal
open TauCeti.Probability (empiricalMeasureOfFintype)

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev Prob (d : ℕ) := ProbabilityMeasure (Vec d)

/-! ### 1. Clamped Initial-History and `W_1` Support-Proximity Helpers -/

section Helpers

private lemma compl_ball_mono {d : ℕ} {μ : Measure (Vec d)} {r R : ℝ} (hle : r ≤ R)
    (h : μ (closedBall 0 r)ᶜ = 0) : μ (closedBall 0 R)ᶜ = 0 :=
  measure_mono_null (compl_subset_compl.2 (closedBall_subset_closedBall hle)) h

private lemma supportWindowRadius_historyClamp_eq {d : ℕ} {τ₀ τ : ℝ} (hτ₀ : 0 ≤ τ₀) (hle : τ₀ ≤ τ)
    (g : ℝ → Prob d) :
    supportWindowRadius (fun s ↦ (g (historyClamp τ₀ s) : Measure (Vec d))) (Icc (-τ) 0) =
      supportWindowRadius (fun s ↦ (g s : Measure (Vec d))) (Icc (-τ₀) 0) := by
  rw [supportWindowRadius_def, supportWindowRadius_def]; congr 1; ext r; simp only [mem_ofPred_eq]
  exact ⟨fun ⟨s, _, x, hx, hr⟩ ↦ ⟨_, historyClamp_mem_Icc hτ₀ s, x, hx, hr⟩,
    fun ⟨s, hs, x, hx, hr⟩ ↦
      ⟨s, ⟨(neg_le_neg hle).trans hs.1, hs.2⟩, x, by rwa [historyClamp_eq_self hs], hr⟩⟩

private lemma leaderInitRadius_historyClamp_eq {d m : ℕ} {τ₁ τ : ℝ} (hτ₁ : 0 ≤ τ₁) (hle : τ₁ ≤ τ)
    (y₀ : Fin m → ℝ → Vec d) :
    leaderInitRadius τ (fun i s ↦ y₀ i (historyClamp τ₁ s)) = leaderInitRadius τ₁ y₀ := by
  rw [leaderInitRadius_def, leaderInitRadius_def, finWindowRadius_def, finWindowRadius_def]
  congr 1; ext r; simp only [mem_ofPred_eq]
  exact ⟨fun ⟨i, s, _, hr⟩ ↦ ⟨i, _, historyClamp_mem_Icc hτ₁ s, hr⟩, fun ⟨i, s, hs, hr⟩ ↦
    ⟨i, s, ⟨(neg_le_neg hle).trans hs.1, hs.2⟩, by rwa [historyClamp_eq_self hs]⟩⟩

private lemma isCaseOneSol_historyClamp {d m : ℕ} {ψ φ ρ : Vec d → Vec d → ℝ} {τ₁ τ₂ T : ℝ}
    {y₀ y : Fin m → ℝ → Vec d} {g ν : ℝ → Prob d} (hsol : IsCaseOneSol ψ φ ρ τ₁ τ₂ y₀ g T y ν) :
    IsCaseOneSol ψ φ ρ τ₁ τ₂ (fun i s ↦ y₀ i (historyClamp τ₁ s))
      (fun s ↦ g (historyClamp τ₂ s)) T y ν := by
  obtain ⟨hy, hν, hg_eq⟩ := (isCaseOneSol_iff ..).1 hsol
  obtain ⟨hy_c, hy_d, hy_eq⟩ := (isLeaderSolOn_iff ..).1 hy
  exact (isCaseOneSol_iff ..).2 ⟨(isLeaderSolOn_iff ..).2 ⟨hy_c, hy_d, fun i t ht ↦ by
    rw [historyClamp_eq_self ht]; exact hy_eq i t ht⟩, hν, fun t ht ↦ by
    rw [historyClamp_eq_self ht]; exact hg_eq t ht⟩

private lemma isCaseTwoSol_historyClamp {d : ℕ} {ψ φ ρ : Vec d → Vec d → ℝ} {τ₁ τ₂ T : ℝ}
    {f g μ ν : ℝ → Prob d} (hsol : IsCaseTwoSol ψ φ ρ τ₁ τ₂ f g T μ ν) :
    IsCaseTwoSol ψ φ ρ τ₁ τ₂ (fun s ↦ f (historyClamp τ₁ s))
      (fun s ↦ g (historyClamp τ₂ s)) T μ ν := by
  obtain ⟨hμ, hν, hf_eq, hg_eq⟩ := (isCaseTwoSol_iff ..).1 hsol
  exact (isCaseTwoSol_iff ..).2 ⟨hμ, hν, fun t ht ↦ by
    rw [historyClamp_eq_self ht]; exact hf_eq t ht, fun t ht ↦ by
    rw [historyClamp_eq_self ht]; exact hg_eq t ht⟩

private lemma pairWindowDist_congr {α β E : Type*} [NormedAddCommGroup E] {f₁ f₂ : α → ℝ → E}
    {g₁ g₂ : β → ℝ → E} {S T : Set ℝ} (hf : ∀ i, ∀ s ∈ S, f₁ i s = f₂ i s)
    (hg : ∀ j, ∀ t ∈ T, g₁ j t = g₂ j t) : pairWindowDist f₁ g₁ S T = pairWindowDist f₂ g₂ S T := by
  rw [pairWindowDist_def, pairWindowDist_def]; congr 1; ext r; simp only [mem_ofPred_eq]
  exact ⟨fun ⟨i, j, s, hs, t, ht, hr⟩ ↦ ⟨i, j, s, hs, t, ht, by rwa [← hf i s hs, ← hg j t ht]⟩,
    fun ⟨i, j, s, hs, t, ht, hr⟩ ↦ ⟨i, j, s, hs, t, ht, by rwa [hf i s hs, hg j t ht]⟩⟩

private lemma exists_particle_sol_bounds {d m N : ℕ} [NeZero m] [NeZero N]
    {ψ φ ρ : Vec d → Vec d → ℝ} {Lψ Lφ Lρ : ℝ≥0} {τ₁ τ₂ η R_stab t : ℝ} (R₀ D₀ : ℝ)
    (hψ : IsLipWeightKernel ψ Lψ) (hφ : IsLipWeightKernel φ Lφ) (hρ : IsLipWeightKernel ρ Lρ)
    (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hη1 : η ≤ 1) (ht0 : 0 ≤ t) {y₀ : Fin m → ℝ → Vec d}
    {x₀ : Fin N → ℝ → Vec d} (hy₀ : ∀ i, ContinuousOn (y₀ i) (Icc (-max τ₁ τ₂) 0))
    (hx₀ : ∀ k, ContinuousOn (x₀ k) (Icc (-max τ₁ τ₂) 0))
    (hrad : particleInitRadius (max τ₁ τ₂) y₀ x₀ ≤ R₀ + η) (hR_stab : R₀ + 1 ≤ R_stab)
    (hwin : particleWindowDiam (max τ₁ τ₂) y₀ x₀ 0 ≤ D₀ + 2 * η) :
    ∃ (yN : Fin m → ℝ → Vec d) (xN : Fin N → ℝ → Vec d), IsParticleSol ψ φ ρ τ₁ τ₂ y₀ x₀ yN xN ∧
      particleDiam yN xN t ≤
        Real.exp (-particleConsensusRate ψ φ ρ τ₁ τ₂ (R₀ + η) * (t - 2 * max τ₁ τ₂)) *
          (D₀ + 2 * η) ∧
      (∀ s ≥ -max τ₁ τ₂, (∀ i, ‖yN i s‖ ≤ R_stab) ∧ (∀ k, ‖xN k s‖ ≤ R_stab)) := by
  obtain ⟨yN, xN, hsolN⟩ := exists_isParticleSol hψ hφ hρ hτ₁ hτ₂ hy₀ hx₀
  have hrad_s := hrad.trans ((add_le_add le_rfl hη1).trans hR_stab)
  have hball := norm_le_particleInitRadius_of_isParticleSol hψ.isWeightKernel hφ.isWeightKernel
    hρ.isWeightKernel hτ₁ hτ₂ hsolN
  obtain ⟨_, _, _, _, hy_eq, hx_eq⟩ := (isParticleSol_iff ..).1 hsolN
  have h0 : particleWindowDiam (max τ₁ τ₂) yN xN 0 = particleWindowDiam (max τ₁ τ₂) y₀ x₀ 0 := by
    rw [particleWindowDiam_def, particleWindowDiam_def]
    simp only [Nat.cast_zero, zero_mul, zero_sub]
    rw [pairWindowDist_congr hx_eq hx_eq, pairWindowDist_congr hy_eq hy_eq,
      pairWindowDist_congr hy_eq hx_eq]
  exact ⟨yN, xN, hsolN, (particleDiam_le_exp_consensusRate_of_radius_le hψ.isWeightKernel
    hφ.isWeightKernel hρ.isWeightKernel hτ₁ hτ₂ hsolN hrad t ht0).trans
    (h0 ▸ mul_le_mul_of_nonneg_left hwin (Real.exp_pos _).le), fun s hs ↦
    ⟨fun i ↦ ((hball s hs).1 i).trans hrad_s, fun k ↦ ((hball s hs).2 k).trans hrad_s⟩⟩

private lemma le_rate_exp_of_forall_pos {d : ℕ} {ψ φ ρ : Vec d → Vec d → ℝ}
    (hψ : IsWeightKernel ψ) (hφ : IsWeightKernel φ) (hρ : IsWeightKernel ρ)
    {τ₁ τ₂ R₀ D₀ t A : ℝ} (hτ : 0 ≤ max τ₁ τ₂) (hR₀ : 0 ≤ R₀) (hD₀ : 0 ≤ D₀)
    (hA : ∀ η ∈ Ioo (0 : ℝ) 1,
      0 ≤ Real.exp (-particleConsensusRate ψ φ ρ τ₁ τ₂ (R₀ + η) * (t - 2 * max τ₁ τ₂)) *
          (D₀ + 2 * η) →
        A ≤ Real.exp (-particleConsensusRate ψ φ ρ τ₁ τ₂ (R₀ + η) * (t - 2 * max τ₁ τ₂)) *
          (D₀ + 2 * η)) :
    A ≤ Real.exp (-particleConsensusRate ψ φ ρ τ₁ τ₂ R₀ * (t - 2 * max τ₁ τ₂)) * D₀ := by
  have hshift : Tendsto (fun η : ℝ ↦ R₀ + η) (𝓝[>] 0) (𝓝[≥] R₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_const.add continuous_id).tendsto' 0 R₀ (add_zero R₀)).mono_left
        nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ (hη : 0 < _) ↦ le_add_of_nonneg_right hη.le)
  have hexp := (Real.continuous_exp.tendsto _).comp
    (((tendsto_particleConsensusRate_right hψ hφ hρ hτ hR₀).comp hshift).neg.mul
      (tendsto_const_nhds (x := t - 2 * max τ₁ τ₂)))
  have hlim : Tendsto (fun η : ℝ ↦
      Real.exp (-particleConsensusRate ψ φ ρ τ₁ τ₂ (R₀ + η) * (t - 2 * max τ₁ τ₂)) * (D₀ + 2 * η))
      (𝓝[>] 0) (𝓝 (Real.exp (-particleConsensusRate ψ φ ρ τ₁ τ₂ R₀ * (t - 2 * max τ₁ τ₂)) * D₀)) :=
    hexp.mul (((continuous_const.add (continuous_const.mul continuous_id)).tendsto' 0 D₀
      (by simp)).mono_left nhdsWithin_le_nhds)
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with η hη
  exact hA η hη (mul_nonneg (Real.exp_pos _).le (by linarith [hη.1]))

private lemma exists_atom_near_of_wDist_one_le {d K : ℕ} [NeZero K] {x : Fin K → Vec d}
    {β : Prob d} {R B δ : ℝ} {z : Vec d} (hx_ball : ∀ k, ‖x k‖ ≤ R)
    (hβ_ball : (β : Measure (Vec d)) (closedBall 0 R)ᶜ = 0) (hδ : 0 < δ)
    (hz : z ∈ (β : Measure (Vec d)).support)
    (hW : (TauCeti.wassersteinEDist 1
      (empiricalMeasureOfFintype x : Measure (Vec d)) (β : Measure (Vec d))).toReal ≤ B)
    (hB_lt : B < (δ / 2) * ((β : Measure (Vec d)) (ball z (δ / 2))).toReal) :
    ∃ k : Fin K, ‖x k - z‖ < δ := by
  have hpos := mul_pos (half_pos hδ) (ENNReal.toReal_pos
    ((Measure.mem_support_iff_forall z).1 hz _ (ball_mem_nhds z (half_pos hδ))).ne'
    (measure_ne_top _ _))
  have hne_top := (((TauCeti.wassersteinEDist_mono_exponent (p := 1) (q := ∞) le_top _ _).trans
    (wassersteinEDist_top_le_of_compl_closedBall_eq_zero
      (empiricalMeasureOfFintype_compl_closedBall_eq_zero hx_ball) hβ_ball)).trans_lt
    ENNReal.ofReal_lt_top).ne
  have hW_lt : TauCeti.wassersteinEDist 1 (empiricalMeasureOfFintype x : Measure (Vec d))
      (β : Measure (Vec d)) < ENNReal.ofReal (δ / 2) * (β : Measure (Vec d)) (ball z (δ / 2)) := by
    rw [← ENNReal.ofReal_toReal hne_top, ← ENNReal.ofReal_toReal (measure_ne_top _ _),
      ← ENNReal.ofReal_mul (half_pos hδ).le]
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).2 (hW.trans_lt hB_lt)
  obtain ⟨k, hk⟩ := exists_norm_sub_lt_of_wassersteinEDist_one_lt hW_lt
  exact ⟨k, by linarith⟩

private lemma supportPairDiam_le_of_wDist_one_approx {d : ℕ} {μ ν : Prob d} {R B η C : ℝ}
    (hB : 0 ≤ B) (hη : 0 < η) (hC : 0 < C)
    (hμR : (μ : Measure (Vec d)) (closedBall 0 R)ᶜ = 0)
    (hνR : (ν : Measure (Vec d)) (closedBall 0 R)ᶜ = 0)
    (happ : ∀ ε ∈ Ioc 0 η, ∃ (m N : ℕ) (_ : NeZero m) (_ : NeZero N)
      (u : Fin m → Vec d) (v : Fin N → Vec d),
      (∀ i k, ‖u i - v k‖ ≤ B) ∧ (∀ i, ‖u i‖ ≤ R) ∧ (∀ k, ‖v k‖ ≤ R) ∧
      (TauCeti.wassersteinEDist 1 (empiricalMeasureOfFintype u : Measure (Vec d))
        (μ : Measure (Vec d))).toReal ≤ C * ε ∧
      (TauCeti.wassersteinEDist 1 (empiricalMeasureOfFintype v : Measure (Vec d))
        (ν : Measure (Vec d))).toReal ≤ C * ε) :
    supportPairDiam (μ : Measure (Vec d)) (ν : Measure (Vec d)) ≤ B := by
  rw [supportPairDiam_def]; refine Real.sSup_le ?_ hB
  rintro _ ⟨w, hw, z, hz, rfl⟩; refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hδ4 : 0 < δ / 4 := by positivity
  have hq : 0 < min ((δ / 4) * ((μ : Measure (Vec d)) (ball w (δ / 4))).toReal)
      ((δ / 4) * ((ν : Measure (Vec d)) (ball z (δ / 4))).toReal) :=
    lt_min (mul_pos hδ4 (ENNReal.toReal_pos ((Measure.mem_support_iff_forall w).1 hw _
      (ball_mem_nhds w hδ4)).ne' (measure_ne_top _ _)))
      (mul_pos hδ4 (ENNReal.toReal_pos ((Measure.mem_support_iff_forall z).1 hz _
        (ball_mem_nhds z hδ4)).ne' (measure_ne_top _ _)))
  let ε := min η (min ((δ / 4) * ((μ : Measure (Vec d)) (ball w (δ / 4))).toReal)
    ((δ / 4) * ((ν : Measure (Vec d)) (ball z (δ / 4))).toReal) / (C + 1))
  have hCε : C * ε < min ((δ / 4) * ((μ : Measure (Vec d)) (ball w (δ / 4))).toReal)
      ((δ / 4) * ((ν : Measure (Vec d)) (ball z (δ / 4))).toReal) :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans_lt
      ((mul_lt_mul_of_pos_right (by linarith) (div_pos hq (by positivity))).trans_eq
        (mul_div_cancel₀ _ (by positivity)))
  obtain ⟨m, N, _, _, u, v, huv, huR, hvR, hWu, hWv⟩ :=
    happ ε ⟨lt_min hη (div_pos hq (by positivity)), min_le_left _ _⟩
  obtain ⟨i, hi⟩ := exists_atom_near_of_wDist_one_le huR hμR (half_pos hδ) hw hWu
    (by simpa only [show δ / 2 / 2 = δ / 4 by ring] using hCε.trans_le (min_le_left _ _))
  obtain ⟨k, hk⟩ := exists_atom_near_of_wDist_one_le hvR hνR (half_pos hδ) hz hWv
    (by simpa only [show δ / 2 / 2 = δ / 4 by ring] using hCε.trans_le (min_le_right _ _))
  have h1 := norm_sub_le_norm_sub_add_norm_sub w (u i) z
  have h2 := norm_sub_le_norm_sub_add_norm_sub (u i) (v k) z
  rw [norm_sub_rev w (u i)] at h1; linarith [huv i k]

private lemma caseTwoDiam_le_of_wDist_one_approx {d : ℕ} {μ ν : ℝ → Prob d} {t R B η C : ℝ}
    (hB : 0 ≤ B) (hη : 0 < η) (hC : 0 < C)
    (hμR : (μ t : Measure (Vec d)) (closedBall 0 R)ᶜ = 0)
    (hνR : (ν t : Measure (Vec d)) (closedBall 0 R)ᶜ = 0)
    (happ : ∀ ε ∈ Ioc 0 η, ∃ (m N : ℕ) (_ : NeZero m) (_ : NeZero N)
      (u : Fin m → Vec d) (v : Fin N → Vec d),
      particleDiam (fun i _ ↦ u i) (fun k _ ↦ v k) t ≤ B ∧
      (∀ i, ‖u i‖ ≤ R) ∧ (∀ k, ‖v k‖ ≤ R) ∧
      (TauCeti.wassersteinEDist 1 (empiricalMeasureOfFintype u : Measure (Vec d))
        (μ t : Measure (Vec d))).toReal ≤ C * ε ∧
      (TauCeti.wassersteinEDist 1 (empiricalMeasureOfFintype v : Measure (Vec d))
        (ν t : Measure (Vec d))).toReal ≤ C * ε) :
    caseTwoDiam μ ν t ≤ B := by
  rw [caseTwoDiam_def]; refine max_le ?_ (max_le ?_ ?_)
  · exact supportPairDiam_le_of_wDist_one_approx hB hη hC hνR hνR fun ε hε ↦ by
      obtain ⟨_, N, _, hN, _, v, hd, _, hvR, _, hWv⟩ := happ ε hε
      exact ⟨N, N, hN, hN, v, v, fun k₁ k₂ ↦ ((norm_sub_le_finDiam v k₁ k₂).trans
        (by rw [particleDiam_def]; exact le_max_left _ _)).trans hd, hvR, hvR, hWv, hWv⟩
  · exact supportPairDiam_le_of_wDist_one_approx hB hη hC hμR hμR fun ε hε ↦ by
      obtain ⟨m, _, hm, _, u, _, hd, huR, _, hWu, _⟩ := happ ε hε
      exact ⟨m, m, hm, hm, u, u, fun i₁ i₂ ↦ ((norm_sub_le_finDiam u i₁ i₂).trans
        (by rw [particleDiam_def]; exact le_max_of_le_right (le_max_left _ _))).trans hd,
        huR, huR, hWu, hWu⟩
  · exact supportPairDiam_le_of_wDist_one_approx hB hη hC hνR hμR fun ε hε ↦ by
      obtain ⟨m, N, hm, hN, u, v, hd, huR, hvR, hWu, hWv⟩ := happ ε hε
      exact ⟨N, m, hN, hm, v, u, fun k i ↦ by
        rw [norm_sub_rev]; exact ((norm_sub_le_finCrossDiam u v i k).trans
          (by rw [particleDiam_def]; exact le_max_of_le_right (le_max_right _ _))).trans hd,
        hvR, huR, hWv, hWu⟩

private lemma caseOneDiam_le_caseTwoDiam_emp {d m : ℕ} [NeZero m] {y : Fin m → ℝ → Vec d}
    {ν : ℝ → Prob d} {t R : ℝ} (hR : 0 ≤ R) (hyR : ∀ i, ‖y i t‖ ≤ R)
    (hνR : (ν t : Measure (Vec d)) (closedBall 0 R)ᶜ = 0) :
    caseOneDiam y ν t ≤ caseTwoDiam (fun s ↦ empiricalMeasureOfFintype (fun i ↦ y i s)) ν t := by
  let μM : Measure (Vec d) := (empiricalMeasureOfFintype (fun i ↦ y i t) : Measure (Vec d))
  have hsupp : μM.support = Set.range (fun i ↦ y i t) :=
    support_empiricalMeasureOfFintype_eq_range _
  have hμ : IsBoundedSupport μM := ⟨R, hR, empiricalMeasureOfFintype_compl_closedBall_eq_zero hyR⟩
  rw [caseOneDiam_def, caseTwoDiam_def]
  refine max_le (le_max_left _ _) (max_le (le_max_of_le_right (le_max_of_le_left ?_))
    (le_max_of_le_right (le_max_of_le_right ?_)))
  · rw [finDiam_def]; exact Real.sSup_le (fun _ ⟨i, j, hr⟩ ↦ hr ▸ norm_sub_le_supportPairDiam hμ hμ
      (hsupp.symm ▸ mem_range_self i) (hsupp.symm ▸ mem_range_self j)) (supportPairDiam_nonneg _ _)
  · rw [agentSupportDiam_def, supportPairDiam_comm]
    exact Real.sSup_le (fun _ ⟨i, z, hz, hr⟩ ↦ hr ▸ norm_sub_le_supportPairDiam hμ ⟨R, hR, hνR⟩
      (hsupp.symm ▸ mem_range_self i) hz) (supportPairDiam_nonneg _ _)

private lemma sSup_wDist_one_emp_le {d K : ℕ} [NeZero K] {τ₀ τ ε : ℝ} (hle : τ₀ ≤ τ) (hε : 0 ≤ ε)
    {u : Fin K → ℝ → Vec d} {g : ℝ → Prob d}
    (hu : ∀ s ∈ Icc (-τ) 0, (TauCeti.wassersteinEDist 1
      (empiricalMeasureOfFintype (fun i ↦ u i s) : Measure (Vec d))
      (g s : Measure (Vec d))).toReal ≤ ε) :
    sSup ((fun s ↦ (TauCeti.wassersteinEDist 1
      (empiricalMeasureOfFintype (fun i ↦ u i s) : Measure (Vec d))
      (g s : Measure (Vec d))).toReal) '' Icc (-τ₀) 0) ≤ ε :=
  Real.sSup_le (fun _ ⟨s, hs, hr⟩ ↦ hr ▸ hu s ⟨(neg_le_neg hle).trans hs.1, hs.2⟩) hε

private lemma supportWindowPairDiam_mono {d : ℕ} {f g : ℝ → Prob d} {S₁ T₁ S₂ T₂ : Set ℝ}
    (hf : IsUniformCompactSupport f S₂) (hg : IsUniformCompactSupport g T₂)
    (hS : S₁ ⊆ S₂) (hT : T₁ ⊆ T₂) :
    supportWindowPairDiam (fun s ↦ (f s : Measure (Vec d))) (fun t ↦ (g t : Measure (Vec d)))
        S₁ T₁ ≤
      supportWindowPairDiam (fun s ↦ (f s : Measure (Vec d))) (fun t ↦ (g t : Measure (Vec d)))
        S₂ T₂ := by
  rw [supportWindowPairDiam_def]
  exact Real.sSup_le (fun _ ⟨_, hs, _, ht, _, hx, _, hz, hr⟩ ↦
    hr ▸ norm_sub_le_supportWindowPairDiam hf hg (hS hs) (hT ht) hx hz)
    (supportWindowPairDiam_nonneg _ _ _ _)

private lemma caseOneNativeInitDiam_le_caseOneInitDiam {d m : ℕ} {τ₁ τ₂ : ℝ}
    {y₀ : Fin m → ℝ → Vec d} (hy₀ : ∀ i, ContinuousOn (y₀ i) (Icc (-max τ₁ τ₂) 0))
    {g : ℝ → Prob d} (hg : IsUniformCompactSupport g (Icc (-max τ₁ τ₂) 0)) :
    caseOneNativeInitDiam τ₁ τ₂ y₀ g ≤ caseOneInitDiam (max τ₁ τ₂) y₀ g := by
  have hs₁ : Icc (-τ₁) 0 ⊆ Icc (-max τ₁ τ₂) 0 := Icc_subset_Icc_left (neg_le_neg (le_max_left _ _))
  have hs₂ : Icc (-τ₂) 0 ⊆ Icc (-max τ₁ τ₂) 0 := Icc_subset_Icc_left (neg_le_neg (le_max_right _ _))
  rw [caseOneNativeInitDiam_def, caseOneInitDiam_def]
  refine max_le (le_max_of_le_left (supportWindowPairDiam_mono hg hg hs₂ hs₂)) (max_le ?_ ?_)
  · refine le_max_of_le_right (le_max_of_le_left ?_); rw [pairWindowDist_def]
    exact Real.sSup_le (fun _ ⟨_, _, _, hs, _, ht, hr⟩ ↦
      hr ▸ norm_sub_le_pairWindowDist hy₀ hy₀ (hs₁ hs) (hs₁ ht)) (pairWindowDist_nonneg _ _ _ _)
  · refine le_max_of_le_right (le_max_of_le_right ?_); rw [agentWindowSupportDiam_def]
    exact Real.sSup_le (fun _ ⟨i, _, hs, _, ht, _, hx, hr⟩ ↦
      hr ▸ norm_sub_le_agentWindowSupportDiam hy₀ hg i (hs₁ hs) (hs₂ ht) hx)
      (agentWindowSupportDiam_nonneg _ _ _ _)

private lemma caseTwoNativeInitDiam_le_caseTwoInitDiam {d : ℕ} {τ₁ τ₂ : ℝ} {f g : ℝ → Prob d}
    (hf : IsUniformCompactSupport f (Icc (-max τ₁ τ₂) 0))
    (hg : IsUniformCompactSupport g (Icc (-max τ₁ τ₂) 0)) :
    caseTwoNativeInitDiam τ₁ τ₂ f g ≤ caseTwoInitDiam (max τ₁ τ₂) f g := by
  have hs₁ : Icc (-τ₁) 0 ⊆ Icc (-max τ₁ τ₂) 0 := Icc_subset_Icc_left (neg_le_neg (le_max_left _ _))
  have hs₂ : Icc (-τ₂) 0 ⊆ Icc (-max τ₁ τ₂) 0 := Icc_subset_Icc_left (neg_le_neg (le_max_right _ _))
  rw [caseTwoNativeInitDiam_def, caseTwoInitDiam_def]
  exact max_le (le_max_of_le_left (supportWindowPairDiam_mono hg hg hs₂ hs₂))
    (max_le (le_max_of_le_right (le_max_of_le_left (supportWindowPairDiam_mono hf hf hs₁ hs₁)))
      (le_max_of_le_right (le_max_of_le_right (supportWindowPairDiam_mono hf hg hs₁ hs₂))))

end Helpers

/-! ### 2. Case (i) Hybrid Mean-Field Exponential Consensus Decay -/

section CaseOneConsensus

variable {d m : ℕ} [NeZero m]
  {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Lψ Lφ Lρ : ℝ≥0}
  {τ₁ τ₂ T : ℝ} {y₀ y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)}
  {g ν : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}

/-- Exponential consensus decay on `[0, T)` for any uniformly compactly supported solution of the
hybrid leader-follower mean-field system with continuous leader histories on `[-τ₁, 0]` and
`W_∞`-continuous follower history on `[-τ₂, 0]`. -/
theorem caseOne_consensus_decay_of_isCaseOneSol
    (hψ : IsLipWeightKernel ψ Lψ) (hφ : IsLipWeightKernel φ Lφ) (hρ : IsLipWeightKernel ρ Lρ)
    (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hT : 0 < T)
    (hy₀ : ∀ i, ContinuousOn (y₀ i) (Icc (-τ₁) 0)) (hg : IsWInftyContinuousOn g (Icc (-τ₂) 0))
    (hsol : IsCaseOneSol ψ φ ρ τ₁ τ₂ y₀ g T y ν) (hsupp : IsUniformCompactSupport ν (Ico (-τ₂) T)) :
    let R₀ : ℝ :=
      max (supportWindowRadius (fun s ↦ (g s : Measure (EuclideanSpace ℝ (Fin d)))) (Icc (-τ₂) 0))
        (leaderInitRadius τ₁ y₀)
    let γ : ℝ := particleConsensusRate ψ φ ρ τ₁ τ₂ R₀
    0 < γ ∧ ∀ t ∈ Ico 0 T,
      caseOneDiam y ν t ≤
        Real.exp (-γ * (t - 2 * max τ₁ τ₂)) * caseOneNativeInitDiam τ₁ τ₂ y₀ g := by
  dsimp only; let τ : ℝ := max τ₁ τ₂; have hτ : 0 ≤ τ := le_max_of_le_left hτ₁
  let R₀ := max (supportWindowRadius (fun s ↦ (g s : Measure (Vec d))) (Icc (-τ₂) 0))
    (leaderInitRadius τ₁ y₀)
  have hR₀ : 0 ≤ R₀ := le_max_of_le_left (supportWindowRadius_nonneg _ _)
  let y₀_ext : Fin m → ℝ → Vec d := fun i s ↦ y₀ i (historyClamp τ₁ s)
  let g_ext : ℝ → Prob d := fun s ↦ g (historyClamp τ₂ s)
  have hy₀_ext : ∀ i, ContinuousOn (y₀_ext i) (Icc (-τ) 0) := fun i ↦
    (hy₀ i).comp (continuous_historyClamp τ₁).continuousOn fun s _ ↦ historyClamp_mem_Icc hτ₁ s
  have hg_ext : IsWInftyContinuousOn g_ext (Icc (-τ) 0) := hg.comp_historyClamp hτ₂
  have hg_ext_s := hg_ext.isUniformCompactSupport_of_isCompact isCompact_Icc
  have hsol_ext : IsCaseOneSol ψ φ ρ τ₁ τ₂ y₀_ext g_ext T y ν := isCaseOneSol_historyClamp hsol
  obtain ⟨Rν, hRν, hνR⟩ := (isUniformCompactSupport_iff ..).1 hsupp
  let R_stab : ℝ := max Rν (R₀ + 1); have hR_stab : 0 ≤ R_stab := le_max_of_le_left hRν
  let C_stab : ℝ := caseOneStabilityConst (kernelBound ψ φ ρ) Lψ Lφ Lρ R_stab T
  have hC_pos : 0 < C_stab := caseOneStabilityConst_pos ..
  have hy_bd : ∀ i, ∀ s ∈ Ico (-τ₁) T, ‖y i s‖ ≤ R_stab := fun i s hs ↦
    (norm_le_leaderInitRadius_of_isLeaderSolOn hψ.isWeightKernel hτ₁ hy₀
      ((isCaseOneSol_iff ..).1 hsol).1 i s hs).trans ((le_max_right _ _).trans
      ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)))
  refine ⟨particleConsensusRate_pos hψ.isWeightKernel hφ.isWeightKernel hρ.isWeightKernel hτ hR₀,
    fun t ht ↦ le_rate_exp_of_forall_pos hψ.isWeightKernel hφ.isWeightKernel hρ.isWeightKernel hτ
      hR₀ (by rw [← caseOneInitDiam_historyClamp_eq hτ₁ hτ₂ y₀ g]; exact caseOneInitDiam_nonneg ..)
      fun η hη hF_nn ↦ ?_⟩
  have hνt_b := compl_ball_mono (le_max_left Rν (R₀ + 1))
    (hνR t ⟨(neg_nonpos.2 hτ₂).trans ht.1, ht.2⟩)
  have hyt_R : ∀ i, ‖y i t‖ ≤ R_stab := fun i ↦ hy_bd i t ⟨(neg_nonpos.2 hτ₁).trans ht.1, ht.2⟩
  refine (caseOneDiam_le_caseTwoDiam_emp hR_stab hyt_R hνt_b).trans
    (caseTwoDiam_le_of_wDist_one_approx hF_nn hη.1 hC_pos
      (empiricalMeasureOfFintype_compl_closedBall_eq_zero hyt_R) hνt_b fun ε hε ↦ ?_)
  obtain ⟨N, hN_nz, x₀, hx₀_c, hx₀_W1, hx₀_s⟩ :=
    exists_empirical_approx_of_isWInftyContinuousOn hτ hε.1 hg_ext
  obtain ⟨yN, xN, hsolN, hdN, hballN⟩ := exists_particle_sol_bounds R₀
    (caseOneNativeInitDiam τ₁ τ₂ y₀ g) hψ hφ hρ hτ₁ hτ₂ hη.2.le ht.1 hy₀_ext
    (fun k ↦ (hx₀_c k).continuousOn)
    ((particleInitRadius_le_of_support_approx_caseOne hε.1.le hg_ext_s hx₀_s).trans
      (by rw [supportWindowRadius_historyClamp_eq hτ₂ (le_max_right _ _) g,
            leaderInitRadius_historyClamp_eq hτ₁ (le_max_left _ _) y₀]; linarith [hε.2]))
    (le_max_right _ _)
    ((particleWindowDiam_zero_le_caseOneInitDiam_add hε.1.le hy₀_ext hg_ext_s hx₀_s).trans
      (by rw [caseOneInitDiam_historyClamp_eq hτ₁ hτ₂ y₀ g]; linarith [hε.2]))
  have hy_eq : (fun i ↦ y i t) = fun i ↦ yN i t := funext fun i ↦ (eqOn_of_isLeaderSolOn hψ hτ₁
    (isParticleSol_leader_toIsLeaderSolOn hψ.isWeightKernel hτ₁ hsolN T)
    ((isCaseOneSol_iff ..).1 hsol_ext).1 i ⟨(neg_nonpos.2 hτ₁).trans ht.1, ht.2⟩).symm
  have hstab := (caseOne_wasserstein_stability_of_radius hψ hφ hρ hτ₁ hτ₂ hT hR_stab
    (continuousOn_empiricalMeasureOfFintype fun k ↦ (hx₀_c k).continuousOn)
    (hg_ext.continuousOn.mono (Icc_subset_Icc_left (neg_le_neg (le_max_right _ _))))
    (isCaseOneSol_empiricalMeasureOfFintype hψ.isWeightKernel hφ.isWeightKernel hρ.isWeightKernel
      hτ₁ hτ₂ hT hsolN).1 hsol_ext
    (fun s hs ↦ empiricalMeasureOfFintype_compl_closedBall_eq_zero
      (hballN s ((neg_le_neg (le_max_right _ _)).trans hs.1)).2)
    (fun s hs ↦ compl_ball_mono (le_max_left _ _) (hνR s hs))
    (fun i s hs ↦ (hballN s ((neg_le_neg (le_max_left _ _)).trans hs.1)).1 i) hy_bd).1 1 le_rfl t ht
  rw [ENNReal.ofReal_one] at hstab
  have hsg := sSup_wDist_one_emp_le (le_max_right τ₁ τ₂) hε.1.le hx₀_W1
  have hsy : sSup ((fun s ↦ leaderLpDist 1 (fun j ↦ y₀_ext j s) (fun j ↦ y₀_ext j s)) ''
      Icc (-τ₁) 0) ≤ 0 :=
    Real.sSup_le (by rintro _ ⟨s, _, rfl⟩; dsimp only; rw [leaderLpDist_def]; simp) le_rfl
  refine ⟨m, N, inferInstance, hN_nz, fun i ↦ y i t, fun k ↦ xN k t, ?_, hyt_R,
    (hballN t ((neg_nonpos.2 hτ).trans ht.1)).2, ?_,
    ((le_add_of_nonneg_right (leaderLpDist_nonneg 1 _ _)).trans hstab).trans (by nlinarith)⟩
  · rwa [particleDiam_def, hy_eq, ← particleDiam_def]
  · rw [TauCeti.wassersteinEDist_self_of_measurable_edist measurable_edist, ENNReal.toReal_zero]
    exact mul_nonneg hC_pos.le hε.1.le

/-- Common-window `[-max τ₁ τ₂, 0]` exponential consensus decay on `[0, T)` for any uniformly
compactly supported solution of the hybrid leader-follower mean-field system. -/
theorem caseOne_consensus_decay_window
    (hψ : IsLipWeightKernel ψ Lψ) (hφ : IsLipWeightKernel φ Lφ) (hρ : IsLipWeightKernel ρ Lρ)
    (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hT : 0 < T)
    (hy₀ : ∀ i, ContinuousOn (y₀ i) (Icc (-max τ₁ τ₂) 0))
    (hg : IsWInftyContinuousOn g (Icc (-max τ₁ τ₂) 0))
    (hsol : IsCaseOneSol ψ φ ρ τ₁ τ₂ y₀ g T y ν) (hsupp : IsUniformCompactSupport ν (Ico (-τ₂) T)) :
    let R₀ : ℝ :=
      max (supportWindowRadius (fun s ↦ (g s : Measure (EuclideanSpace ℝ (Fin d)))) (Icc (-τ₂) 0))
        (leaderInitRadius τ₁ y₀)
    let γ : ℝ := particleConsensusRate ψ φ ρ τ₁ τ₂ R₀
    0 < γ ∧ ∀ t ∈ Ico 0 T,
      caseOneDiam y ν t ≤
        Real.exp (-γ * (t - 2 * max τ₁ τ₂)) * caseOneInitDiam (max τ₁ τ₂) y₀ g := by
  dsimp only
  obtain ⟨hγ, hdec⟩ := caseOne_consensus_decay_of_isCaseOneSol hψ hφ hρ hτ₁ hτ₂ hT
    (fun i ↦ (hy₀ i).mono (Icc_subset_Icc_left (neg_le_neg (le_max_left _ _))))
    (hg.mono (Icc_subset_Icc_left (neg_le_neg (le_max_right _ _)))) hsol hsupp
  have hD := caseOneNativeInitDiam_le_caseOneInitDiam hy₀
    (hg.isUniformCompactSupport_of_isCompact isCompact_Icc)
  exact ⟨hγ, fun t ht ↦ (hdec t ht).trans (mul_le_mul_of_nonneg_left hD (Real.exp_pos _).le)⟩

end CaseOneConsensus

/-! ### 3. Case (ii) Macroscopic Mean-Field Exponential Consensus Decay -/

section CaseTwoConsensus

variable {d : ℕ}
  {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Lψ Lφ Lρ : ℝ≥0}
  {τ₁ τ₂ T : ℝ} {f g μ ν : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}

/-- Exponential consensus decay on `[0, T)` for any uniformly compactly supported solution of the
macroscopic coupled leader-follower mean-field system with `W_∞`-continuous initial histories on
`[-τ₁, 0]` and `[-τ₂, 0]`. -/
theorem caseTwo_consensus_decay_of_isCaseTwoSol
    (hψ : IsLipWeightKernel ψ Lψ) (hφ : IsLipWeightKernel φ Lφ) (hρ : IsLipWeightKernel ρ Lρ)
    (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hT : 0 < T)
    (hf : IsWInftyContinuousOn f (Icc (-τ₁) 0)) (hg : IsWInftyContinuousOn g (Icc (-τ₂) 0))
    (hsol : IsCaseTwoSol ψ φ ρ τ₁ τ₂ f g T μ ν)
    (hsuppμ : IsUniformCompactSupport μ (Ico (-τ₁) T))
    (hsuppν : IsUniformCompactSupport ν (Ico (-τ₂) T)) :
    let R₀ : ℝ :=
      max (supportWindowRadius (fun s ↦ (f s : Measure (EuclideanSpace ℝ (Fin d)))) (Icc (-τ₁) 0))
        (supportWindowRadius (fun s ↦ (g s : Measure (EuclideanSpace ℝ (Fin d)))) (Icc (-τ₂) 0))
    let γ : ℝ := particleConsensusRate ψ φ ρ τ₁ τ₂ R₀
    0 < γ ∧ ∀ t ∈ Ico 0 T,
      caseTwoDiam μ ν t ≤
        Real.exp (-γ * (t - 2 * max τ₁ τ₂)) * caseTwoNativeInitDiam τ₁ τ₂ f g := by
  dsimp only; let τ : ℝ := max τ₁ τ₂; have hτ : 0 ≤ τ := le_max_of_le_left hτ₁
  let R₀ := max (supportWindowRadius (fun s ↦ (f s : Measure (Vec d))) (Icc (-τ₁) 0))
    (supportWindowRadius (fun s ↦ (g s : Measure (Vec d))) (Icc (-τ₂) 0))
  have hR₀ : 0 ≤ R₀ := le_max_of_le_left (supportWindowRadius_nonneg _ _)
  let f_ext : ℝ → Prob d := fun s ↦ f (historyClamp τ₁ s)
  let g_ext : ℝ → Prob d := fun s ↦ g (historyClamp τ₂ s)
  have hf_ext : IsWInftyContinuousOn f_ext (Icc (-τ) 0) := hf.comp_historyClamp hτ₁
  have hg_ext : IsWInftyContinuousOn g_ext (Icc (-τ) 0) := hg.comp_historyClamp hτ₂
  have hf_ext_s := hf_ext.isUniformCompactSupport_of_isCompact isCompact_Icc
  have hg_ext_s := hg_ext.isUniformCompactSupport_of_isCompact isCompact_Icc
  have hsol_ext : IsCaseTwoSol ψ φ ρ τ₁ τ₂ f_ext g_ext T μ ν := isCaseTwoSol_historyClamp hsol
  obtain ⟨Rμ, hRμ, hμR⟩ := (isUniformCompactSupport_iff ..).1 hsuppμ
  obtain ⟨Rν, _, hνR⟩ := (isUniformCompactSupport_iff ..).1 hsuppν
  let R_stab : ℝ := max (max Rμ Rν) (R₀ + 1)
  have hR_stab : 0 ≤ R_stab := le_max_of_le_left (le_max_of_le_left hRμ)
  let C_stab : ℝ := caseTwoStabilityConst (kernelBound ψ φ ρ) Lψ Lφ Lρ R_stab T
  have hC_pos : 0 < C_stab := caseTwoStabilityConst_pos ..
  refine ⟨particleConsensusRate_pos hψ.isWeightKernel hφ.isWeightKernel hρ.isWeightKernel hτ hR₀,
    fun t ht ↦ le_rate_exp_of_forall_pos hψ.isWeightKernel hφ.isWeightKernel hρ.isWeightKernel hτ
      hR₀ (by rw [← caseTwoInitDiam_historyClamp_eq hτ₁ hτ₂ f g]; exact caseTwoInitDiam_nonneg ..)
      fun η hη hF_nn ↦ caseTwoDiam_le_of_wDist_one_approx hF_nn hη.1
        (by positivity : 0 < 2 * C_stab)
        (compl_ball_mono ((le_max_left Rμ Rν).trans (le_max_left _ (R₀ + 1)))
          (hμR t ⟨(neg_nonpos.2 hτ₁).trans ht.1, ht.2⟩))
        (compl_ball_mono ((le_max_right Rμ Rν).trans (le_max_left _ (R₀ + 1)))
          (hνR t ⟨(neg_nonpos.2 hτ₂).trans ht.1, ht.2⟩)) fun ε hε ↦ ?_⟩
  obtain ⟨m, hm_nz, y₀, hy₀_c, hy₀_W1, hy₀_s⟩ :=
    exists_empirical_approx_of_isWInftyContinuousOn hτ hε.1 hf_ext
  obtain ⟨N, hN_nz, x₀, hx₀_c, hx₀_W1, hx₀_s⟩ :=
    exists_empirical_approx_of_isWInftyContinuousOn hτ hε.1 hg_ext
  obtain ⟨yN, xN, hsolN, hdN, hballN⟩ := exists_particle_sol_bounds R₀
    (caseTwoNativeInitDiam τ₁ τ₂ f g) hψ hφ hρ hτ₁ hτ₂ hη.2.le ht.1
    (fun i ↦ (hy₀_c i).continuousOn) (fun k ↦ (hx₀_c k).continuousOn)
    ((particleInitRadius_le_of_support_approx_caseTwo hε.1.le hf_ext_s hg_ext_s hy₀_s hx₀_s).trans
      (by rw [supportWindowRadius_historyClamp_eq hτ₁ (le_max_left _ _) f,
            supportWindowRadius_historyClamp_eq hτ₂ (le_max_right _ _) g]; linarith [hε.2]))
    (le_max_right _ _)
    ((particleWindowDiam_zero_le_caseTwoInitDiam_add hε.1.le hf_ext_s hg_ext_s hy₀_s hx₀_s).trans
      (by rw [caseTwoInitDiam_historyClamp_eq hτ₁ hτ₂ f g]; linarith [hε.2]))
  have hstab := caseTwo_wasserstein_stability_of_radius hψ hφ hρ hτ₁ hτ₂ hT hR_stab
    (continuousOn_empiricalMeasureOfFintype fun i ↦ (hy₀_c i).continuousOn)
    (hf_ext.continuousOn.mono (Icc_subset_Icc_left (neg_le_neg (le_max_left _ _))))
    (continuousOn_empiricalMeasureOfFintype fun k ↦ (hx₀_c k).continuousOn)
    (hg_ext.continuousOn.mono (Icc_subset_Icc_left (neg_le_neg (le_max_right _ _))))
    (isCaseTwoSol_empiricalMeasureOfFintype hψ.isWeightKernel hφ.isWeightKernel hρ.isWeightKernel
      hτ₁ hτ₂ hT hsolN).1 hsol_ext
    (fun s hs ↦ empiricalMeasureOfFintype_compl_closedBall_eq_zero
      (hballN s ((neg_le_neg (le_max_left _ _)).trans hs.1)).1)
    (fun s hs ↦ compl_ball_mono ((le_max_left Rμ Rν).trans (le_max_left _ _)) (hμR s hs))
    (fun s hs ↦ empiricalMeasureOfFintype_compl_closedBall_eq_zero
      (hballN s ((neg_le_neg (le_max_right _ _)).trans hs.1)).2)
    (fun s hs ↦ compl_ball_mono ((le_max_right Rμ Rν).trans (le_max_left _ _)) (hνR s hs))
    (p := 1) le_rfl t ht
  have hsf := sSup_wDist_one_emp_le (le_max_left τ₁ τ₂) hε.1.le hy₀_W1
  have hsg := sSup_wDist_one_emp_le (le_max_right τ₁ τ₂) hε.1.le hx₀_W1
  have hsum : (TauCeti.wassersteinEDist 1
        (empiricalMeasureOfFintype (fun i ↦ yN i t) : Measure (Vec d))
        (μ t : Measure (Vec d))).toReal +
      (TauCeti.wassersteinEDist 1
        (empiricalMeasureOfFintype (fun k ↦ xN k t) : Measure (Vec d))
        (ν t : Measure (Vec d))).toReal ≤ 2 * C_stab * ε := by nlinarith [hstab, hC_pos]
  exact ⟨m, N, hm_nz, hN_nz, fun i ↦ yN i t, fun k ↦ xN k t, hdN,
    (hballN t ((neg_nonpos.2 hτ).trans ht.1)).1, (hballN t ((neg_nonpos.2 hτ).trans ht.1)).2,
    (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans hsum,
    (le_add_of_nonneg_left ENNReal.toReal_nonneg).trans hsum⟩

/-- Common-window `[-max τ₁ τ₂, 0]` exponential consensus decay on `[0, T)` for any uniformly
compactly supported solution of the macroscopic coupled leader-follower mean-field system. -/
theorem caseTwo_consensus_decay_window
    (hψ : IsLipWeightKernel ψ Lψ) (hφ : IsLipWeightKernel φ Lφ) (hρ : IsLipWeightKernel ρ Lρ)
    (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hT : 0 < T)
    (hf : IsWInftyContinuousOn f (Icc (-max τ₁ τ₂) 0))
    (hg : IsWInftyContinuousOn g (Icc (-max τ₁ τ₂) 0))
    (hsol : IsCaseTwoSol ψ φ ρ τ₁ τ₂ f g T μ ν)
    (hsuppμ : IsUniformCompactSupport μ (Ico (-τ₁) T))
    (hsuppν : IsUniformCompactSupport ν (Ico (-τ₂) T)) :
    let R₀ : ℝ :=
      max (supportWindowRadius (fun s ↦ (f s : Measure (EuclideanSpace ℝ (Fin d)))) (Icc (-τ₁) 0))
        (supportWindowRadius (fun s ↦ (g s : Measure (EuclideanSpace ℝ (Fin d)))) (Icc (-τ₂) 0))
    let γ : ℝ := particleConsensusRate ψ φ ρ τ₁ τ₂ R₀
    0 < γ ∧ ∀ t ∈ Ico 0 T,
      caseTwoDiam μ ν t ≤
        Real.exp (-γ * (t - 2 * max τ₁ τ₂)) * caseTwoInitDiam (max τ₁ τ₂) f g := by
  dsimp only
  obtain ⟨hγ, hdec⟩ := caseTwo_consensus_decay_of_isCaseTwoSol hψ hφ hρ hτ₁ hτ₂ hT
    (hf.mono (Icc_subset_Icc_left (neg_le_neg (le_max_left _ _))))
    (hg.mono (Icc_subset_Icc_left (neg_le_neg (le_max_right _ _)))) hsol hsuppμ hsuppν
  have hD := caseTwoNativeInitDiam_le_caseTwoInitDiam
    (hf.isUniformCompactSupport_of_isCompact isCompact_Icc)
    (hg.isUniformCompactSupport_of_isCompact isCompact_Icc)
  exact ⟨hγ, fun t ht ↦ (hdec t ht).trans (mul_le_mul_of_nonneg_left hD (Real.exp_pos _).le)⟩

end CaseTwoConsensus

/-! ### 4. Unified Mean-Field Well-Posedness and Exponential Consensus Synthesis -/

section UnifiedCaseOne

variable {d m : ℕ} [NeZero m]
  {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Lψ Lφ Lρ : ℝ≥0}
  {τ₁ τ₂ : ℝ} {y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)}
  {g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}

/-- Unified well-posedness, regularity, characteristic pushforward representation, uniqueness, and
global exponential consensus decay for the hybrid leader-follower mean-field system with initial
histories on `[-τ₁, 0]` and `[-τ₂, 0]`. -/
theorem existsUnique_caseOneSol_and_consensus
    (hψ : IsLipWeightKernel ψ Lψ) (hφ : IsLipWeightKernel φ Lφ) (hρ : IsLipWeightKernel ρ Lρ)
    (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hy₀ : ∀ i, ContinuousOn (y₀ i) (Icc (-τ₁) 0))
    (hg : IsWInftyContinuousOn g (Icc (-τ₂) 0)) :
    ∃ (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
      (ν : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
      (X : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (γ : ℝ), 0 < γ ∧
      (∀ T > 0, IsCaseOneSol ψ φ ρ τ₁ τ₂ y₀ g T y ν ∧ (∀ i, ContDiffOn ℝ 1 (y i) (Ico 0 T)) ∧
        IsWInftyContinuousOn ν (Ico 0 T) ∧ IsUniformCompactSupport ν (Ico (-τ₂) T) ∧
        IsCharacteristicFlow (caseOneVel φ ρ τ₁ τ₂ y fun s ↦ (ν s : Measure _)) T X ∧
        (∀ t ∈ Ico 0 T, (ν t : Measure _) = (ν 0 : Measure _).map (X t)) ∧
        (∀ y' ν', IsCaseOneSol ψ φ ρ τ₁ τ₂ y₀ g T y' ν' →
          IsUniformCompactSupport ν' (Ico (-τ₂) T) →
          (∀ i, EqOn (y' i) (y i) (Ico (-τ₁) T)) ∧ EqOn ν' ν (Ico (-τ₂) T))) ∧
      (∀ t : ℝ, 0 ≤ t → caseOneDiam y ν t ≤
        Real.exp (-γ * (t - 2 * max τ₁ τ₂)) * caseOneNativeInitDiam τ₁ τ₂ y₀ g) := by
  obtain ⟨y, ν, X, _, hall⟩ := exists_global_caseOneSol hψ hφ hρ hτ₁ hτ₂ hy₀
    (hg.isNarrowBoundedContOn_of_isCompact isCompact_Icc)
  let R₀ := max (supportWindowRadius (fun s ↦ (g s : Measure (Vec d))) (Icc (-τ₂) 0))
    (leaderInitRadius τ₁ y₀)
  refine ⟨y, ν, X, particleConsensusRate ψ φ ρ τ₁ τ₂ R₀,
    particleConsensusRate_pos hψ.isWeightKernel hφ.isWeightKernel hρ.isWeightKernel
      (le_max_of_le_left hτ₁) (le_max_of_le_left (supportWindowRadius_nonneg _ _)),
    fun T hT ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨hsol, hc1, hWinf, hsupp, hchar, hpush⟩ := hall T hT
    exact ⟨hsol, hc1, hWinf, hsupp, hchar, hpush, fun y' ν' hsol' hsupp' ↦
      eqOn_of_isCaseOneSol hψ hφ hρ hτ₁ hτ₂ hg.continuousOn hsol' hsol hsupp' hsupp⟩
  · obtain ⟨hsol, _, _, hsupp, _, _⟩ := hall (t + 1) (by linarith)
    exact (caseOne_consensus_decay_of_isCaseOneSol hψ hφ hρ hτ₁ hτ₂ (by linarith) hy₀ hg hsol
      hsupp).2 t ⟨ht, by linarith⟩

/-- Common-window `[-max τ₁ τ₂, 0]` unified well-posedness, regularity, characteristic pushforward
representation, uniqueness, and global exponential consensus decay for the hybrid leader-follower
mean-field system. -/
theorem existsUnique_caseOneSol_and_consensus_window
    (hψ : IsLipWeightKernel ψ Lψ) (hφ : IsLipWeightKernel φ Lφ) (hρ : IsLipWeightKernel ρ Lρ)
    (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hy₀ : ∀ i, ContinuousOn (y₀ i) (Icc (-max τ₁ τ₂) 0))
    (hg : IsWInftyContinuousOn g (Icc (-max τ₁ τ₂) 0)) :
    ∃ (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
      (ν : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
      (X : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (γ : ℝ), 0 < γ ∧
      (∀ T > 0, IsCaseOneSol ψ φ ρ τ₁ τ₂ y₀ g T y ν ∧ (∀ i, ContDiffOn ℝ 1 (y i) (Ico 0 T)) ∧
        IsWInftyContinuousOn ν (Ico 0 T) ∧ IsUniformCompactSupport ν (Ico (-τ₂) T) ∧
        IsCharacteristicFlow (caseOneVel φ ρ τ₁ τ₂ y fun s ↦ (ν s : Measure _)) T X ∧
        (∀ t ∈ Ico 0 T, (ν t : Measure _) = (ν 0 : Measure _).map (X t)) ∧
        (∀ y' ν', IsCaseOneSol ψ φ ρ τ₁ τ₂ y₀ g T y' ν' →
          IsUniformCompactSupport ν' (Ico (-τ₂) T) →
          (∀ i, EqOn (y' i) (y i) (Ico (-τ₁) T)) ∧ EqOn ν' ν (Ico (-τ₂) T))) ∧
      (∀ t : ℝ, 0 ≤ t → caseOneDiam y ν t ≤
        Real.exp (-γ * (t - 2 * max τ₁ τ₂)) * caseOneInitDiam (max τ₁ τ₂) y₀ g) := by
  obtain ⟨y, ν, X, γ, hγ, hwp, hdec⟩ := existsUnique_caseOneSol_and_consensus hψ hφ hρ hτ₁ hτ₂
    (fun i ↦ (hy₀ i).mono (Icc_subset_Icc_left (neg_le_neg (le_max_left _ _))))
    (hg.mono (Icc_subset_Icc_left (neg_le_neg (le_max_right _ _))))
  have hD := caseOneNativeInitDiam_le_caseOneInitDiam hy₀
    (hg.isUniformCompactSupport_of_isCompact isCompact_Icc)
  exact ⟨y, ν, X, γ, hγ, hwp, fun t ht ↦
    (hdec t ht).trans (mul_le_mul_of_nonneg_left hD (Real.exp_pos _).le)⟩

end UnifiedCaseOne

section UnifiedCaseTwo

variable {d : ℕ}
  {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Lψ Lφ Lρ : ℝ≥0}
  {τ₁ τ₂ : ℝ} {f g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}

/-- Unified well-posedness, regularity, characteristic pushforward representations, uniqueness, and
global exponential consensus decay for the macroscopic coupled leader-follower mean-field system
with initial histories on `[-τ₁, 0]` and `[-τ₂, 0]`. -/
theorem existsUnique_caseTwoSol_and_consensus
    (hψ : IsLipWeightKernel ψ Lψ) (hφ : IsLipWeightKernel φ Lφ) (hρ : IsLipWeightKernel ρ Lρ)
    (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    (hf : IsWInftyContinuousOn f (Icc (-τ₁) 0)) (hg : IsWInftyContinuousOn g (Icc (-τ₂) 0)) :
    ∃ (μ ν : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
      (X Z : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (γ : ℝ), 0 < γ ∧
      (∀ T > 0, IsCaseTwoSol ψ φ ρ τ₁ τ₂ f g T μ ν ∧
        IsWInftyContinuousOn μ (Ico 0 T) ∧ IsWInftyContinuousOn ν (Ico 0 T) ∧
        IsUniformCompactSupport μ (Ico (-τ₁) T) ∧ IsUniformCompactSupport ν (Ico (-τ₂) T) ∧
        IsCharacteristicFlow (caseTwoLeaderVel ψ τ₁ fun s ↦ (μ s : Measure _)) T X ∧
        IsCharacteristicFlow
          (caseTwoFollowerVel φ ρ τ₁ τ₂ (fun s ↦ (μ s : Measure _)) fun s ↦ (ν s : Measure _))
          T Z ∧
        (∀ t ∈ Ico 0 T, (μ t : Measure _) = (μ 0 : Measure _).map (X t)) ∧
        (∀ t ∈ Ico 0 T, (ν t : Measure _) = (ν 0 : Measure _).map (Z t)) ∧
        (∀ μ' ν', IsCaseTwoSol ψ φ ρ τ₁ τ₂ f g T μ' ν' →
          IsUniformCompactSupport μ' (Ico (-τ₁) T) → IsUniformCompactSupport ν' (Ico (-τ₂) T) →
          EqOn μ' μ (Ico (-τ₁) T) ∧ EqOn ν' ν (Ico (-τ₂) T))) ∧
      (∀ t : ℝ, 0 ≤ t → caseTwoDiam μ ν t ≤
        Real.exp (-γ * (t - 2 * max τ₁ τ₂)) * caseTwoNativeInitDiam τ₁ τ₂ f g) := by
  obtain ⟨μ, ν, X, Z, _, _, hall⟩ := exists_global_caseTwoSol hψ hφ hρ hτ₁ hτ₂
    (hf.isNarrowBoundedContOn_of_isCompact isCompact_Icc)
    (hg.isNarrowBoundedContOn_of_isCompact isCompact_Icc)
  let R₀ := max (supportWindowRadius (fun s ↦ (f s : Measure (Vec d))) (Icc (-τ₁) 0))
    (supportWindowRadius (fun s ↦ (g s : Measure (Vec d))) (Icc (-τ₂) 0))
  refine ⟨μ, ν, X, Z, particleConsensusRate ψ φ ρ τ₁ τ₂ R₀,
    particleConsensusRate_pos hψ.isWeightKernel hφ.isWeightKernel hρ.isWeightKernel
      (le_max_of_le_left hτ₁) (le_max_of_le_left (supportWindowRadius_nonneg _ _)),
    fun T hT ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨hsol, hWμ, hWν, hsμ, hsν, hcX, hcZ, hpX, hpZ⟩ := hall T hT
    exact ⟨hsol, hWμ, hWν, hsμ, hsν, hcX, hcZ, hpX, hpZ, fun μ' ν' hsol' hsμ' hsν' ↦
      eqOn_of_isCaseTwoSol hψ hφ hρ hτ₁ hτ₂ hf.continuousOn hg.continuousOn hsol' hsol hsμ' hsμ
        hsν' hsν⟩
  · obtain ⟨hsol, _, _, hsμ, hsν, _, _, _, _⟩ := hall (t + 1) (by linarith)
    exact (caseTwo_consensus_decay_of_isCaseTwoSol hψ hφ hρ hτ₁ hτ₂ (by linarith) hf hg hsol
      hsμ hsν).2 t ⟨ht, by linarith⟩

/-- Common-window `[-max τ₁ τ₂, 0]` unified well-posedness, regularity, characteristic pushforward
representations, uniqueness, and global exponential consensus decay for the macroscopic coupled
leader-follower mean-field system. -/
theorem existsUnique_caseTwoSol_and_consensus_window
    (hψ : IsLipWeightKernel ψ Lψ) (hφ : IsLipWeightKernel φ Lφ) (hρ : IsLipWeightKernel ρ Lρ)
    (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    (hf : IsWInftyContinuousOn f (Icc (-max τ₁ τ₂) 0))
    (hg : IsWInftyContinuousOn g (Icc (-max τ₁ τ₂) 0)) :
    ∃ (μ ν : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
      (X Z : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (γ : ℝ), 0 < γ ∧
      (∀ T > 0, IsCaseTwoSol ψ φ ρ τ₁ τ₂ f g T μ ν ∧
        IsWInftyContinuousOn μ (Ico 0 T) ∧ IsWInftyContinuousOn ν (Ico 0 T) ∧
        IsUniformCompactSupport μ (Ico (-τ₁) T) ∧ IsUniformCompactSupport ν (Ico (-τ₂) T) ∧
        IsCharacteristicFlow (caseTwoLeaderVel ψ τ₁ fun s ↦ (μ s : Measure _)) T X ∧
        IsCharacteristicFlow
          (caseTwoFollowerVel φ ρ τ₁ τ₂ (fun s ↦ (μ s : Measure _)) fun s ↦ (ν s : Measure _))
          T Z ∧
        (∀ t ∈ Ico 0 T, (μ t : Measure _) = (μ 0 : Measure _).map (X t)) ∧
        (∀ t ∈ Ico 0 T, (ν t : Measure _) = (ν 0 : Measure _).map (Z t)) ∧
        (∀ μ' ν', IsCaseTwoSol ψ φ ρ τ₁ τ₂ f g T μ' ν' →
          IsUniformCompactSupport μ' (Ico (-τ₁) T) → IsUniformCompactSupport ν' (Ico (-τ₂) T) →
          EqOn μ' μ (Ico (-τ₁) T) ∧ EqOn ν' ν (Ico (-τ₂) T))) ∧
      (∀ t : ℝ, 0 ≤ t → caseTwoDiam μ ν t ≤
        Real.exp (-γ * (t - 2 * max τ₁ τ₂)) * caseTwoInitDiam (max τ₁ τ₂) f g) := by
  obtain ⟨μ, ν, X, Z, γ, hγ, hwp, hdec⟩ := existsUnique_caseTwoSol_and_consensus hψ hφ hρ hτ₁ hτ₂
    (hf.mono (Icc_subset_Icc_left (neg_le_neg (le_max_left _ _))))
    (hg.mono (Icc_subset_Icc_left (neg_le_neg (le_max_right _ _))))
  have hD := caseTwoNativeInitDiam_le_caseTwoInitDiam
    (hf.isUniformCompactSupport_of_isCompact isCompact_Icc)
    (hg.isUniformCompactSupport_of_isCompact isCompact_Icc)
  exact ⟨μ, ν, X, Z, γ, hγ, hwp, fun t ht ↦
    (hdec t ht).trans (mul_le_mul_of_nonneg_left hD (Real.exp_pos _).le)⟩

end UnifiedCaseTwo

end Papers.arxiv_2508_08157
