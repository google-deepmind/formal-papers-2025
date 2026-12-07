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

public import Papers.arxiv_2502_08329.WeakDamPosRates

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Dafermos Energy Admissibility and Counterexamples for the Dam-Break Problem

Formalization of Dafermos maximal-dissipation energy admissibility (`IsEnergyAdmissibleOn`) for
Theorem 5.1 of Dalal Daw, Marko Nedeljkov, and Sanja Ružičić, *Maximal dissipation and shallow
water flow -- the dam-break problem* (`arXiv:2502.08329v2`), over both the fixed-bed-trace
piecewise-$C^1$ class `IsWeakDamSolution` and the unrestricted càdlàg-bed-trace branching class
`IsWeakDamSolutionCadlag`, together with explicit counterexamples showing why:
1. the supercritical inflow hypothesis $\sqrt{g h_l} \le u_l$ is necessary;
2. the physical gravity factor $g$ on $b h$ is necessary; and
3. when $[b] < \underline{h}$, admissibility at $\tau > 0$ fails against discontinuous
   càdlàg bed-trace branching (`IsWeakDamSolutionCadlag`).

## Main declarations

* Physical and literal Dafermos energy admissibility over the fixed-bed-trace class
  `IsWeakDamSolution`:
  `dam_break_optimal_phys_energy_admissible`,
  `dam_break_optimal_energy_admissible_of_g_eq_one`,
  `dam_break_optimal_energy_admissible_of_eq`.
* Unrestricted càdlàg-bed-trace Dafermos admissibility at $\tau = 0$ (all $[b] \le \underline{h}$)
  and for all $\tau \in [0, T)$ at the static boundary $[b] = \underline{h}$:
  `dam_break_optimal_phys_energy_admissible_cadlag_zero`,
  `dam_break_optimal_energy_admissible_of_eq_cadlag`.
* Subcritical and unphysical-energy counterexamples:
  `counterexample_theorem5_1_subcritical_R1`,
  `counterexample_literal_swEnergy_admissibility`.

## Source correspondence

Compiled source: `shallow_variable_2.tex` (`arXiv:2502.08329v2`).
* Section 5, Theorem 5.1 (`shallow_variable_2.tex:1115-1227`):
  `dam_break_optimal_phys_energy_admissible`,
  `dam_break_optimal_energy_admissible_of_g_eq_one`,
  `dam_break_optimal_energy_admissible_of_eq`,
  `dam_break_optimal_phys_energy_admissible_cadlag_zero`,
  `dam_break_optimal_energy_admissible_of_eq_cadlag`,
  `counterexample_theorem5_1_subcritical_R1`,
  `counterexample_literal_swEnergy_admissibility`.

## Formalization Notes

See `README.md#formalization-notes`.
* `dam_break_optimal_phys_energy_admissible` establishes `IsEnergyAdmissibleOn` over the
  continuous-bed-trace weak PDE class `IsWeakDamSolution` (where `ContinuousOn V₀ (Ioo 0 T) ∧
  ContinuousOn V₁ (Ioo 0 T)` fixes forward bed traces across $\tau > 0$ and `IsDegenerateStripWave`
  omits $2$-rarefactions from vacuum) for `swPhysEnergy g b V = swEnergy g (g * b) V` under
  supercritical inflow $\sqrt{g h_l} \le u_l$.
* `dam_break_optimal_phys_energy_admissible_cadlag_zero` establishes genuine $\tau = 0$
  Dafermos admissibility over the unrestricted càdlàg branching class `IsWeakDamSolutionCadlag`,
  and `dam_break_optimal_energy_admissible_of_eq_cadlag` establishes full $[0, T)$
  `IsEnergyAdmissibleOn` over `IsWeakDamSolutionCadlag` at $[b] = \underline{h}$.
* `counterexample_theorem5_1_subcritical_R1` and `counterexample_literal_swEnergy_admissibility`
  establish necessity of $\sqrt{g h_l} \le u_l$ and of the gravity factor $g$ on $b h$ (see
  `DamBreakBranchingCounterexample.lean` for the $\tau > 0$ càdlàg-branching counterexample
  `counterexample_theorem5_1_cadlag_branching` when $[b] < \underline{h}$).
-/

public section
noncomputable section

namespace Papers.arxiv_2502_08329

open MeasureTheory Set Filter Topology

/-! ### 1. Dafermos energy admissibility for optimal dam-break connections -/

section DamBreakAdmissibilityTheorems

private lemma g_mul_bedStep_eq (g b₀ b₁ : ℝ) :
    (fun x ↦ g * bedStep b₀ b₁ x) = bedStep (g * b₀) (g * b₁) := by
  ext x; simp [bedStep_def, apply_ite (g * ·)]

private lemma isDamConnection_shift {g b₀ b₁ b₀' b₁' : ℝ} (hstep : b₁ - b₀ = b₁' - b₀')
    {Vₗ V₀ V₁ : Fin 2 → ℝ} :
    IsDamConnection g b₀ b₁ Vₗ V₀ V₁ ↔ IsDamConnection g b₀' b₁' Vₗ V₀ V₁ := by
  simp only [isDamConnection_iff, isStationaryShadowWaveRH_iff, isJumpEntropyAdmissible_iff]
  refine and_congr_right fun _ ↦ and_congr ?_ (and_congr ?_ Iff.rfl)
  · constructor
    · rintro ⟨χ, hχ, hm, hmom⟩
      exact ⟨χ, hχ, hm, by rw [← hstep]; exact hmom⟩
    · rintro ⟨χ, hχ, hm, hmom⟩
      exact ⟨χ, hχ, hm, by rw [hstep]; exact hmom⟩
  · constructor <;> intro h <;> linarith

private lemma oneShock_mass_diff_identity {g hₗ uₗ h₀ : ℝ} (hg : 0 < g) (hhₗ : 0 < hₗ)
    (hh₀ : 0 < h₀) :
    -oneShockSpeed g hₗ uₗ h₀ * (h₀ - hₗ) =
      hₗ * uₗ - h₀ * oneShockVelocity g hₗ uₗ h₀ := by
  rw [oneShockSpeed_def, oneShockVelocity_def]
  have hrad_nonneg : 0 ≤ g / 2 * (1 / h₀ + 1 / hₗ) := by positivity
  have hS : Real.sqrt (g * (h₀ + hₗ) * h₀ / (2 * hₗ)) =
      Real.sqrt (g / 2 * (1 / h₀ + 1 / hₗ)) * h₀ := by
    have h1 : g * (h₀ + hₗ) * h₀ / (2 * hₗ) = g / 2 * (1 / h₀ + 1 / hₗ) * h₀ ^ 2 := by
      field_simp [hhₗ.ne', hh₀.ne']; ring
    rw [h1, Real.sqrt_mul hrad_nonneg, Real.sqrt_sq hh₀.le]
  rw [hS]
  ring

private lemma physRate_eq_shift {g b₀ b₁ hₗ uₗ : ℝ} {V₀ V₁ : Fin 2 → ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) (hhl₀ : hₗ ≤ V₀ 0)
    (hu₀_eq : V₀ 1 = oneShockVelocity g hₗ uₗ (V₀ 0))
    (hmass : V₁ 0 * V₁ 1 = V₀ 0 * V₀ 1) :
    leftShockEnergyProd g (g * b₀) hₗ uₗ (V₀ 0) + swEnergyFlux g b₁ V₁ =
      (leftShockEnergyProd g 0 hₗ uₗ (V₀ 0) + swEnergyFlux g (b₁ - b₀) V₁) +
        g * b₀ * (hₗ * uₗ) := by
  have hh₀ : 0 < V₀ 0 := hhₗ.trans_le hhl₀
  have hmass_s1 := oneShock_mass_diff_identity hg hhₗ hh₀ (uₗ := uₗ)
  rw [leftShockEnergyProd_def, leftShockEnergyProd_def, swEnergyFlux_def, swEnergyFlux_def]
  simp only [swEnergy_pair]
  have hdiff : -oneShockSpeed g hₗ uₗ (V₀ 0) * (g * b₀ * V₀ 0 - g * b₀ * hₗ) =
      g * b₀ * (hₗ * uₗ - V₀ 0 * oneShockVelocity g hₗ uₗ (V₀ 0)) := by
    calc -oneShockSpeed g hₗ uₗ (V₀ 0) * (g * b₀ * V₀ 0 - g * b₀ * hₗ)
        = g * b₀ * (-oneShockSpeed g hₗ uₗ (V₀ 0) * (V₀ 0 - hₗ)) := by ring
      _ = g * b₀ * (hₗ * uₗ - V₀ 0 * oneShockVelocity g hₗ uₗ (V₀ 0)) := by rw [hmass_s1]
  have hflux_diff : g * V₁ 1 * V₁ 0 * (V₁ 0 + b₁) -
      g * V₁ 1 * V₁ 0 * (V₁ 0 + (b₁ - b₀)) =
      g * b₀ * (V₀ 0 * oneShockVelocity g hₗ uₗ (V₀ 0)) := by
    rw [← hu₀_eq, ← hmass]
    ring
  linarith

private lemma damRate_shift_branch {g b₀ b₁ hₗ uₗ : ℝ} {V₀ V₁ : Fin 2 → ℝ}
    (hg : 0 < g) (hb : b₀ < b₁) (hhₗ : 0 < hₗ) (hsup : Real.sqrt (g * hₗ) ≤ uₗ)
    (hc0 : IsDamConnection g 0 (b₁ - b₀) ![hₗ, uₗ] V₀ V₁)
    (hmin0 : ∀ V₀' V₁' : Fin 2 → ℝ, IsDamConnection g 0 (b₁ - b₀) ![hₗ, uₗ] V₀' V₁' →
      leftShockEnergyProd g 0 hₗ uₗ (V₀ 0) + swEnergyFlux g (b₁ - b₀) V₁ ≤
        leftShockEnergyProd g 0 hₗ uₗ (V₀' 0) + swEnergyFlux g (b₁ - b₀) V₁') :
    IsDamConnection g b₀ b₁ ![hₗ, uₗ] V₀ V₁ ∧
      ∀ V₀' V₁' : Fin 2 → ℝ, IsDamConnection g b₀ b₁ ![hₗ, uₗ] V₀' V₁' →
        leftShockEnergyProd g (g * b₀) hₗ uₗ (V₀ 0) + swEnergyFlux g b₁ V₁ ≤
          leftShockEnergyProd g (g * b₀) hₗ uₗ (V₀' 0) + swEnergyFlux g b₁ V₁' := by
  have hc : IsDamConnection g b₀ b₁ ![hₗ, uₗ] V₀ V₁ :=
    (isDamConnection_shift (b₀' := 0) (b₁' := b₁ - b₀) (by ring)).mpr hc0
  refine ⟨hc, fun V₀' V₁' hconn' ↦ ?_⟩
  have hconn'' := (isDamConnection_shift (b₀' := 0) (b₁' := b₁ - b₀) (by ring)).mp hconn'
  have hS1 := dam_connection_supercritical_left_S1 hg hhₗ (by simpa using hsup) hb hc
  have hS1' := dam_connection_supercritical_left_S1 hg hhₗ (by simpa using hsup) hb hconn'
  obtain ⟨_, _, hmass, _⟩ := hc.2.1
  obtain ⟨_, _, hmass', _⟩ := hconn'.2.1
  have hu₀_eq : V₀ 1 = oneShockVelocity g hₗ uₗ (V₀ 0) := by simpa using hS1.1.2.2
  have hu₀_eq' : V₀' 1 = oneShockVelocity g hₗ uₗ (V₀' 0) := by simpa using hS1'.1.2.2
  have he1 := physRate_eq_shift (b₀ := b₀) (b₁ := b₁) hg hhₗ hS1.1.2.1.le hu₀_eq hmass
  have he2 := physRate_eq_shift (b₀ := b₀) (b₁ := b₁) hg hhₗ hS1'.1.2.1.le hu₀_eq' hmass'
  linarith [hmin0 V₀' V₁' hconn'']

private lemma damRate_of_optimal {g b₀ b₁ hₗ uₗ : ℝ}
    (hg : 0 < g) (hb : b₀ < b₁) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ)
    (hsup : Real.sqrt (g * hₗ) ≤ uₗ) (hb_le : b₁ - b₀ ≤ maxDepthRoot g hₗ uₗ) :
    ∃ hₘ ∈ branchOneDomain g b₀ b₁ hₗ uₗ,
      IsMinOn (fun h₀ ↦ damEnergyProd g 0 (b₁ - b₀) hₗ uₗ h₀ (branchOneDepth g hₗ uₗ h₀))
        (branchOneDomain g b₀ b₁ hₗ uₗ) hₘ ∧
      ∃ hₙ : ℝ,
        ((branchTwoDomain g b₀ b₁ hₗ uₗ).Nonempty →
          hₙ ∈ branchTwoDomain g b₀ b₁ hₗ uₗ ∧
            IsMinOn (fun h₀ ↦ damEnergyProd g 0 (b₁ - b₀) hₗ uₗ h₀ (h₀ - (b₁ - b₀)))
              (branchTwoDomain g b₀ b₁ hₗ uₗ) hₙ) ∧
        ((branchTwoDomain g b₀ b₁ hₗ uₗ).Nonempty ∧
            damEnergyProd g 0 (b₁ - b₀) hₗ uₗ hₙ (hₙ - (b₁ - b₀)) <
              damEnergyProd g 0 (b₁ - b₀) hₗ uₗ hₘ (branchOneDepth g hₗ uₗ hₘ) →
          let h₁ := hₙ - (b₁ - b₀)
          let u₀ := oneShockVelocity g hₗ uₗ hₙ
          let V₀ := ![hₙ, u₀]
          let V₁ := ![h₁, jumpRightVelocity hₙ u₀ h₁]
          IsDamConnection g b₀ b₁ ![hₗ, uₗ] V₀ V₁ ∧
            ∀ V₀' V₁' : Fin 2 → ℝ, IsDamConnection g b₀ b₁ ![hₗ, uₗ] V₀' V₁' →
              leftShockEnergyProd g (g * b₀) hₗ uₗ (V₀ 0) + swEnergyFlux g b₁ V₁ ≤
                leftShockEnergyProd g (g * b₀) hₗ uₗ (V₀' 0) + swEnergyFlux g b₁ V₁') ∧
        (¬ ((branchTwoDomain g b₀ b₁ hₗ uₗ).Nonempty ∧
              damEnergyProd g 0 (b₁ - b₀) hₗ uₗ hₙ (hₙ - (b₁ - b₀)) <
                damEnergyProd g 0 (b₁ - b₀) hₗ uₗ hₘ (branchOneDepth g hₗ uₗ hₘ)) →
          let h₁ := branchOneDepth g hₗ uₗ hₘ
          let u₀ := oneShockVelocity g hₗ uₗ hₘ
          let V₀ := ![hₘ, u₀]
          let V₁ := ![h₁, jumpRightVelocity hₘ u₀ h₁]
          IsDamConnection g b₀ b₁ ![hₗ, uₗ] V₀ V₁ ∧
            ∀ V₀' V₁' : Fin 2 → ℝ, IsDamConnection g b₀ b₁ ![hₗ, uₗ] V₀' V₁' →
              leftShockEnergyProd g (g * b₀) hₗ uₗ (V₀ 0) + swEnergyFlux g b₁ V₁ ≤
                leftShockEnergyProd g (g * b₀) hₗ uₗ (V₀' 0) + swEnergyFlux g b₁ V₁') := by
  have hb' : 0 < (b₁ - b₀) - 0 := by linarith
  have hb_le' : (b₁ - b₀) - 0 ≤ maxDepthRoot g hₗ uₗ := by simpa using hb_le
  have hdom1 : branchOneDomain g 0 (b₁ - b₀) hₗ uₗ = branchOneDomain g b₀ b₁ hₗ uₗ := by
    ext x; simp [branchOneDomain_def, jumpRootResid_def]
  have hhat : criticalJumpDepth g 0 (b₁ - b₀) hₗ uₗ = criticalJumpDepth g b₀ b₁ hₗ uₗ := by
    simp [criticalJumpDepth_def, jumpRootResid_def]
  have hdom2 : branchTwoDomain g 0 (b₁ - b₀) hₗ uₗ = branchTwoDomain g b₀ b₁ hₗ uₗ := by
    ext x; simp [branchTwoDomain_def, hhat]
  obtain ⟨hₘ, hm_mem, hm_min, hₙ, hn_spec, h_br2, h_br1⟩ :=
    dam_break_optimal_connection hg hb' hhₗ huₗ hsup hb_le'
  rw [hdom1] at hm_mem hm_min
  rw [hdom2] at hn_spec h_br2 h_br1
  simp only [sub_zero] at hn_spec h_br2 h_br1
  refine ⟨hₘ, hm_mem, hm_min, hₙ, hn_spec, ?_, ?_⟩
  · intro hcond
    obtain ⟨hc2, hmin2⟩ := h_br2 hcond
    refine damRate_shift_branch hg hb hhₗ hsup hc2 fun V₀' V₁' hconn' ↦ ?_
    have hle := hmin2 V₀' V₁' hconn'
    rwa [damEnergyProd_def] at hle
  · intro hcond
    obtain ⟨hc1, hmin1⟩ := h_br1 hcond
    refine damRate_shift_branch hg hb hhₗ hsup hc1 fun V₀' V₁' hconn' ↦ ?_
    have hle := hmin1 V₀' V₁' hconn'
    rwa [damEnergyProd_def] at hle

private lemma damWave_phys_energy_admissible_of_min {g b₀ b₁ hₗ uₗ T : ℝ}
    {V₀ V₁ : Fin 2 → ℝ} (hg : 0 < g) (hb : b₀ < b₁) (hhₗ : 0 < hₗ)
    (hsup : Real.sqrt (g * hₗ) ≤ uₗ) (hT : 0 < T)
    (hconn : IsDamConnection g b₀ b₁ ![hₗ, uₗ] V₀ V₁)
    (hmin_rate : ∀ V₀' V₁' : Fin 2 → ℝ, IsDamConnection g b₀ b₁ ![hₗ, uₗ] V₀' V₁' →
      leftShockEnergyProd g (g * b₀) hₗ uₗ (V₀ 0) + swEnergyFlux g b₁ V₁ ≤
        leftShockEnergyProd g (g * b₀) hₗ uₗ (V₀' 0) + swEnergyFlux g b₁ V₁') :
    IsEnergyAdmissibleOn g (fun x ↦ g * bedStep b₀ b₁ x) T
      (IsWeakDamSolution g b₀ b₁ T ![hₗ, uₗ]) (damWaveProfile g ![hₗ, uₗ] V₀ V₁) := by
  have huₗ_nn : 0 ≤ uₗ := (Real.sqrt_nonneg _).trans hsup
  have hbed : (fun x ↦ g * bedStep b₀ b₁ x) = bedStep (g * b₀) (g * b₁) :=
    g_mul_bedStep_eq g b₀ b₁
  intro L hL hconst
  rintro ⟨Vbar, hweak_bar, τ, ⟨hτ_ge, hτ_lt⟩, hagree, dV, dVbar, hdV, hdVbar, hlt⟩
  have hS1 := dam_connection_supercritical_left_S1 hg hhₗ (by simpa using hsup) hb hconn
  rcases eq_or_lt_of_le hτ_ge with rfl | hτ_pos
  · rw [hbed] at hdVbar
    obtain ⟨V₀', V₁', hconn', hcases⟩ := damConnection_and_rate_of_weakDamSolution_zero
      (b_lo := g * b₀) (b_hi := g * b₁) hg hb hhₗ huₗ_nn hL hweak_bar hdVbar
    have hS1' := dam_connection_supercritical_left_S1 hg hhₗ (by simpa using hsup) hb hconn'
    have hd_bar : dVbar = leftShockEnergyProd g (g * b₀) hₗ uₗ (V₀' 0) + swEnergyFlux g b₁ V₁' := by
      rcases hcases with ⟨heq0, _⟩ | ⟨_, _, hd⟩ | ⟨hR1', _⟩
      · exfalso; linarith [hS1'.1.2.1, congrArg (fun V ↦ V 0) heq0]
      · simpa [swLitEnergyFlux_phys] using hd
      · exfalso; linarith [hS1'.1.2.1, hR1'.2.1]
    have hvac : 0 ≤ V₁ 0 ∧ 0 ≤ V₁ 1 - Real.sqrt (g * V₁ 0) := by
      rcases hconn.2.2.2 with rfl | ⟨h1, _, hlam⟩
      · simp
      · exact ⟨h1.le, by simpa [PDE.ShallowWater.swEigenvalues_zero,
          PDE.ShallowWater.waveSpeed_def] using hlam⟩
    have hd_W := hasDerivWithinAt_intervalTotalEnergy_damWaveProfile_phys hg hvac.1 hvac.2
      hS1.2.1 hS1.1.2.2 hL (b₀ := b₀) (b₁ := b₁)
    have heq1 : dV = leftShockEnergyProd g (g * b₀) hₗ uₗ (V₀ 0) + swEnergyFlux g b₁ V₁ :=
      (uniqueDiffWithinAt_Ici 0).eq_deriv _ hdV hd_W
    linarith [hmin_rate V₀' V₁' hconn']
  · rw [hbed] at hdV hdVbar
    have heq := hasDerivWithinAt_weakDamSolution_eq_damWave_gt
      (b_lo := g * b₀) (b_hi := g * b₁) hg hb hhₗ huₗ_nn hT ⟨hτ_pos, hτ_lt⟩ hL
      ⟨V₀, V₁, hconn, Or.inl ⟨Or.inr hS1.1, rfl⟩⟩ hconst hweak_bar hagree hdV hdVbar
    linarith

private lemma damWave_lit_energy_admissible_of_min {b₀ b₁ hₗ uₗ T : ℝ}
    {V₀ V₁ : Fin 2 → ℝ} (hb : b₀ < b₁) (hhₗ : 0 < hₗ)
    (hsup : Real.sqrt (1 * hₗ) ≤ uₗ) (hT : 0 < T)
    (hconn : IsDamConnection 1 b₀ b₁ ![hₗ, uₗ] V₀ V₁)
    (hmin_rate : ∀ V₀' V₁' : Fin 2 → ℝ, IsDamConnection 1 b₀ b₁ ![hₗ, uₗ] V₀' V₁' →
      leftShockEnergyProd 1 b₀ hₗ uₗ (V₀ 0) + swEnergyFlux 1 b₁ V₁ ≤
        leftShockEnergyProd 1 b₀ hₗ uₗ (V₀' 0) + swEnergyFlux 1 b₁ V₁') :
    IsEnergyAdmissibleOn 1 (bedStep b₀ b₁) T
      (IsWeakDamSolution 1 b₀ b₁ T ![hₗ, uₗ]) (damWaveProfile 1 ![hₗ, uₗ] V₀ V₁) := by
  have huₗ_nn : 0 ≤ uₗ := (Real.sqrt_nonneg _).trans hsup
  intro L hL hconst
  rintro ⟨Vbar, hweak_bar, τ, ⟨hτ_ge, hτ_lt⟩, hagree, dV, dVbar, hdV, hdVbar, hlt⟩
  have hS1 := dam_connection_supercritical_left_S1 one_pos hhₗ (by simpa using hsup) hb hconn
  rcases eq_or_lt_of_le hτ_ge with rfl | hτ_pos
  · obtain ⟨V₀', V₁', hconn', hcases⟩ := damConnection_and_rate_of_weakDamSolution_zero
      (b_lo := b₀) (b_hi := b₁) one_pos hb hhₗ huₗ_nn hL hweak_bar hdVbar
    have hS1' := dam_connection_supercritical_left_S1 one_pos hhₗ (by simpa using hsup) hb hconn'
    have hd_bar : dVbar = leftShockEnergyProd 1 b₀ hₗ uₗ (V₀' 0) + swEnergyFlux 1 b₁ V₁' := by
      rcases hcases with ⟨heq0, _⟩ | ⟨_, _, hd⟩ | ⟨hR1', _⟩
      · exfalso; linarith [hS1'.1.2.1, congrArg (fun V ↦ V 0) heq0]
      · simpa [swLitEnergyFlux_g_one] using hd
      · exfalso; linarith [hS1'.1.2.1, hR1'.2.1]
    have hvac : 0 ≤ V₁ 0 ∧ 0 ≤ V₁ 1 - Real.sqrt (1 * V₁ 0) := by
      rcases hconn.2.2.2 with rfl | ⟨h1, _, hlam⟩
      · simp
      · exact ⟨h1.le, by simpa [PDE.ShallowWater.swEigenvalues_zero,
          PDE.ShallowWater.waveSpeed_def] using hlam⟩
    have hd_W := hasDerivWithinAt_intervalTotalEnergy_damWaveProfile_lit one_pos hvac.1 hvac.2
      hS1.2.1 hS1.1.2.2 hL (b₀ := b₀) (b₁ := b₁)
    have hlu0 : ![hₗ, uₗ] 0 = hₗ := rfl
    have hlu1 : ![hₗ, uₗ] 1 = uₗ := rfl
    have heq1 : dV = leftShockEnergyProd 1 b₀ hₗ uₗ (V₀ 0) + swEnergyFlux 1 b₁ V₁ := by
      have hu := (uniqueDiffWithinAt_Ici 0).eq_deriv _ hdV hd_W
      rw [hlu0, hlu1] at hu
      simp only [sub_self, zero_mul, add_zero] at hu
      exact hu
    linarith [hmin_rate V₀' V₁' hconn']
  · have heq := hasDerivWithinAt_weakDamSolution_eq_damWave_gt
      (b_lo := b₀) (b_hi := b₁) one_pos hb hhₗ huₗ_nn hT ⟨hτ_pos, hτ_lt⟩ hL
      ⟨V₀, V₁, hconn, Or.inl ⟨Or.inr hS1.1, rfl⟩⟩ hconst hweak_bar hagree hdV hdVbar
    linarith

/-- Physical Dafermos energy admissibility (`IsEnergyAdmissibleOn` over the continuous-bed-trace
class `IsWeakDamSolution`) for the optimal dam-break wave profile over $[0, T]$ under supercritical
inflow $\sqrt{g h_l} \le u_l$ and $b_1 - b_0 \le \underline{h}$, using
`swPhysEnergy g b V = swEnergy g (g * b) V`.

Note: because `IsWeakDamSolution` enforces `ContinuousOn V₀ (Ioo 0 T) ∧ ContinuousOn V₁ (Ioo 0 T)`,
this statement restricts $\tau > 0$ competitors to fixed bed traces; see
`dam_break_optimal_phys_energy_admissible_cadlag_zero` ($\tau = 0$ over `IsWeakDamSolutionCadlag`)
and `counterexample_theorem5_1_cadlag_branching` ($\tau > 0$ failure for $[b] < \underline{h}$). -/
theorem dam_break_optimal_phys_energy_admissible {g b₀ b₁ hₗ uₗ T : ℝ}
    (hg : 0 < g) (hb : b₀ < b₁) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ)
    (hsup : Real.sqrt (g * hₗ) ≤ uₗ) (hb_le : b₁ - b₀ ≤ maxDepthRoot g hₗ uₗ)
    (hT : 0 < T) :
    ∃ hₘ ∈ branchOneDomain g b₀ b₁ hₗ uₗ,
      IsMinOn (fun h₀ ↦ damEnergyProd g 0 (b₁ - b₀) hₗ uₗ h₀ (branchOneDepth g hₗ uₗ h₀))
        (branchOneDomain g b₀ b₁ hₗ uₗ) hₘ ∧
      ∃ hₙ : ℝ,
        ((branchTwoDomain g b₀ b₁ hₗ uₗ).Nonempty →
          hₙ ∈ branchTwoDomain g b₀ b₁ hₗ uₗ ∧
            IsMinOn (fun h₀ ↦ damEnergyProd g 0 (b₁ - b₀) hₗ uₗ h₀ (h₀ - (b₁ - b₀)))
              (branchTwoDomain g b₀ b₁ hₗ uₗ) hₙ) ∧
        let M₁ := damEnergyProd g 0 (b₁ - b₀) hₗ uₗ hₘ (branchOneDepth g hₗ uₗ hₘ)
        let M₂ := damEnergyProd g 0 (b₁ - b₀) hₗ uₗ hₙ (hₙ - (b₁ - b₀))
        ((branchTwoDomain g b₀ b₁ hₗ uₗ).Nonempty ∧ M₂ < M₁ →
          let h₁ := hₙ - (b₁ - b₀)
          let u₀ := oneShockVelocity g hₗ uₗ hₙ
          let V₀ := ![hₙ, u₀]
          let V₁ := ![h₁, jumpRightVelocity hₙ u₀ h₁]
          let W := damWaveProfile g ![hₗ, uₗ] V₀ V₁
          IsDamConnection g b₀ b₁ ![hₗ, uₗ] V₀ V₁ ∧
            IsDamRiemannSolution g b₀ b₁ ![hₗ, uₗ] W ∧
            IsWeakDamSolution g b₀ b₁ T ![hₗ, uₗ] W ∧
            IsEnergyAdmissibleOn g (fun x ↦ g * bedStep b₀ b₁ x) T
              (IsWeakDamSolution g b₀ b₁ T ![hₗ, uₗ]) W) ∧
        (¬ ((branchTwoDomain g b₀ b₁ hₗ uₗ).Nonempty ∧ M₂ < M₁) →
          let h₁ := branchOneDepth g hₗ uₗ hₘ
          let u₀ := oneShockVelocity g hₗ uₗ hₘ
          let V₀ := ![hₘ, u₀]
          let V₁ := ![h₁, jumpRightVelocity hₘ u₀ h₁]
          let W := damWaveProfile g ![hₗ, uₗ] V₀ V₁
          IsDamConnection g b₀ b₁ ![hₗ, uₗ] V₀ V₁ ∧
            IsDamRiemannSolution g b₀ b₁ ![hₗ, uₗ] W ∧
            IsWeakDamSolution g b₀ b₁ T ![hₗ, uₗ] W ∧
            IsEnergyAdmissibleOn g (fun x ↦ g * bedStep b₀ b₁ x) T
              (IsWeakDamSolution g b₀ b₁ T ![hₗ, uₗ]) W) := by
  obtain ⟨hₘ, hm_mem, hm_min, hₙ, hn_spec, h_br2, h_br1⟩ :=
    damRate_of_optimal hg hb hhₗ huₗ hsup hb_le
  refine ⟨hₘ, hm_mem, hm_min, hₙ, hn_spec, ?_, ?_⟩
  · intro hcond
    obtain ⟨hconn, hmin_rate⟩ := h_br2 hcond
    have hS1 := dam_connection_supercritical_left_S1 hg hhₗ (by simpa using hsup) hb hconn
    have hsol : IsDamRiemannSolution g b₀ b₁ ![hₗ, uₗ] _ :=
      ⟨_, _, hconn, Or.inl ⟨Or.inr hS1.1, rfl⟩⟩
    exact ⟨hconn, hsol, isWeakDamSolution_of_isDamRiemannSolution hg hb hhₗ huₗ.le hT hsol,
      damWave_phys_energy_admissible_of_min hg hb hhₗ hsup hT hconn hmin_rate⟩
  · intro hcond
    obtain ⟨hconn, hmin_rate⟩ := h_br1 hcond
    have hS1 := dam_connection_supercritical_left_S1 hg hhₗ (by simpa using hsup) hb hconn
    have hsol : IsDamRiemannSolution g b₀ b₁ ![hₗ, uₗ] _ :=
      ⟨_, _, hconn, Or.inl ⟨Or.inr hS1.1, rfl⟩⟩
    exact ⟨hconn, hsol, isWeakDamSolution_of_isDamRiemannSolution hg hb hhₗ huₗ.le hT hsol,
      damWave_phys_energy_admissible_of_min hg hb hhₗ hsup hT hconn hmin_rate⟩

/-- Literal Dafermos energy admissibility (`IsEnergyAdmissibleOn 1 (bedStep b₀ b₁) T` over the
continuous-bed-trace class `IsWeakDamSolution`) when $g = 1$ (since $b h = g b h$). -/
theorem dam_break_optimal_energy_admissible_of_g_eq_one {b₀ b₁ hₗ uₗ T : ℝ}
    (hb : b₀ < b₁) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ)
    (hsup : Real.sqrt (1 * hₗ) ≤ uₗ) (hb_le : b₁ - b₀ ≤ maxDepthRoot 1 hₗ uₗ)
    (hT : 0 < T) :
    ∃ hₘ ∈ branchOneDomain 1 b₀ b₁ hₗ uₗ,
      IsMinOn (fun h₀ ↦ damEnergyProd 1 b₀ b₁ hₗ uₗ h₀ (branchOneDepth 1 hₗ uₗ h₀))
        (branchOneDomain 1 b₀ b₁ hₗ uₗ) hₘ ∧
      ∃ hₙ : ℝ,
        ((branchTwoDomain 1 b₀ b₁ hₗ uₗ).Nonempty →
          hₙ ∈ branchTwoDomain 1 b₀ b₁ hₗ uₗ ∧
            IsMinOn (fun h₀ ↦ damEnergyProd 1 b₀ b₁ hₗ uₗ h₀ (h₀ - (b₁ - b₀)))
              (branchTwoDomain 1 b₀ b₁ hₗ uₗ) hₙ) ∧
        let M₁ := damEnergyProd 1 b₀ b₁ hₗ uₗ hₘ (branchOneDepth 1 hₗ uₗ hₘ)
        let M₂ := damEnergyProd 1 b₀ b₁ hₗ uₗ hₙ (hₙ - (b₁ - b₀))
        ((branchTwoDomain 1 b₀ b₁ hₗ uₗ).Nonempty ∧ M₂ < M₁ →
          let h₁ := hₙ - (b₁ - b₀)
          let u₀ := oneShockVelocity 1 hₗ uₗ hₙ
          let V₀ := ![hₙ, u₀]
          let V₁ := ![h₁, jumpRightVelocity hₙ u₀ h₁]
          let W := damWaveProfile 1 ![hₗ, uₗ] V₀ V₁
          IsDamConnection 1 b₀ b₁ ![hₗ, uₗ] V₀ V₁ ∧
            IsDamRiemannSolution 1 b₀ b₁ ![hₗ, uₗ] W ∧
            IsWeakDamSolution 1 b₀ b₁ T ![hₗ, uₗ] W ∧
            IsEnergyAdmissibleOn 1 (bedStep b₀ b₁) T
              (IsWeakDamSolution 1 b₀ b₁ T ![hₗ, uₗ]) W) ∧
        (¬ ((branchTwoDomain 1 b₀ b₁ hₗ uₗ).Nonempty ∧ M₂ < M₁) →
          let h₁ := branchOneDepth 1 hₗ uₗ hₘ
          let u₀ := oneShockVelocity 1 hₗ uₗ hₘ
          let V₀ := ![hₘ, u₀]
          let V₁ := ![h₁, jumpRightVelocity hₘ u₀ h₁]
          let W := damWaveProfile 1 ![hₗ, uₗ] V₀ V₁
          IsDamConnection 1 b₀ b₁ ![hₗ, uₗ] V₀ V₁ ∧
            IsDamRiemannSolution 1 b₀ b₁ ![hₗ, uₗ] W ∧
            IsWeakDamSolution 1 b₀ b₁ T ![hₗ, uₗ] W ∧
            IsEnergyAdmissibleOn 1 (bedStep b₀ b₁) T
              (IsWeakDamSolution 1 b₀ b₁ T ![hₗ, uₗ]) W) := by
  obtain ⟨hₘ, hm_mem, hm_min, hₙ, hn_spec, h_br2, h_br1⟩ :=
    dam_break_optimal_connection (g := 1) (b₀ := b₀) (b₁ := b₁)
      one_pos (sub_pos.mpr hb) hhₗ huₗ hsup hb_le
  refine ⟨hₘ, hm_mem, hm_min, hₙ, hn_spec, ?_, ?_⟩
  · intro hcond
    obtain ⟨hc2, hmin2⟩ := h_br2 hcond
    have hS1 := dam_connection_supercritical_left_S1 one_pos hhₗ (by simpa using hsup) hb hc2
    have hmin2' : ∀ V₀' V₁' : Fin 2 → ℝ, IsDamConnection 1 b₀ b₁ ![hₗ, uₗ] V₀' V₁' →
        leftShockEnergyProd 1 b₀ hₗ uₗ (![hₙ, oneShockVelocity 1 hₗ uₗ hₙ] 0) +
          swEnergyFlux 1 b₁
            ![hₙ - (b₁ - b₀),
              jumpRightVelocity hₙ (oneShockVelocity 1 hₗ uₗ hₙ) (hₙ - (b₁ - b₀))] ≤
          leftShockEnergyProd 1 b₀ hₗ uₗ (V₀' 0) + swEnergyFlux 1 b₁ V₁' := by
      intro V₀' V₁' hconn'
      simpa [damEnergyProd_def] using hmin2 V₀' V₁' hconn'
    have hsol : IsDamRiemannSolution 1 b₀ b₁ ![hₗ, uₗ] _ := ⟨_, _, hc2, Or.inl ⟨Or.inr hS1.1, rfl⟩⟩
    exact ⟨hc2, hsol, isWeakDamSolution_of_isDamRiemannSolution one_pos hb hhₗ huₗ.le hT hsol,
      damWave_lit_energy_admissible_of_min hb hhₗ hsup hT hc2 hmin2'⟩
  · intro hcond
    obtain ⟨hc1, hmin1⟩ := h_br1 hcond
    have hS1 := dam_connection_supercritical_left_S1 one_pos hhₗ (by simpa using hsup) hb hc1
    have hmin1' : ∀ V₀' V₁' : Fin 2 → ℝ, IsDamConnection 1 b₀ b₁ ![hₗ, uₗ] V₀' V₁' →
        leftShockEnergyProd 1 b₀ hₗ uₗ (![hₘ, oneShockVelocity 1 hₗ uₗ hₘ] 0) +
          swEnergyFlux 1 b₁
            ![branchOneDepth 1 hₗ uₗ hₘ,
              jumpRightVelocity hₘ (oneShockVelocity 1 hₗ uₗ hₘ) (branchOneDepth 1 hₗ uₗ hₘ)] ≤
          leftShockEnergyProd 1 b₀ hₗ uₗ (V₀' 0) + swEnergyFlux 1 b₁ V₁' := by
      intro V₀' V₁' hconn'
      simpa [damEnergyProd_def] using hmin1 V₀' V₁' hconn'
    have hsol : IsDamRiemannSolution 1 b₀ b₁ ![hₗ, uₗ] _ := ⟨_, _, hc1, Or.inl ⟨Or.inr hS1.1, rfl⟩⟩
    exact ⟨hc1, hsol, isWeakDamSolution_of_isDamRiemannSolution one_pos hb hhₗ huₗ.le hT hsol,
      damWave_lit_energy_admissible_of_min hb hhₗ hsup hT hc1 hmin1'⟩

/-- Static boundary case $[b] = \underline{h}$: unconditionally for all $g > 0$, $h_l > 0$, and
$u_l > 0$ (without requiring supercritical inflow), the static profile $V_0 = (\underline{h}, 0)$,
$V_1 = (0, 0)$ is the unique `IsDamRiemannSolution` and satisfies literal
`IsEnergyAdmissibleOn g (bedStep b₀ b₁) T` over the continuous-bed-trace weak PDE class
`IsWeakDamSolution g b₀ b₁ T ![hₗ, uₗ]`; see `dam_break_optimal_energy_admissible_of_eq_cadlag`
for the unrestricted càdlàg class `IsWeakDamSolutionCadlag`. -/
theorem dam_break_optimal_energy_admissible_of_eq {g b₀ b₁ hₗ uₗ T : ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ)
    (hb_eq : b₁ - b₀ = maxDepthRoot g hₗ uₗ) (hT : 0 < T) :
    let h₀ := maxDepthRoot g hₗ uₗ
    let W := damWaveProfile g ![hₗ, uₗ] ![h₀, 0] ![0, 0]
    IsDamConnection g b₀ b₁ ![hₗ, uₗ] ![h₀, 0] ![0, 0] ∧
      IsDamRiemannSolution g b₀ b₁ ![hₗ, uₗ] W ∧
      IsWeakDamSolution g b₀ b₁ T ![hₗ, uₗ] W ∧
      (∀ Vbar, IsDamRiemannSolution g b₀ b₁ ![hₗ, uₗ] Vbar → Vbar = W) ∧
      IsEnergyAdmissibleOn g (bedStep b₀ b₁) T
        (IsWeakDamSolution g b₀ b₁ T ![hₗ, uₗ]) W := by
  intro h₀ W
  have hb_pos : 0 < b₁ - b₀ := by
    rw [hb_eq]
    exact hhₗ.trans (maxDepthRoot_gt_left hg hhₗ huₗ)
  have hb_lt : b₀ < b₁ := sub_pos.mp hb_pos
  have hmem : h₀ ∈ branchOneDomain g b₀ b₁ hₗ uₗ := by
    refine ⟨⟨(leftCriticalDepth_lt_maxDepthRoot hg hhₗ huₗ).le, le_rfl⟩, ?_⟩
    rw [jumpRootResid_maxDepthRoot hg hhₗ huₗ]
    linarith
  have hconn_raw := damConnection_of_branchOne hg hb_pos hhₗ huₗ hmem
  have hu₀_zero : oneShockVelocity g hₗ uₗ h₀ = 0 :=
    oneShockVelocity_maxDepthRoot hg hhₗ huₗ
  have hh₁_zero : branchOneDepth g hₗ uₗ h₀ = 0 :=
    branchOneDepth_maxDepthRoot hg hhₗ huₗ
  have hV₀_eq : ![h₀, oneShockVelocity g hₗ uₗ h₀] = ![h₀, 0] := by
    ext i; fin_cases i <;> simp [hu₀_zero]
  have hV₁_eq : ![branchOneDepth g hₗ uₗ h₀,
      jumpRightVelocity h₀ (oneShockVelocity g hₗ uₗ h₀) (branchOneDepth g hₗ uₗ h₀)] =
      ![0, 0] := by
    ext i; fin_cases i <;> simp [hh₁_zero]
  have hconn : IsDamConnection g b₀ b₁ ![hₗ, uₗ] ![h₀, 0] ![0, 0] := by
    simpa only [hV₀_eq, hV₁_eq] using hconn_raw
  have hS1_main : IsOneShock g ![hₗ, uₗ] ![h₀, 0] := by
    refine ⟨hhₗ, maxDepthRoot_gt_left hg hhₗ huₗ, ?_⟩
    simp [hu₀_zero]
  have hconn_uniq : ∀ V₀' V₁' : Fin 2 → ℝ, IsDamConnection g b₀ b₁ ![hₗ, uₗ] V₀' V₁' →
      V₀' = ![h₀, 0] ∧ V₁' = ![0, 0] := by
    intro V₀' V₁' hconn'
    have hgen := dam_connection_general_left_wave hg hhₗ huₗ.le hb_lt hconn'
    have hV₁_nonneg : 0 ≤ V₁' 0 := by
      rcases hconn'.2.2.2 with rfl | ⟨h1, _, _⟩
      · simp
      · exact h1.le
    have hadm : V₁' 0 + b₁ ≤ V₀' 0 + b₀ := by
      simpa [isJumpEntropyAdmissible_iff] using hconn'.2.2.1
    have hS1' : IsOneShock g ![hₗ, uₗ] V₀' := by
      rcases hgen.1 with ⟨rfl, _⟩ | ⟨hS, _⟩ | ⟨hR1, _, _⟩
      · have hlt_root : hₗ < h₀ := maxDepthRoot_gt_left hg hhₗ huₗ
        exfalso
        simp only [Matrix.cons_val_zero] at hadm
        linarith
      · exact hS
      · have hlt_root : hₗ < h₀ := maxDepthRoot_gt_left hg hhₗ huₗ
        have hlt_l : V₀' 0 < hₗ := hR1.2.1
        exfalso
        linarith
    have hhl_0 : hₗ ≤ V₀' 0 := hS1'.2.1.le
    have hu₀_nonneg : 0 ≤ oneShockVelocity g hₗ uₗ (V₀' 0) := by
      simpa [hS1'.2.2] using hgen.2.1
    have hle_root : V₀' 0 ≤ h₀ :=
      ((maxDepthPoly_le_zero_iff hg hhₗ huₗ).2.2 (V₀' 0) hhl_0).mp
        ((zero_le_oneShockVelocity_iff hg hhₗ huₗ hhl_0).mp hu₀_nonneg)
    have hV₀_eq' : V₀' 0 = h₀ := by linarith
    have hV₁_zero' : V₁' 0 = 0 := by linarith
    have hV₀_vec : V₀' = ![h₀, 0] := by
      ext i; fin_cases i
      · exact hV₀_eq'
      · have heq := hS1'.2.2
        simp [heq, hV₀_eq', hu₀_zero]
    have hV₁_vec : V₁' = ![0, 0] := by
      rcases hconn'.2.2.2 with rfl | ⟨h1, _, _⟩
      · rfl
      · linarith
    exact ⟨hV₀_vec, hV₁_vec⟩
  have huniq : ∀ Vbar, IsDamRiemannSolution g b₀ b₁ ![hₗ, uₗ] Vbar → Vbar = W := by
    rintro Vbar ⟨V₀', V₁', hconn', hbar⟩
    obtain ⟨rfl, rfl⟩ := hconn_uniq V₀' V₁' hconn'
    rcases hbar with ⟨_, h⟩ | ⟨hR1', _⟩
    · exact h
    · exact absurd hS1_main.2.1 (not_lt_of_gt hR1'.2.1)
  have hsolW : IsDamRiemannSolution g b₀ b₁ ![hₗ, uₗ] W :=
    ⟨_, _, hconn, Or.inl ⟨Or.inr hS1_main, rfl⟩⟩
  have hweakW : IsWeakDamSolution g b₀ b₁ T ![hₗ, uₗ] W :=
    isWeakDamSolution_of_isDamRiemannSolution hg hb_lt hhₗ huₗ.le hT hsolW
  refine ⟨hconn, hsolW, hweakW, huniq, ?_⟩
  intro L hL hconst
  rintro ⟨Vbar, hweak_bar, τ, ⟨hτ_ge, hτ_lt⟩, hagree, dV, dVbar, hdV, hdVbar, hlt⟩
  rcases eq_or_lt_of_le hτ_ge with rfl | hτ_pos
  · obtain ⟨V₀', V₁', hconn', hcases⟩ := damConnection_and_rate_of_weakDamSolution_zero
      (b_lo := b₀) (b_hi := b₁) hg hb_lt hhₗ huₗ.le hL hweak_bar hdVbar
    obtain ⟨rfl, rfl⟩ := hconn_uniq V₀' V₁' hconn'
    have hd_bar : dVbar = leftShockEnergyProd g b₀ hₗ uₗ h₀ := by
      rcases hcases with ⟨heq0, _⟩ | ⟨_, _, hd⟩ | ⟨hR1', _⟩
      · exfalso; linarith [hS1_main.2.1, congrArg (fun V ↦ V 0) heq0]
      · simpa [swLitEnergyFlux_zero_depth] using hd
      · exfalso; linarith [hS1_main.2.1, hR1'.2.1]
    have hc_le : oneShockSpeed g hₗ uₗ h₀ ≤ 0 :=
      ((shock_admissible_interval_iff hg hhₗ huₗ (maxDepthRoot_gt_left hg hhₗ huₗ).le).mpr
        ⟨(leftCriticalDepth_lt_maxDepthRoot hg hhₗ huₗ).le, le_rfl⟩).1
    have hd_W := hasDerivWithinAt_intervalTotalEnergy_damWaveProfile_lit (g := g) (b₀ := b₀)
      (b₁ := b₁) (hₗ := hₗ) (uₗ := uₗ) (V₀ := ![h₀, 0]) (V₁ := ![0, 0]) hg le_rfl
      (by simp) (by simpa using hc_le) (by simp [hu₀_zero]) hL
    have heq1 : dV = leftShockEnergyProd g b₀ hₗ uₗ h₀ := by
      have hu := (uniqueDiffWithinAt_Ici 0).eq_deriv _ hdV hd_W
      simpa [swEnergyFlux_pair] using hu
    linarith
  · have heq := hasDerivWithinAt_weakDamSolution_eq_damWave_gt
      (b_lo := b₀) (b_hi := b₁) hg hb_lt hhₗ huₗ.le hT ⟨hτ_pos, hτ_lt⟩ hL
      hsolW hconst hweak_bar hagree hdV hdVbar
    linarith

private lemma damWave_phys_energy_admissible_cadlag_zero {g b₀ b₁ hₗ uₗ T : ℝ}
    {V₀ V₁ : Fin 2 → ℝ} (hg : 0 < g) (hb : b₀ < b₁) (hhₗ : 0 < hₗ)
    (hsup : Real.sqrt (g * hₗ) ≤ uₗ)
    (hconn : IsDamConnection g b₀ b₁ ![hₗ, uₗ] V₀ V₁)
    (hmin_rate : ∀ V₀' V₁' : Fin 2 → ℝ, IsDamConnection g b₀ b₁ ![hₗ, uₗ] V₀' V₁' →
      leftShockEnergyProd g (g * b₀) hₗ uₗ (V₀ 0) + swEnergyFlux g b₁ V₁ ≤
        leftShockEnergyProd g (g * b₀) hₗ uₗ (V₀' 0) + swEnergyFlux g b₁ V₁') :
    ∀ L > 0, ¬ ∃ Vbar : ℝ → ℝ → Fin 2 → ℝ,
      IsWeakDamSolutionCadlag g b₀ b₁ T ![hₗ, uₗ] Vbar ∧
      ∃ dV dVbar : ℝ,
        HasDerivWithinAt
          (fun t ↦ intervalTotalEnergy g (fun x ↦ g * bedStep b₀ b₁ x)
            (damWaveProfile g ![hₗ, uₗ] V₀ V₁) L t)
          dV (Ici 0) 0 ∧
        HasDerivWithinAt
          (fun t ↦ intervalTotalEnergy g (fun x ↦ g * bedStep b₀ b₁ x) Vbar L t)
          dVbar (Ici 0) 0 ∧
        dVbar < dV := by
  have huₗ_nn : 0 ≤ uₗ := (Real.sqrt_nonneg _).trans hsup
  have hbed : (fun x ↦ g * bedStep b₀ b₁ x) = bedStep (g * b₀) (g * b₁) :=
    g_mul_bedStep_eq g b₀ b₁
  have hS1 := dam_connection_supercritical_left_S1 hg hhₗ (by simpa using hsup) hb hconn
  intro L hL
  rintro ⟨Vbar, hweak_bar, dV, dVbar, hdV, hdVbar, hlt⟩
  rw [hbed] at hdVbar
  obtain ⟨V₀', V₁', hconn', hcases⟩ := damConnection_and_rate_of_weakDamSolutionCadlag_zero
    (b_lo := g * b₀) (b_hi := g * b₁) hg hb hhₗ huₗ_nn hL hweak_bar hdVbar
  have hS1' := dam_connection_supercritical_left_S1 hg hhₗ (by simpa using hsup) hb hconn'
  have hd_bar : dVbar = leftShockEnergyProd g (g * b₀) hₗ uₗ (V₀' 0) + swEnergyFlux g b₁ V₁' := by
    rcases hcases with ⟨heq0, _⟩ | ⟨_, _, hd⟩ | ⟨hR1', _⟩
    · exfalso; linarith [hS1'.1.2.1, congrArg (fun V ↦ V 0) heq0]
    · simpa [swLitEnergyFlux_phys] using hd
    · exfalso; linarith [hS1'.1.2.1, hR1'.2.1]
  have hvac : 0 ≤ V₁ 0 ∧ 0 ≤ V₁ 1 - Real.sqrt (g * V₁ 0) := by
    rcases hconn.2.2.2 with rfl | ⟨h1, _, hlam⟩
    · simp
    · exact ⟨h1.le, by simpa [PDE.ShallowWater.swEigenvalues_zero,
        PDE.ShallowWater.waveSpeed_def] using hlam⟩
  have hd_W := hasDerivWithinAt_intervalTotalEnergy_damWaveProfile_phys hg hvac.1 hvac.2
    hS1.2.1 hS1.1.2.2 hL (b₀ := b₀) (b₁ := b₁)
  have heq1 : dV = leftShockEnergyProd g (g * b₀) hₗ uₗ (V₀ 0) + swEnergyFlux g b₁ V₁ :=
    (uniqueDiffWithinAt_Ici 0).eq_deriv _ hdV hd_W
  linarith [hmin_rate V₀' V₁' hconn']

/-- Unrestricted $\tau = 0$ physical Dafermos energy admissibility over the càdlàg-bed-trace
weak PDE solution class `IsWeakDamSolutionCadlag` for Theorem 5.1 under supercritical inflow
$\sqrt{g h_l} \le u_l$ and $b_1 - b_0 \le \underline{h}$. -/
theorem dam_break_optimal_phys_energy_admissible_cadlag_zero {g b₀ b₁ hₗ uₗ T : ℝ}
    (hg : 0 < g) (hb : b₀ < b₁) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ)
    (hsup : Real.sqrt (g * hₗ) ≤ uₗ) (hb_le : b₁ - b₀ ≤ maxDepthRoot g hₗ uₗ)
    (hT : 0 < T) :
    ∃ hₘ ∈ branchOneDomain g b₀ b₁ hₗ uₗ,
      IsMinOn (fun h₀ ↦ damEnergyProd g 0 (b₁ - b₀) hₗ uₗ h₀ (branchOneDepth g hₗ uₗ h₀))
        (branchOneDomain g b₀ b₁ hₗ uₗ) hₘ ∧
      ∃ hₙ : ℝ,
        ((branchTwoDomain g b₀ b₁ hₗ uₗ).Nonempty →
          hₙ ∈ branchTwoDomain g b₀ b₁ hₗ uₗ ∧
            IsMinOn (fun h₀ ↦ damEnergyProd g 0 (b₁ - b₀) hₗ uₗ h₀ (h₀ - (b₁ - b₀)))
              (branchTwoDomain g b₀ b₁ hₗ uₗ) hₙ) ∧
        let M₁ := damEnergyProd g 0 (b₁ - b₀) hₗ uₗ hₘ (branchOneDepth g hₗ uₗ hₘ)
        let M₂ := damEnergyProd g 0 (b₁ - b₀) hₗ uₗ hₙ (hₙ - (b₁ - b₀))
        ((branchTwoDomain g b₀ b₁ hₗ uₗ).Nonempty ∧ M₂ < M₁ →
          let h₁ := hₙ - (b₁ - b₀)
          let u₀ := oneShockVelocity g hₗ uₗ hₙ
          let V₀ := ![hₙ, u₀]
          let V₁ := ![h₁, jumpRightVelocity hₙ u₀ h₁]
          let W := damWaveProfile g ![hₗ, uₗ] V₀ V₁
          IsDamConnection g b₀ b₁ ![hₗ, uₗ] V₀ V₁ ∧
            IsDamRiemannSolution g b₀ b₁ ![hₗ, uₗ] W ∧
            IsWeakDamSolutionCadlag g b₀ b₁ T ![hₗ, uₗ] W ∧
            ∀ L > 0, ¬ ∃ Vbar : ℝ → ℝ → Fin 2 → ℝ,
              IsWeakDamSolutionCadlag g b₀ b₁ T ![hₗ, uₗ] Vbar ∧
              ∃ dV dVbar : ℝ,
                HasDerivWithinAt
                  (fun t ↦ intervalTotalEnergy g (fun x ↦ g * bedStep b₀ b₁ x) W L t)
                  dV (Ici 0) 0 ∧
                HasDerivWithinAt
                  (fun t ↦ intervalTotalEnergy g (fun x ↦ g * bedStep b₀ b₁ x) Vbar L t)
                  dVbar (Ici 0) 0 ∧
                dVbar < dV) ∧
        (¬ ((branchTwoDomain g b₀ b₁ hₗ uₗ).Nonempty ∧ M₂ < M₁) →
          let h₁ := branchOneDepth g hₗ uₗ hₘ
          let u₀ := oneShockVelocity g hₗ uₗ hₘ
          let V₀ := ![hₘ, u₀]
          let V₁ := ![h₁, jumpRightVelocity hₘ u₀ h₁]
          let W := damWaveProfile g ![hₗ, uₗ] V₀ V₁
          IsDamConnection g b₀ b₁ ![hₗ, uₗ] V₀ V₁ ∧
            IsDamRiemannSolution g b₀ b₁ ![hₗ, uₗ] W ∧
            IsWeakDamSolutionCadlag g b₀ b₁ T ![hₗ, uₗ] W ∧
            ∀ L > 0, ¬ ∃ Vbar : ℝ → ℝ → Fin 2 → ℝ,
              IsWeakDamSolutionCadlag g b₀ b₁ T ![hₗ, uₗ] Vbar ∧
              ∃ dV dVbar : ℝ,
                HasDerivWithinAt
                  (fun t ↦ intervalTotalEnergy g (fun x ↦ g * bedStep b₀ b₁ x) W L t)
                  dV (Ici 0) 0 ∧
                HasDerivWithinAt
                  (fun t ↦ intervalTotalEnergy g (fun x ↦ g * bedStep b₀ b₁ x) Vbar L t)
                  dVbar (Ici 0) 0 ∧
                dVbar < dV) := by
  obtain ⟨hₘ, hm_mem, hm_min, hₙ, hn_spec, h_br2, h_br1⟩ :=
    damRate_of_optimal hg hb hhₗ huₗ hsup hb_le
  refine ⟨hₘ, hm_mem, hm_min, hₙ, hn_spec, ?_, ?_⟩
  · intro hcond
    obtain ⟨hconn, hmin_rate⟩ := h_br2 hcond
    have hS1 := dam_connection_supercritical_left_S1 hg hhₗ (by simpa using hsup) hb hconn
    have hsol : IsDamRiemannSolution g b₀ b₁ ![hₗ, uₗ] _ :=
      ⟨_, _, hconn, Or.inl ⟨Or.inr hS1.1, rfl⟩⟩
    exact ⟨hconn, hsol, isWeakDamSolutionCadlag_of_isWeakDamSolution
      (isWeakDamSolution_of_isDamRiemannSolution hg hb hhₗ huₗ.le hT hsol),
      damWave_phys_energy_admissible_cadlag_zero hg hb hhₗ hsup hconn hmin_rate⟩
  · intro hcond
    obtain ⟨hconn, hmin_rate⟩ := h_br1 hcond
    have hS1 := dam_connection_supercritical_left_S1 hg hhₗ (by simpa using hsup) hb hconn
    have hsol : IsDamRiemannSolution g b₀ b₁ ![hₗ, uₗ] _ :=
      ⟨_, _, hconn, Or.inl ⟨Or.inr hS1.1, rfl⟩⟩
    exact ⟨hconn, hsol, isWeakDamSolutionCadlag_of_isWeakDamSolution
      (isWeakDamSolution_of_isDamRiemannSolution hg hb hhₗ huₗ.le hT hsol),
      damWave_phys_energy_admissible_cadlag_zero hg hb hhₗ hsup hconn hmin_rate⟩

/-- Unrestricted static-boundary Dafermos energy admissibility at $[b] = \underline{h}$ over the
full càdlàg branching class `IsWeakDamSolutionCadlag` for **all** $\tau \in [0, T)$ (and
unconditionally for all $g, h_l, u_l > 0$). -/
theorem dam_break_optimal_energy_admissible_of_eq_cadlag {g b₀ b₁ hₗ uₗ T : ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ)
    (hb_eq : b₁ - b₀ = maxDepthRoot g hₗ uₗ) (hT : 0 < T) :
    let h₀ := maxDepthRoot g hₗ uₗ
    let W := damWaveProfile g ![hₗ, uₗ] ![h₀, 0] ![0, 0]
    IsDamConnection g b₀ b₁ ![hₗ, uₗ] ![h₀, 0] ![0, 0] ∧
      IsDamRiemannSolution g b₀ b₁ ![hₗ, uₗ] W ∧
      IsWeakDamSolutionCadlag g b₀ b₁ T ![hₗ, uₗ] W ∧
      (∀ Vbar, IsDamRiemannSolution g b₀ b₁ ![hₗ, uₗ] Vbar → Vbar = W) ∧
      IsEnergyAdmissibleOn g (bedStep b₀ b₁) T
        (IsWeakDamSolutionCadlag g b₀ b₁ T ![hₗ, uₗ]) W := by
  intro h₀ W
  have hb_pos : 0 < b₁ - b₀ := by
    rw [hb_eq]
    exact hhₗ.trans (maxDepthRoot_gt_left hg hhₗ huₗ)
  have hb_lt : b₀ < b₁ := sub_pos.mp hb_pos
  have hmem : h₀ ∈ branchOneDomain g b₀ b₁ hₗ uₗ := by
    refine ⟨⟨(leftCriticalDepth_lt_maxDepthRoot hg hhₗ huₗ).le, le_rfl⟩, ?_⟩
    rw [jumpRootResid_maxDepthRoot hg hhₗ huₗ]
    linarith
  have hconn_raw := damConnection_of_branchOne hg hb_pos hhₗ huₗ hmem
  have hu₀_zero : oneShockVelocity g hₗ uₗ h₀ = 0 :=
    oneShockVelocity_maxDepthRoot hg hhₗ huₗ
  have hh₁_zero : branchOneDepth g hₗ uₗ h₀ = 0 :=
    branchOneDepth_maxDepthRoot hg hhₗ huₗ
  have hV₀_eq : ![h₀, oneShockVelocity g hₗ uₗ h₀] = ![h₀, 0] := by
    ext i; fin_cases i <;> simp [hu₀_zero]
  have hV₁_eq : ![branchOneDepth g hₗ uₗ h₀,
      jumpRightVelocity h₀ (oneShockVelocity g hₗ uₗ h₀) (branchOneDepth g hₗ uₗ h₀)] =
      ![0, 0] := by
    ext i; fin_cases i <;> simp [hh₁_zero]
  have hconn : IsDamConnection g b₀ b₁ ![hₗ, uₗ] ![h₀, 0] ![0, 0] := by
    simpa only [hV₀_eq, hV₁_eq] using hconn_raw
  have hS1_main : IsOneShock g ![hₗ, uₗ] ![h₀, 0] := by
    refine ⟨hhₗ, maxDepthRoot_gt_left hg hhₗ huₗ, ?_⟩
    simp [hu₀_zero]
  have hc_lt : oneShockSpeed g hₗ uₗ h₀ < 0 :=
    oneShockSpeed_lt_zero_of_leftCriticalDepth_lt hg hhₗ huₗ.le
      (leftCriticalDepth_lt_maxDepthRoot hg hhₗ huₗ)
  have hconn_uniq : ∀ V₀' V₁' : Fin 2 → ℝ, IsDamConnection g b₀ b₁ ![hₗ, uₗ] V₀' V₁' →
      V₀' = ![h₀, 0] ∧ V₁' = ![0, 0] := by
    intro V₀' V₁' hconn'
    have hgen := dam_connection_general_left_wave hg hhₗ huₗ.le hb_lt hconn'
    have hV₁_nonneg : 0 ≤ V₁' 0 := by
      rcases hconn'.2.2.2 with rfl | ⟨h1, _, _⟩
      · simp
      · exact h1.le
    have hadm : V₁' 0 + b₁ ≤ V₀' 0 + b₀ := by
      simpa [isJumpEntropyAdmissible_iff] using hconn'.2.2.1
    have hS1' : IsOneShock g ![hₗ, uₗ] V₀' := by
      rcases hgen.1 with ⟨rfl, _⟩ | ⟨hS, _⟩ | ⟨hR1, _, _⟩
      · have hlt_root : hₗ < h₀ := maxDepthRoot_gt_left hg hhₗ huₗ
        exfalso
        simp only [Matrix.cons_val_zero] at hadm
        linarith
      · exact hS
      · have hlt_root : hₗ < h₀ := maxDepthRoot_gt_left hg hhₗ huₗ
        have hlt_l : V₀' 0 < hₗ := hR1.2.1
        exfalso
        linarith
    have hhl_0 : hₗ ≤ V₀' 0 := hS1'.2.1.le
    have hu₀_nonneg : 0 ≤ oneShockVelocity g hₗ uₗ (V₀' 0) := by
      simpa [hS1'.2.2] using hgen.2.1
    have hle_root : V₀' 0 ≤ h₀ :=
      ((maxDepthPoly_le_zero_iff hg hhₗ huₗ).2.2 (V₀' 0) hhl_0).mp
        ((zero_le_oneShockVelocity_iff hg hhₗ huₗ hhl_0).mp hu₀_nonneg)
    have hV₀_eq' : V₀' 0 = h₀ := by linarith
    have hV₁_zero' : V₁' 0 = 0 := by linarith
    have hV₀_vec : V₀' = ![h₀, 0] := by
      ext i; fin_cases i
      · exact hV₀_eq'
      · have heq := hS1'.2.2
        simp [heq, hV₀_eq', hu₀_zero]
    have hV₁_vec : V₁' = ![0, 0] := by
      rcases hconn'.2.2.2 with rfl | ⟨h1, _, _⟩
      · rfl
      · linarith
    exact ⟨hV₀_vec, hV₁_vec⟩
  have huniq : ∀ Vbar, IsDamRiemannSolution g b₀ b₁ ![hₗ, uₗ] Vbar → Vbar = W := by
    rintro Vbar ⟨V₀', V₁', hconn', hbar⟩
    obtain ⟨rfl, rfl⟩ := hconn_uniq V₀' V₁' hconn'
    rcases hbar with ⟨_, h⟩ | ⟨hR1', _⟩
    · exact h
    · exact absurd hS1_main.2.1 (not_lt_of_gt hR1'.2.1)
  have hsolW : IsDamRiemannSolution g b₀ b₁ ![hₗ, uₗ] W :=
    ⟨_, _, hconn, Or.inl ⟨Or.inr hS1_main, rfl⟩⟩
  have hweakW : IsWeakDamSolutionCadlag g b₀ b₁ T ![hₗ, uₗ] W :=
    isWeakDamSolutionCadlag_of_isWeakDamSolution
      (isWeakDamSolution_of_isDamRiemannSolution hg hb_lt hhₗ huₗ.le hT hsolW)
  refine ⟨hconn, hsolW, hweakW, huniq, ?_⟩
  intro L hL hconst
  rintro ⟨Vbar, hweak_bar, τ, ⟨hτ_ge, hτ_lt⟩, hagree, dV, dVbar, hdV, hdVbar, hlt⟩
  rcases eq_or_lt_of_le hτ_ge with rfl | hτ_pos
  · obtain ⟨V₀', V₁', hconn', hcases⟩ := damConnection_and_rate_of_weakDamSolutionCadlag_zero
      (b_lo := b₀) (b_hi := b₁) hg hb_lt hhₗ huₗ.le hL hweak_bar hdVbar
    obtain ⟨rfl, rfl⟩ := hconn_uniq V₀' V₁' hconn'
    have hd_bar : dVbar = leftShockEnergyProd g b₀ hₗ uₗ h₀ := by
      rcases hcases with ⟨heq0, _⟩ | ⟨_, _, hd⟩ | ⟨hR1', _⟩
      · exfalso; linarith [hS1_main.2.1, congrArg (fun V ↦ V 0) heq0]
      · simpa [swLitEnergyFlux_zero_depth] using hd
      · exfalso; linarith [hS1_main.2.1, hR1'.2.1]
    have hd_W := hasDerivWithinAt_intervalTotalEnergy_damWaveProfile_lit (g := g) (b₀ := b₀)
      (b₁ := b₁) (hₗ := hₗ) (uₗ := uₗ) (V₀ := ![h₀, 0]) (V₁ := ![0, 0]) hg le_rfl
      (by simp) (by simpa using hc_lt.le) (by simp [hu₀_zero]) hL
    have heq1 : dV = leftShockEnergyProd g b₀ hₗ uₗ h₀ := by
      have hu := (uniqueDiffWithinAt_Ici 0).eq_deriv _ hdV hd_W
      simpa [swEnergyFlux_pair] using hu
    linarith
  · have heq := hasDerivWithinAt_weakDamSolutionCadlag_eq_damWave_gt_of_eq
      (b_lo := b₀) (b_hi := b₁) hg hb_lt hhₗ huₗ.le hT ⟨hτ_pos, hτ_lt⟩ hL
      hS1_main hc_lt (by simp) hb_eq hconst hweak_bar hagree hdV hdVbar
    linarith

end DamBreakAdmissibilityTheorems

/-! ### 2. Counterexamples for subcritical inflow and literal `swEnergy` -/

section Counterexamples

/-- Subcritical counterexample to unrestricted Theorem 5.1: for
`(g, b₀, b₁, hₗ, uₗ) = (1, 1, 2, 25, 1/8)` (with subcritical inflow
$u_l = 1/8 < 5 = \sqrt{g h_l}$ and $[b] = 1 < \underline{h}$), the $1$-rarefaction dam-break
solution `damLeftRarefactionProfile` connecting via $V_0 = (81/4, 9/8)$ and $V_1 = (25/4, 729/200)$
is an admissible `IsDamRiemannSolution` with strictly negative forward energy derivative at $t = 0$,
so **no** constant-or-$S_1$ dam-break wave profile `damWaveProfile` is `IsEnergyAdmissibleOn`
for any $T > 0$. -/
theorem counterexample_theorem5_1_subcritical_R1 :
    let g : ℝ := 1
    let b₀ : ℝ := 1
    let b₁ : ℝ := 2
    let hₗ : ℝ := 25
    let uₗ : ℝ := 1 / 8
    let Vₗ : Fin 2 → ℝ := ![hₗ, uₗ]
    let V₀ : Fin 2 → ℝ := ![81 / 4, 9 / 8]
    let V₁ : Fin 2 → ℝ := ![25 / 4, 729 / 200]
    let W_R1 := damLeftRarefactionProfile g Vₗ V₀ V₁
    0 < g ∧ 0 < b₀ ∧ b₀ < b₁ ∧ 0 < hₗ ∧ 0 < uₗ ∧
      uₗ < Real.sqrt (g * hₗ) ∧ b₁ - b₀ ≤ maxDepthRoot g hₗ uₗ ∧
      IsDamConnection g b₀ b₁ Vₗ V₀ V₁ ∧
      IsDamRiemannSolution g b₀ b₁ Vₗ W_R1 ∧
      ∀ T > 0,
        IsWeakDamSolution g b₀ b₁ T Vₗ W_R1 ∧
        ∀ V₀' V₁' : Fin 2 → ℝ,
          IsDamConnection g b₀ b₁ Vₗ V₀' V₁' →
          (V₀' = Vₗ ∨ IsOneShock g Vₗ V₀') →
          ¬ IsEnergyAdmissibleOn g (fun x ↦ g * bedStep b₀ b₁ x) T
              (IsDamRiemannSolution g b₀ b₁ Vₗ) (damWaveProfile g Vₗ V₀' V₁') ∧
          ¬ IsEnergyAdmissibleOn g (fun x ↦ g * bedStep b₀ b₁ x) T
              (IsWeakDamSolution g b₀ b₁ T Vₗ) (damWaveProfile g Vₗ V₀' V₁') := by
  intro g b₀ b₁ hₗ uₗ Vₗ V₀ V₁ W_R1
  have hsq_l : Real.sqrt (g * hₗ) = 5 := by
    rw [show g * hₗ = (5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq_0 : Real.sqrt (g * V₀ 0) = 9 / 2 := by
    simp only [V₀, Matrix.cons_val_zero]
    rw [show g * (81 / 4 : ℝ) = (9 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq_1 : Real.sqrt (g * V₁ 0) = 5 / 2 := by
    simp only [V₁, Matrix.cons_val_zero]
    rw [show g * (25 / 4 : ℝ) = (5 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hR1 : IsOneRarefaction g Vₗ V₀ := by
    refine ⟨by norm_num [V₀], by norm_num [V₀, Vₗ, hₗ], ?_⟩
    rw [oneRarefactionVelocity_def]
    simp only [Vₗ, V₀, Matrix.cons_val_zero, Matrix.cons_val_one] at hsq_l hsq_0 ⊢
    rw [hsq_l, hsq_0]
    norm_num [hₗ, uₗ]
  have hlam₀ : PDE.ShallowWater.swEigenvalues g V₀ 0 ≤ 0 := by
    rw [PDE.ShallowWater.swEigenvalues_zero, PDE.ShallowWater.waveSpeed_def, hsq_0]
    norm_num [V₀]
  have hlam₀' : V₀ 1 - Real.sqrt (g * V₀ 0) ≤ 0 := by
    rw [hsq_0]; norm_num [V₀]
  have hvac₁ : IsPosOneRarefactionVacuum g V₁ := by
    refine ⟨by norm_num [V₁], by norm_num [V₁], ?_⟩
    rw [PDE.ShallowWater.swEigenvalues_zero, PDE.ShallowWater.waveSpeed_def, hsq_1]
    norm_num [V₁]
  have hlam₁' : 0 ≤ V₁ 1 - Real.sqrt (g * V₁ 0) := by
    rw [hsq_1]; norm_num [V₁]
  have hconn_R1 : IsDamConnection g b₀ b₁ Vₗ V₀ V₁ := by
    refine ⟨?_, ⟨(V₀ 0 ^ 2 + 2 / g * V₀ 0 * V₀ 1 ^ 2 - V₁ 0 ^ 2 -
        2 * V₀ 0 ^ 2 * V₀ 1 ^ 2 / (g * V₁ 0)) / (2 * (b₁ - b₀)), ?_⟩, ?_, Or.inr hvac₁⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hR1, hlam₀⟩)))
    · refine ⟨?_, ?_, ?_⟩
      · norm_num [g, b₀, b₁, V₀, V₁]
      · norm_num [V₀, V₁]
      · norm_num [g, b₀, b₁, V₀, V₁]
    · simp only [isJumpEntropyAdmissible_iff]
      norm_num [b₀, b₁, V₀, V₁]
  have hsol_R1 : IsDamRiemannSolution g b₀ b₁ Vₗ W_R1 :=
    ⟨V₀, V₁, hconn_R1, Or.inr ⟨hR1, rfl⟩⟩
  have hb_le : b₁ - b₀ ≤ maxDepthRoot g hₗ uₗ :=
    (by norm_num [b₀, b₁, hₗ] : b₁ - b₀ ≤ hₗ).trans
      (maxDepthRoot_gt_left (by norm_num) (by norm_num) (by norm_num)).le
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, hb_le,
    hconn_R1, hsol_R1, ?_⟩
  · rw [hsq_l]; norm_num [uₗ]
  intro T hT
  have hweak_R1 : IsWeakDamSolution g b₀ b₁ T Vₗ W_R1 :=
    isWeakDamSolution_of_isDamRiemannSolution (by norm_num) (by norm_num)
      (by norm_num [Vₗ, hₗ]) (by norm_num [Vₗ, uₗ]) hT hsol_R1
  refine ⟨hweak_R1, fun V₀' V₁' hconn' hleft' ↦ ?_⟩
  have hgen' := dam_connection_general_left_wave (by norm_num : 0 < g) (by norm_num [Vₗ, hₗ])
    (by norm_num [Vₗ, uₗ]) (by norm_num [b₀, b₁]) hconn'
  have hc_nonpos' : oneShockSpeed g hₗ uₗ (V₀' 0) ≤ 0 := by
    rcases hleft' with rfl | hS1'
    · rw [oneShockSpeed_def]
      simp only [Vₗ, Matrix.cons_val_zero]
      have h1 : Real.sqrt (g * (hₗ + hₗ) * hₗ / (2 * hₗ)) = 5 := by
        rw [show g * (hₗ + hₗ) * hₗ / (2 * hₗ) = (5 : ℝ) ^ 2 by norm_num [g, hₗ],
          Real.sqrt_sq (by norm_num)]
      rw [h1]
      norm_num [uₗ]
    · rcases hgen'.1 with ⟨rfl, _⟩ | ⟨_, hc⟩ | ⟨hR1', _, _⟩
      · exfalso; linarith [hS1'.2.1]
      · exact hc
      · exfalso; linarith [hS1'.2.1, hR1'.2.1]
  have hu₀_eq' : V₀' 1 = oneShockVelocity g hₗ uₗ (V₀' 0) := by
    rcases hleft' with rfl | hS1'
    · rw [oneShockVelocity_def]
      simp [Vₗ]
    · exact hS1'.2.2
  have hh₁_nonneg' : 0 ≤ V₁' 0 := by
    rcases hconn'.2.2.2 with rfl | ⟨h1, _, _⟩ <;> [simp; exact h1.le]
  have hlam₁_nonneg' : 0 ≤ V₁' 1 - Real.sqrt (g * V₁' 0) := by
    rcases hconn'.2.2.2 with rfl | ⟨_, _, hlam⟩
    · simp
    · simpa [PDE.ShallowWater.swEigenvalues_zero, PDE.ShallowWater.waveSpeed_def] using hlam
  have hH_nonneg : 0 ≤ leftShockEnergyProd g (g * b₀) hₗ uₗ (V₀' 0) := by
    rcases hleft' with rfl | hS1'
    · simp [leftShockEnergyProd_def, Vₗ, oneShockVelocity_def]
    · have hhl₀' : hₗ ≤ V₀' 0 := hS1'.2.1.le
      have hle_crit : leftCriticalDepth g hₗ uₗ ≤ V₀' 0 :=
        (oneShockSpeed_le_zero_iff (by norm_num) (by norm_num) (by norm_num) hhl₀').mp hc_nonpos'
      rcases eq_or_lt_of_le hle_crit with h_eq | h_lt
      · rw [← h_eq]
        exact (leftShockEnergyProd_leftCriticalDepth (by norm_num) (by norm_num [g, b₀])
          (by norm_num) (by norm_num)).1
      · exact (leftShockEnergyProd_pos (by norm_num) (by norm_num [g, b₀])
          (by norm_num) (by norm_num) h_lt).le
  have hQ₁_nonneg : 0 ≤ swEnergyFlux g b₁ V₁' := by
    rw [swEnergyFlux_def]
    have hu₁_nonneg' : 0 ≤ V₁' 1 := by
      rcases hconn'.2.2.2 with rfl | ⟨_, hu1, _⟩ <;> [simp; exact hu1.le]
    have hb₁_nonneg : 0 ≤ b₁ := by norm_num [b₁]
    positivity
  let L : ℝ := max (-(oneShockSpeed g hₗ uₗ (V₀' 0)) * T)
    ((V₁' 1 + 2 * Real.sqrt (g * V₁' 0)) * T) + 1
  have hL_pos : 0 < L := by
    have hm : 0 ≤ -(oneShockSpeed g hₗ uₗ (V₀' 0)) * T :=
      mul_nonneg (neg_nonneg.mpr hc_nonpos') hT.le
    linarith [le_max_left (-(oneShockSpeed g hₗ uₗ (V₀' 0)) * T)
      ((V₁' 1 + 2 * Real.sqrt (g * V₁' 0)) * T)]
  have hL_bound : max (-(oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀' 0)) * T)
      ((V₁' 1 + 2 * Real.sqrt (g * V₁' 0)) * T) < L := by
    dsimp [L, Vₗ]
    linarith
  have hconst := damWaveProfile_const_outside (g := g) (T := T) (L := L)
    (Vₗ := Vₗ) (V₀ := V₀') (V₁ := V₁') hL_pos hL_bound
  have hrate_neg : swEnergyFlux g b₀ Vₗ - swEnergyFlux g b₀ V₀ + swEnergyFlux g b₁ V₁ < 0 := by
    simp only [swEnergyFlux_def, Vₗ, V₀, V₁, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num [g, b₀, b₁, hₗ, uₗ]
  have hd_W := hasDerivWithinAt_intervalTotalEnergy_damWaveProfile_phys (b₀ := b₀) (b₁ := b₁)
    (hₗ := hₗ) (uₗ := uₗ) (V₀ := V₀') (V₁ := V₁') (by norm_num)
    hh₁_nonneg' hlam₁_nonneg' hc_nonpos' hu₀_eq' hL_pos
  have hd_R1 := hasDerivWithinAt_intervalTotalEnergy_damLeftRarefactionProfile_phys
    (g := g) (b₀ := b₀) (b₁ := b₁) (Vₗ := Vₗ) (V₀ := V₀) (V₁ := V₁) (by norm_num)
    hR1 hlam₀' (by norm_num [V₁]) hlam₁' hL_pos
  have hlt_rate : swEnergyFlux g b₀ Vₗ - swEnergyFlux g b₀ V₀ + swEnergyFlux g b₁ V₁ <
      leftShockEnergyProd g (g * b₀) hₗ uₗ (V₀' 0) + swEnergyFlux g b₁ V₁' := by linarith
  have hagree : ∀ t < (0 : ℝ), ∀ x,
      damWaveProfile g Vₗ V₀' V₁' x t = W_R1 x t := fun t ht _ ↦ by
    simp [W_R1, damWaveProfile_of_le_zero, damLeftRarefactionProfile_of_le_zero, ht.le]
  constructor
  · intro hadm_W
    exact hadm_W L hL_pos (fun t ht x hx ↦ (hconst t ht).2.2 x hx)
      ⟨W_R1, hsol_R1, 0, ⟨le_rfl, hT⟩, hagree, _, _, hd_W, hd_R1, hlt_rate⟩
  · intro hadm_W
    exact hadm_W L hL_pos (fun t ht x hx ↦ (hconst t ht).2.2 x hx)
      ⟨W_R1, hweak_R1, 0, ⟨le_rfl, hT⟩, hagree, _, _, hd_W, hd_R1, hlt_rate⟩

/-- Counterexample showing that for $g = 2 \neq 1$, the unique minimizer of the literal Eq. (18)
functional `damEnergyProd` over all admissible dam-break connections fails literal Dafermos energy
admissibility `IsEnergyAdmissibleOn 2 (bedStep b₀ b₁) T`: for
`(g, b₀, b₁, hₗ, uₗ) = (2, 5, 7, 1, 161/78)` (with supercritical inflow and
$\underline{h} = 36/13$), $V_0 = (36/13, 0)$, $V_1 = (0, 0)$ is the unique global minimizer of
`damEnergyProd`, yet the admissible `damWaveProfile` from $V_0' = (1225/456, u_0(1225/456))$ and
$V_1' = (9/32, u_1')$ has strictly smaller forward derivative of literal `intervalTotalEnergy` at
$t = 0$. -/
theorem counterexample_literal_swEnergy_admissibility :
    let g : ℝ := 2
    let b₀ : ℝ := 5
    let b₁ : ℝ := 7
    let hₗ : ℝ := 1
    let uₗ : ℝ := 161 / 78
    let Vₗ : Fin 2 → ℝ := ![hₗ, uₗ]
    let r : ℝ := 36 / 13
    0 < g ∧ 0 < b₀ ∧ b₀ < b₁ ∧ 0 < hₗ ∧ 0 < uₗ ∧
      Real.sqrt (g * hₗ) ≤ uₗ ∧ maxDepthRoot g hₗ uₗ = r ∧ b₁ - b₀ ≤ r ∧
      IsDamConnection g b₀ b₁ Vₗ ![r, 0] ![0, 0] ∧
      (∀ V₀' V₁' : Fin 2 → ℝ, IsDamConnection g b₀ b₁ Vₗ V₀' V₁' →
        V₀' ≠ ![r, 0] ∨ V₁' ≠ ![0, 0] →
        damEnergyProd g b₀ b₁ hₗ uₗ r 0 <
          leftShockEnergyProd g b₀ hₗ uₗ (V₀' 0) + swEnergyFlux g b₁ V₁') ∧
      ∀ T > 0,
        ¬ IsEnergyAdmissibleOn g (bedStep b₀ b₁) T
            (IsDamRiemannSolution g b₀ b₁ Vₗ) (damWaveProfile g Vₗ ![r, 0] ![0, 0]) ∧
        ¬ IsEnergyAdmissibleOn g (bedStep b₀ b₁) T
            (IsWeakDamSolution g b₀ b₁ T Vₗ) (damWaveProfile g Vₗ ![r, 0] ![0, 0]) := by
  intro g b₀ b₁ hₗ uₗ Vₗ r
  have hg : 0 < g := by norm_num [g]
  have hb₀ : 0 ≤ b₀ := by norm_num [b₀]
  have hb : b₀ < b₁ := by norm_num [b₀, b₁]
  have hhₗ : 0 < hₗ := by norm_num [hₗ]
  have huₗ : 0 < uₗ := by norm_num [uₗ]
  have hsup : Real.sqrt (g * hₗ) ≤ uₗ := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num [uₗ], by norm_num [g, hₗ, uₗ]⟩
  have hroot : maxDepthRoot g hₗ uₗ = r := by
    have huniq := existsUnique_maxDepthRoot hg hhₗ huₗ
    have hr_poly : maxDepthPoly g hₗ uₗ r = 0 := by
      rw [maxDepthPoly_def]
      norm_num [g, hₗ, uₗ, r]
    have hmax_poly := maxDepthPoly_maxDepthRoot hg hhₗ huₗ
    exact huniq.unique ⟨(maxDepthRoot_gt_left hg hhₗ huₗ).le, hmax_poly⟩
      ⟨by norm_num [hₗ, r], hr_poly⟩
  have hK_r : Real.sqrt (g / 2 * (1 / r + 1 / hₗ)) = 7 / 6 := by
    rw [show g / 2 * (1 / r + 1 / hₗ) = (7 / 6 : ℝ) ^ 2 by norm_num [g, r, hₗ],
      Real.sqrt_sq (by norm_num)]
  have hu₀_r : oneShockVelocity g hₗ uₗ r = 0 := by
    rw [oneShockVelocity_def, hK_r]
    norm_num [uₗ, r, hₗ]
  have hS_r : Real.sqrt (g * (r + hₗ) * r / (2 * hₗ)) = 42 / 13 := by
    rw [show g * (r + hₗ) * r / (2 * hₗ) = (42 / 13 : ℝ) ^ 2 by norm_num [g, r, hₗ],
      Real.sqrt_sq (by norm_num)]
  have hc_r : oneShockSpeed g hₗ uₗ r = -(7 / 6) := by
    rw [oneShockSpeed_def, hS_r]
    norm_num [uₗ]
  have hS1_r : IsOneShock g Vₗ ![r, 0] := by
    refine ⟨by norm_num [Vₗ, hₗ], by norm_num [Vₗ, hₗ, r], ?_⟩
    simp [Vₗ, hu₀_r]
  have hconn_r : IsDamConnection g b₀ b₁ Vₗ ![r, 0] ![0, 0] := by
    refine ⟨Or.inr (Or.inl ⟨hS1_r, by simpa [Vₗ] using (by rw [hc_r]; norm_num :
        oneShockSpeed g hₗ uₗ r ≤ 0)⟩),
      ⟨r ^ 2 / (2 * (b₁ - b₀)), by norm_num [b₀, b₁, r], by norm_num, by norm_num [g, b₀, b₁, r]⟩,
      by simp [isJumpEntropyAdmissible_iff]; norm_num [b₀, b₁, r],
      Or.inl rfl⟩
  let F : ℝ → ℝ := fun h ↦
    leftShockEnergyProd g b₀ hₗ uₗ h + g * b₁ * (h * oneShockVelocity g hₗ uₗ h)
  have hF_anti : StrictAntiOn F (Icc (leftCriticalDepth g hₗ uₗ) r) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ?_ ?_
    · have hcont_H : ContinuousOn (leftShockEnergyProd g b₀ hₗ uₗ) (Ioi 0) := fun x hx ↦
        (hasDerivAt_leftShockEnergyProd hg hhₗ hx (uₗ := uₗ)).continuousAt.continuousWithinAt
      refine (hcont_H.add ((continuousOn_id.mul
        (continuousOn_oneShockVelocity hg hhₗ)).const_mul (g * b₁))).mono fun x hx ↦ ?_
      exact (hhₗ.trans_le (left_le_leftCriticalDepth hhₗ)).trans_le hx.1
    · intro x hx
      rw [interior_Icc] at hx
      have hx_gt : leftCriticalDepth g hₗ uₗ < x := hx.1
      have hx_lt : x < r := hx.2
      have hhₗ_x : hₗ < x := (left_le_leftCriticalDepth hhₗ).trans_lt hx_gt
      have hx_pos : 0 < x := hhₗ.trans hhₗ_x
      have hc_neg : oneShockSpeed g hₗ uₗ x < 0 :=
        oneShockSpeed_lt_zero_of_leftCriticalDepth_lt hg hhₗ huₗ.le hx_gt
      have hc_ge : -(7 / 6 : ℝ) ≤ oneShockSpeed g hₗ uₗ x := by
        rw [← hc_r, oneShockSpeed_def, oneShockSpeed_def]
        have hlt_sq : Real.sqrt (g * (x + hₗ) * x / (2 * hₗ)) ≤
            Real.sqrt (g * (r + hₗ) * r / (2 * hₗ)) := by
          apply Real.sqrt_le_sqrt
          exact div_le_div_of_nonneg_right (by nlinarith [hx_pos, hhₗ, hx_lt, hg]) (by positivity)
        linarith
      have hu_nonneg : 0 ≤ oneShockVelocity g hₗ uₗ x := by
        have hle_root : x ≤ maxDepthRoot g hₗ uₗ := by rw [hroot]; exact hx_lt.le
        exact (zero_le_oneShockVelocity_iff hg hhₗ huₗ hhₗ_x.le).mpr
          (((maxDepthPoly_le_zero_iff hg hhₗ huₗ).2.2 x hhₗ_x.le).mpr hle_root)
      have hu_le : oneShockVelocity g hₗ uₗ x ≤ uₗ := by
        rw [oneShockVelocity_def]
        have : 0 ≤ Real.sqrt (g / 2 * (1 / x + 1 / hₗ)) * (x - hₗ) := by positivity
        linarith
      set K := Real.sqrt (g / 2 * (1 / x + 1 / hₗ))
      have hK_pos : 0 < K := Real.sqrt_pos.mpr (by positivity)
      set c₁ := oneShockSpeed g hₗ uₗ x
      set c₁' := -g * (2 * x + hₗ) / (4 * K * x * hₗ)
      set d := swEnergy g b₀ ![x, oneShockVelocity g hₗ uₗ x] - swEnergy g b₀ ![hₗ, uₗ]
      set u₀ := oneShockVelocity g hₗ uₗ x
      set u₀' := -g * (2 * x ^ 2 + x * hₗ + hₗ ^ 2) / (4 * K * x ^ 2 * hₗ)
      set d' := u₀ ^ 2 / 2 + x * (u₀ * u₀' + g) + b₀
      have hd_H := hasDerivAt_leftShockEnergyProd hg hhₗ hx_pos (b₀ := b₀) (uₗ := uₗ)
      have hd_q := hasDerivAt_shockDischarge hg hhₗ hx_pos (uₗ := uₗ)
      have hd_F : HasDerivAt F ((-c₁' * d - c₁ * d') +
          g * b₁ * (c₁ - g * (x - hₗ) * (2 * x + hₗ) / (4 * K * x * hₗ))) x :=
        hd_H.add (hd_q.const_mul (g * b₁))
      rw [hd_F.deriv]
      have hd_eq : d = (x - hₗ) * (b₀ + c₁ ^ 2 / 2 + g / 4 * (x + hₗ)) :=
        swEnergy_shock_diff_factor hg.le hhₗ hx_pos
      have hc_sq : c₁ ^ 2 ≤ 49 / 36 := by
        have h1 : -(7 / 6 : ℝ) ≤ c₁ := hc_ge
        have h2 : c₁ ≤ 7 / 6 := hc_neg.le.trans (by norm_num)
        nlinarith
      have hd_lt : d < g * b₁ * (x - hₗ) := by
        rw [hd_eq, mul_comm (x - hₗ)]
        have hfac : b₀ + c₁ ^ 2 / 2 + g / 4 * (x + hₗ) < g * b₁ := by
          norm_num [b₀, b₁, g, hₗ] at *; nlinarith
        exact mul_lt_mul_of_pos_right hfac (sub_pos.mpr hhₗ_x)
      have hu₀'_neg : u₀' < 0 := by
        dsimp [u₀']
        exact div_neg_of_neg_of_pos (by nlinarith [hg, hhₗ, hx_pos]) (by positivity)
      have hd'_lt : d' < g * b₁ := by
        dsimp [d']
        have hprod : u₀ * u₀' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu_nonneg hu₀'_neg.le
        have hu_sq : u₀ ^ 2 ≤ uₗ ^ 2 := by nlinarith
        have hxh : x * (u₀ * u₀' + g) ≤ x * g := by nlinarith
        norm_num [g, b₀, b₁, uₗ, r] at *
        nlinarith
      have hfactor_pos : 0 < g * (2 * x + hₗ) / (4 * K * x * hₗ) := by positivity
      have hterm1 : -c₁' * d - g * b₁ * (g * (x - hₗ) * (2 * x + hₗ) / (4 * K * x * hₗ)) < 0 := by
        have heq : -c₁' * d - g * b₁ * (g * (x - hₗ) * (2 * x + hₗ) / (4 * K * x * hₗ)) =
            (g * (2 * x + hₗ) / (4 * K * x * hₗ)) * (d - g * b₁ * (x - hₗ)) := by
          dsimp [c₁']; ring
        rw [heq]
        exact mul_neg_of_pos_of_neg hfactor_pos (sub_neg.mpr hd_lt)
      have hterm2 : -c₁ * d' + g * b₁ * c₁ < 0 := by
        have heq : -c₁ * d' + g * b₁ * c₁ = c₁ * (g * b₁ - d') := by ring
        rw [heq]
        exact mul_neg_of_neg_of_pos hc_neg (sub_pos.mpr hd'_lt)
      linarith
  have hmin_strict : ∀ V₀' V₁' : Fin 2 → ℝ, IsDamConnection g b₀ b₁ Vₗ V₀' V₁' →
      V₀' ≠ ![r, 0] ∨ V₁' ≠ ![0, 0] →
      damEnergyProd g b₀ b₁ hₗ uₗ r 0 <
        leftShockEnergyProd g b₀ hₗ uₗ (V₀' 0) + swEnergyFlux g b₁ V₁' := by
    intro V₀' V₁' hconn' hne
    have hS1' := dam_connection_supercritical_left_S1 hg hhₗ (by simpa [Vₗ] using hsup) hb hconn'
    have hhl₀' : hₗ ≤ V₀' 0 := hS1'.1.2.1.le
    have hu₀_eq' : V₀' 1 = oneShockVelocity g hₗ uₗ (V₀' 0) := by simpa [Vₗ] using hS1'.1.2.2
    have hmem_icc : V₀' 0 ∈ Icc (leftCriticalDepth g hₗ uₗ) r := by
      rw [← hroot, ← shock_admissible_interval_iff hg hhₗ huₗ hhl₀']
      exact ⟨by simpa [Vₗ] using hS1'.2.1, by simpa [hu₀_eq'] using hS1'.2.2.1⟩
    have hh₁_nonneg' : 0 ≤ V₁' 0 := by
      rcases hconn'.2.2.2 with rfl | ⟨h1, _, _⟩ <;> [simp; exact h1.le]
    have hu₁_nonneg' : 0 ≤ V₁' 1 := by
      rcases hconn'.2.2.2 with rfl | ⟨_, hu1, _⟩ <;> [simp; exact hu1.le]
    obtain ⟨_, _, hmass', _⟩ := hconn'.2.1
    have hQ_ge : g * b₁ * (V₀' 0 * oneShockVelocity g hₗ uₗ (V₀' 0)) ≤ swEnergyFlux g b₁ V₁' := by
      rw [swEnergyFlux_def, ← hu₀_eq', ← hmass']
      have hb₁_nn : 0 ≤ b₁ := by norm_num [b₁]
      nlinarith [mul_nonneg (mul_nonneg hg.le hu₁_nonneg') (mul_nonneg hh₁_nonneg' hh₁_nonneg'),
        mul_nonneg hh₁_nonneg' (pow_nonneg hu₁_nonneg' 3)]
    have hF_r : F r = damEnergyProd g b₀ b₁ hₗ uₗ r 0 := by
      simp [F, damEnergyProd_zero_right, hu₀_r]
    rcases eq_or_lt_of_le hmem_icc.2 with h_eq_r | h_lt_r
    · have hV₀_vec : V₀' = ![r, 0] := by
        ext i; fin_cases i
        · exact h_eq_r
        · simp [hu₀_eq', h_eq_r, hu₀_r]
      have hV₁_vec : V₁' = ![0, 0] := by
        have hmass_0 : V₁' 0 * V₁' 1 = 0 := by
          rw [hmass', hV₀_vec]; simp
        rcases hconn'.2.2.2 with rfl | ⟨h1, hu1, _⟩
        · rfl
        · exfalso; linarith [mul_pos h1 hu1]
      rcases hne with h0 | h1
      · exact absurd hV₀_vec h0
      · exact absurd hV₁_vec h1
    · have hr_mem : r ∈ Icc (leftCriticalDepth g hₗ uₗ) r := by
        rw [← hroot]
        exact ⟨(leftCriticalDepth_lt_maxDepthRoot hg hhₗ huₗ).le, le_rfl⟩
      have hlt_F : F r < F (V₀' 0) := hF_anti hmem_icc hr_mem h_lt_r
      dsimp [F] at hlt_F
      rw [← hF_r]
      dsimp [F]
      linarith
  refine ⟨hg, by norm_num [b₀], hb, hhₗ, huₗ, hsup, hroot, by norm_num [b₀, b₁, r],
    hconn_r, hmin_strict, ?_⟩
  intro T hT
  let h₀' : ℝ := 1225 / 456
  let u₀' : ℝ := oneShockVelocity g hₗ uₗ h₀'
  let V₀' : Fin 2 → ℝ := ![h₀', u₀']
  let h₁' : ℝ := 9 / 32
  let u₁' : ℝ := jumpRightVelocity h₀' u₀' h₁'
  let V₁' : Fin 2 → ℝ := ![h₁', u₁']
  have hK_ref : Real.sqrt (g / 2 * (1 / h₀' + 1 / hₗ)) = 41 / 35 := by
    rw [show g / 2 * (1 / h₀' + 1 / hₗ) = (41 / 35 : ℝ) ^ 2 by norm_num [g, h₀', hₗ],
      Real.sqrt_sq (by norm_num)]
  have hu₀'_val : u₀' = 161 / 78 - (41 / 35) * (769 / 456) := by
    dsimp [u₀']
    rw [oneShockVelocity_def, hK_ref]
    norm_num [uₗ, h₀', hₗ]
  have hc₁'_neg : oneShockSpeed g hₗ uₗ h₀' ≤ 0 := by
    rw [oneShockSpeed_def]
    have hrad : (uₗ : ℝ) ^ 2 ≤ g * (h₀' + hₗ) * h₀' / (2 * hₗ) := by
      norm_num [g, h₀', hₗ, uₗ]
    have hsq : uₗ ≤ Real.sqrt (g * (h₀' + hₗ) * h₀' / (2 * hₗ)) :=
      Real.le_sqrt_of_sq_le hrad
    linarith
  have hS1' : IsOneShock g Vₗ V₀' :=
    ⟨by simp [Vₗ, hₗ], by simpa [Vₗ, V₀'] using (by norm_num [hₗ, h₀'] : hₗ < h₀'), rfl⟩
  have hsq1' : Real.sqrt (g * h₁') = 3 / 4 := by
    rw [show g * h₁' = (3 / 4 : ℝ) ^ 2 by norm_num [g, h₁'], Real.sqrt_sq (by norm_num)]
  have hu₁'_val : u₁' = h₀' * u₀' / h₁' := by
    dsimp [u₁']
    exact jumpRightVelocity_of_ne_zero _ _ (by norm_num [h₁'])
  have hvac' : IsPosOneRarefactionVacuum g V₁' := by
    refine ⟨by norm_num [V₁', h₁'], ?_, ?_⟩
    · simp only [V₁', Matrix.cons_val_one, hu₁'_val]
      rw [hu₀'_val]
      norm_num [h₀', h₁']
    · rw [PDE.ShallowWater.swEigenvalues_zero, PDE.ShallowWater.waveSpeed_def]
      simp only [V₁', Matrix.cons_val_zero, Matrix.cons_val_one, hsq1', hu₁'_val]
      rw [hu₀'_val]
      norm_num [h₀', h₁']
  have hconn' : IsDamConnection g b₀ b₁ Vₗ V₀' V₁' := by
    refine ⟨Or.inr (Or.inl ⟨hS1', by simpa [Vₗ, V₀'] using hc₁'_neg⟩),
      ⟨(V₀' 0 ^ 2 + 2 / g * V₀' 0 * V₀' 1 ^ 2 - V₁' 0 ^ 2 -
        2 * V₀' 0 ^ 2 * V₀' 1 ^ 2 / (g * V₁' 0)) / (2 * (b₁ - b₀)), ?_⟩, ?_, Or.inr hvac'⟩
    · have hnum : 0 ≤ V₀' 0 ^ 2 + 2 / g * V₀' 0 * V₀' 1 ^ 2 - V₁' 0 ^ 2 -
          2 * V₀' 0 ^ 2 * V₀' 1 ^ 2 / (g * V₁' 0) := by
        simp only [V₀', V₁', Matrix.cons_val_zero, Matrix.cons_val_one, hu₁'_val]
        rw [hu₀'_val]
        norm_num [g, h₀', h₁']
      refine ⟨div_nonneg hnum (by norm_num [b₀, b₁]), ?_, ?_⟩
      · simp only [V₀', V₁', Matrix.cons_val_zero, Matrix.cons_val_one, hu₁'_val]
        field_simp [show h₁' ≠ 0 by norm_num [h₁']]
      · simp only [V₀', V₁', Matrix.cons_val_zero, Matrix.cons_val_one, hu₁'_val]
        have h1ne : h₁' ≠ 0 := by norm_num [h₁']
        have hbne : (2 * (b₁ - b₀)) ≠ 0 := by norm_num [b₀, b₁]
        have hgne : g ≠ 0 := hg.ne'
        field_simp [h1ne, hbne, hgne]
        ring
    · simp only [isJumpEntropyAdmissible_iff, V₀', V₁', Matrix.cons_val_zero]
      norm_num [b₀, b₁, h₀', h₁']
  have hsol' : IsDamRiemannSolution g b₀ b₁ Vₗ (damWaveProfile g Vₗ V₀' V₁') :=
    ⟨V₀', V₁', hconn', Or.inl ⟨Or.inr hS1', rfl⟩⟩
  have hweak' : IsWeakDamSolution g b₀ b₁ T Vₗ (damWaveProfile g Vₗ V₀' V₁') :=
    isWeakDamSolution_of_isDamRiemannSolution hg hb (by norm_num [Vₗ, hₗ])
      (by norm_num [Vₗ, uₗ]) hT hsol'
  let L : ℝ := max (-(oneShockSpeed g hₗ uₗ r) * T) 0 +
    max (-(oneShockSpeed g hₗ uₗ h₀') * T) ((u₁' + 2 * Real.sqrt (g * h₁')) * T) + 1
  have hL_pos : 0 < L := by
    have h1 : 0 ≤ max (-(oneShockSpeed g hₗ uₗ r) * T) 0 := le_max_right _ _
    have h2 : 0 ≤ -(oneShockSpeed g hₗ uₗ h₀') * T :=
      mul_nonneg (neg_nonneg.mpr hc₁'_neg) hT.le
    have h3 : 0 ≤ max (-(oneShockSpeed g hₗ uₗ h₀') * T)
        ((u₁' + 2 * Real.sqrt (g * h₁')) * T) := h2.trans (le_max_left _ _)
    linarith
  have hL_bound : max (-(oneShockSpeed g (Vₗ 0) (Vₗ 1) (![r, 0] 0)) * T)
      ((![0, 0] 1 + 2 * Real.sqrt (g * ![0, 0] 0)) * T) < L := by
    have h2 : 0 ≤ max (-(oneShockSpeed g hₗ uₗ h₀') * T)
        ((u₁' + 2 * Real.sqrt (g * h₁')) * T) :=
      le_trans (mul_nonneg (neg_nonneg.mpr hc₁'_neg) hT.le) (le_max_left _ _)
    simp only [Vₗ, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, zero_mul,
      Real.sqrt_zero]
    dsimp [L]
    linarith
  have hconst := damWaveProfile_const_outside (g := g) (T := T) (L := L)
    (Vₗ := Vₗ) (V₀ := ![r, 0]) (V₁ := ![0, 0]) hL_pos hL_bound
  have hd_r := hasDerivWithinAt_intervalTotalEnergy_damWaveProfile_lit (g := g) (b₀ := b₀)
    (b₁ := b₁) (hₗ := hₗ) (uₗ := uₗ) (V₀ := ![r, 0]) (V₁ := ![0, 0]) hg le_rfl
    (by simp) (by simpa [hc_r] using by norm_num) (by simp [hu₀_r]) hL_pos
  have hd_ref := hasDerivWithinAt_intervalTotalEnergy_damWaveProfile_lit (g := g) (b₀ := b₀)
    (b₁ := b₁) (hₗ := hₗ) (uₗ := uₗ) (V₀ := V₀') (V₁ := V₁') hg (by norm_num [V₁', h₁'])
    (by simpa [V₁', h₁', hsq1', hu₁'_val, hu₀'_val] using by norm_num [h₀', h₁'])
    (by simpa [V₀'] using hc₁'_neg) rfl hL_pos
  have hrate_lt :
      leftShockEnergyProd g b₀ hₗ uₗ (V₀' 0) + swEnergyFlux g b₁ V₁' +
          (1 - g) * b₁ * V₁' 0 * V₁' 1 <
        leftShockEnergyProd g b₀ hₗ uₗ (![r, 0] 0) + swEnergyFlux g b₁ ![0, 0] +
          (1 - g) * b₁ * ![0, 0] 0 * ![0, 0] 1 := by
    have hu₀'_def : oneShockVelocity g hₗ uₗ h₀' = u₀' := rfl
    simp only [V₀', V₁', Matrix.cons_val_zero, Matrix.cons_val_one, leftShockEnergyProd_def,
      swEnergyFlux_def, swEnergy_pair, hu₁'_val, hc_r, hu₀_r, hu₀'_def]
    rw [oneShockSpeed_def]
    have hS_ref : Real.sqrt (g * (h₀' + hₗ) * h₀' / (2 * hₗ)) = (41 / 35) * h₀' := by
      rw [show g * (h₀' + hₗ) * h₀' / (2 * hₗ) = ((41 / 35 : ℝ) * h₀') ^ 2
        by norm_num [g, h₀', hₗ], Real.sqrt_sq (by norm_num [h₀'])]
    rw [hS_ref, hu₀'_val]
    norm_num [g, b₀, b₁, hₗ, uₗ, r, h₀', h₁']
  have hagree : ∀ t < (0 : ℝ), ∀ x,
      damWaveProfile g Vₗ ![r, 0] ![0, 0] x t = damWaveProfile g Vₗ V₀' V₁' x t := fun t ht _ ↦ by
    simp [damWaveProfile_of_le_zero, ht.le]
  constructor
  · intro hadm_r
    exact hadm_r L hL_pos (fun t ht x hx ↦ (hconst t ht).2.2 x hx)
      ⟨damWaveProfile g Vₗ V₀' V₁', hsol', 0, ⟨le_rfl, hT⟩, hagree, _, _, hd_r, hd_ref, hrate_lt⟩
  · intro hadm_r
    exact hadm_r L hL_pos (fun t ht x hx ↦ (hconst t ht).2.2 x hx)
      ⟨damWaveProfile g Vₗ V₀' V₁', hweak', 0, ⟨le_rfl, hT⟩, hagree, _, _, hd_r, hd_ref, hrate_lt⟩

end Counterexamples

end Papers.arxiv_2502_08329
