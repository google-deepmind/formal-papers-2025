module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Anglada Lloveras, M. Aguareles, E.
   Barrabés, "Analysis of travelling wave equations in sorption processes", arXiv:2507.16404
   (v3), https://arxiv.org/abs/2507.16404. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_16404.PlanarConnectednessShooting

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.Basic

/-!
# Persistence of Heteroclinic Travelling Waves for Positive Inverse Péclet Number

Main existence theorems completing Subsection 3.2 (`\label{sec:TWComp}`, lines 476–563) and
connecting back to the non-dimensional column PDE system (`\eqref{eq:Sist_ND}`) of J. Anglada
Lloveras, M. Aguareles, and E. Barrabés, *Analysis of travelling-wave equations in sorption
processes* (`arXiv:2507.16404v3`):

1. **Coupled heteroclinic travelling-wave profiles (`exists_heteroclinic_travellingWaveSystem`)**:
   for every `1 ≤ m ≤ n`, `Da > 0`, `PeInv > 0`, and `α, q_e ∈ (0, 1)` satisfying
   `\eqref{eq:G_inf}`, there exist strictly decreasing profiles `(F, G) : ℝ → ℝ` solving
   `\eqref{eq:TW}` with Rankine–Hugoniot speed `v = 1 / (q_e + Da)`, `G = coupledProfileG q_e Da
   PeInv F`, `F(0) = 1 / 2`, `0 < F(η) < 1`, `0 < G(η) < q_e`, and `HasTravellingWaveAsymptotics
   F G 1 q_e 0 0`.
2. **Second-order heteroclinic wave (`exists_heteroclinic_secondOrderTravellingWave`)**:
   the fluid concentration profile `F` solves `\eqref{eq:ODE2n}` with `F(0) = 1 / 2`, `0 < F < 1`,
   `StrictAnti F`, `F(-∞) = 1`, `F(+∞) = 0`, and `F'(±∞) = 0` (`\eqref{eq:BC_F}`).
3. **Non-dimensional PDE travelling-wave front (`exists_heteroclinic_nonDimPDESol`)** and
   **laboratory toluene regime instantiation (`toluene_heteroclinic_travellingWave_exists`)**.

## Main declarations

* `Papers.«arxiv-2507.16404».exists_heteroclinic_travellingWaveSystem`
* `Papers.«arxiv-2507.16404».exists_heteroclinic_secondOrderTravellingWave`
* `Papers.«arxiv-2507.16404».exists_heteroclinic_nonDimPDESol`
* `Papers.«arxiv-2507.16404».toluene_heteroclinic_travellingWave_exists`

## Source correspondence

- `main.tex` (`arXiv:2507.16404v3`), `\label{sec:TWComp}`,
  `\label{eq:TW}`, `\label{eq:fullODE}`, `\label{eq:ODE2n}`, `\label{eq:BC_F}`, and
  `\label{eq:Sist_ND}`.
-/

@[expose] public section

open Filter Real Set
open scoped Topology

namespace Papers.arxiv_2507_16404

section HeteroclinicPersistence

private lemma tendsto_deriv_eq_zero_of_tendsto_atTop {H : ℝ → ℝ} {L H_lim : ℝ}
    (hH : ∀ x : ℝ, HasDerivAt H (deriv H x) x)
    (hHl : Tendsto H atTop (𝓝 H_lim)) (hH'l : Tendsto (deriv H) atTop (𝓝 L)) :
    L = 0 := by
  by_contra hne
  have hnat : Tendsto (fun k : ℕ ↦ (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hdiff : Tendsto (fun k : ℕ ↦ H ((k : ℝ) + 1) - H (k : ℝ)) atTop (𝓝 (H_lim - H_lim)) :=
    (hHl.comp (hnat.atTop_add tendsto_const_nhds)).sub (hHl.comp hnat)
  rw [sub_self] at hdiff
  have hmvt : ∀ k : ℕ, ∃ ξ ∈ Ioo (k : ℝ) ((k : ℝ) + 1),
      deriv H ξ = H ((k : ℝ) + 1) - H (k : ℝ) := by
    intro k
    obtain ⟨ξ, hξ, hs⟩ := exists_deriv_eq_slope H (by linarith : (k : ℝ) < (k : ℝ) + 1)
      (fun x _ ↦ (hH x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hH x).differentiableAt.differentiableWithinAt)
    refine ⟨ξ, hξ, ?_⟩
    have hden : (k : ℝ) + 1 - (k : ℝ) = 1 := by ring
    rwa [hden, div_one] at hs
  choose ξ hξ_mem hξ_eq using hmvt
  have hξ_top : Tendsto ξ atTop atTop := tendsto_atTop_mono (fun k ↦ (hξ_mem k).1.le) hnat
  exact hne (tendsto_nhds_unique (hH'l.comp hξ_top) (hdiff.congr fun k ↦ (hξ_eq k).symm))

private lemma tendsto_deriv_eq_zero_of_tendsto_atBot {H : ℝ → ℝ} {L H_lim : ℝ}
    (hH : ∀ x : ℝ, HasDerivAt H (deriv H x) x)
    (hHl : Tendsto H atBot (𝓝 H_lim)) (hH'l : Tendsto (deriv H) atBot (𝓝 L)) :
    L = 0 := by
  by_contra hne
  have hnat : Tendsto (fun k : ℕ ↦ (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hdiff : Tendsto (fun k : ℕ ↦ H (-(k : ℝ)) - H (-((k : ℝ) + 1))) atTop (𝓝 (H_lim - H_lim)) :=
    (hHl.comp (tendsto_neg_atTop_atBot.comp hnat)).sub
      (hHl.comp (tendsto_neg_atTop_atBot.comp (hnat.atTop_add tendsto_const_nhds)))
  rw [sub_self] at hdiff
  have hmvt : ∀ k : ℕ, ∃ ξ ∈ Ioo (-((k : ℝ) + 1)) (-(k : ℝ)),
      deriv H ξ = H (-(k : ℝ)) - H (-((k : ℝ) + 1)) := by
    intro k
    obtain ⟨ξ, hξ, hs⟩ := exists_deriv_eq_slope H (by linarith : -((k : ℝ) + 1) < -(k : ℝ))
      (fun x _ ↦ (hH x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hH x).differentiableAt.differentiableWithinAt)
    refine ⟨ξ, hξ, ?_⟩
    have hden : -(k : ℝ) - -((k : ℝ) + 1) = 1 := by ring
    rwa [hden, div_one] at hs
  choose ξ hξ_mem hξ_eq using hmvt
  have hξ_bot : Tendsto ξ atTop atBot :=
    tendsto_atBot_mono (fun k ↦ (hξ_mem k).2.le) (tendsto_neg_atTop_atBot.comp hnat)
  exact hne (tendsto_nhds_unique (hH'l.comp hξ_bot) (hdiff.congr fun k ↦ (hξ_eq k).symm))

/-- **Existence of Coupled Heteroclinic Travelling Waves (Subsection 3.2, lines 484–563)**:
for any reaction orders `1 ≤ m ≤ n`, `Da > 0`, `PeInv > 0`, and `α, q_e ∈ (0, 1)` satisfying
`\eqref{eq:G_inf}`, there exist strictly decreasing profiles `(F, G)` solving the full coupled
travelling-wave ODE system `\eqref{eq:TW}` with Rankine–Hugoniot velocity `v = 1 / (q_e + Da)`,
`G = coupledProfileG q_e Da PeInv F`, `F(0) = 1 / 2`, `0 < F(η) < 1`, `0 < G(η) < q_e`, and
`HasTravellingWaveAsymptotics F G 1 q_e 0 0`. -/
theorem exists_heteroclinic_travellingWaveSystem {Da PeInv α q_e : ℝ}
    (hDa : 0 < Da) (hPe : 0 < PeInv) (hα0 : 0 < α) (hα1 : α < 1)
    (hq0 : 0 < q_e) (hq1 : q_e < 1) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hsips : nonDimSipsRelation α q_e n) :
    ∃ F G : ℝ → ℝ,
      IsTravellingWaveSystemSol Da PeInv α (travellingWaveSpeed q_e Da) m n F G ∧
      G = coupledProfileG q_e Da PeInv F ∧
      F 0 = 1 / 2 ∧
      (∀ η : ℝ, F η ∈ Ioo 0 1) ∧
      (∀ η : ℝ, G η ∈ Ioo 0 q_e) ∧
      StrictAnti F ∧
      StrictAnti G ∧
      HasTravellingWaveAsymptotics F G 1 q_e 0 0 := by
  have hqDa : 0 < q_e + Da := by linarith
  have hc1_pos : 0 < 1 / (PeInv * (q_e + Da)) := by positivity
  obtain ⟨F, G, hF0, hall_lens, hF_sol, hG_sol⟩ :=
    exists_global_trappingLens_orbit hDa hPe hα0 hα1 hq0 hq1 hm hmn hsips
  have hin : ∀ η : ℝ,
      F η ∈ Ioo 0 1 ∧ G η ∈ Ioo 0 q_e ∧ 0 < G η - q_e * F η ∧
        0 < α * F η ^ m * (1 - G η) ^ n - (1 - α) * G η ^ n := fun η ↦
    (inTrappingLens_iff α q_e m n (F η, G η)).mp (hall_lens η)
  have hF_anti : StrictAnti F := by
    intro a b hab
    obtain ⟨ξ, _, hs⟩ := exists_deriv_eq_slope F hab
      (fun x _ ↦ (hF_sol x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hF_sol x).differentiableAt.differentiableWithinAt)
    have hneg : deriv F ξ < 0 := by
      rw [(hF_sol ξ).deriv]
      exact mul_neg_of_pos_of_neg hc1_pos (by linarith [(hin ξ).2.2.1])
    rw [hs, div_lt_iff₀ (sub_pos.mpr hab), zero_mul] at hneg
    linarith
  have hG_anti : StrictAnti G := by
    intro a b hab
    obtain ⟨ξ, _, hs⟩ := exists_deriv_eq_slope G hab
      (fun x _ ↦ (hG_sol x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hG_sol x).differentiableAt.differentiableWithinAt)
    have hneg : deriv G ξ < 0 := by
      rw [(hG_sol ξ).deriv]
      exact mul_neg_of_pos_of_neg hqDa (by linarith [(hin ξ).2.2.2])
    rw [hs, div_lt_iff₀ (sub_pos.mpr hab), zero_mul] at hneg
    linarith
  set F_top : ℝ := ⨅ η : ℝ, F η
  set F_bot : ℝ := ⨆ η : ℝ, F η
  set G_top : ℝ := ⨅ η : ℝ, G η
  set G_bot : ℝ := ⨆ η : ℝ, G η
  have hF_bdd_b : BddBelow (range F) := ⟨0, by rintro _ ⟨η, rfl⟩; exact (hin η).1.1.le⟩
  have hF_bdd_a : BddAbove (range F) := ⟨1, by rintro _ ⟨η, rfl⟩; exact (hin η).1.2.le⟩
  have hG_bdd_b : BddBelow (range G) := ⟨0, by rintro _ ⟨η, rfl⟩; exact (hin η).2.1.1.le⟩
  have hG_bdd_a : BddAbove (range G) := ⟨q_e, by rintro _ ⟨η, rfl⟩; exact (hin η).2.1.2.le⟩
  have hF_lim_top : Tendsto F atTop (𝓝 F_top) := tendsto_atTop_ciInf hF_anti.antitone hF_bdd_b
  have hF_lim_bot : Tendsto F atBot (𝓝 F_bot) := tendsto_atBot_ciSup hF_anti.antitone hF_bdd_a
  have hG_lim_top : Tendsto G atTop (𝓝 G_top) := tendsto_atTop_ciInf hG_anti.antitone hG_bdd_b
  have hG_lim_bot : Tendsto G atBot (𝓝 G_bot) := tendsto_atBot_ciSup hG_anti.antitone hG_bdd_a
  have hF_top_mem : F_top ∈ Icc 0 (1 / 2) := by
    refine ⟨le_ciInf fun η ↦ (hin η).1.1.le, ?_⟩
    simpa [hF0] using ciInf_le hF_bdd_b 0
  have hF_bot_mem : F_bot ∈ Icc (1 / 2) 1 := by
    refine ⟨?_, ciSup_le fun η ↦ (hin η).1.2.le⟩
    simpa [hF0] using le_ciSup hF_bdd_a 0
  let v1_rhs : ℝ → ℝ → ℝ := fun y w ↦ 1 / (PeInv * (q_e + Da)) * (q_e * y - w)
  let v2_rhs : ℝ → ℝ → ℝ := fun y w ↦ (q_e + Da) * ((1 - α) * w ^ n - α * y ^ m * (1 - w) ^ n)
  have hF'_eq : deriv F = fun η ↦ v1_rhs (F η) (G η) := funext fun η ↦ (hF_sol η).deriv
  have hG'_eq : deriv G = fun η ↦ v2_rhs (F η) (G η) := funext fun η ↦ (hG_sol η).deriv
  have hF'_lim_top : Tendsto (deriv F) atTop (𝓝 (v1_rhs F_top G_top)) := by
    rw [hF'_eq]; dsimp only [v1_rhs]
    exact tendsto_const_nhds.mul ((tendsto_const_nhds.mul hF_lim_top).sub hG_lim_top)
  have hF'_lim_bot : Tendsto (deriv F) atBot (𝓝 (v1_rhs F_bot G_bot)) := by
    rw [hF'_eq]; dsimp only [v1_rhs]
    exact tendsto_const_nhds.mul ((tendsto_const_nhds.mul hF_lim_bot).sub hG_lim_bot)
  have hG'_lim_top : Tendsto (deriv G) atTop (𝓝 (v2_rhs F_top G_top)) := by
    rw [hG'_eq]; dsimp only [v2_rhs]
    exact tendsto_const_nhds.mul ((tendsto_const_nhds.mul (hG_lim_top.pow n)).sub
      ((tendsto_const_nhds.mul (hF_lim_top.pow m)).mul ((tendsto_const_nhds.sub hG_lim_top).pow n)))
  have hG'_lim_bot : Tendsto (deriv G) atBot (𝓝 (v2_rhs F_bot G_bot)) := by
    rw [hG'_eq]; dsimp only [v2_rhs]
    exact tendsto_const_nhds.mul ((tendsto_const_nhds.mul (hG_lim_bot.pow n)).sub
      ((tendsto_const_nhds.mul (hF_lim_bot.pow m)).mul ((tendsto_const_nhds.sub hG_lim_bot).pow n)))
  have hv1_top0 : v1_rhs F_top G_top = 0 :=
    tendsto_deriv_eq_zero_of_tendsto_atTop
      (fun x ↦ (hF_sol x).deriv ▸ hF_sol x) hF_lim_top hF'_lim_top
  have hv2_top0 : v2_rhs F_top G_top = 0 :=
    tendsto_deriv_eq_zero_of_tendsto_atTop
      (fun x ↦ (hG_sol x).deriv ▸ hG_sol x) hG_lim_top hG'_lim_top
  have hv1_bot0 : v1_rhs F_bot G_bot = 0 :=
    tendsto_deriv_eq_zero_of_tendsto_atBot
      (fun x ↦ (hF_sol x).deriv ▸ hF_sol x) hF_lim_bot hF'_lim_bot
  have hv2_bot0 : v2_rhs F_bot G_bot = 0 :=
    tendsto_deriv_eq_zero_of_tendsto_atBot
      (fun x ↦ (hG_sol x).deriv ▸ hG_sol x) hG_lim_bot hG'_lim_bot
  have hG_top_eq : G_top = q_e * F_top := by
    dsimp only [v1_rhs] at hv1_top0
    have h0 := (mul_eq_zero.mp hv1_top0).resolve_left hc1_pos.ne'
    linarith
  have hG_bot_eq : G_bot = q_e * F_bot := by
    dsimp only [v1_rhs] at hv1_bot0
    have h0 := (mul_eq_zero.mp hv1_bot0).resolve_left hc1_pos.ne'
    linarith
  have hp_top0 : leadingOrderPoly α q_e m n F_top = 0 := by
    dsimp only [v2_rhs] at hv2_top0
    have h0 := (mul_eq_zero.mp hv2_top0).resolve_left hqDa.ne'
    rw [hG_top_eq] at h0
    have hsub : q_e ^ n * (1 / q_e - F_top) ^ n = (1 - q_e * F_top) ^ n := by
      rw [← mul_pow]; congr 1; field_simp [hq0.ne']
    rw [mul_pow, ← hsub] at h0
    apply mul_left_cancel₀ (pow_ne_zero n hq0.ne')
    rw [leadingOrderPoly_def, mul_sub, mul_zero]
    linarith
  have hp_bot0 : leadingOrderPoly α q_e m n F_bot = 0 := by
    dsimp only [v2_rhs] at hv2_bot0
    have h0 := (mul_eq_zero.mp hv2_bot0).resolve_left hqDa.ne'
    rw [hG_bot_eq] at h0
    have hsub : q_e ^ n * (1 / q_e - F_bot) ^ n = (1 - q_e * F_bot) ^ n := by
      rw [← mul_pow]; congr 1; field_simp [hq0.ne']
    rw [mul_pow, ← hsub] at h0
    apply mul_left_cancel₀ (pow_ne_zero n hq0.ne')
    rw [leadingOrderPoly_def, mul_sub, mul_zero]
    linarith
  have hF_top_zero : F_top = 0 := by
    refine le_antisymm ?_ hF_top_mem.1
    by_contra hpos
    have hneg := leadingOrderPoly_neg_of_mem_Ioo hα0 hα1 hq0 hq1 hm hmn hsips
      (not_le.mp hpos) (by linarith [hF_top_mem.2])
    linarith
  have hF_bot_one : F_bot = 1 := by
    refine le_antisymm hF_bot_mem.2 ?_
    by_contra hlt1
    have hneg := leadingOrderPoly_neg_of_mem_Ioo hα0 hα1 hq0 hq1 hm hmn hsips
      (by linarith [hF_bot_mem.1]) (not_le.mp hlt1)
    linarith
  have hG_top_zero : G_top = 0 := by rw [hG_top_eq, hF_top_zero, mul_zero]
  have hG_bot_qe : G_bot = q_e := by rw [hG_bot_eq, hF_bot_one, mul_one]
  have hG_coupled : G = coupledProfileG q_e Da PeInv F := by
    ext η
    rw [coupledProfileG_apply, (hF_sol η).deriv]
    field_simp [hPe.ne', hqDa.ne']
    ring
  have hTW : IsTravellingWaveSystemSol Da PeInv α (travellingWaveSpeed q_e Da) m n F G := by
    intro η
    have hF1 : HasDerivAt F (deriv F η) η := (hF_sol η).deriv ▸ hF_sol η
    have hG1 : HasDerivAt G (deriv G η) η := (hG_sol η).deriv ▸ hG_sol η
    have hF2 : HasDerivAt (deriv F)
        (1 / (PeInv * (q_e + Da)) * (q_e * deriv F η - deriv G η)) η := by
      have hd := ((hF1.const_mul q_e).sub hG1).const_mul (1 / (PeInv * (q_e + Da)))
      convert hd using 1
    refine ⟨hF1, hF2.deriv ▸ hF2, hG1, ?_, ?_⟩
    · rw [hF2.deriv, (hF_sol η).deriv, travellingWaveSpeed_def]
      field_simp [hPe.ne', hqDa.ne']
      ring
    · rw [(hG_sol η).deriv, travellingWaveSpeed_def]
      field_simp [hqDa.ne']
      ring
  rw [hF_top_zero] at hF_lim_top
  rw [hF_bot_one] at hF_lim_bot
  rw [hG_top_zero] at hG_lim_top
  rw [hG_bot_qe] at hG_lim_bot
  rw [hv1_top0] at hF'_lim_top
  rw [hv1_bot0] at hF'_lim_bot
  exact ⟨F, G, hTW, hG_coupled, hF0, fun η ↦ (hin η).1, fun η ↦ (hin η).2.1,
    hF_anti, hG_anti, ⟨hF_lim_bot, hG_lim_bot, hF_lim_top, hG_lim_top, hF'_lim_bot, hF'_lim_top⟩⟩

/-- **Main Existence Theorem (Subsection 3.2, lines 484–563)**: for any reaction exponents
`1 ≤ m ≤ n`, `Da > 0`, `PeInv > 0`, and `α, q_e ∈ (0, 1)` satisfying `\eqref{eq:G_inf}`,
there exists a global heteroclinic solution `F : ℝ → ℝ` of the full second-order travelling-wave
ODE `\eqref{eq:ODE2n}` satisfying `F(0) = 1 / 2`, `0 < F(η) < 1`, `StrictAnti F`, and the
asymptotic boundary conditions `\eqref{eq:BC_F}` (`F(-∞) = 1`, `F(+∞) = 0`, `F'(±∞) = 0`). -/
theorem exists_heteroclinic_secondOrderTravellingWave {Da PeInv α q_e : ℝ}
    (hDa : 0 < Da) (hPe : 0 < PeInv) (hα0 : 0 < α) (hα1 : α < 1)
    (hq0 : 0 < q_e) (hq1 : q_e < 1) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hsips : nonDimSipsRelation α q_e n) :
    ∃ F : ℝ → ℝ,
      IsSecondOrderTravellingWaveSol Da PeInv α q_e m n F ∧
      F 0 = 1 / 2 ∧
      (∀ η : ℝ, F η ∈ Ioo 0 1) ∧
      StrictAnti F ∧
      Tendsto F atBot (𝓝 1) ∧
      Tendsto F atTop (𝓝 0) ∧
      Tendsto (deriv F) atBot (𝓝 0) ∧
      Tendsto (deriv F) atTop (𝓝 0) := by
  have hqDa : q_e + Da ≠ 0 := by linarith
  obtain ⟨F, G, hTW, hG_eq, hF0, hF_Ioo, _, hF_anti, _, hBC⟩ :=
    exists_heteroclinic_travellingWaveSystem hDa hPe hα0 hα1 hq0 hq1 hm hmn hsips
  have hODE2 : IsSecondOrderTravellingWaveSol Da PeInv α q_e m n F := by
    rw [← isTravellingWaveSystemSol_iff_isSecondOrderTravellingWaveSol hqDa m n F]
    rwa [← hG_eq]
  obtain ⟨hF_bot, _, hF_top, _, hF'_bot, hF'_top⟩ := hBC
  exact ⟨F, hODE2, hF0, hF_Ioo, hF_anti, hF_bot, hF_top, hF'_bot, hF'_top⟩

/-- **Non-Dimensional PDE Travelling-Wave Front Existence (`\eqref{eq:Sist_ND}`)**: under the
hypotheses of `exists_heteroclinic_travellingWaveSystem`, there exist profiles `(F, G)` whose
travelling-wave lift `c(x, t) = F(x - x_f - v (t - t_f))`, `q(x, t) = G(x - x_f - v (t - t_f))`
with `v = 1 / (q_e + Da)` solves the non-dimensional column PDE system
`\eqref{eq:c_dim}`–`\eqref{eq:q_dim}` on any spatial domain `(0, L_hat)`. -/
theorem exists_heteroclinic_nonDimPDESol {Da PeInv α q_e : ℝ}
    (hDa : 0 < Da) (hPe : 0 < PeInv) (hα0 : 0 < α) (hα1 : α < 1)
    (hq0 : 0 < q_e) (hq1 : q_e < 1) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hsips : nonDimSipsRelation α q_e n) (x_f t_f L_hat : ℝ) :
    ∃ F G : ℝ → ℝ,
      IsNonDimPDESol Da PeInv α L_hat m n
        (fun x t ↦ F (similarityVar x_f t_f (travellingWaveSpeed q_e Da) x t))
        (fun x t ↦ G (similarityVar x_f t_f (travellingWaveSpeed q_e Da) x t)) ∧
      HasTravellingWaveAsymptotics F G 1 q_e 0 0 := by
  obtain ⟨F, G, hTW, _, _, _, _, _, _, hBC⟩ :=
    exists_heteroclinic_travellingWaveSystem hDa hPe hα0 hα1 hq0 hq1 hm hmn hsips
  exact ⟨F, G, isNonDimPDESol_of_isTravellingWaveSol hTW, hBC⟩

/-- Intended-domain inhabitation check on the laboratory toluene sorption experiment
(`\eqref{values}`, `\eqref{values2}`, `m = n = 1`, `Pe⁻¹ = 0.1`): all physical hypotheses of
`exists_heteroclinic_travellingWaveSystem` are jointly satisfied and yield a strict heteroclinic
travelling-wave pair `(F, G)`. -/
theorem toluene_heteroclinic_travellingWave_exists :
    let φ : ℝ := 0.3357
    let u_in : ℝ := 0.13
    let c_in : ℝ := 2.835
    let ρ_b : ℝ := 377.25
    let k_ad : ℝ := 1.13
    let k_de : ℝ := 2.614e-4
    let q_max : ℝ := 0.358
    let Da := damkohler φ u_in c_in ρ_b q_max k_ad k_de 1 1
    let α := adsorptionRatio k_ad k_de c_in 1
    let q_e := sipsIsotherm q_max (k_ad / k_de) 1 1 c_in / q_max
    ∃ F G : ℝ → ℝ,
      IsTravellingWaveSystemSol Da 0.1 α (travellingWaveSpeed q_e Da) 1 1 F G ∧
      HasTravellingWaveAsymptotics F G 1 q_e 0 0 := by
  dsimp only
  have hDa : 0 < damkohler 0.3357 0.13 2.835 377.25 0.358 1.13 2.614e-4 1 1 :=
    damkohler_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) 1 1
  have hα := adsorptionRatio_mem_Ioo (by norm_num : (0 : ℝ) < 1.13)
    (by norm_num : (0 : ℝ) < 2.614e-4) (by norm_num : (0 : ℝ) < 2.835) 1
  have hq_raw := sipsIsotherm_mem_Ioo (by norm_num : (0 : ℝ) < 0.358)
    (by norm_num : (0 : ℝ) < 1.13 / 2.614e-4) (by norm_num : (0 : ℝ) < 2.835) 1 (le_refl 1)
  have hq0 : 0 < sipsIsotherm 0.358 (1.13 / 2.614e-4) 1 1 2.835 / 0.358 :=
    div_pos hq_raw.1 (by norm_num)
  have hq1 : sipsIsotherm 0.358 (1.13 / 2.614e-4) 1 1 2.835 / 0.358 < 1 :=
    (div_lt_one (by norm_num)).mpr hq_raw.2
  have hsips := nonDimSipsRelation_sipsIsotherm (by norm_num : (0 : ℝ) < 1.13)
    (by norm_num : (0 : ℝ) < 2.614e-4) (by norm_num : (0 : ℝ) < 0.358)
    (by norm_num : (0 : ℝ) < 2.835) 1 (le_refl 1)
  obtain ⟨F, G, hTW, _, _, _, _, _, _, hBC⟩ :=
    exists_heteroclinic_travellingWaveSystem hDa (by norm_num : (0 : ℝ) < 0.1) hα.1 hα.2 hq0 hq1
      (le_refl 1) (le_refl 1) hsips
  exact ⟨F, G, hTW, hBC⟩

end HeteroclinicPersistence

end Papers.arxiv_2507_16404
