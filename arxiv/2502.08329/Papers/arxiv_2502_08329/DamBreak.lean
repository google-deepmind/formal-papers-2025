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

public import Papers.arxiv_2502_08329.LeftWaves
public import Papers.arxiv_2502_08329.ShadowWave

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Dam-Break Wave Structure and Critical Depth Bounds

Formalization of the left-wave reduction and critical-depth cubic analysis in Section 5 of
Dalal Daw, Marko Nedeljkov, and Sanja Ružičić, *Maximal dissipation and shallow water flow -- the
dam-break problem* (`arXiv:2502.08329`): classification of admissible left-hand wave patterns in a
dam-break connection (together with an explicit subcritical $1$-rarefaction counterexample when
$0 < u_l < \sqrt{g h_l}$), and characterization of the admissible $1$-shock interval
$[\tilde{h}, \underline{h}]$ via the cubic polynomial $f(h_0)$.

## Main declarations

* Dam-break connection classification & subcritical counterexample:
  `dam_connection_not_S1R2`, `dam_connection_not_const_of_supercritical`,
  `dam_connection_general_left_wave`, `dam_connection_supercritical_left_S1`,
  `oneRarefactionVelocity_vacuum`, `counterexample_lemma_dam_subcritical_R1`.
* Critical depths & cubic polynomial `maxDepthPoly`:
  `left_le_leftCriticalDepth`, `oneShockSpeed_le_zero_iff`, `oneShockSpeed_leftCriticalDepth`,
  `oneShockSpeed_lt_zero_of_leftCriticalDepth_lt`, `zero_le_oneShockVelocity_iff`,
  `zero_lt_oneShockVelocity_iff`, `oneShockVelocity_eq_zero_iff`, `existsUnique_maxDepthRoot`,
  `maxDepthRoot_gt_left`, `maxDepthPoly_maxDepthRoot`, `maxDepthPoly_le_zero_iff`,
  `oneShockVelocity_maxDepthRoot`, `oneShockVelocity_pos_of_lt_maxDepthRoot`,
  `maxDepthPoly_leftCriticalDepth_lt_zero`, `leftCriticalDepth_lt_maxDepthRoot`,
  `shock_admissible_interval_iff`.

## Source correspondence

Compiled source: `shallow_variable_2.tex` (`arXiv:2502.08329v2`).
* Section 5, Lemma 5.1 (`shallow_variable_2.tex:927-962`):
  `dam_connection_general_left_wave`, `dam_connection_supercritical_left_S1`,
  `oneRarefactionVelocity_vacuum`, `counterexample_lemma_dam_subcritical_R1`.
* Section 5, depth reduction and Eq. (17)–(21) (`shallow_variable_2.tex:964-1075`):
  `oneShockSpeed_le_zero_iff`, `zero_le_oneShockVelocity_iff`,
  `existsUnique_maxDepthRoot`, `maxDepthPoly_leftCriticalDepth_lt_zero`,
  `leftCriticalDepth_lt_maxDepthRoot`, `shock_admissible_interval_iff`.
-/

public section
noncomputable section

namespace Papers.arxiv_2502_08329

open PDE.ShallowWater Filter MeasureTheory Set Topology

/-! ### 1. Dam-break wave structure and subcritical counterexample -/

section DamConnectionStructure

private lemma not_isNonposTwoShock {g : ℝ} {Vₗ V₀ : Fin 2 → ℝ}
    (hg : 0 < g) (huₗ : 0 ≤ Vₗ 1) :
    ¬ (IsTwoShock g Vₗ V₀ ∧ twoShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) ≤ 0) := by
  rintro ⟨⟨hh₀, hh, _⟩, hle⟩
  linarith [twoShockSpeed_pos hg (hh₀.trans hh) hh₀ huₗ]

private lemma not_isNonposTwoRarefaction {g : ℝ} {Vₗ V₀ : Fin 2 → ℝ}
    (hg : 0 < g) (huₗ : 0 ≤ Vₗ 1) :
    ¬ (IsTwoRarefaction g Vₗ V₀ ∧ swEigenvalues g V₀ 1 ≤ 0) := by
  rintro ⟨⟨hhₗ, hh, hu₀⟩, hchar₂⟩
  rw [twoRarefactionVelocity_def] at hu₀
  rw [swEigenvalues_one, waveSpeed_def] at hchar₂
  have hh₀ : 0 < V₀ 0 := hhₗ.trans hh
  have hsqrt_lt : Real.sqrt (g * Vₗ 0) < Real.sqrt (g * V₀ 0) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hsqrt_nonneg : 0 ≤ Real.sqrt (g * V₀ 0) := Real.sqrt_nonneg _
  linarith

private lemma not_isNonposOneRarefactionTwoRarefaction {g : ℝ} {Vₗ V₀ : Fin 2 → ℝ}
    (hg : 0 < g) (huₗ : 0 ≤ Vₗ 1) :
    ¬ ∃ Vm : Fin 2 → ℝ,
      IsOneRarefaction g Vₗ Vm ∧ swEigenvalues g Vm 0 ≤ 0 ∧
      IsTwoRarefaction g Vm V₀ ∧ swEigenvalues g V₀ 1 ≤ 0 ∧
      swEigenvalues g Vm 1 ≤ swEigenvalues g V₀ 1 := by
  rintro ⟨Vm, ⟨hhm_pos, hhm_lt_l, hum⟩, _, ⟨_, hhm_lt_0, hu₀⟩, hchar₂, _⟩
  rw [oneRarefactionVelocity_def] at hum
  rw [twoRarefactionVelocity_def] at hu₀
  rw [swEigenvalues_one, waveSpeed_def] at hchar₂
  have hh₀ : 0 < V₀ 0 := hhm_pos.trans hhm_lt_0
  have hlt₁ : Real.sqrt (g * Vm 0) < Real.sqrt (g * Vₗ 0) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hlt₂ : Real.sqrt (g * Vm 0) < Real.sqrt (g * V₀ 0) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hsqrt_nonneg : 0 ≤ Real.sqrt (g * V₀ 0) := Real.sqrt_nonneg _
  linarith

lemma not_isNonposOneRarefactionTwoShock {g : ℝ} {Vₗ V₀ : Fin 2 → ℝ}
    (hg : 0 < g) (huₗ : 0 ≤ Vₗ 1) :
    ¬ ∃ Vm : Fin 2 → ℝ,
      IsOneRarefaction g Vₗ Vm ∧ swEigenvalues g Vm 0 ≤ 0 ∧
      IsTwoShock g Vm V₀ ∧ twoShockSpeed g (Vm 0) (Vm 1) (V₀ 0) ≤ 0 ∧
      swEigenvalues g Vm 0 ≤ twoShockSpeed g (Vm 0) (Vm 1) (V₀ 0) := by
  rintro ⟨Vm, ⟨hhm_pos, hhm_lt_l, hum⟩, _, ⟨hh0_pos, hhm_gt_0, _⟩, hc2_nonpos, _⟩
  rw [oneRarefactionVelocity_def] at hum
  have hlt : Real.sqrt (g * Vm 0) < Real.sqrt (g * Vₗ 0) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hum_nonneg : 0 ≤ Vm 1 := by linarith
  linarith [twoShockSpeed_pos hg (hh0_pos.trans hhm_gt_0) hh0_pos hum_nonneg]

private lemma not_isNonposOneRarefaction_of_supercritical {g : ℝ} {Vₗ V₀ : Fin 2 → ℝ}
    (hg : 0 < g) (hsup : Real.sqrt (g * Vₗ 0) ≤ Vₗ 1) :
    ¬ (IsOneRarefaction g Vₗ V₀ ∧ swEigenvalues g V₀ 0 ≤ 0) := by
  rintro ⟨⟨hh₀, hh_lt, hu₀⟩, hchar₁⟩
  rw [oneRarefactionVelocity_def] at hu₀
  rw [swEigenvalues_zero, waveSpeed_def] at hchar₁
  have hsqrt_lt : Real.sqrt (g * V₀ 0) < Real.sqrt (g * Vₗ 0) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  linarith

/-- Any composite left wave $S_1 + R_2$ produces $V_0 0 > 0$ and $V_0 1 < 0$, which cannot match
a non-negative discharge right vacuum connection across a stationary shadow wave. -/
theorem dam_connection_not_S1R2 {g b₀ b₁ : ℝ} {Vₗ V₀ V₁ : Fin 2 → ℝ}
    (hg : 0 < g)
    (hSR : ∃ Vm : Fin 2 → ℝ,
      IsOneShock g Vₗ Vm ∧ oneShockSpeed g (Vₗ 0) (Vₗ 1) (Vm 0) ≤ 0 ∧
      IsTwoRarefaction g Vm V₀ ∧ swEigenvalues g V₀ 1 ≤ 0 ∧
      swEigenvalues g Vm 1 ≤ swEigenvalues g V₀ 1)
    (hRH : ∃ χ : ℝ, IsStationaryShadowWaveRH g b₀ b₁ V₀ V₁ χ)
    (hvac : IsRightVacuumConnection g V₁) : False := by
  rcases hSR with ⟨Vm, ⟨_, hhl_m, _⟩, _, ⟨hhm_pos, hhm_0, _⟩, hchar₂, _⟩
  rcases hRH with ⟨χ, _, hmass, _⟩
  have hh₀_pos : 0 < V₀ 0 := hhm_pos.trans hhm_0
  have hspeed_pos : 0 < Real.sqrt (g * V₀ 0) := Real.sqrt_pos.mpr (mul_pos hg hh₀_pos)
  rw [swEigenvalues_one, waveSpeed_def] at hchar₂
  have hu₀_neg : V₀ 1 < 0 := by linarith
  have hq₀_neg : V₀ 0 * V₀ 1 < 0 := mul_neg_of_pos_of_neg hh₀_pos hu₀_neg
  have hq₁_nonneg : 0 ≤ V₁ 0 * V₁ 1 := by
    rcases hvac with rfl | ⟨h1, h2, _⟩
    · simp
    · exact mul_nonneg h1.le h2.le
  linarith

/-- Any composite shock $S_1 + S_2$ with $c_2 \le 0$ produces $V_0 0 > 0$ and
$V_0 1 < -\sqrt{g V_0 0} < 0$, which cannot match a non-negative discharge right vacuum connection
across a stationary shadow wave. -/
theorem dam_connection_not_S1S2 {g b₀ b₁ : ℝ} {Vₗ V₀ V₁ : Fin 2 → ℝ}
    (hg : 0 < g)
    (hSS : ∃ Vm : Fin 2 → ℝ,
      IsOneShock g Vₗ Vm ∧ oneShockSpeed g (Vₗ 0) (Vₗ 1) (Vm 0) ≤ 0 ∧
      IsTwoShock g Vm V₀ ∧ twoShockSpeed g (Vm 0) (Vm 1) (V₀ 0) ≤ 0 ∧
      oneShockSpeed g (Vₗ 0) (Vₗ 1) (Vm 0) ≤ twoShockSpeed g (Vm 0) (Vm 1) (V₀ 0))
    (hRH : ∃ χ : ℝ, IsStationaryShadowWaveRH g b₀ b₁ V₀ V₁ χ)
    (hvac : IsRightVacuumConnection g V₁) : False := by
  rcases hSS with ⟨Vm, _, _, ⟨hh0_pos, hh0_lt_m, hu0_eq⟩, hc2_nonpos, _⟩
  have hhm_pos : 0 < Vm 0 := hh0_pos.trans hh0_lt_m
  rw [twoShockVelocity_def] at hu0_eq
  rw [twoShockSpeed_def] at hc2_nonpos
  have hfac1 : Real.sqrt (g / 2 * (1 / V₀ 0 + 1 / Vm 0)) * (Vm 0 - V₀ 0) =
      Real.sqrt (g * (V₀ 0 + Vm 0) / (2 * V₀ 0 * Vm 0)) * (Vm 0 - V₀ 0) := by
    congr 2; field_simp [hh0_pos.ne', hhm_pos.ne']; ring
  have hfac2 : Real.sqrt (g * (V₀ 0 + Vm 0) * V₀ 0 / (2 * Vm 0)) =
      Real.sqrt (g * (V₀ 0 + Vm 0) / (2 * V₀ 0 * Vm 0)) * V₀ 0 := by
    calc Real.sqrt (g * (V₀ 0 + Vm 0) * V₀ 0 / (2 * Vm 0))
        = Real.sqrt ((g * (V₀ 0 + Vm 0) / (2 * V₀ 0 * Vm 0)) * V₀ 0 ^ 2) := by
          congr 1; field_simp [hh0_pos.ne', hhm_pos.ne']
      _ = Real.sqrt (g * (V₀ 0 + Vm 0) / (2 * V₀ 0 * Vm 0)) * V₀ 0 := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hh0_pos.le]
  have hsum : Real.sqrt (g / 2 * (1 / V₀ 0 + 1 / Vm 0)) * (Vm 0 - V₀ 0) +
      Real.sqrt (g * (V₀ 0 + Vm 0) * V₀ 0 / (2 * Vm 0)) =
      Real.sqrt (g * Vm 0 * (V₀ 0 + Vm 0) / (2 * V₀ 0)) := by
    calc Real.sqrt (g / 2 * (1 / V₀ 0 + 1 / Vm 0)) * (Vm 0 - V₀ 0) +
          Real.sqrt (g * (V₀ 0 + Vm 0) * V₀ 0 / (2 * Vm 0))
        = Real.sqrt (g * (V₀ 0 + Vm 0) / (2 * V₀ 0 * Vm 0)) * Vm 0 := by
          rw [hfac1, hfac2]; ring
      _ = Real.sqrt ((g * (V₀ 0 + Vm 0) / (2 * V₀ 0 * Vm 0)) * Vm 0 ^ 2) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hhm_pos.le]
      _ = Real.sqrt (g * Vm 0 * (V₀ 0 + Vm 0) / (2 * V₀ 0)) := by
          congr 1; field_simp [hh0_pos.ne', hhm_pos.ne']
  have hcmp : Real.sqrt (g * V₀ 0) < Real.sqrt (g * Vm 0 * (V₀ 0 + Vm 0) / (2 * V₀ 0)) := by
    refine Real.sqrt_lt_sqrt (mul_pos hg hh0_pos).le ?_
    have hsub : g * Vm 0 * (V₀ 0 + Vm 0) / (2 * V₀ 0) - g * V₀ 0 =
        g * ((Vm 0 - V₀ 0) * (Vm 0 + 2 * V₀ 0)) / (2 * V₀ 0) := by
      field_simp [hh0_pos.ne']; ring
    have hpos : 0 < g * ((Vm 0 - V₀ 0) * (Vm 0 + 2 * V₀ 0)) / (2 * V₀ 0) :=
      div_pos (mul_pos hg (mul_pos (sub_pos.mpr hh0_lt_m) (by linarith))) (by linarith)
    linarith
  have hu₀_neg : V₀ 1 < 0 := by
    have : 0 ≤ Real.sqrt (g * V₀ 0) := Real.sqrt_nonneg _
    linarith
  rcases hRH with ⟨χ, _, hmass, _⟩
  have hq₀_neg : V₀ 0 * V₀ 1 < 0 := mul_neg_of_pos_of_neg hh0_pos hu₀_neg
  have hq₁_nonneg : 0 ≤ V₁ 0 * V₁ 1 := by
    rcases hvac with rfl | ⟨h1, h2, _⟩
    · simp
    · exact mul_nonneg h1.le h2.le
  linarith

/-- Under supercritical inflow $\sqrt{g h_l} \le u_l$ across an upward bed step $b_0 < b_1$,
the constant left state $V_0 = V_l$ cannot form a stationary shadow-wave connection to vacuum. -/
theorem dam_connection_not_const_of_supercritical {g b₀ b₁ : ℝ} {Vₗ V₁ : Fin 2 → ℝ}
    (hg : 0 < g) (hhₗ : 0 < Vₗ 0) (hsup : Real.sqrt (g * Vₗ 0) ≤ Vₗ 1) (hb : b₀ < b₁)
    (hRH : ∃ χ : ℝ, IsStationaryShadowWaveRH g b₀ b₁ Vₗ V₁ χ)
    (hadm : IsJumpEntropyAdmissible b₀ b₁ Vₗ V₁)
    (hvac : IsRightVacuumConnection g V₁) : False := by
  have huₗ_pos : 0 < Vₗ 1 := (Real.sqrt_pos.mpr (mul_pos hg hhₗ)).trans_le hsup
  rcases hRH with ⟨χ, hχ_nonneg, hmass, hmom⟩
  rcases hvac with rfl | ⟨hh₁_pos, _, _⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero]
      at hmass
    rcases (mul_eq_zero.mp hmass.symm) with h | h <;> linarith
  · have hle : V₁ 0 ≤ Vₗ 0 - (b₁ - b₀) := by
      rw [isJumpEntropyAdmissible_iff] at hadm
      linarith
    have hb₁ : b₁ - b₀ < Vₗ 0 := by linarith
    have hb₀ : 0 < b₁ - b₀ := sub_pos.mpr hb
    have hV_eq : Vₗ = ![Vₗ 0, Vₗ 1] := by ext i; fin_cases i <;> rfl
    have hV₁_eq : V₁ = ![V₁ 0, Vₗ 0 * Vₗ 1 / V₁ 0] := by
      ext i; fin_cases i
      · rfl
      · exact eq_div_of_mul_eq hh₁_pos.ne' (by simpa [mul_comm] using hmass)
    have hex : b₁ - b₀ ≤ (Vₗ 0 / 2) * (3 - Real.sqrt (1 + 8 * froudeSq g (Vₗ 0) (Vₗ 1))) := by
      refine ((exists_admissible_shadowWave_iff hg hb₀ hb₁ huₗ_pos).1 ?_).1
      refine ⟨V₁ 0, hh₁_pos, χ, hχ_nonneg, ?_, ?_⟩
      · simpa [← hV_eq, ← hV₁_eq] using ⟨hχ_nonneg, hmass, hmom⟩
      · simpa [← hV_eq, ← hV₁_eq] using hadm
    have hy_lt : froudeSq g (Vₗ 0) (Vₗ 1) < 1 :=
      froudeSq_lt_one_of_exist hg hb₀ hb₁ huₗ_pos hex
    have hy_ge : 1 ≤ froudeSq g (Vₗ 0) (Vₗ 1) := by
      rw [froudeSq_def, le_div_iff₀ (mul_pos hg hhₗ)]
      have hsq : Real.sqrt (g * Vₗ 0) ^ 2 ≤ Vₗ 1 ^ 2 :=
        (sq_le_sq₀ (Real.sqrt_nonneg _) huₗ_pos.le).mpr hsup
      rw [Real.sq_sqrt (mul_pos hg hhₗ).le] at hsq
      linarith
    linarith

/-- Unconditional Lemma 5.1 classification for any non-negative inflow $u_l \ge 0$ across an
upward bed step $b_0 < b_1$: any dam-break connection `(V₀, V₁)` has a left wave that is either a
non-positive-speed $1$-shock $S_1$, or (necessarily in the subcritical regime
$u_l < \sqrt{g h_l}$) a constant state $V_0 = V_l$ or a non-positive-speed $1$-rarefaction $R_1$,
with $u_0 \ge 0$, and when $V_1 0 > 0$ connects on the right via $R_1$ to vacuum. -/
theorem dam_connection_general_left_wave {g b₀ b₁ : ℝ} {Vₗ V₀ V₁ : Fin 2 → ℝ}
    (hg : 0 < g) (hhₗ : 0 < Vₗ 0) (huₗ : 0 ≤ Vₗ 1) (hb : b₀ < b₁)
    (hconn : IsDamConnection g b₀ b₁ Vₗ V₀ V₁) :
    ((V₀ = Vₗ ∧ Vₗ 1 < Real.sqrt (g * Vₗ 0)) ∨
        (IsOneShock g Vₗ V₀ ∧ oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) ≤ 0) ∨
        (IsOneRarefaction g Vₗ V₀ ∧ swEigenvalues g V₀ 0 ≤ 0 ∧
          Vₗ 1 < Real.sqrt (g * Vₗ 0))) ∧
      0 ≤ V₀ 1 ∧ (0 < V₁ 0 → IsPosOneRarefactionVacuum g V₁) := by
  rcases hconn with ⟨hleft, hRH, hadm, hvac⟩
  have hleft_cases :
      ((V₀ = Vₗ ∧ Vₗ 1 < Real.sqrt (g * Vₗ 0)) ∨
        (IsOneShock g Vₗ V₀ ∧ oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) ≤ 0) ∨
        (IsOneRarefaction g Vₗ V₀ ∧ swEigenvalues g V₀ 0 ≤ 0 ∧
          Vₗ 1 < Real.sqrt (g * Vₗ 0))) ∧ 0 < V₀ 0 := by
    rw [isLeftWavePattern_iff] at hleft
    rcases hleft with rfl | hS | hS2 | hR1 | hR2 | hSR | hRR | hSS | hRS
    · refine ⟨Or.inl ⟨rfl, lt_of_not_ge fun hsup ↦ ?_⟩, hhₗ⟩
      exact dam_connection_not_const_of_supercritical hg hhₗ hsup hb hRH hadm hvac
    · exact ⟨Or.inr (Or.inl hS), hhₗ.trans hS.1.2.1⟩
    · exact absurd hS2 (not_isNonposTwoShock hg huₗ)
    · refine ⟨Or.inr (Or.inr ⟨hR1.1, hR1.2, lt_of_not_ge fun hsup ↦ ?_⟩), hR1.1.1⟩
      exact not_isNonposOneRarefaction_of_supercritical hg hsup hR1
    · exact absurd hR2 (not_isNonposTwoRarefaction hg huₗ)
    · exact False.elim (dam_connection_not_S1R2 hg hSR hRH hvac)
    · exact absurd hRR (not_isNonposOneRarefactionTwoRarefaction hg huₗ)
    · exact False.elim (dam_connection_not_S1S2 hg hSS hRH hvac)
    · exact absurd hRS (not_isNonposOneRarefactionTwoShock hg huₗ)
  rcases hRH with ⟨_, _, hmass, _⟩
  have hq₀_nonneg : 0 ≤ V₀ 0 * V₀ 1 := by
    rw [← hmass]
    rcases hvac with rfl | ⟨h1, h2, _⟩
    · simp
    · exact mul_nonneg h1.le h2.le
  have hu₀_nonneg : 0 ≤ V₀ 1 := nonneg_of_mul_nonneg_right hq₀_nonneg hleft_cases.2
  refine ⟨hleft_cases.1, hu₀_nonneg, fun h1 ↦ ?_⟩
  rcases hvac with rfl | hR1vac
  · simp at h1
  · exact hR1vac

/-- Under supercritical inflow $\sqrt{g h_l} \le u_l$ across an upward bed step $b_0 < b_1$, any
dam-break connection `(V₀, V₁)` consists of a non-positive-speed $1$-shock $S_1$ on the left with
$u_0 \ge 0$, and when $V_1 0 > 0$ connects on the right via $R_1$ to vacuum. -/
theorem dam_connection_supercritical_left_S1 {g b₀ b₁ : ℝ} {Vₗ V₀ V₁ : Fin 2 → ℝ}
    (hg : 0 < g) (hhₗ : 0 < Vₗ 0) (hsup : Real.sqrt (g * Vₗ 0) ≤ Vₗ 1) (hb : b₀ < b₁)
    (hconn : IsDamConnection g b₀ b₁ Vₗ V₀ V₁) :
    IsOneShock g Vₗ V₀ ∧ oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) ≤ 0 ∧ 0 ≤ V₀ 1 ∧
      (0 < V₁ 0 → IsPosOneRarefactionVacuum g V₁) := by
  rcases hconn with ⟨hleft, hRH, hadm, hvac⟩
  have huₗ_nonneg : 0 ≤ Vₗ 1 := (Real.sqrt_nonneg _).trans hsup
  have hS1 : IsOneShock g Vₗ V₀ ∧ oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) ≤ 0 := by
    rw [isLeftWavePattern_iff] at hleft
    rcases hleft with rfl | hS | hS2 | hR1 | hR2 | hSR | hRR | hSS | hRS
    · exact absurd hRH (fun h ↦
        dam_connection_not_const_of_supercritical hg hhₗ hsup hb h hadm hvac)
    · exact hS
    · exact absurd hS2 (not_isNonposTwoShock hg huₗ_nonneg)
    · exact absurd hR1 (not_isNonposOneRarefaction_of_supercritical hg hsup)
    · exact absurd hR2 (not_isNonposTwoRarefaction hg huₗ_nonneg)
    · exact False.elim (dam_connection_not_S1R2 hg hSR hRH hvac)
    · exact absurd hRR (not_isNonposOneRarefactionTwoRarefaction hg huₗ_nonneg)
    · exact False.elim (dam_connection_not_S1S2 hg hSS hRH hvac)
    · exact absurd hRS (not_isNonposOneRarefactionTwoShock hg huₗ_nonneg)
  have hh₀_pos : 0 < V₀ 0 := hhₗ.trans hS1.1.2.1
  rcases hRH with ⟨_, _, hmass, _⟩
  have hq₀_nonneg : 0 ≤ V₀ 0 * V₀ 1 := by
    rw [← hmass]
    rcases hvac with rfl | ⟨h1, h2, _⟩
    · simp
    · exact mul_nonneg h1.le h2.le
  have hu₀_nonneg : 0 ≤ V₀ 1 := nonneg_of_mul_nonneg_right hq₀_nonneg hh₀_pos
  refine ⟨hS1.1, hS1.2, hu₀_nonneg, fun h1 ↦ ?_⟩
  rcases hvac with rfl | hR1vac
  · simp at h1
  · exact hR1vac

/-- Along the right-going $1$-rarefaction curve $R_1$, the dry vacuum limit state $h = 0$ is
reached at velocity $u_m = u_1 + 2\sqrt{g h_1}$. -/
theorem oneRarefactionVelocity_vacuum (g h₁ u₁ : ℝ) :
    oneRarefactionVelocity g h₁ u₁ 0 = u₁ + 2 * Real.sqrt (g * h₁) := by
  simp [oneRarefactionVelocity_def]

/-- Subcritical counterexample to unrestricted left-$S_1$ necessity in dam-break connections:
for $g = 1$, $b_0 = 1$, $b_1 = 14$, and $V_l = (1089/64, 1/4)$, the states $V_0 = (16, 1/2)$ and
$V_1 = (3, 8/3)$ form an admissible dam-break connection whose left wave is a strictly
negative-speed $1$-rarefaction $R_1$ ($\lambda_1(V_0) = -7/2 < 0$) and whose right wave is a
strictly positive-speed $1$-rarefaction to vacuum ($\lambda_1(V_1) > 0$), with $V_0$ not on $S_1$
and $V_0 \neq V_l$. -/
theorem counterexample_lemma_dam_subcritical_R1 :
    let g : ℝ := 1
    let b₀ : ℝ := 1
    let b₁ : ℝ := 14
    let Vₗ : Fin 2 → ℝ := ![1089 / 64, 1 / 4]
    let V₀ : Fin 2 → ℝ := ![16, 1 / 2]
    let V₁ : Fin 2 → ℝ := ![3, 8 / 3]
    0 < g ∧ 0 < Vₗ 0 ∧ 0 < Vₗ 1 ∧ 0 < b₀ ∧ b₀ < b₁ ∧
      IsDamConnection g b₀ b₁ Vₗ V₀ V₁ ∧
      IsNegOneRarefaction g Vₗ V₀ ∧
      0 < swEigenvalues g V₁ 0 ∧
      ¬ IsOneShock g Vₗ V₀ ∧ V₀ ≠ Vₗ := by
  dsimp only
  have hleftR1 : IsNegOneRarefaction 1 ![1089 / 64, 1 / 4] ![16, 1 / 2] := by
    rw [isNegOneRarefaction_iff_threshold (by norm_num) (by norm_num) (by norm_num)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      oneRarefactionVelocity_def, Real.sqrt_one, one_mul]
    have hsqrt1 : Real.sqrt (1089 / 64) = 33 / 8 := by
      rw [show (1089 / 64 : ℝ) = (33 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt2 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    refine ⟨?_, by norm_num, ?_⟩
    · rw [hsqrt1]; norm_num
    · rw [hsqrt1, hsqrt2]; norm_num
  have hright_eig : 0 < swEigenvalues 1 ![3, 8 / 3] 0 := by
    simp only [swEigenvalues_zero, waveSpeed_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_mul]
    have hlt : Real.sqrt 3 < 8 / 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8 / 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hconn : IsDamConnection 1 1 14 ![1089 / 64, 1 / 4] ![16, 1 / 2] ![3, 8 / 3] := by
    rw [isDamConnection_iff]
    refine ⟨?_, ⟨49 / 6, ?_⟩, ?_, ?_⟩
    · rw [isLeftWavePattern_iff]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hleftR1.1, hleftR1.2.le⟩)))
    · rw [isStationaryShadowWaveRH_iff]
      norm_num
    · rw [isJumpEntropyAdmissible_iff]
      norm_num
    · rw [isRightVacuumConnection_iff, isPosOneRarefactionVacuum_iff]
      exact Or.inr ⟨by norm_num, by norm_num, hright_eig.le⟩
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hconn, hleftR1, hright_eig, ?_, ?_⟩
  · intro hS
    have hlt : (1089 / 64 : ℝ) < 16 := hS.2.1
    norm_num at hlt
  · intro heq
    have h0 := congr_fun heq 0
    norm_num at h0

end DamConnectionStructure

/-! ### 2. Critical depth bounds and the cubic depth polynomial `maxDepthPoly` -/

section CriticalDepthsAndCubic

/-- The lower shock-speed threshold satisfies $h_l \le \tilde{h}$. -/
theorem left_le_leftCriticalDepth {g hₗ uₗ : ℝ} (hhₗ : 0 < hₗ) :
    hₗ ≤ leftCriticalDepth g hₗ uₗ := by
  rw [leftCriticalDepth_def]
  dsimp only
  split_ifs with hz
  · have h9 : (3 : ℝ) < Real.sqrt (1 + 8 * froudeSq g hₗ uₗ) := by
      have hsq : (3 : ℝ) ^ 2 < 1 + 8 * froudeSq g hₗ uₗ := by linarith
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) hsq
    nlinarith
  · exact le_rfl

/-- For $g > 0$, $h_l > 0$, $u_l \ge 0$, and $h_0 \ge h_l$, the $1$-shock speed is non-positive if
and only if $\tilde{h} \le h_0$. -/
theorem oneShockSpeed_le_zero_iff {g hₗ uₗ h₀ : ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) (huₗ : 0 ≤ uₗ) (hh₀ : hₗ ≤ h₀) :
    oneShockSpeed g hₗ uₗ h₀ ≤ 0 ↔ leftCriticalDepth g hₗ uₗ ≤ h₀ := by
  have harg : 0 ≤ 1 + 8 * froudeSq g hₗ uₗ := by rw [froudeSq_def]; positivity
  have hspd_eq : ∀ h ≥ hₗ,
      oneShockSpeed g hₗ uₗ h ≤ 0 ↔
        (hₗ / 2) * (Real.sqrt (1 + 8 * froudeSq g hₗ uₗ) - 1) ≤ h := by
    intro h hh
    have hh_pos : 0 < h := hhₗ.trans_le hh
    have hrad : 0 ≤ g * (h + hₗ) * h / (2 * hₗ) := by positivity
    rw [oneShockSpeed_def, sub_nonpos]
    constructor
    · intro hle
      have hsq : uₗ ^ 2 ≤ g * (h + hₗ) * h / (2 * hₗ) := by
        nlinarith [Real.sq_sqrt hrad, Real.sqrt_nonneg (g * (h + hₗ) * h / (2 * hₗ))]
      have hquad : 1 + 8 * froudeSq g hₗ uₗ ≤ (2 * (h / hₗ) + 1) ^ 2 := by
        rw [froudeSq_def]
        have hmul : 2 * hₗ * uₗ ^ 2 ≤ g * (h + hₗ) * h := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * hₗ)).1 hsq
          linarith
        have hdiv : (2 * hₗ * uₗ ^ 2) / (g * hₗ ^ 2) ≤ (g * (h + hₗ) * h) / (g * hₗ ^ 2) :=
          div_le_div_of_nonneg_right hmul (by positivity)
        have hlhs : 1 + 8 * (uₗ ^ 2 / (g * hₗ)) =
            1 + 4 * ((2 * hₗ * uₗ ^ 2) / (g * hₗ ^ 2)) := by
          field_simp; ring
        have hrhs : (2 * (h / hₗ) + 1) ^ 2 =
            1 + 4 * ((g * (h + hₗ) * h) / (g * hₗ ^ 2)) := by
          field_simp; ring
        linarith
      have hsqrt_le : Real.sqrt (1 + 8 * froudeSq g hₗ uₗ) ≤ 2 * (h / hₗ) + 1 := by
        have h1 := Real.sqrt_le_sqrt hquad
        rwa [Real.sqrt_sq (by positivity : 0 ≤ 2 * (h / hₗ) + 1)] at h1
      have hmul2 : hₗ * (Real.sqrt (1 + 8 * froudeSq g hₗ uₗ) - 1) ≤ hₗ * (2 * (h / hₗ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hhₗ.le
      have hrhs2 : hₗ * (2 * (h / hₗ)) = 2 * h := by field_simp
      linarith
    · intro hge
      have hmul2 : hₗ * (Real.sqrt (1 + 8 * froudeSq g hₗ uₗ) - 1) ≤ 2 * h := by linarith
      have hdiv2 : Real.sqrt (1 + 8 * froudeSq g hₗ uₗ) - 1 ≤ 2 * (h / hₗ) := by
        have := (le_div_iff₀' hhₗ).2 hmul2
        convert this using 1
        field_simp
      have hsqrt_le : Real.sqrt (1 + 8 * froudeSq g hₗ uₗ) ≤ 2 * (h / hₗ) + 1 := by linarith
      have hquad : 1 + 8 * froudeSq g hₗ uₗ ≤ (2 * (h / hₗ) + 1) ^ 2 := by
        nlinarith [Real.sq_sqrt harg, Real.sqrt_nonneg (1 + 8 * froudeSq g hₗ uₗ)]
      rw [froudeSq_def] at hquad
      have hlhs : 1 + 8 * (uₗ ^ 2 / (g * hₗ)) =
          1 + 4 * ((2 * hₗ * uₗ ^ 2) / (g * hₗ ^ 2)) := by
        field_simp; ring
      have hrhs : (2 * (h / hₗ) + 1) ^ 2 =
          1 + 4 * ((g * (h + hₗ) * h) / (g * hₗ ^ 2)) := by
        field_simp; ring
      have hdiv : (2 * hₗ * uₗ ^ 2) / (g * hₗ ^ 2) ≤ (g * (h + hₗ) * h) / (g * hₗ ^ 2) := by
        linarith
      have hmul : 2 * hₗ * uₗ ^ 2 ≤ g * (h + hₗ) * h :=
        (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < g * hₗ ^ 2)).1 hdiv
      have hsq : uₗ ^ 2 ≤ g * (h + hₗ) * h / (2 * hₗ) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * hₗ)]
        linarith
      have h1 : Real.sqrt (uₗ ^ 2) ≤ Real.sqrt (g * (h + hₗ) * h / (2 * hₗ)) :=
        Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq huₗ] at h1
  rw [leftCriticalDepth_def]
  dsimp only
  split_ifs with hz
  · convert hspd_eq h₀ hh₀ using 2
    ring
  · have hthr_le : (hₗ / 2) * (Real.sqrt (1 + 8 * froudeSq g hₗ uₗ) - 1) ≤ hₗ := by
      have hsq : 1 + 8 * froudeSq g hₗ uₗ ≤ (3 : ℝ) ^ 2 := by linarith
      have hsqrt := (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by norm_num))
      nlinarith
    exact ⟨fun _ ↦ hh₀, fun hh ↦ (hspd_eq h₀ hh₀).2 (hthr_le.trans hh)⟩

/-- At $\tilde{h}$, the $1$-shock speed satisfies $c_1(\tilde{h}) \le 0$ (with equality when
$z > 1$). -/
theorem oneShockSpeed_leftCriticalDepth {g hₗ uₗ : ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) (huₗ : 0 ≤ uₗ) :
    oneShockSpeed g hₗ uₗ (leftCriticalDepth g hₗ uₗ) ≤ 0 ∧
      (1 < froudeSq g hₗ uₗ → oneShockSpeed g hₗ uₗ (leftCriticalDepth g hₗ uₗ) = 0) := by
  have hle : oneShockSpeed g hₗ uₗ (leftCriticalDepth g hₗ uₗ) ≤ 0 :=
    (oneShockSpeed_le_zero_iff hg hhₗ huₗ (left_le_leftCriticalDepth hhₗ)).2 le_rfl
  refine ⟨hle, fun hz ↦ ?_⟩
  have hthr_eq : leftCriticalDepth g hₗ uₗ =
      (1 / 2) * hₗ * (Real.sqrt (1 + 8 * froudeSq g hₗ uₗ) - 1) := by
    rw [leftCriticalDepth_def]
    dsimp only
    split_ifs
    rfl
  have hlt : hₗ < leftCriticalDepth g hₗ uₗ := by
    rw [hthr_eq]
    have hsq : (3 : ℝ) ^ 2 < 1 + 8 * froudeSq g hₗ uₗ := by linarith
    have hsqrt : 3 < Real.sqrt (1 + 8 * froudeSq g hₗ uₗ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) hsq
    nlinarith
  by_contra hne
  have hneg : oneShockSpeed g hₗ uₗ (leftCriticalDepth g hₗ uₗ) < 0 := lt_of_le_of_ne hle hne
  have hgt := (oneShockSpeed_lt_zero_iff hg hhₗ huₗ hlt).1 hneg
  rw [hthr_eq] at hgt
  linarith

/-- Strictly above $\tilde{h}$, the $1$-shock speed is strictly negative: $c_1(h_0) < 0$. -/
theorem oneShockSpeed_lt_zero_of_leftCriticalDepth_lt {g hₗ uₗ h₀ : ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) (huₗ : 0 ≤ uₗ) (hlt : leftCriticalDepth g hₗ uₗ < h₀) :
    oneShockSpeed g hₗ uₗ h₀ < 0 := by
  have hh_lt : hₗ < h₀ := (left_le_leftCriticalDepth hhₗ).trans_lt hlt
  refine (oneShockSpeed_lt_zero_iff hg hhₗ huₗ hh_lt).2 ?_
  rw [leftCriticalDepth_def] at hlt
  dsimp only at hlt
  split_ifs at hlt with hz
  · linarith
  · have hsq : 1 + 8 * froudeSq g hₗ uₗ ≤ (3 : ℝ) ^ 2 := by linarith
    have hsqrt := (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by norm_num))
    nlinarith

private lemma maxDepthPoly_factor_identity {g hₗ uₗ h₀ : ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) (hh₀ : 0 < h₀) :
    maxDepthPoly g hₗ uₗ h₀ =
      (2 / g * h₀ * hₗ) *
        (g / 2 * (1 / h₀ + 1 / hₗ) * (h₀ - hₗ) ^ 2 - uₗ ^ 2) := by
  rw [maxDepthPoly_def]
  field_simp [hg.ne', hhₗ.ne', hh₀.ne']
  ring

/-- For $g > 0$, $h_l > 0$, $u_l > 0$, and $h_0 \ge h_l$, the post-shock velocity $u_0(h_0)$ is
non-negative if and only if $f(h_0) \le 0$. -/
theorem zero_le_oneShockVelocity_iff {g hₗ uₗ h₀ : ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ) (hh₀ : hₗ ≤ h₀) :
    0 ≤ oneShockVelocity g hₗ uₗ h₀ ↔ maxDepthPoly g hₗ uₗ h₀ ≤ 0 := by
  have hh₀_pos : 0 < h₀ := hhₗ.trans_le hh₀
  have hfac_pos : 0 < 2 / g * h₀ * hₗ := by positivity
  have hrad : 0 ≤ g / 2 * (1 / h₀ + 1 / hₗ) := by positivity
  have hmul_nonneg : 0 ≤ Real.sqrt (g / 2 * (1 / h₀ + 1 / hₗ)) * (h₀ - hₗ) :=
    mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hh₀)
  have hmul_iff : ∀ x : ℝ,
      x ≤ 0 ↔ (2 / g * h₀ * hₗ) * x ≤ 0 := fun x ↦
    ⟨fun h ↦ mul_nonpos_of_nonneg_of_nonpos hfac_pos.le h,
      fun h ↦ nonpos_of_mul_nonpos_right h hfac_pos⟩
  rw [oneShockVelocity_def, sub_nonneg, maxDepthPoly_factor_identity hg hhₗ hh₀_pos,
    ← hmul_iff, sub_nonpos]
  have hsq_eq : g / 2 * (1 / h₀ + 1 / hₗ) * (h₀ - hₗ) ^ 2 =
      (Real.sqrt (g / 2 * (1 / h₀ + 1 / hₗ)) * (h₀ - hₗ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hrad]
  rw [hsq_eq]
  exact (sq_le_sq₀ hmul_nonneg huₗ.le).symm

/-- For $g > 0$, $h_l > 0$, $u_l > 0$, and $h_0 \ge h_l$, $0 < u_0(h_0) \iff f(h_0) < 0$. -/
theorem zero_lt_oneShockVelocity_iff {g hₗ uₗ h₀ : ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ) (hh₀ : hₗ ≤ h₀) :
    0 < oneShockVelocity g hₗ uₗ h₀ ↔ maxDepthPoly g hₗ uₗ h₀ < 0 := by
  have hh₀_pos : 0 < h₀ := hhₗ.trans_le hh₀
  have hfac_pos : 0 < 2 / g * h₀ * hₗ := by positivity
  have hrad : 0 ≤ g / 2 * (1 / h₀ + 1 / hₗ) := by positivity
  have hmul_nonneg : 0 ≤ Real.sqrt (g / 2 * (1 / h₀ + 1 / hₗ)) * (h₀ - hₗ) :=
    mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hh₀)
  have hmul_iff : ∀ x : ℝ,
      x < 0 ↔ (2 / g * h₀ * hₗ) * x < 0 := fun x ↦
    ⟨fun h ↦ mul_neg_of_pos_of_neg hfac_pos h,
      fun h ↦ neg_of_mul_neg_right h hfac_pos.le⟩
  rw [oneShockVelocity_def, sub_pos, maxDepthPoly_factor_identity hg hhₗ hh₀_pos,
    ← hmul_iff, sub_neg]
  have hsq_eq : g / 2 * (1 / h₀ + 1 / hₗ) * (h₀ - hₗ) ^ 2 =
      (Real.sqrt (g / 2 * (1 / h₀ + 1 / hₗ)) * (h₀ - hₗ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hrad]
  rw [hsq_eq]
  exact (sq_lt_sq₀ hmul_nonneg huₗ.le).symm

/-- For $g > 0$, $h_l > 0$, $u_l > 0$, and $h_0 \ge h_l$, $u_0(h_0) = 0 \iff f(h_0) = 0$. -/
theorem oneShockVelocity_eq_zero_iff {g hₗ uₗ h₀ : ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ) (hh₀ : hₗ ≤ h₀) :
    oneShockVelocity g hₗ uₗ h₀ = 0 ↔ maxDepthPoly g hₗ uₗ h₀ = 0 := by
  have h1 := zero_le_oneShockVelocity_iff hg hhₗ huₗ hh₀
  have h2 := zero_lt_oneShockVelocity_iff hg hhₗ huₗ hh₀
  constructor
  · intro heq
    have hle : maxDepthPoly g hₗ uₗ h₀ ≤ 0 := h1.1 heq.ge
    have hnot : ¬ maxDepthPoly g hₗ uₗ h₀ < 0 := fun hlt ↦ (h2.2 hlt).ne' heq
    linarith
  · intro heq
    have hle : 0 ≤ oneShockVelocity g hₗ uₗ h₀ := h1.2 heq.le
    have hnot : ¬ 0 < oneShockVelocity g hₗ uₗ h₀ := fun hlt ↦ (h2.1 hlt).ne heq
    linarith

private lemma hasDerivAt_maxDepthPoly (g hₗ uₗ h₀ : ℝ) :
    HasDerivAt (maxDepthPoly g hₗ uₗ)
      (3 * h₀ ^ 2 - 2 * hₗ * h₀ - (hₗ ^ 2 + 2 / g * uₗ ^ 2 * hₗ)) h₀ := by
  have hf : maxDepthPoly g hₗ uₗ = fun x ↦
      x ^ 3 - hₗ * x ^ 2 - (hₗ ^ 2 + 2 / g * uₗ ^ 2 * hₗ) * x + hₗ ^ 3 :=
    funext (maxDepthPoly_def g hₗ uₗ)
  rw [hf]
  have h1 := (hasDerivAt_pow 3 h₀).sub ((hasDerivAt_pow 2 h₀).const_mul hₗ)
  have h2 := h1.sub ((hasDerivAt_id h₀).const_mul (hₗ ^ 2 + 2 / g * uₗ ^ 2 * hₗ))
  have h3 := h2.add_const (hₗ ^ 3)
  refine h3.congr_deriv ?_
  push_cast
  ring

private lemma maxDepthPoly_at_left (g hₗ uₗ : ℝ) :
    maxDepthPoly g hₗ uₗ hₗ = -(2 / g * uₗ ^ 2 * hₗ ^ 2) := by
  rw [maxDepthPoly_def]
  ring

private lemma tendsto_maxDepthPoly_atTop (g hₗ uₗ : ℝ) :
    Tendsto (maxDepthPoly g hₗ uₗ) atTop atTop := by
  have hfun : maxDepthPoly g hₗ uₗ = fun h ↦
      h ^ 3 - hₗ * h ^ 2 - (hₗ ^ 2 + 2 / g * uₗ ^ 2 * hₗ) * h + hₗ ^ 3 :=
    funext (maxDepthPoly_def g hₗ uₗ)
  rw [hfun, tendsto_atTop_atTop]
  intro M
  set A := max 0 hₗ
  set B := max 0 (hₗ ^ 2 + 2 / g * uₗ ^ 2 * hₗ)
  set C := max 0 (-hₗ ^ 3)
  set D := max 0 M
  set c := A + B + C + D + 1
  refine ⟨c, fun h hc ↦ ?_⟩
  have hA : 0 ≤ A := le_max_left _ _
  have hB : 0 ≤ B := le_max_left _ _
  have hC : 0 ≤ C := le_max_left _ _
  have hD : 0 ≤ D := le_max_left _ _
  have hc1 : 1 ≤ h := by dsimp [c] at hc; linarith
  have hsq1 : 1 ≤ h ^ 2 := by nlinarith
  have h1 : hₗ * h ^ 2 ≤ A * h ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg h)
  have h2 : (hₗ ^ 2 + 2 / g * uₗ ^ 2 * hₗ) * h ≤ B * h ^ 2 := by
    refine mul_le_mul (le_max_right _ _) ?_ ?_ hB <;> nlinarith
  have h3 : 1 + D + C ≤ h - A - B := by dsimp [c] at hc; linarith
  have h4 : (1 + D + C) * h ^ 2 ≤ (h - A - B) * h ^ 2 :=
    mul_le_mul_of_nonneg_right h3 (sq_nonneg h)
  have h5 : 1 + D + C ≤ (1 + D + C) * h ^ 2 := by
    have : 0 ≤ 1 + D + C := by linarith
    nlinarith
  have hpoly : (h - A - B) * h ^ 2 = h ^ 3 - A * h ^ 2 - B * h ^ 2 := by ring
  linarith [le_max_right (0 : ℝ) M, le_max_right (0 : ℝ) (-hₗ ^ 3)]

private lemma maxDepthPoly_neg_before_crit {g hₗ uₗ h : ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ) (hh1 : hₗ ≤ h)
    (hh2 : h ≤ (1 + 2 * Real.sqrt (1 + 3 / 2 * froudeSq g hₗ uₗ)) / 3 * hₗ) :
    maxDepthPoly g hₗ uₗ h < 0 := by
  set z := froudeSq g hₗ uₗ
  have hz_pos : 0 < z := by dsimp [z]; rw [froudeSq_def]; positivity
  set s := Real.sqrt (1 + 3 / 2 * z)
  have hs_gt : 1 < s := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hs_sq : s ^ 2 = 1 + 3 / 2 * z := Real.sq_sqrt (by linarith)
  set e₁ := (1 - 2 * s) / 3 * hₗ
  set e₂ := (1 + 2 * s) / 3 * hₗ
  have he₁_neg : e₁ < 0 := mul_neg_of_neg_of_pos (by linarith) hhₗ
  have he₂_gt : hₗ < e₂ := by
    dsimp [e₂]; nlinarith
  have hd_fac : ∀ x : ℝ,
      3 * x ^ 2 - 2 * hₗ * x - (hₗ ^ 2 + 2 / g * uₗ ^ 2 * hₗ) =
        3 * (x - e₁) * (x - e₂) := by
    intro x
    have hu : 2 / g * uₗ ^ 2 * hₗ = 2 * z * hₗ ^ 2 := by
      dsimp [z]; rw [froudeSq_def]; field_simp [hg.ne', hhₗ.ne']
    rw [hu]
    dsimp [e₁, e₂]
    have h4s : 4 * s ^ 2 = 4 + 6 * z := by linarith
    calc 3 * x ^ 2 - 2 * hₗ * x - (hₗ ^ 2 + 2 * z * hₗ ^ 2)
        = 3 * x ^ 2 - 2 * hₗ * x + (1 - (4 + 6 * z)) / 3 * hₗ ^ 2 := by ring
      _ = 3 * x ^ 2 - 2 * hₗ * x + (1 - 4 * s ^ 2) / 3 * hₗ ^ 2 := by rw [h4s]
      _ = 3 * (x - (1 - 2 * s) / 3 * hₗ) * (x - (1 + 2 * s) / 3 * hₗ) := by ring
  have hanti : AntitoneOn (maxDepthPoly g hₗ uₗ) (Icc hₗ e₂) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc hₗ e₂)
      (fun x _ ↦ (hasDerivAt_maxDepthPoly g hₗ uₗ x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hasDerivAt_maxDepthPoly g hₗ uₗ x).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hasDerivAt_maxDepthPoly g hₗ uₗ x).deriv, hd_fac x]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by norm_num) (by linarith [hx.1])) (by linarith [hx.2])
  have hle : maxDepthPoly g hₗ uₗ h ≤ maxDepthPoly g hₗ uₗ hₗ :=
    hanti ⟨le_rfl, he₂_gt.le⟩ ⟨hh1, hh2⟩ hh1
  have hleft_neg : maxDepthPoly g hₗ uₗ hₗ < 0 := by
    rw [maxDepthPoly_at_left]
    exact neg_lt_zero.mpr (by positivity)
  exact lt_of_le_of_lt hle hleft_neg

private lemma maxDepthPoly_strictMonoOn_above {g hₗ uₗ : ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ) :
    StrictMonoOn (maxDepthPoly g hₗ uₗ)
      (Ici ((1 + 2 * Real.sqrt (1 + 3 / 2 * froudeSq g hₗ uₗ)) / 3 * hₗ)) := by
  set z := froudeSq g hₗ uₗ
  have hz_pos : 0 < z := by dsimp [z]; rw [froudeSq_def]; positivity
  set s := Real.sqrt (1 + 3 / 2 * z)
  have hs_gt : 1 < s := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hs_sq : s ^ 2 = 1 + 3 / 2 * z := Real.sq_sqrt (by linarith)
  set e₁ := (1 - 2 * s) / 3 * hₗ
  set e₂ := (1 + 2 * s) / 3 * hₗ
  have hd_fac : ∀ x : ℝ,
      3 * x ^ 2 - 2 * hₗ * x - (hₗ ^ 2 + 2 / g * uₗ ^ 2 * hₗ) =
        3 * (x - e₁) * (x - e₂) := by
    intro x
    have hu : 2 / g * uₗ ^ 2 * hₗ = 2 * z * hₗ ^ 2 := by
      dsimp [z]; rw [froudeSq_def]; field_simp [hg.ne', hhₗ.ne']
    rw [hu]
    dsimp [e₁, e₂]
    have h4s : 4 * s ^ 2 = 4 + 6 * z := by linarith
    calc 3 * x ^ 2 - 2 * hₗ * x - (hₗ ^ 2 + 2 * z * hₗ ^ 2)
        = 3 * x ^ 2 - 2 * hₗ * x + (1 - (4 + 6 * z)) / 3 * hₗ ^ 2 := by ring
      _ = 3 * x ^ 2 - 2 * hₗ * x + (1 - 4 * s ^ 2) / 3 * hₗ ^ 2 := by rw [h4s]
      _ = 3 * (x - (1 - 2 * s) / 3 * hₗ) * (x - (1 + 2 * s) / 3 * hₗ) := by ring
  refine strictMonoOn_of_deriv_pos (convex_Ici e₂)
    (fun x _ ↦ (hasDerivAt_maxDepthPoly g hₗ uₗ x).continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ici, mem_Ioi] at hx
  rw [(hasDerivAt_maxDepthPoly g hₗ uₗ x).deriv, hd_fac x]
  have he₁_neg : e₁ < 0 := mul_neg_of_neg_of_pos (by linarith) hhₗ
  have he₂_pos : 0 < e₂ := mul_pos (by linarith) hhₗ
  exact mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)

/-- Existence and uniqueness of the largest root $\underline{h} > h_l$ of `maxDepthPoly g hₗ uₗ`
on $[h_l, \infty)$. -/
theorem existsUnique_maxDepthRoot {g hₗ uₗ : ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ) :
    ∃! r ∈ Ici hₗ, maxDepthPoly g hₗ uₗ r = 0 := by
  set z := froudeSq g hₗ uₗ
  set s := Real.sqrt (1 + 3 / 2 * z)
  set e₂ := (1 + 2 * s) / 3 * hₗ
  have hz_pos : 0 < z := by dsimp [z]; rw [froudeSq_def]; positivity
  have hs_gt : 1 < s := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have he₂_gt : hₗ < e₂ := by dsimp [e₂]; nlinarith
  have he₂_neg : maxDepthPoly g hₗ uₗ e₂ < 0 :=
    maxDepthPoly_neg_before_crit hg hhₗ huₗ he₂_gt.le le_rfl
  obtain ⟨b, hb_pos, hb_gt⟩ :=
    ((tendsto_maxDepthPoly_atTop g hₗ uₗ).eventually_gt_atTop 0).and
      (eventually_gt_atTop e₂) |>.exists
  have hcont : ContinuousOn (maxDepthPoly g hₗ uₗ) (Icc e₂ b) := fun x _ ↦
    (hasDerivAt_maxDepthPoly g hₗ uₗ x).continuousAt.continuousWithinAt
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc hb_gt.le hcont ⟨he₂_neg.le, hb_pos.le⟩
  have hmono := maxDepthPoly_strictMonoOn_above hg hhₗ huₗ
  refine ⟨r, ⟨he₂_gt.le.trans hr_mem.1, hr_eq⟩, fun y ⟨hy_ge, hy_eq⟩ ↦ ?_⟩
  by_cases hy_le : y ≤ e₂
  · exact absurd hy_eq (maxDepthPoly_neg_before_crit hg hhₗ huₗ hy_ge hy_le).ne
  · push Not at hy_le
    exact hmono.injOn hy_le.le hr_mem.1 (hy_eq.trans hr_eq.symm)

private lemma maxDepthPoly_bddAbove {g hₗ uₗ : ℝ} :
    BddAbove {h₀ : ℝ | hₗ ≤ h₀ ∧ maxDepthPoly g hₗ uₗ h₀ ≤ 0} := by
  obtain ⟨b, hb⟩ :=
    ((tendsto_maxDepthPoly_atTop g hₗ uₗ).eventually_gt_atTop 0).exists_forall_of_atTop
  refine ⟨b, fun h hh ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  linarith [hb h hgt.le, hh.2]

/-- Characterization of `maxDepthPoly g hₗ uₗ h₀ ≤ 0` on $[h_l, \infty)$ as
$h_0 \le \underline{h}$, together with `hₗ < maxDepthRoot g hₗ uₗ` and
`maxDepthPoly g hₗ uₗ (maxDepthRoot g hₗ uₗ) = 0`. -/
theorem maxDepthPoly_le_zero_iff {g hₗ uₗ : ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ) :
    hₗ < maxDepthRoot g hₗ uₗ ∧
      maxDepthPoly g hₗ uₗ (maxDepthRoot g hₗ uₗ) = 0 ∧
      ∀ h₀ ≥ hₗ, (maxDepthPoly g hₗ uₗ h₀ ≤ 0 ↔ h₀ ≤ maxDepthRoot g hₗ uₗ) := by
  obtain ⟨r, ⟨hr_ge, hr_eq⟩, _⟩ := existsUnique_maxDepthRoot hg hhₗ huₗ
  have hr_gt : hₗ < r := by
    refine lt_of_le_of_ne hr_ge ?_
    intro heq
    rw [← heq, maxDepthPoly_at_left] at hr_eq
    have : 0 < 2 / g * uₗ ^ 2 * hₗ ^ 2 := by positivity
    linarith
  set e₂ := (1 + 2 * Real.sqrt (1 + 3 / 2 * froudeSq g hₗ uₗ)) / 3 * hₗ
  have he₂_lt : e₂ < r := by
    by_contra hle
    push Not at hle
    exact absurd hr_eq (maxDepthPoly_neg_before_crit hg hhₗ huₗ hr_ge hle).ne
  have hmono := maxDepthPoly_strictMonoOn_above hg hhₗ huₗ
  have hset_le : ∀ h₀, h₀ ∈ {x : ℝ | hₗ ≤ x ∧ maxDepthPoly g hₗ uₗ x ≤ 0} → h₀ ≤ r := by
    intro h₀ hh₀
    by_cases hle : h₀ ≤ e₂
    · exact hle.trans he₂_lt.le
    · push Not at hle
      by_contra hgt
      push Not at hgt
      have hlt : maxDepthPoly g hₗ uₗ r < maxDepthPoly g hₗ uₗ h₀ :=
        hmono he₂_lt.le hle.le hgt
      linarith [hh₀.2]
  have hr_mem : r ∈ {x : ℝ | hₗ ≤ x ∧ maxDepthPoly g hₗ uₗ x ≤ 0} := ⟨hr_ge, hr_eq.le⟩
  have hsup_eq : maxDepthRoot g hₗ uₗ = r := by
    rw [maxDepthRoot_def]
    exact le_antisymm (csSup_le ⟨r, hr_mem⟩ hset_le) (le_csSup maxDepthPoly_bddAbove hr_mem)
  rw [hsup_eq]
  refine ⟨hr_gt, hr_eq, fun h₀ hh₀ ↦ ⟨fun hle ↦ hset_le h₀ ⟨hh₀, hle⟩, fun hle ↦ ?_⟩⟩
  by_cases h1 : h₀ ≤ e₂
  · exact (maxDepthPoly_neg_before_crit hg hhₗ huₗ hh₀ h1).le
  · push Not at h1
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact hr_eq.le
    · exact ((hmono h1.le he₂_lt.le hlt).trans_eq hr_eq).le

/-- Strict inequality $h_l < \underline{h}$ whenever $g > 0$, $h_l > 0$, and $u_l > 0$. -/
theorem maxDepthRoot_gt_left {g hₗ uₗ : ℝ} (hg : 0 < g) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ) :
    hₗ < maxDepthRoot g hₗ uₗ :=
  (maxDepthPoly_le_zero_iff hg hhₗ huₗ).1

/-- The upper depth threshold satisfies $f(\underline{h}) = 0$. -/
theorem maxDepthPoly_maxDepthRoot {g hₗ uₗ : ℝ} (hg : 0 < g) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ) :
    maxDepthPoly g hₗ uₗ (maxDepthRoot g hₗ uₗ) = 0 :=
  (maxDepthPoly_le_zero_iff hg hhₗ huₗ).2.1

/-- At the upper depth threshold $\underline{h}$, the $1$-shock velocity vanishes:
$u_0(\underline{h}) = 0$. -/
theorem oneShockVelocity_maxDepthRoot {g hₗ uₗ : ℝ} (hg : 0 < g) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ) :
    oneShockVelocity g hₗ uₗ (maxDepthRoot g hₗ uₗ) = 0 :=
  (oneShockVelocity_eq_zero_iff hg hhₗ huₗ (maxDepthRoot_gt_left hg hhₗ huₗ).le).2
    (maxDepthPoly_maxDepthRoot hg hhₗ huₗ)

/-- For $h_l \le h_0 < \underline{h}$, the $1$-shock velocity is strictly positive:
$u_0(h_0) > 0$. -/
theorem oneShockVelocity_pos_of_lt_maxDepthRoot {g hₗ uₗ h₀ : ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ) (hh₀ : hₗ ≤ h₀)
    (hlt : h₀ < maxDepthRoot g hₗ uₗ) :
    0 < oneShockVelocity g hₗ uₗ h₀ := by
  rw [zero_lt_oneShockVelocity_iff hg hhₗ huₗ hh₀]
  have hle : maxDepthPoly g hₗ uₗ h₀ ≤ 0 :=
    ((maxDepthPoly_le_zero_iff hg hhₗ huₗ).2.2 h₀ hh₀).2 hlt.le
  refine lt_of_le_of_ne hle ?_
  intro heq
  obtain ⟨r, _, hr_uniq⟩ := existsUnique_maxDepthRoot hg hhₗ huₗ
  have heq1 : h₀ = r := hr_uniq h₀ ⟨hh₀, heq⟩
  have heq2 : maxDepthRoot g hₗ uₗ = r :=
    hr_uniq (maxDepthRoot g hₗ uₗ)
      ⟨(maxDepthRoot_gt_left hg hhₗ huₗ).le, maxDepthPoly_maxDepthRoot hg hhₗ huₗ⟩
  linarith

/-- At the lower critical depth $\tilde{h}$, the cubic $f(\tilde{h})$ is strictly negative. -/
theorem maxDepthPoly_leftCriticalDepth_lt_zero {g hₗ uₗ : ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ) :
    maxDepthPoly g hₗ uₗ (leftCriticalDepth g hₗ uₗ) < 0 := by
  rw [leftCriticalDepth_def]
  dsimp only
  split_ifs with hz
  · set z := froudeSq g hₗ uₗ
    set s := Real.sqrt (1 + 8 * z)
    set w := s - 1
    have hs_gt : 3 < s := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hz_nonneg : 0 ≤ z := by dsimp [z]; rw [froudeSq_def]; positivity
    have hs_sq : s ^ 2 = 1 + 8 * z := Real.sq_sqrt (by linarith)
    have hw_sq : w ^ 2 + 2 * w = 8 * z := by dsimp [w]; linarith
    have hu : 2 / g * uₗ ^ 2 * hₗ = 2 * z * hₗ ^ 2 := by
      dsimp [z]; rw [froudeSq_def]; field_simp [hg.ne', hhₗ.ne']
    have hpoly : maxDepthPoly g hₗ uₗ (1 / 2 * hₗ * (s - 1)) =
        hₗ ^ 3 * (1 - 1 / 2 * s * (s - 1)) := by
      rw [maxDepthPoly_def, hu]
      have hz_eq : 2 * z = (w ^ 2 + 2 * w) / 4 := by linarith
      have h1 : (1 / 2 * hₗ * w) ^ 3 - hₗ * (1 / 2 * hₗ * w) ^ 2 -
          (hₗ ^ 2 + (w ^ 2 + 2 * w) / 4 * hₗ ^ 2) * (1 / 2 * hₗ * w) + hₗ ^ 3 =
          hₗ ^ 3 * (1 - 1 / 2 * (w + 1) * w) := by ring
      have h2 : (1 / 2 * hₗ * (s - 1)) ^ 3 - hₗ * (1 / 2 * hₗ * (s - 1)) ^ 2 -
          (hₗ ^ 2 + 2 * z * hₗ ^ 2) * (1 / 2 * hₗ * (s - 1)) + hₗ ^ 3 =
          (1 / 2 * hₗ * w) ^ 3 - hₗ * (1 / 2 * hₗ * w) ^ 2 -
            (hₗ ^ 2 + (w ^ 2 + 2 * w) / 4 * hₗ ^ 2) * (1 / 2 * hₗ * w) + hₗ ^ 3 := by
        rw [← hz_eq]
      rw [h2, h1]
      dsimp [w]
      ring
    rw [hpoly]
    have hfac : 1 - 1 / 2 * s * (s - 1) < -2 := by nlinarith
    exact mul_neg_of_pos_of_neg (pow_pos hhₗ 3) (by linarith)
  · rw [maxDepthPoly_at_left]
    exact neg_lt_zero.mpr (by positivity)

/-- Strict separation $\tilde{h} < \underline{h}$ for all $g > 0$, $h_l > 0$, and $u_l > 0$. -/
theorem leftCriticalDepth_lt_maxDepthRoot {g hₗ uₗ : ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ) :
    leftCriticalDepth g hₗ uₗ < maxDepthRoot g hₗ uₗ := by
  have hle : leftCriticalDepth g hₗ uₗ ≤ maxDepthRoot g hₗ uₗ :=
    ((maxDepthPoly_le_zero_iff hg hhₗ huₗ).2.2 _
      (left_le_leftCriticalDepth hhₗ)).1
      (maxDepthPoly_leftCriticalDepth_lt_zero hg hhₗ huₗ).le
  refine lt_of_le_of_ne hle ?_
  intro heq
  have h0 := maxDepthPoly_maxDepthRoot hg hhₗ huₗ
  rw [← heq] at h0
  linarith [maxDepthPoly_leftCriticalDepth_lt_zero hg hhₗ huₗ]

/-- Reduction of shock speed non-positivity and post-shock velocity non-negativity on
$[h_l, \infty)$ to the closed interval $h_0 \in [\tilde{h}, \underline{h}]$. -/
theorem shock_admissible_interval_iff {g hₗ uₗ h₀ : ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) (huₗ : 0 < uₗ) (hh₀ : hₗ ≤ h₀) :
    (oneShockSpeed g hₗ uₗ h₀ ≤ 0 ∧ 0 ≤ oneShockVelocity g hₗ uₗ h₀) ↔
      h₀ ∈ Icc (leftCriticalDepth g hₗ uₗ) (maxDepthRoot g hₗ uₗ) := by
  rw [mem_Icc, oneShockSpeed_le_zero_iff hg hhₗ huₗ.le hh₀,
    zero_le_oneShockVelocity_iff hg hhₗ huₗ hh₀,
    (maxDepthPoly_le_zero_iff hg hhₗ huₗ).2.2 h₀ hh₀]

end CriticalDepthsAndCubic

end Papers.arxiv_2502_08329
