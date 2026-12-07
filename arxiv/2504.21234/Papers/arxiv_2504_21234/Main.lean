module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyao Cui, Qunsong Zeng, Zhanwei Wang,
   Kaibin Huang, "Realizing Quantum Wireless Sensing Without Extra Reference Sources:
   Architecture, Algorithm, and Sensitivity Maximization", arXiv:2504.21234 (v2),
   https://arxiv.org/abs/2504.21234. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2504_21234.Defs
public import Papers.arxiv_2504_21234.Algorithm
public import Papers.arxiv_2504_21234.Sensitivity
public import Mathlib.Basic.Real.Basic

/-!
# Self-Heterodyne Quantum Wireless Sensing: Asymptotics, PDS Gradients, and Synthesis

This module completes the formalization of `arXiv:2504.21234v2` (Cui, Zeng, Wang, and Huang)
under standard Lean axioms, building on `Defs`, `Algorithm`, and `Sensitivity`:

- **Section V-A Remarks 2 & 3**: linear power scaling and strict monotonicity of `etnSNR` versus
  vanishing at zero, strict positivity, asymptotic decay to `0`, and non-monotonicity of `itnSNR`
  and `kappaSensitivity`.
- **Section V-B eq. `(1447)`**: exact closed-form outer branch of `itnOptPower`.
- **Appendix D `(1815)–(1852)`**: global convex subgradient inequalities for `pdsAvgPenalty` and
  `pdsNonnegPenalty` (including kinks), exact smooth-locus coordinate `HasDerivAt` for
  `avgSquaredGain` and `pdsAugmentedLagrangian` matching `pdsUpdateStep`, and a non-degenerate
  `S = 2` PDS iterate witness.
- **Section VI (Table I)**: end-to-end joint physical synthesis `end_to_end_selfHet_synthesis`
  simultaneously witnessing the Lindblad steady state, optical readout derivative, SNR harmonic-sum
  law, Theorems 1 & 2, continuity and nonvanishing of the ITN-limited trajectory gain `ϱ_opt`,
  positive definiteness of `selfHetFIM` and Proposition 1 CRLB, and strict positivity of the
  maximal practical objective `avgSquaredGain`.
-/

public section

namespace Papers.arxiv_2504_21234

open Filter Matrix Real Set Topology

/-! ### Section V-A Remarks 2 & 3: ETN Linearity vs. ITN Non-Monotonicity -/

/-- **Remark 2**: In the ETN-limited regime, `etnSNR` is strictly linear in transmission power
`Ptx` for fixed link/receiver parameters (`0 ≤ Ptx`, `0 ≤ Z₀`, `0 ≤ G_tx`). -/
theorem etnSNR_eq_linear_power (r : RydbergReceiver) (s : LfmLink) (Ptx h : ℝ)
    (hP : 0 ≤ Ptx) (hZ : 0 ≤ s.vacuumImpedance) (hGt : 0 ≤ s.txGainTarget) :
    etnSNR r s Ptx h =
      (2 * s.durationT * s.vacuumImpedance * s.txGainTarget * h ^ 2 / r.etnFieldSq) * Ptx := by
  rw [etnSNR_def, sensingFieldAmp_def, Real.sq_sqrt (by positivity)]
  ring

/-- **Remark 2**: Under positive receiver/link constants and nonzero channel fading `h`,
`etnSNR` is strictly increasing with transmission power `Ptx` on `[0, ∞)`. -/
theorem etnSNR_strictMonoOn_power (r : RydbergReceiver) (s : LfmLink) (h : ℝ)
    (hT : 0 < s.durationT) (hZ : 0 < s.vacuumImpedance) (hGt : 0 < s.txGainTarget)
    (hetn : 0 < r.etnFieldSq) (hh : h ≠ 0) :
    StrictMonoOn (fun Ptx ↦ etnSNR r s Ptx h) (Ici 0) := by
  intro P₁ hP₁ P₂ hP₂ hlt
  rw [mem_Ici] at hP₁ hP₂
  dsimp only
  rw [etnSNR_eq_linear_power r s P₁ h hP₁ hZ.le hGt.le,
    etnSNR_eq_linear_power r s P₂ h hP₂ hZ.le hGt.le]
  have hh2 : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  have hslope :
      0 < 2 * s.durationT * s.vacuumImpedance * s.txGainTarget * h ^ 2 / r.etnFieldSq := by
    positivity
  exact mul_lt_mul_of_pos_left hlt hslope

/-- **Remark 3**: At zero RF Rabi frequency (`Ω = 0`), the sensitivity vanishes:
`kappaSensitivity r 0 Δ = 0`. -/
theorem kappaSensitivity_zero (r : RydbergReceiver) (Δ : ℝ) :
    kappaSensitivity r 0 Δ = 0 := by
  rw [kappaSensitivity_def, mul_zero, abs_zero, zero_div]

/-- **Remark 3**: For strictly positive RF Rabi frequency `Ω > 0` and positive receiver readout
constants, `kappaSensitivity r Ω Δ > 0`. -/
theorem kappaSensitivity_pos_of_pos (r : RydbergReceiver) (Ω Δ : ℝ)
    (hΩ : 0 < Ω) (hv : 0 < r.vIn) (hc0 : 0 < r.constC0)
    (hb1 : 0 < coeffB1 r.atomic) (hC2 : 0 < coeffC2 r.atomic) :
    0 < kappaSensitivity r Ω Δ := by
  rw [kappaSensitivity_eq r Ω Δ hc0.le hb1.le]
  have hC1 : 0 ≤ coeffC1 r.atomic := by rw [coeffC1_def]; positivity
  have hC3 : 0 ≤ coeffC3 r.atomic := by rw [coeffC3_def]; positivity
  have hden : 0 < coeffC1 r.atomic * Ω ^ 4 + coeffC2 r.atomic * Ω ^ 2 +
      coeffC3 r.atomic * Δ ^ 2 := by
    have hmid : 0 < coeffC2 r.atomic * Ω ^ 2 := mul_pos hC2 (sq_pos_of_pos hΩ)
    linarith [mul_nonneg hC1 (pow_nonneg hΩ.le 4), mul_nonneg hC3 (sq_nonneg Δ)]
  have hnum : 0 < Ω ^ 4 * (coeffC2 r.atomic * Ω ^ 2 + 2 * coeffC3 r.atomic * Δ ^ 2) := by
    have hmid : 0 < coeffC2 r.atomic * Ω ^ 2 := mul_pos hC2 (sq_pos_of_pos hΩ)
    have hright : 0 < coeffC2 r.atomic * Ω ^ 2 + 2 * coeffC3 r.atomic * Δ ^ 2 := by
      linarith [mul_nonneg hC3 (sq_nonneg Δ)]
    exact mul_pos (pow_pos hΩ 4) hright
  have hexp : 0 < Real.exp (-((1 / 2 : ℝ) * r.constC0 * coeffB1 r.atomic * Ω ^ 4) /
      (coeffC1 r.atomic * Ω ^ 4 + coeffC2 r.atomic * Ω ^ 2 + coeffC3 r.atomic * Δ ^ 2)) :=
    Real.exp_pos _
  positivity

private lemma tendsto_const_div_sq_atTop (C : ℝ) :
    Tendsto (fun x : ℝ ↦ C / x ^ 2) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 1 (Real.sqrt (|C| / ε) + 1), fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hxs : Real.sqrt (|C| / ε) < x :=
    lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans hx)
  have hx2 : |C| / ε < x ^ 2 := by
    have hnn : 0 ≤ |C| / ε := by positivity
    calc |C| / ε = Real.sqrt (|C| / ε) ^ 2 := (Real.sq_sqrt hnn).symm
      _ < x ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (|C| / ε)]) hxs
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (sq_pos_of_pos hxpos),
    div_lt_iff₀ (sq_pos_of_pos hxpos)]
  exact (div_lt_iff₀ hε).mp hx2 |>.trans_eq (mul_comm _ _)

/-- **Remark 3**: As the RF Rabi frequency `Ω → +∞`, `kappaSensitivity r Ω Δ → 0`. -/
theorem tendsto_kappaSensitivity_atTop (r : RydbergReceiver) (Δ : ℝ)
    (hc0 : 0 ≤ r.constC0) (hb1 : 0 ≤ coeffB1 r.atomic) :
    Tendsto (fun Ω ↦ kappaSensitivity r Ω Δ) atTop (𝓝 0) := by
  by_cases hC1 : coeffC1 r.atomic = 0
  · have hb0 : coeffB1 r.atomic = 0 := by
      rw [coeffC1_def] at hC1
      have hop0 : r.atomic.omegaP = 0 := by
        nlinarith [sq_nonneg r.atomic.omegaP, sq_nonneg r.atomic.gamma2]
      rw [coeffB1_def, hop0, mul_zero]
    have hzero : (fun Ω ↦ kappaSensitivity r Ω Δ) = fun _ ↦ 0 := funext fun Ω ↦ by
      rw [kappaSensitivity_eq r Ω Δ hc0 hb1, hb0]; ring
    rw [hzero]
    exact tendsto_const_nhds
  · have hC1pos : 0 < coeffC1 r.atomic := by
      rw [coeffC1_def] at hC1 ⊢
      exact lt_of_le_of_ne (by positivity) (Ne.symm hC1)
    have hC2 : 0 ≤ coeffC2 r.atomic := by rw [coeffC2_def]; positivity
    have hC3 : 0 ≤ coeffC3 r.atomic := by rw [coeffC3_def]; positivity
    let M : ℝ := 2 * Real.sqrt r.vIn * r.constC0 * coeffB1 r.atomic *
      (coeffC2 r.atomic + 2 * coeffC3 r.atomic * Δ ^ 2) / coeffC1 r.atomic ^ 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_div_sq_atTop M) (Eventually.of_forall fun Ω ↦ kappaSensitivity_nonneg r Ω Δ)
      ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with Ω hΩ
    have hΩpos : 0 < Ω := lt_of_lt_of_le zero_lt_one hΩ
    have hΩ2 : 1 ≤ Ω ^ 2 := by nlinarith
    let D : ℝ := coeffC1 r.atomic * Ω ^ 4 + coeffC2 r.atomic * Ω ^ 2 + coeffC3 r.atomic * Δ ^ 2
    have hD1 : coeffC1 r.atomic * Ω ^ 4 ≤ D := by
      dsimp [D]; linarith [mul_nonneg hC2 (sq_nonneg Ω), mul_nonneg hC3 (sq_nonneg Δ)]
    have hDpos : 0 < D := lt_of_lt_of_le (mul_pos hC1pos (pow_pos hΩpos 4)) hD1
    have hD2 : coeffC1 r.atomic ^ 2 * Ω ^ 8 ≤ D ^ 2 := by
      calc coeffC1 r.atomic ^ 2 * Ω ^ 8 = (coeffC1 r.atomic * Ω ^ 4) ^ 2 := by ring
        _ ≤ D ^ 2 := pow_le_pow_left₀ (by positivity) hD1 2
    have hexp : Real.exp (-((1 / 2 : ℝ) * r.constC0 * coeffB1 r.atomic * Ω ^ 4) / D) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hDpos.le)
    have hnum_le : Ω ^ 4 * (coeffC2 r.atomic * Ω ^ 2 + 2 * coeffC3 r.atomic * Δ ^ 2) ≤
        (coeffC2 r.atomic + 2 * coeffC3 r.atomic * Δ ^ 2) * Ω ^ 6 := by
      have hΔle : 2 * coeffC3 r.atomic * Δ ^ 2 ≤ 2 * coeffC3 r.atomic * Δ ^ 2 * Ω ^ 2 :=
        le_mul_of_one_le_right (by positivity) hΩ2
      calc Ω ^ 4 * (coeffC2 r.atomic * Ω ^ 2 + 2 * coeffC3 r.atomic * Δ ^ 2)
          ≤ Ω ^ 4 * (coeffC2 r.atomic * Ω ^ 2 + 2 * coeffC3 r.atomic * Δ ^ 2 * Ω ^ 2) := by gcongr
        _ = (coeffC2 r.atomic + 2 * coeffC3 r.atomic * Δ ^ 2) * Ω ^ 6 := by ring
    have hfrac_le : Ω ^ 4 * (coeffC2 r.atomic * Ω ^ 2 + 2 * coeffC3 r.atomic * Δ ^ 2) / D ^ 2 ≤
        (coeffC2 r.atomic + 2 * coeffC3 r.atomic * Δ ^ 2) / coeffC1 r.atomic ^ 2 / Ω ^ 2 := by
      calc Ω ^ 4 * (coeffC2 r.atomic * Ω ^ 2 + 2 * coeffC3 r.atomic * Δ ^ 2) / D ^ 2
          ≤ ((coeffC2 r.atomic + 2 * coeffC3 r.atomic * Δ ^ 2) * Ω ^ 6) /
              (coeffC1 r.atomic ^ 2 * Ω ^ 8) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hD2
        _ = (coeffC2 r.atomic + 2 * coeffC3 r.atomic * Δ ^ 2) / coeffC1 r.atomic ^ 2 / Ω ^ 2 := by
            field_simp [hC1pos.ne', hΩpos.ne']
    rw [kappaSensitivity_eq r Ω Δ hc0 hb1]
    have hpre : 0 ≤ 2 * Real.sqrt r.vIn * r.constC0 * coeffB1 r.atomic := by positivity
    calc 2 * Real.sqrt r.vIn * r.constC0 * coeffB1 r.atomic *
          (Ω ^ 4 * (coeffC2 r.atomic * Ω ^ 2 + 2 * coeffC3 r.atomic * Δ ^ 2) / D ^ 2 *
            Real.exp (-((1 / 2 : ℝ) * r.constC0 * coeffB1 r.atomic * Ω ^ 4) / D))
        ≤ 2 * Real.sqrt r.vIn * r.constC0 * coeffB1 r.atomic *
            (Ω ^ 4 * (coeffC2 r.atomic * Ω ^ 2 + 2 * coeffC3 r.atomic * Δ ^ 2) / D ^ 2 * 1) := by
          gcongr
      _ ≤ 2 * Real.sqrt r.vIn * r.constC0 * coeffB1 r.atomic *
            ((coeffC2 r.atomic + 2 * coeffC3 r.atomic * Δ ^ 2) / coeffC1 r.atomic ^ 2 / Ω ^ 2) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hfrac_le hpre
      _ = M / Ω ^ 2 := by dsimp [M]; ring

/-- **Remark 3**: At zero transmission power (`Ptx = 0`), `itnSNR` vanishes while its denominator
`itnSpectralDensity` remains strictly positive (`0 < r.vIn`, `0 < r.chargeQ`,
`0 < r.loadImpedance`). -/
theorem itnSNR_zero_power (r : RydbergReceiver) (s : LfmLink) (h Δr : ℝ)
    (hv : 0 < r.vIn) (hq : 0 < r.chargeQ) (hR : 0 < r.loadImpedance) :
    itnSNR r s 0 h (refRabiFreq r s 0) Δr = 0 := by
  have hitn : 0 < itnSpectralDensity r (refRabiFreq r s 0) Δr := by
    rw [itnSpectralDensity_def]
    exact mul_pos (mul_pos hq hR) (piReadout_pos r hv _ _)
  rw [itnSNR_def, div_eq_iff hitn.ne', zero_mul, sensingFieldAmp_def]
  simp

/-- **Remark 3**: For strictly positive transmission power `Ptx > 0` and positive link/receiver
parameters, `itnSNR` is strictly positive. -/
theorem itnSNR_pos_of_pos (r : RydbergReceiver) (s : LfmLink) (Ptx h Δr : ℝ)
    (hP : 0 < Ptx) (hh : h ≠ 0) (hv : 0 < r.vIn) (hc0 : 0 < r.constC0)
    (hmu : 0 < r.mu34) (hhb : 0 < r.hbar) (hq : 0 < r.chargeQ) (hR : 0 < r.loadImpedance)
    (hb1 : 0 < coeffB1 r.atomic) (hC2 : 0 < coeffC2 r.atomic)
    (hT : 0 < s.durationT) (hZ : 0 < s.vacuumImpedance) (hGt : 0 < s.txGainTarget)
    (hGr : 0 < s.txGainRef) (hh' : refChannelFading s ≠ 0) :
    0 < itnSNR r s Ptx h (refRabiFreq r s Ptx) Δr := by
  rw [itnSNR_eq_const_mul_kappaSensitivity_sq r s Ptx h Δr hP.le hv hhb.ne' hq.ne' hR.ne'
    hZ.le hGt.le hGr hh']
  have hOm : 0 < refRabiFreq r s Ptx := by
    rw [refRabiFreq_def, refFieldAmp_def]
    have hrad : 0 < 2 * s.vacuumImpedance * Ptx * s.txGainRef * refChannelFading s ^ 2 := by
      have := sq_pos_of_ne_zero hh'
      positivity
    exact mul_pos (div_pos hmu hhb) (Real.sqrt_pos.mpr hrad)
  have hkap : 0 < kappaSensitivity r (refRabiFreq r s Ptx) Δr :=
    kappaSensitivity_pos_of_pos r _ Δr hOm hv hc0 hb1 hC2
  have hh2 : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  have hh'2 : 0 < refChannelFading s ^ 2 := sq_pos_of_ne_zero hh'
  positivity

private lemma tendsto_sqrt_atTop : Tendsto Real.sqrt atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨max 0 b ^ 2, fun x hx ↦ ?_⟩
  calc b ≤ max 0 b := le_max_right 0 b
    _ = Real.sqrt (max 0 b ^ 2) := (Real.sqrt_sq (le_max_left 0 b)).symm
    _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx

/-- **Remark 3**: As transmission power `Ptx → +∞`, `itnSNR` decays back to `0`. Together with
`itnSNR_zero_power` and `itnSNR_pos_of_pos`, this proves non-monotonicity of `itnSNR` in `Ptx`. -/
theorem tendsto_itnSNR_atTop (r : RydbergReceiver) (s : LfmLink) (h Δr : ℝ)
    (hv : 0 < r.vIn) (hc0 : 0 ≤ r.constC0) (hb1 : 0 ≤ coeffB1 r.atomic)
    (hmu : 0 < r.mu34) (hhb : 0 < r.hbar) (hq : 0 < r.chargeQ) (hR : 0 < r.loadImpedance)
    (hZ : 0 < s.vacuumImpedance) (hGt : 0 ≤ s.txGainTarget)
    (hGr : 0 < s.txGainRef) (hh' : refChannelFading s ≠ 0) :
    Tendsto (fun Ptx ↦ itnSNR r s Ptx h (refRabiFreq r s Ptx) Δr) atTop (𝓝 0) := by
  let c : ℝ := (r.mu34 / r.hbar) *
    Real.sqrt (2 * s.vacuumImpedance * s.txGainRef * refChannelFading s ^ 2)
  have hc : 0 < c := by
    have hh'2 : 0 < refChannelFading s ^ 2 := sq_pos_of_ne_zero hh'
    have hrad : 0 < 2 * s.vacuumImpedance * s.txGainRef * refChannelFading s ^ 2 := by positivity
    exact mul_pos (div_pos hmu hhb) (Real.sqrt_pos.mpr hrad)
  have href_eq : (fun Ptx ↦ refRabiFreq r s Ptx) =ᶠ[atTop] fun Ptx ↦ c * Real.sqrt Ptx := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with Ptx hPtx
    rw [refRabiFreq_def, refFieldAmp_def, show 2 * s.vacuumImpedance * Ptx * s.txGainRef *
        refChannelFading s ^ 2 =
        (2 * s.vacuumImpedance * s.txGainRef * refChannelFading s ^ 2) * Ptx by ring,
      Real.sqrt_mul (by positivity)]
    dsimp [c]; ring
  have href_top : Tendsto (fun Ptx ↦ refRabiFreq r s Ptx) atTop atTop :=
    ((tendsto_sqrt_atTop.const_mul_atTop hc).congr' href_eq.symm)
  have hkap_lim : Tendsto (fun Ptx ↦ kappaSensitivity r (refRabiFreq r s Ptx) Δr) atTop (𝓝 0) :=
    (tendsto_kappaSensitivity_atTop r Δr hc0 hb1).comp href_top
  let K : ℝ := s.txGainTarget * h ^ 2 * s.durationT /
    (r.chargeQ * r.loadImpedance * s.txGainRef * refChannelFading s ^ 2)
  have hitn_eq : (fun Ptx ↦ itnSNR r s Ptx h (refRabiFreq r s Ptx) Δr) =ᶠ[atTop]
      fun Ptx ↦ K * kappaSensitivity r (refRabiFreq r s Ptx) Δr ^ 2 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with Ptx hPtx
    exact itnSNR_eq_const_mul_kappaSensitivity_sq r s Ptx h Δr hPtx hv hhb.ne' hq.ne' hR.ne'
      hZ.le hGt hGr hh'
  have hlim : Tendsto (fun Ptx ↦ K * kappaSensitivity r (refRabiFreq r s Ptx) Δr ^ 2) atTop
      (𝓝 0) := by
    simpa only [zero_pow two_ne_zero, mul_zero] using (hkap_lim.pow 2).const_mul K
  exact hlim.congr' hitn_eq.symm

/-- **Remark 3**: Explicit non-monotonicity of `Ptx ↦ itnSNR r s Ptx h (refRabiFreq r s Ptx) Δr`
on `[0, ∞)` (vanishes at `0`, strictly positive at `1`, and drops strictly below its value at `1`
for sufficiently large `Ptx`). -/
theorem not_monotoneOn_itnSNR_power (r : RydbergReceiver) (s : LfmLink) (h Δr : ℝ)
    (hh : h ≠ 0) (hv : 0 < r.vIn) (hc0 : 0 < r.constC0)
    (hmu : 0 < r.mu34) (hhb : 0 < r.hbar) (hq : 0 < r.chargeQ) (hR : 0 < r.loadImpedance)
    (hb1 : 0 < coeffB1 r.atomic) (hC2 : 0 < coeffC2 r.atomic)
    (hT : 0 < s.durationT) (hZ : 0 < s.vacuumImpedance) (hGt : 0 < s.txGainTarget)
    (hGr : 0 < s.txGainRef) (hh' : refChannelFading s ≠ 0) :
    ¬ MonotoneOn (fun Ptx ↦ itnSNR r s Ptx h (refRabiFreq r s Ptx) Δr) (Ici 0) := by
  intro hmono
  have hpos1 : 0 < itnSNR r s 1 h (refRabiFreq r s 1) Δr :=
    itnSNR_pos_of_pos r s 1 h Δr one_pos hh hv hc0 hmu hhb hq hR hb1 hC2 hT hZ hGt hGr hh'
  have hlim := Metric.tendsto_atTop.mp (tendsto_itnSNR_atTop r s h Δr hv hc0.le hb1.le hmu hhb
    hq hR hZ hGt.le hGr hh') _ hpos1
  obtain ⟨N, hN⟩ := hlim
  let P := max 2 N
  have hP1 : (1 : ℝ) ≤ P := le_trans (by norm_num) (le_max_left 2 N)
  have hPN : N ≤ P := le_max_right 2 N
  have hle1 : itnSNR r s 1 h (refRabiFreq r s 1) Δr ≤
      itnSNR r s P h (refRabiFreq r s P) Δr :=
    hmono (by simp : (1 : ℝ) ∈ Ici 0) (by rw [mem_Ici]; linarith) hP1
  have hlt1 := hN P hPN
  rw [Real.dist_eq, sub_zero, abs_lt] at hlt1
  linarith

/-! ### Section V-B Outer Branch Formula `(1447)` -/

/-- Inner (flat) branch of `itnOptPower` when `|Δ| ≤ k₂² / k₁`. -/
theorem itnOptPower_of_le (r : RydbergReceiver) (s : LfmLink) {Δ : ℝ}
    (hle : |Δ| ≤ k2Param r ^ 2 / k1Param r) :
    itnOptPower r s Δ =
      r.hbar ^ 2 * k2Param r ^ 2 /
        (2 * r.mu34 ^ 2 * s.vacuumImpedance * s.txGainRef * refChannelFading s ^ 2) := by
  rw [itnOptPower_def, ite_eq_left_iff.mpr (fun nh ↦ (nh hle).elim), powerFromRefRabi_def]

/-- **Section V-B eq. `(1447)`**: Outer (linear-in-`|Δ|`) branch of `itnOptPower` when
`k₂² / k₁ < |Δ|`. -/
theorem itnOptPower_of_gt (r : RydbergReceiver) (s : LfmLink) {Δ : ℝ}
    (hgt : k2Param r ^ 2 / k1Param r < |Δ|) :
    itnOptPower r s Δ =
      r.hbar ^ 2 * (k1Param r * |Δ|) /
        (2 * r.mu34 ^ 2 * s.vacuumImpedance * s.txGainRef * refChannelFading s ^ 2) := by
  rw [itnOptPower_def, ite_eq_right_iff.mpr (fun hle ↦ (not_le_of_gt hgt hle).elim),
    powerFromRefRabi_def, Real.sq_sqrt (mul_nonneg (k1Param_nonneg r) (abs_nonneg Δ))]

/-! ### Appendix D: PDS Subgradients, Smooth-Locus Coordinate Derivatives, and `S = 2` Witness -/

/-- Global convex subgradient inequality for `pdsAvgPenalty S Pavg` on `Fin S → ℝ`, valid at all
points including the kink `∑ i, p i = S * Pavg`. -/
theorem pdsAvgPenalty_subgrad (S : ℕ) (Pavg : ℝ) (p q : Fin S → ℝ) :
    pdsAvgPenalty S Pavg p +
      ∑ i : Fin S, (if (S : ℝ) * Pavg < ∑ k : Fin S, p k then (1 : ℝ) else 0) * (q i - p i) ≤
      pdsAvgPenalty S Pavg q := by
  rw [pdsAvgPenalty_def, pdsAvgPenalty_def]
  by_cases h : (S : ℝ) * Pavg < ∑ k : Fin S, p k
  · simp only [h, ↓reduceIte, one_mul, Finset.sum_sub_distrib]
    rw [max_eq_left (sub_nonneg.mpr h.le)]
    exact le_max_of_le_left (by linarith)
  · simp only [h, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
    rw [max_eq_right (sub_nonpos.mpr (not_lt.mp h))]
    exact le_max_right _ _

/-- Complete subdifferential characterization at the kink `∑ k, p k = S * Pavg`: any uniform weight
`θ ∈ [0, 1]` yields a valid convex subgradient of `pdsAvgPenalty S Pavg`. -/
theorem pdsAvgPenalty_subgrad_of_eq (S : ℕ) (Pavg : ℝ) {p : Fin S → ℝ}
    (hkink : ∑ k : Fin S, p k = (S : ℝ) * Pavg) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (q : Fin S → ℝ) :
    pdsAvgPenalty S Pavg p + ∑ i : Fin S, θ * (q i - p i) ≤ pdsAvgPenalty S Pavg q := by
  rw [pdsAvgPenalty_def, pdsAvgPenalty_def, hkink, sub_self, max_self, zero_add,
    ← Finset.mul_sum, Finset.sum_sub_distrib, hkink]
  by_cases hq : (S : ℝ) * Pavg ≤ ∑ i : Fin S, q i
  · rw [max_eq_left (sub_nonneg.mpr hq)]
    exact mul_le_of_le_one_left (sub_nonneg.mpr hq) hθ1
  · rw [max_eq_right (sub_nonpos.mpr (not_le.mp hq).le)]
    exact mul_nonpos_of_nonneg_of_nonpos hθ0 (sub_nonpos.mpr (not_le.mp hq).le)

/-- Global convex subgradient inequality for `pdsNonnegPenalty · j` on `Fin S → ℝ`, valid at all
points including the kink `p j = 0`. -/
theorem pdsNonnegPenalty_subgrad {S : ℕ} (p q : Fin S → ℝ) (j : Fin S) :
    pdsNonnegPenalty p j +
      (Pi.single j (if p j < 0 then (-1 : ℝ) else 0)) ⬝ᵥ (q - p) ≤
      pdsNonnegPenalty q j := by
  have hdot : (Pi.single j (if p j < 0 then (-1 : ℝ) else 0)) ⬝ᵥ (q - p) =
      (if p j < 0 then (-1 : ℝ) else 0) * (q j - p j) := by
    simp [dotProduct, Pi.single_apply]
  rw [hdot, pdsNonnegPenalty_def, pdsNonnegPenalty_def]
  by_cases h : p j < 0
  · simp only [h, ↓reduceIte]
    rw [max_eq_left (neg_nonneg.mpr h.le)]
    exact le_max_of_le_left (by linarith)
  · simp only [h, ↓reduceIte, zero_mul, add_zero]
    rw [max_eq_right (neg_nonpos.mpr (not_lt.mp h))]
    exact le_max_right _ _

/-- Complete subdifferential characterization at the kink `p j = 0`: any coordinate weight
`θ ∈ [-1, 0]` gives a valid convex subgradient `Pi.single j θ` of `pdsNonnegPenalty · j`. -/
theorem pdsNonnegPenalty_subgrad_of_eq {S : ℕ} {p : Fin S → ℝ} (j : Fin S) (hkink : p j = 0)
    {θ : ℝ} (hθ0 : -1 ≤ θ) (hθ1 : θ ≤ 0) (q : Fin S → ℝ) :
    pdsNonnegPenalty p j + (Pi.single j θ) ⬝ᵥ (q - p) ≤ pdsNonnegPenalty q j := by
  have hdot : (Pi.single j θ) ⬝ᵥ (q - p) = θ * (q j - p j) := by
    simp [dotProduct, Pi.single_apply]
  rw [hdot, pdsNonnegPenalty_def, pdsNonnegPenalty_def, hkink, neg_zero, max_self, zero_add,
    sub_zero]
  by_cases hq : 0 ≤ q j
  · rw [max_eq_right (neg_nonpos.mpr hq)]
    exact mul_nonpos_of_nonpos_of_nonneg hθ1 hq
  · have hqn : q j < 0 := not_le.mp hq
    rw [max_eq_left (neg_nonneg.mpr hqn.le)]
    nlinarith

/-- Explicit second partial derivative $\partial_\Omega \Upsilon(\Omega, \Delta) =
\partial_\Omega^2 \Pi(\Omega, \Delta)$. -/
noncomputable def upsilonGainDeriv (r : RydbergReceiver) (Ω Δ : ℝ) : ℝ :=
  let B1 := coeffB1 r.atomic;
  let C1 := coeffC1 r.atomic;
  let C2 := coeffC2 r.atomic;
  let C3 := coeffC3 r.atomic;
  let D := C1 * Ω ^ 4 + C2 * Ω ^ 2 + C3 * Δ ^ 2;
  let D' := 4 * C1 * Ω ^ 3 + 2 * C2 * Ω;
  let N := Ω ^ 3 * (C2 * Ω ^ 2 + 2 * C3 * Δ ^ 2);
  let N' := Ω ^ 2 * (5 * C2 * Ω ^ 2 + 6 * C3 * Δ ^ 2);
  (-2 * r.vIn * B1 * r.constC0 * Real.exp (-readoutExponent r Ω Δ) *
    ((N' * D - 2 * N * D') * D - 2 * B1 * r.constC0 * N ^ 2)) / D ^ 4

theorem upsilonGainDeriv_def (r : RydbergReceiver) (Ω Δ : ℝ) :
    upsilonGainDeriv r Ω Δ =
      let B1 := coeffB1 r.atomic;
      let C1 := coeffC1 r.atomic;
      let C2 := coeffC2 r.atomic;
      let C3 := coeffC3 r.atomic;
      let D := C1 * Ω ^ 4 + C2 * Ω ^ 2 + C3 * Δ ^ 2;
      let D' := 4 * C1 * Ω ^ 3 + 2 * C2 * Ω;
      let N := Ω ^ 3 * (C2 * Ω ^ 2 + 2 * C3 * Δ ^ 2);
      let N' := Ω ^ 2 * (5 * C2 * Ω ^ 2 + 6 * C3 * Δ ^ 2);
      (-2 * r.vIn * B1 * r.constC0 * Real.exp (-readoutExponent r Ω Δ) *
        ((N' * D - 2 * N * D') * D - 2 * B1 * r.constC0 * N ^ 2)) / D ^ 4 := by rfl

/-- Exact derivative $\partial_\Omega \Upsilon(\Omega, \Delta) =
\text{upsilonGainDeriv}(r, \Omega, \Delta)$ whenever $D(\Omega, \Delta) \ne 0$. -/
theorem hasDerivAt_upsilonGain (r : RydbergReceiver) (Ω Δ : ℝ)
    (hden : coeffC1 r.atomic * Ω ^ 4 + coeffC2 r.atomic * Ω ^ 2 + coeffC3 r.atomic * Δ ^ 2 ≠ 0) :
    HasDerivAt (fun x ↦ upsilonGain r x Δ) (upsilonGainDeriv r Ω Δ) Ω := by
  let B1 := coeffB1 r.atomic
  let C1 := coeffC1 r.atomic
  let C2 := coeffC2 r.atomic
  let C3 := coeffC3 r.atomic
  let D : ℝ → ℝ := fun x ↦ C1 * x ^ 4 + C2 * x ^ 2 + C3 * Δ ^ 2
  let D' : ℝ := 4 * C1 * Ω ^ 3 + 2 * C2 * Ω
  let N : ℝ → ℝ := fun x ↦ x ^ 3 * (C2 * x ^ 2 + 2 * C3 * Δ ^ 2)
  let N' : ℝ := Ω ^ 2 * (5 * C2 * Ω ^ 2 + 6 * C3 * Δ ^ 2)
  have hD : HasDerivAt D D' Ω := by
    have h4 : HasDerivAt (fun x : ℝ ↦ x ^ 4) (4 * Ω ^ 3) Ω := by simpa using hasDerivAt_pow 4 Ω
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * Ω) Ω := by simpa using hasDerivAt_pow 2 Ω
    convert ((h4.const_mul C1).add (h2.const_mul C2)).add (hasDerivAt_const Ω (C3 * Δ ^ 2))
      using 1
    dsimp [D']; ring
  have hN : HasDerivAt N N' Ω := by
    have h5 : HasDerivAt (fun x : ℝ ↦ x ^ 5) (5 * Ω ^ 4) Ω := by simpa using hasDerivAt_pow 5 Ω
    have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * Ω ^ 2) Ω := by simpa using hasDerivAt_pow 3 Ω
    have hsum := (h5.const_mul C2).add (h3.const_mul (2 * C3 * Δ ^ 2))
    refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
      dsimp [N]; ring)).congr_deriv ?_
    dsimp [N']; ring
  have hnum_u : HasDerivAt (fun x ↦ B1 * r.constC0 * x ^ 4) (B1 * r.constC0 * (4 * Ω ^ 3)) Ω :=
    (hasDerivAt_pow 4 Ω).const_mul _
  have hu_num_eq : B1 * r.constC0 * (4 * Ω ^ 3) * D Ω - B1 * r.constC0 * Ω ^ 4 * D' =
      2 * B1 * r.constC0 * N Ω := by
    dsimp [D, D', N]; ring
  have hu : HasDerivAt (fun x ↦ readoutExponent r x Δ)
      (2 * B1 * r.constC0 * N Ω / D Ω ^ 2) Ω := by
    have hdiv := hnum_u.div hD hden
    refine (hdiv.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
      dsimp only [Pi.div_apply]; rw [readoutExponent_def])).congr_deriv ?_
    rw [hu_num_eq]
  have hexp : HasDerivAt (fun x ↦ Real.exp (-readoutExponent r x Δ))
      (Real.exp (-readoutExponent r Ω Δ) * -(2 * B1 * r.constC0 * N Ω / D Ω ^ 2)) Ω :=
    hu.neg.exp
  have hD2 : HasDerivAt (fun x ↦ D x ^ 2) (2 * D Ω * D') Ω :=
    ((hD.mul hD).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by dsimp; rw [sq])).congr_deriv
      (by ring)
  have hND2 : HasDerivAt (fun x ↦ N x / D x ^ 2)
      ((N' * D Ω ^ 2 - N Ω * (2 * D Ω * D')) / (D Ω ^ 2) ^ 2) Ω :=
    hN.div hD2 (pow_ne_zero 2 hden)
  have hprod := (hexp.const_mul (-2 * r.vIn * B1 * r.constC0)).mul hND2
  refine (hprod.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · rw [upsilonGain_def]; dsimp [B1, C1, C2, C3, N, D]; ring
  · rw [upsilonGainDeriv_def]
    dsimp only [Pi.mul_apply, Pi.div_apply]
    change _ = (-2 * r.vIn * B1 * r.constC0 * Real.exp (-readoutExponent r Ω Δ) *
        ((N' * D Ω - 2 * N Ω * D') * D Ω - 2 * B1 * r.constC0 * N Ω ^ 2)) / D Ω ^ 4
    have hDne : D Ω ≠ 0 := hden
    field_simp [hDne]
    ring

/-- Closed-form derivative $\partial_P \bigl(\varrho(P, \Omega_r(P), \Delta)^2\bigr)$ at `0 < P`. -/
noncomputable def normalizedGainSqPowerDeriv (r : RydbergReceiver) (s : LfmLink)
    (P Δ : ℝ) : ℝ :=
  let Ω := refRabiFreq r s P
  let ups := upsilonGain r Ω Δ
  let ups' := upsilonGainDeriv r Ω Δ
  let pi := piReadout r Ω Δ
  let sig2 := totalNoiseSpectralDensity r Ω Δ
  (r.mu34 / r.hbar) ^ 2 * s.vacuumImpedance * s.txGainTarget * ups *
    (2 * ups * sig2 + r.chargeQ * r.loadImpedance * Ω * (2 * pi * ups' - ups ^ 2)) / sig2 ^ 2

theorem normalizedGainSqPowerDeriv_def (r : RydbergReceiver) (s : LfmLink) (P Δ : ℝ) :
    normalizedGainSqPowerDeriv r s P Δ =
      let Ω := refRabiFreq r s P
      let ups := upsilonGain r Ω Δ
      let ups' := upsilonGainDeriv r Ω Δ
      let pi := piReadout r Ω Δ
      let sig2 := totalNoiseSpectralDensity r Ω Δ
      (r.mu34 / r.hbar) ^ 2 * s.vacuumImpedance * s.txGainTarget * ups *
        (2 * ups * sig2 + r.chargeQ * r.loadImpedance * Ω * (2 * pi * ups' - ups ^ 2)) /
        sig2 ^ 2 := by rfl

/-- Exact derivative of the reference Rabi frequency $P \mapsto \Omega_r(P)$ at `0 < P`:
$\frac{\mathrm{d}\Omega_r}{\mathrm{d}P}(P) = \frac{\Omega_r(P)}{2P}$. -/
theorem hasDerivAt_refRabiFreq (r : RydbergReceiver) (s : LfmLink) {P : ℝ}
    (hP : 0 < P) (hZ : 0 < s.vacuumImpedance) (hGr : 0 < s.txGainRef)
    (hh' : refChannelFading s ≠ 0) :
    HasDerivAt (refRabiFreq r s) (refRabiFreq r s P / (2 * P)) P := by
  let K : ℝ := 2 * s.vacuumImpedance * s.txGainRef * refChannelFading s ^ 2
  have hh'2 : 0 < refChannelFading s ^ 2 := sq_pos_of_ne_zero hh'
  have hK : 0 < K := by dsimp [K]; positivity
  have hKP : 0 < K * P := mul_pos hK hP
  have hlin : HasDerivAt (fun t : ℝ ↦ K * t) K P := by
    simpa using (hasDerivAt_id P).const_mul K
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (K * t)) (K / (2 * Real.sqrt (K * P))) P := by
    have hs := (Real.hasDerivAt_sqrt hKP.ne').comp P hlin
    exact (hs.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have href := hsqrt.const_mul (r.mu34 / r.hbar)
  refine (href.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · rw [refRabiFreq_def, refFieldAmp_def]; dsimp [K]; congr 2; ring
  · rw [refRabiFreq_def, refFieldAmp_def]
    have hsq_pos : 0 < Real.sqrt (K * P) := Real.sqrt_pos.mpr hKP
    have hsq : Real.sqrt (K * P) ^ 2 = K * P := Real.sq_sqrt hKP.le
    have hsqrt_eq : Real.sqrt (2 * s.vacuumImpedance * P * s.txGainRef * refChannelFading s ^ 2) =
        Real.sqrt (K * P) := by
      dsimp [K]; congr 1; ring
    rw [hsqrt_eq]
    field_simp [hP.ne', hsq_pos.ne']
    rw [hsq]
    ring

/-- Exact derivative of the instantaneous squared normalized gain
$t \mapsto \varrho(t, \Omega_r(t), \Delta)^2$ at `0 < P`. -/
theorem hasDerivAt_normalizedGain_sq (r : RydbergReceiver) (s : LfmLink) {P : ℝ} (Δ : ℝ)
    (hP : 0 < P) (hv : 0 < r.vIn) (hmu : r.mu34 ≠ 0) (hhb : r.hbar ≠ 0)
    (hq : 0 < r.chargeQ) (hR : 0 < r.loadImpedance) (hetn : 0 ≤ r.etnFieldSq)
    (hC2 : 0 < coeffC2 r.atomic) (hZ : 0 < s.vacuumImpedance) (hGt : 0 ≤ s.txGainTarget)
    (hGr : 0 < s.txGainRef) (hh' : refChannelFading s ≠ 0) :
    HasDerivAt (fun t ↦ normalizedGain r s t (refRabiFreq r s t) Δ ^ 2)
      (normalizedGainSqPowerDeriv r s P Δ) P := by
  let Ω := refRabiFreq r s P
  have hOm_ne : Ω ≠ 0 := by
    dsimp [Ω]; rw [refRabiFreq_def, refFieldAmp_def]
    have hh'2 : 0 < refChannelFading s ^ 2 := sq_pos_of_ne_zero hh'
    have hrad : 0 < 2 * s.vacuumImpedance * P * s.txGainRef * refChannelFading s ^ 2 := by
      positivity
    exact mul_ne_zero (div_ne_zero hmu hhb) (Real.sqrt_pos.mpr hrad).ne'
  have hC1 : 0 ≤ coeffC1 r.atomic := by rw [coeffC1_def]; positivity
  have hC3 : 0 ≤ coeffC3 r.atomic := by rw [coeffC3_def]; positivity
  have hden : coeffC1 r.atomic * Ω ^ 4 + coeffC2 r.atomic * Ω ^ 2 +
      coeffC3 r.atomic * Δ ^ 2 ≠ 0 := by
    have h2 : 0 < coeffC2 r.atomic * Ω ^ 2 := mul_pos hC2 (sq_pos_of_ne_zero hOm_ne)
    have h4 : 0 ≤ Ω ^ 4 := by positivity
    have hpos : 0 < coeffC1 r.atomic * Ω ^ 4 + coeffC2 r.atomic * Ω ^ 2 +
        coeffC3 r.atomic * Δ ^ 2 := by
      linarith [mul_nonneg hC1 h4, mul_nonneg hC3 (sq_nonneg Δ)]
    exact hpos.ne'
  have hsig2 : 0 < totalNoiseSpectralDensity r Ω Δ := by
    rw [totalNoiseSpectralDensity_def, etnSpectralDensity_def, itnSpectralDensity_def]
    have hpi := piReadout_pos r hv Ω Δ
    positivity
  have hOm := hasDerivAt_refRabiFreq r s hP hZ hGr hh'
  have hups : HasDerivAt (fun t ↦ upsilonGain r (refRabiFreq r s t) Δ)
      (upsilonGainDeriv r Ω Δ * (Ω / (2 * P))) P :=
    (hasDerivAt_upsilonGain r Ω Δ hden).comp P hOm
  have hpi : HasDerivAt (fun t ↦ piReadout r (refRabiFreq r s t) Δ)
      (upsilonGain r Ω Δ * (Ω / (2 * P))) P :=
    (hasDerivAt_piReadout r Ω Δ hden).comp P hOm
  have hups2 : HasDerivAt (fun t ↦ upsilonGain r (refRabiFreq r s t) Δ ^ 2)
      (2 * upsilonGain r Ω Δ ^ 1 * (upsilonGainDeriv r Ω Δ * (Ω / (2 * P)))) P := hups.pow 2
  have hsig2_d : HasDerivAt (fun t ↦ totalNoiseSpectralDensity r (refRabiFreq r s t) Δ)
      ((r.mu34 / r.hbar) ^ 2 *
        (2 * upsilonGain r Ω Δ ^ 1 * (upsilonGainDeriv r Ω Δ * (Ω / (2 * P)))) * r.etnFieldSq +
        r.chargeQ * r.loadImpedance * (upsilonGain r Ω Δ * (Ω / (2 * P)))) P := by
    have h1 := ((hups2.const_mul ((r.mu34 / r.hbar) ^ 2)).mul_const r.etnFieldSq).add
      (hpi.const_mul (r.chargeQ * r.loadImpedance))
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      dsimp only [Pi.add_apply]
      rw [totalNoiseSpectralDensity_def, etnSpectralDensity_def, itnSpectralDensity_def])
  have hfrac := hups2.div hsig2_d hsig2.ne'
  have hmain := ((hasDerivAt_id P).mul hfrac).const_mul
    ((r.mu34 / r.hbar) ^ 2 * (2 * s.vacuumImpedance * s.txGainTarget))
  have hev : (fun t ↦ normalizedGain r s t (refRabiFreq r s t) Δ ^ 2) =ᶠ[𝓝 P]
      fun t ↦ (r.mu34 / r.hbar) ^ 2 * (2 * s.vacuumImpedance * s.txGainTarget) *
        (id t * (upsilonGain r (refRabiFreq r s t) Δ ^ 2 /
          totalNoiseSpectralDensity r (refRabiFreq r s t) Δ)) := by
    filter_upwards [Ioi_mem_nhds hP] with t ht
    have hsig_t : 0 < totalNoiseSpectralDensity r (refRabiFreq r s t) Δ := by
      rw [totalNoiseSpectralDensity_def, etnSpectralDensity_def, itnSpectralDensity_def]
      have hpit := piReadout_pos r hv (refRabiFreq r s t) Δ
      positivity
    have hrad_nn : 0 ≤ 2 * s.vacuumImpedance * t * s.txGainTarget := by
      linarith [mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hZ.le) ht.le) hGt]
    rw [normalizedGain_def, div_pow, mul_pow, mul_pow, Real.sq_sqrt hrad_nn,
      mul_pow r.hbar (Real.sqrt _), Real.sq_sqrt hsig_t.le]
    dsimp [id]
    field_simp [hhb, hsig_t.ne']
  refine (hmain.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [normalizedGainSqPowerDeriv_def]
  dsimp only [Ω, Pi.div_apply, id_eq, pow_one]
  have hetns : totalNoiseSpectralDensity r (refRabiFreq r s P) Δ =
      (r.mu34 / r.hbar) ^ 2 * upsilonGain r (refRabiFreq r s P) Δ ^ 2 * r.etnFieldSq +
        r.chargeQ * r.loadImpedance * piReadout r (refRabiFreq r s P) Δ := by
    rw [totalNoiseSpectralDensity_def, etnSpectralDensity_def, itnSpectralDensity_def]
  have hsig2' : totalNoiseSpectralDensity r (refRabiFreq r s P) Δ ≠ 0 := hsig2.ne'
  field_simp [hsig2', hP.ne', hhb]
  rw [hetns]
  field_simp [hhb]
  ring

/-- **Appendix D**: Smooth-locus coordinate partial derivative of `avgSquaredGain` with respect to
`p j` whenever `0 < p j`. -/
theorem hasDerivAt_avgSquaredGain_coord (r : RydbergReceiver) (s : LfmLink)
    (τ' : ℝ) {S : ℕ} (p : Fin S → ℝ) (j : Fin S)
    (hpj : 0 < p j) (hv : 0 < r.vIn) (hmu : r.mu34 ≠ 0) (hhb : r.hbar ≠ 0)
    (hq : 0 < r.chargeQ) (hR : 0 < r.loadImpedance) (hetn : 0 ≤ r.etnFieldSq)
    (hC2 : 0 < coeffC2 r.atomic) (hZ : 0 < s.vacuumImpedance) (hGt : 0 ≤ s.txGainTarget)
    (hGr : 0 < s.txGainRef) (hh' : refChannelFading s ≠ 0) :
    HasDerivAt (fun t ↦ avgSquaredGain r s τ' S (Function.update p j t))
      ((1 / (S : ℝ)) * normalizedGainSqPowerDeriv r s (p j)
        (selfHetInstDetuning s τ' (discreteSampleTime s S j))) (p j) := by
  let Δ : Fin S → ℝ := fun i ↦ selfHetInstDetuning s τ' (discreteSampleTime s S i)
  let cRest : ℝ := ∑ i ∈ Finset.univ.erase j,
    normalizedGain r s (p i) (refRabiFreq r s (p i)) (Δ i) ^ 2
  have hterm := hasDerivAt_normalizedGain_sq r s (Δ j) hpj hv hmu hhb hq hR hetn hC2 hZ hGt hGr hh'
  have hsum := (hterm.add_const cRest).const_mul (1 / (S : ℝ))
  refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [avgSquaredGain_def, ← Finset.add_sum_erase Finset.univ
      (fun i ↦ normalizedGain r s (Function.update p j t i)
        (refRabiFreq r s (Function.update p j t i)) (Δ i) ^ 2) (Finset.mem_univ j),
    Function.update_self]
  congr 2
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- Smooth-locus coordinate partial derivative $\partial \mathcal{L} / \partial p_j$ from Appendix D
eq. `(1845)` at `0 < p j` and `∑ i, p i ≠ S * Pavg`. -/
noncomputable def pdsAugmentedLagrangianPowerDeriv (r : RydbergReceiver) (s : LfmLink)
    (τ' Pavg β : ℝ) {S : ℕ} (p : Fin S → ℝ) (υ : ℝ) (j : Fin S) : ℝ :=
  -(1 / (S : ℝ)) * normalizedGainSqPowerDeriv r s (p j)
    (selfHetInstDetuning s τ' (discreteSampleTime s S j)) +
    (if (S : ℝ) * Pavg < ∑ i : Fin S, p i then υ else 0) +
    2 * β * pdsAvgPenalty S Pavg p

theorem pdsAugmentedLagrangianPowerDeriv_def (r : RydbergReceiver) (s : LfmLink)
    (τ' Pavg β : ℝ) {S : ℕ} (p : Fin S → ℝ) (υ : ℝ) (j : Fin S) :
    pdsAugmentedLagrangianPowerDeriv r s τ' Pavg β p υ j =
      -(1 / (S : ℝ)) * normalizedGainSqPowerDeriv r s (p j)
        (selfHetInstDetuning s τ' (discreteSampleTime s S j)) +
        (if (S : ℝ) * Pavg < ∑ i : Fin S, p i then υ else 0) +
        2 * β * pdsAvgPenalty S Pavg p := by rfl

/-- **Appendix D eq. `(1845)`**: Exact smooth-locus coordinate `HasDerivAt` of
`pdsAugmentedLagrangian` with respect to `p j` whenever `0 < p j` and `∑ i, p i ≠ S * Pavg`. -/
theorem hasDerivAt_pdsAugmentedLagrangian_power_coord (r : RydbergReceiver) (s : LfmLink)
    (τ' Pavg β : ℝ) {S : ℕ} (p : Fin S → ℝ) (υ : ℝ) (ν : Fin S → ℝ) (j : Fin S)
    (hpj : 0 < p j) (havg : ∑ i : Fin S, p i ≠ (S : ℝ) * Pavg)
    (hv : 0 < r.vIn) (hmu : r.mu34 ≠ 0) (hhb : r.hbar ≠ 0)
    (hq : 0 < r.chargeQ) (hR : 0 < r.loadImpedance) (hetn : 0 ≤ r.etnFieldSq)
    (hC2 : 0 < coeffC2 r.atomic) (hZ : 0 < s.vacuumImpedance) (hGt : 0 ≤ s.txGainTarget)
    (hGr : 0 < s.txGainRef) (hh' : refChannelFading s ≠ 0) :
    HasDerivAt (fun t ↦ pdsAugmentedLagrangian r s τ' Pavg β (Function.update p j t) υ ν)
      (pdsAugmentedLagrangianPowerDeriv r s τ' Pavg β p υ j) (p j) := by
  have hneg_gain := (hasDerivAt_avgSquaredGain_coord r s τ' p j hpj hv hmu hhb hq hR hetn
    hC2 hZ hGt hGr hh').neg
  let c : ℝ := (∑ i ∈ Finset.univ.erase j, p i) - (S : ℝ) * Pavg
  have hsum_eq : ∀ t : ℝ, ∑ i : Fin S, Function.update p j t i - (S : ℝ) * Pavg = t + c :=
    fun t ↦ by
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ Function.update p j t i)
          (Finset.mem_univ j),
        Function.update_self,
        Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) t p]
      dsimp [c]; ring
  have hpc_eq : p j + c = ∑ i : Fin S, p i - (S : ℝ) * Pavg := by
    simpa [Function.update_eq_self] using (hsum_eq (p j)).symm
  have hpen_lin : HasDerivAt (fun t ↦ υ * pdsAvgPenalty S Pavg (Function.update p j t))
      (if (S : ℝ) * Pavg < ∑ i : Fin S, p i then υ else 0) (p j) := by
    rcases lt_or_gt_of_ne havg with hlt | hgt
    · rw [ite_eq_right_iff.mpr (fun nh ↦ (not_lt_of_gt hlt nh).elim)]
      have hpclt : p j + c < 0 := by linarith
      refine (hasDerivAt_const (p j) (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds (by linarith : p j < -c)] with t ht
      have ht0 : t + c ≤ 0 := by linarith [mem_Iio.mp ht]
      rw [pdsAvgPenalty_def, hsum_eq t, max_eq_right ht0, mul_zero]
    · rw [ite_eq_left_iff.mpr (fun nh ↦ (nh hgt).elim)]
      have hpcgt : 0 < p j + c := by linarith
      have hlin := ((hasDerivAt_id (p j)).add_const c).const_mul υ
      refine (hlin.congr_of_eventuallyEq ?_).congr_deriv (by ring)
      filter_upwards [Ioi_mem_nhds (by linarith : -c < p j)] with t ht
      have ht0 : 0 ≤ t + c := by linarith [mem_Ioi.mp ht]
      rw [pdsAvgPenalty_def, hsum_eq t, max_eq_left ht0]; dsimp
  let cNu : ℝ := ∑ i ∈ Finset.univ.erase j, ν i * pdsNonnegPenalty p i
  have hnu_lin : HasDerivAt
      (fun t ↦ ∑ i : Fin S, ν i * pdsNonnegPenalty (Function.update p j t) i) 0 (p j) := by
    refine (hasDerivAt_const (p j) cNu).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hpj] with t ht
    rw [← Finset.add_sum_erase Finset.univ
        (fun i ↦ ν i * pdsNonnegPenalty (Function.update p j t) i) (Finset.mem_univ j),
      pdsNonnegPenalty_def, Function.update_self,
      max_eq_right (neg_nonpos.mpr (mem_Ioi.mp ht).le), mul_zero, zero_add]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [pdsNonnegPenalty_def, pdsNonnegPenalty_def,
        Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hpen_sq := (hasDerivAt_pdsAvgPenalty_sq_coord S Pavg p j).const_mul β
  have hnu_sq := (hasDerivAt_pdsNonnegPenalty_sq_coord p j).const_mul β
  have hnu_sq_zero : β * (-2 * pdsNonnegPenalty p j) = 0 := by
    rw [pdsNonnegPenalty_def, max_eq_right (neg_nonpos.mpr hpj.le)]; ring
  rw [hnu_sq_zero] at hnu_sq
  have htot := ((hneg_gain.add hpen_lin).add hnu_lin).add (hpen_sq.add hnu_sq)
  refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · dsimp only [Pi.add_apply, Pi.neg_apply]
    rw [pdsAugmentedLagrangian_def]
    ring
  · rw [pdsAugmentedLagrangianPowerDeriv_def]; ring

/-- Exact closed-form primal coordinate update formula matching `pdsUpdateStep` on the smooth
locus (`0 < st.power j`, `∑ i, st.power i ≠ S * Pavg`). -/
theorem pdsUpdateStep_power_eq (r : RydbergReceiver) (s : LfmLink)
    (τ' Pavg β stepLen : ℝ) {S : ℕ} (st : PdsIterate S) (j : Fin S)
    (hpj : 0 < st.power j) (havg : ∑ i : Fin S, st.power i ≠ (S : ℝ) * Pavg)
    (hv : 0 < r.vIn) (hmu : r.mu34 ≠ 0) (hhb : r.hbar ≠ 0)
    (hq : 0 < r.chargeQ) (hR : 0 < r.loadImpedance) (hetn : 0 ≤ r.etnFieldSq)
    (hC2 : 0 < coeffC2 r.atomic) (hZ : 0 < s.vacuumImpedance) (hGt : 0 ≤ s.txGainTarget)
    (hGr : 0 < s.txGainRef) (hh' : refChannelFading s ≠ 0) :
    (pdsUpdateStep r s τ' Pavg β stepLen S st).power j =
      st.power j - stepLen *
        pdsAugmentedLagrangianPowerDeriv r s τ' Pavg β st.power st.upsilon j := by
  rw [pdsUpdateStep_def]; dsimp only
  rw [(hasDerivAt_pdsAugmentedLagrangian_power_coord r s τ' Pavg β st.power st.upsilon st.nu j
    hpj havg hv hmu hhb hq hR hetn hC2 hZ hGt hGr hh').deriv]

/-! ### Section VI (Table I): End-to-End Intended-Domain Physical Synthesis -/

/-- Four-level Cs Rydberg atomic parameters reflecting Table I (`γ₃ = γ₄ = 0`, distinct
non-unit rationals at Mrad/s scale: `Ω_p ≈ 2π×5.8`, `Ω_c ≈ 2π×1`, `γ₂ ≈ 2π×5.2`). -/
noncomputable def physicalAtom : RydbergFourLevel where
  omegaP := 182 / 5
  omegaC := 31 / 5
  omegaRF := 12
  deltaRF := 5 / 2
  gamma2 := 163 / 5
  gamma3 := 0
  gamma4 := 0

/-- Receiver optical/electronic parameters reflecting Table I (distinct non-unit positive
rationals, with `R_T = 2000 Ω`). -/
noncomputable def physicalReceiver : RydbergReceiver where
  atomic := physicalAtom
  constC0 := 4 / 5
  vIn := 7 / 4
  mu34 := 7 / 2
  hbar := 11 / 10
  chargeQ := 3 / 10
  loadImpedance := 2000
  etnFieldSq := 1 / 5

/-- LFM self-heterodyne link parameters reflecting Table I (`T = 1 ms`, `B ≈ 150 MHz`,
`ω₀, ω₃₄ ≈ 2π×3.212 GHz`, `G_tx = 10`, distinct non-unit positive rationals). -/
noncomputable def physicalLink : LfmLink where
  durationT := 1 / 1000
  omega0 := 20181
  alpha := 942000
  omega34 := 20183
  speedOfLight := 299792458
  vacuumImpedance := 377
  txGainTarget := 10
  txGainRef := 1 / 500
  targetCrossSection := 11
  refDistance := 5 / 4

private lemma refChannelFading_ne_zero_of_ne_zero (s : LfmLink) (hL' : s.refDistance ≠ 0) :
    refChannelFading s ≠ 0 := by
  rw [refChannelFading_def, one_div]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hL2 : 0 < s.refDistance ^ 2 := sq_pos_of_ne_zero hL'
  exact inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'

private lemma upsilonGain_neg_of_pos (r : RydbergReceiver) (Ω Δ : ℝ)
    (hΩ : 0 < Ω) (hv : 0 < r.vIn) (hc0 : 0 < r.constC0)
    (hb1 : 0 < coeffB1 r.atomic) (hC2 : 0 < coeffC2 r.atomic) :
    upsilonGain r Ω Δ < 0 := by
  rw [upsilonGain_def]
  have hC1 : 0 ≤ coeffC1 r.atomic := by rw [coeffC1_def]; positivity
  have hC3 : 0 ≤ coeffC3 r.atomic := by rw [coeffC3_def]; positivity
  have hmid : 0 < coeffC2 r.atomic * Ω ^ 2 := mul_pos hC2 (sq_pos_of_pos hΩ)
  have hnum : 0 < Ω ^ 3 * (coeffC2 r.atomic * Ω ^ 2 + 2 * coeffC3 r.atomic * Δ ^ 2) := by
    have hsum : 0 < coeffC2 r.atomic * Ω ^ 2 + 2 * coeffC3 r.atomic * Δ ^ 2 := by
      linarith [mul_nonneg hC3 (sq_nonneg Δ)]
    exact mul_pos (pow_pos hΩ 3) hsum
  have hden : 0 < (coeffC1 r.atomic * Ω ^ 4 + coeffC2 r.atomic * Ω ^ 2 +
      coeffC3 r.atomic * Δ ^ 2) ^ 2 := by
    have hd : 0 < coeffC1 r.atomic * Ω ^ 4 + coeffC2 r.atomic * Ω ^ 2 +
        coeffC3 r.atomic * Δ ^ 2 := by
      linarith [mul_nonneg hC1 (pow_nonneg hΩ.le 4), mul_nonneg hC3 (sq_nonneg Δ)]
    exact sq_pos_of_pos hd
  have hexp : 0 < Real.exp (-readoutExponent r Ω Δ) := Real.exp_pos _
  have hpos_fac : 0 < 2 * r.vIn * coeffB1 r.atomic * r.constC0 * Real.exp (-readoutExponent r Ω Δ) *
      (Ω ^ 3 * (coeffC2 r.atomic * Ω ^ 2 + 2 * coeffC3 r.atomic * Δ ^ 2)) /
      (coeffC1 r.atomic * Ω ^ 4 + coeffC2 r.atomic * Ω ^ 2 + coeffC3 r.atomic * Δ ^ 2) ^ 2 := by
    positivity
  linarith [show -2 * r.vIn * coeffB1 r.atomic * r.constC0 * Real.exp (-readoutExponent r Ω Δ) *
      (Ω ^ 3 * (coeffC2 r.atomic * Ω ^ 2 + 2 * coeffC3 r.atomic * Δ ^ 2)) /
      (coeffC1 r.atomic * Ω ^ 4 + coeffC2 r.atomic * Ω ^ 2 + coeffC3 r.atomic * Δ ^ 2) ^ 2 =
    -(2 * r.vIn * coeffB1 r.atomic * r.constC0 * Real.exp (-readoutExponent r Ω Δ) *
      (Ω ^ 3 * (coeffC2 r.atomic * Ω ^ 2 + 2 * coeffC3 r.atomic * Δ ^ 2)) /
      (coeffC1 r.atomic * Ω ^ 4 + coeffC2 r.atomic * Ω ^ 2 + coeffC3 r.atomic * Δ ^ 2) ^ 2) by
    ring]

private lemma normalizedGain_ne_zero_of_pos (r : RydbergReceiver) (s : LfmLink) (Ptx Ω Δ : ℝ)
    (hP : 0 < Ptx) (hΩ : 0 < Ω) (hv : 0 < r.vIn) (hc0 : 0 < r.constC0)
    (hmu : 0 < r.mu34) (hhb : 0 < r.hbar) (hq : 0 < r.chargeQ) (hR : 0 < r.loadImpedance)
    (hetn : 0 ≤ r.etnFieldSq) (hb1 : 0 < coeffB1 r.atomic) (hC2 : 0 < coeffC2 r.atomic)
    (hZ : 0 < s.vacuumImpedance) (hGt : 0 < s.txGainTarget) :
    normalizedGain r s Ptx Ω Δ ≠ 0 := by
  rw [normalizedGain_def]
  have hups := (upsilonGain_neg_of_pos r Ω Δ hΩ hv hc0 hb1 hC2).ne
  have hsig : 0 < totalNoiseSpectralDensity r Ω Δ := by
    rw [totalNoiseSpectralDensity_def, etnSpectralDensity_def, itnSpectralDensity_def]
    have hpi := piReadout_pos r hv Ω Δ
    positivity
  have hnum :
      r.mu34 * upsilonGain r Ω Δ * Real.sqrt (2 * s.vacuumImpedance * Ptx * s.txGainTarget) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hmu.ne' hups) (Real.sqrt_pos.mpr (by positivity)).ne'
  have hden : r.hbar * Real.sqrt (totalNoiseSpectralDensity r Ω Δ) ≠ 0 :=
    mul_ne_zero hhb.ne' (Real.sqrt_pos.mpr hsig).ne'
  exact div_ne_zero hnum hden

private lemma continuous_itnOptGain (r : RydbergReceiver) (s : LfmLink) (τ' : ℝ)
    (hv : 0 < r.vIn) (hmu : 0 < r.mu34) (hhb : 0 < r.hbar) (hq : 0 < r.chargeQ)
    (hR : 0 < r.loadImpedance) (hetn : 0 ≤ r.etnFieldSq) (hC1 : 0 < coeffC1 r.atomic)
    (hC2 : 0 < coeffC2 r.atomic) (hC3 : 0 < coeffC3 r.atomic)
    (hZ : 0 < s.vacuumImpedance) (hGr : 0 < s.txGainRef) (hh' : refChannelFading s ≠ 0) :
    Continuous (fun t ↦
      normalizedGain r s (itnOptPower r s (selfHetInstDetuning s τ' t))
        (refRabiFreq r s (itnOptPower r s (selfHetInstDetuning s τ' t)))
        (selfHetInstDetuning s τ' t)) := by
  let Δ : ℝ → ℝ := fun t ↦ selfHetInstDetuning s τ' t
  let P : ℝ → ℝ := fun t ↦ itnOptPower r s (Δ t)
  let Ω : ℝ → ℝ := fun t ↦ refRabiFreq r s (P t)
  have hΔ : Continuous Δ := by
    rw [show Δ = fun t ↦ s.alpha * t + (-s.alpha * τ' + s.omega0 - s.omega34) by
      ext t; exact selfHetInstDetuning_eq s τ' t]
    exact (continuous_const.mul continuous_id).add continuous_const
  have hP : Continuous P := (itnOptPower_continuous r s hC1.ne' hC3).comp hΔ
  have hk2 : 0 < k2Param r := k2Param_pos r hC1.ne' hC2
  have hΩ_eq : Ω = fun t ↦ max (k2Param r) (Real.sqrt (k1Param r * |Δ t|)) := funext fun t ↦
    refRabiFreq_itnOptPower r s (Δ t) hmu hhb hZ hGr hh' hC1.ne' hC3
  have hΩ : Continuous Ω := by
    rw [hΩ_eq]
    exact continuous_const.max ((continuous_const.mul hΔ.abs).sqrt)
  have hΩpos : ∀ t, 0 < Ω t := fun t ↦ by
    rw [hΩ_eq]; exact lt_of_lt_of_le hk2 (le_max_left _ _)
  have hDpos : ∀ t, 0 < coeffC1 r.atomic * Ω t ^ 4 + coeffC2 r.atomic * Ω t ^ 2 +
      coeffC3 r.atomic * Δ t ^ 2 := fun t ↦ by
    have h1 : 0 < coeffC1 r.atomic * Ω t ^ 4 := mul_pos hC1 (pow_pos (hΩpos t) 4)
    have h2 : 0 ≤ coeffC2 r.atomic * Ω t ^ 2 := mul_nonneg hC2.le (sq_nonneg _)
    have h3 : 0 ≤ coeffC3 r.atomic * Δ t ^ 2 := mul_nonneg hC3.le (sq_nonneg _)
    linarith
  have hread : Continuous (fun t ↦ readoutExponent r (Ω t) (Δ t)) := by
    rw [show (fun t ↦ readoutExponent r (Ω t) (Δ t)) = fun t ↦
        coeffB1 r.atomic * r.constC0 * Ω t ^ 4 /
          (coeffC1 r.atomic * Ω t ^ 4 + coeffC2 r.atomic * Ω t ^ 2 +
            coeffC3 r.atomic * Δ t ^ 2) by ext t; rw [readoutExponent_def]]
    exact (continuous_const.mul (hΩ.pow 4)).div
      (((continuous_const.mul (hΩ.pow 4)).add (continuous_const.mul (hΩ.pow 2))).add
        (continuous_const.mul (hΔ.pow 2))) fun t ↦ (hDpos t).ne'
  have hpi : Continuous (fun t ↦ piReadout r (Ω t) (Δ t)) := by
    rw [show (fun t ↦ piReadout r (Ω t) (Δ t)) = fun t ↦
        r.vIn * Real.exp (-readoutExponent r (Ω t) (Δ t)) by ext t; rw [piReadout_def]]
    exact continuous_const.mul (Real.continuous_exp.comp hread.neg)
  have hups : Continuous (fun t ↦ upsilonGain r (Ω t) (Δ t)) := by
    rw [show (fun t ↦ upsilonGain r (Ω t) (Δ t)) = fun t ↦
        -2 * r.vIn * coeffB1 r.atomic * r.constC0 * Real.exp (-readoutExponent r (Ω t) (Δ t)) *
          (Ω t ^ 3 * (coeffC2 r.atomic * Ω t ^ 2 + 2 * coeffC3 r.atomic * Δ t ^ 2)) /
          (coeffC1 r.atomic * Ω t ^ 4 + coeffC2 r.atomic * Ω t ^ 2 +
            coeffC3 r.atomic * Δ t ^ 2) ^ 2 by ext t; rw [upsilonGain_def]]
    exact ((continuous_const.mul (Real.continuous_exp.comp hread.neg)).mul
        ((hΩ.pow 3).mul ((continuous_const.mul (hΩ.pow 2)).add
          (continuous_const.mul (hΔ.pow 2))))).div
      ((((continuous_const.mul (hΩ.pow 4)).add (continuous_const.mul (hΩ.pow 2))).add
        (continuous_const.mul (hΔ.pow 2))).pow 2) fun t ↦ pow_ne_zero 2 (hDpos t).ne'
  have hsig2 : Continuous (fun t ↦ totalNoiseSpectralDensity r (Ω t) (Δ t)) := by
    rw [show (fun t ↦ totalNoiseSpectralDensity r (Ω t) (Δ t)) = fun t ↦
        (r.mu34 / r.hbar) ^ 2 * upsilonGain r (Ω t) (Δ t) ^ 2 * r.etnFieldSq +
          r.chargeQ * r.loadImpedance * piReadout r (Ω t) (Δ t) by
      ext t; rw [totalNoiseSpectralDensity_def, etnSpectralDensity_def, itnSpectralDensity_def]]
    exact ((continuous_const.mul (hups.pow 2)).mul continuous_const).add
      (continuous_const.mul hpi)
  have hsig2_pos : ∀ t, 0 < totalNoiseSpectralDensity r (Ω t) (Δ t) := fun t ↦ by
    rw [totalNoiseSpectralDensity_def, etnSpectralDensity_def, itnSpectralDensity_def]
    have := piReadout_pos r hv (Ω t) (Δ t)
    positivity
  rw [show (fun t ↦ normalizedGain r s (P t) (Ω t) (Δ t)) = fun t ↦
      r.mu34 * upsilonGain r (Ω t) (Δ t) *
        Real.sqrt (2 * s.vacuumImpedance * P t * s.txGainTarget) /
        (r.hbar * Real.sqrt (totalNoiseSpectralDensity r (Ω t) (Δ t))) by
    ext t; rw [normalizedGain_def]]
  exact ((continuous_const.mul hups).mul
      (((continuous_const.mul hP).mul continuous_const).sqrt)).div
    (continuous_const.mul hsig2.sqrt) fun t ↦
      mul_ne_zero hhb.ne' (Real.sqrt_pos.mpr (hsig2_pos t)).ne'

/-- Non-degenerate `S = 2` PDS iterate witness on the Table I physical system with `Pavg = 3 / 2`
satisfying `0 < st.power j`, `∑ i, st.power i ≠ 2 * Pavg`, and `0 < pdsAvgPenalty`. -/
noncomputable def pdsSampleIterate : PdsIterate 2 where
  power := ![1, 3]
  upsilon := 1 / 2
  nu := ![1 / 4, 1 / 3]

/-- Verification of all three exact PDS update rules (`upsilon`, `nu`, and smooth-locus `power`
from eqs. `(1833)–(1852)`) on the concrete `S = 2` Table I witness `pdsSampleIterate`. -/
theorem pdsSampleIterate_updates :
    let τ' : ℝ := 1 / 1000000
    let Pavg : ℝ := 3 / 2
    let β : ℝ := 1 / 10
    let stepLen : ℝ := 1 / 100
    let st' := pdsUpdateStep physicalReceiver physicalLink τ' Pavg β stepLen 2 pdsSampleIterate
    pdsAvgPenalty 2 Pavg pdsSampleIterate.power = 1 ∧
      st'.upsilon = pdsSampleIterate.upsilon + stepLen * 1 ∧
      (∀ j : Fin 2, st'.nu j = pdsSampleIterate.nu j) ∧
      (∀ j : Fin 2,
        st'.power j = pdsSampleIterate.power j -
          stepLen * pdsAugmentedLagrangianPowerDeriv physicalReceiver physicalLink τ' Pavg β
            pdsSampleIterate.power pdsSampleIterate.upsilon j) := by
  dsimp only
  have hpen : pdsAvgPenalty 2 (3 / 2) pdsSampleIterate.power = 1 := by
    rw [pdsAvgPenalty_def, Fin.sum_univ_two]
    norm_num [pdsSampleIterate]
  have hnu0 : ∀ j : Fin 2, pdsNonnegPenalty pdsSampleIterate.power j = 0 := fun j ↦ by
    rw [pdsNonnegPenalty_def]
    fin_cases j <;> norm_num [pdsSampleIterate]
  have havg : ∑ i : Fin 2, pdsSampleIterate.power i ≠ (2 : ℝ) * (3 / 2) := by
    rw [Fin.sum_univ_two]; norm_num [pdsSampleIterate]
  have hpj : ∀ j : Fin 2, 0 < pdsSampleIterate.power j := fun j ↦ by
    fin_cases j <;> norm_num [pdsSampleIterate]
  have hC2 : 0 < coeffC2 physicalReceiver.atomic := by
    rw [coeffC2_def]; norm_num [physicalReceiver, physicalAtom]
  have hh' : refChannelFading physicalLink ≠ 0 :=
    refChannelFading_ne_zero_of_ne_zero physicalLink (by norm_num [physicalLink])
  refine ⟨hpen, ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [pdsUpdateStep_upsilon_eq, hpen]
  · rw [pdsUpdateStep_nu_eq, hnu0 j, mul_zero, add_zero]
  · exact pdsUpdateStep_power_eq physicalReceiver physicalLink (1 / 1000000) (3 / 2) (1 / 10)
      (1 / 100) pdsSampleIterate j (hpj j) havg (by norm_num [physicalReceiver])
      (by norm_num [physicalReceiver]) (by norm_num [physicalReceiver])
      (by norm_num [physicalReceiver]) (by norm_num [physicalReceiver])
      (by norm_num [physicalReceiver]) hC2 (by norm_num [physicalLink])
      (by norm_num [physicalLink]) (by norm_num [physicalLink]) hh'

/-- **End-to-End Intended-Domain Physical Synthesis (Table I)**:
Simultaneously establishes on the single physical system `(physicalAtom, physicalReceiver,
physicalLink)` all six pillars of the paper:
1. Steady-state Lindblad density matrix validity and annihilation (`γ₃ = γ₄ = 0`),
2. Optical readout differentiability `∂_Ω Π = Υ`,
3. Positive `totalSNR` and harmonic-sum law `snr_eq_harmonic_sum`,
4. Joint satisfaction and conclusions of `theorem1` and `theorem2`,
5. Continuity and global nonvanishing of the ITN-limited trajectory gain `ϱ_opt`, yielding
   `PosDef` of `selfHetFIM`, Proposition 1 delay CRLB positivity, and strict Cauchy–Schwarz
   variance moment gap,
6. Existence of a feasible maximizer `pStar` for problem `(eq:apc)` (`S = 2`, `Pavg = 3/2`)
   with strictly positive maximal objective `avgSquaredGain pStar > 0`. -/
theorem end_to_end_selfHet_synthesis :
    let τ' : ℝ := 1 / 1000000
    let τ : ℝ := 1 / 500
    let Pavg : ℝ := 3 / 2
    let T : ℝ := physicalLink.durationT
    let h : ℝ := targetChannelFading physicalLink 500
    let ω : ℝ := selfHetBeatFreq physicalLink τ τ'
    let φ : ℝ := selfHetPhaseOffset physicalLink τ τ'
    let P_opt : ℝ → ℝ := fun t ↦
      itnOptPower physicalReceiver physicalLink (selfHetInstDetuning physicalLink τ' t)
    let ϱ_opt : ℝ → ℝ := fun t ↦
      normalizedGain physicalReceiver physicalLink (P_opt t)
        (refRabiFreq physicalReceiver physicalLink (P_opt t))
        (selfHetInstDetuning physicalLink τ' t)
    (steadyStateDensity physicalAtom).IsDensityMatrix ∧
      lindbladRHS physicalAtom (steadyStateDensity physicalAtom) = 0 ∧
      HasDerivAt (fun x ↦ piReadout physicalReceiver x physicalAtom.deltaRF)
        (upsilonGain physicalReceiver physicalAtom.omegaRF physicalAtom.deltaRF)
        physicalAtom.omegaRF ∧
      (0 < totalSNR physicalReceiver physicalLink Pavg h
        (refRabiFreq physicalReceiver physicalLink Pavg) (selfHetInstDetuning physicalLink τ' 0) ∧
        totalSNR physicalReceiver physicalLink Pavg h
          (refRabiFreq physicalReceiver physicalLink Pavg) (selfHetInstDetuning physicalLink τ' 0) =
          etnSNR physicalReceiver physicalLink Pavg h *
            itnSNR physicalReceiver physicalLink Pavg h
              (refRabiFreq physicalReceiver physicalLink Pavg)
              (selfHetInstDetuning physicalLink τ' 0) /
            (etnSNR physicalReceiver physicalLink Pavg h +
              itnSNR physicalReceiver physicalLink Pavg h
                (refRabiFreq physicalReceiver physicalLink Pavg)
                (selfHetInstDetuning physicalLink τ' 0))) ∧
      (0 < physicalReceiver.vIn ∧ 0 < physicalReceiver.constC0 ∧
        0 < coeffB1 physicalReceiver.atomic ∧ 0 < coeffC1 physicalReceiver.atomic ∧
        0 < coeffC2 physicalReceiver.atomic ∧ 0 < coeffC3 physicalReceiver.atomic) ∧
      (∀ Δ ≠ 0, ∀ Ω ≥ 0, Ω ≠ Real.sqrt (k1Param physicalReceiver * |Δ|) →
        xiKernel physicalReceiver.constC0 (coeffB1 physicalReceiver.atomic)
          (coeffC1 physicalReceiver.atomic) (coeffC3 physicalReceiver.atomic) (Ω ^ 4 / Δ ^ 2) <
        xiKernel physicalReceiver.constC0 (coeffB1 physicalReceiver.atomic)
          (coeffC1 physicalReceiver.atomic) (coeffC3 physicalReceiver.atomic)
          (k1Param physicalReceiver ^ 2)) ∧
      (∀ Ω ≥ 0, Ω ≠ k2Param physicalReceiver →
        kappaSensitivity physicalReceiver Ω 0 <
          kappaSensitivity physicalReceiver (k2Param physicalReceiver) 0) ∧
      (Continuous ϱ_opt ∧ (∀ t, ϱ_opt t ≠ 0) ∧
        (selfHetFIM ϱ_opt T h ω φ).PosDef ∧
        (Tendsto (fun w : ℝ ↦ ((selfHetFIM ϱ_opt T h w φ)⁻¹ 1 1) / physicalLink.alpha ^ 2)
          (cocompact ℝ)
          (𝓝 (2 * varrhoMoment0 ϱ_opt T /
            (physicalLink.alpha ^ 2 * h ^ 2 *
              (varrhoMoment0 ϱ_opt T * varrhoMoment2 ϱ_opt T -
                varrhoMoment1 ϱ_opt T ^ 2)))) ∧
          0 < 2 * varrhoMoment0 ϱ_opt T /
            (physicalLink.alpha ^ 2 * h ^ 2 *
              (varrhoMoment0 ϱ_opt T * varrhoMoment2 ϱ_opt T -
                varrhoMoment1 ϱ_opt T ^ 2))) ∧
        0 < varrhoMoment0 ϱ_opt T * varrhoMoment2 ϱ_opt T - varrhoMoment1 ϱ_opt T ^ 2) ∧
      (∃ pStar ∈ practicalPowerFeasible 2 Pavg,
        IsMaxOn (avgSquaredGain physicalReceiver physicalLink τ' 2)
          (practicalPowerFeasible 2 Pavg) pStar ∧
        0 < avgSquaredGain physicalReceiver physicalLink τ' 2 pStar) := by
  dsimp only
  have hv : 0 < physicalReceiver.vIn := by norm_num [physicalReceiver]
  have hc0 : 0 < physicalReceiver.constC0 := by norm_num [physicalReceiver]
  have hmu : 0 < physicalReceiver.mu34 := by norm_num [physicalReceiver]
  have hhb : 0 < physicalReceiver.hbar := by norm_num [physicalReceiver]
  have hq : 0 < physicalReceiver.chargeQ := by norm_num [physicalReceiver]
  have hR : 0 < physicalReceiver.loadImpedance := by norm_num [physicalReceiver]
  have hetn : 0 < physicalReceiver.etnFieldSq := by norm_num [physicalReceiver]
  have hb1 : 0 < coeffB1 physicalReceiver.atomic := by
    rw [coeffB1_def]; norm_num [physicalReceiver, physicalAtom]
  have hC1 : 0 < coeffC1 physicalReceiver.atomic := by
    rw [coeffC1_def]; norm_num [physicalReceiver, physicalAtom]
  have hC2 : 0 < coeffC2 physicalReceiver.atomic := by
    rw [coeffC2_def]; norm_num [physicalReceiver, physicalAtom]
  have hC3 : 0 < coeffC3 physicalReceiver.atomic := by
    rw [coeffC3_def]; norm_num [physicalReceiver, physicalAtom]
  have hT : 0 < physicalLink.durationT := by norm_num [physicalLink]
  have hZ : 0 < physicalLink.vacuumImpedance := by norm_num [physicalLink]
  have hGt : 0 < physicalLink.txGainTarget := by norm_num [physicalLink]
  have hGr : 0 < physicalLink.txGainRef := by norm_num [physicalLink]
  have hα : physicalLink.alpha ≠ 0 := by norm_num [physicalLink]
  have hh' : refChannelFading physicalLink ≠ 0 :=
    refChannelFading_ne_zero_of_ne_zero physicalLink (by norm_num [physicalLink])
  have hh_pos : 0 < targetChannelFading physicalLink 500 := by
    rw [targetChannelFading_def]
    have hcs : 0 < physicalLink.targetCrossSection := by norm_num [physicalLink]
    have hpi : 0 < Real.pi := Real.pi_pos
    exact Real.sqrt_pos.mpr (by positivity)
  have hω : selfHetBeatFreq physicalLink (1 / 500) (1 / 1000000) ≠ 0 := by
    rw [selfHetBeatFreq_def]; norm_num [physicalLink]
  have hden_ss : 0 < steadyDenom physicalAtom :=
    steadyDenom_pos_of_omegaP_omegaRF physicalAtom (by norm_num [physicalAtom])
      (by norm_num [physicalAtom])
  have hden_op : coeffC1 physicalReceiver.atomic * physicalAtom.omegaRF ^ 4 +
      coeffC2 physicalReceiver.atomic * physicalAtom.omegaRF ^ 2 +
      coeffC3 physicalReceiver.atomic * physicalAtom.deltaRF ^ 2 ≠ 0 := by
    have hpos_op : 0 < physicalAtom.omegaRF := by norm_num [physicalAtom]
    have h2 : 0 < coeffC2 physicalReceiver.atomic * physicalAtom.omegaRF ^ 2 :=
      mul_pos hC2 (sq_pos_of_pos hpos_op)
    have hsum : 0 < coeffC1 physicalReceiver.atomic * physicalAtom.omegaRF ^ 4 +
        coeffC2 physicalReceiver.atomic * physicalAtom.omegaRF ^ 2 +
        coeffC3 physicalReceiver.atomic * physicalAtom.deltaRF ^ 2 := by
      linarith [mul_nonneg hC1.le (pow_nonneg hpos_op.le 4),
        mul_nonneg hC3.le (sq_nonneg physicalAtom.deltaRF)]
    exact hsum.ne'
  have hPavg : (0 : ℝ) < 3 / 2 := by norm_num
  have hOm_avg : 0 < refRabiFreq physicalReceiver physicalLink (3 / 2) := by
    rw [refRabiFreq_def, refFieldAmp_def]
    have hh'2 : 0 < refChannelFading physicalLink ^ 2 := sq_pos_of_ne_zero hh'
    exact mul_pos (div_pos hmu hhb) (Real.sqrt_pos.mpr (by positivity))
  let Δ0 : ℝ := selfHetInstDetuning physicalLink (1 / 1000000) 0
  have hnorm_avg : normalizedGain physicalReceiver physicalLink (3 / 2)
      (refRabiFreq physicalReceiver physicalLink (3 / 2)) Δ0 ≠ 0 :=
    normalizedGain_ne_zero_of_pos physicalReceiver physicalLink (3 / 2)
      (refRabiFreq physicalReceiver physicalLink (3 / 2)) Δ0 hPavg
      hOm_avg hv hc0 hmu hhb hq hR hetn.le hb1 hC2 hZ hGt
  have hups_avg : upsilonGain physicalReceiver
      (refRabiFreq physicalReceiver physicalLink (3 / 2)) Δ0 ≠ 0 :=
    (upsilonGain_neg_of_pos physicalReceiver
      (refRabiFreq physicalReceiver physicalLink (3 / 2)) Δ0 hOm_avg hv hc0 hb1 hC2).ne
  have hitn_avg : 0 < itnSpectralDensity physicalReceiver
      (refRabiFreq physicalReceiver physicalLink (3 / 2)) Δ0 := by
    rw [itnSpectralDensity_def]
    exact mul_pos (mul_pos hq hR) (piReadout_pos physicalReceiver hv _ _)
  have hfield_avg :
      0 < sensingFieldAmp physicalLink (3 / 2) (targetChannelFading physicalLink 500) ^ 2 := by
    rw [sensingFieldAmp_def, Real.sq_sqrt (by positivity)]
    have hh2 := sq_pos_of_pos hh_pos
    positivity
  have ht1 := theorem1 physicalReceiver hv hc0 hb1 hC1 hC3
  have ht2 := theorem2 physicalReceiver hv hc0 hb1 hC1 hC2
  let P_opt : ℝ → ℝ := fun t ↦
    itnOptPower physicalReceiver physicalLink (selfHetInstDetuning physicalLink (1 / 1000000) t)
  let ϱ_opt : ℝ → ℝ := fun t ↦
    normalizedGain physicalReceiver physicalLink (P_opt t)
      (refRabiFreq physicalReceiver physicalLink (P_opt t))
      (selfHetInstDetuning physicalLink (1 / 1000000) t)
  have hcont_opt : Continuous ϱ_opt :=
    continuous_itnOptGain physicalReceiver physicalLink (1 / 1000000) hv hmu hhb hq hR hetn.le
      hC1 hC2 hC3 hZ hGr hh'
  have hk1 : 0 < k1Param physicalReceiver := k1Param_pos physicalReceiver hC1.ne' hC3
  have hk2 : 0 < k2Param physicalReceiver := k2Param_pos physicalReceiver hC1.ne' hC2
  have hP_pos : ∀ t, 0 < P_opt t := fun t ↦ by
    dsimp [P_opt]
    rw [itnOptPower_eq_max physicalReceiver physicalLink _ hk1, powerFromRefRabi_def]
    have hmax : 0 < max (k2Param physicalReceiver)
        (Real.sqrt (k1Param physicalReceiver *
          |selfHetInstDetuning physicalLink (1 / 1000000) t|)) :=
      lt_of_lt_of_le hk2 (le_max_left _ _)
    have hh'2 : 0 < refChannelFading physicalLink ^ 2 := sq_pos_of_ne_zero hh'
    exact div_pos (mul_pos (sq_pos_of_pos hhb) (sq_pos_of_pos hmax)) (by positivity)
  have hΩ_pos : ∀ t, 0 < refRabiFreq physicalReceiver physicalLink (P_opt t) := fun t ↦ by
    dsimp [P_opt]
    rw [refRabiFreq_itnOptPower physicalReceiver physicalLink _ hmu hhb hZ hGr hh' hC1.ne' hC3]
    exact lt_of_lt_of_le hk2 (le_max_left _ _)
  have hne_opt : ∀ t, ϱ_opt t ≠ 0 := fun t ↦
    normalizedGain_ne_zero_of_pos physicalReceiver physicalLink (P_opt t)
      (refRabiFreq physicalReceiver physicalLink (P_opt t))
      (selfHetInstDetuning physicalLink (1 / 1000000) t)
      (hP_pos t) (hΩ_pos t) hv hc0 hmu hhb hq hR hetn.le hb1 hC2 hZ hGt
  have hne_Icc : ∃ t₀ ∈ Icc (0 : ℝ) physicalLink.durationT, ϱ_opt t₀ ≠ 0 :=
    ⟨0, ⟨le_rfl, hT.le⟩, hne_opt 0⟩
  have hcs := cauchySchwarz_varrhoMoment ϱ_opt physicalLink.durationT hT hcont_opt.continuousOn
    hne_Icc
  obtain ⟨pStar, hpStar_mem, hpStar_max⟩ := exists_isMaxOn_avgSquaredGain physicalReceiver
    physicalLink (1 / 1000000) (3 / 2) 2 hPavg.le hv hhb.ne' hq hR hetn.le hC2 hC3
  let p₀ : Fin 2 → ℝ := fun _ ↦ 3 / 2
  have hp₀_mem : p₀ ∈ practicalPowerFeasible 2 (3 / 2) := by
    rw [practicalPowerFeasible_def]
    refine ⟨?_, fun _ ↦ hPavg.le⟩
    rw [Fin.sum_univ_two]
    dsimp [p₀]
    linarith
  have hp₀_pos : 0 < avgSquaredGain physicalReceiver physicalLink (1 / 1000000) 2 p₀ := by
    rw [avgSquaredGain_def, Fin.sum_univ_two]
    have hterm : ∀ i : Fin 2, 0 < normalizedGain physicalReceiver physicalLink (p₀ i)
        (refRabiFreq physicalReceiver physicalLink (p₀ i))
        (selfHetInstDetuning physicalLink (1 / 1000000)
          (discreteSampleTime physicalLink 2 i)) ^ 2 :=
      fun i ↦ sq_pos_of_ne_zero (normalizedGain_ne_zero_of_pos physicalReceiver physicalLink
        (3 / 2) (refRabiFreq physicalReceiver physicalLink (3 / 2)) _ hPavg hOm_avg hv hc0
        hmu hhb hq hR hetn.le hb1 hC2 hZ hGt)
    have h0 := hterm 0
    have h1 := hterm 1
    dsimp [p₀] at h0 h1 ⊢
    positivity
  refine ⟨isDensityMatrix_steadyStateDensity physicalAtom hden_ss,
    lindbladRHS_steadyStateDensity physicalAtom rfl rfl,
    hasDerivAt_piReadout physicalReceiver physicalAtom.omegaRF physicalAtom.deltaRF hden_op,
    ⟨?_, snr_eq_harmonic_sum physicalReceiver physicalLink (3 / 2)
      (targetChannelFading physicalLink 500)
      (refRabiFreq physicalReceiver physicalLink (3 / 2)) Δ0 hPavg.le hZ.le hGt.le
      hmu.ne' hhb.ne' hups_avg hetn hitn_avg hfield_avg hT⟩,
    ⟨hv, hc0, hb1, hC1, hC2, hC3⟩, ht1.1, ht2.1,
    ⟨hcont_opt, hne_opt,
      posDef_selfHetFIM ϱ_opt physicalLink.durationT (targetChannelFading physicalLink 500)
        (selfHetBeatFreq physicalLink (1 / 500) (1 / 1000000))
        (selfHetPhaseOffset physicalLink (1 / 500) (1 / 1000000))
        hT hh_pos.ne' hω hcont_opt.continuousOn hne_Icc,
      proposition1_crlb_tau ϱ_opt physicalLink.durationT (targetChannelFading physicalLink 500)
        (selfHetPhaseOffset physicalLink (1 / 500) (1 / 1000000)) physicalLink.alpha
        hT hh_pos.ne' hα hcont_opt.continuousOn hne_Icc,
      hcs.2⟩,
    ⟨pStar, hpStar_mem, hpStar_max, lt_of_lt_of_le hp₀_pos (hpStar_max hp₀_mem)⟩⟩
  · rw [totalSNR_def]
    have hn2 := sq_pos_of_ne_zero hnorm_avg
    have hh2 := sq_pos_of_pos hh_pos
    positivity

end Papers.arxiv_2504_21234
