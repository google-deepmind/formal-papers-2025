module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helen E. Read, Giada Risso, Adel Djellouli,
   Katia Bertoldi, Arnaud Lazarus, "Wave-number lock-in in buckled elastic structures: an
   analogue to parametric instabilities", arXiv:2509.01805, https://arxiv.org/abs/2509.01805,
   DOI: https://doi.org/10.1103/56q8-bjw2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_01805.Pendulum
public import Papers.arxiv_2509_01805.Winkler
import Papers.arxiv_2509_01805.BlochStrip

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Hill Harmonic Balance, Periodicity/Quasiperiodicity, and Stability Dichotomy

This module formalizes the Floquet–Hill spectral bridge for the inverted parametric pendulum and
modulated Winkler foundation of `arXiv:2509.01805` under standard Lean axioms:

1. **Hill harmonic-balance bridge**: weighted-summable Floquet Fourier series equivalence for
   `pendulumJ`, finite Hill matrices `pendulumHillMatrix` (`38 × 38` at `M = 9`) and
   `winklerHillMatrix` (`4(2M + 1) × 4(2M + 1)`), truncated polynomial ODE residuals, and first
   time-Brillouin zone reduction into `ODE.IsInFirstBrillouinWindow`.
2. **Non-single-harmonic coupling, lock-in, and quasiperiodicity**: impossibility of
   single-harmonic Hill modes when `p.aBar ≠ 0` or `b.kBar ≠ 0`, `T̄`- and `2T̄`-periodicity under
   integer/half-integer lock-in, and `¬ Function.IsPosPeriodic` for irrational `s.im / Ω̄` with at
   least two nonzero harmonics (automatic for modulated Hill solutions).
3. **IVP vs. BVP stability dichotomy**: unboundedness of nonzero pendulum Floquet modes with
   `0 < s.re`, linear superposition for `IsNondimWinklerSol`, bounded BVP selection despite
   coexisting unstable modes, and an unmodulated critical vs. subcritical comparison.
4. **Compiled source discrepancy witnesses and repairs**: formal witnesses and repairs for the four
   Appendix C discrepancies (`mainPRL.tex` ll. 141, 536, 538, 554, 672).

## Main declarations

* `hasDerivAt_floquetSeries_pendulum_iff_hillApply`, `pendulumHillMatrix`,
  `pendulum_hillMatrix_card`, `pendulum_hillMatrix_card_nine`, `winklerHillMatrix`,
  `winkler_hillMatrix_card`, `pendulum_hasDerivAt_truncFloquetPoly_sub_residual`,
  `winkler_hasDerivAt_truncFloquetPoly_sub_residual`,
  `pendulum_exists_floquetMode_firstBrillouin`, `winkler_exists_floquetMode_firstBrillouin`
* `pendulum_non_single_harmonic_of_aBar_ne_zero`, `winkler_non_single_harmonic_of_kBar_ne_zero`,
  `pendulum_not_isPosPeriodic_of_irrational`, `winkler_not_isPosPeriodic_of_irrational`,
  `pendulum_not_isPosPeriodic_floquetSeries_of_irrational`,
  `winkler_not_isPosPeriodic_floquetSeries_of_irrational`,
  `pendulum_not_isPosPeriodic_hillSol_of_irrational`,
  `winkler_not_isPosPeriodic_hillSol_of_irrational`,
  `pendulum_periodic_of_lockIn`, `winkler_periodic_of_lockIn`
* `pendulum_ivp_unbounded_of_re_pos`, `isNondimWinklerSol_linear_comb`,
  `winkler_bvp_bounded_despite_unstable_mode`,
  `winkler_unmod_critical_bounded_vs_subcritical_unbounded`
* `hillApply_five_modes_zero`, `hillApply_five_modes_neg_one`, `source_erratum_hill_h0_order`,
  `source_erratum_hill_hNeg1_index`, `source_erratum_hill_diag_missing_I`,
  `source_erratum_pendulum_rational_subharmonic`

## Source correspondence

- `mainPRL.tex` (`arXiv:2509.01805`, ll. 139–146 and Appendix C, ll. 456–760).

## Formalization Notes

1. `mainPRL.tex` l. 536: `r^2 J_{-2}` vs. `J_{-2} *ᵥ r 2` (`source_erratum_hill_h0_order`).
2. `mainPRL.tex` l. 538: `J_1 r^2` vs. `J_1 *ᵥ r (-2)` (`source_erratum_hill_hNeg1_index`).
3. `mainPRL.tex` l. 554: `J_0 - 2 Ω I_n` omits `i` (`source_erratum_hill_diag_missing_I`).
4. `mainPRL.tex` ll. 141, 672: claims every `Im(s) / Ω̄ ∈ (0, 0.5)` mode is non-periodic;
   `Im(s) / Ω̄ = 1 / 3` is `3T̄`-periodic (`source_erratum_pendulum_rational_subharmonic`).
-/

public section

open Filter Set
open scoped Matrix Real Topology

namespace Papers.arxiv_2509_01805

/-! ### 1. Pendulum & Winkler Hill Harmonic-Balance Bridge -/

section HarmonicBalanceBridge

/-- **Exact Hill harmonic-balance equivalence for the inverted pendulum.** For `0 < p.omegaBar`
and weighted-summable `r`, `ODE.floquetSeries r p.omegaBar s` solves `Y' = pendulumJ p *ᵥ Y` iff
`ODE.hillApply {-1, 0, 1} (pendulumJMode p) p.omegaBar r h = s • r h` for all `h : ℤ`, yielding a
real solution of `IsNondimPendulumSol p`. -/
theorem hasDerivAt_floquetSeries_pendulum_iff_hillApply {p : InvertedPendulum}
    (hω : 0 < p.omegaBar) {s : ℂ} {r : ℤ → Fin 2 → ℂ}
    (hr : Summable (fun h : ℤ ↦ (|(h : ℝ)| + 1) * ‖r h‖)) :
    ((∀ τ : ℝ, HasDerivAt (ODE.floquetSeries r p.omegaBar s)
        ((pendulumJ p τ).map Complex.ofReal *ᵥ ODE.floquetSeries r p.omegaBar s τ) τ) ↔
      ∀ h : ℤ, ODE.hillApply {-1, 0, 1} (pendulumJMode p) p.omegaBar r h = s • r h) ∧
    ((∀ h : ℤ, ODE.hillApply {-1, 0, 1} (pendulumJMode p) p.omegaBar r h = s • r h) →
      IsNondimPendulumSol p (fun τ ↦ (ODE.floquetSeries r p.omegaBar s τ 0).re)) := by
  have heq : (∀ τ : ℝ, HasDerivAt (ODE.floquetSeries r p.omegaBar s)
      ((pendulumJ p τ).map Complex.ofReal *ᵥ ODE.floquetSeries r p.omegaBar s τ) τ) ↔
      (∀ τ : ℝ, HasDerivAt (ODE.floquetSeries r p.omegaBar s)
        (ODE.hillFourierEval {-1, 0, 1} (pendulumJMode p) p.omegaBar τ *ᵥ
          ODE.floquetSeries r p.omegaBar s τ) τ) :=
    forall_congr' fun τ ↦ by rw [pendulumJ_eq_hillFourierEval]
  rw [heq, ODE.hasDerivAt_floquetSeries_iff_hillApply hω hr]
  refine ⟨Iff.rfl, fun hhill ↦ ?_⟩
  have hode := (ODE.hasDerivAt_floquetSeries_iff_hillApply hω hr).mpr hhill
  exact (isNondimPendulumSol_iff_hasDerivAt_jet p _).mpr ⟨_, fun _ ↦ rfl, fun τ ↦
    ODE.hasDerivAt_re_realMatrix (by simpa [pendulumJ_eq_hillFourierEval] using hode τ)⟩

/-- Finite `2(2M + 1) × 2(2M + 1)` Hill truncation matrix for the inverted pendulum. -/
@[expose]
noncomputable def pendulumHillMatrix (p : InvertedPendulum) (M : ℕ) :
    Matrix (Fin (2 * M + 1) × Fin 2) (Fin (2 * M + 1) × Fin 2) ℂ :=
  ODE.hillTruncMatrix M {-1, 0, 1} (pendulumJMode p) p.omegaBar

/-- Unfolded definition of `pendulumHillMatrix`. -/
theorem pendulumHillMatrix_def (p : InvertedPendulum) (M : ℕ) :
    pendulumHillMatrix p M = ODE.hillTruncMatrix M {-1, 0, 1} (pendulumJMode p) p.omegaBar := rfl

/-- Entrywise evaluation of `pendulumHillMatrix`. -/
@[simp, grind =] theorem pendulumHillMatrix_apply (p : InvertedPendulum) (M : ℕ)
    (ia jb : Fin (2 * M + 1) × Fin 2) :
    pendulumHillMatrix p M ia jb =
      (if ODE.hillTruncIndex M ia.1 - ODE.hillTruncIndex M jb.1 ∈ ({-1, 0, 1} : Finset ℤ)
        then pendulumJMode p (ODE.hillTruncIndex M ia.1 - ODE.hillTruncIndex M jb.1) ia.2 jb.2
        else 0) -
      (if ia = jb then Complex.I * (ODE.hillTruncIndex M ia.1 : ℂ) * (p.omegaBar : ℂ) else 0) :=
  rfl

/-- Dimension `2 * (2 * M + 1)` of the truncated pendulum Hill state space. -/
theorem pendulum_hillMatrix_card (M : ℕ) :
    Fintype.card (Fin (2 * M + 1) × Fin 2) = 2 * (2 * M + 1) := by
  rw [ODE.card_hillTrunc_prod, Fintype.card_fin]; ring

/-- At `M = 9`, the truncated pendulum Hill matrix has dimension `38 × 38`. -/
theorem pendulum_hillMatrix_card_nine : Fintype.card (Fin (2 * 9 + 1) × Fin 2) = 38 := by decide

/-- Finite `4(2M + 1) × 4(2M + 1)` Hill truncation matrix for the modulated Winkler beam. -/
@[expose]
noncomputable def winklerHillMatrix (b : WinklerBeam) (M : ℕ) :
    Matrix (Fin (2 * M + 1) × Fin 4) (Fin (2 * M + 1) × Fin 4) ℂ :=
  ODE.hillTruncMatrix M {-1, 0, 1} (winklerJMode b) b.omegaBar

/-- Unfolded definition of `winklerHillMatrix`. -/
theorem winklerHillMatrix_def (b : WinklerBeam) (M : ℕ) :
    winklerHillMatrix b M = ODE.hillTruncMatrix M {-1, 0, 1} (winklerJMode b) b.omegaBar := rfl

/-- Entrywise evaluation of `winklerHillMatrix`. -/
@[simp, grind =] theorem winklerHillMatrix_apply (b : WinklerBeam) (M : ℕ)
    (ia jb : Fin (2 * M + 1) × Fin 4) :
    winklerHillMatrix b M ia jb =
      (if ODE.hillTruncIndex M ia.1 - ODE.hillTruncIndex M jb.1 ∈ ({-1, 0, 1} : Finset ℤ)
        then winklerJMode b (ODE.hillTruncIndex M ia.1 - ODE.hillTruncIndex M jb.1) ia.2 jb.2
        else 0) -
      (if ia = jb then Complex.I * (ODE.hillTruncIndex M ia.1 : ℂ) * (b.omegaBar : ℂ) else 0) :=
  rfl

/-- Dimension `4 * (2 * M + 1)` of the truncated Winkler Hill state space. -/
theorem winkler_hillMatrix_card (M : ℕ) :
    Fintype.card (Fin (2 * M + 1) × Fin 4) = 4 * (2 * M + 1) := by
  rw [ODE.card_hillTrunc_prod, Fintype.card_fin]; ring

/-- **Truncated pendulum Floquet polynomial ODE with exact overflow residual.** Every eigenvector
`v` of `pendulumHillMatrix p M` with eigenvalue `s` solves `truncPoly' = pendulumJ p *ᵥ truncPoly
- residual`. -/
theorem pendulum_hasDerivAt_truncFloquetPoly_sub_residual (p : InvertedPendulum) (M : ℕ)
    (s : ℂ) (v : Fin (2 * M + 1) × Fin 2 → ℂ)
    (heig : pendulumHillMatrix p M *ᵥ v = s • v) (τ : ℝ) :
    let truncPoly : ℝ → Fin 2 → ℂ := fun t : ℝ ↦ ∑ i : Fin (2 * M + 1),
      Complex.exp ((Complex.I * (ODE.hillTruncIndex M i : ℂ) * (p.omegaBar : ℂ) + s) *
        (t : ℂ)) • fun a ↦ v (i, a)
    let residual : ℝ → Fin 2 → ℂ := fun t : ℝ ↦ ∑ i : Fin (2 * M + 1),
      ∑ k ∈ ({-1, 0, 1} : Finset ℤ),
        if (M : ℤ) < |ODE.hillTruncIndex M i + k| then
          Complex.exp ((Complex.I * ((ODE.hillTruncIndex M i + k : ℤ) : ℂ) *
            (p.omegaBar : ℂ) + s) * (t : ℂ)) • (pendulumJMode p k *ᵥ fun a ↦ v (i, a))
        else 0
    HasDerivAt truncPoly ((pendulumJ p τ).map Complex.ofReal *ᵥ truncPoly τ - residual τ) τ := by
  simpa only [pendulumJ_eq_hillFourierEval] using ODE.hasDerivAt_truncFloquetPoly_sub_residual M
    {-1, 0, 1} (pendulumJMode p) p.omegaBar s v heig τ

/-- **Truncated Winkler Floquet polynomial ODE with exact overflow residual.** Every eigenvector
`v` of `winklerHillMatrix b M` with eigenvalue `s` solves `truncPoly' = winklerJ b *ᵥ truncPoly -
residual`. -/
theorem winkler_hasDerivAt_truncFloquetPoly_sub_residual (b : WinklerBeam) (M : ℕ)
    (s : ℂ) (v : Fin (2 * M + 1) × Fin 4 → ℂ)
    (heig : winklerHillMatrix b M *ᵥ v = s • v) (xBar : ℝ) :
    let truncPoly : ℝ → Fin 4 → ℂ := fun t : ℝ ↦ ∑ i : Fin (2 * M + 1),
      Complex.exp ((Complex.I * (ODE.hillTruncIndex M i : ℂ) * (b.omegaBar : ℂ) + s) *
        (t : ℂ)) • fun a ↦ v (i, a)
    let residual : ℝ → Fin 4 → ℂ := fun t : ℝ ↦ ∑ i : Fin (2 * M + 1),
      ∑ k ∈ ({-1, 0, 1} : Finset ℤ),
        if (M : ℤ) < |ODE.hillTruncIndex M i + k| then
          Complex.exp ((Complex.I * ((ODE.hillTruncIndex M i + k : ℤ) : ℂ) *
            (b.omegaBar : ℂ) + s) * (t : ℂ)) • (winklerJMode b k *ᵥ fun a ↦ v (i, a))
        else 0
    HasDerivAt truncPoly ((winklerJ b xBar).map Complex.ofReal *ᵥ truncPoly xBar - residual xBar)
      xBar := by
  simpa only [winklerJ_eq_hillFourierEval] using ODE.hasDerivAt_truncFloquetPoly_sub_residual M
    {-1, 0, 1} (winklerJMode b) b.omegaBar s v heig xBar

private theorem pendulum_drivingPeriod_pos {p : InvertedPendulum} (hω : 0 < p.omegaBar) :
    0 < p.drivingPeriod := by
  rw [InvertedPendulum.drivingPeriod_def]; exact div_pos Real.two_pi_pos hω

private theorem pendulum_omegaBar_eq_two_pi_div {p : InvertedPendulum} (hω : 0 < p.omegaBar) :
    p.omegaBar = 2 * Real.pi / p.drivingPeriod := by
  rw [InvertedPendulum.drivingPeriod_def]; field_simp [Real.pi_ne_zero, hω.ne']

private theorem winkler_lambdaBar_pos {b : WinklerBeam} (hω : 0 < b.omegaBar) :
    0 < b.lambdaBar :=
  pos_of_mul_pos_right ((b.omegaBar_mul_lambdaBar hω.ne').symm ▸ Real.two_pi_pos) hω.le

private theorem winkler_omegaBar_eq_two_pi_div {b : WinklerBeam} (hω : 0 < b.omegaBar) :
    b.omegaBar = 2 * Real.pi / b.lambdaBar :=
  (eq_div_iff (winkler_lambdaBar_pos hω).ne').mpr (b.omegaBar_mul_lambdaBar hω.ne')

private theorem exists_floquetMode_firstBrillouin_gen {n : Type*} [Fintype n]
    {A : ℝ → Matrix n n ℝ} {T Ω : ℝ} (hT : 0 < T) (hΩ : Ω = 2 * Real.pi / T) (s : ℂ)
    {r : ℝ → n → ℂ} (hr : Continuous r) (hper : Function.Periodic r T)
    (hode : ∀ ξ, HasDerivAt (ODE.floquetMode s r)
      ((A ξ).map Complex.ofReal *ᵥ ODE.floquetMode s r ξ) ξ) :
    ∃ (s₀ : ℂ) (r₀ : ℝ → n → ℂ),
      s₀.re = s.re ∧ s₀.im ∈ Set.Ico (-Ω / 2) (Ω / 2) ∧
      (∀ M : ℕ, ODE.IsInFirstBrillouinWindow Ω ((10 : ℝ) ^ (-(M : ℤ))) s₀) ∧
      ODE.IsInFirstBrillouinWindow Ω ((10 : ℝ) ^ (-10 : ℤ)) s₀ ∧
      Continuous r₀ ∧ Function.Periodic r₀ T ∧ ODE.floquetMode s₀ r₀ = ODE.floquetMode s r ∧
      (∀ ξ, HasDerivAt (ODE.floquetMode s₀ r₀)
        ((A ξ).map Complex.ofReal *ᵥ ODE.floquetMode s₀ r₀ ξ) ξ) := by
  obtain ⟨s₀, r₀, hre, him, hr₀, hper₀, hmode⟩ :=
    ODE.exists_floquetMode_firstBrillouin hT hΩ s hr hper
  exact ⟨s₀, r₀, hre, him, fun _ ↦ ODE.isInFirstBrillouinWindow_of_mem_Ico (by positivity) him,
    ODE.isInFirstBrillouinWindow_of_mem_Ico (by positivity) him, hr₀, hper₀, hmode,
    by rw [hmode]; exact hode⟩

/-- **First Brillouin zone reduction for pendulum Floquet modes.** Folds `s.im` into
`[-Ω̄ / 2, Ω̄ / 2)` and `ODE.IsInFirstBrillouinWindow p.omegaBar ((10 : ℝ) ^ (-M : ℤ)) s₀`,
preserving `s₀.re = s.re`, the ODE, and the induced `IsNondimPendulumSol p` solution. -/
theorem pendulum_exists_floquetMode_firstBrillouin {p : InvertedPendulum} (hω : 0 < p.omegaBar)
    (s : ℂ) {r : ℝ → Fin 2 → ℂ} (hr : Continuous r)
    (hper : Function.Periodic r p.drivingPeriod)
    (hode : ∀ τ, HasDerivAt (ODE.floquetMode s r)
      ((pendulumJ p τ).map Complex.ofReal *ᵥ ODE.floquetMode s r τ) τ) :
    ∃ (s₀ : ℂ) (r₀ : ℝ → Fin 2 → ℂ),
      s₀.re = s.re ∧ s₀.im ∈ Set.Ico (-p.omegaBar / 2) (p.omegaBar / 2) ∧
      (∀ M : ℕ, ODE.IsInFirstBrillouinWindow p.omegaBar ((10 : ℝ) ^ (-(M : ℤ))) s₀) ∧
      ODE.IsInFirstBrillouinWindow p.omegaBar ((10 : ℝ) ^ (-10 : ℤ)) s₀ ∧
      Continuous r₀ ∧ Function.Periodic r₀ p.drivingPeriod ∧
      ODE.floquetMode s₀ r₀ = ODE.floquetMode s r ∧
      (∀ τ, HasDerivAt (ODE.floquetMode s₀ r₀)
        ((pendulumJ p τ).map Complex.ofReal *ᵥ ODE.floquetMode s₀ r₀ τ) τ) ∧
      IsNondimPendulumSol p (fun τ ↦ (ODE.floquetMode s₀ r₀ τ 0).re) := by
  obtain ⟨s₀, r₀, hre, him, hwM, hw10, hr₀, hper₀, hmode, hode₀⟩ :=
    exists_floquetMode_firstBrillouin_gen (pendulum_drivingPeriod_pos hω)
      (pendulum_omegaBar_eq_two_pi_div hω) s hr hper hode
  exact ⟨s₀, r₀, hre, him, hwM, hw10, hr₀, hper₀, hmode, hode₀,
    (isNondimPendulumSol_iff_hasDerivAt_jet p _).mpr
      ⟨_, fun _ ↦ rfl, fun τ ↦ ODE.hasDerivAt_re_realMatrix (hode₀ τ)⟩⟩

/-- **First Brillouin zone reduction for Winkler Floquet modes.** Folds `s.im` into
`[-Ω̄ / 2, Ω̄ / 2)` and `ODE.IsInFirstBrillouinWindow b.omegaBar ((10 : ℝ) ^ (-M : ℤ)) s₀`,
preserving `s₀.re = s.re`, the ODE, and the induced `IsNondimWinklerSol b` solution. -/
theorem winkler_exists_floquetMode_firstBrillouin {b : WinklerBeam} (hω : 0 < b.omegaBar)
    (s : ℂ) {r : ℝ → Fin 4 → ℂ} (hr : Continuous r)
    (hper : Function.Periodic r b.lambdaBar)
    (hode : ∀ xBar, HasDerivAt (ODE.floquetMode s r)
      ((winklerJ b xBar).map Complex.ofReal *ᵥ ODE.floquetMode s r xBar) xBar) :
    ∃ (s₀ : ℂ) (r₀ : ℝ → Fin 4 → ℂ),
      s₀.re = s.re ∧ s₀.im ∈ Set.Ico (-b.omegaBar / 2) (b.omegaBar / 2) ∧
      (∀ M : ℕ, ODE.IsInFirstBrillouinWindow b.omegaBar ((10 : ℝ) ^ (-(M : ℤ))) s₀) ∧
      ODE.IsInFirstBrillouinWindow b.omegaBar ((10 : ℝ) ^ (-10 : ℤ)) s₀ ∧
      Continuous r₀ ∧ Function.Periodic r₀ b.lambdaBar ∧
      ODE.floquetMode s₀ r₀ = ODE.floquetMode s r ∧
      (∀ xBar, HasDerivAt (ODE.floquetMode s₀ r₀)
        ((winklerJ b xBar).map Complex.ofReal *ᵥ ODE.floquetMode s₀ r₀ xBar) xBar) ∧
      IsNondimWinklerSol b (fun xBar ↦ (ODE.floquetMode s₀ r₀ xBar 0).re) := by
  obtain ⟨s₀, r₀, hre, him, hwM, hw10, hr₀, hper₀, hmode, hode₀⟩ :=
    exists_floquetMode_firstBrillouin_gen (winkler_lambdaBar_pos hω)
      (winkler_omegaBar_eq_two_pi_div hω) s hr hper hode
  exact ⟨s₀, r₀, hre, him, hwM, hw10, hr₀, hper₀, hmode, hode₀,
    (isNondimWinklerSol_iff_hasDerivAt_winklerJ b _).mpr
      ⟨_, fun _ ↦ rfl, fun xBar ↦ ODE.hasDerivAt_re_realMatrix (hode₀ xBar)⟩⟩

end HarmonicBalanceBridge

/-! ### 2. Non-Single-Harmonic Coupling, Quasiperiodicity, and Lock-In -/

section NonSingleHarmonicAndPeriodicity

private theorem pendulum_hill_row0 {p : InvertedPendulum} {s : ℂ} {r : ℤ → Fin 2 → ℂ}
    (hhill : ∀ h : ℤ, ODE.hillApply {-1, 0, 1} (pendulumJMode p) p.omegaBar r h = s • r h)
    (h : ℤ) : r h 1 = (s + Complex.I * (h : ℂ) * (p.omegaBar : ℂ)) * r h 0 := by
  have hh := congrFun (hhill h) 0
  simp only [ODE.hillApply_apply, Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
    Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)), Finset.sum_singleton,
    pendulumJMode_neg_one, pendulumJMode_zero, pendulumJMode_one, pendulumJNeg1_def,
    pendulumJ0_def, pendulumJ1_def, sub_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul] at hh
  linear_combination hh

private theorem winklerJ1_mulVec_castSucc (b : WinklerBeam) (v : Fin 4 → ℂ) (j : Fin 3) :
    (winklerJ1 b *ᵥ v) j.castSucc = 0 := by
  fin_cases j <;> simp [winklerJ1_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private theorem winklerJ0_mulVec_castSucc (b : WinklerBeam) (v : Fin 4 → ℂ) (j : Fin 3) :
    (winklerJ0 b *ᵥ v) j.castSucc = v j.succ := by
  fin_cases j <;> simp [winklerJ0_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private theorem winkler_hill_rows012 {b : WinklerBeam} {s : ℂ} {r : ℤ → Fin 4 → ℂ}
    (hhill : ∀ h : ℤ, ODE.hillApply {-1, 0, 1} (winklerJMode b) b.omegaBar r h = s • r h)
    (h : ℤ) :
    r h 1 = (s + Complex.I * (h : ℂ) * (b.omegaBar : ℂ)) * r h 0 ∧
      r h 2 = (s + Complex.I * (h : ℂ) * (b.omegaBar : ℂ)) * r h 1 ∧
      r h 3 = (s + Complex.I * (h : ℂ) * (b.omegaBar : ℂ)) * r h 2 := by
  have hstep (j : Fin 3) :
      r h j.succ = (s + Complex.I * (h : ℂ) * (b.omegaBar : ℂ)) * r h j.castSucc := by
    have hh := congrFun (hhill h) j.castSucc
    simp only [ODE.hillApply_apply,
      Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
      Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)), Finset.sum_singleton,
      winklerJMode_neg_one, winklerJMode_zero, winklerJMode_one, sub_zero,
      ← winklerJ1_eq_winklerJNeg1, winklerJ1_mulVec_castSucc, winklerJ0_mulVec_castSucc,
      zero_add, add_zero, Pi.smul_apply, smul_eq_mul] at hh
    linear_combination hh
  exact ⟨hstep 0, hstep 1, hstep 2⟩

private theorem hillApply_three_modes_add_one {n : Type*} [Fintype n] (J : ℤ → Matrix n n ℂ)
    (Ω : ℝ) (h₀ : ℤ) (c : n → ℂ) :
    ODE.hillApply {-1, 0, 1} J Ω (Pi.single h₀ c : ℤ → n → ℂ) (h₀ + 1) = J 1 *ᵥ c := by
  rw [ODE.hillApply_def, Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
    Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)), Finset.sum_singleton,
    show h₀ + 1 - (-1) = h₀ + 2 by omega, show h₀ + 1 - 0 = h₀ + 1 by omega,
    show h₀ + 1 - 1 = h₀ by omega, Pi.single_eq_of_ne (by omega : h₀ + 2 ≠ h₀),
    Pi.single_eq_of_ne (by omega : h₀ + 1 ≠ h₀), Pi.single_eq_same]
  simp

/-- **No single-harmonic pendulum Hill eigenvectors when `p.aBar ≠ 0`.** -/
theorem pendulum_non_single_harmonic_of_aBar_ne_zero {p : InvertedPendulum} (ha : p.aBar ≠ 0)
    (s : ℂ) (h₀ : ℤ) (c : Fin 2 → ℂ) (hc : c ≠ 0) :
    ¬ ∀ h : ℤ, ODE.hillApply {-1, 0, 1} (pendulumJMode p) p.omegaBar
        (Pi.single h₀ c : ℤ → Fin 2 → ℂ) h =
      s • (Pi.single h₀ c : ℤ → Fin 2 → ℂ) h := by
  intro hhill
  have h1 := congrFun (hhill (h₀ + 1)) 1
  rw [hillApply_three_modes_add_one, Pi.single_eq_of_ne (by omega : h₀ + 1 ≠ h₀), smul_zero,
    Pi.zero_apply] at h1
  simp only [pendulumJMode_one, pendulumJ1_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, zero_mul, add_zero] at h1
  have h1' : p.aBar = 0 ∨ c 0 = 0 := by simpa using h1
  have hc0 : c 0 = 0 := h1'.resolve_left ha
  have hc1 : c 1 = 0 := by simpa [hc0] using pendulum_hill_row0 hhill h₀
  exact hc (funext fun i ↦ by fin_cases i <;> assumption)

/-- **No single-harmonic Winkler Hill eigenvectors when `b.kBar ≠ 0`.** -/
theorem winkler_non_single_harmonic_of_kBar_ne_zero {b : WinklerBeam} (hk : b.kBar ≠ 0)
    (s : ℂ) (h₀ : ℤ) (c : Fin 4 → ℂ) (hc : c ≠ 0) :
    ¬ ∀ h : ℤ, ODE.hillApply {-1, 0, 1} (winklerJMode b) b.omegaBar
        (Pi.single h₀ c : ℤ → Fin 4 → ℂ) h =
      s • (Pi.single h₀ c : ℤ → Fin 4 → ℂ) h := by
  intro hhill
  have h1 := congrFun (hhill (h₀ + 1)) 3
  rw [hillApply_three_modes_add_one, Pi.single_eq_of_ne (by omega : h₀ + 1 ≠ h₀), smul_zero,
    Pi.zero_apply] at h1
  simp only [winklerJMode_one, winklerJ1_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_fin_one] at h1
  have h1' : b.kBar = 0 ∨ c 0 = 0 := by simpa using h1
  have hc0 : c 0 = 0 := h1'.resolve_left hk
  obtain ⟨hr1, hr2, hr3⟩ := winkler_hill_rows012 hhill h₀
  simp only [Pi.single_eq_same] at hr1 hr2 hr3
  have hc1 : c 1 = 0 := by simpa [hc0] using hr1
  have hc2 : c 2 = 0 := by simpa [hc1] using hr2
  have hc3 : c 3 = 0 := by simpa [hc2] using hr3
  exact hc (funext fun i ↦ by fin_cases i <;> assumption)

private theorem omegaBar_pos_of_drivingPeriod_pos {p : InvertedPendulum}
    (hT : 0 < p.drivingPeriod) : 0 < p.omegaBar := by
  rw [InvertedPendulum.drivingPeriod_def] at hT
  exact (div_pos_iff.mp hT).elim (fun h ↦ h.2) (fun h ↦ absurd h.1 Real.two_pi_pos.not_gt)

private theorem not_isPosPeriodic_floquetMode_coord0 {n : Type*} [Fintype n]
    [Zero n] {T Ω : ℝ} [Fact (0 < T)] (hΩ : Ω = 2 * Real.pi / T) {s : ℂ} (hre : s.re = 0)
    {r : ℝ → n → ℂ} (hr : Continuous (fun ξ ↦ r ξ 0)) (hper : Function.Periodic r T)
    (hirr : Irrational (s.im / Ω))
    (htwo : ∃ h₁ h₂ : ℤ, h₁ ≠ h₂ ∧
      fourierCoeff (fun z : AddCircle T ↦ (hper.lift z) 0) h₁ ≠ 0 ∧
      fourierCoeff (fun z : AddCircle T ↦ (hper.lift z) 0) h₂ ≠ 0) :
    ¬ Function.IsPosPeriodic (fun ξ : ℝ ↦ (ODE.floquetMode s r ξ 0).re) := by
  have hper0 : Function.Periodic (fun ξ ↦ r ξ 0) T := fun ξ ↦ congrFun (hper ξ) 0
  have hlift : (fun z : AddCircle T ↦ hper0.lift z) = fun z : AddCircle T ↦ (hper.lift z) 0 := by
    ext z; refine Quotient.inductionOn' z fun ξ ↦ ?_
    change hper0.lift (ξ : AddCircle T) = (hper.lift (ξ : AddCircle T)) 0
    rw [hper0.lift_coe, hper.lift_coe]
  have hs : s = Complex.I * (s.im : ℂ) := by apply Complex.ext <;> simp [hre]
  have heq : (fun ξ : ℝ ↦ (ODE.floquetMode s r ξ 0).re) =
      fun ξ : ℝ ↦ (Complex.exp (Complex.I * (s.im : ℂ) * (ξ : ℂ)) * r ξ 0).re := by
    ext ξ; simp only [ODE.floquetMode_apply, Pi.smul_apply, smul_eq_mul]; conv_lhs => rw [hs]
  rw [heq]
  exact ODE.not_isPosPeriodic_re_exp_I_mul_of_irrational hΩ hr hper0 hirr
    (by simpa [hlift] using htwo)

/-- **Non-periodicity of irrational-frequency pendulum Floquet modes.** -/
theorem pendulum_not_isPosPeriodic_of_irrational (p : InvertedPendulum)
    [hT : Fact (0 < p.drivingPeriod)] {s : ℂ} (hre : s.re = 0) {r : ℝ → Fin 2 → ℂ}
    (hr : Continuous (fun τ ↦ r τ 0)) (hper : Function.Periodic r p.drivingPeriod)
    (hirr : Irrational (s.im / p.omegaBar))
    (htwo : ∃ h₁ h₂ : ℤ, h₁ ≠ h₂ ∧
      fourierCoeff (fun z : AddCircle p.drivingPeriod ↦ (hper.lift z) 0) h₁ ≠ 0 ∧
      fourierCoeff (fun z : AddCircle p.drivingPeriod ↦ (hper.lift z) 0) h₂ ≠ 0) :
    ¬ Function.IsPosPeriodic (fun τ : ℝ ↦ (ODE.floquetMode s r τ 0).re) :=
  not_isPosPeriodic_floquetMode_coord0
    (pendulum_omegaBar_eq_two_pi_div (omegaBar_pos_of_drivingPeriod_pos hT.out))
    hre hr hper hirr htwo

/-- **Non-periodicity of irrational-frequency Winkler Floquet modes.** -/
theorem winkler_not_isPosPeriodic_of_irrational {b : WinklerBeam} (hω : 0 < b.omegaBar)
    [Fact (0 < b.lambdaBar)] {s : ℂ} (hre : s.re = 0) {r : ℝ → Fin 4 → ℂ}
    (hr : Continuous (fun xBar ↦ r xBar 0)) (hper : Function.Periodic r b.lambdaBar)
    (hirr : Irrational (s.im / b.omegaBar))
    (htwo : ∃ h₁ h₂ : ℤ, h₁ ≠ h₂ ∧
      fourierCoeff (fun z : AddCircle b.lambdaBar ↦ (hper.lift z) 0) h₁ ≠ 0 ∧
      fourierCoeff (fun z : AddCircle b.lambdaBar ↦ (hper.lift z) 0) h₂ ≠ 0) :
    ¬ Function.IsPosPeriodic (fun xBar : ℝ ↦ (ODE.floquetMode s r xBar 0).re) :=
  not_isPosPeriodic_floquetMode_coord0 (winkler_omegaBar_eq_two_pi_div hω) hre hr hper hirr htwo

private noncomputable def floquetEnvelope {n : Type*} (r : ℤ → n → ℂ) (Ω : ℝ)
    (ξ : ℝ) : n → ℂ :=
  ∑' h : ℤ, Complex.exp (Complex.I * (h : ℂ) * (Ω : ℂ) * (ξ : ℂ)) • r h

private theorem floquetSeries_eq_floquetMode_envelope {n : Type*} [Fintype n] (r : ℤ → n → ℂ)
    (Ω : ℝ) (s : ℂ) : ODE.floquetSeries r Ω s = ODE.floquetMode s (floquetEnvelope r Ω) := by
  ext ξ a
  rw [ODE.floquetSeries_apply, ODE.floquetMode_apply, floquetEnvelope, ← tsum_const_smul'']
  exact congrFun (tsum_congr fun h ↦ by rw [smul_smul, ← Complex.exp_add]; congr 2; ring) a

private theorem continuous_floquetEnvelope {n : Type*} [Fintype n] {r : ℤ → n → ℂ}
    (hr : Summable (fun h : ℤ ↦ ‖r h‖)) (Ω : ℝ) : Continuous (floquetEnvelope r Ω) :=
  continuous_tsum
    (fun _ ↦ (Continuous.cexp (continuous_const.mul Complex.continuous_ofReal)).smul
      continuous_const) hr (fun h ξ ↦ by rw [norm_smul, Complex.norm_exp]; simp)

private theorem periodic_floquetEnvelope {n : Type*} (r : ℤ → n → ℂ)
    {Ω T : ℝ} (hΩT : Ω * T = 2 * Real.pi) : Function.Periodic (floquetEnvelope r Ω) T := by
  intro ξ; dsimp only [floquetEnvelope]; refine tsum_congr fun h ↦ ?_
  have hΩTC : (Ω : ℂ) * (T : ℂ) = 2 * (Real.pi : ℂ) := by exact_mod_cast hΩT
  have harg : Complex.I * (h : ℂ) * (Ω : ℂ) * ((ξ + T : ℝ) : ℂ) =
      Complex.I * (h : ℂ) * (Ω : ℂ) * (ξ : ℂ) + (h : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; linear_combination Complex.I * (h : ℂ) * hΩTC
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem fourierCoeff_floquetEnvelope {n : Type*} [Fintype n] {r : ℤ → n → ℂ}
    (hr : Summable (fun h : ℤ ↦ ‖r h‖)) {Ω T : ℝ} [Fact (0 < T)]
    (hΩ : Ω = 2 * Real.pi / T) (hper : Function.Periodic (floquetEnvelope r Ω) T) (j : n) :
    fourierCoeff (fun z : AddCircle T ↦ (hper.lift z) j) = fun h ↦ r h j := by
  have hrj : Summable (fun h : ℤ ↦ ‖r h j‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun h ↦ norm_le_pi_norm (r h) j) hr
  have hfun : (fun z : AddCircle T ↦ (hper.lift z) j) =
      fun z : AddCircle T ↦ ∑' h : ℤ, fourier h z • r h j := by
    ext z; refine Quotient.inductionOn' z fun ξ ↦ ?_
    rw [hper.lift_coe]; dsimp only [floquetEnvelope]
    have hsum : Summable (fun h : ℤ ↦
        Complex.exp (Complex.I * (h : ℂ) * (Ω : ℂ) * (ξ : ℂ)) • r h) :=
      Summable.of_norm (by simpa [norm_smul, Complex.norm_exp] using hr)
    change (∑' h : ℤ, Complex.exp (Complex.I * (h : ℂ) * (Ω : ℂ) * (ξ : ℂ)) • r h) j = _
    rw [Pi.tsum_apply hsum]; refine tsum_congr fun h ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, smul_eq_mul, fourier_coe_apply, hΩ]
    congr 1; congr 1; push_cast; field_simp [Complex.ofReal_ne_zero.mpr (Fact.out : 0 < T).ne']
  rw [hfun]; exact fourierCoeff_tsum_fourier_smul (T := T) hrj

private theorem not_isPosPeriodic_floquetSeries_coord0 {n : Type*} [Fintype n]
    [Zero n] {Ω T : ℝ} (hT : 0 < T) (hΩ : Ω = 2 * Real.pi / T) (hΩT : Ω * T = 2 * Real.pi)
    {s : ℂ} (hre : s.re = 0) {r : ℤ → n → ℂ} (hr : Summable (fun h : ℤ ↦ ‖r h‖))
    (hirr : Irrational (s.im / Ω))
    (htwo : ∃ h₁ h₂ : ℤ, h₁ ≠ h₂ ∧ r h₁ 0 ≠ 0 ∧ r h₂ 0 ≠ 0) :
    ¬ Function.IsPosPeriodic (fun ξ : ℝ ↦ (ODE.floquetSeries r Ω s ξ 0).re) := by
  have : Fact (0 < T) := ⟨hT⟩
  have hper : Function.Periodic (floquetEnvelope r Ω) T := periodic_floquetEnvelope r hΩT
  have hfc := fourierCoeff_floquetEnvelope hr hΩ hper 0
  obtain ⟨h₁, h₂, hne, hr₁, hr₂⟩ := htwo
  rw [floquetSeries_eq_floquetMode_envelope]
  exact not_isPosPeriodic_floquetMode_coord0 hΩ hre
    ((continuous_apply 0).comp (continuous_floquetEnvelope hr Ω)) hper hirr
    ⟨h₁, h₂, hne, by simpa [hfc] using hr₁, by simpa [hfc] using hr₂⟩

/-- **Non-periodicity of irrational-frequency pendulum Floquet series with two nonzero
harmonics.** -/
theorem pendulum_not_isPosPeriodic_floquetSeries_of_irrational {p : InvertedPendulum}
    (hω : 0 < p.omegaBar) {s : ℂ} (hre : s.re = 0) {r : ℤ → Fin 2 → ℂ}
    (hr : Summable (fun h : ℤ ↦ ‖r h‖)) (hirr : Irrational (s.im / p.omegaBar))
    (htwo : ∃ h₁ h₂ : ℤ, h₁ ≠ h₂ ∧ r h₁ 0 ≠ 0 ∧ r h₂ 0 ≠ 0) :
    ¬ Function.IsPosPeriodic (fun τ : ℝ ↦ (ODE.floquetSeries r p.omegaBar s τ 0).re) :=
  not_isPosPeriodic_floquetSeries_coord0 (pendulum_drivingPeriod_pos hω)
    (pendulum_omegaBar_eq_two_pi_div hω)
    (by rw [InvertedPendulum.drivingPeriod_def, mul_div_cancel₀ _ hω.ne']) hre hr hirr htwo

/-- **Non-periodicity of nontrivial irrational-frequency modulated pendulum Hill solutions.** -/
theorem pendulum_not_isPosPeriodic_hillSol_of_irrational {p : InvertedPendulum}
    (ha : p.aBar ≠ 0) (hω : 0 < p.omegaBar) {s : ℂ} (hre : s.re = 0) {r : ℤ → Fin 2 → ℂ}
    (hr : Summable (fun h : ℤ ↦ ‖r h‖)) (hne : r ≠ 0)
    (hhill : ∀ h : ℤ, ODE.hillApply {-1, 0, 1} (pendulumJMode p) p.omegaBar r h = s • r h)
    (hirr : Irrational (s.im / p.omegaBar)) :
    ¬ Function.IsPosPeriodic (fun τ : ℝ ↦ (ODE.floquetSeries r p.omegaBar s τ 0).re) := by
  have hzero (h : ℤ) (hr0 : r h 0 = 0) : r h = 0 := by
    have hr1 : r h 1 = 0 := by simpa [hr0] using pendulum_hill_row0 hhill h
    ext i; fin_cases i <;> assumption
  obtain ⟨h₀, hh₀⟩ : ∃ h₀ : ℤ, r h₀ 0 ≠ 0 := by
    by_contra h0; push Not at h0; exact hne (funext fun h ↦ hzero h (h0 h))
  have htwo : ∃ h₁ h₂ : ℤ, h₁ ≠ h₂ ∧ r h₁ 0 ≠ 0 ∧ r h₂ 0 ≠ 0 := by
    by_contra hnone; push Not at hnone
    have hsingle : r = Pi.single h₀ (r h₀) := by
      ext h i; by_cases hh : h = h₀
      · subst hh; simp
      · rw [Pi.single_eq_of_ne hh, hzero h (hnone h₀ h (Ne.symm hh) hh₀)]
    exact pendulum_non_single_harmonic_of_aBar_ne_zero ha s h₀ (r h₀)
      (fun h0 ↦ hh₀ (congrFun h0 0)) (hsingle ▸ hhill)
  exact pendulum_not_isPosPeriodic_floquetSeries_of_irrational hω hre hr hirr htwo

/-- **Non-periodicity of irrational-frequency Winkler Floquet series with two nonzero
harmonics.** -/
theorem winkler_not_isPosPeriodic_floquetSeries_of_irrational {b : WinklerBeam}
    (hω : 0 < b.omegaBar) {s : ℂ} (hre : s.re = 0) {r : ℤ → Fin 4 → ℂ}
    (hr : Summable (fun h : ℤ ↦ ‖r h‖)) (hirr : Irrational (s.im / b.omegaBar))
    (htwo : ∃ h₁ h₂ : ℤ, h₁ ≠ h₂ ∧ r h₁ 0 ≠ 0 ∧ r h₂ 0 ≠ 0) :
    ¬ Function.IsPosPeriodic (fun xBar : ℝ ↦ (ODE.floquetSeries r b.omegaBar s xBar 0).re) :=
  not_isPosPeriodic_floquetSeries_coord0 (winkler_lambdaBar_pos hω)
    (winkler_omegaBar_eq_two_pi_div hω) (b.omegaBar_mul_lambdaBar hω.ne') hre hr hirr htwo

/-- **Non-periodicity of nontrivial irrational-frequency modulated Winkler Hill solutions.** -/
theorem winkler_not_isPosPeriodic_hillSol_of_irrational {b : WinklerBeam}
    (hk : b.kBar ≠ 0) (hω : 0 < b.omegaBar) {s : ℂ} (hre : s.re = 0) {r : ℤ → Fin 4 → ℂ}
    (hr : Summable (fun h : ℤ ↦ ‖r h‖)) (hne : r ≠ 0)
    (hhill : ∀ h : ℤ, ODE.hillApply {-1, 0, 1} (winklerJMode b) b.omegaBar r h = s • r h)
    (hirr : Irrational (s.im / b.omegaBar)) :
    ¬ Function.IsPosPeriodic (fun xBar : ℝ ↦ (ODE.floquetSeries r b.omegaBar s xBar 0).re) := by
  have hzero (h : ℤ) (hr0 : r h 0 = 0) : r h = 0 := by
    obtain ⟨h1, h2, h3⟩ := winkler_hill_rows012 hhill h
    have hr1 : r h 1 = 0 := by simpa [hr0] using h1
    have hr2 : r h 2 = 0 := by simpa [hr1] using h2
    have hr3 : r h 3 = 0 := by simpa [hr2] using h3
    ext i; fin_cases i <;> assumption
  obtain ⟨h₀, hh₀⟩ : ∃ h₀ : ℤ, r h₀ 0 ≠ 0 := by
    by_contra h0; push Not at h0; exact hne (funext fun h ↦ hzero h (h0 h))
  have htwo : ∃ h₁ h₂ : ℤ, h₁ ≠ h₂ ∧ r h₁ 0 ≠ 0 ∧ r h₂ 0 ≠ 0 := by
    by_contra hnone; push Not at hnone
    have hsingle : r = Pi.single h₀ (r h₀) := by
      ext h i; by_cases hh : h = h₀
      · subst hh; simp
      · rw [Pi.single_eq_of_ne hh, hzero h (hnone h₀ h (Ne.symm hh) hh₀)]
    exact winkler_non_single_harmonic_of_kBar_ne_zero hk s h₀ (r h₀)
      (fun h0 ↦ hh₀ (congrFun h0 0)) (hsingle ▸ hhill)
  exact winkler_not_isPosPeriodic_floquetSeries_of_irrational hω hre hr hirr htwo

private theorem periodic_of_lockIn_gen {n : Type*} [Fintype n] [Zero n] {Ω T : ℝ}
    (hω : 0 < Ω) (hT : T ≠ 0) (hΩ : Ω = 2 * Real.pi / T) {s : ℂ} (hre : s.re = 0)
    {r : ℝ → n → ℂ} (hper : Function.Periodic r T) :
    (∀ k : ℤ, s.im / Ω = (k : ℝ) →
      Function.Periodic (ODE.floquetMode s r) T ∧
        Function.Periodic (fun ξ ↦ (ODE.floquetMode s r ξ 0).re) T) ∧
    (∀ k : ℤ, s.im / Ω = (k : ℝ) + 1 / 2 →
      (∀ ξ, ODE.floquetMode s r (ξ + T) = -ODE.floquetMode s r ξ) ∧
        (∀ ξ, (ODE.floquetMode s r (ξ + T) 0).re = -(ODE.floquetMode s r ξ 0).re) ∧
        Function.Periodic (ODE.floquetMode s r) (2 * T) ∧
        Function.Periodic (fun ξ ↦ (ODE.floquetMode s r ξ 0).re) (2 * T)) := by
  constructor
  · intro k hk
    have hpm := ODE.periodic_floquetMode_of_im_eq_int_mul hT hΩ hre ((div_eq_iff hω.ne').mp hk) hper
    exact ⟨hpm, fun ξ ↦ congrArg (fun v : n → ℂ ↦ (v 0).re) (hpm ξ)⟩
  · intro k hk
    obtain ⟨hanti, h2per⟩ := ODE.antiperiodic_floquetMode_of_im_eq_half_add_int_mul
      hT hΩ hre ((div_eq_iff hω.ne').mp hk) hper
    exact ⟨hanti, fun ξ ↦ by rw [hanti ξ, Pi.neg_apply, Complex.neg_re],
      h2per, fun ξ ↦ congrArg (fun v : n → ℂ ↦ (v 0).re) (h2per ξ)⟩

/-- **Integer and half-integer frequency lock-in periodicity for the inverted pendulum.** -/
theorem pendulum_periodic_of_lockIn {p : InvertedPendulum} (hω : 0 < p.omegaBar)
    {s : ℂ} (hre : s.re = 0) {r : ℝ → Fin 2 → ℂ} (hper : Function.Periodic r p.drivingPeriod) :
    (∀ k : ℤ, s.im / p.omegaBar = (k : ℝ) →
      Function.Periodic (ODE.floquetMode s r) p.drivingPeriod ∧
        Function.Periodic (fun τ ↦ (ODE.floquetMode s r τ 0).re) p.drivingPeriod) ∧
    (∀ k : ℤ, s.im / p.omegaBar = (k : ℝ) + 1 / 2 →
      (∀ τ, ODE.floquetMode s r (τ + p.drivingPeriod) = -ODE.floquetMode s r τ) ∧
        (∀ τ, (ODE.floquetMode s r (τ + p.drivingPeriod) 0).re =
          -(ODE.floquetMode s r τ 0).re) ∧
        Function.Periodic (ODE.floquetMode s r) (2 * p.drivingPeriod) ∧
        Function.Periodic (fun τ ↦ (ODE.floquetMode s r τ 0).re) (2 * p.drivingPeriod)) :=
  periodic_of_lockIn_gen hω (pendulum_drivingPeriod_pos hω).ne'
    (pendulum_omegaBar_eq_two_pi_div hω) hre hper

/-- **Integer and half-integer wavenumber lock-in periodicity for the modulated Winkler beam.** -/
theorem winkler_periodic_of_lockIn {b : WinklerBeam} (hω : 0 < b.omegaBar)
    {s : ℂ} (hre : s.re = 0) {r : ℝ → Fin 4 → ℂ} (hper : Function.Periodic r b.lambdaBar) :
    (∀ k : ℤ, s.im / b.omegaBar = (k : ℝ) →
      Function.Periodic (ODE.floquetMode s r) b.lambdaBar ∧
        Function.Periodic (fun xBar ↦ (ODE.floquetMode s r xBar 0).re) b.lambdaBar) ∧
    (∀ k : ℤ, s.im / b.omegaBar = (k : ℝ) + 1 / 2 →
      (∀ xBar, ODE.floquetMode s r (xBar + b.lambdaBar) = -ODE.floquetMode s r xBar) ∧
        (∀ xBar, (ODE.floquetMode s r (xBar + b.lambdaBar) 0).re =
          -(ODE.floquetMode s r xBar 0).re) ∧
        Function.Periodic (ODE.floquetMode s r) (2 * b.lambdaBar) ∧
        Function.Periodic (fun xBar ↦ (ODE.floquetMode s r xBar 0).re) (2 * b.lambdaBar)) :=
  periodic_of_lockIn_gen hω (winkler_lambdaBar_pos hω).ne'
    (winkler_omegaBar_eq_two_pi_div hω) hre hper

end NonSingleHarmonicAndPeriodicity

/-! ### 3. IVP vs. BVP Stability & Boundedness Dichotomy -/

section IVPvsBVPStability

private theorem hasDerivAt_re_im_realMatrix {n : Type*} [Fintype n] {A : ℝ → Matrix n n ℝ}
    {Y : ℝ → n → ℂ} (hode : ∀ ξ, HasDerivAt Y ((A ξ).map Complex.ofReal *ᵥ Y ξ) ξ) :
    (∀ ξ, HasDerivAt (fun t i ↦ (Y t i).re) (A ξ *ᵥ fun i ↦ (Y ξ i).re) ξ) ∧
      (∀ ξ, HasDerivAt (fun t i ↦ (Y t i).im) (A ξ *ᵥ fun i ↦ (Y ξ i).im) ξ) := by
  refine ⟨fun ξ ↦ ODE.hasDerivAt_re_realMatrix (hode ξ), fun ξ ↦ ?_⟩
  have hodeI : HasDerivAt (fun t i ↦ ((-Complex.I) • Y t) i)
      ((A ξ).map Complex.ofReal *ᵥ ((-Complex.I) • Y ξ)) ξ := by
    rw [hasDerivAt_pi]; intro i
    refine (((hasDerivAt_pi).mp (hode ξ) i).const_smul (-Complex.I)).congr_deriv ?_
    change -Complex.I * ((A ξ).map Complex.ofReal *ᵥ Y ξ) i =
      ((A ξ).map Complex.ofReal *ᵥ (-Complex.I • Y ξ)) i
    simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  simpa [Pi.smul_apply, smul_eq_mul] using ODE.hasDerivAt_re_realMatrix hodeI

private theorem unbounded_re_or_im_of_floquetMode_re_pos {n : Type*} [Fintype n]
    [Zero n] {T : ℝ} (hT : 0 < T) {s : ℂ} (hs : 0 < s.re) {r : ℝ → n → ℂ}
    (hper : Function.Periodic (fun ξ ↦ r ξ 0) T) (hne0 : (fun ξ ↦ r ξ 0) ≠ 0) :
    (∀ B : ℝ, ∃ ξ ≥ 0, B < |(ODE.floquetMode s r ξ 0).re|) ∨
      (∀ B : ℝ, ∃ ξ ≥ 0, B < |(ODE.floquetMode s r ξ 0).im|) := by
  have hunb := ODE.unbounded_of_floquetMode_re_pos hT hs hper hne0
  by_contra hnot; rw [not_or] at hnot; push Not at hnot
  obtain ⟨⟨B₁, hB₁⟩, ⟨B₂, hB₂⟩⟩ := hnot
  obtain ⟨ξ, hξ0, hξ⟩ := hunb (max B₁ 0 + max B₂ 0)
  have h1 : |(ODE.floquetMode s r ξ 0).re| ≤ max B₁ 0 := (hB₁ ξ hξ0).trans (le_max_left _ _)
  have h2 : |(ODE.floquetMode s r ξ 0).im| ≤ max B₂ 0 := (hB₂ ξ hξ0).trans (le_max_left _ _)
  have hnorm : ‖ODE.floquetMode s (fun t ↦ r t 0) ξ‖ ≤
      |(ODE.floquetMode s r ξ 0).re| + |(ODE.floquetMode s r ξ 0).im| :=
    Complex.norm_le_abs_re_add_abs_im (ODE.floquetMode s r ξ 0)
  linarith

private theorem pendulum_r0_ne_zero {p : InvertedPendulum} {s : ℂ} {r : ℝ → Fin 2 → ℂ}
    (hne : r ≠ 0) (hode : ∀ τ, HasDerivAt (ODE.floquetMode s r)
      ((pendulumJ p τ).map Complex.ofReal *ᵥ ODE.floquetMode s r τ) τ) :
    (fun τ ↦ r τ 0) ≠ 0 := by
  intro hr0; apply hne
  have hy0 : ∀ τ : ℝ, ODE.floquetMode s r τ 0 = 0 := fun τ ↦ by
    have h0 : r τ 0 = 0 := congrFun hr0 τ
    simp only [ODE.floquetMode_apply, Pi.smul_apply, smul_eq_mul, h0, mul_zero]
  have hy1 : ∀ τ : ℝ, ODE.floquetMode s r τ 1 = 0 := fun τ ↦ by
    have hdc : HasDerivAt (fun t ↦ ODE.floquetMode s r t 0) 0 τ := by
      simpa only [show (fun t ↦ ODE.floquetMode s r t 0) = fun _ ↦ 0 from funext hy0] using
        hasDerivAt_const τ (0 : ℂ)
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pendulumJ_apply] using
      ((hasDerivAt_pi).mp (hode τ) 0).unique hdc
  ext τ i
  have hY0 : ODE.floquetMode s r τ i = 0 := by fin_cases i <;> simp [hy0 τ, hy1 τ]
  rw [ODE.floquetMode_apply, Pi.smul_apply, smul_eq_mul] at hY0
  exact (mul_eq_zero.mp hY0).resolve_left (Complex.exp_ne_zero _)

/-- **IVP instability of the inverted pendulum (`0 < s.re`).** Any nonzero `T̄`-periodic Floquet
mode of `pendulumJ p` (`0 < p.omegaBar`) with `0 < s.re` yields two `IsNondimPendulumSol p`
solutions, at least one unbounded on `[0, ∞)`. -/
theorem pendulum_ivp_unbounded_of_re_pos {p : InvertedPendulum} (hω : 0 < p.omegaBar)
    {s : ℂ} (hs : 0 < s.re) {r : ℝ → Fin 2 → ℂ}
    (hper : Function.Periodic r p.drivingPeriod) (hne : r ≠ 0)
    (hode : ∀ τ, HasDerivAt (ODE.floquetMode s r)
      ((pendulumJ p τ).map Complex.ofReal *ᵥ ODE.floquetMode s r τ) τ) :
    IsNondimPendulumSol p (fun τ ↦ (ODE.floquetMode s r τ 0).re) ∧
      IsNondimPendulumSol p (fun τ ↦ (ODE.floquetMode s r τ 0).im) ∧
      ((∀ B : ℝ, ∃ τ ≥ 0, B < |(ODE.floquetMode s r τ 0).re|) ∨
        (∀ B : ℝ, ∃ τ ≥ 0, B < |(ODE.floquetMode s r τ 0).im|)) :=
  ⟨(isNondimPendulumSol_iff_hasDerivAt_jet p _).mpr
      ⟨_, fun _ ↦ rfl, (hasDerivAt_re_im_realMatrix hode).1⟩,
    (isNondimPendulumSol_iff_hasDerivAt_jet p _).mpr
      ⟨_, fun _ ↦ rfl, (hasDerivAt_re_im_realMatrix hode).2⟩,
    unbounded_re_or_im_of_floquetMode_re_pos (pendulum_drivingPeriod_pos hω) hs
      (fun τ ↦ congrFun (hper τ) 0) (pendulum_r0_ne_zero hne hode)⟩

/-- Linear-combination closure (`c₁ • y₁ + c₂ • y₂`) for `IsNondimWinklerSol b`. -/
theorem isNondimWinklerSol_linear_comb {b : WinklerBeam} (c₁ c₂ : ℝ) {y₁ y₂ : ℝ → ℝ}
    (h₁ : IsNondimWinklerSol b y₁) (h₂ : IsNondimWinklerSol b y₂) :
    IsNondimWinklerSol b (c₁ • y₁ + c₂ • y₂) := by
  rw [isNondimWinklerSol_iff] at h₁ h₂ ⊢
  refine ⟨(h₁.1.const_smul c₁).add (h₂.1.const_smul c₂), fun xBar ↦ ?_⟩
  have hc14 : ContDiffAt ℝ 4 (c₁ • y₁) xBar := (h₁.1.const_smul c₁).contDiffAt
  have hc24 : ContDiffAt ℝ 4 (c₂ • y₂) xBar := (h₂.1.const_smul c₂).contDiffAt
  rw [iteratedDeriv_add hc14 hc24,
    iteratedDeriv_add (hc14.of_le (by norm_num)) (hc24.of_le (by norm_num))]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, iteratedDeriv_const_smul_field]
  linear_combination c₁ * h₁.2 xBar + c₂ * h₂.2 xBar

private theorem winkler_r0_ne_zero {b : WinklerBeam} {s : ℂ} {r : ℝ → Fin 4 → ℂ}
    (hne : r ≠ 0) (hode : ∀ xBar, HasDerivAt (ODE.floquetMode s r)
      ((winklerJ b xBar).map Complex.ofReal *ᵥ ODE.floquetMode s r xBar) xBar) :
    (fun xBar ↦ r xBar 0) ≠ 0 := by
  intro hr0; apply hne
  have hy0 : ∀ xBar : ℝ, ODE.floquetMode s r xBar 0 = 0 := fun xBar ↦ by
    have h0 : r xBar 0 = 0 := congrFun hr0 xBar
    simp only [ODE.floquetMode_apply, Pi.smul_apply, smul_eq_mul, h0, mul_zero]
  have hy_step (j : Fin 3) (hj : ∀ xBar : ℝ, ODE.floquetMode s r xBar j.castSucc = 0)
      (xBar : ℝ) : ODE.floquetMode s r xBar j.succ = 0 := by
    have hdc : HasDerivAt (fun t ↦ ODE.floquetMode s r t j.castSucc) 0 xBar := by
      simpa only [show (fun t ↦ ODE.floquetMode s r t j.castSucc) = fun _ ↦ 0 from funext hj]
        using hasDerivAt_const xBar (0 : ℂ)
    have hu := ((hasDerivAt_pi).mp (hode xBar) j.castSucc).unique hdc
    fin_cases j <;> simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, winklerJ_eq_of] using hu
  have hy1 := hy_step 0 hy0; have hy2 := hy_step 1 hy1; have hy3 := hy_step 2 hy2
  ext xBar i
  have hY0 : ODE.floquetMode s r xBar i = 0 := by
    fin_cases i
    · exact hy0 xBar
    · exact hy1 xBar
    · exact hy2 xBar
    · exact hy3 xBar
  rw [ODE.floquetMode_apply, Pi.smul_apply, smul_eq_mul] at hY0
  exact (mul_eq_zero.mp hY0).resolve_left (Complex.exp_ne_zero _)

/-- **BVP boundedness despite coexisting unstable Floquet modes.** Choosing zero weight on an
unstable mode (`0 < s₁.re`) in favor of a neutral mode (`s₂.re = 0`) yields a nontrivial globally
bounded solution `(0 : ℝ) • y₁ + (1 : ℝ) • y₂` of `IsNondimWinklerSol b`. -/
theorem winkler_bvp_bounded_despite_unstable_mode {b : WinklerBeam} (hω : 0 < b.omegaBar)
    {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : s₂.re = 0)
    {r₁ r₂ : ℝ → Fin 4 → ℂ} (hr₂ : Continuous r₂)
    (hper₁ : Function.Periodic r₁ b.lambdaBar) (hper₂ : Function.Periodic r₂ b.lambdaBar)
    (hne₁ : r₁ ≠ 0) (hne₂ : r₂ ≠ 0)
    (hode₁ : ∀ xBar, HasDerivAt (ODE.floquetMode s₁ r₁)
      ((winklerJ b xBar).map Complex.ofReal *ᵥ ODE.floquetMode s₁ r₁ xBar) xBar)
    (hode₂ : ∀ xBar, HasDerivAt (ODE.floquetMode s₂ r₂)
      ((winklerJ b xBar).map Complex.ofReal *ᵥ ODE.floquetMode s₂ r₂ xBar) xBar) :
    ∃ y₁ y₂ : ℝ → ℝ,
      IsNondimWinklerSol b y₁ ∧ (∀ B : ℝ, ∃ xBar ≥ 0, B < |y₁ xBar|) ∧
      IsNondimWinklerSol b y₂ ∧ y₂ ≠ 0 ∧ (∃ B ≥ 0, ∀ xBar, |y₂ xBar| ≤ B) ∧
      let y : ℝ → ℝ := (0 : ℝ) • y₁ + (1 : ℝ) • y₂
      IsNondimWinklerSol b y ∧ y ≠ 0 ∧ (∃ B ≥ 0, ∀ xBar, |y xBar| ≤ B) := by
  have hT : 0 < b.lambdaBar := winkler_lambdaBar_pos hω
  have hsol₁ := hasDerivAt_re_im_realMatrix hode₁
  obtain ⟨y₁, hy₁_sol, hy₁_unb⟩ : ∃ y₁ : ℝ → ℝ,
      IsNondimWinklerSol b y₁ ∧ ∀ B : ℝ, ∃ xBar ≥ 0, B < |y₁ xBar| := by
    rcases unbounded_re_or_im_of_floquetMode_re_pos hT hs₁
        (fun x ↦ congrFun (hper₁ x) 0) (winkler_r0_ne_zero hne₁ hode₁) with h | h
    · exact ⟨_, (isNondimWinklerSol_iff_hasDerivAt_winklerJ b _).mpr ⟨_, fun _ ↦ rfl, hsol₁.1⟩, h⟩
    · exact ⟨_, (isNondimWinklerSol_iff_hasDerivAt_winklerJ b _).mpr ⟨_, fun _ ↦ rfl, hsol₁.2⟩, h⟩
  have hsol₂ := hasDerivAt_re_im_realMatrix hode₂
  obtain ⟨B₂, hB₂0, hB₂⟩ := ODE.exists_norm_le_of_floquetMode_re_eq_zero hT hs₂ hr₂ hper₂
  have hle (xBar : ℝ) : ‖ODE.floquetMode s₂ r₂ xBar 0‖ ≤ B₂ :=
    (norm_le_pi_norm (ODE.floquetMode s₂ r₂ xBar) 0).trans (hB₂ xBar)
  obtain ⟨y₂, hy₂_sol, hy₂_ne, B, hB0, hy₂_bound⟩ : ∃ y₂ : ℝ → ℝ,
      IsNondimWinklerSol b y₂ ∧ y₂ ≠ 0 ∧ ∃ B ≥ 0, ∀ xBar, |y₂ xBar| ≤ B := by
    by_cases hre0 : (fun xBar ↦ (ODE.floquetMode s₂ r₂ xBar 0).re) ≠ 0
    · exact ⟨_, (isNondimWinklerSol_iff_hasDerivAt_winklerJ b _).mpr ⟨_, fun _ ↦ rfl, hsol₂.1⟩,
        hre0, B₂, hB₂0, fun x ↦ (Complex.abs_re_le_norm _).trans (hle x)⟩
    · refine ⟨_, (isNondimWinklerSol_iff_hasDerivAt_winklerJ b _).mpr ⟨_, fun _ ↦ rfl, hsol₂.2⟩,
        ?_, B₂, hB₂0, fun x ↦ (Complex.abs_im_le_norm _).trans (hle x)⟩
      push Not at hre0; intro him0; apply winkler_r0_ne_zero hne₂ hode₂; ext xBar
      have hY0 : ODE.floquetMode s₂ r₂ xBar 0 = 0 :=
        Complex.ext (congrFun hre0 xBar) (congrFun him0 xBar)
      rw [ODE.floquetMode_apply, Pi.smul_apply, smul_eq_mul] at hY0
      exact (mul_eq_zero.mp hY0).resolve_left (Complex.exp_ne_zero _)
  have hy_eq : (0 : ℝ) • y₁ + (1 : ℝ) • y₂ = y₂ := by simp
  exact ⟨y₁, y₂, hy₁_sol, hy₁_unb, hy₂_sol, hy₂_ne, ⟨B, hB0, hy₂_bound⟩,
    isNondimWinklerSol_linear_comb 0 1 hy₁_sol hy₂_sol, by simpa [hy_eq] using hy₂_ne,
    ⟨B, hB0, fun xBar ↦ by simpa [hy_eq] using hy₂_bound xBar⟩⟩

/-- **Concrete unmodulated Winkler comparison: bounded critical vs. unbounded subcritical mode.** -/
theorem winkler_unmod_critical_bounded_vs_subcritical_unbounded :
    let bCrit := paperWinklerBeam 0 1 (8 * Real.pi ^ 2)
    let yCrit : ℝ → ℝ := fun xBar ↦ Real.cos (2 * Real.pi * xBar)
    let bSub := paperWinklerBeam 0 1 0
    let ySub : ℝ → ℝ := fun xBar ↦
      Real.exp (Real.sqrt 2 * Real.pi * xBar) * Real.cos (Real.sqrt 2 * Real.pi * xBar)
    IsNondimWinklerSol bCrit yCrit ∧ yCrit ≠ 0 ∧ (∀ xBar, |yCrit xBar| ≤ 1) ∧
      IsNondimWinklerSol bSub ySub ∧ ∀ B : ℝ, ∃ xBar ≥ 0, B < |ySub xBar| := by
  intro bCrit yCrit bSub ySub
  have hphys : bCrit.IsPhysical := paperWinklerBeam_isPhysical _ _ _ one_pos
  have hK1 : bCrit.K1 = 0 := by
    have hk := paperWinklerBeam_kBar 0 1 (8 * Real.pi ^ 2)
    rw [WinklerBeam.kBar_def] at hk
    exact (div_eq_zero_iff.mp hk).resolve_right hphys.2.1.ne'
  have hcrit := unmod_exists_bounded_periodic_sol_at_pCritUnmod hphys.1 hphys.2.1 hK1
    (by rw [paperWinklerBeam_pCritUnmod]; rfl)
  let a : ℝ := Real.sqrt 2 * Real.pi
  let s : ℂ := (a : ℂ) * (1 + Complex.I)
  let r : ℝ → Fin 4 → ℂ := fun _ ↦ ![1, s, s ^ 2, s ^ 3]
  have hs4 : s ^ 4 = -16 * (Real.pi : ℂ) ^ 4 := by
    have hs2 : s ^ 2 = (2 * Real.pi ^ 2 : ℝ) * (2 * Complex.I) := by
      dsimp only [s, a]; rw [mul_pow, ← Complex.ofReal_pow, mul_pow, Real.sq_sqrt (by positivity)]
      push_cast; ring_nf; simp [Complex.I_sq]
    calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = 16 * (Real.pi : ℂ) ^ 4 * Complex.I ^ 2 := by rw [hs2]; push_cast; ring
      _ = -16 * (Real.pi : ℂ) ^ 4 := by rw [Complex.I_sq]; ring
  have hKb : bSub.kBar = 0 := paperWinklerBeam_kBar 0 1 0
  have hPb : bSub.pBar = 0 := paperWinklerBeam_pBar 0 1 0
  have hodeSub : ∀ xBar, HasDerivAt (ODE.floquetMode s r)
      ((winklerJ bSub xBar).map Complex.ofReal *ᵥ ODE.floquetMode s r xBar) xBar := fun xBar ↦ by
    refine (ODE.hasDerivAt_floquetMode s (hasDerivAt_const xBar _)).congr_deriv ?_
    rw [add_zero, ODE.floquetMode_apply, Matrix.mulVec_smul]
    have hJ : (winklerJ bSub xBar).map Complex.ofReal = winklerJ0 bSub := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [winklerJ_eq_of, winklerJ0_def, hKb, hPb]
    rw [hJ]; congr 1; ext i; fin_cases i
    · simp [r, winklerJ0_def]
    · simp [r, winklerJ0_def]; ring
    · simp [r, winklerJ0_def]; ring
    · simp [r, winklerJ0_def, hPb, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      linear_combination hs4
  have hySub_eq : ySub = fun xBar ↦ (ODE.floquetMode s r xBar 0).re := by
    ext xBar; simp only [ySub, ODE.floquetMode_apply, Pi.smul_apply, smul_eq_mul, r,
      Matrix.cons_val_zero, mul_one]
    have harg : s * (xBar : ℂ) = ((a * xBar : ℝ) : ℂ) + ((a * xBar : ℝ) : ℂ) * Complex.I := by
      dsimp only [s]; push_cast; ring
    rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
  have hySub_sol : IsNondimWinklerSol bSub ySub := by
    rw [hySub_eq, isNondimWinklerSol_iff_hasDerivAt_winklerJ]
    exact ⟨_, fun _ ↦ rfl, fun xBar ↦ ODE.hasDerivAt_re_realMatrix (hodeSub xBar)⟩
  have hySub_unb : ∀ B : ℝ, ∃ xBar ≥ 0, B < |ySub xBar| := fun B ↦ by
    have ha_pos : 0 < a := mul_pos (Real.sqrt_pos.mpr (by norm_num)) Real.pi_pos
    have hlim : Filter.Tendsto (fun k : ℕ ↦ Real.exp (a * (Real.sqrt 2 * (k : ℝ))))
        Filter.atTop Filter.atTop := Real.tendsto_exp_atTop.comp
      ((tendsto_natCast_atTop_atTop.const_mul_atTop
        (by positivity : (0 : ℝ) < Real.sqrt 2)).const_mul_atTop ha_pos)
    obtain ⟨k, hk⟩ := (hlim.eventually_gt_atTop B).exists
    refine ⟨Real.sqrt 2 * (k : ℝ), by positivity, ?_⟩
    have harg : a * (Real.sqrt 2 * (k : ℝ)) = (k : ℝ) * (2 * Real.pi) := by
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      dsimp only [a]; linear_combination (k : ℝ) * Real.pi * hsq2
    have hval : ySub (Real.sqrt 2 * (k : ℝ)) = Real.exp (a * (Real.sqrt 2 * (k : ℝ))) := by
      dsimp only [ySub]; rw [show Real.sqrt 2 * Real.pi = a from rfl, harg]; simp
    rwa [hval, abs_of_pos (Real.exp_pos _)]
  exact ⟨hcrit.2.2.2.2.2.2.2.2.1, hcrit.2.2.2.2.2.1, hcrit.2.2.2.2.2.2.1, hySub_sol, hySub_unb⟩

end IVPvsBVPStability

/-! ### 4. Compiled Source Discrepancy Witnesses & Repairs -/

section SourceErrata

private theorem hillApply_five_modes_eq {n : Type*} [Fintype n] (J : ℤ → Matrix n n ℂ) (Ω : ℝ)
    (r : ℤ → n → ℂ) (h : ℤ) :
    ODE.hillApply {-2, -1, 0, 1, 2} J Ω r h =
      J (-2) *ᵥ r (h + 2) + J (-1) *ᵥ r (h + 1) + J 0 *ᵥ r h +
        J 1 *ᵥ r (h - 1) + J 2 *ᵥ r (h - 2) - (Complex.I * (h : ℂ) * (Ω : ℂ)) • r h := by
  rw [ODE.hillApply_def,
    Finset.sum_insert (by decide : (-2 : ℤ) ∉ ({-1, 0, 1, 2} : Finset ℤ)),
    Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1, 2} : Finset ℤ)),
    Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1, 2} : Finset ℤ)),
    Finset.sum_insert (by decide : (1 : ℤ) ∉ ({2} : Finset ℤ)), Finset.sum_singleton,
    show h - (-2) = h + 2 by omega, show h - (-1) = h + 1 by omega, show h - 0 = h by omega]
  abel

/-- Exact five-mode `h = 0` Hill harmonic-balance expansion on `S = {-2, -1, 0, 1, 2}`. -/
theorem hillApply_five_modes_zero {n : Type*} [Fintype n] (J : ℤ → Matrix n n ℂ) (Ω : ℝ)
    (r : ℤ → n → ℂ) :
    ODE.hillApply {-2, -1, 0, 1, 2} J Ω r 0 =
      J 0 *ᵥ r 0 + J 1 *ᵥ r (-1) + J (-1) *ᵥ r 1 + J (-2) *ᵥ r 2 + J 2 *ᵥ r (-2) := by
  rw [hillApply_five_modes_eq]
  simp only [Int.cast_zero, mul_zero, zero_mul, zero_smul, sub_zero, zero_add, zero_sub]
  abel

/-- **Source erratum witness (`h = 0` multiplication order).** The `k = -2` term is left
multiplication `J (-2) *ᵥ r 2`; `Matrix.vecMul (r 2) (J (-2))` disagrees on a concrete `2 × 2`
pair and fails `ODE.hillApply`. -/
theorem source_erratum_hill_h0_order :
    (∀ {n : Type*} [Fintype n] (J : ℤ → Matrix n n ℂ) (Ω : ℝ) (r : ℤ → n → ℂ),
      ODE.hillApply {-2, -1, 0, 1, 2} J Ω r 0 =
        J 0 *ᵥ r 0 + J 1 *ᵥ r (-1) + J (-1) *ᵥ r 1 + J (-2) *ᵥ r 2 + J 2 *ᵥ r (-2)) ∧
    ∃ (J : ℤ → Matrix (Fin 2) (Fin 2) ℂ) (r : ℤ → Fin 2 → ℂ) (Ω : ℝ),
      J (-2) *ᵥ r 2 ≠ Matrix.vecMul (r 2) (J (-2)) ∧
        ODE.hillApply {-2, -1, 0, 1, 2} J Ω r 0 ≠
          J 0 *ᵥ r 0 + J 1 *ᵥ r (-1) + J (-1) *ᵥ r 1 +
            Matrix.vecMul (r 2) (J (-2)) + J 2 *ᵥ r (-2) := by
  refine ⟨fun J Ω r ↦ hillApply_five_modes_zero J Ω r, ?_⟩
  let J : ℤ → Matrix (Fin 2) (Fin 2) ℂ := Pi.single (-2) !![(0 : ℂ), 1; 0, 0]
  let r : ℤ → Fin 2 → ℂ := Pi.single 2 ![0, 1]
  refine ⟨J, r, 1, ?_, ?_⟩
  · intro heq; have h0 := congrFun heq 0; simp [J, r] at h0
  · rw [hillApply_five_modes_zero]; intro heq; have h0 := congrFun heq 0; simp [J, r] at h0

/-- Exact five-mode `h = -1` Hill harmonic-balance expansion on `S = {-2, -1, 0, 1, 2}`. -/
theorem hillApply_five_modes_neg_one {n : Type*} [Fintype n] (J : ℤ → Matrix n n ℂ) (Ω : ℝ)
    (r : ℤ → n → ℂ) :
    ODE.hillApply {-2, -1, 0, 1, 2} J Ω r (-1) =
      J 0 *ᵥ r (-1) + (Complex.I * (Ω : ℂ)) • r (-1) +
        J 1 *ᵥ r (-2) + J (-1) *ᵥ r 0 + J 2 *ᵥ r (-3) + J (-2) *ᵥ r 1 := by
  rw [hillApply_five_modes_eq]; norm_num; abel

/-- **Source erratum witness (`h = -1` shift index).** At `h = -1`, the `k = 1` term uses
`h - k = -2`, i.e., `J 1 *ᵥ r (-2)` rather than `J 1 *ᵥ r 2`, witnessed on `paperDampedPendulum 1`.
-/
theorem source_erratum_hill_hNeg1_index :
    (∀ {n : Type*} [Fintype n] (J : ℤ → Matrix n n ℂ) (Ω : ℝ) (r : ℤ → n → ℂ),
      ODE.hillApply {-2, -1, 0, 1, 2} J Ω r (-1) =
        J 0 *ᵥ r (-1) + (Complex.I * (Ω : ℂ)) • r (-1) +
          J 1 *ᵥ r (-2) + J (-1) *ᵥ r 0 + J 2 *ᵥ r (-3) + J (-2) *ᵥ r 1) ∧
    ∃ (J : ℤ → Matrix (Fin 2) (Fin 2) ℂ) (r : ℤ → Fin 2 → ℂ) (Ω : ℝ),
      J 1 *ᵥ r 2 ≠ J 1 *ᵥ r (-2) ∧
        ODE.hillApply {-2, -1, 0, 1, 2} J Ω r (-1) ≠
          J 0 *ᵥ r (-1) + (Complex.I * (Ω : ℂ)) • r (-1) +
            J 1 *ᵥ r 2 + J (-1) *ᵥ r 0 + J 2 *ᵥ r (-3) + J (-2) *ᵥ r 1 := by
  refine ⟨fun J Ω r ↦ hillApply_five_modes_neg_one J Ω r, ?_⟩
  let p := paperDampedPendulum 1
  let r : ℤ → Fin 2 → ℂ := Pi.single 2 ![1, 0]
  refine ⟨pendulumJMode p, r, p.omegaBar, ?_, ?_⟩
  · intro heq; have h1 := congrFun heq 1; simp [p, r, Matrix.mulVec, dotProduct] at h1
  · rw [hillApply_five_modes_neg_one]; intro heq
    have h1 := congrFun heq 1; simp [p, r, Matrix.mulVec, dotProduct] at h1; norm_num at h1

/-- Exact `(i, i)` diagonal block of `ODE.hillTruncMatrix M S J Ω` whenever `(0 : ℤ) ∈ S`. -/
theorem hillTruncMatrix_diagBlock_eq {n : Type*} [DecidableEq n] (M : ℕ) {S : Finset ℤ}
    (h0 : (0 : ℤ) ∈ S) (J : ℤ → Matrix n n ℂ) (Ω : ℝ) (i : Fin (2 * M + 1)) :
    Matrix.of (fun a b : n ↦ ODE.hillTruncMatrix M S J Ω (i, a) (i, b)) =
      J 0 - (Complex.I * (ODE.hillTruncIndex M i : ℂ) * (Ω : ℂ)) • (1 : Matrix n n ℂ) := by
  ext a b
  simp only [Matrix.of_apply, ODE.hillTruncMatrix_apply, sub_self, h0, ↓reduceIte,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Prod.mk.injEq, true_and]
  by_cases hab : a = b <;> simp [hab]

/-- **Source erratum witness (missing imaginary unit in the `(2, 2)` diagonal block).** For
`M ≥ 2` and `0 ∈ S`, the `h = 2` diagonal block is `J 0 - (2 * Complex.I * Ω) • 1 ≠
J 0 - (2 * Ω) • 1` whenever `Ω ≠ 0`. -/
theorem source_erratum_hill_diag_missing_I {n : Type*} [DecidableEq n] [Nonempty n]
    {M : ℕ} (hM : 2 ≤ M) {S : Finset ℤ} (h0 : (0 : ℤ) ∈ S) (J : ℤ → Matrix n n ℂ)
    {Ω : ℝ} (hΩ : Ω ≠ 0) :
    let i : Fin (2 * M + 1) := ⟨M + 2, by omega⟩
    ODE.hillTruncIndex M i = 2 ∧
      Matrix.of (fun a b : n ↦ ODE.hillTruncMatrix M S J Ω (i, a) (i, b)) =
        J 0 - (2 * Complex.I * (Ω : ℂ)) • (1 : Matrix n n ℂ) ∧
      Matrix.of (fun a b : n ↦ ODE.hillTruncMatrix M S J Ω (i, a) (i, b)) ≠
        J 0 - (2 * (Ω : ℂ)) • (1 : Matrix n n ℂ) := by
  intro i
  have hi : ODE.hillTruncIndex M i = 2 := by rw [ODE.hillTruncIndex_def]; dsimp only [i]; omega
  have hdiag : Matrix.of (fun a b : n ↦ ODE.hillTruncMatrix M S J Ω (i, a) (i, b)) =
      J 0 - (2 * Complex.I * (Ω : ℂ)) • (1 : Matrix n n ℂ) := by
    rw [hillTruncMatrix_diagBlock_eq M h0 J Ω i, hi]; congr 2; push_cast; ring
  refine ⟨hi, hdiag, ?_⟩
  rw [hdiag]; intro heq; obtain ⟨a⟩ := ‹Nonempty n›
  have haa := congrArg (fun M : Matrix n n ℂ ↦ M a a) heq
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one] at haa
  have him := congrArg Complex.im haa
  simp only [Complex.sub_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, add_zero, sub_zero,
    mul_one] at him
  exact hΩ (by linarith)

/-- **Source erratum witness (rational subharmonic periodicity inside `(0, 0.5)`).** At
`p := { M := 1, L := 1, k := 2, c := 0, g := 1, A := 0, Ω := 3 }`, `s = i`, and
`r _ = ![1, i]`, `(s, r)` is a `p.drivingPeriod`-periodic Floquet mode of `pendulumJ p` in the
first Brillouin zone with `s.im / p.omegaBar = 1 / 3 ∈ (0, 1 / 2)` and real first coordinate
`Real.cos`, which is a nontrivial `3 * p.drivingPeriod`-periodic `IsNondimPendulumSol p` (neither
`T̄`-periodic nor `2T̄`-periodic). -/
theorem source_erratum_pendulum_rational_subharmonic :
    let p : InvertedPendulum := { M := 1, L := 1, k := 2, c := 0, g := 1, A := 0, Ω := 3 }
    let s : ℂ := Complex.I
    let r : ℝ → Fin 2 → ℂ := fun _ ↦ ![1, Complex.I]
    p.IsPhysical ∧ p.cBar = 0 ∧ p.aBar = 0 ∧ p.omegaBar = 3 ∧
      p.drivingPeriod = 2 * Real.pi / 3 ∧
      ODE.IsInFirstBrillouinWindow p.omegaBar 0 s ∧
      s.im / p.omegaBar = 1 / 3 ∧
      s.im / p.omegaBar ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      s.im / p.omegaBar ∉ ({0, 1 / 2} : Set ℝ) ∧
      Function.Periodic r p.drivingPeriod ∧ r ≠ 0 ∧
      (∀ τ, HasDerivAt (ODE.floquetMode s r)
        ((pendulumJ p τ).map Complex.ofReal *ᵥ ODE.floquetMode s r τ) τ) ∧
      (fun τ ↦ (ODE.floquetMode s r τ 0).re) = Real.cos ∧
      IsNondimPendulumSol p Real.cos ∧ Real.cos ≠ 0 ∧
      Function.Periodic Real.cos (3 * p.drivingPeriod) ∧ Function.IsPosPeriodic Real.cos ∧
      ¬ Function.Periodic Real.cos p.drivingPeriod ∧
      ¬ Function.Periodic Real.cos (2 * p.drivingPeriod) := by
  intro p s r
  have hphys : p.IsPhysical := by rw [InvertedPendulum.isPhysical_iff]; norm_num [p]
  have hω0 : p.omega0 = 1 := by rw [InvertedPendulum.omega0_def]; norm_num [p]
  have hcBar : p.cBar = 0 := by rw [InvertedPendulum.cBar_def, hω0]; norm_num [p]
  have haBar : p.aBar = 0 := by rw [InvertedPendulum.aBar_def, hω0]; norm_num [p]
  have hωBar : p.omegaBar = 3 := by rw [InvertedPendulum.omegaBar_def, hω0]; norm_num [p]
  have hT : p.drivingPeriod = 2 * Real.pi / 3 := by rw [InvertedPendulum.drivingPeriod_def, hωBar]
  have hwin : ODE.IsInFirstBrillouinWindow p.omegaBar 0 s := by
    rw [ODE.isInFirstBrillouinWindow_iff, hωBar]; norm_num [s]
  have hratio : s.im / p.omegaBar = 1 / 3 := by rw [hωBar]; norm_num [s]
  have hr_per : Function.Periodic r p.drivingPeriod := fun _ ↦ rfl
  have hr_ne : r ≠ 0 := fun h ↦ by simpa [r] using congrFun (congrFun h 0) 0
  have hode : ∀ τ, HasDerivAt (ODE.floquetMode s r)
      ((pendulumJ p τ).map Complex.ofReal *ᵥ ODE.floquetMode s r τ) τ := by
    rw [ODE.hasDerivAt_floquetMode_iff]
    intro τ
    refine (hasDerivAt_const τ ![1, Complex.I]).congr_deriv ?_
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, pendulumJ_eq, haBar, hcBar, s, r]
  have hre_cos : (fun τ ↦ (ODE.floquetMode s r τ 0).re) = Real.cos := by
    ext τ
    simp [ODE.floquetMode_apply, s, r, mul_comm Complex.I (τ : ℂ), Complex.exp_mul_I,
      Complex.cos_ofReal_re]
  have hsol : IsNondimPendulumSol p Real.cos := by
    rw [isNondimPendulumSol_iff]; refine ⟨Real.contDiff_cos, fun τ ↦ ?_⟩
    have hcos2 : iteratedDeriv 2 Real.cos τ = -Real.cos τ := by simp
    rw [hcBar, haBar, zero_mul, add_zero, zero_mul, add_zero, one_mul, hcos2]; ring
  have hper3 : Function.Periodic Real.cos (3 * p.drivingPeriod) := by
    rw [hT, show 3 * (2 * Real.pi / 3) = 2 * Real.pi by ring]; exact Real.cos_periodic
  have hposper : Function.IsPosPeriodic Real.cos := by
    rw [Function.isPosPeriodic_iff]; exact ⟨2 * Real.pi, Real.two_pi_pos, Real.cos_periodic⟩
  have hnot1 : ¬ Function.Periodic Real.cos p.drivingPeriod := fun h ↦ by
    have h0 := h 0
    rw [zero_add, Real.cos_zero, hT, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three] at h0
    norm_num at h0
  have hnot2 : ¬ Function.Periodic Real.cos (2 * p.drivingPeriod) := fun h ↦ by
    have h0 := h 0
    rw [zero_add, Real.cos_zero, hT, show 2 * (2 * Real.pi / 3) = Real.pi / 3 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_three] at h0
    norm_num at h0
  refine ⟨hphys, hcBar, haBar, hωBar, hT, hwin, hratio, ?_, ?_, hr_per, hr_ne, hode, hre_cos,
    hsol, fun h ↦ by simpa using congrFun h 0, hper3, hposper, hnot1, hnot2⟩
  · rw [hratio]; exact ⟨by norm_num, by norm_num⟩
  · rw [hratio]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; norm_num

end SourceErrata

end Papers.arxiv_2509_01805
