module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andres Galindo-Olarte, Joseph Nakao,
   Mirjeta Pasha, Jing-Mei Qiu, William Taitano, "A Nodal Discontinuous Galerkin Method with
   Rank-Adaptive Velocity Space Representation for the Multiscale BGK Model", arXiv:2508.16564,
   https://arxiv.org/abs/2508.16564. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2508_16564.IMEXScheme

import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Asymptotic-Preserving Limit of the ARS(2,2,2) IMEX–QCM Scheme

Formalizes the asymptotic-preserving limit `ε → 0⁺` of the stiffly accurate second-order
`ARS(2,2,2)` implicit–explicit Runge–Kutta nodal discontinuous Galerkin scheme with quadrature
corrected moments (QCM) to the limiting QCM discrete Maxwellian, together with an end-to-end
`NDG2` non-vacuity witness under standard Lean axioms.

## Main declarations

* `tendsto_imexStage1_qcmMaxwellian_fixed`, `tendsto_imexStage2_qcmMaxwellian_fixed`,
  `tendsto_dgCellPoly_imexStage2_qcmMaxwellian_fixed`: fixed-state stage-1 and stage-2 kinetic
  matrix convergence and nodal DG polynomial convergence as `ε → 0⁺`.
* `tendsto_imexScheme_qcmMaxwellian_nhdsWithin`,
  `tendsto_imexScheme_qcmMaxwellian_of_tendsto_inputs`, `tendsto_imexSingleStep_qcmMaxwellian`,
  `tendsto_imexQCM_scheme_asymptotic_limit`: general `ε`-dependent, converging-QCM-parameter,
  single-step, and coupled QCM-equipped `ARS(2,2,2)` scheme asymptotic-preserving limit theorems
  for spatially varying Knudsen profiles `epsNode ε i p → 0⁺`.
* `exists_imex_ars222_qcm_ndg2_witness`: end-to-end intended-domain `NDG2` (`N_x = 4`, `k = 1`,
  `N_v = 2`) witness with spatially varying non-equilibrium initial distribution `C0`, CFL time
  step `dt > 0`, exact periodic conservation, QCM residual vanishing, moment consistency, and
  convergence as `ε → 0⁺`.

## Source correspondence

* `sec_algorithm.tex:325–359`, Proposition 1 (Eq. (41a)–(41d), Eq. (46a)–(48)):
  `tendsto_imexStage1_qcmMaxwellian_fixed`, `tendsto_imexStage2_qcmMaxwellian_fixed`,
  `tendsto_dgCellPoly_imexStage2_qcmMaxwellian_fixed`,
  `tendsto_imexScheme_qcmMaxwellian_nhdsWithin`,
  `tendsto_imexScheme_qcmMaxwellian_of_tendsto_inputs`, `tendsto_imexSingleStep_qcmMaxwellian`,
  `tendsto_imexQCM_scheme_asymptotic_limit`.
* `sec_algorithm.tex:214–359`, `sec_numerics.tex`: `exists_imex_ars222_qcm_ndg2_witness`.

## Formalization Notes

* `sec_algorithm.tex:325–359`, Proposition 1: the paper's proof takes `ε → 0` formally in Eq. (48)
  while implicitly assuming that the `ε`-dependent transport-plus-state combinations
  `(A^i_p)^{(0)}`, `(A^i_p)^{(1)}`, and stage-1 Maxwellian `M_U(x^i_p, t^{(1)})` remain bounded
  and that the stage-2 QCM Maxwellian `M_U(x^i_p, t^{(2)})` converges as `ε → 0⁺` (noting in
  `sec_algorithm.tex:361` that discrete QCM behavior in the limit is subtle). We formalize the
  limit rigorously via `Filter.Tendsto` along `𝓝[>] 0`, making explicit the boundedness
  (`hBddA0`, `hBddA1`, `hBddM1`) or QCM parameter convergence (`hParam2`, `TM2_lim i p ≠ 0`)
  hypotheses; `tendsto_imexQCM_scheme_asymptotic_limit` couples Eq. (41a)–(41d) and
  `IsQCMCorrected` directly, proving stage-1 kinetic convergence, stage-2 moment convergence, and
  limiting QCM consistency without extra boundedness assumptions on stage 1 or transport fluxes.

All declarations live in `namespace Papers.arxiv_2508_16564` and use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2508_16564

open NumericalAnalysis.DiscontinuousGalerkin
open Filter
open scoped Matrix Topology Filter

/-! ### 1. Asymptotic Limit `ε → 0⁺` to the Quadrature-Corrected Local Maxwellian -/

section AsymptoticLimit

private lemma tendsto_self_div_self_add {l : Filter ℝ} {u : ℝ → ℝ} {a : ℝ} (ha : a ≠ 0)
    (hu : Tendsto u l (𝓝 0)) : Tendsto (fun ε ↦ u ε / (u ε + a)) l (𝓝 0) := by
  have hval : (0 : ℝ) / ((0 : ℝ) + a) = 0 := zero_div _
  rw [← hval]
  exact hu.div (hu.add tendsto_const_nhds) (by simpa using ha)

private lemma tendsto_const_div_self_add {l : Filter ℝ} {u : ℝ → ℝ} {a : ℝ} (ha : a ≠ 0)
    (hu : Tendsto u l (𝓝 0)) : Tendsto (fun ε ↦ a / (u ε + a)) l (𝓝 1) := by
  have hval : a / ((0 : ℝ) + a) = 1 := by simp [div_self ha]
  rw [← hval]
  exact tendsto_const_nhds.div (hu.add tendsto_const_nhds) (by simpa using ha)

private lemma tendsto_self_mul_const_div_sq {l : Filter ℝ} {u : ℝ → ℝ} {a : ℝ} (c : ℝ)
    (ha : a ≠ 0) (hu : Tendsto u l (𝓝 0)) :
    Tendsto (fun ε ↦ u ε * c / (u ε + a) ^ 2) l (𝓝 0) := by
  have hval : (0 : ℝ) * c / ((0 : ℝ) + a) ^ 2 = 0 := by simp
  rw [← hval]
  exact (hu.mul tendsto_const_nhds).div ((hu.add tendsto_const_nhds).pow 2)
    (pow_ne_zero 2 (by simpa using ha))

private lemma tendsto_zero_mul_eventually_bounded {l : Filter ℝ} {α x : ℝ → ℝ}
    (hα : Tendsto α l (𝓝 0)) (hx : ∃ B : ℝ, ∀ᶠ ε in l, |x ε| ≤ B) :
    Tendsto (fun ε ↦ α ε * x ε) l (𝓝 0) := by
  obtain ⟨B, hB⟩ := hx
  let B' := max B 1
  have hB'_pos : 0 < B' := zero_lt_one.trans_le (le_max_right B 1)
  rw [Metric.tendsto_nhds] at hα ⊢
  intro η hη
  filter_upwards [hα (η / B') (div_pos hη hB'_pos), hB] with ε hαε hxε
  rw [Real.dist_eq, sub_zero] at hαε ⊢
  calc |α ε * x ε| = |α ε| * |x ε| := abs_mul _ _
    _ ≤ |α ε| * B' := mul_le_mul_of_nonneg_left (hxε.trans (le_max_left B 1)) (abs_nonneg _)
    _ < (η / B') * B' := mul_lt_mul_of_pos_right hαε hB'_pos
    _ = η := div_mul_cancel₀ η hB'_pos.ne'

private lemma continuousAt_qcmDiscreteMaxwellian {nv : ℕ} (vx vy : Fin nv → ℝ)
    (nM uxM uyM TM : ℝ) (hTM : TM ≠ 0) (mv ny : Fin nv) :
    ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ ↦
      qcmDiscreteMaxwellian vx vy p.1 p.2.1 p.2.2.1 p.2.2.2 mv ny) (nM, uxM, uyM, TM) := by
  simp only [qcmDiscreteMaxwellian_apply, qcmNormalization_apply,
    qcmFactorX_apply, qcmFactorY_apply]
  let pt := (nM, uxM, uyM, TM)
  have hp1 : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ ↦ p.1) pt := continuous_fst.continuousAt
  have hp2 : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ ↦ p.2.1) pt :=
    (continuous_fst.comp continuous_snd).continuousAt
  have hp3 : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ ↦ p.2.2.1) pt :=
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt
  have hp4 : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ ↦ p.2.2.2) pt :=
    (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousAt
  have hexp (c : ℝ) {g : (ℝ × ℝ × ℝ × ℝ) → ℝ} (hg : ContinuousAt g pt) :
      ContinuousAt (fun p ↦ Real.exp (-(c - g p) ^ 2 / (2 * p.2.2.2))) pt :=
    Real.continuous_exp.continuousAt.comp
      ((((continuousAt_const.sub hg).pow 2).neg).div
        (continuousAt_const.mul hp4) (mul_ne_zero two_ne_zero hTM))
  exact (hp1.div ((continuousAt_const.mul continuousAt_const).mul hp4)
    (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hTM)).mul
    ((hexp (vx mv) hp2).mul (hexp (vy ny) hp3))

private lemma tendsto_matrix_of_entrywise {nv : ℕ} {l : Filter ℝ}
    {F : ℝ → Matrix (Fin nv) (Fin nv) ℝ} {L : Matrix (Fin nv) (Fin nv) ℝ}
    (h : ∀ mv ny : Fin nv, Tendsto (fun ε ↦ F ε mv ny) l (𝓝 (L mv ny))) :
    Tendsto F l (𝓝 L) :=
  (continuous_matrix fun mv ny ↦
    (continuous_apply ny).comp (continuous_apply mv)).continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr fun mv ↦ tendsto_pi_nhds.mpr fun ny ↦ h mv ny)

private lemma tendsto_entrywise_of_matrix {nv : ℕ} {l : Filter ℝ}
    {F : ℝ → Matrix (Fin nv) (Fin nv) ℝ} {L : Matrix (Fin nv) (Fin nv) ℝ}
    (h : Tendsto F l (𝓝 L)) (mv ny : Fin nv) :
    Tendsto (fun ε ↦ F ε mv ny) l (𝓝 (L mv ny)) :=
  (continuous_id.matrix_elem mv ny).continuousAt.tendsto.comp h

/-- **Fixed-state stage-1 asymptotic limit**: for fixed `0 < dt`, initial state `C0`, transport
flux `F0`, and QCM Maxwellian `M1`, any family `C1(ε)` solving `IsIMEXKineticStage1` for
`ε ∈ 𝓝[>] 0` converges to `M1` both entrywise and in the matrix topology as `ε → 0⁺`. -/
theorem tendsto_imexStage1_qcmMaxwellian_fixed {nv : ℕ} {dt : ℝ} (hdt : 0 < dt)
    (vx vy : Fin nv → ℝ) (C0 F0 : Matrix (Fin nv) (Fin nv) ℝ)
    (nM1 uxM1 uyM1 TM1 : ℝ) (C1 : ℝ → Matrix (Fin nv) (Fin nv) ℝ)
    (hStage1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsIMEXKineticStage1 dt ε C0 F0
        (qcmDiscreteMaxwellian vx vy nM1 uxM1 uyM1 TM1) (C1 ε)) :
    let M1 := qcmDiscreteMaxwellian vx vy nM1 uxM1 uyM1 TM1
    (∀ mv ny : Fin nv, Tendsto (fun ε ↦ C1 ε mv ny) (𝓝[>] 0) (𝓝 (M1 mv ny))) ∧
      Tendsto C1 (𝓝[>] 0) (𝓝 M1) := by
  intro M1
  have ha : imexGamma * dt ≠ 0 := (mul_pos imexGamma_pos hdt).ne'
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds continuousAt_id.tendsto
  have hEntry (mv ny : Fin nv) : Tendsto (fun ε ↦ C1 ε mv ny) (𝓝[>] 0) (𝓝 (M1 mv ny)) := by
    have hEq : (fun ε ↦ C1 ε mv ny) =ᶠ[𝓝[>] (0 : ℝ)] fun ε ↦
        (ε / (ε + imexGamma * dt)) * imexAuxStage0 dt C0 F0 mv ny +
          (imexGamma * dt / (ε + imexGamma * dt)) * M1 mv ny := by
      filter_upwards [hStage1, self_mem_nhdsWithin] with ε hS1 hε
      rw [(isIMEXKineticStage1_iff hdt hε _ _ _ _).mp hS1, imexResolvedStage1_apply,
        Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    rw [tendsto_congr' hEq]
    simpa using ((tendsto_self_div_self_add ha hid).mul_const (imexAuxStage0 dt C0 F0 mv ny)).add
      ((tendsto_const_div_self_add ha hid).mul_const (M1 mv ny))
  exact ⟨hEntry, tendsto_matrix_of_entrywise hEntry⟩

/-- **Fixed-state stage-2 asymptotic limit**: for fixed `0 < dt`, `C0`, `F0`, `F1`, and QCM
Maxwellians `M1`, `M2`, any family `(C1(ε), C2(ε))` solving `(IsIMEXKineticStage1,
IsIMEXKineticStage2)` for `ε ∈ 𝓝[>] 0` satisfies `C2(ε) → M2` as `ε → 0⁺`. -/
theorem tendsto_imexStage2_qcmMaxwellian_fixed {nv : ℕ} {dt : ℝ} (hdt : 0 < dt)
    (vx vy : Fin nv → ℝ) (C0 F0 F1 : Matrix (Fin nv) (Fin nv) ℝ)
    (nM1 uxM1 uyM1 TM1 nM2 uxM2 uyM2 TM2 : ℝ)
    (C1 C2 : ℝ → Matrix (Fin nv) (Fin nv) ℝ)
    (hStage1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsIMEXKineticStage1 dt ε C0 F0
        (qcmDiscreteMaxwellian vx vy nM1 uxM1 uyM1 TM1) (C1 ε))
    (hStage2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsIMEXKineticStage2 dt ε C0 F0 F1
        (qcmDiscreteMaxwellian vx vy nM1 uxM1 uyM1 TM1) (C1 ε)
        (qcmDiscreteMaxwellian vx vy nM2 uxM2 uyM2 TM2) (C2 ε)) :
    let M2 := qcmDiscreteMaxwellian vx vy nM2 uxM2 uyM2 TM2
    (∀ mv ny : Fin nv, Tendsto (fun ε ↦ C2 ε mv ny) (𝓝[>] 0) (𝓝 (M2 mv ny))) ∧
      Tendsto C2 (𝓝[>] 0) (𝓝 M2) := by
  intro M2
  let M1 := qcmDiscreteMaxwellian vx vy nM1 uxM1 uyM1 TM1
  have ha : imexGamma * dt ≠ 0 := (mul_pos imexGamma_pos hdt).ne'
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds continuousAt_id.tendsto
  have hEntry (mv ny : Fin nv) : Tendsto (fun ε ↦ C2 ε mv ny) (𝓝[>] 0) (𝓝 (M2 mv ny)) := by
    have hEq : (fun ε ↦ C2 ε mv ny) =ᶠ[𝓝[>] (0 : ℝ)] fun ε ↦
        (ε / (ε + imexGamma * dt)) * imexAuxStage1 dt C0 F0 F1 mv ny +
          (ε * (1 - imexGamma) * dt / (ε + imexGamma * dt) ^ 2) *
            (M1 mv ny - imexAuxStage0 dt C0 F0 mv ny) +
          (imexGamma * dt / (ε + imexGamma * dt)) * M2 mv ny := by
      filter_upwards [hStage1, hStage2, self_mem_nhdsWithin] with ε hS1 hS2 hε
      rw [isIMEXKineticStage1_iff hdt hε] at hS1
      rw [isIMEXKineticStage2_iff hdt hε, hS1, imexResolvedStage2_eq_substituted hdt hε] at hS2
      rw [hS2, imexSubstitutedStage2_apply, Matrix.add_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.sub_apply,
        smul_eq_mul, smul_eq_mul, smul_eq_mul]
    rw [tendsto_congr' hEq]
    simpa [mul_assoc] using
      (((tendsto_self_div_self_add ha hid).mul_const (imexAuxStage1 dt C0 F0 F1 mv ny)).add
        ((tendsto_self_mul_const_div_sq ((1 - imexGamma) * dt) ha hid).mul_const
          (M1 mv ny - imexAuxStage0 dt C0 F0 mv ny))).add
        ((tendsto_const_div_self_add ha hid).mul_const (M2 mv ny))
  exact ⟨hEntry, tendsto_matrix_of_entrywise hEntry⟩

/-- **Reconstructed nodal DG polynomial fixed-state asymptotic limit**: for fixed `0 < dt` and
stage terms on a `UniformMesh nx`, evaluating the reconstructed nodal DG polynomial of `C2(ε)` at
any Gauss–Legendre node `m.cellNodes k i p` converges as `ε → 0⁺` to the QCM Maxwellian nodal
value `M2 i p mv ny`. -/
theorem tendsto_dgCellPoly_imexStage2_qcmMaxwellian_fixed {nx nv : ℕ} (m : UniformMesh nx)
    (k : ℕ) {dt : ℝ} (hdt : 0 < dt) (vx vy : Fin nv → ℝ)
    (C0 F0 F1 : Fin nx → Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ)
    (nM1 uxM1 uyM1 TM1 nM2 uxM2 uyM2 TM2 : Fin nx → Fin (k + 1) → ℝ)
    (C1 C2 : ℝ → Fin nx → Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ)
    (hStage1 : ∀ i : Fin nx, ∀ p : Fin (k + 1), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsIMEXKineticStage1 dt ε (C0 i p) (F0 i p)
        (qcmDiscreteMaxwellian vx vy (nM1 i p) (uxM1 i p) (uyM1 i p) (TM1 i p)) (C1 ε i p))
    (hStage2 : ∀ i : Fin nx, ∀ p : Fin (k + 1), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsIMEXKineticStage2 dt ε (C0 i p) (F0 i p) (F1 i p)
        (qcmDiscreteMaxwellian vx vy (nM1 i p) (uxM1 i p) (uyM1 i p) (TM1 i p)) (C1 ε i p)
        (qcmDiscreteMaxwellian vx vy (nM2 i p) (uxM2 i p) (uyM2 i p) (TM2 i p)) (C2 ε i p))
    (i : Fin nx) (p : Fin (k + 1)) (mv ny : Fin nv) :
    Tendsto
      (fun ε ↦ (m.dgCellPoly k i (fun q ↦ C2 ε i q mv ny)).eval (m.cellNodes k i p))
      (𝓝[>] 0)
      (𝓝 (qcmDiscreteMaxwellian vx vy (nM2 i p) (uxM2 i p) (uyM2 i p) (TM2 i p) mv ny)) := by
  simp_rw [m.dgCellPoly_eval_node]
  exact (tendsto_imexStage2_qcmMaxwellian_fixed hdt vx vy (C0 i p) (F0 i p) (F1 i p)
    (nM1 i p) (uxM1 i p) (uyM1 i p) (TM1 i p) (nM2 i p) (uxM2 i p) (uyM2 i p) (TM2 i p)
    (fun ε ↦ C1 ε i p) (fun ε ↦ C2 ε i p) (hStage1 i p) (hStage2 i p)).1 mv ny

/-- **General `ε`-dependent coupled scheme asymptotic limit**: for any `ε`-indexed family of
coupled NDG–IMEX–QCM states on `UniformMesh nx` with spatially varying Knudsen profile
`epsNode ε i p > 0` tending to `0` as `ε → 0⁺`, if the explicit transport-plus-state auxiliaries
`imexAuxStage0`, `imexAuxStage1`, and stage-1 QCM Maxwellian `M1(ε)` remain entrywise bounded
near `0⁺` and the stage-2 QCM Maxwellian `M2(ε, i, p)` converges to `M2_lim i p`, then
`C2(ε, i, p) → M2_lim i p` and the reconstructed nodal DG polynomial value
`(m.dgCellPoly k i (fun q ↦ C2 ε i q mv ny)).eval (m.cellNodes k i p)` converges to
`M2_lim i p mv ny` for every cell `i` and quadrature node `p`. -/
theorem tendsto_imexScheme_qcmMaxwellian_nhdsWithin {nx nv : ℕ} (m : UniformMesh nx) (k : ℕ)
    {dt : ℝ} (hdt : 0 < dt) (vx vy : Fin nv → ℝ)
    (epsNode : ℝ → Fin nx → Fin (k + 1) → ℝ)
    (C0 C1 C2 : ℝ → Fin nx → Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ)
    (nM1 uxM1 uyM1 TM1 nM2 uxM2 uyM2 TM2 : ℝ → Fin nx → Fin (k + 1) → ℝ)
    (M2_lim : Fin nx → Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ)
    (hEpsPos : ∀ i : Fin nx, ∀ p : Fin (k + 1), ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < epsNode ε i p)
    (hEpsZero : ∀ i : Fin nx, ∀ p : Fin (k + 1),
      Tendsto (fun ε ↦ epsNode ε i p) (𝓝[>] 0) (𝓝 0))
    (hStage1 : ∀ i : Fin nx, ∀ p : Fin (k + 1), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsIMEXKineticStage1 dt (epsNode ε i p) (C0 ε i p)
        (m.kineticTransportRHS k vx (C0 ε) i p)
        (qcmDiscreteMaxwellian vx vy (nM1 ε i p) (uxM1 ε i p) (uyM1 ε i p) (TM1 ε i p))
        (C1 ε i p))
    (hStage2 : ∀ i : Fin nx, ∀ p : Fin (k + 1), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsIMEXKineticStage2 dt (epsNode ε i p) (C0 ε i p)
        (m.kineticTransportRHS k vx (C0 ε) i p) (m.kineticTransportRHS k vx (C1 ε) i p)
        (qcmDiscreteMaxwellian vx vy (nM1 ε i p) (uxM1 ε i p) (uyM1 ε i p) (TM1 ε i p))
        (C1 ε i p)
        (qcmDiscreteMaxwellian vx vy (nM2 ε i p) (uxM2 ε i p) (uyM2 ε i p) (TM2 ε i p))
        (C2 ε i p))
    (hBddA0 : ∀ i : Fin nx, ∀ p : Fin (k + 1), ∀ mv ny : Fin nv, ∃ B : ℝ,
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        |imexAuxStage0 dt (C0 ε i p) (m.kineticTransportRHS k vx (C0 ε) i p) mv ny| ≤ B)
    (hBddA1 : ∀ i : Fin nx, ∀ p : Fin (k + 1), ∀ mv ny : Fin nv, ∃ B : ℝ,
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        |imexAuxStage1 dt (C0 ε i p) (m.kineticTransportRHS k vx (C0 ε) i p)
          (m.kineticTransportRHS k vx (C1 ε) i p) mv ny| ≤ B)
    (hBddM1 : ∀ i : Fin nx, ∀ p : Fin (k + 1), ∀ mv ny : Fin nv, ∃ B : ℝ,
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        |qcmDiscreteMaxwellian vx vy (nM1 ε i p) (uxM1 ε i p) (uyM1 ε i p) (TM1 ε i p) mv ny| ≤ B)
    (hM2Lim : ∀ i : Fin nx, ∀ p : Fin (k + 1),
      Tendsto
        (fun ε ↦ qcmDiscreteMaxwellian vx vy (nM2 ε i p) (uxM2 ε i p) (uyM2 ε i p) (TM2 ε i p))
        (𝓝[>] 0) (𝓝 (M2_lim i p))) :
    (∀ i : Fin nx, ∀ p : Fin (k + 1),
      Tendsto (fun ε ↦ C2 ε i p) (𝓝[>] 0) (𝓝 (M2_lim i p))) ∧
      (∀ i : Fin nx, ∀ p : Fin (k + 1), ∀ mv ny : Fin nv,
        Tendsto
          (fun ε ↦ (m.dgCellPoly k i (fun q ↦ C2 ε i q mv ny)).eval (m.cellNodes k i p))
          (𝓝[>] 0) (𝓝 (M2_lim i p mv ny))) := by
  have ha : imexGamma * dt ≠ 0 := (mul_pos imexGamma_pos hdt).ne'
  have hEntry (i : Fin nx) (p : Fin (k + 1)) (mv ny : Fin nv) :
      Tendsto (fun ε ↦ C2 ε i p mv ny) (𝓝[>] 0) (𝓝 (M2_lim i p mv ny)) := by
    let M1fn ε := qcmDiscreteMaxwellian vx vy (nM1 ε i p) (uxM1 ε i p) (uyM1 ε i p) (TM1 ε i p)
    let M2fn ε := qcmDiscreteMaxwellian vx vy (nM2 ε i p) (uxM2 ε i p) (uyM2 ε i p) (TM2 ε i p)
    let A0fn ε := imexAuxStage0 dt (C0 ε i p) (m.kineticTransportRHS k vx (C0 ε) i p)
    let A1fn ε := imexAuxStage1 dt (C0 ε i p) (m.kineticTransportRHS k vx (C0 ε) i p)
      (m.kineticTransportRHS k vx (C1 ε) i p)
    have hEq : (fun ε ↦ C2 ε i p mv ny) =ᶠ[𝓝[>] (0 : ℝ)]
        fun ε ↦ (epsNode ε i p / (epsNode ε i p + imexGamma * dt)) * A1fn ε mv ny +
          (epsNode ε i p * (1 - imexGamma) * dt / (epsNode ε i p + imexGamma * dt) ^ 2) *
            (M1fn ε mv ny - A0fn ε mv ny) +
          (imexGamma * dt / (epsNode ε i p + imexGamma * dt)) * M2fn ε mv ny := by
      filter_upwards [hEpsPos i p, hStage1 i p, hStage2 i p] with ε hε hS1 hS2
      rw [isIMEXKineticStage1_iff hdt hε] at hS1
      rw [isIMEXKineticStage2_iff hdt hε, hS1, imexResolvedStage2_eq_substituted hdt hε] at hS2
      rw [hS2, imexSubstitutedStage2_apply, Matrix.add_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.sub_apply,
        smul_eq_mul, smul_eq_mul, smul_eq_mul]
    rw [tendsto_congr' hEq]
    have hBddDiff : ∃ B : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), |M1fn ε mv ny - A0fn ε mv ny| ≤ B := by
      obtain ⟨B1, hB1⟩ := hBddM1 i p mv ny; obtain ⟨B0, hB0⟩ := hBddA0 i p mv ny
      exact ⟨B1 + B0, by
        filter_upwards [hB1, hB0] with ε h1 h0
        exact (abs_sub _ _).trans (by linarith)⟩
    have ht1 : Tendsto
        (fun ε ↦ (epsNode ε i p / (epsNode ε i p + imexGamma * dt)) * A1fn ε mv ny)
        (𝓝[>] 0) (𝓝 0) :=
      tendsto_zero_mul_eventually_bounded
        (tendsto_self_div_self_add ha (hEpsZero i p)) (hBddA1 i p mv ny)
    have ht2_coef : Tendsto
        (fun ε ↦ epsNode ε i p * (1 - imexGamma) * dt / (epsNode ε i p + imexGamma * dt) ^ 2)
        (𝓝[>] 0) (𝓝 0) := by
      simpa [mul_assoc] using tendsto_self_mul_const_div_sq ((1 - imexGamma) * dt) ha (hEpsZero i p)
    have ht3 : Tendsto
        (fun ε ↦ (imexGamma * dt / (epsNode ε i p + imexGamma * dt)) * M2fn ε mv ny)
        (𝓝[>] 0) (𝓝 (M2_lim i p mv ny)) := by
      simpa only [one_mul] using (tendsto_const_div_self_add ha (hEpsZero i p)).mul
        (tendsto_entrywise_of_matrix (hM2Lim i p) mv ny)
    simpa only [zero_add] using
      (ht1.add (tendsto_zero_mul_eventually_bounded ht2_coef hBddDiff)).add ht3
  refine ⟨fun i p ↦ tendsto_matrix_of_entrywise (hEntry i p), fun i p mv ny ↦ ?_⟩
  simp_rw [m.dgCellPoly_eval_node]; exact hEntry i p mv ny

private lemma eventually_abs_le_of_tendsto {l : Filter ℝ} {f : ℝ → ℝ} {a : ℝ}
    (hf : Tendsto f l (𝓝 a)) :
    ∃ B : ℝ, ∀ᶠ ε in l, |f ε| ≤ B := by
  refine ⟨|a| + 1, ?_⟩
  rw [Metric.tendsto_nhds] at hf
  filter_upwards [hf 1 zero_lt_one] with ε hε
  rw [Real.dist_eq] at hε
  linarith [abs_sub_abs_le_abs_sub (f ε) a]

private lemma tendsto_upwindCombine {n : ℕ} {l : Filter ℝ} {c : ℝ}
    {f1 f2 f3 : ℝ → Fin n → ℝ} {l1 l2 l3 : Fin n → ℝ} {w1 w2 w3 : Fin n → ℝ}
    (h1 : ∀ q, Tendsto (fun ε ↦ f1 ε q) l (𝓝 (l1 q)))
    (h2 : ∀ q, Tendsto (fun ε ↦ f2 ε q) l (𝓝 (l2 q)))
    (h3 : ∀ q, Tendsto (fun ε ↦ f3 ε q) l (𝓝 (l3 q))) :
    Tendsto (fun ε ↦ c * ∑ q : Fin n,
        (f1 ε q * w1 q - f2 ε q * w2 q - f3 ε q * w3 q)) l
      (𝓝 (c * ∑ q : Fin n, (l1 q * w1 q - l2 q * w2 q - l3 q * w3 q))) :=
  tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun q _ ↦
    (((h1 q).mul_const _).sub ((h2 q).mul_const _)).sub ((h3 q).mul_const _))

private lemma tendsto_kineticTransportRHS_of_tendsto {nx nv : ℕ} (m : UniformMesh nx) (k : ℕ)
    (vx : Fin nv → ℝ) {l : Filter ℝ}
    {C : ℝ → Fin nx → Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ}
    {C_lim : Fin nx → Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ}
    (hC : ∀ j : Fin nx, ∀ q : Fin (k + 1), ∀ mv ny : Fin nv,
      Tendsto (fun ε ↦ C ε j q mv ny) l (𝓝 (C_lim j q mv ny)))
    (i : Fin nx) (p : Fin (k + 1)) (mv ny : Fin nv) :
    Tendsto (fun ε ↦ m.kineticTransportRHS k vx (C ε) i p mv ny) l
      (𝓝 (m.kineticTransportRHS k vx C_lim i p mv ny)) := by
  simp only [UniformMesh.kineticTransportRHS_apply, Matrix.add_apply,
    UniformMesh.nodalUpwindPosFlux_apply, UniformMesh.nodalUpwindNegFlux_apply,
    UniformMesh.upwindPosFluxScalar_apply, UniformMesh.upwindNegFluxScalar_apply, mul_assoc]
  exact (tendsto_const_nhds.mul (tendsto_upwindCombine (fun q ↦ hC i q mv ny)
    (fun q ↦ hC (m.prevCell i) q mv ny) (fun q ↦ hC i q mv ny))).add
    (tendsto_const_nhds.mul (tendsto_upwindCombine (fun q ↦ hC (m.nextCell i) q mv ny)
      (fun q ↦ hC i q mv ny) (fun q ↦ hC i q mv ny)))

private lemma tendsto_discreteMoments_of_tendsto {nv : ℕ} (hv : ℝ) (vx vy : Fin nv → ℝ)
    {l : Filter ℝ} {A : ℝ → Matrix (Fin nv) (Fin nv) ℝ} {L : Matrix (Fin nv) (Fin nv) ℝ}
    (hA : ∀ m n : Fin nv, Tendsto (fun ε ↦ A ε m n) l (𝓝 (L m n))) (comp : Fin 4) :
    Tendsto (fun ε ↦ discreteMoments hv vx vy (A ε) comp) l
      (𝓝 (discreteMoments hv vx vy L comp)) := by
  have hsum (w : Fin nv → Fin nv → ℝ) :
      Tendsto (fun ε ↦ ∑ m : Fin nv, ∑ n : Fin nv, w m n * A ε m n) l
        (𝓝 (∑ m : Fin nv, ∑ n : Fin nv, w m n * L m n)) :=
    tendsto_finsetSum Finset.univ fun m _ ↦
      tendsto_finsetSum Finset.univ fun n _ ↦ (hA m n).const_mul (w m n)
  have hcomp : comp = 0 ∨ comp = 1 ∨ comp = 2 ∨ comp = 3 := by fin_cases comp <;> simp
  rcases hcomp with rfl | rfl | rfl | rfl
  · simp only [discreteMoments_apply_zero, gridDoubleIntegral_def]
    exact (tendsto_finsetSum Finset.univ fun m _ ↦
      tendsto_finsetSum Finset.univ fun n _ ↦ hA m n).const_mul _
  · simp only [discreteMoments_apply_one, gridDoubleIntegral_def, Matrix.of_apply]
    exact (hsum fun m _ ↦ vx m).const_mul _
  · simp only [discreteMoments_apply_two, gridDoubleIntegral_def, Matrix.of_apply]
    exact (hsum fun _ n ↦ vy n).const_mul _
  · simp only [discreteMoments_apply_three, gridDoubleIntegral_def, Matrix.of_apply]
    exact (((hsum fun m _ ↦ vx m ^ 2).const_mul _).add
      ((hsum fun _ n ↦ vy n ^ 2).const_mul _)).div_const 2

private lemma tendsto_momentTransportRHS_of_tendsto {nx nv : ℕ} (m : UniformMesh nx) (k : ℕ)
    (hv : ℝ) (vx vy : Fin nv → ℝ) {l : Filter ℝ}
    {C : ℝ → Fin nx → Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ}
    {C_lim : Fin nx → Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ}
    (hC : ∀ j : Fin nx, ∀ q : Fin (k + 1), ∀ mv ny : Fin nv,
      Tendsto (fun ε ↦ C ε j q mv ny) l (𝓝 (C_lim j q mv ny)))
    (i : Fin nx) (p : Fin (k + 1)) (comp : Fin 4) :
    Tendsto (fun ε ↦ m.momentTransportRHS k hv vx vy (C ε) i p comp) l
      (𝓝 (m.momentTransportRHS k hv vx vy C_lim i p comp)) := by
  have hpos (j : Fin nx) (q : Fin (k + 1)) :
      Tendsto (fun ε ↦ momentPosFluxMatrix hv vx vy (C ε j q) comp) l
        (𝓝 (momentPosFluxMatrix hv vx vy (C_lim j q) comp)) := by
    simp only [momentPosFluxMatrix_apply]
    exact tendsto_discreteMoments_of_tendsto hv vx vy (fun mv ny ↦ (hC j q mv ny).const_mul _) comp
  have hneg (j : Fin nx) (q : Fin (k + 1)) :
      Tendsto (fun ε ↦ momentNegFluxMatrix hv vx vy (C ε j q) comp) l
        (𝓝 (momentNegFluxMatrix hv vx vy (C_lim j q) comp)) := by
    simp only [momentNegFluxMatrix_apply]
    exact tendsto_discreteMoments_of_tendsto hv vx vy (fun mv ny ↦ (hC j q mv ny).const_mul _) comp
  simp only [UniformMesh.momentTransportRHS_apply, Pi.add_apply,
    UniformMesh.momentUpwindPosFlux_apply, UniformMesh.momentUpwindNegFlux_apply, mul_assoc]
  exact (tendsto_upwindCombine (hpos i) (hpos (m.prevCell i)) (hpos i)).add
    (tendsto_upwindCombine (hneg (m.nextCell i)) (hneg i) (hneg i))

private lemma tendsto_imexScheme_qcmMaxwellian_of_tendsto_states {nx nv : ℕ} (m : UniformMesh nx)
    (k : ℕ) {dt : ℝ} (hdt : 0 < dt) (vx vy : Fin nv → ℝ)
    (epsNode : ℝ → Fin nx → Fin (k + 1) → ℝ)
    (C0 C1 C2 : ℝ → Fin nx → Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ)
    (C0_lim : Fin nx → Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ)
    (nM1 uxM1 uyM1 TM1 nM2 uxM2 uyM2 TM2 : ℝ → Fin nx → Fin (k + 1) → ℝ)
    (M1_lim M2_lim : Fin nx → Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ)
    (hEpsPos : ∀ i p, ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < epsNode ε i p)
    (hEpsZero : ∀ i p, Tendsto (fun ε ↦ epsNode ε i p) (𝓝[>] 0) (𝓝 0))
    (hC0Lim : ∀ i p, Tendsto (fun ε ↦ C0 ε i p) (𝓝[>] 0) (𝓝 (C0_lim i p)))
    (hM1Entry : ∀ i p mv ny, Tendsto (fun ε ↦
      qcmDiscreteMaxwellian vx vy (nM1 ε i p) (uxM1 ε i p) (uyM1 ε i p) (TM1 ε i p) mv ny)
      (𝓝[>] 0) (𝓝 (M1_lim i p mv ny)))
    (hM2Lim : ∀ i p, Tendsto (fun ε ↦
      qcmDiscreteMaxwellian vx vy (nM2 ε i p) (uxM2 ε i p) (uyM2 ε i p) (TM2 ε i p))
      (𝓝[>] 0) (𝓝 (M2_lim i p)))
    (hStage1 : ∀ i p, ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsIMEXKineticStage1 dt (epsNode ε i p) (C0 ε i p)
      (m.kineticTransportRHS k vx (C0 ε) i p)
      (qcmDiscreteMaxwellian vx vy (nM1 ε i p) (uxM1 ε i p) (uyM1 ε i p) (TM1 ε i p)) (C1 ε i p))
    (hStage2 : ∀ i p, ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsIMEXKineticStage2 dt (epsNode ε i p) (C0 ε i p)
      (m.kineticTransportRHS k vx (C0 ε) i p) (m.kineticTransportRHS k vx (C1 ε) i p)
      (qcmDiscreteMaxwellian vx vy (nM1 ε i p) (uxM1 ε i p) (uyM1 ε i p) (TM1 ε i p)) (C1 ε i p)
      (qcmDiscreteMaxwellian vx vy (nM2 ε i p) (uxM2 ε i p) (uyM2 ε i p) (TM2 ε i p)) (C2 ε i p)) :
    (∀ i p, Tendsto (fun ε ↦ C2 ε i p) (𝓝[>] 0) (𝓝 (M2_lim i p))) ∧
      (∀ i p mv ny, Tendsto
        (fun ε ↦ (m.dgCellPoly k i (fun q ↦ C2 ε i q mv ny)).eval (m.cellNodes k i p))
        (𝓝[>] 0) (𝓝 (M2_lim i p mv ny))) := by
  have ha : imexGamma * dt ≠ 0 := (mul_pos imexGamma_pos hdt).ne'
  have hC0Entry (i p mv ny) := tendsto_entrywise_of_matrix (hC0Lim i p) mv ny
  have hA0Lim (i p mv ny) : Tendsto (fun ε ↦
      imexAuxStage0 dt (C0 ε i p) (m.kineticTransportRHS k vx (C0 ε) i p) mv ny) (𝓝[>] 0)
      (𝓝 (imexAuxStage0 dt (C0_lim i p) (m.kineticTransportRHS k vx C0_lim i p) mv ny)) := by
    simp only [imexAuxStage0_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (hC0Entry i p mv ny).add
      ((tendsto_kineticTransportRHS_of_tendsto m k vx hC0Entry i p mv ny).const_mul _)
  have hC1Lim (i p mv ny) : Tendsto (fun ε ↦ C1 ε i p mv ny) (𝓝[>] 0) (𝓝 (M1_lim i p mv ny)) := by
    have hEq : (fun ε ↦ C1 ε i p mv ny) =ᶠ[𝓝[>] (0 : ℝ)] fun ε ↦
        (epsNode ε i p / (epsNode ε i p + imexGamma * dt)) *
            imexAuxStage0 dt (C0 ε i p) (m.kineticTransportRHS k vx (C0 ε) i p) mv ny +
          (imexGamma * dt / (epsNode ε i p + imexGamma * dt)) * qcmDiscreteMaxwellian vx vy
            (nM1 ε i p) (uxM1 ε i p) (uyM1 ε i p) (TM1 ε i p) mv ny := by
      filter_upwards [hEpsPos i p, hStage1 i p] with ε hε hS1
      rw [(isIMEXKineticStage1_iff hdt hε _ _ _ _).mp hS1, imexResolvedStage1_apply,
        Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    rw [tendsto_congr' hEq]
    simpa using ((tendsto_self_div_self_add ha (hEpsZero i p)).mul (hA0Lim i p mv ny)).add
      ((tendsto_const_div_self_add ha (hEpsZero i p)).mul (hM1Entry i p mv ny))
  have hA1Lim (i p mv ny) : Tendsto (fun ε ↦ imexAuxStage1 dt (C0 ε i p)
      (m.kineticTransportRHS k vx (C0 ε) i p) (m.kineticTransportRHS k vx (C1 ε) i p) mv ny)
      (𝓝[>] 0) (𝓝 (imexAuxStage1 dt (C0_lim i p) (m.kineticTransportRHS k vx C0_lim i p)
        (m.kineticTransportRHS k vx M1_lim i p) mv ny)) := by
    simp only [imexAuxStage1_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact ((hC0Entry i p mv ny).add
      ((tendsto_kineticTransportRHS_of_tendsto m k vx hC0Entry i p mv ny).const_mul _)).add
      ((tendsto_kineticTransportRHS_of_tendsto m k vx hC1Lim i p mv ny).const_mul _)
  exact tendsto_imexScheme_qcmMaxwellian_nhdsWithin m k hdt vx vy epsNode C0 C1 C2
    nM1 uxM1 uyM1 TM1 nM2 uxM2 uyM2 TM2 M2_lim hEpsPos hEpsZero hStage1 hStage2
    (fun i p mv ny ↦ eventually_abs_le_of_tendsto (hA0Lim i p mv ny))
    (fun i p mv ny ↦ eventually_abs_le_of_tendsto (hA1Lim i p mv ny))
    (fun i p mv ny ↦ eventually_abs_le_of_tendsto (hM1Entry i p mv ny)) hM2Lim

private lemma tendsto_qcmDiscreteMaxwellian_of_params {nv : ℕ} (vx vy : Fin nv → ℝ)
    {l : Filter ℝ} {nM uxM uyM TM : ℝ → ℝ} {nM_lim uxM_lim uyM_lim TM_lim : ℝ}
    (hTM : TM_lim ≠ 0)
    (hParam : Tendsto (fun ε ↦ (nM ε, uxM ε, uyM ε, TM ε)) l
      (𝓝 (nM_lim, uxM_lim, uyM_lim, TM_lim))) :
    Tendsto (fun ε ↦ qcmDiscreteMaxwellian vx vy (nM ε) (uxM ε) (uyM ε) (TM ε)) l
      (𝓝 (qcmDiscreteMaxwellian vx vy nM_lim uxM_lim uyM_lim TM_lim)) :=
  tendsto_matrix_of_entrywise fun mv ny ↦
    (continuousAt_qcmDiscreteMaxwellian vx vy nM_lim uxM_lim uyM_lim TM_lim
      hTM mv ny).tendsto.comp hParam

/-- **Coupled asymptotic limit from converging QCM parameters**: when initial states `C0(ε)`
converge and the stage-1 and stage-2 QCM parameter tuples `(nM1, uxM1, uyM1, TM1)` and
`(nM2, uxM2, uyM2, TM2)` converge as `ε → 0⁺` with non-zero limiting temperatures, stage-1
convergence `C1(ε) → M1_lim` automatically ensures boundedness of `F1(C1(ε))` and yields
`C2(ε, i, p) → M2_lim i p` and nodal polynomial convergence for all `i` and `p`. -/
theorem tendsto_imexScheme_qcmMaxwellian_of_tendsto_inputs {nx nv : ℕ} (m : UniformMesh nx)
    (k : ℕ) {dt : ℝ} (hdt : 0 < dt) (vx vy : Fin nv → ℝ)
    (epsNode : ℝ → Fin nx → Fin (k + 1) → ℝ)
    (C0 C1 C2 : ℝ → Fin nx → Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ)
    (C0_lim : Fin nx → Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ)
    (nM1 uxM1 uyM1 TM1 nM2 uxM2 uyM2 TM2 : ℝ → Fin nx → Fin (k + 1) → ℝ)
    (nM1_lim uxM1_lim uyM1_lim TM1_lim nM2_lim uxM2_lim uyM2_lim TM2_lim :
      Fin nx → Fin (k + 1) → ℝ)
    (hTM1 : ∀ i : Fin nx, ∀ p : Fin (k + 1), TM1_lim i p ≠ 0)
    (hTM2 : ∀ i : Fin nx, ∀ p : Fin (k + 1), TM2_lim i p ≠ 0)
    (hEpsPos : ∀ i : Fin nx, ∀ p : Fin (k + 1), ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < epsNode ε i p)
    (hEpsZero : ∀ i : Fin nx, ∀ p : Fin (k + 1),
      Tendsto (fun ε ↦ epsNode ε i p) (𝓝[>] 0) (𝓝 0))
    (hC0Lim : ∀ i : Fin nx, ∀ p : Fin (k + 1),
      Tendsto (fun ε ↦ C0 ε i p) (𝓝[>] 0) (𝓝 (C0_lim i p)))
    (hParam1 : ∀ i : Fin nx, ∀ p : Fin (k + 1),
      Tendsto (fun ε ↦ (nM1 ε i p, uxM1 ε i p, uyM1 ε i p, TM1 ε i p)) (𝓝[>] 0)
        (𝓝 (nM1_lim i p, uxM1_lim i p, uyM1_lim i p, TM1_lim i p)))
    (hParam2 : ∀ i : Fin nx, ∀ p : Fin (k + 1),
      Tendsto (fun ε ↦ (nM2 ε i p, uxM2 ε i p, uyM2 ε i p, TM2 ε i p)) (𝓝[>] 0)
        (𝓝 (nM2_lim i p, uxM2_lim i p, uyM2_lim i p, TM2_lim i p)))
    (hStage1 : ∀ i : Fin nx, ∀ p : Fin (k + 1), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsIMEXKineticStage1 dt (epsNode ε i p) (C0 ε i p)
        (m.kineticTransportRHS k vx (C0 ε) i p)
        (qcmDiscreteMaxwellian vx vy (nM1 ε i p) (uxM1 ε i p) (uyM1 ε i p) (TM1 ε i p))
        (C1 ε i p))
    (hStage2 : ∀ i : Fin nx, ∀ p : Fin (k + 1), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsIMEXKineticStage2 dt (epsNode ε i p) (C0 ε i p)
        (m.kineticTransportRHS k vx (C0 ε) i p) (m.kineticTransportRHS k vx (C1 ε) i p)
        (qcmDiscreteMaxwellian vx vy (nM1 ε i p) (uxM1 ε i p) (uyM1 ε i p) (TM1 ε i p))
        (C1 ε i p)
        (qcmDiscreteMaxwellian vx vy (nM2 ε i p) (uxM2 ε i p) (uyM2 ε i p) (TM2 ε i p))
        (C2 ε i p)) :
    let M2_lim := fun i p ↦
      qcmDiscreteMaxwellian vx vy (nM2_lim i p) (uxM2_lim i p) (uyM2_lim i p) (TM2_lim i p)
    (∀ i : Fin nx, ∀ p : Fin (k + 1),
      Tendsto (fun ε ↦ C2 ε i p) (𝓝[>] 0) (𝓝 (M2_lim i p))) ∧
      (∀ i : Fin nx, ∀ p : Fin (k + 1), ∀ mv ny : Fin nv,
        Tendsto
          (fun ε ↦ (m.dgCellPoly k i (fun q ↦ C2 ε i q mv ny)).eval (m.cellNodes k i p))
          (𝓝[>] 0) (𝓝 (M2_lim i p mv ny))) := by
  intro M2_lim
  let M1_lim i p :=
    qcmDiscreteMaxwellian vx vy (nM1_lim i p) (uxM1_lim i p) (uyM1_lim i p) (TM1_lim i p)
  exact tendsto_imexScheme_qcmMaxwellian_of_tendsto_states m k hdt vx vy epsNode C0 C1 C2
    C0_lim nM1 uxM1 uyM1 TM1 nM2 uxM2 uyM2 TM2 M1_lim M2_lim hEpsPos hEpsZero hC0Lim
    (fun i p mv ny ↦ tendsto_entrywise_of_matrix
      (tendsto_qcmDiscreteMaxwellian_of_params vx vy (hTM1 i p) (hParam1 i p)) mv ny)
    (fun i p ↦ tendsto_qcmDiscreteMaxwellian_of_params vx vy (hTM2 i p) (hParam2 i p))
    hStage1 hStage2

/-- **Single-step asymptotic limit with fixed initial distribution and stage-1 QCM state**:
for a fixed step-0 state `C0`, fixed stage-1 QCM parameters `(nM1, uxM1, uyM1, TM1)`, and
converging stage-2 QCM parameters with non-zero limiting temperatures `TM2_lim i p ≠ 0`, both
`C2(ε, i, p)` and its reconstructed nodal DG polynomial converge to `M2_lim i p` as `ε → 0⁺`. -/
theorem tendsto_imexSingleStep_qcmMaxwellian {nx nv : ℕ} (m : UniformMesh nx) (k : ℕ)
    {dt : ℝ} (hdt : 0 < dt) (vx vy : Fin nv → ℝ)
    (epsNode : ℝ → Fin nx → Fin (k + 1) → ℝ)
    (C0 : Fin nx → Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ)
    (nM1 uxM1 uyM1 TM1 : Fin nx → Fin (k + 1) → ℝ)
    (C1 C2 : ℝ → Fin nx → Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ)
    (nM2 uxM2 uyM2 TM2 : ℝ → Fin nx → Fin (k + 1) → ℝ)
    (nM2_lim uxM2_lim uyM2_lim TM2_lim : Fin nx → Fin (k + 1) → ℝ)
    (hTM2 : ∀ i : Fin nx, ∀ p : Fin (k + 1), TM2_lim i p ≠ 0)
    (hEpsPos : ∀ i : Fin nx, ∀ p : Fin (k + 1), ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < epsNode ε i p)
    (hEpsZero : ∀ i : Fin nx, ∀ p : Fin (k + 1),
      Tendsto (fun ε ↦ epsNode ε i p) (𝓝[>] 0) (𝓝 0))
    (hParam2 : ∀ i : Fin nx, ∀ p : Fin (k + 1),
      Tendsto (fun ε ↦ (nM2 ε i p, uxM2 ε i p, uyM2 ε i p, TM2 ε i p)) (𝓝[>] 0)
        (𝓝 (nM2_lim i p, uxM2_lim i p, uyM2_lim i p, TM2_lim i p)))
    (hStage1 : ∀ i : Fin nx, ∀ p : Fin (k + 1), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsIMEXKineticStage1 dt (epsNode ε i p) (C0 i p)
        (m.kineticTransportRHS k vx C0 i p)
        (qcmDiscreteMaxwellian vx vy (nM1 i p) (uxM1 i p) (uyM1 i p) (TM1 i p))
        (C1 ε i p))
    (hStage2 : ∀ i : Fin nx, ∀ p : Fin (k + 1), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsIMEXKineticStage2 dt (epsNode ε i p) (C0 i p)
        (m.kineticTransportRHS k vx C0 i p) (m.kineticTransportRHS k vx (C1 ε) i p)
        (qcmDiscreteMaxwellian vx vy (nM1 i p) (uxM1 i p) (uyM1 i p) (TM1 i p))
        (C1 ε i p)
        (qcmDiscreteMaxwellian vx vy (nM2 ε i p) (uxM2 ε i p) (uyM2 ε i p) (TM2 ε i p))
        (C2 ε i p)) :
    let M2_lim := fun i p ↦
      qcmDiscreteMaxwellian vx vy (nM2_lim i p) (uxM2_lim i p) (uyM2_lim i p) (TM2_lim i p)
    (∀ i : Fin nx, ∀ p : Fin (k + 1),
      Tendsto (fun ε ↦ C2 ε i p) (𝓝[>] 0) (𝓝 (M2_lim i p))) ∧
      (∀ i : Fin nx, ∀ p : Fin (k + 1), ∀ mv ny : Fin nv,
        Tendsto
          (fun ε ↦ (m.dgCellPoly k i (fun q ↦ C2 ε i q mv ny)).eval (m.cellNodes k i p))
          (𝓝[>] 0) (𝓝 (M2_lim i p mv ny))) := by
  intro M2_lim
  let M1 i p := qcmDiscreteMaxwellian vx vy (nM1 i p) (uxM1 i p) (uyM1 i p) (TM1 i p)
  exact tendsto_imexScheme_qcmMaxwellian_of_tendsto_states m k hdt vx vy epsNode
    (fun _ ↦ C0) C1 C2 C0 (fun _ ↦ nM1) (fun _ ↦ uxM1) (fun _ ↦ uyM1) (fun _ ↦ TM1)
    nM2 uxM2 uyM2 TM2 M1 M2_lim hEpsPos hEpsZero
    (fun _ _ ↦ tendsto_const_nhds) (fun _ _ _ _ ↦ tendsto_const_nhds)
    (fun i p ↦ tendsto_qcmDiscreteMaxwellian_of_params vx vy (hTM2 i p) (hParam2 i p))
    hStage1 hStage2

/-- **Proposition 1 (`sec_algorithm.tex:325–327`): Coupled `ARS(2,2,2)` IMEX–QCM asymptotic
limit**: for the full scheme Eq. (41a)–(41d) equipped with QCM at both stages and spatially
varying Knudsen profile `epsNode ε i p → 0⁺`, assuming the stage-2 QCM parameters converge with
non-zero limiting temperatures `TM2_lim i p ≠ 0`, we obtain:
1. stage-1 kinetic convergence `C1(ε, i, p) → M1 i p`,
2. stage-2 moment convergence `U2(ε, i, p) → U2_lim i p`,
3. exact limiting QCM consistency `IsQCMCorrected` of `(nM2_lim, uxM2_lim, uyM2_lim, TM2_lim)`
   for `U2_lim i p`,
4. exact discrete moment consistency `discreteMoments(C1) = U1` and `discreteMoments(C2) = U2`
   eventually as `ε → 0⁺`, and
5. stage-2 kinetic matrix and reconstructed nodal DG polynomial convergence to `M2_lim i p`. -/
theorem tendsto_imexQCM_scheme_asymptotic_limit {nx nv : ℕ} (m : UniformMesh nx) (k : ℕ)
    (hv : ℝ) (vx vy : Fin nv → ℝ) {dt : ℝ} (hdt : 0 < dt)
    (epsNode : ℝ → Fin nx → Fin (k + 1) → ℝ)
    (C0 : Fin nx → Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ)
    (nM1 uxM1 uyM1 TM1 : Fin nx → Fin (k + 1) → ℝ)
    (C1 C2 : ℝ → Fin nx → Fin (k + 1) → Matrix (Fin nv) (Fin nv) ℝ)
    (nM2 uxM2 uyM2 TM2 : ℝ → Fin nx → Fin (k + 1) → ℝ)
    (nM2_lim uxM2_lim uyM2_lim TM2_lim : Fin nx → Fin (k + 1) → ℝ)
    (hEpsPos : ∀ i : Fin nx, ∀ p : Fin (k + 1), ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < epsNode ε i p)
    (hEpsZero : ∀ i : Fin nx, ∀ p : Fin (k + 1),
      Tendsto (fun ε ↦ epsNode ε i p) (𝓝[>] 0) (𝓝 0))
    (hQCM1 : ∀ i : Fin nx, ∀ p : Fin (k + 1),
      IsQCMCorrected hv vx vy
        (m.imexMomentStage1 k hv vx vy dt (fun j q ↦ discreteMoments hv vx vy (C0 j q)) C0 i p)
        (nM1 i p) (uxM1 i p) (uyM1 i p) (TM1 i p))
    (hStage1 : ∀ i : Fin nx, ∀ p : Fin (k + 1), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsIMEXKineticStage1 dt (epsNode ε i p) (C0 i p)
        (m.kineticTransportRHS k vx C0 i p)
        (qcmDiscreteMaxwellian vx vy (nM1 i p) (uxM1 i p) (uyM1 i p) (TM1 i p))
        (C1 ε i p))
    (hQCM2 : ∀ i : Fin nx, ∀ p : Fin (k + 1), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsQCMCorrected hv vx vy
        (m.imexMomentStage2 k hv vx vy dt
          (fun j q ↦ discreteMoments hv vx vy (C0 j q)) C0 (C1 ε) i p)
        (nM2 ε i p) (uxM2 ε i p) (uyM2 ε i p) (TM2 ε i p))
    (hTM2 : ∀ i : Fin nx, ∀ p : Fin (k + 1), TM2_lim i p ≠ 0)
    (hParam2 : ∀ i : Fin nx, ∀ p : Fin (k + 1),
      Tendsto (fun ε ↦ (nM2 ε i p, uxM2 ε i p, uyM2 ε i p, TM2 ε i p)) (𝓝[>] 0)
        (𝓝 (nM2_lim i p, uxM2_lim i p, uyM2_lim i p, TM2_lim i p)))
    (hStage2 : ∀ i : Fin nx, ∀ p : Fin (k + 1), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsIMEXKineticStage2 dt (epsNode ε i p) (C0 i p)
        (m.kineticTransportRHS k vx C0 i p) (m.kineticTransportRHS k vx (C1 ε) i p)
        (qcmDiscreteMaxwellian vx vy (nM1 i p) (uxM1 i p) (uyM1 i p) (TM1 i p))
        (C1 ε i p)
        (qcmDiscreteMaxwellian vx vy (nM2 ε i p) (uxM2 ε i p) (uyM2 ε i p) (TM2 ε i p))
        (C2 ε i p)) :
    let U0 := fun j q ↦ discreteMoments hv vx vy (C0 j q)
    let U1 := m.imexMomentStage1 k hv vx vy dt U0 C0
    let M1 := fun i p ↦ qcmDiscreteMaxwellian vx vy (nM1 i p) (uxM1 i p) (uyM1 i p) (TM1 i p)
    let U2 := fun ε ↦ m.imexMomentStage2 k hv vx vy dt U0 C0 (C1 ε)
    let U2_lim := m.imexMomentStage2 k hv vx vy dt U0 C0 M1
    let M2_lim := fun i p ↦
      qcmDiscreteMaxwellian vx vy (nM2_lim i p) (uxM2_lim i p) (uyM2_lim i p) (TM2_lim i p)
    (∀ i : Fin nx, ∀ p : Fin (k + 1),
      Tendsto (fun ε ↦ C1 ε i p) (𝓝[>] 0) (𝓝 (M1 i p))) ∧
      (∀ i : Fin nx, ∀ p : Fin (k + 1),
        Tendsto (fun ε ↦ U2 ε i p) (𝓝[>] 0) (𝓝 (U2_lim i p))) ∧
      (∀ i : Fin nx, ∀ p : Fin (k + 1),
        IsQCMCorrected hv vx vy (U2_lim i p)
          (nM2_lim i p) (uxM2_lim i p) (uyM2_lim i p) (TM2_lim i p)) ∧
      (∀ i : Fin nx, ∀ p : Fin (k + 1), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        discreteMoments hv vx vy (C1 ε i p) = U1 i p ∧
        discreteMoments hv vx vy (C2 ε i p) = U2 ε i p) ∧
      (∀ i : Fin nx, ∀ p : Fin (k + 1),
        Tendsto (fun ε ↦ C2 ε i p) (𝓝[>] 0) (𝓝 (M2_lim i p)) ∧
        ∀ mv ny : Fin nv, Tendsto
          (fun ε ↦ (m.dgCellPoly k i (fun q ↦ C2 ε i q mv ny)).eval (m.cellNodes k i p))
          (𝓝[>] 0) (𝓝 (M2_lim i p mv ny))) := by
  intro U0 U1 M1 U2 U2_lim M2_lim
  have ha : imexGamma * dt ≠ 0 := (mul_pos imexGamma_pos hdt).ne'
  have hC1_entry (i : Fin nx) (p : Fin (k + 1)) (mv ny : Fin nv) :
      Tendsto (fun ε ↦ C1 ε i p mv ny) (𝓝[>] 0) (𝓝 (M1 i p mv ny)) := by
    have hEq : (fun ε ↦ C1 ε i p mv ny) =ᶠ[𝓝[>] (0 : ℝ)] fun ε ↦
        (epsNode ε i p / (epsNode ε i p + imexGamma * dt)) *
            imexAuxStage0 dt (C0 i p) (m.kineticTransportRHS k vx C0 i p) mv ny +
          (imexGamma * dt / (epsNode ε i p + imexGamma * dt)) * M1 i p mv ny := by
      filter_upwards [hEpsPos i p, hStage1 i p] with ε hε hS1
      rw [(isIMEXKineticStage1_iff hdt hε _ _ _ _).mp hS1, imexResolvedStage1_apply,
        Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    rw [tendsto_congr' hEq]
    simpa using
      ((tendsto_self_div_self_add ha (hEpsZero i p)).mul_const
          (imexAuxStage0 dt (C0 i p) (m.kineticTransportRHS k vx C0 i p) mv ny)).add
        ((tendsto_const_div_self_add ha (hEpsZero i p)).mul_const (M1 i p mv ny))
  have hC1_lim (i : Fin nx) (p : Fin (k + 1)) :
      Tendsto (fun ε ↦ C1 ε i p) (𝓝[>] 0) (𝓝 (M1 i p)) :=
    tendsto_matrix_of_entrywise (hC1_entry i p)
  have hU2_lim (i : Fin nx) (p : Fin (k + 1)) :
      Tendsto (fun ε ↦ U2 ε i p) (𝓝[>] 0) (𝓝 (U2_lim i p)) := by
    rw [tendsto_pi_nhds]
    intro comp
    simp only [U2, U2_lim, UniformMesh.imexMomentStage2_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    exact tendsto_const_nhds.add
      (tendsto_const_nhds.mul
        (tendsto_momentTransportRHS_of_tendsto m k hv vx vy hC1_entry i p comp))
  have hM2_lim (i : Fin nx) (p : Fin (k + 1)) :
      Tendsto (fun ε ↦ qcmDiscreteMaxwellian vx vy
          (nM2 ε i p) (uxM2 ε i p) (uyM2 ε i p) (TM2 ε i p))
        (𝓝[>] 0) (𝓝 (M2_lim i p)) :=
    tendsto_qcmDiscreteMaxwellian_of_params vx vy (hTM2 i p) (hParam2 i p)
  have hQCM2_lim (i : Fin nx) (p : Fin (k + 1)) :
      IsQCMCorrected hv vx vy (U2_lim i p)
        (nM2_lim i p) (uxM2_lim i p) (uyM2_lim i p) (TM2_lim i p) := by
    rw [isQCMCorrected_iff]
    ext comp
    have hResLim : Tendsto (fun ε ↦ qcmResidual hv vx vy (U2 ε i p)
          (nM2 ε i p) (uxM2 ε i p) (uyM2 ε i p) (TM2 ε i p) comp)
        (𝓝[>] 0)
        (𝓝 (qcmResidual hv vx vy (U2_lim i p)
          (nM2_lim i p) (uxM2_lim i p) (uyM2_lim i p) (TM2_lim i p) comp)) := by
      simp only [qcmResidual_apply]
      exact ((tendsto_pi_nhds.mp (hU2_lim i p)) comp).sub
        (tendsto_discreteMoments_of_tendsto hv vx vy
          (fun mv ny ↦ tendsto_entrywise_of_matrix (hM2_lim i p) mv ny) comp)
    have hResZero : Tendsto (fun ε ↦ qcmResidual hv vx vy (U2 ε i p)
          (nM2 ε i p) (uxM2 ε i p) (uyM2 ε i p) (TM2 ε i p) comp)
        (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [hQCM2 i p] with ε hQ
        exact (congrFun ((isQCMCorrected_iff _ _ _ _ _ _ _ _).mp hQ) comp).symm)
    exact tendsto_nhds_unique hResLim hResZero
  have hMom (i : Fin nx) (p : Fin (k + 1)) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      discreteMoments hv vx vy (C1 ε i p) = U1 i p ∧
      discreteMoments hv vx vy (C2 ε i p) = U2 ε i p := by
    filter_upwards [hEpsPos i p, hStage1 i p, hStage2 i p, hQCM2 i p] with ε hε hS1 hS2 hQ2
    refine ⟨discreteMoments_imexStage1_eq_of_isQCM m k hv vx vy hdt hε U0 C0 (C1 ε)
        nM1 uxM1 uyM1 TM1 i p rfl (hQCM1 i p) hS1,
      discreteMoments_imexStage2_eq_of_isQCM m k hv vx vy hdt hε U0 C0 (C1 ε) (C2 ε)
        nM1 uxM1 uyM1 TM1 (nM2 ε) (uxM2 ε) (uyM2 ε) (TM2 ε) i p rfl (hQCM1 i p) hQ2 hS1 hS2⟩
  have hStage2_lim := tendsto_imexSingleStep_qcmMaxwellian m k hdt vx vy epsNode C0
    nM1 uxM1 uyM1 TM1 C1 C2 nM2 uxM2 uyM2 TM2 nM2_lim uxM2_lim uyM2_lim TM2_lim
    hTM2 hEpsPos hEpsZero hParam2 hStage1 hStage2
  exact ⟨hC1_lim, hU2_lim, hQCM2_lim, hMom, fun i p ↦ ⟨hStage2_lim.1 i p, hStage2_lim.2 i p⟩⟩

end AsymptoticLimit

/-! ### 2. End-to-End Intended-Domain Non-Vacuity Witness (`NDG2`, `N_x = 4`, `N_v = 2`) -/

section Witness

private abbrev witnessVx : Fin 2 → ℝ := ![-1, 1]

private abbrev witnessVy : Fin 2 → ℝ := ![-1, 1]

private noncomputable def qcmFinTwoParams (U : Fin 4 → ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let ux := (1 / 2 : ℝ) * Real.log ((U 0 + U 1) / (U 0 - U 1))
  let uy := (1 / 2 : ℝ) * Real.log ((U 0 + U 2) / (U 0 - U 2))
  let n := 2 * Real.pi * U 0 /
    ((qcmFactorX witnessVx ux 1 0 + qcmFactorX witnessVx ux 1 1) *
      (qcmFactorY witnessVy uy 1 0 + qcmFactorY witnessVy uy 1 1))
  (n, ux, uy, 1)

private lemma moment_energy_eq_mass_fin_two (C : Matrix (Fin 2) (Fin 2) ℝ) :
    discreteMoments 1 witnessVx witnessVy C 3 = discreteMoments 1 witnessVx witnessVy C 0 := by
  simp only [witnessVx, witnessVy, discreteMoments_apply_three, discreteMoments_apply_zero,
    gridDoubleIntegral_def, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

private lemma momentTransportRHS_energy_eq_mass_fin_two (k : ℕ)
    (C : Fin 4 → Fin (k + 1) → Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 4) (p : Fin (k + 1)) :
    ndg2WitnessMesh.momentTransportRHS k 1 witnessVx witnessVy C i p 3 =
      ndg2WitnessMesh.momentTransportRHS k 1 witnessVx witnessVy C i p 0 := by
  simp only [UniformMesh.momentTransportRHS_apply, Pi.add_apply,
    UniformMesh.momentUpwindPosFlux_apply, UniformMesh.momentUpwindNegFlux_apply,
    momentPosFluxMatrix_apply, momentNegFluxMatrix_apply, moment_energy_eq_mass_fin_two]

private lemma two_point_boltzmann_alg {u0 u1 : ℝ} (h0 : 0 < u0) (h : |u1| < u0) :
    let u := (1 / 2 : ℝ) * Real.log ((u0 + u1) / (u0 - u1))
    let a0 := Real.exp (-(-1 - u) ^ 2 / (2 * (1 : ℝ)))
    let a1 := Real.exp (-(1 - u) ^ 2 / (2 * (1 : ℝ)))
    0 < a0 ∧ 0 < a1 ∧ (a1 - a0) / (a0 + a1) = u1 / u0 := by
  intro u a0 a1
  have ⟨hl, hu⟩ := abs_lt.mp h; have hden : 0 < u0 - u1 := by linarith
  have ha0 : 0 < a0 := Real.exp_pos _; have ha1 : 0 < a1 := Real.exp_pos _
  have hrat : a1 / a0 = (u0 + u1) / (u0 - u1) := by
    dsimp only [a1, a0]
    rw [← Real.exp_sub, show -(1 - u) ^ 2 / (2 * (1 : ℝ)) - -(-1 - u) ^ 2 / (2 * (1 : ℝ)) =
        Real.log ((u0 + u1) / (u0 - u1)) by dsimp only [u]; ring,
      Real.exp_log (div_pos (by linarith) hden)]
  refine ⟨ha0, ha1, (div_eq_div_iff (add_pos ha0 ha1).ne' h0.ne').mpr ?_⟩
  rw [(div_eq_iff ha0.ne').mp hrat]; field_simp [hden.ne']; ring

private lemma qcmFinTwo_moments_helper {n u0 u1 a0 a1 b0 b1 : ℝ}
    (hnorm : n * ((a0 + a1) * (b0 + b1)) = u0)
    (h0 : 0 < u0) (ha : 0 < a0 + a1) (halg : (a1 - a0) / (a0 + a1) = u1 / u0) :
    n * (a1 - a0) * (b0 + b1) = u1 := by
  calc n * (a1 - a0) * (b0 + b1)
      = (n * ((a0 + a1) * (b0 + b1))) * ((a1 - a0) / (a0 + a1)) := by field_simp [ha.ne']
    _ = u1 := by rw [hnorm, halg, mul_div_cancel₀ _ h0.ne']

private lemma isQCMCorrected_qcmFinTwoParams {U : Fin 4 → ℝ} (hE : U 3 = U 0)
    (h1 : |U 1| < U 0) (h2 : |U 2| < U 0) :
    IsQCMCorrected 1 witnessVx witnessVy U (qcmFinTwoParams U).1 (qcmFinTwoParams U).2.1
      (qcmFinTwoParams U).2.2.1 (qcmFinTwoParams U).2.2.2 := by
  have h0_pos : 0 < U 0 := lt_of_le_of_lt (abs_nonneg _) h1
  let ux := (1 / 2 : ℝ) * Real.log ((U 0 + U 1) / (U 0 - U 1))
  let uy := (1 / 2 : ℝ) * Real.log ((U 0 + U 2) / (U 0 - U 2))
  let a0 := Real.exp (-(-1 - ux) ^ 2 / (2 * (1 : ℝ)))
  let a1 := Real.exp (-(1 - ux) ^ 2 / (2 * (1 : ℝ)))
  let b0 := Real.exp (-(-1 - uy) ^ 2 / (2 * (1 : ℝ)))
  let b1 := Real.exp (-(1 - uy) ^ 2 / (2 * (1 : ℝ)))
  have hx := two_point_boltzmann_alg h0_pos h1; have hy := two_point_boltzmann_alg h0_pos h2
  have ha_pos : 0 < a0 + a1 := add_pos hx.1 hx.2.1
  have hb_pos : 0 < b0 + b1 := add_pos hy.1 hy.2.1
  let q := qcmFinTwoParams U
  let M := qcmDiscreteMaxwellian witnessVx witnessVy q.1 q.2.1 q.2.2.1 q.2.2.2
  have hq1 : q.2.1 = ux := rfl; have hq2 : q.2.2.1 = uy := rfl; have hq3 : q.2.2.2 = 1 := rfl
  have hnorm : qcmNormalization q.1 1 * ((a0 + a1) * (b0 + b1)) = U 0 := by
    dsimp only [q, qcmFinTwoParams]; rw [qcmNormalization_apply]
    simp only [qcmFactorX_apply, qcmFactorY_apply, witnessVx, witnessVy, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    change (2 * Real.pi * U 0 / ((a0 + a1) * (b0 + b1))) / (2 * Real.pi * 1) *
      ((a0 + a1) * (b0 + b1)) = U 0
    field_simp [Real.pi_ne_zero, ha_pos.ne', hb_pos.ne']
  have hM0 : discreteMoments 1 witnessVx witnessVy M 0 = U 0 := by
    simp only [M, discreteMoments_apply_zero, gridDoubleIntegral_def, Fin.sum_univ_two,
      qcmDiscreteMaxwellian_apply, qcmFactorX_apply, qcmFactorY_apply, witnessVx, witnessVy,
      hq1, hq2, hq3, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact (by dsimp only [a0, a1, b0, b1]; ring :
      _ = qcmNormalization q.1 1 * ((a0 + a1) * (b0 + b1))).trans hnorm
  have hM1 : discreteMoments 1 witnessVx witnessVy M 1 = U 1 := by
    simp only [M, discreteMoments_apply_one, gridDoubleIntegral_def, Fin.sum_univ_two,
      Matrix.of_apply, qcmDiscreteMaxwellian_apply, qcmFactorX_apply, qcmFactorY_apply,
      witnessVx, witnessVy, hq1, hq2, hq3, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact (by dsimp only [a0, a1, b0, b1]; ring :
      _ = qcmNormalization q.1 1 * (a1 - a0) * (b0 + b1)).trans
      (qcmFinTwo_moments_helper hnorm h0_pos ha_pos hx.2.2)
  have hM2 : discreteMoments 1 witnessVx witnessVy M 2 = U 2 := by
    simp only [M, discreteMoments_apply_two, gridDoubleIntegral_def, Fin.sum_univ_two,
      Matrix.of_apply, qcmDiscreteMaxwellian_apply, qcmFactorX_apply, qcmFactorY_apply,
      witnessVx, witnessVy, hq1, hq2, hq3, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact (by dsimp only [a0, a1, b0, b1]; ring :
      _ = qcmNormalization q.1 1 * (b1 - b0) * (a0 + a1)).trans
      (qcmFinTwo_moments_helper (by rw [mul_comm (b0 + b1) (a0 + a1)]; exact hnorm)
        h0_pos hb_pos hy.2.2)
  have hM3 : discreteMoments 1 witnessVx witnessVy M 3 = U 3 := by
    rw [hE, ← hM0, moment_energy_eq_mass_fin_two]
  rw [isQCMCorrected_iff, qcmResidual_def, sub_eq_zero]
  ext j; fin_cases j <;> [exact hM0.symm; exact hM1.symm; exact hM2.symm; exact hM3.symm]

private lemma continuousAt_qcmFinTwoParams {U : Fin 4 → ℝ}
    (h1 : |U 1| < U 0) (h2 : |U 2| < U 0) : ContinuousAt qcmFinTwoParams U := by
  have ⟨h1_l, h1_u⟩ := abs_lt.mp h1; have ⟨h2_l, h2_u⟩ := abs_lt.mp h2
  have hc (k : Fin 4) : ContinuousAt (fun V : Fin 4 → ℝ ↦ V k) U :=
    (continuous_apply k).continuousAt
  have hlog (j : Fin 4) (hnum : 0 < U 0 + U j) (hden : 0 < U 0 - U j) : ContinuousAt
      (fun V : Fin 4 → ℝ ↦ (1 / 2 : ℝ) * Real.log ((V 0 + V j) / (V 0 - V j))) U :=
    continuousAt_const.mul
      ((((hc 0).add (hc j)).div ((hc 0).sub (hc j)) hden.ne').log (div_pos hnum hden).ne')
  have hux := hlog 1 (by linarith) (by linarith); have huy := hlog 2 (by linarith) (by linarith)
  have hfac {g : (Fin 4 → ℝ) → ℝ} (hg : ContinuousAt g U) (c : ℝ) :
      ContinuousAt (fun V ↦ Real.exp (-(c - g V) ^ 2 / (2 * (1 : ℝ)))) U :=
    Real.continuous_exp.continuousAt.comp
      ((((continuousAt_const.sub hg).pow 2).neg).div continuousAt_const (by norm_num))
  have hn : ContinuousAt (fun V : Fin 4 → ℝ ↦ (qcmFinTwoParams V).1) U := by
    simp only [qcmFinTwoParams, qcmFactorX_apply, qcmFactorY_apply]
    exact (continuousAt_const.mul (hc 0)).div
      (((hfac hux (-1)).add (hfac hux 1)).mul ((hfac huy (-1)).add (hfac huy 1))) (by positivity)
  exact hn.prodMk (hux.prodMk (huy.prodMk continuousAt_const))

private lemma refLagrangePoly_one_eq (p : Fin 2) :
    (p = 0 → refLagrangePoly 1 p =
      Polynomial.C (1 / 2) - Polynomial.C (Real.sqrt 3) * Polynomial.X) ∧
    (p = 1 → refLagrangePoly 1 p =
      Polynomial.C (1 / 2) + Polynomial.C (Real.sqrt 3) * Polynomial.X) := by
  have hs : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hxi0 : glRefNodes 1 0 = -1 / (2 * Real.sqrt 3) := by
    rw [glRefNodes_apply, Quadrature.gaussLegendreUnitNodes_one_zero]; field_simp [hs]; ring
  have hxi1 : glRefNodes 1 1 = 1 / (2 * Real.sqrt 3) := by
    rw [glRefNodes_apply, Quadrature.gaussLegendreUnitNodes_one_one]; field_simp [hs]; ring
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩ <;> subst hp <;>
    rw [refLagrangePoly_apply, show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]
  · rw [Lagrange.basis_pair_left (by decide : (0 : Fin 2) ≠ 1), Lagrange.basisDivisor, hxi0, hxi1]
    ext d; rcases d with _ | _ | d <;> simp [Polynomial.coeff_X] <;> field_simp [hs] <;> ring
  · rw [Lagrange.basis_pair_right (by decide : (0 : Fin 2) ≠ 1), Lagrange.basisDivisor, hxi0, hxi1]
    ext d; rcases d with _ | _ | d <;> simp [Polynomial.coeff_X] <;> field_simp [hs] <;> ring

private lemma lagrange_one_bounds (q p : Fin 2) :
    |(refLagrangePoly 1 p).eval (1 / 2)| ≤ 2 ∧
      |(refLagrangePoly 1 p).eval (-1 / 2)| ≤ 2 ∧ |diffMatrix1D (glRefNodes 1) q p| ≤ 2 := by
  have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hs2 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [diffMatrix1D_apply, ← refLagrangePoly_apply]
  fin_cases p <;> dsimp
  · have hd0 : (Polynomial.C (1 / 2 : ℝ) - Polynomial.C (Real.sqrt 3) * Polynomial.X).derivative =
        -Polynomial.C (Real.sqrt 3) := by simp
    rw [(refLagrangePoly_one_eq 0).1 rfl, hd0]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_neg, abs_neg, abs_of_nonneg hs0, abs_le]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hs2.le⟩
  · have hd1 : (Polynomial.C (1 / 2 : ℝ) + Polynomial.C (Real.sqrt 3) * Polynomial.X).derivative =
        Polynomial.C (Real.sqrt 3) := by simp
    rw [(refLagrangePoly_one_eq 1).2 rfl, hd1]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      abs_of_nonneg hs0, abs_le]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hs2.le⟩

private lemma ndg2_upwind_sum_bound {M : ℝ} (hM : 0 ≤ M) (p : Fin 2)
    (s1 : ℝ) (hs1 : s1 = 1 / 2 ∨ s1 = -1 / 2) (s2 : ℝ) (A B C : Fin 2 → ℝ)
    (hA : ∀ q : Fin 2, |A q| ≤ M) (hB : ∀ q : Fin 2, |B q| ≤ M)
    (hC : ∀ q : Fin 2, |C q| ≤ M) :
    |-(1 / (ndg2WitnessMesh.meshWidth * glRefWeights 1 p)) * s2 *
      ∑ q : Fin 2,
        (A q * (refLagrangePoly 1 q).eval s1 * (refLagrangePoly 1 p).eval (1 / 2) -
          B q * (refLagrangePoly 1 q).eval s1 * (refLagrangePoly 1 p).eval (-1 / 2) -
          C q * glRefWeights 1 q * diffMatrix1D (glRefNodes 1) q p)| ≤ 40 * |s2| * M := by
  have hw (r : Fin 2) : glRefWeights 1 r = 1 / 2 := by
    fin_cases r <;> rw [glRefWeights_apply]
    · exact Quadrature.gaussLegendreUnitRule_one_weights_zero
    · exact Quadrature.gaussLegendreUnitRule_one_weights_one
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hscale : |-(1 / (ndg2WitnessMesh.meshWidth * glRefWeights 1 p))| ≤ 2 := by
    rw [ndg2WitnessMesh_meshWidth, hw p, abs_neg, abs_div, abs_one,
      abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
    linarith
  have hmul {x y z c : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ c) (hz : |z| ≤ 2) (hc : 0 ≤ c) :
      |x * y * z| ≤ 2 * c * M := by
    rw [abs_mul, abs_mul]; exact (by gcongr : _ ≤ M * c * 2).trans_eq (by ring)
  have hterm (q : Fin 2) :
      |A q * (refLagrangePoly 1 q).eval s1 * (refLagrangePoly 1 p).eval (1 / 2) -
        B q * (refLagrangePoly 1 q).eval s1 * (refLagrangePoly 1 p).eval (-1 / 2) -
        C q * glRefWeights 1 q * diffMatrix1D (glRefNodes 1) q p| ≤ 10 * M := by
    have hqw : |glRefWeights 1 q| ≤ 1 := by rw [hw q]; norm_num
    have hLp := lagrange_one_bounds q p; have hLq_all := lagrange_one_bounds p q
    have hLq : |(refLagrangePoly 1 q).eval s1| ≤ 2 := by
      rcases hs1 with rfl | rfl <;> [exact hLq_all.1; exact hLq_all.2.1]
    have ha := hmul (hA q) hLq hLp.1 (by norm_num)
    have hb := hmul (hB q) hLq hLp.2.1 (by norm_num)
    have hc := hmul (hC q) hqw hLp.2.2 zero_le_one
    exact (abs_sub _ _).trans (by linarith [(abs_sub _ _).trans (add_le_add ha hb)])
  rw [abs_mul, abs_mul, Fin.sum_univ_two]
  have hsum := (abs_add_le _ _).trans (add_le_add (hterm 0) (hterm 1))
  calc _ ≤ 2 * |s2| * (10 * M + 10 * M) := by gcongr
    _ = 40 * |s2| * M := by ring

private lemma ndg2_flux_matrix_bounds (C : Matrix (Fin 2) (Fin 2) ℝ)
    {M : ℝ} (hC : ∀ m n : Fin 2, |C m n| ≤ M) (comp : Fin 4) :
    |momentPosFluxMatrix 1 witnessVx witnessVy C comp| ≤ 2 * M ∧
      |momentNegFluxMatrix 1 witnessVx witnessVy C comp| ≤ 2 * M := by
  have h00 := abs_le.mp (hC 0 0); have h01 := abs_le.mp (hC 0 1)
  have h10 := abs_le.mp (hC 1 0); have h11 := abs_le.mp (hC 1 1)
  have hm1 : max (-1 : ℝ) 0 = 0 := max_eq_right (by norm_num)
  have hp1 : max (1 : ℝ) 0 = 1 := max_eq_left (by norm_num)
  have hn1 : min (-1 : ℝ) 0 = -1 := min_eq_left (by norm_num)
  have hq1 : min (1 : ℝ) 0 = 0 := min_eq_right (by norm_num)
  rw [momentPosFluxMatrix_apply, momentNegFluxMatrix_apply]
  have hcomp : comp = 0 ∨ comp = 1 ∨ comp = 2 ∨ comp = 3 := by fin_cases comp <;> simp
  rcases hcomp with rfl | rfl | rfl | rfl <;> [
    rw [discreteMoments_apply_zero, discreteMoments_apply_zero];
    rw [discreteMoments_apply_one, discreteMoments_apply_one];
    rw [discreteMoments_apply_two, discreteMoments_apply_two];
    rw [discreteMoments_apply_three, discreteMoments_apply_three]] <;>
    simp only [gridDoubleIntegral_def, Fin.sum_univ_two, Matrix.of_apply, witnessVx, witnessVy,
      Matrix.cons_val_zero, Matrix.cons_val_one, hm1, hp1, hn1, hq1, one_pow, one_mul, abs_le] <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma ndg2_momentTransportRHS_bound (C : Fin 4 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hC : ∀ j : Fin 4, ∀ q m n : Fin 2, |C j q m n| ≤ M)
    (i : Fin 4) (p : Fin 2) (comp : Fin 4) :
    |ndg2WitnessMesh.momentTransportRHS 1 1 witnessVx witnessVy C i p comp| ≤ 160 * M := by
  let fp j q := momentPosFluxMatrix 1 witnessVx witnessVy (C j q) comp
  let fn j q := momentNegFluxMatrix 1 witnessVx witnessVy (C j q) comp
  have hpos := ndg2_upwind_sum_bound (by positivity : 0 ≤ 2 * M) p (1 / 2) (Or.inl rfl) 1
    (fp i) (fp (ndg2WitnessMesh.prevCell i)) (fp i)
    (fun q ↦ (ndg2_flux_matrix_bounds _ (hC i q) comp).1)
    (fun q ↦ (ndg2_flux_matrix_bounds _ (hC (ndg2WitnessMesh.prevCell i) q) comp).1)
    (fun q ↦ (ndg2_flux_matrix_bounds _ (hC i q) comp).1)
  have hneg := ndg2_upwind_sum_bound (by positivity : 0 ≤ 2 * M) p (-1 / 2) (Or.inr rfl) 1
    (fn (ndg2WitnessMesh.nextCell i)) (fn i) (fn i)
    (fun q ↦ (ndg2_flux_matrix_bounds _ (hC (ndg2WitnessMesh.nextCell i) q) comp).2)
    (fun q ↦ (ndg2_flux_matrix_bounds _ (hC i q) comp).2)
    (fun q ↦ (ndg2_flux_matrix_bounds _ (hC i q) comp).2)
  simp only [mul_one, abs_one] at hpos hneg
  rw [UniformMesh.momentTransportRHS_apply, Pi.add_apply,
    UniformMesh.momentUpwindPosFlux_apply, UniformMesh.momentUpwindNegFlux_apply]
  exact (abs_add_le _ _).trans (by linarith)

private lemma ndg2_kineticTransportRHS_bound (C : Fin 4 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hC : ∀ j : Fin 4, ∀ q m n : Fin 2, |C j q m n| ≤ M)
    (i : Fin 4) (p m n : Fin 2) :
    |ndg2WitnessMesh.kineticTransportRHS 1 witnessVx C i p m n| ≤ 80 * M := by
  have hvpos : |max (witnessVx m) 0| ≤ 1 := by fin_cases m <;> simp
  have hvneg : |min (witnessVx m) 0| ≤ 1 := by fin_cases m <;> simp
  have hpos := ndg2_upwind_sum_bound hM p (1 / 2) (Or.inl rfl) (max (witnessVx m) 0)
    (fun q ↦ C i q m n) (fun q ↦ C (ndg2WitnessMesh.prevCell i) q m n) (fun q ↦ C i q m n)
    (fun q ↦ hC i q m n) (fun q ↦ hC (ndg2WitnessMesh.prevCell i) q m n) (fun q ↦ hC i q m n)
  have hneg := ndg2_upwind_sum_bound hM p (-1 / 2) (Or.inr rfl) (min (witnessVx m) 0)
    (fun q ↦ C (ndg2WitnessMesh.nextCell i) q m n) (fun q ↦ C i q m n) (fun q ↦ C i q m n)
    (fun q ↦ hC (ndg2WitnessMesh.nextCell i) q m n) (fun q ↦ hC i q m n) (fun q ↦ hC i q m n)
  rw [UniformMesh.kineticTransportRHS_apply, Matrix.add_apply,
    UniformMesh.nodalUpwindPosFlux_apply, UniformMesh.upwindPosFluxScalar_apply,
    UniformMesh.nodalUpwindNegFlux_apply, UniformMesh.upwindNegFluxScalar_apply]
  exact (abs_add_le _ _).trans (by nlinarith)

private lemma ndg2_step_admissible {c : ℝ} (hc1 : 1 ≤ c) (hc2 : c ≤ 11 / 10)
    (U0 U : Fin 4 → ℝ) (hU0 : U0 = ![c, 0, 0, c])
    (hE : U 3 = U 0) (hstep : ∀ comp : Fin 4, |U comp - U0 comp| ≤ 1 / 4) :
    U 3 = U 0 ∧ |U 1| < U 0 ∧ |U 2| < U 0 ∧ U 0 ≤ 2 := by
  have hs0 := abs_le.mp (hstep 0); have hs1 := abs_le.mp (hstep 1); have hs2 := abs_le.mp (hstep 2)
  rw [hU0] at hs0 hs1 hs2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hs0 hs1 hs2
  exact ⟨hE, abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩,
    by linarith⟩

private lemma abs_convex_comb_le {a b x y M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hx : |x| ≤ M) (hy : |y| ≤ M) : |a * x + b * y| ≤ M := by
  calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
    _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * M + b * M := by gcongr
    _ = M := by rw [← add_mul, hab, one_mul]

/-- **End-to-end intended-domain non-vacuity witness**: on `ndg2WitnessMesh` (`[0, 2π]`, `N_x = 4`,
`k = 1`, `N_v = 2`), a spatially varying, non-equilibrium initial distribution `C0` evolved by the
coupled `ARS(2,2,2)` IMEX–QCM scheme under CFL time step `dt > 0` satisfies exact periodic global
conservation of mass, momentum, and energy, exact QCM residual vanishing at both stages, exact
stage-1 and stage-2 kinetic-moment consistency, and asymptotic convergence as `ε → 0⁺` of both
`C2(ε, i, p)` and the reconstructed nodal DG polynomial
`(dgCellPoly 1 i ...).eval (cellNodes 1 i p)` to the limiting QCM discrete Maxwellian at every
cell `i` and quadrature node `p`. -/
theorem exists_imex_ars222_qcm_ndg2_witness :
    let vx : Fin 2 → ℝ := ![-1, 1]
    let vy : Fin 2 → ℝ := ![-1, 1]
    let qcm2 : (Fin 4 → ℝ) → ℝ × ℝ × ℝ × ℝ := fun U ↦
      let ux := (1 / 2 : ℝ) * Real.log ((U 0 + U 1) / (U 0 - U 1))
      let uy := (1 / 2 : ℝ) * Real.log ((U 0 + U 2) / (U 0 - U 2))
      let n := 2 * Real.pi * U 0 /
        ((qcmFactorX vx ux 1 0 + qcmFactorX vx ux 1 1) *
          (qcmFactorY vy uy 1 0 + qcmFactorY vy uy 1 1))
      (n, ux, uy, 1)
    let β : Fin 4 → ℝ := ![1, 1 + 1 / 10, 1, 1 + 1 / 10]
    let C0 : Fin 4 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun i _ ↦ β i • !![(1 / 2 : ℝ), 0; 0, 1 / 2]
    let U0 : Fin 4 → Fin 2 → Fin 4 → ℝ := fun i p ↦ discreteMoments 1 vx vy (C0 i p)
    let dt : ℝ := cflTimeStep 1 ndg2WitnessMesh.meshWidth 2000
    let U1 : Fin 4 → Fin 2 → Fin 4 → ℝ :=
      ndg2WitnessMesh.imexMomentStage1 1 1 vx vy dt U0 C0
    let q1 : Fin 4 → Fin 2 → ℝ × ℝ × ℝ × ℝ := fun i p ↦ qcm2 (U1 i p)
    let M1 : Fin 4 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun i p ↦ qcmDiscreteMaxwellian vx vy (q1 i p).1 (q1 i p).2.1 (q1 i p).2.2.1 (q1 i p).2.2.2
    let C1 : ℝ → Fin 4 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun ε i p ↦ imexResolvedStage1 dt ε (C0 i p)
        (ndg2WitnessMesh.kineticTransportRHS 1 vx C0 i p) (M1 i p)
    let U2 : ℝ → Fin 4 → Fin 2 → Fin 4 → ℝ :=
      fun ε ↦ ndg2WitnessMesh.imexMomentStage2 1 1 vx vy dt U0 C0 (C1 ε)
    let q2 : ℝ → Fin 4 → Fin 2 → ℝ × ℝ × ℝ × ℝ := fun ε i p ↦ qcm2 (U2 ε i p)
    let M2 : ℝ → Fin 4 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun ε i p ↦ qcmDiscreteMaxwellian vx vy (q2 ε i p).1 (q2 ε i p).2.1
        (q2 ε i p).2.2.1 (q2 ε i p).2.2.2
    let C2 : ℝ → Fin 4 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun ε i p ↦ imexResolvedStage2 dt ε (C0 i p)
        (ndg2WitnessMesh.kineticTransportRHS 1 vx C0 i p)
        (ndg2WitnessMesh.kineticTransportRHS 1 vx (C1 ε) i p)
        (M1 i p) (C1 ε i p) (M2 ε i p)
    let U2_lim : Fin 4 → Fin 2 → Fin 4 → ℝ :=
      ndg2WitnessMesh.imexMomentStage2 1 1 vx vy dt U0 C0 M1
    let q2_lim : Fin 4 → Fin 2 → ℝ × ℝ × ℝ × ℝ := fun i p ↦ qcm2 (U2_lim i p)
    let M2_lim : Fin 4 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun i p ↦ qcmDiscreteMaxwellian vx vy (q2_lim i p).1 (q2_lim i p).2.1
        (q2_lim i p).2.2.1 (q2_lim i p).2.2.2
    0 < dt ∧
      C0 0 0 ≠ C0 1 0 ∧
      C0 0 0 ≠ qcmDiscreteMaxwellian vx vy ((Real.pi / 2) * Real.exp 1) 0 0 1 ∧
      (∑ i : Fin 4, ∑ p : Fin 2, ndg2WitnessMesh.dgMassEntry 1 i p p • U1 i p =
        ∑ i : Fin 4, ∑ p : Fin 2, ndg2WitnessMesh.dgMassEntry 1 i p p • U0 i p) ∧
      (∀ ε : ℝ, 0 < ε →
        (∑ i : Fin 4, ∑ p : Fin 2, ndg2WitnessMesh.dgMassEntry 1 i p p • U2 ε i p =
          ∑ i : Fin 4, ∑ p : Fin 2, ndg2WitnessMesh.dgMassEntry 1 i p p • U0 i p) ∧
        (∀ i : Fin 4, ∀ p : Fin 2,
          IsQCMCorrected 1 vx vy (U1 i p) (q1 i p).1 (q1 i p).2.1 (q1 i p).2.2.1 (q1 i p).2.2.2 ∧
          IsQCMCorrected 1 vx vy (U2 ε i p) (q2 ε i p).1 (q2 ε i p).2.1
            (q2 ε i p).2.2.1 (q2 ε i p).2.2.2 ∧
          IsIMEXKineticStage1 dt ε (C0 i p)
            (ndg2WitnessMesh.kineticTransportRHS 1 vx C0 i p) (M1 i p) (C1 ε i p) ∧
          IsIMEXKineticStage2 dt ε (C0 i p)
            (ndg2WitnessMesh.kineticTransportRHS 1 vx C0 i p)
            (ndg2WitnessMesh.kineticTransportRHS 1 vx (C1 ε) i p)
            (M1 i p) (C1 ε i p) (M2 ε i p) (C2 ε i p) ∧
          discreteMoments 1 vx vy (C1 ε i p) = U1 i p ∧
          discreteMoments 1 vx vy (C2 ε i p) = U2 ε i p)) ∧
      (∀ i : Fin 4, ∀ p : Fin 2,
        Tendsto (fun ε ↦ C2 ε i p) (𝓝[>] 0) (𝓝 (M2_lim i p)) ∧
        ∀ mv ny : Fin 2,
          Tendsto
            (fun ε ↦ (ndg2WitnessMesh.dgCellPoly 1 i (fun q ↦ C2 ε i q mv ny)).eval
              (ndg2WitnessMesh.cellNodes 1 i p))
            (𝓝[>] 0) (𝓝 (M2_lim i p mv ny))) := by
  intro vx vy qcm2 β C0 U0 dt U1 q1 M1 C1 U2 q2 M2 C2 U2_lim q2_lim M2_lim
  have hdt_pos : 0 < dt := cflTimeStep_pos 1 ndg2WitnessMesh.meshWidth_pos (by norm_num)
  have hdt_lt : dt < 1 / 4000 := by
    have := Real.pi_lt_four; dsimp only [dt]; rw [cflTimeStep_apply, ndg2WitnessMesh_meshWidth]
    linarith
  have hgam_pos : 0 < imexGamma := imexGamma_pos
  have hgam_lt : imexGamma < 1 / 3 := by rw [imexGamma_def]; exact dirk2Nu_lt_one_third
  have hgam_gt : 1 / 4 < imexGamma := by
    rw [imexGamma_eq_one_sub_sqrt_two_div_two]
    have : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hdel_abs : |imexDelta| ≤ 1 ∧ |1 - imexDelta| ≤ 2 := by
    rw [imexDelta_eq_one_sub_inv, abs_le, abs_le]
    have h1 : 3 / 2 < 1 / (2 * imexGamma) := by rw [lt_div_iff₀ (by linarith)]; linarith
    have h2 : 1 / (2 * imexGamma) < 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hC0_ne : C0 0 0 ≠ C0 1 0 := fun h ↦ by
    have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 0) h; simp [C0, β] at h00
  have hC0_nonmax : C0 0 0 ≠ qcmDiscreteMaxwellian vx vy ((Real.pi / 2) * Real.exp 1) 0 0 1 := by
    intro h; have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 0) h
    rw [qcmDiscreteMaxwellian_apply, qcmNormalization_apply, qcmFactorX_apply, qcmFactorY_apply,
      ← Real.exp_add, show -((vx 0 - 0) ^ 2) / (2 * (1 : ℝ)) +
        -((vy 0 - 0) ^ 2) / (2 * (1 : ℝ)) = -1 by simp [vx, vy]] at h00
    have hrhs : (Real.pi / 2 * Real.exp 1) / (2 * Real.pi * 1) * Real.exp (-1) = 1 / 4 := by
      calc _ = (Real.pi / (4 * Real.pi)) * (Real.exp 1 * Real.exp (-1)) := by ring
        _ = 1 / 4 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]; field_simp [Real.pi_ne_zero]
    rw [hrhs] at h00; simp [C0, β] at h00
  have hU0_mom (i : Fin 4) (p : Fin 2) : U0 i p = ![β i, 0, 0, β i] := by
    ext comp; fin_cases comp <;> simp [U0, C0, discreteMoments_apply_zero,
      discreteMoments_apply_one, discreteMoments_apply_two, discreteMoments_apply_three,
      gridDoubleIntegral_def, Fin.sum_univ_two, vx, vy] <;> ring
  have hβ_bnd (i : Fin 4) : 1 ≤ β i ∧ β i ≤ 11 / 10 := by fin_cases i <;> simp [β] <;> norm_num
  have hC0_bnd (j : Fin 4) (q m n : Fin 2) : |C0 j q m n| ≤ 1 := by
    have hb := hβ_bnd j; rw [abs_le]
    fin_cases m <;> fin_cases n <;> simp [C0] <;> constructor <;> linarith
  have hU1_adm (i : Fin 4) (p : Fin 2) :
      U1 i p 3 = U1 i p 0 ∧ |U1 i p 1| < U1 i p 0 ∧ |U1 i p 2| < U1 i p 0 ∧ U1 i p 0 ≤ 2 := by
    have hE : U1 i p 3 = U1 i p 0 := by
      simp only [U1, UniformMesh.imexMomentStage1_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hU0_mom i p, Matrix.cons_val_zero, Matrix.cons_val]
      exact congrArg (fun x ↦ β i + imexGamma * dt * x)
        (momentTransportRHS_energy_eq_mass_fin_two 1 C0 i p)
    refine ndg2_step_admissible (hβ_bnd i).1 (hβ_bnd i).2 (U0 i p) (U1 i p) (hU0_mom i p) hE
      fun comp ↦ ?_
    simp only [U1, UniformMesh.imexMomentStage1_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      add_sub_cancel_left, abs_mul, abs_of_pos (mul_pos hgam_pos hdt_pos)]
    have hc : |ndg2WitnessMesh.momentTransportRHS 1 1 vx vy C0 i p comp| ≤ 160 := by
      simpa [vx, vy] using ndg2_momentTransportRHS_bound C0 zero_le_one hC0_bnd i p comp
    have h1 : imexGamma * dt ≤ (1 / 3) * (1 / 4000) := by nlinarith
    linarith [mul_le_mul h1 hc (abs_nonneg _) (by norm_num)]
  have hQCM1 (i : Fin 4) (p : Fin 2) :
      IsQCMCorrected 1 vx vy (U1 i p) (q1 i p).1 (q1 i p).2.1 (q1 i p).2.2.1 (q1 i p).2.2.2 :=
    isQCMCorrected_qcmFinTwoParams (hU1_adm i p).1 (hU1_adm i p).2.1 (hU1_adm i p).2.2.1
  have hM1_bnd (j : Fin 4) (q m n : Fin 2) : |M1 j q m n| ≤ 2 := by
    have hM1_nn (a b : Fin 2) : 0 ≤ M1 j q a b := by
      have : 0 < U1 j q 0 := lt_of_le_of_lt (abs_nonneg _) (hU1_adm j q).2.1
      have : 0 < (q1 j q).1 := by
        dsimp only [q1, qcm2]; simp only [qcmFactorX_apply, qcmFactorY_apply]; positivity
      simp only [M1, qcmDiscreteMaxwellian_apply, qcmNormalization_apply,
        qcmFactorX_apply, qcmFactorY_apply, show (q1 j q).2.2.2 = 1 from rfl]; positivity
    have hsum : M1 j q 0 0 + M1 j q 0 1 + (M1 j q 1 0 + M1 j q 1 1) = U1 j q 0 := by
      have h0 := congrFun (discreteMoments_qcmDiscreteMaxwellian_eq_of_isQCM (hQCM1 j q)) 0
      rw [discreteMoments_apply_zero, gridDoubleIntegral_def, Fin.sum_univ_two,
        Fin.sum_univ_two, Fin.sum_univ_two] at h0; linarith
    rw [abs_of_nonneg (hM1_nn m n)]
    fin_cases m <;> fin_cases n <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
      linarith [hM1_nn 0 0, hM1_nn 0 1, hM1_nn 1 0, hM1_nn 1 1, (hU1_adm j q).2.2.2]
  have hC1_bnd (ε : ℝ) (hε : 0 < ε) (j : Fin 4) (q m n : Fin 2) : |C1 ε j q m n| ≤ 2 := by
    have ha : 0 < imexGamma * dt := mul_pos hgam_pos hdt_pos
    have hden : 0 < ε + imexGamma * dt := add_pos hε ha
    have hA0_bnd : |imexAuxStage0 dt (C0 j q)
        (ndg2WitnessMesh.kineticTransportRHS 1 vx C0 j q) m n| ≤ 2 := by
      rw [imexAuxStage0_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have hk : |ndg2WitnessMesh.kineticTransportRHS 1 vx C0 j q m n| ≤ 80 := by
        simpa [vx] using ndg2_kineticTransportRHS_bound C0 zero_le_one hC0_bnd j q m n
      have h1 : (imexGamma * dt) * |ndg2WitnessMesh.kineticTransportRHS 1 vx C0 j q m n| ≤ 1 := by
        nlinarith
      exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos ha]; linarith [hC0_bnd j q m n])
    simp only [C1, imexResolvedStage1_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact abs_convex_comb_le (div_nonneg hε.le hden.le) (div_nonneg ha.le hden.le)
      (by field_simp [hden.ne']) hA0_bnd (hM1_bnd j q m n)
  have hU2_step_bnd (C_st : Fin 4 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (hCst : ∀ j : Fin 4, ∀ q m n : Fin 2, |C_st j q m n| ≤ 2) (i : Fin 4) (p : Fin 2) :
      let U := ndg2WitnessMesh.imexMomentStage2 1 1 vx vy dt U0 C0 C_st i p
      U 3 = U 0 ∧ |U 1| < U 0 ∧ |U 2| < U 0 ∧ U 0 ≤ 2 := by
    intro U
    have hE : U 3 = U 0 := by
      simp only [U, UniformMesh.imexMomentStage2_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hU0_mom i p, Matrix.cons_val_zero, Matrix.cons_val]
      dsimp only [vx, vy]
      rw [momentTransportRHS_energy_eq_mass_fin_two 1 C0 i p,
        momentTransportRHS_energy_eq_mass_fin_two 1 C_st i p]
    refine ndg2_step_admissible (hβ_bnd i).1 (hβ_bnd i).2 (U0 i p) U (hU0_mom i p) hE
      fun comp ↦ ?_
    simp only [U, UniformMesh.imexMomentStage2_apply, add_assoc, add_sub_cancel_left,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hc0 : |ndg2WitnessMesh.momentTransportRHS 1 1 vx vy C0 i p comp| ≤ 160 := by
      simpa [vx, vy] using ndg2_momentTransportRHS_bound C0 zero_le_one hC0_bnd i p comp
    have hc1 : |ndg2WitnessMesh.momentTransportRHS 1 1 vx vy C_st i p comp| ≤ 160 * 2 := by
      simpa [vx, vy] using ndg2_momentTransportRHS_bound C_st (by norm_num) hCst i p comp
    have h1 : |imexDelta| * dt ≤ 1 * (1 / 4000) := by nlinarith [hdel_abs.1, abs_nonneg imexDelta]
    have h2 : |1 - imexDelta| * dt ≤ 2 * (1 / 4000) := by
      nlinarith [hdel_abs.2, abs_nonneg (1 - imexDelta)]
    have ht1 : |(imexDelta * dt) *
        ndg2WitnessMesh.momentTransportRHS 1 1 vx vy C0 i p comp| ≤ 1 / 25 := by
      rw [abs_mul, abs_mul, abs_of_pos hdt_pos]
      exact (mul_le_mul h1 hc0 (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have ht2 : |((1 - imexDelta) * dt) *
        ndg2WitnessMesh.momentTransportRHS 1 1 vx vy C_st i p comp| ≤ 4 / 25 := by
      rw [abs_mul, abs_mul, abs_of_pos hdt_pos]
      exact (mul_le_mul h2 hc1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
    exact (abs_add_le _ _).trans (by linarith)
  have hQCM2 (ε : ℝ) (hε : 0 < ε) (i : Fin 4) (p : Fin 2) :
      IsQCMCorrected 1 vx vy (U2 ε i p) (q2 ε i p).1 (q2 ε i p).2.1
        (q2 ε i p).2.2.1 (q2 ε i p).2.2.2 :=
    let hadm := hU2_step_bnd (C1 ε) (hC1_bnd ε hε) i p
    isQCMCorrected_qcmFinTwoParams hadm.1 hadm.2.1 hadm.2.2.1
  have hS1 (ε : ℝ) (hε : 0 < ε) (i : Fin 4) (p : Fin 2) :
      IsIMEXKineticStage1 dt ε (C0 i p)
        (ndg2WitnessMesh.kineticTransportRHS 1 vx C0 i p) (M1 i p) (C1 ε i p) :=
    (isIMEXKineticStage1_iff hdt_pos hε _ _ _ _).mpr rfl
  have hS2 (ε : ℝ) (hε : 0 < ε) (i : Fin 4) (p : Fin 2) :
      IsIMEXKineticStage2 dt ε (C0 i p) (ndg2WitnessMesh.kineticTransportRHS 1 vx C0 i p)
        (ndg2WitnessMesh.kineticTransportRHS 1 vx (C1 ε) i p)
        (M1 i p) (C1 ε i p) (M2 ε i p) (C2 ε i p) :=
    (isIMEXKineticStage2_iff hdt_pos hε _ _ _ _ _ _ _).mpr rfl
  have hU2_lim_adm := hU2_step_bnd M1 hM1_bnd
  have hLim : ∀ i : Fin 4, ∀ p : Fin 2,
      Tendsto (fun ε ↦ C2 ε i p) (𝓝[>] 0) (𝓝 (M2_lim i p)) ∧
      ∀ mv ny : Fin 2, Tendsto (fun ε ↦ (ndg2WitnessMesh.dgCellPoly 1 i
        (fun q ↦ C2 ε i q mv ny)).eval (ndg2WitnessMesh.cellNodes 1 i p))
        (𝓝[>] 0) (𝓝 (M2_lim i p mv ny)) := by
    have hC1Lim (i : Fin 4) (p : Fin 2) (mv ny : Fin 2) :
        Tendsto (fun ε ↦ C1 ε i p mv ny) (𝓝[>] 0) (𝓝 (M1 i p mv ny)) :=
      (tendsto_imexStage1_qcmMaxwellian_fixed hdt_pos vx vy (C0 i p)
        (ndg2WitnessMesh.kineticTransportRHS 1 vx C0 i p) (q1 i p).1 (q1 i p).2.1
        (q1 i p).2.2.1 (q1 i p).2.2.2 (fun ε ↦ C1 ε i p)
        (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ hS1 ε hε i p)).1 mv ny
    have hU2Lim (i : Fin 4) (p : Fin 2) :
        Tendsto (fun ε ↦ U2 ε i p) (𝓝[>] 0) (𝓝 (U2_lim i p)) := by
      rw [tendsto_pi_nhds]; intro comp
      simp only [U2, U2_lim, UniformMesh.imexMomentStage2_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      exact tendsto_const_nhds.add (tendsto_const_nhds.mul
        (tendsto_momentTransportRHS_of_tendsto ndg2WitnessMesh 1 1 vx vy hC1Lim i p comp))
    have hq2Lim (i : Fin 4) (p : Fin 2) :
        Tendsto (fun ε ↦ q2 ε i p) (𝓝[>] 0) (𝓝 (q2_lim i p)) :=
      (continuousAt_qcmFinTwoParams (hU2_lim_adm i p).2.1
        (hU2_lim_adm i p).2.2.1).tendsto.comp (hU2Lim i p)
    have hres := tendsto_imexSingleStep_qcmMaxwellian ndg2WitnessMesh 1 hdt_pos vx vy
      (fun ε _ _ ↦ ε) C0 (fun i p ↦ (q1 i p).1) (fun i p ↦ (q1 i p).2.1)
      (fun i p ↦ (q1 i p).2.2.1) (fun i p ↦ (q1 i p).2.2.2) C1 C2
      (fun ε i p ↦ (q2 ε i p).1) (fun ε i p ↦ (q2 ε i p).2.1)
      (fun ε i p ↦ (q2 ε i p).2.2.1) (fun ε i p ↦ (q2 ε i p).2.2.2)
      (fun i p ↦ (q2_lim i p).1) (fun i p ↦ (q2_lim i p).2.1)
      (fun i p ↦ (q2_lim i p).2.2.1) (fun i p ↦ (q2_lim i p).2.2.2)
      (fun _ _ ↦ one_ne_zero) (fun _ _ ↦ self_mem_nhdsWithin)
      (fun _ _ ↦ tendsto_nhdsWithin_of_tendsto_nhds continuousAt_id.tendsto) hq2Lim
      (fun i p ↦ Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ hS1 ε hε i p)
      (fun i p ↦ Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ hS2 ε hε i p)
    exact fun i p ↦ ⟨hres.1 i p, hres.2 i p⟩
  refine ⟨hdt_pos, hC0_ne, hC0_nonmax,
    ndg2WitnessMesh.sum_mass_smul_imexMomentStage1_eq 1 1 vx vy dt U0 C0, fun ε hε ↦ ?_, hLim⟩
  exact ⟨ndg2WitnessMesh.sum_mass_smul_imexMomentStage2_eq 1 1 vx vy dt U0 C0 (C1 ε),
    fun i p ↦ ⟨hQCM1 i p, hQCM2 ε hε i p, hS1 ε hε i p, hS2 ε hε i p,
      discreteMoments_imexStage1_eq_of_isQCM ndg2WitnessMesh 1 1 vx vy hdt_pos hε U0 C0 (C1 ε)
        (fun j q ↦ (q1 j q).1) (fun j q ↦ (q1 j q).2.1)
        (fun j q ↦ (q1 j q).2.2.1) (fun j q ↦ (q1 j q).2.2.2) i p rfl (hQCM1 i p)
        (hS1 ε hε i p),
      discreteMoments_imexStage2_eq_of_isQCM ndg2WitnessMesh 1 1 vx vy hdt_pos hε U0 C0 (C1 ε)
        (C2 ε) (fun j q ↦ (q1 j q).1) (fun j q ↦ (q1 j q).2.1)
        (fun j q ↦ (q1 j q).2.2.1) (fun j q ↦ (q1 j q).2.2.2)
        (fun j q ↦ (q2 ε j q).1) (fun j q ↦ (q2 ε j q).2.1)
        (fun j q ↦ (q2 ε j q).2.2.1) (fun j q ↦ (q2 ε j q).2.2.2)
        i p rfl (hQCM1 i p) (hQCM2 ε hε i p) (hS1 ε hε i p) (hS2 ε hε i p)⟩⟩

end Witness

end Papers.arxiv_2508_16564
