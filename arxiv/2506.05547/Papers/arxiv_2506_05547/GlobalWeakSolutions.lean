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

public import Papers.arxiv_2506_05547.WellPosedness

import PaperLib.Analysis.Fourier.PeriodicSobolev.Compactness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.UniformConvergence
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generator.Similarity

/-!
# Strong Solutions for `\eqref{CPKG3}`, Conservation Laws, and Global Strong Well-Posedness

This module formalizes local strong well-posedness for the zero-mean projected Cauchy problem
`\eqref{CPKG3}` (Theorem 1.2, `\label{lwpthm}`), conservation of energy $\mathcal{E}$ and
momentum $\mathcal{F}$ (Remark 2.3, `\label{cqEF}`), and the global energy bound and global
extension of strong solutions (Remark 2.4, `\label{gwp}`) of
`klein-gordon-cubic4.tex`. Global weak solutions (Theorem 1.3,
`\label{lwpthm2}`) and the zero-mean test-function equivalence (Remark 2.5, `\label{remweaksol}`)
are formalized in `Papers.«arxiv-2506.05547».WeakSolutions`.

## Main declarations

* `Papers.«arxiv-2506.05547».embedStrongState`, `Papers.«arxiv-2506.05547».embedStrongState_def`,
  `Papers.«arxiv-2506.05547».strongToEnergyState`,
  `Papers.«arxiv-2506.05547».strongToEnergyState_def`,
  `Papers.«arxiv-2506.05547».cubicFluctL2M`: state embeddings and zero-mean cubic nonlinearity.
* `Papers.«arxiv-2506.05547».IsStrongSolutionCPKG3`, `Papers.«arxiv-2506.05547».lwpthm`:
  Theorem 1.2 (`\label{lwpthm}`, lines 264–268 and 439–453).
* `Papers.«arxiv-2506.05547».cqEF`: Remark 2.3 (`\label{cqEF}`, lines 455–466).
* `Papers.«arxiv-2506.05547».gwp_energy_bound`,
  `Papers.«arxiv-2506.05547».gwp_energySpace_norm_bound`,
  `Papers.«arxiv-2506.05547».IsGlobalStrongSolutionCPKG3`,
  `Papers.«arxiv-2506.05547».gwp`: Remark 2.4 (`\label{gwp}`, lines 468–478).

## Source correspondence

* `klein-gordon-cubic4.tex`:
  * Theorem 1.2 (`\label{lwpthm}`, lines 264–268, 439–453): `IsStrongSolutionCPKG3`, `lwpthm`.
  * Remark 2.3 (`\label{cqEF}`, lines 455–466): `cqEF`.
  * Remark 2.4 (`\label{gwp}`, lines 468–478): `gwp_energy_bound`,
    `gwp_energySpace_norm_bound`, `IsGlobalStrongSolutionCPKG3`, `gwp`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology UnitAddTorus TauCeti.Semigroups
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2506_05547

/-! ### 1. Zero-Mean Cubic Fluctuation and Local Strong Well-Posedness (Theorem 1.2) -/

section TheoremLwp

/-- Underlying `Lp` function agreement under `toLowerHPerM`. -/
theorem val_toLowerHPerM {L : ℝ} [Fact (0 < L)] {m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    (u : HPerM L m₂) : ((toLowerHPerM h u : HPerM L m₁) : HPer L m₁).val = u.1.val := by
  rw [coe_toLowerHPerM, PeriodicSobolev.val_toLower]

private theorem hperM_eq {L : ℝ} [Fact (0 < L)] {m : ℕ} {a b : HPerM L m}
    (h : a.1.val = b.1.val) : a = b := by
  ext1; exact PeriodicSobolev.ext h

private theorem hperM_coeff_eq {L : ℝ} [Fact (0 < L)] {m : ℕ} {a b : HPerM L m}
    (hc : ∀ k, torusCosCoeff a.1.val k = torusCosCoeff b.1.val k)
    (hs : ∀ k, torusSinCoeff a.1.val k = torusSinCoeff b.1.val k) : a = b :=
  hperM_eq (eq_of_torusCoeff_eq_periodic Fact.out hc hs)

private theorem toLowerHPerM_dxZeroMeanCLM_comm {L : ℝ} [Fact (0 < L)] (u : HPerM L 2) :
    toLowerHPerM (by omega : 0 ≤ 1) (dxZeroMeanCLM L 1 u) =
      dxZeroMeanCLM L 0 (toLowerHPerM (by omega : 1 ≤ 2) u) :=
  hperM_coeff_eq (fun k ↦ by simp) (fun k ↦ by simp)

private theorem cubeH1_memLp {L : ℝ} [Fact (0 < L)] (u : HPer L 1) :
    MemLp (fun x ↦ contRepOfH1 L u x ^ 3) 2 (periodicBoxMeasure 1 L) :=
  ((contRepOfH1 L u).continuous.pow 3).memLp_of_hasCompactSupport (.of_compactSpace _)

private def cubeH1ToL2 (L : ℝ) [hL : Fact (0 < L)] (u : HPer L 1) : L2Per L :=
  ⟨(cubeH1_memLp u).toLp _, memPeriodicSobolev_zero_order hL.out _⟩

private theorem cubeH1ToL2_ae_eq {L : ℝ} [Fact (0 < L)] (u : HPer L 1) :
    ((cubeH1ToL2 L u).val : UnitAddTorus (Fin 1) → ℝ) =ᵐ[periodicBoxMeasure 1 L]
      fun x ↦ ((u.val : UnitAddTorus (Fin 1) → ℝ) x) ^ 3 := by
  change ((cubeH1_memLp u).toLp _ : UnitAddTorus (Fin 1) → ℝ) =ᵐ[periodicBoxMeasure 1 L] _
  filter_upwards [(cubeH1_memLp u).coeFn_toLp, (contRepOfH1_ae_eq_and_bound u).1] with x h1 h2
  rw [h1, h2]

private theorem norm_cubeH1ToL2_sub_le {L : ℝ} [Fact (0 < L)] (u v : HPer L 1) :
    ‖cubeH1ToL2 L u - cubeH1ToL2 L v‖ ≤
      (sobolevH1LInfConst L) ^ 2 * (‖u‖ ^ 2 + ‖u‖ * ‖v‖ + ‖v‖ ^ 2) *
        ‖PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (u - v))‖ := by
  let C := sobolevH1LInfConst L
  let M : ℝ := C ^ 2 * (‖u‖ ^ 2 + ‖u‖ * ‖v‖ + ‖v‖ ^ 2)
  have hC : 0 ≤ C := (sobolevH1LInfConst_pos L).le
  have hM0 : 0 ≤ M := by positivity
  rw [← norm_toL2_eq_norm_L2Per]
  let a := PeriodicSobolev.toL2 (cubeH1ToL2 L u - cubeH1ToL2 L v)
  let b := PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (u - v))
  have hae : (a : UnitAddTorus (Fin 1) → ℝ) =ᵐ[periodicBoxMeasure 1 L]
      fun x ↦ (contRepOfH1 L u x ^ 2 + contRepOfH1 L u x * contRepOfH1 L v x +
        contRepOfH1 L v x ^ 2) * (b : UnitAddTorus (Fin 1) → ℝ) x := by
    filter_upwards [Lp.coeFn_sub (cubeH1ToL2 L u).val (cubeH1ToL2 L v).val,
      cubeH1ToL2_ae_eq u, cubeH1ToL2_ae_eq v, (contRepOfH1_ae_eq_and_bound u).1,
      (contRepOfH1_ae_eq_and_bound v).1, Lp.coeFn_sub u.val v.val]
      with x hsub hcu' hcv' hau hav huv
    dsimp only [a, b]
    rw [PeriodicSobolev.toL2_apply, PeriodicSobolev.val_sub, hsub, Pi.sub_apply, hcu', hcv',
      PeriodicSobolev.toL2_apply, PeriodicSobolev.val_toLower, PeriodicSobolev.val_sub,
      huv, Pi.sub_apply, hau, hav]; ring
  have hsq_pt : ∀ᵐ x ∂(periodicBoxMeasure 1 L),
      ((a : UnitAddTorus (Fin 1) → ℝ) x) ^ 2 ≤
      M ^ 2 * ((b : UnitAddTorus (Fin 1) → ℝ) x) ^ 2 := by
    filter_upwards [hae] with x hx; rw [hx, mul_pow]
    have hq : |contRepOfH1 L u x ^ 2 + contRepOfH1 L u x * contRepOfH1 L v x +
        contRepOfH1 L v x ^ 2| ≤ M := by
      have ha1 := abs_add_le (contRepOfH1 L u x ^ 2 + contRepOfH1 L u x * contRepOfH1 L v x)
        (contRepOfH1 L v x ^ 2)
      have ha2 := abs_add_le (contRepOfH1 L u x ^ 2) (contRepOfH1 L u x * contRepOfH1 L v x)
      rw [abs_pow] at ha1; rw [abs_pow, abs_mul] at ha2
      have hu_bd := (contRepOfH1_ae_eq_and_bound u).2 x
      have hv_bd := (contRepOfH1_ae_eq_and_bound v).2 x
      have hCu : 0 ≤ C * ‖u‖ := mul_nonneg hC (norm_nonneg u)
      have h3 : |contRepOfH1 L u x| ^ 2 + |contRepOfH1 L u x| * |contRepOfH1 L v x| +
          |contRepOfH1 L v x| ^ 2 ≤ (C * ‖u‖) ^ 2 + (C * ‖u‖) * (C * ‖v‖) + (C * ‖v‖) ^ 2 := by
        gcongr
      dsimp only [M]; linarith [show (C * ‖u‖) ^ 2 + (C * ‖u‖) * (C * ‖v‖) + (C * ‖v‖) ^ 2 =
        C ^ 2 * (‖u‖ ^ 2 + ‖u‖ * ‖v‖ + ‖v‖ ^ 2) by ring]
    exact mul_le_mul_of_nonneg_right ((sq_abs _).symm.trans_le
      ((sq_le_sq₀ (abs_nonneg _) hM0).2 hq)) (sq_nonneg _)
  have hsq_norm : ‖a‖ ^ 2 ≤ (M * ‖b‖) ^ 2 := by
    rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      L2.inner_def, L2.inner_def, ← integral_const_mul]
    simpa [RCLike.inner_apply, conj_trivial, sq] using integral_mono_ae
      (by simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp a).integrable_sq)
      (by simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp b).integrable_sq.const_mul (M ^ 2))
      hsq_pt
  nlinarith [norm_nonneg a, mul_nonneg hM0 (norm_nonneg b)]

/-- Zero-mean projection of the cubic nonlinearity
$\phi^3 - \frac{1}{L}\int_0^L \phi^3\,dx$ in $L^2_{\mathrm{per}, m}([0, L])$ for
$\phi \in H^1_{\mathrm{per}, m}([0, L])$ (`\eqref{CPKG3}`, line 256). -/
def cubicFluctL2M (L : ℝ) [Fact (0 < L)] (φ : HPerM L 1) : L2PerM L :=
  periodicFluctProjHPerM L 0 (cubeH1ToL2 L φ.1)

/-- Pairing of `cubicFluctL2M L u` against a zero-mean test function $p \in H^1_{\mathrm{per}, m}$
drops the spatial mean projection. -/
theorem l2Inner_cubicFluctL2M_eq {L : ℝ} [Fact (0 < L)] (u p : HPerM L 1) :
    l2Inner L (cubicFluctL2M L u).1 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) p.1) =
      ∫ x, ((u.1.val : UnitAddTorus (Fin 1) → ℝ) x) ^ 3 *
        (p.1.val : UnitAddTorus (Fin 1) → ℝ) x ∂(periodicBoxMeasure 1 L) := by
  rw [l2Inner_def, cubicFluctL2M, coe_periodicFluctProjHPerM, ← inner_L2Per_eq_inner_toL2,
    inner_periodicFluctProj_eq_of_zeroMean (cubeH1ToL2 L u.1)
      (by rw [PeriodicSobolev.toL2_toLower]; exact (mem_periodicZeroMeanSubspace_iff p.1).1 p.2),
    inner_L2Per_eq_inner_toL2, PeriodicSobolev.toL2_apply, PeriodicSobolev.toL2_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [cubeH1ToL2_ae_eq u.1] with x hx
  rw [hx, PeriodicSobolev.val_toLower, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Local Lipschitz bound for `cubicFluctL2M L` with respect to the $L^2$ difference norm. -/
theorem norm_cubicFluctL2M_sub_le {L : ℝ} [Fact (0 < L)] (u v : HPerM L 1) :
    ‖cubicFluctL2M L u - cubicFluctL2M L v‖ ≤
      (sobolevH1LInfConst L) ^ 2 * (‖u‖ ^ 2 + ‖u‖ * ‖v‖ + ‖v‖ ^ 2) *
        ‖PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (u.1 - v.1))‖ := by
  change ‖(cubicFluctL2M L u - cubicFluctL2M L v).1‖ ≤ _
  have hsub : (cubicFluctL2M L u - cubicFluctL2M L v).1 =
      periodicFluctProj 1 L 0 (cubeH1ToL2 L u.1 - cubeH1ToL2 L v.1) := by
    rw [AddSubgroupClass.coe_sub, cubicFluctL2M, cubicFluctL2M, coe_periodicFluctProjHPerM,
      coe_periodicFluctProjHPerM, map_sub]
  rw [hsub]
  exact (norm_periodicFluctProj_le _).trans (norm_cubeH1ToL2_sub_le u.1 v.1)

/-- Continuity of `cubicFluctL2M L` on $H^1_{\mathrm{per}, m}([0, L])$. -/
theorem continuous_cubicFluctL2M (L : ℝ) [Fact (0 < L)] :
    Continuous (cubicFluctL2M L) := by
  rw [Metric.continuous_iff]; intro u ε hε
  let C := sobolevH1LInfConst L
  let K : ℝ := C ^ 2 * ((‖u‖ + 1) ^ 2 + (‖u‖ + 1) * ‖u‖ + ‖u‖ ^ 2) + 1
  have hK : 0 < K := by positivity
  refine ⟨min 1 (ε / K), lt_min zero_lt_one (div_pos hε hK), fun v hv ↦ ?_⟩
  rw [dist_eq_norm] at hv ⊢
  have hv1 : ‖v - u‖ < 1 := lt_of_lt_of_le hv (min_le_left _ _)
  have hv_norm : ‖v‖ ≤ ‖u‖ + 1 :=
    (show ‖v‖ = ‖(v - u) + u‖ by abel_nf).trans_le ((norm_add_le _ _).trans (by linarith))
  have hL2 : ‖PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (v.1 - u.1))‖ ≤
      ‖v - u‖ := by rw [norm_toL2_eq_norm_L2Per]; exact norm_toLower_apply_le _ _
  have hcoeff : C ^ 2 * (‖v‖ ^ 2 + ‖v‖ * ‖u‖ + ‖u‖ ^ 2) ≤ K := by
    dsimp only [K]
    have h1 : ‖v‖ ^ 2 + ‖v‖ * ‖u‖ + ‖u‖ ^ 2 ≤
        (‖u‖ + 1) ^ 2 + (‖u‖ + 1) * ‖u‖ + ‖u‖ ^ 2 := by nlinarith [norm_nonneg v, norm_nonneg u]
    nlinarith [sq_nonneg C]
  calc ‖cubicFluctL2M L v - cubicFluctL2M L u‖
      ≤ C ^ 2 * (‖v‖ ^ 2 + ‖v‖ * ‖u‖ + ‖u‖ ^ 2) *
          ‖PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (v.1 - u.1))‖ :=
        norm_cubicFluctL2M_sub_le v u
    _ ≤ K * ‖v - u‖ := mul_le_mul hcoeff hL2 (norm_nonneg _) hK.le
    _ < K * (ε / K) := mul_lt_mul_of_pos_left (lt_of_lt_of_le hv (min_le_right _ _)) hK
    _ = ε := mul_div_cancel₀ ε hK.ne'

/-- Canonical continuous embedding $H^3_{\mathrm{per}, m} \times H^2_{\mathrm{per}, m}
\hookrightarrow X = H^2_{\mathrm{per}, m} \times L^2_{\mathrm{per}, m}$. -/
def embedStrongState (L : ℝ) [Fact (0 < L)] (W : HPerM L 3 × HPerM L 2) : PhaseSpace L :=
  (toLowerHPerM (by omega : 2 ≤ 3) W.1, toLowerHPerM (by omega : 0 ≤ 2) W.2)

/-- Definitional unfolding of `embedStrongState`. -/
theorem embedStrongState_def (L : ℝ) [Fact (0 < L)] (W : HPerM L 3 × HPerM L 2) :
    embedStrongState L W =
      (toLowerHPerM (by omega : 2 ≤ 3) W.1, toLowerHPerM (by omega : 0 ≤ 2) W.2) := by
  simp only [embedStrongState]

/-- Canonical continuous embedding $H^3_{\mathrm{per}, m} \times H^2_{\mathrm{per}, m}
\hookrightarrow Y = H^1_{\mathrm{per}, m} \times L^2_{\mathrm{per}, m}$. -/
def strongToEnergyState (L : ℝ) [Fact (0 < L)] (W : HPerM L 3 × HPerM L 2) : EnergySpace L :=
  (toLowerHPerM (by omega : 1 ≤ 3) W.1, toLowerHPerM (by omega : 0 ≤ 2) W.2)

/-- Definitional unfolding of `strongToEnergyState`. -/
theorem strongToEnergyState_def (L : ℝ) [Fact (0 < L)] (W : HPerM L 3 × HPerM L 2) :
    strongToEnergyState L W =
      (toLowerHPerM (by omega : 1 ≤ 3) W.1, toLowerHPerM (by omega : 0 ≤ 2) W.2) := by
  simp only [strongToEnergyState]

/-- Strong solution of the zero-mean projected Cauchy problem `\eqref{CPKG3}` on
$[0, t_{\max})$ in $C([0, t_{\max}), H^3_{\mathrm{per}, m} \times H^2_{\mathrm{per}, m}) \cap
C^1([0, t_{\max}), H^2_{\mathrm{per}, m} \times L^2_{\mathrm{per}, m})$
(Theorem 1.2, `\label{lwpthm}`, lines 264–268). -/
def IsStrongSolutionCPKG3 (L : ℝ) [Fact (0 < L)] (W₀ : HPerM L 3 × HPerM L 2) (t_max : ℝ)
    (W : ℝ → HPerM L 3 × HPerM L 2) : Prop :=
  0 < t_max ∧
  ContinuousOn W (Set.Ico 0 t_max) ∧
  DifferentiableOn ℝ (fun s ↦ embedStrongState L (W s)) (Set.Ico 0 t_max) ∧
  ContinuousOn (derivWithin (fun s ↦ embedStrongState L (W s)) (Set.Ico 0 t_max))
    (Set.Ico 0 t_max) ∧
  DifferentiableOn ℝ (fun s ↦ toLowerHPerM (by omega : 0 ≤ 1) (dxZeroMeanCLM L 1 (W s).2))
    (Set.Ico 0 t_max) ∧
  W 0 = W₀ ∧
  ∀ t ∈ Set.Ico 0 t_max,
    HasDerivWithinAt (fun s ↦ embedStrongState L (W s))
      ((W t).2,
        dxZeroMeanCLM L 0 (dxZeroMeanCLM L 1 (toLowerHPerM (by omega : 2 ≤ 3) (W t).1)) +
          toLowerHPerM (by omega : 0 ≤ 3) (W t).1 -
          cubicFluctL2M L (toLowerHPerM (by omega : 1 ≤ 3) (W t).1))
      (Set.Ico 0 t_max) t

private theorem cubicFluctL2M_eq_nonlinearQ_snd {L : ℝ} [Fact (0 < L)] (φ3 : HPerM L 3) :
    let φ2 : HPerM L 2 := toLowerHPerM (by omega : 2 ≤ 3) φ3
    let φ1 : HPerM L 1 := toLowerHPerM (by omega : 1 ≤ 3) φ3
    dxInvCLM L 0 (nonlinearQ L (φ2, (0 : L2PerM L))).2 =
      toLowerHPerM (by omega : 1 ≤ 3) φ3 -
        periodicFluctProjHPerM L 1 (mulH1 φ1.1 (mulH1 φ1.1 φ1.1)) := by
  intro φ2 φ1
  have h1 : PeriodicSobolev.toLower (by omega : 1 ≤ 2) φ2.1 = φ1.1 := by
    apply PeriodicSobolev.ext; rw [PeriodicSobolev.val_toLower, val_toLowerHPerM, val_toLowerHPerM]
  have hrhs : (nonlinearQ L (φ2, (0 : L2PerM L))).2 =
      dxZeroMeanCLM L 0 (φ1 - periodicFluctProjHPerM L 1 (mulH1 φ1.1 (mulH1 φ1.1 φ1.1))) := by
    ext1; apply PeriodicSobolev.ext
    have hq : ((nonlinearQ L (φ2, (0 : L2PerM L))).2 : L2Per L) =
        dxCLM L 0 (φ1.1 - mulH1 φ1.1 (mulH1 φ1.1 φ1.1)) := by
      rw [nonlinearQ_def]; dsimp only; rw [h1]
    have hfluct : (φ1 - periodicFluctProjHPerM L 1 (mulH1 φ1.1 (mulH1 φ1.1 φ1.1))).1 =
        periodicFluctProj 1 L 1 (φ1.1 - mulH1 φ1.1 (mulH1 φ1.1 φ1.1)) := by
      rw [AddSubgroupClass.coe_sub, coe_periodicFluctProjHPerM, map_sub,
        periodicFluctProj_eq_self_of_zeroMean ((mem_periodicZeroMeanSubspace_iff φ1.1).1 φ1.2)]
    rw [hq, coe_dxZeroMeanCLM, hfluct]
    refine eq_of_torusCoeff_eq_periodic Fact.out (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [torusCosCoeff_dxCLM, torusCosCoeff_dxCLM, torusSinCoeff_periodicFluctProj]
      by_cases hk : k = 0 <;> simp [hk]
    · rw [torusSinCoeff_dxCLM, torusSinCoeff_dxCLM, torusCosCoeff_periodicFluctProj]
      by_cases hk : k = 0 <;> simp [hk]
  rw [hrhs, dxInvCLM_dxZeroMeanCLM]

private theorem toLower_cubicFluctH1_eq {L : ℝ} [Fact (0 < L)] (φ1 : HPerM L 1) :
    toLowerHPerM (by omega : 0 ≤ 1) (periodicFluctProjHPerM L 1 (mulH1 φ1.1 (mulH1 φ1.1 φ1.1))) =
      cubicFluctL2M L φ1 := by
  have hae : ((mulH1 φ1.1 (mulH1 φ1.1 φ1.1)).val : UnitAddTorus (Fin 1) → ℝ) =ᵐ[
      periodicBoxMeasure 1 L] ((cubeH1ToL2 L φ1.1).val : UnitAddTorus (Fin 1) → ℝ) := by
    filter_upwards [mulH1_ae_eq φ1.1 (mulH1 φ1.1 φ1.1), mulH1_ae_eq φ1.1 φ1.1,
      cubeH1ToL2_ae_eq φ1.1] with x h1' h2' h3'
    rw [h1', h2', h3']; ring
  refine hperM_coeff_eq (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [coe_toLowerHPerM, coe_periodicFluctProjHPerM, cubicFluctL2M, coe_periodicFluctProjHPerM,
      PeriodicSobolev.val_toLower, torusCosCoeff_periodicFluctProj, torusCosCoeff_periodicFluctProj]
    by_cases hk : k = 0 <;>
      simp [hk, torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff Fact.out).1 hae) k]
  · rw [coe_toLowerHPerM, coe_periodicFluctProjHPerM, cubicFluctL2M, coe_periodicFluctProjHPerM,
      PeriodicSobolev.val_toLower, torusSinCoeff_periodicFluctProj, torusSinCoeff_periodicFluctProj]
    by_cases hk : k = 0 <;>
      simp [hk, torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff Fact.out).1 hae) k]

private def hPerMOfMem {L : ℝ} [Fact (0 < L)] {m₀ m₁ : ℕ} (u : HPerM L m₀)
    (hm : MemPeriodicSobolev L m₁ u.1.val) : HPerM L m₁ :=
  ⟨⟨u.1.val, hm⟩, by
    rw [mem_periodicZeroMeanSubspace_iff, isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply]
    have h0 := (mem_periodicZeroMeanSubspace_iff u.1).1 u.2
    rwa [isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply] at h0⟩

private theorem isStrongSolutionCPKG3_of_CPKG2 {L : ℝ} [Fact (0 < L)]
    (W₀ : HPerM L 3 × HPerM L 2) {t_max : ℝ} {U : ℝ → PhaseSpace L}
    (hU : IsStrongSolutionCPKG2 L (W₀.1, dxZeroMeanCLM L 1 W₀.2) t_max U) :
    ∃ W : ℝ → HPerM L 3 × HPerM L 2, IsStrongSolutionCPKG3 L W₀ t_max W ∧
      ∀ t ∈ Set.Ico 0 t_max,
        U t = (toLowerHPerM (by omega : 2 ≤ 3) (W t).1,
          toLowerHPerM (by omega : 0 ≤ 1) (dxZeroMeanCLM L 1 (W t).2)) := by
  classical
  let A := semigroupGeneratorA L
  let dU : ℝ → PhaseSpace L := derivWithin U (Set.Ico 0 t_max)
  have hdU_eq : ∀ t ∈ Set.Ico 0 t_max, ∃ hUt : U t ∈ A.domain,
      dU t = A ⟨U t, hUt⟩ + nonlinearQ L (U t) := fun t ht ↦ by
    obtain ⟨hUt, hderiv⟩ := hU.2.2.2.2.2 t ht
    exact ⟨hUt, hderiv.derivWithin (uniqueDiffOn_Ico 0 t_max t ht)⟩
  let φ3 : ℝ → HPerM L 3 := fun t ↦ if ht : t ∈ Set.Ico 0 t_max then
    hPerMOfMem (U t).1 ((mem_semigroupGeneratorA_domain_iff (U t)).1 (hdU_eq t ht).choose).1
    else W₀.1
  let ψ1_of : ℝ → HPerM L 1 := fun t ↦ if ht : t ∈ Set.Ico 0 t_max then
    hPerMOfMem (U t).2 ((mem_semigroupGeneratorA_domain_iff (U t)).1 (hdU_eq t ht).choose).2
    else dxZeroMeanCLM L 1 W₀.2
  let W : ℝ → HPerM L 3 × HPerM L 2 := fun t ↦ (φ3 t, dxInvCLM L 1 (ψ1_of t))
  have hU_rel : ∀ t ∈ Set.Ico 0 t_max,
      U t = (toLowerHPerM (by omega : 2 ≤ 3) (W t).1,
        toLowerHPerM (by omega : 0 ≤ 1) (dxZeroMeanCLM L 1 (W t).2)) := fun t ht ↦
    Prod.ext (hperM_eq (by rw [val_toLowerHPerM]; simp only [W, φ3, ht, ↓reduceDIte]; rfl))
      (hperM_eq (by
        change (U t).2.1.val =
          (toLowerHPerM (by omega : 0 ≤ 1) (dxZeroMeanCLM L 1 (dxInvCLM L 1 (ψ1_of t)))).1.val
        rw [dxZeroMeanCLM_dxInvCLM, val_toLowerHPerM]; simp only [ψ1_of, ht, ↓reduceDIte]; rfl))
  have hdU_explicit : ∀ t ∈ Set.Ico 0 t_max, dU t = ((W t).2,
      dxZeroMeanCLM L 0 (dxZeroMeanCLM L 1 (dxZeroMeanCLM L 2 (W t).1)) +
        (nonlinearQ L (U t)).2) := fun t ht ↦ by
    obtain ⟨hUt, heq⟩ := hdU_eq t ht
    have hf := congrArg (fun x : PhaseSpace L ↦ x.1.1.val) (hU_rel t ht)
    have hs := congrArg (fun x : PhaseSpace L ↦ x.2.1.val) (hU_rel t ht)
    rw [val_toLowerHPerM] at hf hs
    have hA := semigroupGeneratorA_apply ⟨U t, hUt⟩ (W t).1 (dxZeroMeanCLM L 1 (W t).2)
      hf.symm hs.symm
    rw [heq, hA]; ext1
    · change dxInvCLM L 1 (dxZeroMeanCLM L 1 (W t).2) + (nonlinearQ L (U t)).1 = (W t).2
      rw [dxInvCLM_dxZeroMeanCLM, (by rw [nonlinearQ_def] : (nonlinearQ L (U t)).1 = 0), add_zero]
    · rfl
  have hv2_cont : ContinuousOn (fun t ↦ (W t).2) (Set.Ico 0 t_max) :=
    (continuous_fst.comp_continuousOn hU.2.2.2.1).congr fun t ht ↦ by
      change (W t).2 = (dU t).1; rw [hdU_explicit t ht]
  have hφ3_cont : ContinuousOn φ3 (Set.Ico 0 t_max) := by
    have hsub := ((continuous_snd.comp_continuousOn hU.2.2.2.1).sub
      (continuous_snd.comp_continuousOn ((continuous_nonlinearQ L).comp_continuousOn hU.2.1))).congr
      fun t ht ↦ by
        change dxZeroMeanCLM L 0 (dxZeroMeanCLM L 1 (dxZeroMeanCLM L 2 (W t).1)) =
          (dU t).2 - (nonlinearQ L (U t)).2
        rw [hdU_explicit t ht]; dsimp only; abel
    exact ((dxInvCLM L 2 ∘L dxInvCLM L 1 ∘L dxInvCLM L 0).continuous.comp_continuousOn hsub).congr
      fun t _ ↦ by simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
        dxInvCLM_dxZeroMeanCLM]; rfl
  let embL : PhaseSpace L →L[ℝ] PhaseSpace L :=
    ContinuousLinearMap.id ℝ (HPerM L 2) |>.prodMap
      (toLowerHPerM (by omega : 0 ≤ 1) ∘L dxInvCLM L 0)
  have hemb_eq : Set.EqOn (fun s ↦ embedStrongState L (W s)) (fun s ↦ embL (U s))
      (Set.Ico 0 t_max) := fun s hs ↦ by
    have hUs := hU_rel s hs; ext1
    · change toLowerHPerM (by omega : 2 ≤ 3) (W s).1 = (U s).1; rw [hUs]
    · change toLowerHPerM (by omega : 0 ≤ 2) (W s).2 =
        toLowerHPerM (by omega : 0 ≤ 1) (dxInvCLM L 0 (U s).2)
      rw [hUs, toLowerHPerM_dxZeroMeanCLM_comm, dxInvCLM_dxZeroMeanCLM]
      exact hperM_eq (by rw [val_toLowerHPerM, val_toLowerHPerM, val_toLowerHPerM])
  have hW0 : W 0 = W₀ := by
    have hU0 := hU_rel 0 (left_mem_Ico.mpr hU.1)
    rw [hU.2.2.2.2.1, domainToPhase_def] at hU0
    have hf := congrArg (fun x : PhaseSpace L ↦ x.1.1.val) hU0
    have hs := congrArg (fun x : PhaseSpace L ↦ x.2.1.val) hU0
    rw [val_toLowerHPerM, val_toLowerHPerM] at hf hs
    have hdx : dxZeroMeanCLM L 1 (W 0).2 = dxZeroMeanCLM L 1 W₀.2 := hperM_eq hs.symm
    exact Prod.ext (hperM_eq hf.symm) ((dxInvCLM_dxZeroMeanCLM (W 0).2).symm.trans
      ((congrArg (dxInvCLM L 1) hdx).trans (dxInvCLM_dxZeroMeanCLM W₀.2)))
  have hderiv_all : ∀ t ∈ Set.Ico 0 t_max,
      HasDerivWithinAt (fun s ↦ embedStrongState L (W s)) ((W t).2,
        dxZeroMeanCLM L 0 (dxZeroMeanCLM L 1 (toLowerHPerM (by omega : 2 ≤ 3) (W t).1)) +
          toLowerHPerM (by omega : 0 ≤ 3) (W t).1 -
          cubicFluctL2M L (toLowerHPerM (by omega : 1 ≤ 3) (W t).1)) (Set.Ico 0 t_max) t := by
    intro t ht; obtain ⟨_, hdU_t⟩ := hU.2.2.2.2.2 t ht
    have hdU_t' : HasDerivWithinAt U (dU t) (Set.Ico 0 t_max) t := by
      dsimp only [dU]; rw [hdU_t.derivWithin (uniqueDiffOn_Ico 0 t_max t ht)]; exact hdU_t
    convert (embL.hasFDerivAt.comp_hasDerivWithinAt t hdU_t').congr hemb_eq (hemb_eq ht) using 1
    rw [hdU_explicit t ht]; refine Prod.ext rfl (Eq.symm ?_)
    change toLowerHPerM (by omega : 0 ≤ 1)
        (dxInvCLM L 0 (dxZeroMeanCLM L 0 (dxZeroMeanCLM L 1 (dxZeroMeanCLM L 2 (W t).1)) +
          (nonlinearQ L (U t)).2)) =
      dxZeroMeanCLM L 0 (dxZeroMeanCLM L 1 (toLowerHPerM (by omega : 2 ≤ 3) (W t).1)) +
        toLowerHPerM (by omega : 0 ≤ 3) (W t).1 -
        cubicFluctL2M L (toLowerHPerM (by omega : 1 ≤ 3) (W t).1)
    have hQ_eq : (nonlinearQ L (U t)).2 =
        (nonlinearQ L (toLowerHPerM (by omega : 2 ≤ 3) (W t).1, (0 : L2PerM L))).2 := by
      rw [nonlinearQ_def, nonlinearQ_def]; dsimp only; rw [hU_rel t ht]
    rw [map_add, map_add, dxInvCLM_dxZeroMeanCLM, hQ_eq, cubicFluctL2M_eq_nonlinearQ_snd (W t).1,
      (toLowerHPerM (by omega : 0 ≤ 1)).map_sub, toLower_cubicFluctH1_eq]
    have hterm1 :
        toLowerHPerM (by omega : 0 ≤ 1) (dxZeroMeanCLM L 1 (dxZeroMeanCLM L 2 (W t).1)) =
        dxZeroMeanCLM L 0 (dxZeroMeanCLM L 1 (toLowerHPerM (by omega : 2 ≤ 3) (W t).1)) :=
      hperM_coeff_eq (fun k ↦ by simp) (fun k ↦ by simp)
    have hterm2 : toLowerHPerM (by omega : 0 ≤ 1) (toLowerHPerM (by omega : 1 ≤ 3) (W t).1) =
        toLowerHPerM (by omega : 0 ≤ 3) (W t).1 :=
      hperM_eq (by rw [val_toLowerHPerM, val_toLowerHPerM, val_toLowerHPerM])
    rw [hterm1, hterm2, add_sub_assoc]
  have hpsi_diff : DifferentiableOn ℝ
      (fun s ↦ toLowerHPerM (by omega : 0 ≤ 1) (dxZeroMeanCLM L 1 (W s).2)) (Set.Ico 0 t_max) :=
    ((ContinuousLinearMap.snd ℝ (HPerM L 2) (L2PerM L)).differentiable.comp_differentiableOn
      hU.2.2.1).congr fun s hs ↦ by
        dsimp only [Function.comp_apply, ContinuousLinearMap.coe_snd']; rw [hU_rel s hs]
  refine ⟨W, ⟨hU.1, hφ3_cont.prodMk hv2_cont,
    fun t ht ↦ (hderiv_all t ht).differentiableWithinAt, ?_, hpsi_diff, hW0, hderiv_all⟩, hU_rel⟩
  have hcont_rhs : ContinuousOn (fun t ↦ ((W t).2,
      dxZeroMeanCLM L 0 (dxZeroMeanCLM L 1 (toLowerHPerM (by omega : 2 ≤ 3) (W t).1)) +
        toLowerHPerM (by omega : 0 ≤ 3) (W t).1 -
        cubicFluctL2M L (toLowerHPerM (by omega : 1 ≤ 3) (W t).1))) (Set.Ico 0 t_max) :=
    hv2_cont.prodMk ((((dxZeroMeanCLM L 0 ∘L dxZeroMeanCLM L 1 ∘L
      toLowerHPerM (by omega : 2 ≤ 3)).continuous.comp_continuousOn hφ3_cont).add
        ((toLowerHPerM (by omega : 0 ≤ 3)).continuous.comp_continuousOn hφ3_cont)).sub
      ((continuous_cubicFluctL2M L).comp_continuousOn
        ((toLowerHPerM (by omega : 1 ≤ 3)).continuous.comp_continuousOn hφ3_cont)))
  exact hcont_rhs.congr fun t ht ↦ (hderiv_all t ht).derivWithin (uniqueDiffOn_Ico 0 t_max t ht)

private theorem isStrongSolutionCPKG2_of_CPKG3 {L : ℝ} [Fact (0 < L)]
    {W₀ : HPerM L 3 × HPerM L 2} {t_max : ℝ} {W : ℝ → HPerM L 3 × HPerM L 2}
    (hW : IsStrongSolutionCPKG3 L W₀ t_max W) :
    IsStrongSolutionCPKG2 L (W₀.1, dxZeroMeanCLM L 1 W₀.2) t_max
      (fun t ↦ (toLowerHPerM (by omega : 2 ≤ 3) (W t).1,
        toLowerHPerM (by omega : 0 ≤ 1) (dxZeroMeanCLM L 1 (W t).2))) := by
  let U : ℝ → PhaseSpace L := fun t ↦
    (toLowerHPerM (by omega : 2 ≤ 3) (W t).1,
      toLowerHPerM (by omega : 0 ≤ 1) (dxZeroMeanCLM L 1 (W t).2))
  have hU_cont : ContinuousOn U (Set.Ico 0 t_max) :=
    ((toLowerHPerM (by omega : 2 ≤ 3)).continuous.comp_continuousOn
      (continuous_fst.comp_continuousOn hW.2.1)).prodMk
      ((toLowerHPerM (by omega : 0 ≤ 1) ∘L dxZeroMeanCLM L 1).continuous.comp_continuousOn
        (continuous_snd.comp_continuousOn hW.2.1))
  have hU0 : U 0 = domainToPhase L (W₀.1, dxZeroMeanCLM L 1 W₀.2) := by
    dsimp only [U]; rw [hW.2.2.2.2.2.1, domainToPhase_def]
  have hUt_dom : ∀ t, U t ∈ (semigroupGeneratorA L).domain := fun t ↦ by
    rw [mem_semigroupGeneratorA_domain_iff]
    exact ⟨by change MemPeriodicSobolev L 3 (toLowerHPerM _ (W t).1).1.val
              rw [val_toLowerHPerM]; exact (W t).1.1.mem,
      by change MemPeriodicSobolev L 1 (toLowerHPerM _ (dxZeroMeanCLM L 1 (W t).2)).1.val
         rw [val_toLowerHPerM]; exact (dxZeroMeanCLM L 1 (W t).2).1.mem⟩
  have hrhs_eq : ∀ t, semigroupGeneratorA L ⟨U t, hUt_dom t⟩ + nonlinearQ L (U t) = ((W t).2,
      dxZeroMeanCLM L 0 (dxZeroMeanCLM L 1 (dxZeroMeanCLM L 2 (W t).1)) +
        (nonlinearQ L (U t)).2) := fun t ↦ by
    have hA := semigroupGeneratorA_apply ⟨U t, hUt_dom t⟩ (W t).1 (dxZeroMeanCLM L 1 (W t).2)
      (by change _ = (toLowerHPerM _ (W t).1).1.val; rw [val_toLowerHPerM])
      (by change _ = (toLowerHPerM _ (dxZeroMeanCLM L 1 (W t).2)).1.val; rw [val_toLowerHPerM])
    have hQ1 : (nonlinearQ L (U t)).1 = 0 := by rw [nonlinearQ_def]
    rw [hA]; refine Prod.ext ?_ rfl
    change dxInvCLM L 1 (dxZeroMeanCLM L 1 (W t).2) + (nonlinearQ L (U t)).1 = (W t).2
    rw [dxInvCLM_dxZeroMeanCLM, hQ1, add_zero]
  have hd_all : ∀ t ∈ Set.Ico 0 t_max, ∃ hUt : U t ∈ (semigroupGeneratorA L).domain,
      HasDerivWithinAt U (semigroupGeneratorA L ⟨U t, hUt⟩ + nonlinearQ L (U t))
        (Set.Ico 0 t_max) t := fun t ht ↦ by
    refine ⟨hUt_dom t, ?_⟩
    have hd1 : HasDerivWithinAt (fun s ↦ (U s).1) (W t).2 (Set.Ico 0 t_max) t :=
      (ContinuousLinearMap.fst ℝ (HPerM L 2) (L2PerM L)).hasFDerivAt.comp_hasDerivWithinAt t
        (hW.2.2.2.2.2.2 t ht)
    let u2' := derivWithin (fun s ↦ toLowerHPerM (by omega : 0 ≤ 1) (dxZeroMeanCLM L 1 (W s).2))
      (Set.Ico 0 t_max) t
    have hu2' : HasDerivWithinAt
        (fun s ↦ toLowerHPerM (by omega : 0 ≤ 1) (dxZeroMeanCLM L 1 (W s).2)) u2'
        (Set.Ico 0 t_max) t := (hW.2.2.2.2.1 t ht).hasDerivWithinAt
    have hd_snd := (ContinuousLinearMap.snd ℝ (HPerM L 2) (L2PerM L)).hasFDerivAt
      |>.comp_hasDerivWithinAt t (hW.2.2.2.2.2.2 t ht)
    let Linv : L2PerM L →L[ℝ] L2PerM L := toLowerHPerM (by omega : 0 ≤ 1) ∘L dxInvCLM L 0
    have hcomm : ∀ s, toLowerHPerM (by omega : 0 ≤ 2) (W s).2 = Linv (U s).2 := fun s ↦ by
      dsimp only [Linv, U, ContinuousLinearMap.comp_apply, Function.comp_apply]
      rw [toLowerHPerM_dxZeroMeanCLM_comm, dxInvCLM_dxZeroMeanCLM]
      exact hperM_eq (by rw [val_toLowerHPerM, val_toLowerHPerM, val_toLowerHPerM])
    have hud := uniqueDiffOn_Ico 0 t_max t ht
    have huniq : Linv u2' =
        dxZeroMeanCLM L 0 (dxZeroMeanCLM L 1 (toLowerHPerM (by omega : 2 ≤ 3) (W t).1)) +
          toLowerHPerM (by omega : 0 ≤ 3) (W t).1 -
          cubicFluctL2M L (toLowerHPerM (by omega : 1 ≤ 3) (W t).1) := by
      rw [← ((Linv.hasFDerivAt.comp_hasDerivWithinAt t hu2').congr (fun s _ ↦ hcomm s)
        (hcomm t)).derivWithin hud]; exact hd_snd.derivWithin hud
    let φ1 : HPerM L 1 := toLowerHPerM (by omega : 1 ≤ 3) (W t).1
    let q : HPerM L 1 := φ1 - periodicFluctProjHPerM L 1 (mulH1 φ1.1 (mulH1 φ1.1 φ1.1))
    have hdx_inv_eq : dxInvCLM L 0 u2' = dxZeroMeanCLM L 1 (dxZeroMeanCLM L 2 (W t).1) + q := by
      refine hperM_eq ?_
      have hv := congrArg (fun x : L2PerM L ↦ x.1.val) huniq
      dsimp only [Linv, ContinuousLinearMap.comp_apply, Function.comp_apply] at hv
      rw [val_toLowerHPerM] at hv
      have hfl := congrArg (fun x : L2PerM L ↦ x.1.val) (toLower_cubicFluctH1_eq φ1)
      rw [val_toLowerHPerM] at hfl
      have hsub1 : q.1.val =
          (toLowerHPerM (by omega : 0 ≤ 3) (W t).1 - cubicFluctL2M L φ1).1.val := by
        rw [AddSubgroupClass.coe_sub, AddSubgroupClass.coe_sub, PeriodicSobolev.val_sub,
          PeriodicSobolev.val_sub, hfl, val_toLowerHPerM, val_toLowerHPerM]
      rw [hv, AddSubgroupClass.coe_sub, Submodule.coe_add, Submodule.coe_add,
        PeriodicSobolev.val_sub, PeriodicSobolev.val_add, PeriodicSobolev.val_add, hsub1,
        AddSubgroupClass.coe_sub, PeriodicSobolev.val_sub, add_sub_assoc]
      congr 1
      exact eq_of_torusCoeff_eq_periodic Fact.out (fun k ↦ by simp) (fun k ↦ by simp)
    have hu2'_eq : u2' = dxZeroMeanCLM L 0 (dxZeroMeanCLM L 1 (dxZeroMeanCLM L 2 (W t).1)) +
        (nonlinearQ L (U t)).2 := by
      have h1 := congrArg (dxZeroMeanCLM L 0) hdx_inv_eq
      have h2 := congrArg (dxZeroMeanCLM L 0) (cubicFluctL2M_eq_nonlinearQ_snd (W t).1)
      rw [dxZeroMeanCLM_dxInvCLM, map_add] at h1
      rw [dxZeroMeanCLM_dxInvCLM] at h2
      have hQ : (nonlinearQ L (U t)).2 = dxZeroMeanCLM L 0 q := by
        rw [nonlinearQ_def] at h2 ⊢; exact h2
      rwa [← hQ] at h1
    rw [hrhs_eq t]; exact HasDerivWithinAt.prodMk hd1 (hu2'_eq ▸ hu2')
  refine ⟨hW.1, hU_cont, fun t ht ↦ (hd_all t ht).choose_spec.differentiableWithinAt,
    ?_, hU0, hd_all⟩
  have hcont_rhs : ContinuousOn (fun t ↦ ((W t).2,
      dxZeroMeanCLM L 0 (dxZeroMeanCLM L 1 (dxZeroMeanCLM L 2 (W t).1)) +
        (nonlinearQ L (U t)).2)) (Set.Ico 0 t_max) :=
    (continuous_snd.comp_continuousOn hW.2.1).prodMk
      (((dxZeroMeanCLM L 0 ∘L dxZeroMeanCLM L 1 ∘L dxZeroMeanCLM L 2).continuous.comp_continuousOn
        (continuous_fst.comp_continuousOn hW.2.1)).add
        (continuous_snd.comp_continuousOn ((continuous_nonlinearQ L).comp_continuousOn hU_cont)))
  exact hcont_rhs.congr fun t ht ↦ by
    obtain ⟨hUt, hdt⟩ := hd_all t ht
    rw [hdt.derivWithin (uniqueDiffOn_Ico 0 t_max t ht), hrhs_eq t]

/-- **Theorem 1.2 (`\label{lwpthm}`, lines 264–268, 439–453)**:
for every initial datum $(\phi_0, \phi_1) \in H^3_{\mathrm{per}, m} \times H^2_{\mathrm{per}, m}$,
there exist $t_{\max} > 0$ and a unique strong solution $(\phi, \phi_t)$ of the projected Cauchy
problem `\eqref{CPKG3}` on $[0, t_{\max})$. -/
theorem lwpthm (L : ℝ) [Fact (0 < L)] (W₀ : HPerM L 3 × HPerM L 2) :
    ∃ t_max > 0, ∃ W : ℝ → HPerM L 3 × HPerM L 2,
      IsStrongSolutionCPKG3 L W₀ t_max W ∧
      ∀ W' : ℝ → HPerM L 3 × HPerM L 2, IsStrongSolutionCPKG3 L W₀ t_max W' →
        Set.EqOn W W' (Set.Ico 0 t_max) := by
  obtain ⟨t_max, ht_max, U, hU, hU_uniq⟩ := lwpthm1 L (W₀.1, dxZeroMeanCLM L 1 W₀.2)
  obtain ⟨W, hW, _⟩ := isStrongSolutionCPKG3_of_CPKG2 W₀ hU
  refine ⟨t_max, ht_max, W, hW, fun W' hW' t ht ↦ ?_⟩
  have hsame := (hU_uniq _ (isStrongSolutionCPKG2_of_CPKG3 hW) ht).symm.trans
    (hU_uniq _ (isStrongSolutionCPKG2_of_CPKG3 hW') ht)
  have hf := congrArg (fun x : PhaseSpace L ↦ x.1.1.val) hsame
  have hs := congrArg (fun x : PhaseSpace L ↦ x.2.1.val) hsame
  rw [val_toLowerHPerM, val_toLowerHPerM] at hf hs
  have hdx : dxZeroMeanCLM L 1 (W t).2 = dxZeroMeanCLM L 1 (W' t).2 := hperM_eq hs
  exact Prod.ext (hperM_eq hf) ((dxInvCLM_dxZeroMeanCLM (W t).2).symm.trans
    ((congrArg (dxInvCLM L 1) hdx).trans (dxInvCLM_dxZeroMeanCLM (W' t).2)))

end TheoremLwp

/-! ### 2. Conservation Laws (Remark 2.3) and Global Strong Solutions (Remark 2.4) -/

section ConservationAndGlobal

/-- Scalar Grönwall inequality on `[0, T)` from `HasDerivWithinAt` within `Set.Ico 0 T`. -/
theorem gronwall_of_derivWithin_Ico {φ φ' : ℝ → ℝ} {K T : ℝ}
    (hφ_cont : ContinuousOn φ (Set.Ico 0 T)) (hφ0 : φ 0 ≤ 0)
    (hφ_deriv : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt φ (φ' t) (Set.Ico 0 T) t)
    (hφ'_bound : ∀ t ∈ Set.Ico 0 T, φ' t ≤ K * φ t) :
    ∀ t ∈ Set.Ico 0 T, φ t ≤ 0 := by
  intro t ht
  have hb_lt : t < T := ht.2
  have hgr := le_gronwallBound_of_liminf_deriv_right_le (f := φ) (f' := fun s ↦ K * φ s)
    (δ := 0) (K := K) (ε := 0) (a := 0) (b := t)
    (hφ_cont.mono fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 hb_lt⟩)
    (fun s hs r hr ↦ by
      have hsIco : s ∈ Set.Ico 0 T := ⟨hs.1, hs.2.trans hb_lt⟩
      have hsub_oo : Set.Ioo s T ⊆ Set.Ico 0 T :=
        fun z hz ↦ ⟨hs.1.trans hz.1.le, hz.2⟩
      have hderiv_right : HasDerivWithinAt φ (φ' s) (Set.Ioi s) s :=
        ((hφ_deriv s hsIco).mono hsub_oo).mono_of_mem_nhdsWithin (Ioo_mem_nhdsGT hsIco.2)
      rw [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_singleton_eq_self (by simp)] at hderiv_right
      exact Filter.Eventually.frequently
        (Filter.Eventually.mono (hderiv_right.eventually
          (Iio_mem_nhds (lt_of_le_of_lt (hφ'_bound s hsIco) hr)))
          fun (z : ℝ) hz ↦ by simpa [slope_def_field, div_eq_inv_mul] using hz))
    hφ0 (fun s _ ↦ le_of_eq (add_zero (K * φ s)).symm)
  simpa [gronwallBound_ε0_δ0] using hgr t (right_mem_Icc.mpr ht.1)

/-- Derivative within a set of the squared $L^2$ norm `‖PeriodicSobolev.toL2 (f r)‖ ^ 2`. -/
theorem norm_toL2_sq_derivWithin {L : ℝ} [Fact (0 < L)] {m : ℕ}
    {s : Set ℝ} {t : ℝ} {f : ℝ → HPer L m} {f' : HPer L m}
    (hf : HasDerivWithinAt f f' s t) :
    HasDerivWithinAt (fun r ↦ ‖PeriodicSobolev.toL2 (f r)‖ ^ 2)
      (2 * ⟪PeriodicSobolev.toL2 (f t), PeriodicSobolev.toL2 f'⟫_ℝ) s t := by
  have h1 := PeriodicSobolev.toL2.hasFDerivAt.comp_hasDerivWithinAt t hf
  have h2 := HasDerivWithinAt.inner ℝ h1 h1
  simpa [real_inner_self_eq_norm_sq, real_inner_comm, two_mul] using h2

/-- Derivative within a set of the $L^2$ pairing `l2Inner L (f r) (g r)`. -/
theorem l2Inner_derivWithin {L : ℝ} [Fact (0 < L)]
    {s : Set ℝ} {t : ℝ} {f g : ℝ → L2Per L} {f' g' : L2Per L}
    (hf : HasDerivWithinAt f f' s t) (hg : HasDerivWithinAt g g' s t) :
    HasDerivWithinAt (fun r ↦ l2Inner L (f r) (g r))
      (l2Inner L f' (g t) + l2Inner L (f t) g') s t := by
  have hf' := PeriodicSobolev.toL2.hasFDerivAt.comp_hasDerivWithinAt t hf
  have hg' := PeriodicSobolev.toL2.hasFDerivAt.comp_hasDerivWithinAt t hg
  have h1 := HasDerivWithinAt.inner ℝ hf' hg'
  simpa [l2Inner_def, real_inner_comm, add_comm] using h1

/-- Commutation of `dxCLM` with Sobolev inclusion $H^2_{\mathrm{per}} \hookrightarrow
H^1_{\mathrm{per}}$. -/
theorem dxCLM_toLower_one {L : ℝ} [hL : Fact (0 < L)] (u : HPer L 2) :
    dxCLM L 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 2) u) =
      PeriodicSobolev.toLower (by omega : 0 ≤ 1) (dxCLM L 1 u) := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · simp only [torusCosCoeff_dxCLM, PeriodicSobolev.val_toLower]
  · simp only [torusSinCoeff_dxCLM, PeriodicSobolev.val_toLower]

/-- Expression of `l4Integral L u` as the squared $L^2$ norm of `u * u` in `L2Per L`. -/
theorem l4Integral_eq_l2Inner_sq {L : ℝ} [Fact (0 < L)] (u : HPer L 1) :
    let u2 := mulH1L2CLM L u (PeriodicSobolev.toLower (by omega : 0 ≤ 1) u)
    l4Integral L u = l2Inner L u2 u2 := by
  intro u2
  rw [l4Integral_def, l2Inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  have hu2_ae : (u2.val : UnitAddTorus (Fin 1) → ℝ) =ᵐ[periodicBoxMeasure 1 L]
      fun x ↦ (u.val : UnitAddTorus (Fin 1) → ℝ) x * (u.val : UnitAddTorus (Fin 1) → ℝ) x := by
    dsimp only [u2]; rw [mulH1L2CLM_apply]
    filter_upwards [mulH1L2_ae_eq_val u (PeriodicSobolev.toLower (by omega : 0 ≤ 1) u)] with x hx
    rw [hx, PeriodicSobolev.val_toLower]
  filter_upwards [hu2_ae] with x hx
  rw [PeriodicSobolev.toL2_apply, hx, RCLike.inner_apply, conj_trivial]; ring

private theorem l4Integral_hasDerivWithinAt {L : ℝ} [Fact (0 < L)]
    {s : Set ℝ} {t : ℝ} {φ : ℝ → HPer L 1} {φ' : HPer L 1}
    (hφ : HasDerivWithinAt φ φ' s t) :
    HasDerivWithinAt (fun r ↦ l4Integral L (φ r))
      (4 * l2Inner L (cubeH1ToL2 L (φ t)) (PeriodicSobolev.toLower (by omega : 0 ≤ 1) φ')) s t := by
  let i01 : HPer L 1 →L[ℝ] L2Per L := PeriodicSobolev.toLower (by omega : 0 ≤ 1)
  have hsq : HasDerivWithinAt (fun r ↦ mulH1L2CLM L (φ r) (i01 (φ r)))
      ((2 : ℝ) • mulH1L2CLM L (φ t) (i01 φ')) s t := by
    have h1 := ((mulH1L2CLM L).isBoundedBilinearMap.hasFDerivAt
      (φ t, i01 (φ t))).comp_hasDerivWithinAt t
        (HasDerivWithinAt.prodMk hφ (i01.hasFDerivAt.comp_hasDerivWithinAt t hφ))
    have h2 : ((mulH1L2CLM L).isBoundedBilinearMap.deriv (φ t, i01 (φ t))) (φ', i01 φ') =
        (2 : ℝ) • mulH1L2CLM L (φ t) (i01 φ') := by
      rw [IsBoundedBilinearMap.deriv_apply]; dsimp only
      rw [mulH1L2CLM_comm_H1 φ' (φ t), two_smul]
    exact h2 ▸ h1
  have hd_l4 : HasDerivWithinAt (fun r ↦ l4Integral L (φ r)) _ s t :=
    (l2Inner_derivWithin hsq hsq).congr
      (fun r _ ↦ by dsimp only [i01]; exact l4Integral_eq_l2Inner_sq (φ r))
      (by dsimp only [i01]; exact l4Integral_eq_l2Inner_sq (φ t))
  have hderiv_eq : l2Inner L ((2 : ℝ) • mulH1L2CLM L (φ t) (i01 φ'))
        (mulH1L2CLM L (φ t) (i01 (φ t))) +
      l2Inner L (mulH1L2CLM L (φ t) (i01 (φ t))) ((2 : ℝ) • mulH1L2CLM L (φ t) (i01 φ')) =
      4 * l2Inner L (cubeH1ToL2 L (φ t)) (i01 φ') := by
    have hsym : l2Inner L ((2 : ℝ) • mulH1L2CLM L (φ t) (i01 φ'))
          (mulH1L2CLM L (φ t) (i01 (φ t))) +
        l2Inner L (mulH1L2CLM L (φ t) (i01 (φ t))) ((2 : ℝ) • mulH1L2CLM L (φ t) (i01 φ')) =
        4 * l2Inner L (mulH1L2CLM L (φ t) (i01 φ')) (mulH1L2CLM L (φ t) (i01 (φ t))) := by
      simp only [l2Inner_def, PeriodicSobolev.toL2.map_smul, real_inner_smul_left,
        real_inner_smul_right]
      rw [real_inner_comm (PeriodicSobolev.toL2 (mulH1L2CLM L (φ t) (i01 (φ t))))]; ring
    rw [hsym, l2Inner_def, l2Inner_def, L2.inner_def, L2.inner_def]; congr 1
    refine integral_congr_ae ?_
    filter_upwards [mulH1L2_ae_eq_val (φ t) (i01 φ'),
      mulH1L2_ae_eq_val (φ t) (i01 (φ t)), cubeH1ToL2_ae_eq (φ t)] with x h1 h2 hc
    rw [PeriodicSobolev.toL2_apply, PeriodicSobolev.toL2_apply, PeriodicSobolev.toL2_apply,
      PeriodicSobolev.toL2_apply, mulH1L2CLM_apply, mulH1L2CLM_apply, h1, h2, hc,
      PeriodicSobolev.val_toLower, PeriodicSobolev.val_toLower, RCLike.inner_apply,
      RCLike.inner_apply, conj_trivial, conj_trivial]; ring
  exact hderiv_eq ▸ hd_l4

private theorem inner_toL2_eq_cube_dx {L : ℝ} [Fact (0 < L)] {m : ℕ} (u : HPer L 1)
    (a : L2Per L) (b : HPer L m)
    (hab : ∀ᵐ x ∂(periodicBoxMeasure 1 L),
      (a.val : UnitAddTorus (Fin 1) → ℝ) x * (b.val : UnitAddTorus (Fin 1) → ℝ) x =
        ((u.val : UnitAddTorus (Fin 1) → ℝ) x) ^ 3 *
          ((dxCLM L 0 u).val : UnitAddTorus (Fin 1) → ℝ) x) :
    ⟪PeriodicSobolev.toL2 a, PeriodicSobolev.toL2 b⟫_ℝ =
      l2Inner L (cubeH1ToL2 L u) (dxCLM L 0 u) := by
  rw [l2Inner_def, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hab, cubeH1ToL2_ae_eq u] with x hx hc
  simp only [PeriodicSobolev.toL2_apply, RCLike.inner_apply, conj_trivial]
  rw [mul_comm ((b.val : UnitAddTorus (Fin 1) → ℝ) x), hx, hc, mul_comm]

private theorem l2Inner_cubeH1ToL2_dxCLM {L : ℝ} [Fact (0 < L)] (u : HPer L 1) :
    l2Inner L (cubeH1ToL2 L u) (dxCLM L 0 u) = 0 := by
  let I : ℝ := l2Inner L (cubeH1ToL2 L u) (dxCLM L 0 u)
  have hleib := inner_mulH1L2_dxCLM_leibniz u (mulH1 u u) u
  have hlhs : ⟪PeriodicSobolev.toL2 (mulH1L2 u (PeriodicSobolev.toLower (by omega : 0 ≤ 1)
      (mulH1 u u))), PeriodicSobolev.toL2 (dxCLM L 0 u)⟫_ℝ = I :=
    inner_toL2_eq_cube_dx u _ (dxCLM L 0 u) (by
      filter_upwards [mulH1L2_ae_eq_val u (PeriodicSobolev.toLower (by omega : 0 ≤ 1)
        (mulH1 u u)), mulH1_ae_eq u u] with x h1 h2
      rw [h1, PeriodicSobolev.val_toLower, h2]; ring)
  have hrhs1 : ⟪PeriodicSobolev.toL2 (mulH1L2 (mulH1 u u) (dxCLM L 0 u)),
      PeriodicSobolev.toL2 u⟫_ℝ = I :=
    inner_toL2_eq_cube_dx u _ u (by
      filter_upwards [mulH1L2_ae_eq_val (mulH1 u u) (dxCLM L 0 u), mulH1_ae_eq u u]
        with x h1 h2
      rw [h1, h2]; ring)
  have hrhs2 : ⟪PeriodicSobolev.toL2 (mulH1L2 u (dxCLM L 0 (mulH1 u u))),
      PeriodicSobolev.toL2 u⟫_ℝ = 2 * I := by
    rw [dxCLM_mulH1 u u, mulH1L2_add_right, PeriodicSobolev.toL2.map_add, inner_add_left]
    have hterm : ⟪PeriodicSobolev.toL2 (mulH1L2 u (mulH1L2 u (dxCLM L 0 u))),
        PeriodicSobolev.toL2 u⟫_ℝ = I :=
      inner_toL2_eq_cube_dx u _ u (by
        filter_upwards [mulH1L2_ae_eq_val u (mulH1L2 u (dxCLM L 0 u)),
          mulH1L2_ae_eq_val u (dxCLM L 0 u)] with x h1 h2
        rw [h1, h2]; ring)
    linarith
  rw [hlhs, PeriodicSobolev.toL2.map_add, inner_add_left, hrhs1, hrhs2] at hleib; linarith

/-- Vanishing of the cubic derivative pairing $\int_0^L u(x)^3 \partial_x u(x)\,dx = 0$
for $u \in H^1_{\mathrm{per}}([0, L])$. -/
theorem inner_dx_cube_eq_zero {L : ℝ} [Fact (0 < L)] (u : HPer L 1) :
    ∫ x, ((u.val : UnitAddTorus (Fin 1) → ℝ) x) ^ 3 *
      ((dxCLM L 0 u).val : UnitAddTorus (Fin 1) → ℝ) x ∂(periodicBoxMeasure 1 L) = 0 := by
  have h := l2Inner_cubeH1ToL2_dxCLM u
  rw [l2Inner_def, L2.inner_def] at h; rw [← h]; refine integral_congr_ae ?_
  filter_upwards [cubeH1ToL2_ae_eq u] with x hx
  rw [PeriodicSobolev.toL2_apply, PeriodicSobolev.toL2_apply, hx, RCLike.inner_apply,
    conj_trivial, mul_comm]

/-- Componentwise time derivatives of `strongToEnergyState L (W s)` for a strong solution `W`
of `\eqref{CPKG3}` on $[0, t_{\max})$. -/
theorem strongToEnergyState_hasDerivWithinAt {L : ℝ} [Fact (0 < L)]
    {W₀ : HPerM L 3 × HPerM L 2} {t_max : ℝ} {W : ℝ → HPerM L 3 × HPerM L 2}
    (hW : IsStrongSolutionCPKG3 L W₀ t_max W) {t : ℝ} (ht : t ∈ Set.Ico 0 t_max) :
    HasDerivWithinAt (fun r ↦ (strongToEnergyState L (W r)).1.1)
      (toLowerHPerM (by omega : 1 ≤ 2) (W t).2).1 (Set.Ico 0 t_max) t ∧
    HasDerivWithinAt (fun r ↦ (strongToEnergyState L (W r)).2.1)
      (dxZeroMeanCLM L 0 (dxZeroMeanCLM L 1 (toLowerHPerM (by omega : 2 ≤ 3) (W t).1)) +
        toLowerHPerM (by omega : 0 ≤ 3) (W t).1 -
        cubicFluctL2M L (toLowerHPerM (by omega : 1 ≤ 3) (W t).1)).1 (Set.Ico 0 t_max) t := by
  let P1 : PhaseSpace L →L[ℝ] HPer L 1 := (periodicZeroMeanSubspace 1 L 1).subtypeL ∘L
    toLowerHPerM (by omega : 1 ≤ 2) ∘L ContinuousLinearMap.fst ℝ (HPerM L 2) (L2PerM L)
  let P2 : PhaseSpace L →L[ℝ] L2Per L :=
    (periodicZeroMeanSubspace 1 L 0).subtypeL ∘L ContinuousLinearMap.snd ℝ (HPerM L 2) (L2PerM L)
  have hP1 : (fun r ↦ P1 (embedStrongState L (W r))) =
      fun r ↦ (strongToEnergyState L (W r)).1.1 := by
    funext r; apply PeriodicSobolev.ext
    change ((toLowerHPerM (by omega : 1 ≤ 2) (toLowerHPerM (by omega : 2 ≤ 3) (W r).1)).1).val =
      (toLowerHPerM (by omega : 1 ≤ 3) (W r).1).1.val
    rw [val_toLowerHPerM, val_toLowerHPerM, val_toLowerHPerM]
  have hP2 : (fun r ↦ P2 (embedStrongState L (W r))) =
      fun r ↦ (strongToEnergyState L (W r)).2.1 := rfl
  have hdt := hW.2.2.2.2.2.2 t ht
  exact ⟨hP1 ▸ (P1.hasFDerivAt.comp_hasDerivWithinAt t hdt),
    hP2 ▸ (P2.hasFDerivAt.comp_hasDerivWithinAt t hdt)⟩

private theorem strongState_identities {L : ℝ} [Fact (0 < L)] (W : HPerM L 3 × HPerM L 2) :
    let E := strongToEnergyState L W
    let φ_t : HPer L 1 := (toLowerHPerM (by omega : 1 ≤ 2) W.2).1
    let u1 : HPer L 1 := (dxZeroMeanCLM L 1 (toLowerHPerM (by omega : 2 ≤ 3) W.1)).1
    E.2.1 = PeriodicSobolev.toLower (by omega : 0 ≤ 1) φ_t ∧
      dxCLM L 0 E.1.1 = PeriodicSobolev.toLower (by omega : 0 ≤ 1) u1 ∧
      (toLowerHPerM (by omega : 0 ≤ 3) W.1).1 =
        PeriodicSobolev.toLower (by omega : 0 ≤ 1) E.1.1 := by
  refine ⟨?_, ?_, ?_⟩
  · apply PeriodicSobolev.ext; rw [PeriodicSobolev.val_toLower]
    exact (val_toLowerHPerM (by omega : 0 ≤ 2) W.2).trans
      (val_toLowerHPerM (by omega : 1 ≤ 2) W.2).symm
  · rw [coe_dxZeroMeanCLM, ← dxCLM_toLower_one]; congr 1
    apply PeriodicSobolev.ext; rw [PeriodicSobolev.val_toLower]
    exact (val_toLowerHPerM (by omega : 1 ≤ 3) W.1).trans
      (val_toLowerHPerM (by omega : 2 ≤ 3) W.1).symm
  · apply PeriodicSobolev.ext; rw [PeriodicSobolev.val_toLower, val_toLowerHPerM]
    exact (val_toLowerHPerM (by omega : 1 ≤ 3) W.1).symm

private theorem inner_toL2_dxCLM_self {L : ℝ} [Fact (0 < L)] (u : HPer L 1) :
    ⟪PeriodicSobolev.toL2 (dxCLM L 0 u), PeriodicSobolev.toL2 u⟫_ℝ = 0 := by
  have h := inner_toL2_dxCLM_skew u u
  rw [real_inner_comm]; rw [real_inner_comm] at h; linarith

/-- **Remark 2.3 (`\label{cqEF}`, lines 455–466)**:
every strong solution $(\phi, \phi_t)$ of `\eqref{CPKG3}` on $[0, t_{\max})$ conserves both the
energy functional $\mathcal{E}(\phi, \phi_t)$ and the momentum functional
$\mathcal{F}(\phi, \phi_t)$. -/
theorem cqEF {L : ℝ} [Fact (0 < L)] {W₀ : HPerM L 3 × HPerM L 2} {t_max : ℝ}
    {W : ℝ → HPerM L 3 × HPerM L 2} (hW : IsStrongSolutionCPKG3 L W₀ t_max W) :
    ∀ t ∈ Set.Ico 0 t_max,
      energyFunctional L ((strongToEnergyState L (W t)).1.1, (strongToEnergyState L (W t)).2.1) =
        energyFunctional L ((strongToEnergyState L W₀).1.1, (strongToEnergyState L W₀).2.1) ∧
      momentumFunctional L ((strongToEnergyState L (W t)).1.1, (strongToEnergyState L (W t)).2.1) =
        momentumFunctional L ((strongToEnergyState L W₀).1.1, (strongToEnergyState L W₀).2.1) := by
  let s : Set ℝ := Set.Ico 0 t_max
  let E : ℝ → ℝ := fun r ↦
    energyFunctional L ((strongToEnergyState L (W r)).1.1, (strongToEnergyState L (W r)).2.1)
  let F : ℝ → ℝ := fun r ↦
    momentumFunctional L ((strongToEnergyState L (W r)).1.1, (strongToEnergyState L (W r)).2.1)
  have hEF_deriv : ∀ t ∈ s, HasDerivWithinAt E 0 s t ∧ HasDerivWithinAt F 0 s t := by
    intro t ht
    obtain ⟨hφ, hψ⟩ := strongToEnergyState_hasDerivWithinAt hW ht
    obtain ⟨hψ_eq, hdx_eq, hφ0_id⟩ := strongState_identities (W t)
    let φ : ℝ → HPer L 1 := fun r ↦ (strongToEnergyState L (W r)).1.1
    let ψ : ℝ → L2Per L := fun r ↦ (strongToEnergyState L (W r)).2.1
    let φ_t : HPer L 1 := (toLowerHPerM (by omega : 1 ≤ 2) (W t).2).1
    let u1 : HPer L 1 := (dxZeroMeanCLM L 1 (toLowerHPerM (by omega : 2 ≤ 3) (W t).1)).1
    let a : L2PerM L :=
      dxZeroMeanCLM L 0 (dxZeroMeanCLM L 1 (toLowerHPerM (by omega : 2 ≤ 3) (W t).1)) +
        toLowerHPerM (by omega : 0 ≤ 3) (W t).1 -
        cubicFluctL2M L (toLowerHPerM (by omega : 1 ≤ 3) (W t).1)
    have ha_split : PeriodicSobolev.toL2 a.1 = PeriodicSobolev.toL2 (dxCLM L 0 u1) +
        PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (φ t)) -
        PeriodicSobolev.toL2 (cubicFluctL2M L (strongToEnergyState L (W t)).1).1 := by
      have ha1 : a.1 = dxCLM L 0 u1 + PeriodicSobolev.toLower (by omega : 0 ≤ 1) (φ t) -
          (cubicFluctL2M L (strongToEnergyState L (W t)).1).1 := by
        dsimp only [a]; rw [AddSubgroupClass.coe_sub, Submodule.coe_add, coe_dxZeroMeanCLM,
          hφ0_id]; rfl
      rw [ha1, map_sub, map_add]
    have hE_raw : HasDerivWithinAt E _ s t :=
      ((((norm_toL2_sq_derivWithin ((dxCLM L 0).hasFDerivAt.comp_hasDerivWithinAt t hφ)).add
        (norm_toL2_sq_derivWithin hψ)).sub (norm_toL2_sq_derivWithin
          ((PeriodicSobolev.toLower (by omega : 0 ≤ 1)).hasFDerivAt.comp_hasDerivWithinAt t
            hφ))).add ((l4Integral_hasDerivWithinAt hφ).const_mul (1 / 2 : ℝ)) |>.const_mul
              (1 / 2)).congr (fun r _ ↦ energyFunctional_def _) (energyFunctional_def _)
    have hE_d : HasDerivWithinAt E 0 s t := by
      refine hE_raw.congr_deriv ?_
      have ht1 : ⟪PeriodicSobolev.toL2 (ψ t), PeriodicSobolev.toL2 (dxCLM L 0 u1)⟫_ℝ =
          -⟪PeriodicSobolev.toL2 (dxCLM L 0 (φ t)), PeriodicSobolev.toL2 (dxCLM L 0 φ_t)⟫_ℝ := by
        dsimp only [ψ, φ]
        rw [hψ_eq, PeriodicSobolev.toL2_toLower, real_inner_comm, inner_toL2_dxCLM_skew u1 φ_t,
          ← PeriodicSobolev.toL2_toLower (by omega : 0 ≤ 1), ← hdx_eq]
      have ht2 : ⟪PeriodicSobolev.toL2 (ψ t),
            PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (φ t))⟫_ℝ =
          ⟪PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (φ t)),
            PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) φ_t)⟫_ℝ := by
        dsimp only [ψ]; rw [hψ_eq, real_inner_comm]
      have ht3 : ⟪PeriodicSobolev.toL2 (ψ t),
            PeriodicSobolev.toL2 (cubicFluctL2M L (strongToEnergyState L (W t)).1).1⟫_ℝ =
          l2Inner L (cubeH1ToL2 L (φ t)) (PeriodicSobolev.toLower (by omega : 0 ≤ 1) φ_t) := by
        dsimp only [ψ]
        rw [hψ_eq, real_inner_comm, ← l2Inner_def,
          l2Inner_cubicFluctL2M_eq (strongToEnergyState L (W t)).1
            (toLowerHPerM (by omega : 1 ≤ 2) (W t).2), l2Inner_def, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [cubeH1ToL2_ae_eq (φ t)] with x hx
        rw [PeriodicSobolev.toL2_apply, PeriodicSobolev.toL2_apply, hx,
          PeriodicSobolev.val_toLower, RCLike.inner_apply, conj_trivial, mul_comm]
      change (1 / 2 : ℝ) * (2 * ⟪PeriodicSobolev.toL2 (dxCLM L 0 (φ t)),
          PeriodicSobolev.toL2 (dxCLM L 0 φ_t)⟫_ℝ +
        2 * ⟪PeriodicSobolev.toL2 (ψ t), PeriodicSobolev.toL2 a.1⟫_ℝ -
        2 * ⟪PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (φ t)),
          PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) φ_t)⟫_ℝ +
        (1 / 2 : ℝ) * (4 * l2Inner L (cubeH1ToL2 L (φ t))
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) φ_t))) = 0
      rw [ha_split, inner_sub_right, inner_add_right, ht1, ht2, ht3]; ring
    have hd_F' : HasDerivWithinAt F _ s t :=
      (l2Inner_derivWithin ((dxCLM L 0).hasFDerivAt.comp_hasDerivWithinAt t hφ) hψ).congr
        (fun r _ ↦ momentumFunctional_def _) (momentumFunctional_def _)
    have hF_d : HasDerivWithinAt F 0 s t := by
      refine hd_F'.congr_deriv ?_
      have h0_1 : l2Inner L (dxCLM L 0 φ_t) (ψ t) = 0 := by
        dsimp only [ψ]
        rw [l2Inner_def, hψ_eq, PeriodicSobolev.toL2_toLower]; exact inner_toL2_dxCLM_self φ_t
      have h0_2 : ⟪PeriodicSobolev.toL2 (dxCLM L 0 (φ t)),
          PeriodicSobolev.toL2 (dxCLM L 0 u1)⟫_ℝ = 0 := by
        dsimp only [φ]
        rw [hdx_eq, PeriodicSobolev.toL2_toLower, real_inner_comm]; exact inner_toL2_dxCLM_self u1
      have h0_3 : ⟪PeriodicSobolev.toL2 (dxCLM L 0 (φ t)),
          PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (φ t))⟫_ℝ = 0 := by
        rw [PeriodicSobolev.toL2_toLower]; exact inner_toL2_dxCLM_self (φ t)
      have h0_4 : ⟪PeriodicSobolev.toL2 (dxCLM L 0 (φ t)),
          PeriodicSobolev.toL2 (cubicFluctL2M L (strongToEnergyState L (W t)).1).1⟫_ℝ = 0 := by
        rw [real_inner_comm, cubicFluctL2M, coe_periodicFluctProjHPerM,
          ← inner_L2Per_eq_inner_toL2, inner_periodicFluctProj_eq_of_zeroMean (cubeH1ToL2 L (φ t))
            (isPeriodicZeroMean_dxCLM (φ t)), inner_L2Per_eq_inner_toL2, ← l2Inner_def]
        exact l2Inner_cubeH1ToL2_dxCLM (φ t)
      change l2Inner L (dxCLM L 0 φ_t) (ψ t) + l2Inner L (dxCLM L 0 (φ t)) a.1 = 0
      rw [h0_1, l2Inner_def, ha_split, inner_sub_right, inner_add_right, h0_2, h0_3, h0_4]; ring
    exact ⟨hE_d, hF_d⟩
  have is_const (f : ℝ → ℝ) (hd : ∀ x ∈ s, HasDerivWithinAt f 0 s x) {t : ℝ} (ht : t ∈ s) :
      f t = f 0 :=
    Convex.is_const_of_fderivWithin_eq_zero (convex_Ico 0 t_max)
      (fun x hx ↦ (hd x hx).differentiableWithinAt)
      (fun x hx ↦ by rw [(hd x hx).hasFDerivWithinAt.fderivWithin
        (uniqueDiffOn_Ico 0 t_max x hx)]; simp) ht (left_mem_Ico.mpr hW.1)
  intro t ht
  exact ⟨by simpa [E, hW.2.2.2.2.2.1] using is_const E (fun x hx ↦ (hEF_deriv x hx).1) ht,
    by simpa [F, hW.2.2.2.2.2.1] using is_const F (fun x hx ↦ (hEF_deriv x hx).2) ht⟩

/-- **Remark 2.4 (`\label{gwp}`, equation `\eqref{est2}`, lines 470–475)**:
for all $L > 0$ and $(\phi, \psi) \in H^1_{\mathrm{per}} \times L^2_{\mathrm{per}}$,
$\|\partial_x \phi\|_{L^2}^2 + \|\psi\|_{L^2}^2 \le 2\mathcal{E}(\phi, \psi) + \frac{L}{2}$. -/
theorem gwp_energy_bound {L : ℝ} [hL : Fact (0 < L)] (U : HPer L 1 × L2Per L) :
    ‖PeriodicSobolev.toL2 (dxCLM L 0 U.1)‖ ^ 2 + ‖PeriodicSobolev.toL2 U.2‖ ^ 2 ≤
      2 * energyFunctional L U + L / 2 := by
  rw [energyFunctional_def]
  have hbound : ‖PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) U.1)‖ ^ 2 -
      (1 / 2 : ℝ) * l4Integral L U.1 ≤ L / 2 := by
    rw [PeriodicSobolev.toL2_toLower, ← real_inner_self_eq_norm_sq, L2.inner_def, l4Integral_def]
    have hae_u := (contRepOfH1_ae_eq_and_bound U.1).1
    have h1 : ∫ x, ⟪(PeriodicSobolev.toL2 U.1 : UnitAddTorus (Fin 1) → ℝ) x,
          (PeriodicSobolev.toL2 U.1 : UnitAddTorus (Fin 1) → ℝ) x⟫_ℝ ∂(periodicBoxMeasure 1 L) =
        ∫ x, contRepOfH1 L U.1 x ^ 2 ∂(periodicBoxMeasure 1 L) := by
      refine integral_congr_ae ?_; filter_upwards [hae_u] with x hx
      rw [PeriodicSobolev.toL2_apply, hx, RCLike.inner_apply, conj_trivial, sq]
    have h2 : ∫ x, ((U.1.val : UnitAddTorus (Fin 1) → ℝ) x) ^ 4 ∂(periodicBoxMeasure 1 L) =
        ∫ x, contRepOfH1 L U.1 x ^ 4 ∂(periodicBoxMeasure 1 L) :=
      integral_congr_ae (by filter_upwards [hae_u] with x hx; rw [hx])
    have hi2 : Integrable (fun x ↦ contRepOfH1 L U.1 x ^ 2) (periodicBoxMeasure 1 L) :=
      ((contRepOfH1 L U.1).continuous.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hi4 : Integrable (fun x ↦ (1 / 2 : ℝ) * contRepOfH1 L U.1 x ^ 4)
        (periodicBoxMeasure 1 L) :=
      ((by fun_prop : Continuous fun x ↦ (1 / 2 : ℝ) * contRepOfH1 L U.1 x ^ 4
        ).integrable_of_hasCompactSupport (.of_compactSpace _))
    rw [h1, h2, ← integral_const_mul, ← integral_sub hi2 hi4]
    calc ∫ x, (contRepOfH1 L U.1 x ^ 2 - (1 / 2 : ℝ) * contRepOfH1 L U.1 x ^ 4)
          ∂(periodicBoxMeasure 1 L)
        ≤ ∫ _ : UnitAddTorus (Fin 1), (1 / 2 : ℝ) ∂(periodicBoxMeasure 1 L) :=
          integral_mono (hi2.sub hi4) (integrable_const _)
            fun x ↦ by nlinarith [sq_nonneg (contRepOfH1 L U.1 x ^ 2 - 1)]
      _ = L / 2 := by
          rw [integral_const, periodicBoxMeasure_real_univ 1 hL.out.le, pow_one, smul_eq_mul]; ring
  linarith

/-- **Remark 2.4 (`\label{gwp}`, lines 470–478)**: energy-space norm bound for all $L > 0$
and $U \in Y = H^1_{\mathrm{per}, m} \times L^2_{\mathrm{per}, m}$. -/
theorem gwp_energySpace_norm_bound {L : ℝ} [Fact (0 < L)] (U : EnergySpace L) :
    ‖U.1‖ ^ 2 + ‖U.2‖ ^ 2 ≤
      (1 + (L / (2 * Real.pi)) ^ 2) *
        (2 * energyFunctional L (U.1.1, U.2.1) + L / 2) := by
  have hpw := poincare_wirtinger_dx U.1
  have h1 : ‖U.1‖ ^ 2 = ‖PeriodicSobolev.toL2 U.1.1‖ ^ 2 +
      ‖PeriodicSobolev.toL2 (dxCLM L 0 U.1.1)‖ ^ 2 := by
    change ‖U.1.1‖ ^ 2 = _
    rw [norm_sq_one_eq_L2_add_periodicGradEnergy, ← norm_toL2_dxCLM_sq_eq_periodicGradEnergy]
  have h2 : ‖U.2‖ ^ 2 = ‖PeriodicSobolev.toL2 U.2.1‖ ^ 2 := by
    change ‖U.2.1‖ ^ 2 = _; rw [norm_toL2_eq_norm_L2Per]
  have hsum : ‖U.1‖ ^ 2 + ‖U.2‖ ^ 2 ≤ (1 + (L / (2 * Real.pi)) ^ 2) *
      (‖PeriodicSobolev.toL2 (dxCLM L 0 U.1.1)‖ ^ 2 + ‖PeriodicSobolev.toL2 U.2.1‖ ^ 2) := by
    nlinarith [sq_nonneg ‖PeriodicSobolev.toL2 U.2.1‖, sq_nonneg (L / (2 * Real.pi))]
  exact hsum.trans (mul_le_mul_of_nonneg_left (gwp_energy_bound (U.1.1, U.2.1)) (by positivity))

/-- Global strong solution of the zero-mean projected Cauchy problem `\eqref{CPKG3}` on
$[0, +\infty)$ in $C([0, +\infty), H^3_{\mathrm{per}, m} \times H^2_{\mathrm{per}, m}) \cap
C^1([0, +\infty), H^2_{\mathrm{per}, m} \times L^2_{\mathrm{per}, m})$
(Remark 2.4, `\label{gwp}`, lines 468–478). -/
def IsGlobalStrongSolutionCPKG3 (L : ℝ) [Fact (0 < L)] (W₀ : HPerM L 3 × HPerM L 2)
    (W : ℝ → HPerM L 3 × HPerM L 2) : Prop :=
  ContinuousOn W (Set.Ici 0) ∧
  DifferentiableOn ℝ (fun s ↦ embedStrongState L (W s)) (Set.Ici 0) ∧
  ContinuousOn (derivWithin (fun s ↦ embedStrongState L (W s)) (Set.Ici 0)) (Set.Ici 0) ∧
  DifferentiableOn ℝ (fun s ↦ toLowerHPerM (by omega : 0 ≤ 1) (dxZeroMeanCLM L 1 (W s).2))
    (Set.Ici 0) ∧
  W 0 = W₀ ∧
  ∀ t ∈ Set.Ici 0,
    HasDerivWithinAt (fun s ↦ embedStrongState L (W s))
      ((W t).2,
        dxZeroMeanCLM L 0 (dxZeroMeanCLM L 1 (toLowerHPerM (by omega : 2 ≤ 3) (W t).1)) +
          toLowerHPerM (by omega : 0 ≤ 3) (W t).1 -
          cubicFluctL2M L (toLowerHPerM (by omega : 1 ≤ 3) (W t).1))
      (Set.Ici 0) t

private theorem isStrongSolutionCPKG3_of_subset {L : ℝ} [Fact (0 < L)]
    {W₀ : HPerM L 3 × HPerM L 2} (s : Set ℝ) {T : ℝ} {W : ℝ → HPerM L 3 × HPerM L 2}
    (hT : 0 < T) (hsub : Set.Ico 0 T ⊆ s) (hud_s : UniqueDiffOn ℝ s)
    (h1 : ContinuousOn W s) (h2 : DifferentiableOn ℝ (fun r ↦ embedStrongState L (W r)) s)
    (h3 : ContinuousOn (derivWithin (fun r ↦ embedStrongState L (W r)) s) s)
    (h4 : DifferentiableOn ℝ
      (fun r ↦ toLowerHPerM (by omega : 0 ≤ 1) (dxZeroMeanCLM L 1 (W r).2)) s)
    (h5 : W 0 = W₀)
    (h6 : ∀ t ∈ s, HasDerivWithinAt (fun r ↦ embedStrongState L (W r))
      ((W t).2, dxZeroMeanCLM L 0 (dxZeroMeanCLM L 1 (toLowerHPerM (by omega : 2 ≤ 3) (W t).1)) +
        toLowerHPerM (by omega : 0 ≤ 3) (W t).1 -
        cubicFluctL2M L (toLowerHPerM (by omega : 1 ≤ 3) (W t).1)) s t) :
    IsStrongSolutionCPKG3 L W₀ T W := by
  have hd : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt (fun r ↦ embedStrongState L (W r))
      ((W t).2, dxZeroMeanCLM L 0 (dxZeroMeanCLM L 1 (toLowerHPerM (by omega : 2 ≤ 3) (W t).1)) +
        toLowerHPerM (by omega : 0 ≤ 3) (W t).1 -
        cubicFluctL2M L (toLowerHPerM (by omega : 1 ≤ 3) (W t).1)) (Set.Ico 0 T) t :=
    fun t ht ↦ (h6 t (hsub ht)).mono hsub
  refine ⟨hT, h1.mono hsub, h2.mono hsub, ?_, h4.mono hsub, h5, hd⟩
  exact (h3.mono hsub).congr fun t ht ↦ by
    rw [(hd t ht).derivWithin (uniqueDiffOn_Ico 0 T t ht),
      (h6 t (hsub ht)).derivWithin (hud_s t (hsub ht))]

/-- Restriction of a global strong solution of `\eqref{CPKG3}` to $[0, T)$ for any $T > 0$. -/
theorem IsGlobalStrongSolutionCPKG3.restrict {L : ℝ} [Fact (0 < L)]
    {W₀ : HPerM L 3 × HPerM L 2} {W : ℝ → HPerM L 3 × HPerM L 2}
    (hW : IsGlobalStrongSolutionCPKG3 L W₀ W) {T : ℝ} (hT : 0 < T) :
    IsStrongSolutionCPKG3 L W₀ T W :=
  isStrongSolutionCPKG3_of_subset (Set.Ici 0) hT Ico_subset_Ici_self (uniqueDiffOn_Ici 0)
    hW.1 hW.2.1 hW.2.2.1 hW.2.2.2.1 hW.2.2.2.2.1 hW.2.2.2.2.2

/-- Continuity of a global strong solution of `\eqref{CPKG3}` on `[0, +\infty)`. -/
theorem IsGlobalStrongSolutionCPKG3.continuousOn {L : ℝ} [Fact (0 < L)]
    {W₀ : HPerM L 3 × HPerM L 2} {W : ℝ → HPerM L 3 × HPerM L 2}
    (hW : IsGlobalStrongSolutionCPKG3 L W₀ W) : ContinuousOn W (Set.Ici 0) :=
  hW.1

/-- Initial condition of a global strong solution of `\eqref{CPKG3}`. -/
theorem IsGlobalStrongSolutionCPKG3.initial {L : ℝ} [Fact (0 < L)]
    {W₀ : HPerM L 3 × HPerM L 2} {W : ℝ → HPerM L 3 × HPerM L 2}
    (hW : IsGlobalStrongSolutionCPKG3 L W₀ W) : W 0 = W₀ :=
  hW.2.2.2.2.1

private theorem IsStrongSolutionCPKG3.mono {L : ℝ} [Fact (0 < L)]
    {W₀ : HPerM L 3 × HPerM L 2} {T₁ T₂ : ℝ} {W : ℝ → HPerM L 3 × HPerM L 2}
    (hW : IsStrongSolutionCPKG3 L W₀ T₂ W) (hT₁ : 0 < T₁) (hle : T₁ ≤ T₂) :
    IsStrongSolutionCPKG3 L W₀ T₁ W :=
  isStrongSolutionCPKG3_of_subset (Set.Ico 0 T₂) hT₁ (fun _ hs ↦ ⟨hs.1, hs.2.trans_le hle⟩)
    (uniqueDiffOn_Ico 0 T₂) hW.2.1 hW.2.2.1 hW.2.2.2.1 hW.2.2.2.2.1 hW.2.2.2.2.2.1 hW.2.2.2.2.2.2

/-- Uniqueness of strong solutions of `\eqref{CPKG3}` on any interval $[0, t_{\max})$. -/
theorem eqOn_of_isStrongSolutionCPKG3 {L : ℝ} [Fact (0 < L)] {W₀ : HPerM L 3 × HPerM L 2}
    {t_max : ℝ} {W W' : ℝ → HPerM L 3 × HPerM L 2}
    (hW : IsStrongSolutionCPKG3 L W₀ t_max W) (hW' : IsStrongSolutionCPKG3 L W₀ t_max W') :
    Set.EqOn W W' (Set.Ico 0 t_max) := by
  intro T hT
  let T₁ : ℝ := (T + t_max) / 2
  have hT_lt : T < T₁ := by dsimp only [T₁]; linarith [hT.2]
  have hT₁_lt : T₁ < t_max := by dsimp only [T₁]; linarith [hT.2]
  have hsub_ico : Set.Ico 0 T₁ ⊆ Set.Ico 0 t_max := fun _ hs ↦ ⟨hs.1, hs.2.trans hT₁_lt⟩
  have hsub_cc : Set.Icc 0 T₁ ⊆ Set.Ico 0 t_max := fun _ hs ↦ ⟨hs.1, hs.2.trans_lt hT₁_lt⟩
  have hf1 : Continuous (fun X : HPerM L 3 × HPerM L 2 ↦ toLowerHPerM (by omega : 1 ≤ 3) X.1) :=
    (toLowerHPerM (by omega : 1 ≤ 3)).continuous.comp continuous_fst
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf1.comp_continuousOn (hW.2.1.mono hsub_cc))
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf1.comp_continuousOn (hW'.2.1.mono hsub_cc))
  let R : ℝ := max (max R₁ R₂) 0
  let C_R : ℝ := (sobolevH1LInfConst L) ^ 2 * (3 * R ^ 2)
  let K : ℝ := max 3 (2 + C_R ^ 2)
  let w : ℝ → HPer L 1 := fun s ↦
    (strongToEnergyState L (W s)).1.1 - (strongToEnergyState L (W' s)).1.1
  let w_t : ℝ → L2Per L := fun s ↦
    (strongToEnergyState L (W s)).2.1 - (strongToEnergyState L (W' s)).2.1
  let E_diff : ℝ → ℝ := fun s ↦
    ‖PeriodicSobolev.toL2 (dxCLM L 0 (w s))‖ ^ 2 + ‖PeriodicSobolev.toL2 (w_t s)‖ ^ 2 +
      ‖PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (w s))‖ ^ 2
  have hw_cont : ContinuousOn w (Set.Ico 0 T₁) :=
    ((continuous_subtype_val.comp hf1).comp_continuousOn (hW.2.1.mono hsub_ico)).sub
      ((continuous_subtype_val.comp hf1).comp_continuousOn (hW'.2.1.mono hsub_ico))
  have hwt_cont : ContinuousOn w_t (Set.Ico 0 T₁) :=
    let g := continuous_subtype_val.comp
      ((toLowerHPerM (by omega : 0 ≤ 2)).continuous.comp continuous_snd)
    (g.comp_continuousOn (hW.2.1.mono hsub_ico)).sub (g.comp_continuousOn (hW'.2.1.mono hsub_ico))
  have hE_cont : ContinuousOn E_diff (Set.Ico 0 T₁) :=
    let n2 := continuous_norm.pow 2
    ((n2.comp (PeriodicSobolev.toL2 ∘L dxCLM L 0).continuous).comp_continuousOn hw_cont |>.add
      ((n2.comp PeriodicSobolev.toL2.continuous).comp_continuousOn hwt_cont)).add
      ((n2.comp (PeriodicSobolev.toL2 ∘L
        PeriodicSobolev.toLower (by omega : 0 ≤ 1)).continuous).comp_continuousOn hw_cont)
  have hE0 : E_diff 0 ≤ 0 := by
    have hw0 : w 0 = 0 := by dsimp only [w]; rw [hW.2.2.2.2.2.1, hW'.2.2.2.2.2.1, sub_self]
    have hwt0 : w_t 0 = 0 := by dsimp only [w_t]; rw [hW.2.2.2.2.2.1, hW'.2.2.2.2.2.1, sub_self]
    dsimp only [E_diff]; rw [hw0, hwt0, map_zero, map_zero, map_zero, norm_zero]; norm_num
  let E_diff' : ℝ → ℝ := fun s ↦
    4 * ⟪PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (w s)),
        PeriodicSobolev.toL2 (w_t s)⟫_ℝ -
      2 * ⟪PeriodicSobolev.toL2 (w_t s),
        PeriodicSobolev.toL2 (cubicFluctL2M L (strongToEnergyState L (W s)).1 -
          cubicFluctL2M L (strongToEnergyState L (W' s)).1).1⟫_ℝ
  have hE_deriv : ∀ s ∈ Set.Ico 0 T₁, HasDerivWithinAt E_diff (E_diff' s) (Set.Ico 0 T₁) s := by
    intro s hs
    obtain ⟨hdφ1, hdψ1⟩ := strongToEnergyState_hasDerivWithinAt hW (hsub_ico hs)
    obtain ⟨hdφ2, hdψ2⟩ := strongToEnergyState_hasDerivWithinAt hW' (hsub_ico hs)
    have hdw := (hdφ1.sub hdφ2).mono hsub_ico
    have hdwt := (hdψ1.sub hdψ2).mono hsub_ico
    have hcomb := (((norm_toL2_sq_derivWithin ((dxCLM L 0).hasFDerivAt.comp_hasDerivWithinAt s
      hdw)).add (norm_toL2_sq_derivWithin hdwt)).add (norm_toL2_sq_derivWithin
        ((PeriodicSobolev.toLower (by omega : 0 ≤ 1)).hasFDerivAt.comp_hasDerivWithinAt s
          hdw))).congr (fun _ _ ↦ rfl) rfl
    obtain ⟨hψ1_eq, hdx1_eq, hφ1_eq⟩ := strongState_identities (W s)
    obtain ⟨hψ2_eq, hdx2_eq, hφ2_eq⟩ := strongState_identities (W' s)
    let diff_t : HPer L 1 := (toLowerHPerM (by omega : 1 ≤ 2) (W s).2).1 -
      (toLowerHPerM (by omega : 1 ≤ 2) (W' s).2).1
    let diff_x : HPer L 1 := (dxZeroMeanCLM L 1 (toLowerHPerM (by omega : 2 ≤ 3) (W s).1)).1 -
      (dxZeroMeanCLM L 1 (toLowerHPerM (by omega : 2 ≤ 3) (W' s).1)).1
    have hwt_L2 : PeriodicSobolev.toL2 (w_t s) = PeriodicSobolev.toL2 diff_t := by
      dsimp only [w_t, diff_t]; rw [hψ1_eq, hψ2_eq, ← map_sub, PeriodicSobolev.toL2_toLower]
    have hdx_L2 : PeriodicSobolev.toL2 (dxCLM L 0 (w s)) = PeriodicSobolev.toL2 diff_x := by
      dsimp only [w, diff_x]
      rw [map_sub, hdx1_eq, hdx2_eq, ← map_sub, PeriodicSobolev.toL2_toLower]
    have ha_eq : PeriodicSobolev.toL2
        ((dxZeroMeanCLM L 0 (dxZeroMeanCLM L 1 (toLowerHPerM (by omega : 2 ≤ 3) (W s).1)) +
            toLowerHPerM (by omega : 0 ≤ 3) (W s).1 -
            cubicFluctL2M L (toLowerHPerM (by omega : 1 ≤ 3) (W s).1)).1 -
          (dxZeroMeanCLM L 0 (dxZeroMeanCLM L 1 (toLowerHPerM (by omega : 2 ≤ 3) (W' s).1)) +
            toLowerHPerM (by omega : 0 ≤ 3) (W' s).1 -
            cubicFluctL2M L (toLowerHPerM (by omega : 1 ≤ 3) (W' s).1)).1) =
        PeriodicSobolev.toL2 (dxCLM L 0 diff_x) +
          PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (w s)) -
          PeriodicSobolev.toL2 (cubicFluctL2M L (strongToEnergyState L (W s)).1 -
            cubicFluctL2M L (strongToEnergyState L (W' s)).1).1 := by
      rw [← map_add, ← map_sub]; congr 1
      simp only [AddSubgroupClass.coe_sub, Submodule.coe_add, coe_dxZeroMeanCLM, map_sub,
        hφ1_eq, hφ2_eq, w, diff_x]; dsimp only [strongToEnergyState]; abel
    have hcancel : ⟪PeriodicSobolev.toL2 (dxCLM L 0 (w s)),
          PeriodicSobolev.toL2 (dxCLM L 0 diff_t)⟫_ℝ +
        ⟪PeriodicSobolev.toL2 (w_t s), PeriodicSobolev.toL2 (dxCLM L 0 diff_x)⟫_ℝ = 0 := by
      rw [hdx_L2, hwt_L2, real_inner_comm (PeriodicSobolev.toL2 (dxCLM L 0 diff_x)),
        inner_toL2_dxCLM_skew diff_x diff_t]; ring
    have hsub_map : PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) diff_t) =
        PeriodicSobolev.toL2 (w_t s) := by rw [PeriodicSobolev.toL2_toLower, hwt_L2]
    refine hcomb.congr_deriv ?_
    dsimp only [E_diff', Function.comp_apply, Pi.sub_apply]
    rw [ha_eq, inner_sub_right, inner_add_right, hsub_map,
      real_inner_comm (PeriodicSobolev.toL2 (w_t s))
        (PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (w s)))]
    linarith [hcancel]
  have hE'_bound : ∀ s ∈ Set.Ico 0 T₁, E_diff' s ≤ K * E_diff s := fun s hs ↦ by
    have hs_cc : s ∈ Set.Icc 0 T₁ := Ico_subset_Icc_self hs
    have h1 : ‖(strongToEnergyState L (W s)).1‖ ≤ R :=
      (hR₁ s hs_cc).trans ((le_max_left _ _).trans (le_max_left _ _))
    have h2 : ‖(strongToEnergyState L (W' s)).1‖ ≤ R :=
      (hR₂ s hs_cc).trans ((le_max_right _ _).trans (le_max_left _ _))
    let l2w := PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (w s))
    let l2wt := PeriodicSobolev.toL2 (w_t s)
    have hcub_norm : ‖PeriodicSobolev.toL2 (cubicFluctL2M L (strongToEnergyState L (W s)).1 -
        cubicFluctL2M L (strongToEnergyState L (W' s)).1).1‖ ≤ C_R * ‖l2w‖ := by
      rw [norm_toL2_eq_norm_L2Per]
      refine (norm_cubicFluctL2M_sub_le _ _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (norm_nonneg _))
      nlinarith [norm_nonneg (strongToEnergyState L (W s)).1,
        norm_nonneg (strongToEnergyState L (W' s)).1, le_max_right (max R₁ R₂) 0]
    have hb1 := mul_le_mul_of_nonneg_left (real_inner_le_norm l2w l2wt) (by norm_num : (0 : ℝ) ≤ 4)
    have hb2 := ((neg_le_abs _).trans (abs_real_inner_le_norm l2wt _)).trans
      (mul_le_mul_of_nonneg_left hcub_norm (norm_nonneg _))
    have hsq := two_mul_le_add_sq ‖l2wt‖ (C_R * ‖l2w‖)
    rw [mul_pow] at hsq
    dsimp only [E_diff, E_diff']
    nlinarith [two_mul_le_add_sq ‖l2w‖ ‖l2wt‖, le_max_left (3 : ℝ) (2 + C_R ^ 2),
      le_max_right (3 : ℝ) (2 + C_R ^ 2), sq_nonneg ‖PeriodicSobolev.toL2 (dxCLM L 0 (w s))‖,
      sq_nonneg ‖l2wt‖, sq_nonneg ‖l2w‖]
  have hET := gronwall_of_derivWithin_Ico hE_cont hE0 hE_deriv hE'_bound T ⟨hT.1, hT_lt⟩
  dsimp only [E_diff] at hET
  have hval_eq {m : ℕ} {a b : HPer L m} (h : ‖PeriodicSobolev.toL2 (a - b)‖ ^ 2 ≤ 0) :
      a.val = b.val := by
    have h0 : PeriodicSobolev.toL2 (a - b) = 0 := norm_eq_zero.mp (le_antisymm
      (by nlinarith [norm_nonneg (PeriodicSobolev.toL2 (a - b))]) (norm_nonneg _))
    have h1 := congrArg PeriodicSobolev.val
      (PeriodicSobolev.toL2_injective (h0.trans PeriodicSobolev.toL2.map_zero.symm))
    rwa [PeriodicSobolev.val_zero, PeriodicSobolev.val_sub, sub_eq_zero] at h1
  have hw_eq := hval_eq (show ‖PeriodicSobolev.toL2 (w T)‖ ^ 2 ≤ 0 by
    rw [← PeriodicSobolev.toL2_toLower (by omega : 0 ≤ 1)]
    linarith [sq_nonneg ‖PeriodicSobolev.toL2 (dxCLM L 0 (w T))‖,
      sq_nonneg ‖PeriodicSobolev.toL2 (w_t T)‖])
  have hwt_eq := hval_eq (show ‖PeriodicSobolev.toL2 (w_t T)‖ ^ 2 ≤ 0 by
    linarith [sq_nonneg ‖PeriodicSobolev.toL2 (dxCLM L 0 (w T))‖,
      sq_nonneg ‖PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (w T))‖])
  exact Prod.ext
    (hperM_eq (by rw [← val_toLowerHPerM (by omega : 1 ≤ 3) (W T).1,
      ← val_toLowerHPerM (by omega : 1 ≤ 3) (W' T).1]; exact hw_eq))
    (hperM_eq (by rw [← val_toLowerHPerM (by omega : 0 ≤ 2) (W T).2,
      ← val_toLowerHPerM (by omega : 0 ≤ 2) (W' T).2]; exact hwt_eq))

private theorem linOp_apply_congr' {E : Type*} [AddCommGroup E] [Module ℝ E]
    {G₁ G₂ : E →ₗ.[ℝ] E} (hG : G₁ = G₂) (x : E) (h1 : x ∈ G₁.domain) (h2 : x ∈ G₂.domain) :
    G₁ ⟨x, h1⟩ = G₂ ⟨x, h2⟩ := by subst hG; exact congrArg G₁ (Subtype.ext rfl)

private theorem exists_strongSolutionCPKG3_on_Ico {L : ℝ} [Fact (0 < L)]
    (W₀ : HPerM L 3 × HPerM L 2) {T : ℝ} (hT : 0 < T) :
    ∃ W : ℝ → HPerM L 3 × HPerM L 2, IsStrongSolutionCPKG3 L W₀ T W := by
  classical
  let U₀ : DomainSpace L := (W₀.1, dxZeroMeanCLM L 1 W₀.2)
  let x₀ : PhaseSpace L := domainToPhase L U₀
  let E₀ : ℝ := energyFunctional L
    ((strongToEnergyState L W₀).1.1, (strongToEnergyState L W₀).2.1)
  have hE0_nn : 0 ≤ 2 * E₀ + L / 2 := by
    have hb := gwp_energySpace_norm_bound (strongToEnergyState L W₀)
    nlinarith [show 0 < 1 + (L / (2 * Real.pi)) ^ 2 by positivity,
      sq_nonneg ‖(strongToEnergyState L W₀).1‖, sq_nonneg ‖(strongToEnergyState L W₀).2‖]
  let K_E : ℝ := Real.sqrt ((1 + (L / (2 * Real.pi)) ^ 2) * (2 * E₀ + L / 2))
  have hKE_sq : K_E ^ 2 = (1 + (L / (2 * Real.pi)) ^ 2) * (2 * E₀ + L / 2) :=
    Real.sq_sqrt (mul_nonneg (by positivity) hE0_nn)
  let Q_E : ℝ := (1 + (Real.sqrt 5 * sobolevH1LInfConst L) ^ 2 * K_E ^ 2) * K_E
  obtain ⟨e, S_hilb, S_sim, hS_sim, hS_gen⟩ := lemmaC0 L
  let S_H := S_hilb.toStronglyContinuousSemigroup
  let ne : ℝ := ‖(e : PhaseSpace L →L[ℝ] WithLp 2 (L2PerM L × L2PerM L))‖
  let nes : ℝ := ‖(e.symm : WithLp 2 (L2PerM L × L2PerM L) →L[ℝ] PhaseSpace L)‖
  let R_T : ℝ := nes * Real.sqrt (Real.exp T * (‖e x₀‖ ^ 2 + (ne * Q_E) ^ 2)) + 1
  have hle_nes : ∀ z : PhaseSpace L, ‖z‖ ≤ nes * ‖e z‖ := fun z ↦ by
    simpa [e.symm_apply_apply] using e.symm.toContinuousLinearMap.le_opNorm (e z)
  have hx0_norm : ‖x₀‖ < R_T := by
    have hsq : ‖e x₀‖ ^ 2 ≤ Real.exp T * (‖e x₀‖ ^ 2 + (ne * Q_E) ^ 2) :=
      (le_add_of_nonneg_right (sq_nonneg _)).trans
        (le_mul_of_one_le_left (by positivity) (Real.one_le_exp hT.le))
    have hrt := (Real.sqrt_sq (norm_nonneg (e x₀))).symm.trans_le (Real.sqrt_le_sqrt hsq)
    linarith [hle_nes x₀, mul_le_mul_of_nonneg_left hrt (by positivity : 0 ≤ nes)]
  obtain ⟨U, u', hU_cont, hu'_cont, hU0, hu'_deriv, hU_eq⟩ :=
    exists_strongSolutionCPKG2_truncated L U₀ (by change ‖x₀‖ < R_T + 1; linarith) hT
  let mkCPKG2 (t₁ : ℝ) (ht₁ : 0 < t₁) (hle : t₁ ≤ T)
      (hb : ∀ s ∈ Set.Icc 0 t₁, ‖U s‖ ≤ R_T + 1) : IsStrongSolutionCPKG2 L U₀ t₁ U :=
    let hd : ∀ t ∈ Set.Ico 0 t₁, HasDerivWithinAt U (u' t) (Set.Ico 0 t₁) t :=
      fun t ht ↦ (hu'_deriv t ht.1).mono Ico_subset_Ici_self
    ⟨ht₁, hU_cont.mono fun s hs ↦ ⟨hs.1, hs.2.le.trans hle⟩,
      fun t ht ↦ (hd t ht).differentiableWithinAt, (hu'_cont.mono Ico_subset_Ici_self).congr
        (fun t ht ↦ (hd t ht).derivWithin (uniqueDiffOn_Ico 0 t₁ t ht)), hU0, fun t ht ↦
          let ⟨hUt, heq_t⟩ := hU_eq t ⟨ht.1, ht.2.le.trans hle⟩ fun s hs ↦
            hb s ⟨hs.1, hs.2.trans ht.2.le⟩
          ⟨hUt, by rw [← heq_t]; exact hd t ht⟩⟩
  let S : Set ℝ := {t ∈ Set.Icc 0 T | ∀ s ∈ Set.Icc 0 t, ‖U s‖ ≤ R_T}
  have h0S : (0 : ℝ) ∈ S := ⟨left_mem_Icc.mpr hT.le,
    fun s hs ↦ by rw [le_antisymm hs.2 hs.1, hU0]; exact hx0_norm.le⟩
  let t_sup : ℝ := sSup S
  have ht_sup_mem : t_sup ∈ Set.Icc 0 T :=
    ⟨le_csSup ⟨T, fun _ ht ↦ ht.1.2⟩ h0S, csSup_le ⟨0, h0S⟩ fun _ ht ↦ ht.1.2⟩
  have hIco_le : ∀ s ∈ Set.Ico 0 t_sup, ‖U s‖ ≤ R_T := fun s hs ↦
    let ⟨_, ht₁S, hst₁⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ hs.2
    ht₁S.2 s ⟨hs.1, hst₁.le⟩
  have hIcc_le : ∀ s ∈ Set.Icc 0 t_sup, ‖U s‖ ≤ R_T := fun s hs ↦ by
    rcases lt_or_eq_of_le hs.2 with hlt | rfl
    · exact hIco_le s ⟨hs.1, hlt⟩
    · rcases eq_or_lt_of_le ht_sup_mem.1 with h0 | hpos
      · rw [← h0, hU0]; exact hx0_norm.le
      · have : (𝓝[Set.Ico 0 t_sup] t_sup).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
          (closure_Ico hpos.ne ▸ right_mem_Icc.mpr hpos.le)
        exact le_of_tendsto (((continuous_norm.comp_continuousOn hU_cont) t_sup
          ht_sup_mem).tendsto.mono_left (nhdsWithin_mono _ fun x (hx : x ∈ Set.Ico 0 t_sup) ↦
            ⟨hx.1, hx.2.le.trans ht_sup_mem.2⟩)) (eventually_nhdsWithin_of_forall hIco_le)
  have ht_sup_eq : t_sup = T := by
    by_contra hne; have hlt_T : t_sup < T := lt_of_le_of_ne ht_sup_mem.2 hne
    have hnhds : ∀ᶠ s in 𝓝[Set.Icc 0 T] t_sup, ‖U s‖ < R_T + 1 :=
      ((continuous_norm.comp_continuousOn hU_cont) t_sup ht_sup_mem).eventually
        (Iio_mem_nhds ((hIcc_le t_sup ⟨ht_sup_mem.1, le_rfl⟩).trans_lt (by linarith)))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp hnhds
    let t₂ : ℝ := min T (t_sup + δ / 2)
    have ht₂_gt : t_sup < t₂ := lt_min hlt_T (by linarith)
    have ht₂_pos : 0 < t₂ := lt_of_le_of_lt ht_sup_mem.1 ht₂_gt
    have ht₂_le_T : t₂ ≤ T := min_le_left _ _
    have hU_t₂ := mkCPKG2 t₂ ht₂_pos ht₂_le_T fun s hs ↦ by
      rcases le_or_gt s t_sup with hle | hgt
      · exact (hIcc_le s ⟨hs.1, hle⟩).trans (by linarith)
      · refine (hδ ⟨?_, ⟨hs.1, hs.2.trans ht₂_le_T⟩⟩).le
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
        exact lt_of_le_of_lt (sub_le_sub_right (hs.2.trans (min_le_right _ _)) t_sup) (by linarith)
    obtain ⟨W₂, hW₂, hUW₂⟩ := isStrongSolutionCPKG3_of_CPKG2 W₀ hU_t₂
    have hQ_bd : ∀ s ∈ Set.Ico 0 t₂, ‖nonlinearQ L (U s)‖ ≤ Q_E := fun s hs ↦ by
      have hnb := gwp_energySpace_norm_bound (strongToEnergyState L (W₂ s))
      rw [(cqEF hW₂ s hs).1] at hnb
      have h1 : PeriodicSobolev.toLower (by omega : 1 ≤ 2) (U s).1.1 =
          (strongToEnergyState L (W₂ s)).1.1 := by
        apply PeriodicSobolev.ext; rw [PeriodicSobolev.val_toLower, hUW₂ s hs]
        exact (val_toLowerHPerM (by omega : 2 ≤ 3) (W₂ s).1).trans
          (val_toLowerHPerM (by omega : 1 ≤ 3) (W₂ s).1).symm
      have hsq_le : ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) (U s).1.1‖ ^ 2 ≤ K_E ^ 2 := by
        rw [h1, hKE_sq]; dsimp only [E₀]
        change ‖(strongToEnergyState L (W₂ s)).1‖ ^ 2 ≤ _
        exact (le_add_of_nonneg_right (sq_nonneg _)).trans hnb
      have hφ_le : ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) (U s).1.1‖ ≤ K_E := by
        nlinarith [norm_nonneg (PeriodicSobolev.toLower (by omega : 1 ≤ 2) (U s).1.1),
          Real.sqrt_nonneg ((1 + (L / (2 * Real.pi)) ^ 2) * (2 * E₀ + L / 2))]
      exact (norm_nonlinearQ_le_of_h1_bound L (U s)).trans (mul_le_mul
        (by nlinarith [sq_nonneg (Real.sqrt 5 * sobolevH1LInfConst L)])
        hφ_le (norm_nonneg _) (by positivity))
    let C₀ : ℝ := ‖e x₀‖ ^ 2 + (ne * Q_E) ^ 2
    let φ : ℝ → ℝ := fun s ↦ ‖e (U s)‖ ^ 2 + (ne * Q_E) ^ 2 - Real.exp s * C₀
    let φ' : ℝ → ℝ := fun s ↦
      (if hUs : U s ∈ (semigroupGeneratorA L).domain then
        2 * ⟪e (semigroupGeneratorA L ⟨U s, hUs⟩ + nonlinearQ L (U s)), e (U s)⟫_ℝ
      else 0) - Real.exp s * C₀
    have hφ_cont : ContinuousOn φ (Set.Ico 0 t₂) :=
      (((continuous_norm.pow 2).comp e.continuous).comp_continuousOn hU_t₂.2.1).add
        continuousOn_const |>.sub (Real.continuous_exp.mul continuous_const).continuousOn
    have hφ0 : φ 0 ≤ 0 := by
      dsimp only [φ, C₀]; rw [hU_t₂.2.2.2.2.1, Real.exp_zero, one_mul]; linarith
    have hφ_deriv : ∀ s ∈ Set.Ico 0 t₂, HasDerivWithinAt φ (φ' s) (Set.Ico 0 t₂) s := by
      intro s hs; obtain ⟨hUs, hdUs⟩ := hU_t₂.2.2.2.2.2 s hs
      have hdZ := e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt s hdUs
      have hsq : HasDerivWithinAt (fun r ↦ ‖e (U r)‖ ^ 2)
          (2 * ⟪e (semigroupGeneratorA L ⟨U s, hUs⟩ + nonlinearQ L (U s)), e (U s)⟫_ℝ)
          (Set.Ico 0 t₂) s :=
        ((HasDerivWithinAt.inner ℝ hdZ hdZ).congr
          (fun r _ ↦ (real_inner_self_eq_norm_sq (e (U r))).symm)
          (real_inner_self_eq_norm_sq (e (U s))).symm).congr_deriv (by
            dsimp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe]
            rw [real_inner_comm]; ring)
      exact ((hsq.add (hasDerivWithinAt_const s (Set.Ico 0 t₂) ((ne * Q_E) ^ 2))).sub
        (((Real.hasDerivAt_exp s).mul_const C₀).hasDerivWithinAt (s := Set.Ico 0 t₂))).congr_deriv
          (by dsimp only [φ']; split_ifs; ring)
    have hφ'_bound : ∀ s ∈ Set.Ico 0 t₂, φ' s ≤ 1 * φ s := by
      intro s hs; obtain ⟨hUs, _⟩ := hU_t₂.2.2.2.2.2 s hs
      have hUs_sim : U s ∈ (S_H.similar e.symm).domain := by
        rw [← hS_sim, ← S_sim.generator_domain, hS_gen]; exact hUs
      have hZs_dom : e (U s) ∈ S_H.domain := by
        simpa using (S_H.mem_similar_domain_iff e.symm (U s)).mp hUs_sim
      have hsim_gen : semigroupGeneratorA L ⟨U s, hUs⟩ =
          e.symm (S_H.generator ⟨e (U s), by rw [S_H.generator_domain]; exact hZs_dom⟩) := by
        have h1 := linOp_apply_congr' hS_gen (U s) (by rw [hS_gen]; exact hUs) hUs
        have h2 := linOp_apply_congr' (congrArg StronglyContinuousSemigroup.generator hS_sim)
          (U s) (by rw [hS_gen]; exact hUs)
          (by rw [(S_H.similar e.symm).generator_domain]; exact hUs_sim)
        rw [← h1, h2, S_H.similar_generator_apply e.symm hUs_sim]; congr 2
      have hdiss : ⟪e (semigroupGeneratorA L ⟨U s, hUs⟩), e (U s)⟫_ℝ ≤ 0 := by
        rw [hsim_gen, e.apply_symm_apply]
        exact TauCeti.Semigroups.ContractionSemigroup.real_inner_generator_nonpos
          S_hilb ⟨e (U s), by rw [S_H.generator_domain]; exact hZs_dom⟩
      have hq_norm : ‖e (nonlinearQ L (U s))‖ ≤ ne * Q_E :=
        (e.toContinuousLinearMap.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hQ_bd s hs) (norm_nonneg _))
      have hcs := (real_inner_le_norm (e (nonlinearQ L (U s))) (e (U s))).trans
        (mul_le_mul_of_nonneg_right hq_norm (norm_nonneg _))
      have hq_inner : 2 * ⟪e (nonlinearQ L (U s)), e (U s)⟫_ℝ ≤
          (ne * Q_E) ^ 2 + ‖e (U s)‖ ^ 2 := by
        linarith [two_mul_le_add_sq (ne * Q_E) ‖e (U s)‖]
      dsimp only [φ', φ]; split_ifs
      rw [e.map_add, inner_add_left]; linarith
    have hgron := gronwall_of_derivWithin_Ico hφ_cont hφ0 hφ_deriv hφ'_bound
    let t₃ : ℝ := (t_sup + t₂) / 2; have ht₃_lt : t₃ < t₂ := by dsimp only [t₃]; linarith
    have ht₃S : t₃ ∈ S := ⟨⟨ht_sup_mem.1.trans (by dsimp only [t₃]; linarith),
        ht₃_lt.le.trans ht₂_le_T⟩, fun s hs ↦ by
      have hs_ico : s ∈ Set.Ico 0 t₂ := ⟨hs.1, hs.2.trans_lt ht₃_lt⟩
      have hφs := hgron s hs_ico
      have hC0 : 0 ≤ C₀ := by dsimp only [C₀]; positivity
      have h1 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hs_ico.2.le.trans ht₂_le_T)) hC0
      have hZ_sq : ‖e (U s)‖ ^ 2 ≤ Real.exp T * C₀ := by
        dsimp only [φ] at hφs; linarith [sq_nonneg (ne * Q_E)]
      have hZ_norm := (Real.sqrt_sq (norm_nonneg (e (U s)))).symm.trans_le
        (Real.sqrt_le_sqrt hZ_sq)
      linarith [hle_nes (U s), mul_le_mul_of_nonneg_left hZ_norm (by positivity : 0 ≤ nes)]⟩
    exact (not_le_of_gt (by dsimp only [t₃]; linarith : t_sup < t₃))
      (le_csSup ⟨T, fun _ ht ↦ ht.1.2⟩ ht₃S)
  have hU_sol := mkCPKG2 T hT le_rfl fun s hs ↦
    (hIcc_le s ⟨hs.1, ht_sup_eq ▸ hs.2⟩).trans (by linarith)
  exact ⟨(isStrongSolutionCPKG3_of_CPKG2 W₀ hU_sol).choose,
    (isStrongSolutionCPKG3_of_CPKG2 W₀ hU_sol).choose_spec.1⟩

/-- **Remark 2.4 (`\label{gwp}`, lines 468–478)**:
for every initial datum $(\phi_0, \phi_1) \in H^3_{\mathrm{per}, m} \times H^2_{\mathrm{per}, m}$,
the local strong solution of `\eqref{CPKG3}` extends to a unique global strong solution
$(\phi, \phi_t) \in C([0, +\infty), H^3_{\mathrm{per}, m} \times H^2_{\mathrm{per}, m}) \cap
C^1([0, +\infty), H^2_{\mathrm{per}, m} \times L^2_{\mathrm{per}, m})$. -/
theorem gwp (L : ℝ) [Fact (0 < L)] (W₀ : HPerM L 3 × HPerM L 2) :
    ∃ W : ℝ → HPerM L 3 × HPerM L 2,
      IsGlobalStrongSolutionCPKG3 L W₀ W ∧
      ∀ W' : ℝ → HPerM L 3 × HPerM L 2, IsGlobalStrongSolutionCPKG3 L W₀ W' →
        Set.EqOn W W' (Set.Ici 0) := by
  choose W_seq hW_seq using fun n : ℕ ↦
    exists_strongSolutionCPKG3_on_Ico W₀ (T := (n : ℝ) + 1) (by positivity)
  have hcompat (n m : ℕ) (hnm : n ≤ m) :
      Set.EqOn (W_seq n) (W_seq m) (Set.Ico 0 ((n : ℝ) + 1)) := fun t ht ↦
    eqOn_of_isStrongSolutionCPKG3 (hW_seq n) ((hW_seq m).mono (by positivity) (by gcongr)) ht
  let W : ℝ → HPerM L 3 × HPerM L 2 := fun t ↦ W_seq (Nat.floor (max t 0) + 1) t
  have hagree (N : ℕ) : Set.EqOn W (W_seq N) (Set.Ico 0 ((N : ℝ) + 1)) := fun t ht ↦ by
    dsimp only [W]; rw [max_eq_left ht.1]
    have hfl_le : Nat.floor t + 1 ≤ N + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.mp
      ((Nat.floor_lt ht.1).mpr (by exact_mod_cast ht.2)))
    rcases le_or_gt (Nat.floor t + 1) N with hle | hgt
    · exact hcompat (Nat.floor t + 1) N hle
        ⟨ht.1, by have := Nat.lt_floor_add_one t; push_cast; linarith⟩
    · rw [le_antisymm hfl_le hgt]; exact (hcompat N (N + 1) (Nat.le_succ N) ht).symm
  have hnhds_Ico {t s : ℝ} (hs : s ∈ Set.Ico 0 (((Nat.floor t : ℕ) : ℝ) + 1)) :
      Set.Ico 0 (((Nat.floor t : ℕ) : ℝ) + 1) ∈ 𝓝[Set.Ici 0] s := by
    rw [← Set.Ici_inter_Iio]
    exact inter_mem_nhdsWithin (Set.Ici 0) (Iio_mem_nhds hs.2)
  have hIco_mem (t : ℝ) (ht : 0 ≤ t) : t ∈ Set.Ico 0 (((Nat.floor t : ℕ) : ℝ) + 1) :=
    ⟨ht, Nat.lt_floor_add_one t⟩
  have hev (t : ℝ) (ht : 0 ≤ t) : W =ᶠ[𝓝[Set.Ici 0] t] W_seq (Nat.floor t) :=
    mem_of_superset (hnhds_Ico (hIco_mem t ht)) fun _ hs ↦ hagree (Nat.floor t) hs
  have hW_sol : IsGlobalStrongSolutionCPKG3 L W₀ W := ⟨
    fun t ht ↦ let htm := hIco_mem t ht
      (((hW_seq (Nat.floor t)).2.1 t htm).mono_of_mem_nhdsWithin (hnhds_Ico htm))
        |>.congr_of_eventuallyEq (hev t ht) (hagree (Nat.floor t) htm),
    fun t ht ↦ let htm := hIco_mem t ht
      (((hW_seq (Nat.floor t)).2.2.1 t htm).mono_of_mem_nhdsWithin (hnhds_Ico htm))
        |>.congr_of_eventuallyEq ((hev t ht).fun_comp (embedStrongState L))
          (congrArg (embedStrongState L) (hagree (Nat.floor t) htm)),
    fun t ht ↦ by
      have htm := hIco_mem t ht
      have hderiv_eq : Set.EqOn (derivWithin (fun s ↦ embedStrongState L (W s)) (Set.Ici 0))
          (derivWithin (fun s ↦ embedStrongState L (W_seq (Nat.floor t) s))
            (Set.Ico 0 (((Nat.floor t : ℕ) : ℝ) + 1)))
          (Set.Ico 0 (((Nat.floor t : ℕ) : ℝ) + 1)) := fun s hs ↦ by
        have hds := (hW_seq (Nat.floor t)).2.2.2.2.2.2 s hs
        have hds' := hds.congr (fun r hr ↦ congrArg (embedStrongState L) (hagree (Nat.floor t) hr))
          (congrArg (embedStrongState L) (hagree (Nat.floor t) hs))
        rw [(hds'.mono_of_mem_nhdsWithin (hnhds_Ico hs)).derivWithin (uniqueDiffOn_Ici 0 s hs.1),
          hds.derivWithin (uniqueDiffOn_Ico 0 (((Nat.floor t : ℕ) : ℝ) + 1) s hs)]
      exact (((hW_seq (Nat.floor t)).2.2.2.1 t htm).mono_of_mem_nhdsWithin
        (hnhds_Ico htm)).congr_of_eventuallyEq
          (mem_of_superset (hnhds_Ico htm) fun _ hs ↦ hderiv_eq hs) (hderiv_eq htm),
    fun t ht ↦ let htm := hIco_mem t ht
      let g : HPerM L 3 × HPerM L 2 → L2PerM L :=
        fun X ↦ toLowerHPerM (by omega : 0 ≤ 1) (dxZeroMeanCLM L 1 X.2)
      (((hW_seq (Nat.floor t)).2.2.2.2.1 t htm).mono_of_mem_nhdsWithin
        (hnhds_Ico htm)).congr_of_eventuallyEq ((hev t ht).fun_comp g)
          (congrArg g (hagree (Nat.floor t) htm)),
    (hagree 0 (left_mem_Ico.mpr (by positivity : (0 : ℝ) < ((0 : ℕ) : ℝ) + 1))).trans
      (hW_seq 0).2.2.2.2.2.1,
    fun t ht ↦ let htm := hIco_mem t ht
      have hd' := ((hW_seq (Nat.floor t)).2.2.2.2.2.2 t htm).congr
        (fun s hs ↦ congrArg (embedStrongState L) (hagree (Nat.floor t) hs))
        (congrArg (embedStrongState L) (hagree (Nat.floor t) htm))
      by simpa only [hagree (Nat.floor t) htm] using hd'.mono_of_mem_nhdsWithin (hnhds_Ico htm)⟩
  refine ⟨W, hW_sol, fun W' hW' t ht ↦ ?_⟩
  have hT : 0 < t + 1 := by linarith [show 0 ≤ t from ht]
  exact eqOn_of_isStrongSolutionCPKG3 (hW_sol.restrict hT) (hW'.restrict hT) ⟨ht, by linarith⟩

end ConservationAndGlobal

end Papers.arxiv_2506_05547
