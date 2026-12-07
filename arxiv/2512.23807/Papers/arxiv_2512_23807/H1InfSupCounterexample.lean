module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marco Zank, "A note on the space-time
variational formulation for the wave equation with source term in $L^2(Q)$", arXiv:2512.23807
(arXiv:2512.23807v2), https://arxiv.org/abs/2512.23807. Original paper copyright (c) 2026 Marco
Zank, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Papers.arxiv_2512_23807.WaveBoxSpace

import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Failure of $H^1$ Dual Stability and Inf-Sup Condition

This module formalizes the failure of dual stability and of the inf-sup condition for the standard
$H^1(Q)$ wave bilinear form $a_{H^1}$ of Marco Zank (`arXiv:2512.23807v2`, Section 1,
`zank:einf:thm:InfSupH1`, lines 79–94, citing `SteinbachZank2022VF`, Thm. 1.1):

Using the Dirichlet Laplacian eigenmodes $\phi_k$ with eigenvalues $\kappa_k \to \infty$ and the
resonant temporal modes $z_k(t) = t \sin(\sqrt{\kappa_k}\,t)$ driven by
$f_k(x, t) = 2\sqrt{\kappa_k}\cos(\sqrt{\kappa_k}\,t)\phi_k(x)$, we prove that
$\|f_k\|_{[H^{1,1}_{0;,0}(Q)]'} \le 2\sqrt{T}$ uniformly in $k$ while
$\|u_k\|_{H^{1,1}_{0;0,}(Q)}^2 \ge \frac{T^3}{6}\kappa_k - T \to \infty$. Consequently, no
stability constant $C > 0$ and no inf-sup constant $c_S > 0$ can exist for $a_{H^1}$.

It also exports the modal inner-product and temporal integration-by-parts lemmas used by the
$H^2$-non-regularity counterexample in `Counterexamples.lean`.

## Main declarations

* `Papers.«arxiv-2512.23807».l2ToH11TermZeroDual`,
  `Papers.«arxiv-2512.23807».l2ToH11TermZeroDual_apply`: canonical embedding of $L^2(Q)$ into
  the topological dual $[H^{1,1}_{0;,0}(Q)]'$.
* `Papers.«arxiv-2512.23807».not_exists_aH1_dual_stability`,
  `Papers.«arxiv-2512.23807».not_exists_aH1_infSup`: failure of $H^1$ dual stability and of the
  inf-sup condition for $a_{H^1}$ (`zank:einf:thm:InfSupH1`).

## Source correspondence

Corresponds to `zank.tex` (`arXiv:2512.23807v2`):
* Section 1 (`zank:einf:thm:InfSupH1`, lines 79–94): `l2ToH11TermZeroDual`,
  `not_exists_aH1_dual_stability`, `not_exists_aH1_infSup`.

-/

public section

noncomputable section

namespace Papers.arxiv_2512_23807

open Filter MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Interval Topology

section FailureOfH1InfSup

section DualOperator

variable {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))} {T : ℝ}

/-- Canonical embedding of $f \in L^2(Q)$ into the topological dual $[H^{1,1}_{0;,0}(Q)]'$
acting by $w \mapsto \langle f, w \rangle_{L^2(Q)}$. -/
def l2ToH11TermZeroDual (f : L2Cylinder Omega T) : StrongDual ℝ (H11TermZero Omega T) :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ ⟪f, cylVal w.toH1⟫_ℝ
      map_add' := fun w₁ w₂ ↦ by simp only [H11TermZero.toH1_add, cylVal_add, inner_add_right]
      map_smul' := fun c w ↦ by
        simp only [H11TermZero.toH1_smul, cylVal_smul, inner_smul_right, RingHom.id_apply,
          smul_eq_mul] }
    (Real.sqrt (T ^ 2 / 2) * ‖f‖)
    fun w ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      have hpoin : ‖cylVal w.toH1‖ ^ 2 ≤ (Real.sqrt (T ^ 2 / 2) * ‖w‖) ^ 2 := by
        have h1 := norm_cylVal_sq_le_of_hasZeroTermTrace w.hasZeroTermTrace
        have h2 : ‖cylDt w.toH1‖ ^ 2 ≤ ‖w‖ ^ 2 := by
          rw [norm_sq_h11TermZero_eq]; exact le_add_of_nonneg_right (sq_nonneg _)
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      have hval_le : ‖cylVal w.toH1‖ ≤ Real.sqrt (T ^ 2 / 2) * ‖w‖ :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hpoin
      calc |⟪f, cylVal w.toH1⟫_ℝ|
          ≤ ‖f‖ * ‖cylVal w.toH1‖ := abs_real_inner_le_norm f (cylVal w.toH1)
        _ ≤ ‖f‖ * (Real.sqrt (T ^ 2 / 2) * ‖w‖) := mul_le_mul_of_nonneg_left hval_le (norm_nonneg f)
        _ = Real.sqrt (T ^ 2 / 2) * ‖f‖ * ‖w‖ := by ring

/-- Pointwise evaluation of the dual embedding `l2ToH11TermZeroDual`. -/
@[simp]
theorem l2ToH11TermZeroDual_apply (f : L2Cylinder Omega T) (w : H11TermZero Omega T) :
    l2ToH11TermZeroDual f w = ⟪f, cylVal w.toH1⟫_ℝ := by
  dsimp only [l2ToH11TermZeroDual]; rfl

end DualOperator

section ResonantCounterexample

variable {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))} {T : ℝ}

/-- Integrability on $(0, T)$ of `cylTimeCoeff f ψ t * g t` for continuous `g : ℝ → ℝ`. -/
theorem integrableOn_cylTimeCoeff_mul_continuous
    (f : L2Cylinder Omega T) (ψ : L2Spatial Omega) {g : ℝ → ℝ} (hg : Continuous g) :
    IntegrableOn (fun t ↦ cylTimeCoeff f ψ t * g t) (Ioo 0 T) volume :=
  ((integrableOn_cylTimeCoeff f ψ).bdd_mul hg.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun _ ht ↦ le_csSup
      (isCompact_Icc.bddAbove_image hg.norm.continuousOn)
      ⟨_, ⟨(min_le_left 0 T).trans ht.1.le, ht.2.le.trans (le_max_right 0 T)⟩, rfl⟩))).congr
    (Eventually.of_forall fun _ ↦ mul_comm _ _)

/-- Uniform $L^\infty$-$L^2$ bound on `∫ t in Ioo 0 T, cylTimeCoeff f ψ t * g t`
for continuous `g`. -/
theorem abs_integral_cylTimeCoeff_mul_le (hT : 0 < T)
    (f : L2Cylinder Omega T) (ψ : L2Spatial Omega) {g : ℝ → ℝ} (hg : Continuous g) :
    |∫ t in Ioo 0 T, cylTimeCoeff f ψ t * g t| ≤
      sSup ((fun t ↦ ‖g t‖) '' Icc (min 0 T) (max 0 T)) * Real.sqrt T * ‖ψ‖ * ‖f‖ := by
  let M := sSup ((fun t ↦ ‖g t‖) '' Icc (min 0 T) (max 0 T))
  let d_fn := cylTimeCoeff f ψ
  have hsq_ii : IntervalIntegrable (fun t ↦ |d_fn t| ^ 2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2
      ((memLp_cylTimeCoeff_and_sq_le f ψ).1.norm.integrable_sq.congr
        (Eventually.of_forall fun _ ↦ by simp [d_fn, Real.norm_eq_abs]))
  have hcs : ∫ t in Ioo 0 T, |d_fn t| ≤ Real.sqrt T * Real.sqrt (∫ t in Ioo 0 T, (d_fn t) ^ 2) := by
    have h := TauCeti.integral_le_sqrt_mul_sqrt_integral_sq hT.le hsq_ii
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le]
    simpa only [sq_abs, sub_zero] using h
  have hsqrt_le : Real.sqrt (∫ t in Ioo 0 T, (d_fn t) ^ 2) ≤ ‖ψ‖ * ‖f‖ :=
    (Real.sqrt_le_sqrt (by rw [mul_pow]; exact (memLp_cylTimeCoeff_and_sq_le f ψ).2)).trans_eq
      (Real.sqrt_sq (mul_nonneg (norm_nonneg ψ) (norm_nonneg f)))
  have hM_nn : 0 ≤ M := (norm_nonneg (g 0)).trans (le_csSup
    (isCompact_Icc.bddAbove_image hg.norm.continuousOn)
    ⟨0, ⟨min_le_left 0 T, le_max_left 0 T⟩, rfl⟩)
  calc |∫ t in Ioo 0 T, d_fn t * g t|
      ≤ ∫ t in Ioo 0 T, |d_fn t * g t| := abs_integral_le_integral_abs
    _ ≤ ∫ t in Ioo 0 T, M * |d_fn t| := setIntegral_mono_on
        (integrableOn_cylTimeCoeff_mul_continuous f ψ hg).abs
        ((integrableOn_cylTimeCoeff f ψ).abs.const_mul M) measurableSet_Ioo fun t ht ↦ by
          rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (le_csSup
            (isCompact_Icc.bddAbove_image hg.norm.continuousOn)
            ⟨t, ⟨(min_le_left 0 T).trans ht.1.le, ht.2.le.trans (le_max_right 0 T)⟩, rfl⟩)
            (abs_nonneg _)
    _ = M * ∫ t in Ioo 0 T, |d_fn t| := integral_const_mul M _
    _ ≤ M * (Real.sqrt T * Real.sqrt (∫ t in Ioo 0 T, (d_fn t) ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs hM_nn
    _ ≤ M * (Real.sqrt T * (‖ψ‖ * ‖f‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg T)) hM_nn
    _ = M * Real.sqrt T * ‖ψ‖ * ‖f‖ := by ring

/-- Inner product in $L^2(Q)$ of a spatial-temporal tensor product against an arbitrary
$v \in L^2(Q)$. -/
theorem inner_cylVal_ofSpatialTemporal_basis
    (v : L2Cylinder Omega T) (u_k : H10Spatial Omega) (b_k : L2Spatial Omega)
    (hu_val : W1p.value (u_k : W1p volume Omega 2) = b_k) (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) :
    ⟪cylVal (ofSpatialTemporal (T := T) u_k η hη), v⟫_ℝ =
      ∫ t in Ioo 0 T, cylTimeCoeff v b_k t * η t := by
  rw [real_inner_comm, L2.inner_def]
  have hv_w := cylVal_ofSpatialTemporal_ae (T := T) u_k η hη; rw [hu_val] at hv_w
  have hae : (fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦
      ⟪v p, cylVal (ofSpatialTemporal (T := T) u_k η hη) p⟫_ℝ) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set _)]
      fun p ↦ v p * η (cylTimePart p) * b_k (cylSpacePart p) :=
    hv_w.mono fun _ hp ↦ by dsimp only at hp ⊢; rw [hp, RCLike.inner_apply, conj_trivial]; ring
  rw [integral_congr_ae hae, integral_cyl_mul_time_spatial v b_k hη.continuous]

/-- Temporal-derivative $L^2(Q)$ inner product of a spatial-temporal tensor product against
`cylDt v` for any $v \in H^1(Q)$. -/
theorem inner_cylDt_ofSpatialTemporal_basis
    (v : H1Cylinder Omega T) (u_k : H10Spatial Omega) (b_k : L2Spatial Omega)
    (hu_val : W1p.value (u_k : W1p volume Omega 2) = b_k) (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) :
    ⟪cylDt (ofSpatialTemporal (T := T) u_k η hη), cylDt v⟫_ℝ =
      ∫ t in Ioo 0 T, cylTimeCoeff (cylDt v) b_k t * deriv η t := by
  rw [real_inner_comm, L2.inner_def]
  have hdt_w := cylDt_ofSpatialTemporal_ae (T := T) u_k η hη; rw [hu_val] at hdt_w
  have hae : (fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦
      ⟪cylDt v p, cylDt (ofSpatialTemporal (T := T) u_k η hη) p⟫_ℝ) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set _)]
      fun p ↦ cylDt v p * deriv η (cylTimePart p) * b_k (cylSpacePart p) :=
    hdt_w.mono fun _ hp ↦ by dsimp only at hp ⊢; rw [hp, RCLike.inner_apply, conj_trivial]; ring
  rw [integral_congr_ae hae,
    integral_cyl_mul_time_spatial (cylDt v) b_k (hη.continuous_deriv le_rfl)]

/-- Spatial-gradient $L^2(Q)^d$ inner product of a Dirichlet Laplacian eigenmode tensor product
against `cylGradX v` when $v$ has zero lateral Dirichlet trace. -/
theorem inner_cylGradX_ofSpatialTemporal_eigen
    {v : H1Cylinder Omega T} (hv_lat : HasZeroLateralTrace v)
    (u_k : H10Spatial Omega) (b_k : L2Spatial Omega) (kappa_k : ℝ)
    (hu_val : W1p.value (u_k : W1p volume Omega 2) = b_k)
    (hu_eig : ∀ φ : H10Spatial Omega, dirichletBilin u_k φ = kappa_k * dirichletL2Inner u_k φ)
    (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) :
    ⟪cylGradX (ofSpatialTemporal (T := T) u_k η hη), cylGradX v⟫_ℝ =
      ∫ t in Ioo 0 T, kappa_k * cylTimeCoeff (cylVal v) b_k t * η t := by
  rw [real_inner_comm, L2.inner_def]
  let w := ofSpatialTemporal (T := T) u_k η hη
  have hae_Q : (fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦ ⟪cylGradX v p, cylGradX w p⟫_ℝ) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set _)] fun p ↦ η (cylTimePart p) *
        ⟪cylGradX v p, W1p.gradient (u_k : W1p volume Omega 2) (cylSpacePart p)⟫_ℝ :=
    (cylGradX_ofSpatialTemporal_ae (T := T) u_k η hη).mono fun _ hp ↦ by
      dsimp only [w]
      rw [hp, real_inner_smul_right]
  rw [integral_congr_ae hae_Q, setIntegral_spaceTimeCylinder_eq_prod, parabolicCylinderMeasure_def]
  have hprod_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      η q.2 * ⟪cylGradX v (cylCoord q.1 q.2), W1p.gradient (u_k : W1p volume Omega 2) q.1⟫_ℝ)
      ((volume.restrict (Omega : Set _)).prod (volume.restrict (Ioo 0 T))) := by
    have hpre : (cylCoordMeasurableEquiv d) ⁻¹'
        (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))) =
        (Omega : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Ioo 0 T := by
      ext ⟨x, t⟩; simp [cylCoordMeasurableEquiv_apply]
    have hmp := (measurePreserving_cylCoordMeasurableEquiv d).restrict_preimage_emb
      (cylCoordMeasurableEquiv d).measurableEmbedding
      (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))
    rw [hpre] at hmp; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    refine ((hmp.integrable_comp_emb (cylCoordMeasurableEquiv d).measurableEmbedding).2
      (L2.integrable_inner (𝕜 := ℝ) (cylGradX v) (cylGradX w))).congr ?_
    filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp hae_Q] with q hq
    simpa only [Function.comp_apply, cylCoordMeasurableEquiv_apply,
      cylSpacePart_cylCoord, cylTimePart_cylCoord] using hq
  simp only [cylTimePart_cylCoord, cylSpacePart_cylCoord]
  rw [MeasureTheory.integral_prod_symm _ hprod_int]
  refine integral_congr_ae ?_
  filter_upwards [(hasZeroLateralTrace_iff v).1 hv_lat] with t ⟨ψ_t, hψ_val, hψ_grad⟩
  rw [integral_const_mul]
  have hslice_g : ∫ x in (Omega : Set _),
      ⟪cylGradX v (cylCoord x t), W1p.gradient (u_k : W1p volume Omega 2) x⟫_ℝ =
      dirichletBilin u_k ψ_t := by
    rw [dirichletBilin_comm, dirichletBilin_eq_setIntegral]
    exact integral_congr_ae (hψ_grad.mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx])
  have hslice_v : cylTimeCoeff (cylVal v) b_k t = dirichletL2Inner u_k ψ_t := by
    have hbk := congrArg (fun f : L2Spatial Omega ↦ (f : EuclideanSpace ℝ (Fin d) → ℝ)) hu_val
    rw [cylTimeCoeff_def, ← hbk, dirichletL2Inner_eq_setIntegral]
    exact integral_congr_ae (hψ_val.mono fun x hx ↦
      (congrArg (· * (W1p.value (u_k : W1p volume Omega 2)) x) hx).trans (mul_comm _ _))
  rw [hslice_g, hu_eig ψ_t, ← hslice_v]; ring

/-- Temporal integration by parts on $(0, T)$ for `w` with zero terminal trace $w(\cdot, T) = 0$
against a $C^1$ test profile $\zeta$ with $\zeta(0) = 0$. -/
theorem integral_cylTimeCoeff_cylVal_mul_deriv_eq_neg (hT : 0 < T)
    {w : H1Cylinder Omega T} (hw : HasZeroTermTrace w) (ψ : L2Spatial Omega)
    {ζ : ℝ → ℝ} (hζ : ContDiff ℝ 1 ζ) (hζ0 : ζ 0 = 0) :
    ∫ t in Ioo 0 T, cylTimeCoeff (cylVal w) ψ t * deriv ζ t =
      -∫ t in Ioo 0 T, cylTimeCoeff (cylDt w) ψ t * ζ t := by
  let d_fn := cylTimeCoeff (cylDt w) ψ
  let v_fn : ℝ → ℝ := fun t ↦ -∫ s in t..T, d_fn s
  have hd_int : IntegrableOn d_fn (Ioo 0 T) volume := integrableOn_cylTimeCoeff (cylDt w) ψ
  have hint_d : IntervalIntegrable d_fn volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 hd_int
  have hv_cont : ContinuousOn v_fn (Icc 0 T) := by
    refine ((TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
      hd_int (left_mem_Icc.2 hT.le)).sub
      (continuousOn_const (c := ∫ s in (0 : ℝ)..T, d_fn s))).congr fun t ht ↦ ?_
    have ht_mem : t ∈ uIcc 0 T := by rw [uIcc_of_le hT.le]; exact ht
    dsimp only [v_fn, Pi.sub_apply]
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hint_d.mono_set (uIcc_subset_uIcc left_mem_uIcc ht_mem))
      (hint_d.mono_set (uIcc_subset_uIcc ht_mem right_mem_uIcc))]
  have hae : cylTimeCoeff (cylVal w) ψ =ᵐ[volume.restrict (Ioo 0 T)] v_fn :=
    cylTimeCoeff_cylVal_ae_eq_neg_integral_of_hasZeroTermTrace hT hw ψ
  have hibp := (hasWeakLineDerivOn_cylTimeCoeff_of_hasZeroTermTrace hw ψ).integral_deriv_smul_eq_sub
    hd_int hv_cont hae hT.le hζ
  have hvT : v_fn T = 0 := by simp [v_fn]
  rw [hvT, hζ0, smul_zero, zero_smul, sub_self, zero_sub] at hibp
  have hlhs : ∫ t in Ioo 0 T, cylTimeCoeff (cylVal w) ψ t * deriv ζ t =
      ∫ t in (0 : ℝ)..T, deriv ζ t • v_fn t := by
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (hae.mono fun _ ht ↦ by dsimp only; rw [ht, smul_eq_mul, mul_comm])
  have hrhs : ∫ t in Ioo 0 T, cylTimeCoeff (cylDt w) ψ t * ζ t =
      ∫ t in (0 : ℝ)..T, ζ t • d_fn t := by
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
      dsimp only [d_fn]; rw [smul_eq_mul, mul_comm])
  rw [hlhs, hrhs, hibp]

private lemma isWaveH1Solution_resonantMode (hT : 0 < T)
    (u_k : H10Spatial Omega) (b_k : L2Spatial Omega) {kappa_k : ℝ} (hkappa_k : 0 < kappa_k)
    (hu_val : W1p.value (u_k : W1p volume Omega 2) = b_k)
    (hu_eig : ∀ φ : H10Spatial Omega, dirichletBilin u_k φ = kappa_k * dirichletL2Inner u_k φ) :
    let ω := Real.sqrt kappa_k
    let u_init : H11InitZero Omega T :=
      ⟨⟨ofSpatialTemporal (T := T) u_k (resonantMode ω) (contDiff_resonantMode ω),
        mem_h11InitZeroSubmodule_ofSpatialTemporal hT u_k (resonantMode ω)
          (contDiff_resonantMode ω) (resonantMode_zero ω)⟩⟩
    let f_h1 : H1Cylinder Omega T :=
      ofSpatialTemporal (T := T) u_k (fun t ↦ 2 * ω * Real.cos (ω * t)) (by fun_prop)
    IsWaveH1Solution (cylVal f_h1) u_init := by
  intro ω u_init f_h1
  rw [isWaveH1Solution_iff]; intro w; rw [aH1_def]
  have hζ_cd : ContDiff ℝ 1 (deriv (resonantMode ω)) := by
    rw [funext (deriv_resonantMode ω)]; fun_prop
  have hibp := integral_cylTimeCoeff_cylVal_mul_deriv_eq_neg hT w.hasZeroTermTrace b_k
    hζ_cd (deriv_resonantMode_zero ω)
  have hω_sq : ω ^ 2 = kappa_k := Real.sq_sqrt hkappa_k.le
  have hint_eq :
      (∫ t in Ioo 0 T, cylTimeCoeff (cylVal w.toH1) b_k t * (2 * ω * Real.cos (ω * t))) =
      (∫ t in Ioo 0 T, cylTimeCoeff (cylVal w.toH1) b_k t * deriv (deriv (resonantMode ω)) t) +
      (∫ t in Ioo 0 T, kappa_k * cylTimeCoeff (cylVal w.toH1) b_k t * resonantMode ω t) := by
    have h1 := integrableOn_cylTimeCoeff_mul_continuous (cylVal w.toH1) b_k
      (by rw [funext (deriv_deriv_resonantMode ω)]; fun_prop :
        Continuous (deriv (deriv (resonantMode ω))))
    have h2 : IntegrableOn (fun t ↦ kappa_k * cylTimeCoeff (cylVal w.toH1) b_k t * resonantMode ω t)
        (Ioo 0 T) volume :=
      (integrableOn_cylTimeCoeff_mul_continuous (cylVal w.toH1) b_k
        ((continuous_const (y := kappa_k)).mul (contDiff_resonantMode ω (n := 0)).continuous)).congr
        (Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)
    rw [← integral_add h1 h2]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    have hode := deriv_deriv_resonantMode_add_sq_mul ω t; rw [hω_sq] at hode
    calc cylTimeCoeff (cylVal w.toH1) b_k t * (2 * ω * Real.cos (ω * t))
        = cylTimeCoeff (cylVal w.toH1) b_k t *
            (deriv (deriv (resonantMode ω)) t + kappa_k * resonantMode ω t) := by rw [hode]
      _ = _ := by ring
  change -⟪cylDt u_init.toH1, cylDt w.toH1⟫_ℝ + ⟪cylGradX u_init.toH1, cylGradX w.toH1⟫_ℝ =
    ⟪cylVal f_h1, cylVal w.toH1⟫_ℝ
  rw [H11InitZero.toH1_mk, inner_cylDt_ofSpatialTemporal_basis w.toH1 u_k b_k hu_val _
      (contDiff_resonantMode ω),
    inner_cylGradX_ofSpatialTemporal_eigen w.hasZeroLateralTrace u_k b_k kappa_k hu_val hu_eig _
      (contDiff_resonantMode ω),
    inner_cylVal_ofSpatialTemporal_basis (cylVal w.toH1) u_k b_k hu_val _ (by fun_prop), hint_eq]
  dsimp only [ω] at hibp ⊢; rw [hibp]

private lemma norm_l2ToH11TermZeroDual_resonant_le (hT : 0 < T)
    (u_k : H10Spatial Omega) (b_k : L2Spatial Omega) (hb_norm : ‖b_k‖ = 1)
    (hu_val : W1p.value (u_k : W1p volume Omega 2) = b_k) (ω : ℝ) :
    let f_h1 : H1Cylinder Omega T :=
      ofSpatialTemporal (T := T) u_k (fun t ↦ 2 * ω * Real.cos (ω * t)) (by fun_prop)
    ‖l2ToH11TermZeroDual (cylVal f_h1)‖ ≤ 2 * Real.sqrt T := by
  intro f_h1
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  rw [l2ToH11TermZeroDual_apply, Real.norm_eq_abs]
  let ζ : ℝ → ℝ := fun t ↦ 2 * Real.sin (ω * t)
  have hζ_cd : ContDiff ℝ 1 ζ := by dsimp only [ζ]; fun_prop
  have hζ_deriv : deriv ζ = fun t ↦ 2 * ω * Real.cos (ω * t) := funext fun t ↦ by
    have hd := (((hasDerivAt_id t).const_mul ω).sin).const_mul 2
    simp only [id_eq, mul_one] at hd
    exact (by convert hd using 1; ring : HasDerivAt ζ (2 * ω * Real.cos (ω * t)) t).deriv
  have hibp := integral_cylTimeCoeff_cylVal_mul_deriv_eq_neg hT w.hasZeroTermTrace b_k
    hζ_cd (by simp [ζ])
  rw [hζ_deriv] at hibp
  rw [inner_cylVal_ofSpatialTemporal_basis (cylVal w.toH1) u_k b_k hu_val _ (by fun_prop),
    hibp, abs_neg]
  have hM_le : sSup ((fun t ↦ ‖ζ t‖) '' Icc (min 0 T) (max 0 T)) ≤ 2 :=
    csSup_le ⟨‖ζ 0‖, mem_image_of_mem _ ⟨min_le_left 0 T, le_max_left 0 T⟩⟩ (by
      rintro _ ⟨t, _, rfl⟩; dsimp only [ζ]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      nlinarith [Real.abs_sin_le_one (ω * t)])
  have hdt_le : ‖cylDt w.toH1‖ ≤ ‖w‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg w)).1
    (by rw [norm_sq_h11TermZero_eq w]; exact le_add_of_nonneg_right (sq_nonneg _))
  calc |∫ t in Ioo 0 T, cylTimeCoeff (cylDt w.toH1) b_k t * ζ t|
      ≤ sSup ((fun t ↦ ‖ζ t‖) '' Icc (min 0 T) (max 0 T)) *
          Real.sqrt T * ‖b_k‖ * ‖cylDt w.toH1‖ :=
        abs_integral_cylTimeCoeff_mul_le hT (cylDt w.toH1) b_k hζ_cd.continuous
    _ ≤ 2 * Real.sqrt T * 1 * ‖w‖ := by
        rw [hb_norm]; exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          hM_le (Real.sqrt_nonneg T)) zero_le_one) hdt_le (norm_nonneg _) (by positivity)
    _ = 2 * Real.sqrt T * ‖w‖ := by ring

private lemma le_norm_sq_resonant_h11InitZero (hT : 0 < T)
    (u_k : H10Spatial Omega) (b_k : L2Spatial Omega) (hb_norm : ‖b_k‖ = 1)
    {kappa_k : ℝ} (hkappa_k : 0 < kappa_k) (hu_val : W1p.value (u_k : W1p volume Omega 2) = b_k)
    (hu_eig : ∀ φ : H10Spatial Omega, dirichletBilin u_k φ = kappa_k * dirichletL2Inner u_k φ) :
    let ω := Real.sqrt kappa_k
    let u_init : H11InitZero Omega T :=
      ⟨⟨ofSpatialTemporal (T := T) u_k (resonantMode ω) (contDiff_resonantMode ω),
        mem_h11InitZeroSubmodule_ofSpatialTemporal hT u_k (resonantMode ω)
          (contDiff_resonantMode ω) (resonantMode_zero ω)⟩⟩
    T ^ 3 / 6 * kappa_k - T ≤ ‖u_init‖ ^ 2 := by
  intro ω u_init
  rw [norm_sq_h11InitZero_eq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    H11InitZero.toH1_mk, inner_cylDt_ofSpatialTemporal, inner_cylGradX_ofSpatialTemporal,
    dirichletL2Inner_self, dirichletBilin_self, ← dirichletBilin_self, hu_eig u_k,
    dirichletL2Inner_self, dirichletL2NormSq_def, hu_val, hb_norm, one_pow, one_mul, mul_one]
  have hdt_int : IntegrableOn (fun t ↦ (deriv (resonantMode ω) t) ^ 2) (Ioo 0 T) volume :=
    ((((by rw [funext (deriv_resonantMode ω)]; fun_prop : Continuous (deriv (resonantMode ω))).pow
      2).continuousOn).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hm_int : IntegrableOn (fun t ↦ (resonantMode ω t) ^ 2) (Ioo 0 T) volume :=
    ((((contDiff_resonantMode ω (n := 0)).continuous.pow
      2).continuousOn).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hsq1 : (fun t ↦ deriv (resonantMode ω) t * deriv (resonantMode ω) t) =
      fun t ↦ (deriv (resonantMode ω) t) ^ 2 := funext fun _ ↦ by ring
  have hsq2 : (fun t ↦ resonantMode ω t * resonantMode ω t) =
      fun t ↦ (resonantMode ω t) ^ 2 := funext fun _ ↦ by ring
  rw [hsq1, hsq2, ← integral_const_mul, ← integral_add hdt_int (hm_int.const_mul kappa_k),
    ← Real.sq_sqrt hkappa_k.le]
  exact le_integral_deriv_resonantMode_sq_add_mul_sq hT.le ω

/-- **Failure of $H^1$ dual stability (`zank:einf:thm:InfSupH1`, first part).**
There does not exist a constant $C > 0$ such that every source term $f \in L^2(Q)$ and the
corresponding variational solution $u \in H^{1,1}_{0;0,}(Q)$ satisfy
$\|u\|_{H^{1,1}_{0;0,}(Q)} \le C \|f\|_{[H^{1,1}_{0;,0}(Q)]'}$. -/
theorem not_exists_aH1_dual_stability {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    [NeZero d]
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hT : 0 < T) :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ (f : L2Cylinder Omega T) (u : H11InitZero Omega T),
        IsWaveH1Solution f u → ‖u‖ ≤ C * ‖l2ToH11TermZeroDual f‖ := by
  rintro ⟨C, hC_pos, hstab⟩
  obtain ⟨basis, kappa, u_eig, hkappa_pos, _, hkappa_tendsto, hu_val, hu_eig, _, _, _, _⟩ :=
    exists_dirichletEigenbasis_laplacian_with_weyl_bounds hOmega_bdd hOmega_ne
  let M : ℝ := ((C * (2 * Real.sqrt T)) ^ 2 + T) / (T ^ 3 / 6)
  have hTpos : 0 < T := hT
  have hT3 : 0 < T ^ 3 / 6 := by positivity
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 (Filter.tendsto_atTop.1 hkappa_tendsto (M + 1))
  have hκK : M + 1 ≤ kappa K := hK K le_rfl
  let ω := Real.sqrt (kappa K)
  let u_K : H11InitZero Omega T :=
    ⟨⟨ofSpatialTemporal (T := T) (u_eig K) (resonantMode ω) (contDiff_resonantMode ω),
      mem_h11InitZeroSubmodule_ofSpatialTemporal hT (u_eig K) (resonantMode ω)
        (contDiff_resonantMode ω) (resonantMode_zero ω)⟩⟩
  let f_K : H1Cylinder Omega T :=
    ofSpatialTemporal (T := T) (u_eig K) (fun t ↦ 2 * ω * Real.cos (ω * t)) (by fun_prop)
  have hnorm_u : ‖u_K‖ ≤ C * (2 * Real.sqrt T) :=
    (hstab (cylVal f_K) u_K (isWaveH1Solution_resonantMode (T := T) hT (u_eig K) (basis K)
      (hkappa_pos K) (hu_val K) (hu_eig K))).trans
      (mul_le_mul_of_nonneg_left (norm_l2ToH11TermZeroDual_resonant_le (T := T) hT (u_eig K)
        (basis K) (basis.orthonormal.1 K) (hu_val K) ω) hC_pos.le)
  have hnorm_sq : ‖u_K‖ ^ 2 ≤ (C * (2 * Real.sqrt T)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg u_K) hnorm_u 2
  have hlower := le_norm_sq_resonant_h11InitZero (T := T) hT (u_eig K) (basis K)
    (basis.orthonormal.1 K) (hkappa_pos K) (hu_val K) (hu_eig K)
  have hle_M : kappa K ≤ M := by dsimp only [M]; rw [le_div_iff₀ hT3]; linarith
  linarith

/-- **Failure of the $H^1$ inf-sup condition (`zank:einf:thm:InfSupH1`, second part).**
There does not exist an inf-sup constant $c_S > 0$ such that
$c_S \|v\|_{H^{1,1}_{0;0,}(Q)} \le \sup_{0 \ne w \in H^{1,1}_{0;,0}(Q)}
\frac{|a_{H^1}(v, w)|}{\|w\|_{H^{1,1}_{0;,0}(Q)}}$ for all $v \in H^{1,1}_{0;0,}(Q)$. -/
theorem not_exists_aH1_infSup {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    [NeZero d]
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hT : 0 < T) :
    ¬ ∃ c_S : ℝ, 0 < c_S ∧
      ∀ v : H11InitZero Omega T,
        c_S * ‖v‖ ≤ sSup { r : ℝ | ∃ w : H11TermZero Omega T, w ≠ 0 ∧ r = |aH1 v w| / ‖w‖ } := by
  rintro ⟨c_S, hcS_pos, hinfSup⟩
  refine not_exists_aH1_dual_stability (d := d) (Omega := Omega) (T := T)
    hOmega_bdd hOmega_ne hT ⟨c_S⁻¹, inv_pos.2 hcS_pos, fun f u hsol ↦ ?_⟩
  obtain ⟨basis, _, u_eig, _, _, _, hu_val, _, _, _, _, _⟩ :=
    exists_dirichletEigenbasis_laplacian_with_weyl_bounds hOmega_bdd hOmega_ne
  let η₀ : ℝ → ℝ := fun t ↦ T - t
  have hη₀ : ContDiff ℝ 1 η₀ := contDiff_const.sub contDiff_id
  let w₀ : H11TermZero Omega T :=
    ⟨⟨ofSpatialTemporal (T := T) (u_eig 0) η₀ hη₀,
      mem_h11TermZeroSubmodule_ofSpatialTemporal hT (u_eig 0) η₀ hη₀ (sub_self T)⟩⟩
  have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ by
    have hnorm0 : ‖w₀‖ ^ 2 = 0 := by rw [h0, norm_zero, sq, mul_zero]
    rw [norm_sq_h11TermZero_eq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      H11TermZero.toH1_mk, inner_cylDt_ofSpatialTemporal, inner_cylGradX_ofSpatialTemporal,
      dirichletL2Inner_self, dirichletBilin_self, dirichletL2NormSq_def, hu_val 0,
      basis.orthonormal.1 0, one_pow, one_mul] at hnorm0
    have hint_η₀ : ∫ t in Ioo 0 T, deriv η₀ t * deriv η₀ t = T := by
      have heq : (fun t ↦ deriv η₀ t * deriv η₀ t) = fun _ ↦ (1 : ℝ) :=
        funext fun _ ↦ by rw [deriv_const_sub_id T]; ring
      rw [heq, setIntegral_const, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.2 hT.le), sub_zero, smul_eq_mul, mul_one]
    rw [hint_η₀] at hnorm0
    have hge0 : 0 ≤ dirichletEnergy (u_eig 0) * ∫ t in Ioo 0 T, η₀ t * η₀ t :=
      mul_nonneg (dirichletEnergy_nonneg _)
        (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ mul_self_nonneg _)
    linarith [hT]
  let S : Set ℝ := { r : ℝ | ∃ w : H11TermZero Omega T, w ≠ 0 ∧ r = |aH1 u w| / ‖w‖ }
  have hS_ub : sSup S ≤ ‖l2ToH11TermZeroDual f‖ := by
    refine csSup_le ⟨|aH1 u w₀| / ‖w₀‖, w₀, hw₀_ne, rfl⟩ ?_
    rintro r ⟨w, hw_ne, rfl⟩
    rw [div_le_iff₀ (norm_pos_iff.2 hw_ne), (isWaveH1Solution_iff f u).1 hsol w,
      ← l2ToH11TermZeroDual_apply]
    exact (l2ToH11TermZeroDual f).le_opNorm w
  have hle : c_S * ‖u‖ ≤ ‖l2ToH11TermZeroDual f‖ := (hinfSup u).trans hS_ub
  rw [inv_mul_eq_div, le_div_iff₀ hcS_pos, mul_comm]; exact hle

end ResonantCounterexample

end FailureOfH1InfSup

end Papers.arxiv_2512_23807

end
